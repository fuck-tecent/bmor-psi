import Mathlib

open scoped BigOperators ArithmeticFunction.Moebius

namespace SmoothTriplesSievedStepSpectralBoundAux

private def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

private lemma rad_dvd (n : ℕ) : rad n ∣ n :=
  Nat.prod_primeFactors_dvd n

private lemma rad_pos {n : ℕ} (hn : 0 < n) : 0 < rad n :=
  Nat.pos_of_dvd_of_pos (rad_dvd n) hn

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (h : p ∣ ∏ q ∈ s, q) : ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact False.elim (hp.not_dvd_one h)
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hpt
    · exact ⟨a, Finset.mem_insert_self a t, hpa⟩
    · obtain ⟨q, hqt, hpq⟩ := ih hpt
      exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩

private lemma rad_squarefree (n : ℕ) : Squarefree (rad n) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpR : p ∣ rad n := dvd_trans (dvd_mul_right p p) hpp
  have hmem : p ∈ n.primeFactors := by
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hpR
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    rwa [heq]
  have hsplit : rad n = p * ∏ q ∈ n.primeFactors.erase p, q := by
    unfold rad
    exact (Finset.mul_prod_erase n.primeFactors (fun q => q) hmem).symm
  rw [hsplit] at hpp
  have hp_rest : p ∣ ∏ q ∈ n.primeFactors.erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hp_rest
  have hqmem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  exact hqne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq).symm

private lemma coprime_rad_iff {r n : ℕ} (hn : 0 < n) :
    r.Coprime n ↔ r.Coprime (rad n) := by
  constructor
  · intro h
    exact h.coprime_dvd_right (rad_dvd n)
  · intro h
    by_contra hnc
    have hgne : r.gcd n ≠ 1 := hnc
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgne
    have hpr : p ∣ r := dvd_trans hpd (Nat.gcd_dvd_left r n)
    have hpn : p ∣ n := dvd_trans hpd (Nat.gcd_dvd_right r n)
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
    have hpR : p ∣ rad n := Finset.dvd_prod_of_mem (fun q => q) hpmem
    have hp1 : p ∣ 1 := by
      have : p ∣ r.gcd (rad n) := Nat.dvd_gcd hpr hpR
      rwa [h.gcd_eq_one] at this
    exact hp.not_dvd_one hp1

private noncomputable def eZ (M : ℕ) (x : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ))

private lemma eZ_zero (M : ℕ) [NeZero M] : eZ M 0 = 1 := by
  simp [eZ]

private lemma eZ_natCast (M : ℕ) [NeZero M] (n : ℕ) :
    eZ M (n : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (M : ℂ)) := by
  unfold eZ
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hdiv : ((n % M : ℕ) : ℂ) + (M : ℂ) * ((n / M : ℕ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Nat.mod_add_div n M
  have hval : ((n : ZMod M).val : ℂ) = ((n % M : ℕ) : ℂ) := by
    rw [ZMod.val_natCast]
  rw [hval]
  have harg :
      2 * Real.pi * Complex.I * (n : ℂ) / (M : ℂ) =
        2 * Real.pi * Complex.I * ((n % M : ℕ) : ℂ) / (M : ℂ) +
          ((n / M : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← hdiv]
    field_simp [hM]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma eZ_add (M : ℕ) [NeZero M] (x y : ZMod M) :
    eZ M (x + y) = eZ M x * eZ M y := by
  have hx : ((x.val : ℕ) : ZMod M) = x := ZMod.natCast_zmod_val x
  have hy : ((y.val : ℕ) : ZMod M) = y := ZMod.natCast_zmod_val y
  have hxy : (((x.val + y.val : ℕ) : ZMod M)) = x + y := by
    push_cast
    rw [hx, hy]
  rw [← hxy, eZ_natCast]
  unfold eZ
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eZ_conj (M : ℕ) [NeZero M] (x : ZMod M) :
    starRingEnd ℂ (eZ M x) = eZ M (-x) := by
  have h1 : starRingEnd ℂ (eZ M x) * eZ M x = 1 := by
    unfold eZ
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj :
        starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (M : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (M : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, map_natCast, Complex.conj_I]
      ring
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  have h2 : eZ M (-x) * eZ M x = 1 := by
    rw [← eZ_add, neg_add_cancel, eZ_zero]
  have hne : eZ M x ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma eZ_ne_one_of_ne_zero (M : ℕ) [NeZero M] {x : ZMod M} (hx : x ≠ 0) :
    eZ M x ≠ 1 := by
  intro h
  unfold eZ at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hvaleq : ((x.val : ℂ) / (M : ℂ)) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc
      2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) / (M : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (M : ℂ) := by ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
      _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
  have hmul : (x.val : ℂ) = (k : ℂ) * (M : ℂ) := by
    exact (div_eq_iff hM).mp hvaleq
  have hint : (x.val : ℤ) = k * (M : ℤ) := by
    exact_mod_cast hmul
  have hxpos : 0 < x.val := by
    by_contra h0
    have hv0 : x.val = 0 := Nat.eq_zero_of_not_pos h0
    exact hx ((ZMod.val_eq_zero x).mp hv0)
  have hxlt : x.val < M := ZMod.val_lt x
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast NeZero.pos M
  have hkpos : 0 < k := by nlinarith
  have hklt : k < 1 := by nlinarith
  omega

private lemma eZ_nsmul (M : ℕ) [NeZero M] (n : ℕ) (x : ZMod M) :
    eZ M (x * (n : ZMod M)) = (eZ M x) ^ n := by
  induction n with
  | zero =>
    simp [eZ_zero]
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, eZ_add, ih, pow_succ]

private lemma sum_eZ_mul (M : ℕ) [NeZero M] (x : ZMod M) :
    (∑ ξ : ZMod M, eZ M (x * ξ)) = if x = 0 then (M : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [eZ_zero, ZMod.card]
  · rw [ite_eq_right hx]
    have hrange :
        (∑ ξ : ZMod M, eZ M (x * ξ)) = ∑ t ∈ Finset.range M, (eZ M x) ^ t := by
      symm
      refine Finset.sum_nbij (fun t => (t : ZMod M)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t1 ht1 t2 ht2 hEq
        simp only [Finset.mem_coe, Finset.mem_range] at ht1 ht2
        have hv := congrArg ZMod.val hEq
        rwa [ZMod.val_natCast_of_lt ht1, ZMod.val_natCast_of_lt ht2] at hv
      · intro ξ _
        exact ⟨ξ.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt ξ)),
          ZMod.natCast_zmod_val ξ⟩
      · intro t _
        exact (eZ_nsmul M t x).symm
    rw [hrange]
    have hpowM : (eZ M x) ^ M = 1 := by
      rw [← eZ_nsmul M M x, ZMod.natCast_self, mul_zero, eZ_zero]
    have hmul0 : (∑ t ∈ Finset.range M, (eZ M x) ^ t) * (eZ M x - 1) = 0 := by
      rw [geom_sum_mul, hpowM, sub_self]
    have hne : eZ M x - 1 ≠ 0 := sub_ne_zero.mpr (eZ_ne_one_of_ne_zero M hx)
    exact (mul_eq_zero.mp hmul0).resolve_right hne

private lemma sum_eZ_dvd (M d : ℕ) [NeZero M] (hd0 : 0 < d) (hdM : d ∣ M) (ξ : ZMod M) :
    (∑ r : ZMod M, if d ∣ r.val then eZ M (r * ξ) else 0) =
      if (M / d) ∣ ξ.val then ((M / d : ℕ) : ℂ) else 0 := by
  set q : ℕ := M / d
  have hM_eq : d * q = M := Nat.mul_div_cancel' hdM
  have hq0 : 0 < q := by
    have hMpos : 0 < M := NeZero.pos M
    by_contra hq
    have hqz : q = 0 := Nat.eq_zero_of_not_pos hq
    rw [hqz, mul_zero] at hM_eq
    omega
  let _ : NeZero q := ⟨hq0.ne'⟩
  have hbij :
      (∑ r : ZMod M, if d ∣ r.val then eZ M (r * ξ) else 0) =
        ∑ t ∈ Finset.range q, eZ M (((d * t : ℕ) : ZMod M) * ξ) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun t => ((d * t : ℕ) : ZMod M)) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_range] at ht
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : d * t < M := by
        rw [← hM_eq]
        exact Nat.mul_lt_mul_of_pos_left ht hd0
      rw [ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right d t
    · intro t1 ht1 t2 ht2 hEq
      simp only [Finset.mem_coe, Finset.mem_range] at ht1 ht2
      have hlt1 : d * t1 < M := by rw [← hM_eq]; exact Nat.mul_lt_mul_of_pos_left ht1 hd0
      have hlt2 : d * t2 < M := by rw [← hM_eq]; exact Nat.mul_lt_mul_of_pos_left ht2 hd0
      have hv := congrArg ZMod.val hEq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Nat.eq_of_mul_eq_mul_left hd0 hv
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter] at hr
      obtain ⟨t, ht⟩ := hr.2
      have htlt : t < q := by
        have hrlt : r.val < M := ZMod.val_lt r
        rw [ht, ← hM_eq] at hrlt
        exact Nat.lt_of_mul_lt_mul_left hrlt
      refine ⟨t, Finset.mem_coe.mpr (Finset.mem_range.mpr htlt), ?_⟩
      dsimp only
      rw [← ht, ZMod.natCast_zmod_val]
    · intro _ _
      rfl
  rw [hbij]
  have hterm :
      ∀ t : ℕ, eZ M (((d * t : ℕ) : ZMod M) * ξ) = eZ q ((ξ.val : ZMod q) * (t : ZMod q)) := by
    intro t
    have hlhs : ((d * t : ℕ) : ZMod M) * ξ = ((d * t * ξ.val : ℕ) : ZMod M) := by
      rw [Nat.cast_mul (d * t) ξ.val, ZMod.natCast_zmod_val]
    have hrhs : (ξ.val : ZMod q) * (t : ZMod q) = ((t * ξ.val : ℕ) : ZMod q) := by
      push_cast
      ring
    rw [hlhs, hrhs, eZ_natCast M, eZ_natCast q]
    congr 1
    have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
    have hMc : (M : ℂ) = (d : ℂ) * (q : ℂ) := by exact_mod_cast hM_eq.symm
    rw [hMc]
    push_cast
    field_simp [hdne]
  have hsumq :
      (∑ t ∈ Finset.range q, eZ M (((d * t : ℕ) : ZMod M) * ξ)) =
        ∑ y : ZMod q, eZ q ((ξ.val : ZMod q) * y) := by
    calc
      (∑ t ∈ Finset.range q, eZ M (((d * t : ℕ) : ZMod M) * ξ))
          = ∑ t ∈ Finset.range q, eZ q ((ξ.val : ZMod q) * (t : ZMod q)) := by
              refine Finset.sum_congr rfl fun t _ => hterm t
      _ = ∑ y : ZMod q, eZ q ((ξ.val : ZMod q) * y) := by
              refine Finset.sum_nbij (fun t => (t : ZMod q)) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro t1 ht1 t2 ht2 hEq
                simp only [Finset.mem_coe, Finset.mem_range] at ht1 ht2
                have hv := congrArg ZMod.val hEq
                rwa [ZMod.val_natCast_of_lt ht1, ZMod.val_natCast_of_lt ht2] at hv
              · intro y _
                exact ⟨y.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt y)), ZMod.natCast_zmod_val y⟩
              · intro _ _; rfl
  rw [hsumq, sum_eZ_mul q (ξ.val : ZMod q)]
  have hiff : ((ξ.val : ZMod q) = 0) ↔ q ∣ ξ.val := ZMod.natCast_eq_zero_iff ξ.val q
  by_cases hdiv : q ∣ ξ.val
  · rw [ite_eq_left (hiff.mpr hdiv), ite_eq_left hdiv]
  · rw [ite_eq_right (mt hiff.mp hdiv), ite_eq_right hdiv]

private lemma sum_moebius_divisors_eq (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d : ℤ)) = if n = 1 then 1 else 0 := by
  have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  have h1 : (1 : ArithmeticFunction ℤ) n = if n = 1 then 1 else 0 := rfl
  rw [h1] at h
  exact h

private lemma sum_moebius_mul_div_eq_totient (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (μ d : ℤ) * ((n / d : ℕ) : ℤ)) = (n.totient : ℤ) := by
  have htot : ∀ (m : ℕ), 0 < m → (∑ i ∈ m.divisors, (i.totient : ℤ)) = (m : ℤ) := by
    intro m _
    exact_mod_cast Nat.sum_totient m
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mp htot n hn
  simp only [Int.cast_id] at hinv
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℤ) * (b : ℤ))] at hinv
  exact hinv

private lemma div_dvd_iff_order_dvd {M d k : ℕ} (hM : 0 < M) (hd : d ∣ M) :
    (M / d) ∣ k ↔ (M / M.gcd k) ∣ d := by
  set g0 : ℕ := M.gcd k
  have hg0pos : 0 < g0 := Nat.gcd_pos_of_pos_left k hM
  have hg0M : g0 ∣ M := Nat.gcd_dvd_left M k
  have hM_g0 : (M / g0) * g0 = M := Nat.div_mul_cancel hg0M
  have hM_d : d * (M / d) = M := Nat.mul_div_cancel' hd
  have hMd_dvd_M : (M / d) ∣ M := ⟨d, by linarith⟩
  have h1 : (M / d) ∣ k ↔ (M / d) ∣ g0 := by
    constructor
    · intro hk
      exact Nat.dvd_gcd hMd_dvd_M hk
    · intro hg
      exact dvd_trans hg (Nat.gcd_dvd_right M k)
  rw [h1]
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hM
  constructor
  · intro h
    have hmul : d * (M / d) ∣ d * g0 := mul_dvd_mul_left d h
    rw [hM_d, ← hM_g0] at hmul
    exact (Nat.mul_dvd_mul_iff_right hg0pos).mp hmul
  · intro h
    have hmul : (M / g0) * g0 ∣ d * g0 := mul_dvd_mul_right h g0
    rw [hM_g0, ← hM_d] at hmul
    exact (Nat.mul_dvd_mul_iff_left hdpos).mp hmul

private lemma two_mul_moebius_le_totient {h : ℕ} (hh : 2 ≤ h) :
    2 * (μ h : ℤ) ≤ (h.totient : ℤ) := by
  by_cases h2 : h = 2
  · subst h2
    have hmu2 : (μ 2 : ℤ) = -1 := by
      simpa using ArithmeticFunction.moebius_apply_prime Nat.prime_two
    have hphi2 : Nat.totient 2 = 1 := Nat.totient_prime Nat.prime_two
    rw [hmu2, hphi2]
    norm_num
  · have h3 : 3 ≤ h := by omega
    have hmu_le : (μ h : ℤ) ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or h with h0 | h1 | hm1 <;> omega
    have hphi_ge : 2 ≤ h.totient := by
      have h1mem : 1 ∈ (Finset.range h).filter h.Coprime := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, Nat.coprime_one_right h⟩
      have h2mem : h - 1 ∈ (Finset.range h).filter h.Coprime := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hsub : h = (h - 1) + 1 := by omega
        have hcop : Nat.Coprime ((h - 1) + 1) (h - 1) := by
          simp [Nat.coprime_self_add_left]
        rwa [← hsub] at hcop
      have hne : (1 : ℕ) ≠ h - 1 := by omega
      have hsub : ({1, h - 1} : Finset ℕ) ⊆ (Finset.range h).filter h.Coprime := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h1mem
        · exact h2mem
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard
      simpa [Nat.totient_eq_card_coprime] using hcard
    have hphi_z : (2 : ℤ) ≤ (h.totient : ℤ) := by exact_mod_cast hphi_ge
    linarith

private lemma ramanujan_sum_formula (M R : ℕ) [NeZero M] (hRpos : 0 < R) (hRM : R ∣ M)
    (D : Finset (ZMod M)) (hD : ∀ r : ZMod M, r ∈ D ↔ r.val.Coprime R)
    (ξ : ZMod M) :
    let h := M / M.gcd ξ.val
    (∑ r ∈ D, eZ M (r * ξ)) =
      (((∑ d ∈ R.divisors, if h ∣ d then (μ d : ℤ) * ((M / d : ℕ) : ℤ) else 0) : ℤ) : ℂ) := by
  intro h
  have hMpos : 0 < M := NeZero.pos M
  have hstep1 :
      (∑ r ∈ D, eZ M (r * ξ)) =
        ∑ r : ZMod M, (∑ d ∈ R.divisors, if d ∣ r.val then (μ d : ℂ) else 0) * eZ M (r * ξ) := by
    have hInd : ∀ r : ZMod M,
        (if r ∈ D then eZ M (r * ξ) else 0) =
          (∑ d ∈ R.divisors, if d ∣ r.val then (μ d : ℂ) else 0) * eZ M (r * ξ) := by
      intro r
      have hgpos : 0 < r.val.gcd R := Nat.gcd_pos_of_pos_right r.val hRpos
      have hsum_mu :
          (∑ d ∈ R.divisors, if d ∣ r.val then (μ d : ℤ) else 0) =
            if r.val.Coprime R then 1 else 0 := by
        rw [← Finset.sum_filter]
        have heq : R.divisors.filter (fun d => d ∣ r.val) = (r.val.gcd R).divisors := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hdR, _⟩, hdr⟩
            exact ⟨Nat.dvd_gcd hdr hdR, hgpos.ne'⟩
          · rintro ⟨hdg, _⟩
            exact ⟨⟨dvd_trans hdg (Nat.gcd_dvd_right r.val R), hRpos.ne'⟩,
              dvd_trans hdg (Nat.gcd_dvd_left r.val R)⟩
        rw [heq, sum_moebius_divisors_eq]
      have hsum_muC :
          (∑ d ∈ R.divisors, if d ∣ r.val then (μ d : ℂ) else 0) =
            if r.val.Coprime R then (1 : ℂ) else 0 := by
        have hcast := congrArg (fun z : ℤ => (z : ℂ)) hsum_mu
        simpa [apply_ite] using hcast
      rw [hsum_muC]
      by_cases hr : r ∈ D
      · rw [ite_eq_left hr, ite_eq_left ((hD r).mp hr), one_mul]
      · rw [ite_eq_right hr, ite_eq_right (mt (hD r).mpr hr), zero_mul]
    calc
      (∑ r ∈ D, eZ M (r * ξ))
          = ∑ r : ZMod M, if r ∈ D then eZ M (r * ξ) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ r : ZMod M, (∑ d ∈ R.divisors, if d ∣ r.val then (μ d : ℂ) else 0) * eZ M (r * ξ) := by
              refine Finset.sum_congr rfl fun r _ => hInd r
  rw [hstep1]
  have hswap :
      (∑ r : ZMod M, (∑ d ∈ R.divisors, if d ∣ r.val then (μ d : ℂ) else 0) * eZ M (r * ξ)) =
        ∑ d ∈ R.divisors, (μ d : ℂ) * (∑ r : ZMod M, if d ∣ r.val then eZ M (r * ξ) else 0) := by
    calc
      (∑ r : ZMod M, (∑ d ∈ R.divisors, if d ∣ r.val then (μ d : ℂ) else 0) * eZ M (r * ξ))
          = ∑ r : ZMod M, ∑ d ∈ R.divisors, (if d ∣ r.val then (μ d : ℂ) else 0) * eZ M (r * ξ) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _
      _ = ∑ d ∈ R.divisors, ∑ r : ZMod M, (if d ∣ r.val then (μ d : ℂ) else 0) * eZ M (r * ξ) :=
              Finset.sum_comm
      _ = ∑ d ∈ R.divisors, (μ d : ℂ) * (∑ r : ZMod M, if d ∣ r.val then eZ M (r * ξ) else 0) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs <;> ring
  rw [hswap]
  have hfinal :
      (∑ d ∈ R.divisors, (μ d : ℂ) * (∑ r : ZMod M, if d ∣ r.val then eZ M (r * ξ) else 0)) =
        ∑ d ∈ R.divisors, if h ∣ d then (μ d : ℂ) * ((M / d : ℕ) : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdR : d ∣ R := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdM : d ∣ M := dvd_trans hdR hRM
    rw [sum_eZ_dvd M d hdpos hdM ξ]
    have hiff : (M / d) ∣ ξ.val ↔ h ∣ d := div_dvd_iff_order_dvd hMpos hdM
    by_cases hhd : h ∣ d
    · rw [ite_eq_left (hiff.mpr hhd), ite_eq_left hhd]
    · rw [ite_eq_right (mt hiff.mp hhd), ite_eq_right hhd, mul_zero]
  rw [hfinal]
  simp only [Int.cast_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp only [Int.cast_mul, Int.cast_natCast, Int.cast_zero]

private lemma card_D_formula (M R : ℕ) [NeZero M] (hRpos : 0 < R) (hRM : R ∣ M)
    (D : Finset (ZMod M)) (hD : ∀ r : ZMod M, r ∈ D ↔ r.val.Coprime R) :
    (D.card : ℤ) = ((M / R : ℕ) : ℤ) * (R.totient : ℤ) := by
  have h0 := ramanujan_sum_formula M R hRpos hRM D hD 0
  have hlhs : (∑ r ∈ D, eZ M (r * 0)) = (D.card : ℂ) := by
    simp [eZ_zero]
  rw [hlhs] at h0
  have hord0 : M / M.gcd (0 : ZMod M).val = 1 := by
    simp [Nat.div_self (NeZero.pos M)]
  rw [hord0] at h0
  have hint : (D.card : ℤ) = ∑ d ∈ R.divisors, if 1 ∣ d then (μ d : ℤ) * ((M / d : ℕ) : ℤ) else 0 := by
    exact_mod_cast h0
  rw [hint]
  have hsum :
      (∑ d ∈ R.divisors, if 1 ∣ d then (μ d : ℤ) * ((M / d : ℕ) : ℤ) else 0) =
        ((M / R : ℕ) : ℤ) * (∑ d ∈ R.divisors, (μ d : ℤ) * ((R / d : ℕ) : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [ite_eq_left (one_dvd d)]
    have hdR : d ∣ R := Nat.dvd_of_mem_divisors hd
    have hdiv : M / d = (M / R) * (R / d) := by
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have h1 : d * (M / d) = M := Nat.mul_div_cancel' (dvd_trans hdR hRM)
      have h2 : d * ((M / R) * (R / d)) = M := by
        calc
          d * ((M / R) * (R / d)) = (M / R) * (d * (R / d)) := by ring
          _ = (M / R) * R := by rw [Nat.mul_div_cancel' hdR]
          _ = M := Nat.div_mul_cancel hRM
      exact Nat.eq_of_mul_eq_mul_left hdpos (h1.trans h2.symm)
    rw [hdiv]
    push_cast
    ring
  rw [hsum, sum_moebius_mul_div_eq_totient R hRpos]

private lemma eigenvalue_bound (M R : ℕ) [NeZero M] (hRpos : 0 < R) (hRM : R ∣ M)
    (hRsq : Squarefree R) (D : Finset (ZMod M)) (hD : ∀ r : ZMod M, r ∈ D ↔ r.val.Coprime R)
    {ξ : ZMod M} (hξ : ξ ≠ 0) :
    let h := M / M.gcd ξ.val
    2 * (∑ d ∈ R.divisors, if h ∣ d then (μ d : ℤ) * ((M / d : ℕ) : ℤ) else 0) ≤ (D.card : ℤ) := by
  intro h
  have hMpos : 0 < M := NeZero.pos M
  have hDcard := card_D_formula M R hRpos hRM D hD
  by_cases hhR : h ∣ R
  · set K : ℕ := R / h
    have hR_eq : h * K = R := Nat.mul_div_cancel' hhR
    have hhpos : 0 < h := Nat.pos_of_dvd_of_pos hhR hRpos
    have hKpos : 0 < K := by
      by_contra hK0
      have hKz : K = 0 := Nat.eq_zero_of_not_pos hK0
      rw [hKz, mul_zero] at hR_eq
      omega
    have hh2 : 2 ≤ h := by
      have hξpos : 0 < ξ.val := by
        by_contra h0
        exact hξ ((ZMod.val_eq_zero ξ).mp (Nat.eq_zero_of_not_pos h0))
      have hξlt : ξ.val < M := ZMod.val_lt ξ
      have hg_le : M.gcd ξ.val ≤ ξ.val := Nat.gcd_le_right M hξpos
      have hg_lt : M.gcd ξ.val < M := lt_of_le_of_lt hg_le hξlt
      have hdiv_eq : h * M.gcd ξ.val = M := Nat.div_mul_cancel (Nat.gcd_dvd_left M ξ.val)
      have hne1 : h ≠ 1 := by
        intro h1
        rw [h1, one_mul] at hdiv_eq
        omega
      omega
    have hcop : h.Coprime K := by
      by_contra hnc
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hnc
      have hph : p ∣ h := dvd_trans hpd (Nat.gcd_dvd_left h K)
      have hpK : p ∣ K := dvd_trans hpd (Nat.gcd_dvd_right h K)
      have hpp : p * p ∣ R := by
        rw [← hR_eq]
        exact mul_dvd_mul hph hpK
      exact hp.not_isUnit (hRsq p hpp)
    have hsum_eval :
        (∑ d ∈ R.divisors, if h ∣ d then (μ d : ℤ) * ((M / d : ℕ) : ℤ) else 0) =
          ((M / R : ℕ) : ℤ) * (μ h : ℤ) * (K.totient : ℤ) := by
      rw [← Finset.sum_filter]
      have hbij :
          (∑ d ∈ R.divisors.filter (fun d => h ∣ d), (μ d : ℤ) * ((M / d : ℕ) : ℤ)) =
            ∑ e ∈ K.divisors, (μ (h * e) : ℤ) * ((M / (h * e) : ℕ) : ℤ) := by
        symm
        refine Finset.sum_nbij (fun e => h * e) ?_ ?_ ?_ ?_
        · intro e he
          rw [Finset.mem_filter, Nat.mem_divisors]
          have heK : e ∣ K := Nat.dvd_of_mem_divisors he
          refine ⟨⟨?_, hRpos.ne'⟩, dvd_mul_right h e⟩
          rw [← hR_eq]
          exact mul_dvd_mul_left h heK
        · intro e1 _ e2 _ hEq
          exact Nat.eq_of_mul_eq_mul_left hhpos hEq
        · intro d hd
          simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
          obtain ⟨⟨hdR, _⟩, ⟨e, rfl⟩⟩ := hd
          rw [← hR_eq] at hdR
          have heK : e ∣ K := (Nat.mul_dvd_mul_iff_left hhpos).mp hdR
          exact ⟨e, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨heK, hKpos.ne'⟩), rfl⟩
        · intro _ _; rfl
      rw [hbij]
      have hfactor :
          (∑ e ∈ K.divisors, (μ (h * e) : ℤ) * ((M / (h * e) : ℕ) : ℤ)) =
            ((M / R : ℕ) : ℤ) * (μ h : ℤ) *
              (∑ e ∈ K.divisors, (μ e : ℤ) * ((K / e : ℕ) : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have heK : e ∣ K := Nat.dvd_of_mem_divisors he
        have hepos : 0 < e := Nat.pos_of_mem_divisors he
        have hcope : h.Coprime e := hcop.coprime_dvd_right heK
        have hmu : (μ (h * e) : ℤ) = (μ h : ℤ) * (μ e : ℤ) :=
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcope
        have hdiv : M / (h * e) = (M / R) * (K / e) := by
          have hheM : h * e ∣ M := dvd_trans (by rw [← hR_eq]; exact mul_dvd_mul_left h heK) hRM
          have h1 : (h * e) * (M / (h * e)) = M := Nat.mul_div_cancel' hheM
          have h2 : (h * e) * ((M / R) * (K / e)) = M := by
            calc
              (h * e) * ((M / R) * (K / e)) = (M / R) * (h * (e * (K / e))) := by ring
              _ = (M / R) * (h * K) := by rw [Nat.mul_div_cancel' heK]
              _ = (M / R) * R := by rw [hR_eq]
              _ = M := Nat.div_mul_cancel hRM
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hhpos hepos) (h1.trans h2.symm)
        rw [hmu, hdiv]
        push_cast
        ring
      rw [hfactor, sum_moebius_mul_div_eq_totient K hKpos]
    have hphiR : R.totient = h.totient * K.totient := by
      rw [← hR_eq, Nat.totient_mul hcop]
    rw [hsum_eval, hDcard, hphiR]
    push_cast
    have h2mu : 2 * (μ h : ℤ) ≤ (h.totient : ℤ) := two_mul_moebius_le_totient hh2
    have hnn : (0 : ℤ) ≤ ((M / R : ℕ) : ℤ) * (K.totient : ℤ) := by positivity
    calc
      2 * (((M / R : ℕ) : ℤ) * (μ h : ℤ) * (K.totient : ℤ))
          = (2 * (μ h : ℤ)) * (((M / R : ℕ) : ℤ) * (K.totient : ℤ)) := by ring
      _ ≤ (h.totient : ℤ) * (((M / R : ℕ) : ℤ) * (K.totient : ℤ)) :=
            mul_le_mul_of_nonneg_right h2mu hnn
      _ = ((M / R : ℕ) : ℤ) * ((h.totient : ℤ) * (K.totient : ℤ)) := by ring
  · have hzero :
        (∑ d ∈ R.divisors, if h ∣ d then (μ d : ℤ) * ((M / d : ℕ) : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdR : d ∣ R := Nat.dvd_of_mem_divisors hd
      have hnhd : ¬ h ∣ d := fun hhd => hhR (dvd_trans hhd hdR)
      rw [ite_eq_right hnhd]
    rw [hzero, mul_zero]
    exact Nat.cast_nonneg _

private lemma final_algebra (e m d : ℝ) (hm : m ≠ 0) :
    ((e / m) ^ 2 + (e / m) * (1 - e / m) / 2) * (m * d) =
      (e ^ 2 * d + (d / 2) * (m * e - e ^ 2)) / m := by
  field_simp [hm]

end SmoothTriplesSievedStepSpectralBoundAux

theorem Conjectures.Erdos.SmoothTriplesSievedStepSpectralBound : (by
  classical
  exact ∀ (M W : ℕ) [NeZero M], 0 < W →
    let D := Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W))
    let dens := fun E : Finset (ZMod M) => (E.card : ℝ) / M
    let internal := fun E : Finset (ZMod M) =>
      (∑ a ∈ E, ((D.filter (fun r => a+r ∈ E)).card : ℝ)) / ((M : ℝ) * D.card)
    let spec : Prop := ∀ E, internal E ≤ dens E ^ 2 + dens E * (1 - dens E) / 2
    spec) := by
  intro M W _ hW
  dsimp only
  intro E
  classical
  set g : ℕ := M.gcd W
  have hMpos : 0 < M := NeZero.pos M
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left W hMpos
  set R : ℕ := SmoothTriplesSievedStepSpectralBoundAux.rad g
  have hRpos : 0 < R := SmoothTriplesSievedStepSpectralBoundAux.rad_pos hgpos
  have hRM : R ∣ M := dvd_trans (SmoothTriplesSievedStepSpectralBoundAux.rad_dvd g) (Nat.gcd_dvd_left M W)
  have hRsq : Squarefree R := SmoothTriplesSievedStepSpectralBoundAux.rad_squarefree g
  set D : Finset (ZMod M) := Finset.univ.filter (fun r : ZMod M => r.val.Coprime g)
  have hD : ∀ r : ZMod M, r ∈ D ↔ r.val.Coprime R := by
    intro r
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    exact SmoothTriplesSievedStepSpectralBoundAux.coprime_rad_iff hgpos
  have hDcard_eq := SmoothTriplesSievedStepSpectralBoundAux.card_D_formula M R hRpos hRM D hD
  have hDpos : 0 < D.card := by
    have hMRpos : 0 < M / R := Nat.div_pos (Nat.le_of_dvd hMpos hRM) hRpos
    have hphipos : 0 < R.totient := Nat.totient_pos.mpr hRpos
    have hprodpos : (0 : ℤ) < ((M / R : ℕ) : ℤ) * (R.totient : ℤ) := by positivity
    rw [← hDcard_eq] at hprodpos
    exact_mod_cast hprodpos
  let fhat : ZMod M → ℂ := fun ξ => ∑ a ∈ E, SmoothTriplesSievedStepSpectralBoundAux.eZ M (a * ξ)
  let SInt : ZMod M → ℤ := fun ξ =>
    let h := M / M.gcd ξ.val
    ∑ d ∈ R.divisors, if h ∣ d then (μ d : ℤ) * ((M / d : ℕ) : ℤ) else 0
  have hS : ∀ ξ : ZMod M,
      (∑ r ∈ D, SmoothTriplesSievedStepSpectralBoundAux.eZ M (r * ξ)) = ((SInt ξ : ℤ) : ℂ) := fun ξ =>
    SmoothTriplesSievedStepSpectralBoundAux.ramanujan_sum_formula M R hRpos hRM D hD ξ
  have hfhat_conj : ∀ ξ : ZMod M,
      starRingEnd ℂ (fhat ξ) = ∑ b ∈ E, SmoothTriplesSievedStepSpectralBoundAux.eZ M ((-b) * ξ) := by
    intro ξ
    simp only [fhat, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [SmoothTriplesSievedStepSpectralBoundAux.eZ_conj, neg_mul]
  have hconvC :
      (∑ ξ : ZMod M, ((Complex.normSq (fhat ξ) : ℝ) : ℂ) * ((SInt ξ : ℤ) : ℂ)) =
        (M : ℂ) * ∑ a ∈ E, ((D.filter (fun r => a + r ∈ E)).card : ℂ) := by
    have hlhs :
        (∑ ξ : ZMod M, ((Complex.normSq (fhat ξ) : ℝ) : ℂ) * ((SInt ξ : ℤ) : ℂ)) =
          ∑ ξ : ZMod M, fhat ξ * starRingEnd ℂ (fhat ξ) *
            (∑ r ∈ D, SmoothTriplesSievedStepSpectralBoundAux.eZ M (r * ξ)) := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Complex.mul_conj, hS ξ]
    rw [hlhs]
    have hexp :
        ∀ ξ : ZMod M,
          fhat ξ * starRingEnd ℂ (fhat ξ) *
            (∑ r ∈ D, SmoothTriplesSievedStepSpectralBoundAux.eZ M (r * ξ)) =
          ∑ a ∈ E, ∑ b ∈ E, ∑ r ∈ D,
            SmoothTriplesSievedStepSpectralBoundAux.eZ M ((a + r - b) * ξ) := by
      intro ξ
      rw [hfhat_conj ξ]
      dsimp only [fhat]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum (s := E), Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← SmoothTriplesSievedStepSpectralBoundAux.eZ_add,
        ← SmoothTriplesSievedStepSpectralBoundAux.eZ_add]
      congr 1
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ a ∈ E, ∑ ξ : ZMod M, ∑ b ∈ E, ∑ r ∈ D,
            SmoothTriplesSievedStepSpectralBoundAux.eZ M ((a + r - b) * ξ)) =
          ∑ a ∈ E, ∑ b ∈ E, ∑ r ∈ D, ∑ ξ : ZMod M,
            SmoothTriplesSievedStepSpectralBoundAux.eZ M ((a + r - b) * ξ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    rw [hswap2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner :
        (∑ b ∈ E, ∑ r ∈ D, ∑ ξ : ZMod M,
            SmoothTriplesSievedStepSpectralBoundAux.eZ M ((a + r - b) * ξ)) =
          ∑ r ∈ D, ∑ b ∈ E, if a + r = b then (M : ℂ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [SmoothTriplesSievedStepSpectralBoundAux.sum_eZ_mul]
      by_cases hab : a + r = b
      · rw [ite_eq_left (sub_eq_zero.mpr hab), ite_eq_left hab]
      · rw [ite_eq_right (sub_ne_zero.mpr hab), ite_eq_right hab]
    rw [hinner]
    have hcard :
        (∑ r ∈ D, ∑ b ∈ E, if a + r = b then (M : ℂ) else 0) =
          (M : ℂ) * ((D.filter (fun r => a + r ∈ E)).card : ℂ) := by
      have h1 : ∀ r ∈ D, (∑ b ∈ E, if a + r = b then (M : ℂ) else 0) =
          if a + r ∈ E then (M : ℂ) else 0 := by
        intro r _
        simp [Finset.sum_ite_eq]
      rw [Finset.sum_congr rfl h1]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact hcard
  have hconvR :
      (∑ ξ : ZMod M, Complex.normSq (fhat ξ) * (SInt ξ : ℝ)) =
        (M : ℝ) * ∑ a ∈ E, ((D.filter (fun r => a + r ∈ E)).card : ℝ) := by
    have hcast :
        (((∑ ξ : ZMod M, Complex.normSq (fhat ξ) * (SInt ξ : ℝ)) : ℝ) : ℂ) =
          (((M : ℝ) * ∑ a ∈ E, ((D.filter (fun r => a + r ∈ E)).card : ℝ) : ℝ) : ℂ) := by
      push_cast
      exact hconvC
    exact Complex.ofReal_inj.mp hcast
  have hparsevalC :
      (∑ ξ : ZMod M, ((Complex.normSq (fhat ξ) : ℝ) : ℂ)) = (M : ℂ) * (E.card : ℂ) := by
    have hlhs :
        (∑ ξ : ZMod M, ((Complex.normSq (fhat ξ) : ℝ) : ℂ)) =
          ∑ ξ : ZMod M, fhat ξ * starRingEnd ℂ (fhat ξ) := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Complex.mul_conj]
    rw [hlhs]
    have hexp :
        ∀ ξ : ZMod M,
          fhat ξ * starRingEnd ℂ (fhat ξ) =
            ∑ a ∈ E, ∑ b ∈ E, SmoothTriplesSievedStepSpectralBoundAux.eZ M ((a - b) * ξ) := by
      intro ξ
      rw [hfhat_conj ξ]
      dsimp only [fhat]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← SmoothTriplesSievedStepSpectralBoundAux.eZ_add]
      congr 1
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ a ∈ E, ∑ ξ : ZMod M, ∑ b ∈ E,
            SmoothTriplesSievedStepSpectralBoundAux.eZ M ((a - b) * ξ)) =
          ∑ a ∈ E, ∑ b ∈ E, ∑ ξ : ZMod M,
            SmoothTriplesSievedStepSpectralBoundAux.eZ M ((a - b) * ξ) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hswap2]
    have heval :
        ∀ a ∈ E,
          (∑ b ∈ E, ∑ ξ : ZMod M, SmoothTriplesSievedStepSpectralBoundAux.eZ M ((a - b) * ξ)) =
            (M : ℂ) := by
      intro a ha
      have h1 :
          (∑ b ∈ E, ∑ ξ : ZMod M, SmoothTriplesSievedStepSpectralBoundAux.eZ M ((a - b) * ξ)) =
            ∑ b ∈ E, if a = b then (M : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [SmoothTriplesSievedStepSpectralBoundAux.sum_eZ_mul]
        by_cases hab : a = b
        · rw [ite_eq_left (sub_eq_zero.mpr hab), ite_eq_left hab]
        · rw [ite_eq_right (sub_ne_zero.mpr hab), ite_eq_right hab]
      rw [h1]
      simp [Finset.sum_ite_eq, ha]
    rw [Finset.sum_congr rfl heval, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hparsevalR :
      (∑ ξ : ZMod M, Complex.normSq (fhat ξ)) = (M : ℝ) * (E.card : ℝ) := by
    have hcast :
        (((∑ ξ : ZMod M, Complex.normSq (fhat ξ)) : ℝ) : ℂ) =
          (((M : ℝ) * (E.card : ℝ) : ℝ) : ℂ) := by
      push_cast
      exact hparsevalC
    exact Complex.ofReal_inj.mp hcast
  have hfhat0 : Complex.normSq (fhat 0) = (E.card : ℝ) ^ 2 := by
    have h0 : fhat 0 = (E.card : ℂ) := by
      simp [fhat, SmoothTriplesSievedStepSpectralBoundAux.eZ_zero]
    rw [h0, Complex.normSq_natCast]
    ring
  have hS0 : (SInt 0 : ℝ) = (D.card : ℝ) := by
    have h0 := hS 0
    have hlhs : (∑ r ∈ D, SmoothTriplesSievedStepSpectralBoundAux.eZ M (r * 0)) = (D.card : ℂ) := by
      simp [SmoothTriplesSievedStepSpectralBoundAux.eZ_zero]
    rw [hlhs] at h0
    have hint : (D.card : ℤ) = SInt 0 := by exact_mod_cast h0
    exact_mod_cast hint.symm
  have hsplit_conv :
      (∑ ξ : ZMod M, Complex.normSq (fhat ξ) * (SInt ξ : ℝ)) =
        Complex.normSq (fhat 0) * (SInt 0 : ℝ) +
          ∑ ξ ∈ Finset.univ.erase (0 : ZMod M), Complex.normSq (fhat ξ) * (SInt ξ : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun ξ => Complex.normSq (fhat ξ) * (SInt ξ : ℝ))
      (Finset.mem_univ (0 : ZMod M))]
  have hsplit_pars :
      (∑ ξ : ZMod M, Complex.normSq (fhat ξ)) =
        Complex.normSq (fhat 0) +
          ∑ ξ ∈ Finset.univ.erase (0 : ZMod M), Complex.normSq (fhat ξ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun ξ => Complex.normSq (fhat ξ))
      (Finset.mem_univ (0 : ZMod M))]
  have hrest_le :
      (∑ ξ ∈ Finset.univ.erase (0 : ZMod M), Complex.normSq (fhat ξ) * (SInt ξ : ℝ)) ≤
        ((D.card : ℝ) / 2) * (∑ ξ ∈ Finset.univ.erase (0 : ZMod M), Complex.normSq (fhat ξ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    have hξne : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
    have hboundZ : 2 * SInt ξ ≤ (D.card : ℤ) :=
      SmoothTriplesSievedStepSpectralBoundAux.eigenvalue_bound M R hRpos hRM hRsq D hD hξne
    have hboundR : (SInt ξ : ℝ) ≤ (D.card : ℝ) / 2 := by
      have h2R : 2 * (SInt ξ : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hboundZ
      linarith
    have hnn : 0 ≤ Complex.normSq (fhat ξ) := Complex.normSq_nonneg _
    calc
      Complex.normSq (fhat ξ) * (SInt ξ : ℝ)
          ≤ Complex.normSq (fhat ξ) * ((D.card : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hboundR hnn
      _ = ((D.card : ℝ) / 2) * Complex.normSq (fhat ξ) := by ring
  have hsum_rest :
      (∑ ξ ∈ Finset.univ.erase (0 : ZMod M), Complex.normSq (fhat ξ)) =
        (M : ℝ) * (E.card : ℝ) - (E.card : ℝ) ^ 2 := by
    linarith [hparsevalR, hsplit_pars, hfhat0]
  have hmain_mul :
      (M : ℝ) * (∑ a ∈ E, ((D.filter (fun r => a + r ∈ E)).card : ℝ)) ≤
        (E.card : ℝ) ^ 2 * (D.card : ℝ) +
          ((D.card : ℝ) / 2) * ((M : ℝ) * (E.card : ℝ) - (E.card : ℝ) ^ 2) := by
    rw [hfhat0, hS0] at hsplit_conv
    rw [hsum_rest] at hrest_le
    linarith [hconvR, hsplit_conv, hrest_le]
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hDposR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDpos
  have hMDpos : (0 : ℝ) < (M : ℝ) * (D.card : ℝ) := mul_pos hMposR hDposR
  rw [div_le_iff₀ hMDpos]
  rw [SmoothTriplesSievedStepSpectralBoundAux.final_algebra (E.card : ℝ) (M : ℝ) (D.card : ℝ)
    hMposR.ne']
  rw [le_div_iff₀ hMposR]
  linarith only [hmain_mul]
