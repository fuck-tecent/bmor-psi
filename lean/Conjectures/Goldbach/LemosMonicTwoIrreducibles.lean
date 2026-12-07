import Mathlib

namespace LemosMonicGoldbach

private lemma zsqrtd_isDomain_of_neg {d : ℤ} (hd : d < 0) : IsDomain (Zsqrtd d) := by
  have hnz : NoZeroDivisors (Zsqrtd d) := by
    refine ⟨fun {x y} hxy => ?_⟩
    have hnorm : x.norm * y.norm = 0 := by
      have := congrArg Zsqrtd.norm hxy
      simpa [Zsqrtd.norm_mul] using this
    rcases mul_eq_zero.mp hnorm with hx | hy
    · left
      simp only [Zsqrtd.norm_def] at hx
      have hre2 : 0 ≤ x.re * x.re := mul_self_nonneg x.re
      have him2 : 0 ≤ x.im * x.im := mul_self_nonneg x.im
      have hdim : d * (x.im * x.im) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd.le him2
      have hre0 : x.re * x.re = 0 := by nlinarith
      have him0 : x.im * x.im = 0 := by nlinarith
      ext
      · exact mul_self_eq_zero.mp hre0
      · exact mul_self_eq_zero.mp him0
    · right
      simp only [Zsqrtd.norm_def] at hy
      have hre2 : 0 ≤ y.re * y.re := mul_self_nonneg y.re
      have him2 : 0 ≤ y.im * y.im := mul_self_nonneg y.im
      have hdim : d * (y.im * y.im) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd.le him2
      have hre0 : y.re * y.re = 0 := by nlinarith
      have him0 : y.im * y.im = 0 := by nlinarith
      ext
      · exact mul_self_eq_zero.mp hre0
      · exact mul_self_eq_zero.mp him0
  exact NoZeroDivisors.to_isDomain (Zsqrtd d)

private def evalZMod {d : ℤ} (m : ℕ) (s : ZMod m) (hs : s ^ 2 = (d : ZMod m)) :
    Zsqrtd d →+* ZMod m :=
  Zsqrtd.lift ⟨s, by simpa [sq] using hs⟩

private lemma exists_prime_ideal_over_prime {d : ℤ} {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hpd : ¬ (p : ℤ) ∣ d) :
    ∃ P : Ideal (Zsqrtd d), P.IsPrime ∧
      (1 : Zsqrtd d) ∉ P ∧
      ((p : ℕ) : Zsqrtd d) ∈ P ∧
      ((p : ℕ) : Zsqrtd d) ∉ P ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hsq : ∃ s : ZMod p, s ^ 2 = (d : ZMod p)
  · -- Split case: lift root mod p to mod p^2 via Hensel step
    obtain ⟨s, hs⟩ := hsq
    let φ : Zsqrtd d →+* ZMod p := evalZMod p s hs
    let P : Ideal (Zsqrtd d) := RingHom.ker φ
    have hP_prime : P.IsPrime := RingHom.ker_isPrime φ
    have h1_not : (1 : Zsqrtd d) ∉ P := by
      rw [RingHom.mem_ker, map_one]
      exact one_ne_zero
    have hp_mem : ((p : ℕ) : Zsqrtd d) ∈ P := by
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    -- Construct a ring hom Φ : Zsqrtd d →+* ZMod (p^2) that vanishes on P^2 but not on p
    have hs_ne : s ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hs
      have hd0 : (d : ZMod p) = 0 := hs.symm
      exact hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd0)
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have h2s_ne : (2 : ZMod p) * s ≠ 0 := mul_ne_zero h2_ne hs_ne
    let s0 : ℤ := (s.val : ℤ)
    have hs0_mod : (s0 : ZMod p) = s := by
      dsimp only [s0]
      simp
    have hdiv_p : (p : ℤ) ∣ s0 ^ 2 - d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hs0_mod, hs, sub_self]
    obtain ⟨m, hm⟩ := hdiv_p
    let inv2s : ℤ := (((2 : ZMod p) * s)⁻¹.val : ℤ)
    have hinv_mod : (inv2s : ZMod p) = ((2 : ZMod p) * s)⁻¹ := by
      dsimp only [inv2s]
      simp
    have hinv_eq : (p : ℤ) ∣ 2 * s0 * inv2s - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hs0_mod, hinv_mod, mul_inv_cancel₀ h2s_ne, sub_self]
    let s1 : ℤ := s0 - (p : ℤ) * m * inv2s
    have hs1_sq : ((s1 : ZMod (p ^ 2)) ^ 2) = (d : ZMod (p ^ 2)) := by
      have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣ s1 ^ 2 - d := by
        obtain ⟨k, hk⟩ := hinv_eq
        refine ⟨-m * k + (m * inv2s) ^ 2, ?_⟩
        dsimp only [s1]
        push_cast
        linear_combination hm - (p : ℤ) * m * hk
      have hz : ((s1 ^ 2 - d : ℤ) : ZMod (p ^ 2)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr hdiff
      push_cast at hz
      exact sub_eq_zero.mp hz
    let Φ : Zsqrtd d →+* ZMod (p ^ 2) := evalZMod (p ^ 2) (s1 : ZMod (p ^ 2)) hs1_sq
    let red : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
    have hcomp : red.comp Φ = φ := by
      apply Zsqrtd.hom_ext
      change red (Φ Zsqrtd.sqrtd) = φ Zsqrtd.sqrtd
      have hΦs : Φ Zsqrtd.sqrtd = (s1 : ZMod (p ^ 2)) := by
        change (Zsqrtd.lift ⟨(s1 : ZMod (p ^ 2)), _⟩) Zsqrtd.sqrtd = _
        simp
      have hφs : φ Zsqrtd.sqrtd = s := by
        change (Zsqrtd.lift ⟨s, _⟩) Zsqrtd.sqrtd = _
        simp
      rw [hΦs, hφs, map_intCast]
      dsimp only [s1]
      push_cast
      rw [ZMod.natCast_self, zero_mul, zero_mul, sub_zero, hs0_mod]
    have hΦ_P_dvd : ∀ x ∈ P, ∃ t : ZMod (p ^ 2), Φ x = (p : ZMod (p ^ 2)) * t := by
      intro x hx
      have hred0 : red (Φ x) = 0 := by
        change (red.comp Φ) x = 0
        rw [hcomp]
        exact hx
      have hval : p ∣ (Φ x).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        have h1 : ((Φ x).val : ZMod p) = red ((Φ x).val : ZMod (p ^ 2)) := (map_natCast red _).symm
        rw [h1, ZMod.natCast_zmod_val]
        exact hred0
      obtain ⟨t, ht⟩ := hval
      refine ⟨(t : ZMod (p ^ 2)), ?_⟩
      have hcast : ((Φ x).val : ZMod (p ^ 2)) = Φ x := ZMod.natCast_zmod_val (Φ x)
      rw [← hcast, ht]
      push_cast
      rfl
    have hΦ_P2 : ∀ x ∈ P ^ 2, Φ x = 0 := by
      intro x hx
      rw [sq] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        obtain ⟨ta, hta⟩ := hΦ_P_dvd a ha
        obtain ⟨tb, htb⟩ := hΦ_P_dvd b hb
        rw [map_mul, hta, htb]
        have hp2z : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
          have : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
          simpa [sq] using this
        calc
          (p : ZMod (p ^ 2)) * ta * ((p : ZMod (p ^ 2)) * tb)
              = ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (ta * tb) := by ring
          _ = 0 := by rw [hp2z, zero_mul]
      · intro a b ha hb
        rw [map_add, ha, hb, add_zero]
    refine ⟨P, hP_prime, h1_not, hp_mem, ?_⟩
    intro hp_in_P2
    have h0 := hΦ_P2 ((p : ℕ) : Zsqrtd d) hp_in_P2
    rw [map_natCast] at h0
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h0
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
    nlinarith
  · -- Inert case: P = Ideal.span {(p : Zsqrtd d)} is prime!
    let P : Ideal (Zsqrtd d) := Ideal.span {((p : ℕ) : Zsqrtd d)}
    have hmem_iff : ∀ x : Zsqrtd d, x ∈ P ↔ (p : ℤ) ∣ x.re ∧ (p : ℤ) ∣ x.im := by
      intro x
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨⟨y.re, ?_⟩, ⟨y.im, ?_⟩⟩
        · simp [mul_comm]
        · simp [mul_comm]
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        refine ⟨⟨a, b⟩, ?_⟩
        ext
        · simp [ha, mul_comm]
        · simp [hb, mul_comm]
    have hP_prime : P.IsPrime := by
      rw [Ideal.isPrime_iff]
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : Zsqrtd d) ∈ P := htop.symm ▸ Submodule.mem_top
        have hdvd := (hmem_iff 1).mp h1
        have hle : p ≤ 1 := Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp (by simpa using hdvd.1))
        omega
      · intro x y hxy
        have hxy' := (hmem_iff (x * y)).mp hxy
        by_contra hnot
        push Not at hnot
        have hx_ne : (x.re : ZMod p) ≠ 0 ∨ (x.im : ZMod p) ≠ 0 := by
          by_contra h0
          push Not at h0
          apply hnot.1
          rw [hmem_iff]
          exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0.1,
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0.2⟩
        have hy_ne : (y.re : ZMod p) ≠ 0 ∨ (y.im : ZMod p) ≠ 0 := by
          by_contra h0
          push Not at h0
          apply hnot.2
          rw [hmem_iff]
          exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0.1,
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0.2⟩
        have hnorm_zero : ((x.norm : ZMod p)) * ((y.norm : ZMod p)) = 0 := by
          have h1 : (p : ℤ) ∣ (x * y).norm := by
            simp only [Zsqrtd.norm_def]
            exact dvd_sub (dvd_mul_of_dvd_left hxy'.1 _)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxy'.2 d) _)
          rw [Zsqrtd.norm_mul] at h1
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
          simpa using this
        have hnorm_ne : ∀ z : Zsqrtd d, ((z.re : ZMod p) ≠ 0 ∨ (z.im : ZMod p) ≠ 0) →
            (z.norm : ZMod p) ≠ 0 := by
          intro z hz hzn
          simp only [Zsqrtd.norm_def, Int.cast_sub, Int.cast_mul] at hzn
          by_cases hzim : (z.im : ZMod p) = 0
          · rw [hzim, mul_zero, sub_zero] at hzn
            have hzre : (z.re : ZMod p) = 0 := mul_self_eq_zero.mp hzn
            rcases hz with h | h <;> contradiction
          · apply hsq
            refine ⟨(z.re : ZMod p) * (z.im : ZMod p)⁻¹, ?_⟩
            rw [mul_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 2 hzim)]
            rw [mul_assoc] at hzn
            have : (z.re : ZMod p) * (z.re : ZMod p) = (d : ZMod p) * ((z.im : ZMod p) * (z.im : ZMod p)) :=
              sub_eq_zero.mp hzn
            simpa [sq] using this
        exact mul_ne_zero (hnorm_ne x hx_ne) (hnorm_ne y hy_ne) hnorm_zero
    refine ⟨P, hP_prime, ?_, Ideal.subset_span (Set.mem_singleton _), ?_⟩
    · intro h1
      have hdvd := (hmem_iff 1).mp h1
      have hle : p ≤ 1 := Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp (by simpa using hdvd.1))
      omega
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨y, hy⟩
      have hre := congrArg Zsqrtd.re hy
      have hre' : (p : ℤ) = (p : ℤ) ^ 2 * y.re := by simpa [sq] using hre
      have hdvd : (p : ℤ) ^ 2 ∣ (p : ℤ) := ⟨y.re, hre'⟩
      have hnat : p ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hnat
      nlinarith

private lemma monic_comp_X_add_C_coeff_pred {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) (t : R) :
    (f.comp (Polynomial.X + Polynomial.C t)).coeff (f.natDegree - 1) =
      f.coeff (f.natDegree - 1) + (f.natDegree : R) * t := by
  let n : ℕ := f.natDegree
  have hfeq : f = Polynomial.X ^ n + f.eraseLead := by
    have := f.eraseLead_add_C_mul_X_pow
    rw [hf.leadingCoeff, map_one, one_mul] at this
    rw [add_comm] at this
    exact this.symm
  conv_lhs => rw [hfeq, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_add]
  have h1 : ((Polynomial.X + Polynomial.C t) ^ n).coeff (n - 1) = (n : R) * t := by
    rw [add_pow]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single (n - 1)]
    · have hsub : n - (n - 1) = 1 := by omega
      rw [hsub, pow_one, mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul,
        Polynomial.coeff_X_pow_mul', ite_eq_left (by omega), Nat.sub_self, Polynomial.coeff_C_zero,
        Nat.choose_symm (by omega), Nat.choose_one_right]
      ring
    · intro k hk hkne
      have hklt : k < n + 1 := Finset.mem_range.mp hk
      rw [mul_assoc, ← map_pow, ← Polynomial.C_eq_natCast, ← map_mul,
        Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · have hne : n - 1 - k ≠ 0 := by omega
        rw [Polynomial.coeff_C_of_ne_zero hne]
      · rfl
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have h2 : (f.eraseLead.comp (Polynomial.X + Polynomial.C t)).coeff (n - 1) =
      f.coeff (n - 1) := by
    have hdeg_er : f.eraseLead.natDegree ≤ n - 1 := by
      by_cases her : f.eraseLead = 0
      · rw [her, Polynomial.natDegree_zero]; omega
      · have hlt' : f.eraseLead.natDegree < n := by
          have := Polynomial.degree_eraseLead_lt (hf.ne_zero)
          rw [Polynomial.degree_eq_natDegree her, Polynomial.degree_eq_natDegree hf.ne_zero] at this
          exact_mod_cast this
        omega
    rw [Polynomial.comp_eq_sum_left]
    rw [Polynomial.sum_def]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    by_cases hmem : n - 1 ∈ f.eraseLead.support
    · rw [Finset.sum_eq_single (n - 1)]
      · rw [Polynomial.coeff_C_mul]
        have hlead : ((Polynomial.X + Polynomial.C t) ^ (n - 1)).coeff (n - 1) = 1 := by
          have hm : ((Polynomial.X + Polynomial.C t) ^ (n - 1)).Monic :=
            (Polynomial.monic_X_add_C t).pow (n - 1)
          have hd : ((Polynomial.X + Polynomial.C t) ^ (n - 1)).natDegree = n - 1 := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          simpa [hd] using hm.coeff_natDegree
        rw [hlead, mul_one, Polynomial.eraseLead_coeff_of_ne _ (by omega)]
      · intro k hk hkne
        have hkle : k ≤ n - 1 := le_trans (Polynomial.le_natDegree_of_mem_supp k hk) hdeg_er
        have hklt : k < n - 1 := lt_of_le_of_ne hkle hkne
        rw [Polynomial.coeff_C_mul]
        have hzero : ((Polynomial.X + Polynomial.C t) ^ k).coeff (n - 1) = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          exact hklt
        rw [hzero, mul_zero]
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · have her0 : f.eraseLead.coeff (n - 1) = 0 :=
          Polynomial.notMem_support_iff.mp hmem
        rw [Polynomial.eraseLead_coeff_of_ne _ (by omega)] at her0
        exact her0.symm
      · intro k hk
        have hkle : k ≤ n - 1 := le_trans (Polynomial.le_natDegree_of_mem_supp k hk) hdeg_er
        have hkne : k ≠ n - 1 := fun h => hmem (h ▸ hk)
        have hklt : k < n - 1 := lt_of_le_of_ne hkle hkne
        rw [Polynomial.coeff_C_mul]
        have hzero : ((Polynomial.X + Polynomial.C t) ^ k).coeff (n - 1) = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          exact hklt
        rw [hzero, mul_zero]
  rw [← hfeq]
  change ((Polynomial.X + Polynomial.C t) ^ n).coeff (n - 1) +
      (f.eraseLead.comp (Polynomial.X + Polynomial.C t)).coeff (n - 1) =
    f.coeff (n - 1) + (n : R) * t
  rw [h1, h2, add_comm]

private lemma eisenstein_monic_shift_split {d : ℤ} (hd : d < 0)
    (f : Polynomial (Zsqrtd d)) (hf : f.Monic) (hdeg : 2 ≤ f.natDegree) :
    ∃ g h : Polynomial (Zsqrtd d), g.Monic ∧ h.Monic ∧
      Irreducible g ∧ Irreducible h ∧ f = g + h := by
  let _ : IsDomain (Zsqrtd d) := zsqrtd_isDomain_of_neg hd
  let n : ℕ := f.natDegree
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (d.natAbs + n + 3)
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hp2 : 2 < p := by omega
  have hq2 : 2 < q := by omega
  have hpd : ¬ (p : ℤ) ∣ d := by
    intro hdiv
    have hnat : p ∣ d.natAbs := Int.natCast_dvd.mp hdiv
    have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr (by omega)
    have hle : p ≤ d.natAbs := Nat.le_of_dvd hpos hnat
    omega
  have hqd : ¬ (q : ℤ) ∣ d := by
    intro hdiv
    have hnat : q ∣ d.natAbs := Int.natCast_dvd.mp hdiv
    have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr (by omega)
    have hle : q ≤ d.natAbs := Nat.le_of_dvd hpos hnat
    omega
  obtain ⟨P, hP_prime, hP_1, hP_p, hP_p2⟩ := exists_prime_ideal_over_prime hp hp2 hpd
  obtain ⟨Q, hQ_prime, hQ_1, hQ_q, hQ_q2⟩ := exists_prime_ideal_over_prime hq hq2 hqd
  -- Choose shift t so that (f.comp (X + C t)).coeff (n - 1) - 1 is divisible by p
  have hcop_pn : IsCoprime (p : ℤ) (n : ℤ) := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    apply (hp_int.irreducible.coprime_iff_not_dvd).mpr
    intro hdiv
    have hnat : p ∣ n := Int.natCast_dvd_natCast.mp hdiv
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hnat
    omega
  obtain ⟨rn, sn, hrsn⟩ := hcop_pn
  -- rn * p + sn * n = 1
  let t : Zsqrtd d := (sn : Zsqrtd d) * (1 - f.coeff (n - 1))
  let ft : Polynomial (Zsqrtd d) := f.comp (Polynomial.X + Polynomial.C t)
  have hft_monic : ft.Monic := hf.comp (Polynomial.monic_X_add_C t) (by simp)
  have hft_deg : ft.natDegree = n := by
    dsimp only [ft]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hft_pred : ((p : ℕ) : Zsqrtd d) ∣ ft.coeff (n - 1) - 1 := by
    have hc := monic_comp_X_add_C_coeff_pred hf (by omega) t
    change ft.coeff (n - 1) = f.coeff (n - 1) + (n : Zsqrtd d) * t at hc
    rw [hc]
    have hrsn' : (rn : Zsqrtd d) * ((p : ℕ) : Zsqrtd d) + (sn : Zsqrtd d) * (n : Zsqrtd d) = 1 := by
      exact_mod_cast hrsn
    refine ⟨-(rn : Zsqrtd d) * (1 - f.coeff (n - 1)), ?_⟩
    dsimp only [t]
    linear_combination (1 - f.coeff (n - 1)) * hrsn'
  -- Bezout identities for (p, q) and (p^2, q^2)
  have hcop_pq : IsCoprime (p : ℤ) (q : ℤ) := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    apply (hp_int.irreducible.coprime_iff_not_dvd).mpr
    intro hdiv
    have hnat : p ∣ q := Int.natCast_dvd_natCast.mp hdiv
    rcases hq.eq_one_or_self_of_dvd p hnat with h1 | h2
    · exact hp.ne_one h1
    · omega
  obtain ⟨u, v, huv⟩ := hcop_pq
  let u2 : ℤ := u ^ 2 * (u * (p : ℤ) + 3 * v * (q : ℤ))
  let v2 : ℤ := v ^ 2 * (3 * u * (p : ℤ) + v * (q : ℤ))
  have huv2 : u2 * (p : ℤ) ^ 2 + v2 * (q : ℤ) ^ 2 = 1 := by
    dsimp only [u2, v2]
    linear_combination ((u * (p : ℤ) + v * (q : ℤ)) ^ 2 + (u * (p : ℤ) + v * (q : ℤ)) + 1) * huv
  have huv' : (u : Zsqrtd d) * ((p : ℕ) : Zsqrtd d) + (v : Zsqrtd d) * ((q : ℕ) : Zsqrtd d) = 1 := by
    exact_mod_cast huv
  have huv2' : (u2 : Zsqrtd d) * (((p : ℕ) : Zsqrtd d) ^ 2) +
      (v2 : Zsqrtd d) * (((q : ℕ) : Zsqrtd d) ^ 2) = 1 := by
    exact_mod_cast huv2
  let b₀ : Zsqrtd d := ((p : ℕ) : Zsqrtd d) * ((v2 : Zsqrtd d) * ((q : ℕ) : Zsqrtd d) ^ 2) +
    (ft.coeff 0 - ((q : ℕ) : Zsqrtd d)) * ((u2 : Zsqrtd d) * ((p : ℕ) : Zsqrtd d) ^ 2)
  let c₀ : Zsqrtd d := ft.coeff 0 - b₀
  let b : ℕ → Zsqrtd d := fun k =>
    if k = 0 then b₀
    else if k = n then 1
    else if k = n - 1 then ft.coeff (n - 1) - 1
    else if k < n then ((p : ℕ) : Zsqrtd d) * (u : Zsqrtd d) * ft.coeff k
    else 0
  let c : ℕ → Zsqrtd d := fun k =>
    if k = 0 then c₀
    else if k = n - 1 then 1
    else if k < n - 1 then ((q : ℕ) : Zsqrtd d) * (v : Zsqrtd d) * ft.coeff k
    else 0
  let gt : Polynomial (Zsqrtd d) := ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (b k)
  let ht : Polynomial (Zsqrtd d) := ∑ k ∈ Finset.range n, Polynomial.monomial k (c k)
  have hgt_coeff : ∀ k : ℕ, gt.coeff k = b k := by
    intro k
    dsimp only [gt]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    by_cases hkn : k ≤ n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
      · intro hk'; exact absurd (Finset.mem_range.mpr (by omega)) hk'
    · rw [Finset.sum_eq_zero]
      · dsimp only [b]
        have h1 : k ≠ 0 := by omega
        have h2 : k ≠ n := by omega
        have h3 : k ≠ n - 1 := by omega
        have h4 : ¬ k < n := by omega
        simp [h1, h2, h3, h4]
      · intro j hj
        have hjlt : j < n + 1 := Finset.mem_range.mp hj
        have hne : j ≠ k := by omega
        simp [Polynomial.coeff_monomial, hne]
  have hht_coeff : ∀ k : ℕ, ht.coeff k = c k := by
    intro k
    dsimp only [ht]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    by_cases hkn : k < n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
      · intro hk'; exact absurd (Finset.mem_range.mpr hkn) hk'
    · rw [Finset.sum_eq_zero]
      · dsimp only [c]
        have h1 : k ≠ 0 := by omega
        have h2 : k ≠ n - 1 := by omega
        have h3 : ¬ k < n - 1 := by omega
        simp [h1, h2, h3]
      · intro j hj
        have hjlt : j < n := Finset.mem_range.mp hj
        have hne : j ≠ k := by omega
        simp [Polynomial.coeff_monomial, hne]
  have hgt_natDeg : gt.natDegree = n := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; rw [hgt_coeff]; dsimp only [b]
      have h1 : k ≠ 0 := by omega
      have h2 : k ≠ n := by omega
      have h3 : k ≠ n - 1 := by omega
      have h4 : ¬ k < n := by omega
      simp [h1, h2, h3, h4]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hgt_coeff]; dsimp only [b]
      have hn0 : n ≠ 0 := by omega
      simp [hn0]
  have hht_natDeg : ht.natDegree = n - 1 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; rw [hht_coeff]; dsimp only [c]
      have h1 : k ≠ 0 := by omega
      have h2 : k ≠ n - 1 := by omega
      have h3 : ¬ k < n - 1 := by omega
      simp [h1, h2, h3]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hht_coeff]; dsimp only [c]
      have hn1 : n - 1 ≠ 0 := by omega
      simp [hn1]
  have hgt_monic : gt.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hgt_natDeg, hgt_coeff]
    dsimp only [b]
    have hn0 : n ≠ 0 := by omega
    simp [hn0]
  have hht_monic : ht.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hht_natDeg, hht_coeff]
    dsimp only [c]
    have hn1 : n - 1 ≠ 0 := by omega
    simp [hn1]
  have hgt_irr : Irreducible gt := by
    apply Polynomial.irreducible_of_eisenstein_criterion hP_prime
    · rw [hgt_monic.leadingCoeff]; exact hP_1
    · intro k hk
      rw [Polynomial.degree_eq_natDegree hgt_monic.ne_zero, hgt_natDeg] at hk
      have hklt : k < n := by exact_mod_cast hk
      rw [hgt_coeff]; dsimp only [b]
      by_cases hk0 : k = 0
      · simp only [hk0, ite_true]
        have hpdvd : ((p : ℕ) : Zsqrtd d) ∣ b₀ := by
          refine ⟨(v2 : Zsqrtd d) * ((q : ℕ) : Zsqrtd d) ^ 2 +
            (ft.coeff 0 - ((q : ℕ) : Zsqrtd d)) * ((u2 : Zsqrtd d) * ((p : ℕ) : Zsqrtd d)), ?_⟩
          dsimp only [b₀]; ring
        obtain ⟨w, hw⟩ := hpdvd
        rw [hw]
        exact P.mul_mem_right w hP_p
      · by_cases hkpred : k = n - 1
        · have hn10 : n - 1 ≠ 0 := by omega
          have hn1n : n - 1 ≠ n := by omega
          simp only [hkpred, hn10, hn1n, ite_false, ite_true]
          obtain ⟨w, hw⟩ := hft_pred
          rw [hw]
          exact P.mul_mem_right w hP_p
        · have hkn : k ≠ n := by omega
          simp only [hk0, ite_false, hkn, hkpred, hklt, ite_true]
          have : ((p : ℕ) : Zsqrtd d) * (u : Zsqrtd d) * ft.coeff k =
              ((p : ℕ) : Zsqrtd d) * ((u : Zsqrtd d) * ft.coeff k) := by ring
          rw [this]
          exact P.mul_mem_right _ hP_p
    · rw [Polynomial.degree_eq_natDegree hgt_monic.ne_zero, hgt_natDeg]
      exact_mod_cast (show 0 < n by omega)
    · rw [hgt_coeff]; dsimp only [b]; simp only [ite_true]
      intro hb0_P2
      have hdiff_P2 : b₀ - ((p : ℕ) : Zsqrtd d) ∈ P ^ 2 := by
        have hmul : b₀ - ((p : ℕ) : Zsqrtd d) =
            ((p : ℕ) : Zsqrtd d) ^ 2 *
              (-((p : ℕ) : Zsqrtd d) * (u2 : Zsqrtd d) +
                (ft.coeff 0 - ((q : ℕ) : Zsqrtd d)) * (u2 : Zsqrtd d)) := by
          dsimp only [b₀]
          linear_combination ((p : ℕ) : Zsqrtd d) * huv2'
        rw [hmul, sq, sq]
        have hp2_in : ((p : ℕ) : Zsqrtd d) * ((p : ℕ) : Zsqrtd d) ∈ P * P :=
          Submodule.mul_mem_mul hP_p hP_p
        exact (P * P).mul_mem_right _ hp2_in
      have hp_in_P2 : ((p : ℕ) : Zsqrtd d) ∈ P ^ 2 := by
        have hsub := (P ^ 2).sub_mem hb0_P2 hdiff_P2
        simpa using hsub
      exact hP_p2 hp_in_P2
    · exact hgt_monic.isPrimitive
  have hht_irr : Irreducible ht := by
    apply Polynomial.irreducible_of_eisenstein_criterion hQ_prime
    · rw [hht_monic.leadingCoeff]; exact hQ_1
    · intro k hk
      rw [Polynomial.degree_eq_natDegree hht_monic.ne_zero, hht_natDeg] at hk
      have hklt : k < n - 1 := by exact_mod_cast hk
      rw [hht_coeff]; dsimp only [c]
      by_cases hk0 : k = 0
      · simp only [hk0, ite_true]
        have hqdvd : ((q : ℕ) : Zsqrtd d) ∣ c₀ := by
          have hq2_sub : ((q : ℕ) : Zsqrtd d) ^ 2 ∣ c₀ - ((q : ℕ) : Zsqrtd d) := by
            refine ⟨(ft.coeff 0 - ((q : ℕ) : Zsqrtd d)) * (v2 : Zsqrtd d) -
              ((p : ℕ) : Zsqrtd d) * (v2 : Zsqrtd d), ?_⟩
            dsimp only [c₀, b₀]
            linear_combination -(ft.coeff 0 - ((q : ℕ) : Zsqrtd d)) * huv2'
          have hq_sub : ((q : ℕ) : Zsqrtd d) ∣ c₀ - ((q : ℕ) : Zsqrtd d) :=
            dvd_trans ⟨((q : ℕ) : Zsqrtd d), by ring⟩ hq2_sub
          have hadd := dvd_add hq_sub (dvd_refl ((q : ℕ) : Zsqrtd d))
          simpa using hadd
        obtain ⟨w, hw⟩ := hqdvd
        rw [hw]
        exact Q.mul_mem_right w hQ_q
      · have hkpred : k ≠ n - 1 := by omega
        simp only [hk0, ite_false, hkpred, hklt, ite_true]
        have : ((q : ℕ) : Zsqrtd d) * (v : Zsqrtd d) * ft.coeff k =
            ((q : ℕ) : Zsqrtd d) * ((v : Zsqrtd d) * ft.coeff k) := by ring
        rw [this]
        exact Q.mul_mem_right _ hQ_q
    · rw [Polynomial.degree_eq_natDegree hht_monic.ne_zero, hht_natDeg]
      exact_mod_cast (show 0 < n - 1 by omega)
    · rw [hht_coeff]; dsimp only [c]; simp only [ite_true]
      intro hc0_Q2
      have hdiff_Q2 : c₀ - ((q : ℕ) : Zsqrtd d) ∈ Q ^ 2 := by
        have hmul : c₀ - ((q : ℕ) : Zsqrtd d) =
            ((q : ℕ) : Zsqrtd d) ^ 2 *
              ((ft.coeff 0 - ((q : ℕ) : Zsqrtd d)) * (v2 : Zsqrtd d) -
                ((p : ℕ) : Zsqrtd d) * (v2 : Zsqrtd d)) := by
          dsimp only [c₀, b₀]
          linear_combination -(ft.coeff 0 - ((q : ℕ) : Zsqrtd d)) * huv2'
        rw [hmul, sq, sq]
        have hq2_in : ((q : ℕ) : Zsqrtd d) * ((q : ℕ) : Zsqrtd d) ∈ Q * Q :=
          Submodule.mul_mem_mul hQ_q hQ_q
        exact (Q * Q).mul_mem_right _ hq2_in
      have hq_in_Q2 : ((q : ℕ) : Zsqrtd d) ∈ Q ^ 2 := by
        have hsub := (Q ^ 2).sub_mem hc0_Q2 hdiff_Q2
        simpa using hsub
      exact hQ_q2 hq_in_Q2
    · exact hht_monic.isPrimitive
  have hsum_t : ft = gt + ht := by
    refine Polynomial.ext (fun k => ?_)
    rw [Polynomial.coeff_add, hgt_coeff, hht_coeff]
    dsimp only [b, c]
    by_cases hk0 : k = 0
    · simp [hk0, c₀]
    · by_cases hkn : k = n
      · have hn0 : n ≠ 0 := by omega
        have hn1 : n ≠ n - 1 := by omega
        have hn1' : ¬ n < n - 1 := by omega
        simp only [hkn, hn0, hn1, hn1', ite_false, ite_true, add_zero]
        rw [← hft_deg]
        exact hft_monic.coeff_natDegree
      · by_cases hkpred : k = n - 1
        · have hn10 : n - 1 ≠ 0 := by omega
          have hn1n : n - 1 ≠ n := by omega
          simp only [hkpred, hn10, hn1n, ite_false, ite_true]
          ring
        · by_cases hklt : k < n - 1
          · have hkltn : k < n := by omega
            simp only [hk0, ite_false, hkn, hkpred, hkltn, hklt, ite_true]
            linear_combination -ft.coeff k * huv'
          · have hgt_n : ¬ k < n := by omega
            simp only [hk0, ite_false, hkn, hkpred, hgt_n, hklt, add_zero]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (show ft.natDegree < k by rw [hft_deg]; omega)
  -- Unshift back by X - C t
  let τ : Polynomial (Zsqrtd d) ≃+* Polynomial (Zsqrtd d) :=
    { toFun := fun P => P.comp (Polynomial.X - Polynomial.C t)
      invFun := fun P => P.comp (Polynomial.X + Polynomial.C t)
      left_inv := fun P => by
        dsimp only
        rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
          show Polynomial.X + Polynomial.C t - Polynomial.C t = Polynomial.X by ring,
          Polynomial.comp_X]
      right_inv := fun P => by
        dsimp only
        rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          show Polynomial.X - Polynomial.C t + Polynomial.C t = Polynomial.X by ring,
          Polynomial.comp_X]
      map_mul' := fun P₁ P₂ => Polynomial.mul_comp P₁ P₂ _
      map_add' := fun _ _ => Polynomial.add_comp }
  refine ⟨τ gt, τ ht, ?_, ?_, ?_, ?_, ?_⟩
  · exact hgt_monic.comp (Polynomial.monic_X_sub_C t) (by simp)
  · exact hht_monic.comp (Polynomial.monic_X_sub_C t) (by simp)
  · exact (MulEquiv.irreducible_iff τ.toMulEquiv).mpr hgt_irr
  · exact (MulEquiv.irreducible_iff τ.toMulEquiv).mpr hht_irr
  · rw [← map_add, ← hsum_t]
    exact (τ.right_inv f).symm

end LemosMonicGoldbach

theorem Conjectures.Goldbach.LemosMonicTwoIrreducibles : (by
    classical
    exact ∀ (d : ℤ), d < 0 → d ≠ 0 → d % 4 ≠ 1 → Squarefree d.natAbs →
      ∀ f : Polynomial (Zsqrtd d), f.Monic → 2 ≤ f.natDegree →
        ∃ g h : Polynomial (Zsqrtd d), g.Monic ∧ h.Monic ∧
          Irreducible g ∧ Irreducible h ∧ f = g + h) := by
  intro d hd _ _ _ f hf hdeg
  exact LemosMonicGoldbach.eisenstein_monic_shift_split hd f hf hdeg
