import Mathlib

namespace QuadraticFieldsPrimitiveOrderLayersAux

private noncomputable def phiNat (n a : ℕ) : ℕ :=
  ((Polynomial.cyclotomic n ℤ).eval (a : ℤ)).natAbs

private lemma sum_range_mul_geom (r j m : ℕ) :
    (∑ t ∈ Finset.range (j * m), r ^ t) =
      (∑ t ∈ Finset.range j, r ^ t) * (∑ s ∈ Finset.range m, r ^ (j * s)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pow_add, mul_comm]

private lemma sigma_prime_pow_eq {r : ℕ} (hr : r.Prime) (e : ℕ) :
    (r ^ e).divisors.sum id = ∑ i ∈ Finset.range (e + 1), r ^ i := by
  have hdiv : (r ^ e).divisors = (Finset.range (e + 1)).image (fun i => r ^ i) := by
    ext d
    simp only [Nat.mem_divisors_prime_pow hr, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩
  rw [hdiv, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => rfl
  · intro i _ j _ hij
    exact Nat.pow_right_injective hr.two_le hij

private lemma sigma_prime_pow_dvd_of_dvd {r j e : ℕ} (hr : r.Prime) (hj : 0 < j)
    (hje : j ∣ e + 1) :
    (r ^ (j - 1)).divisors.sum id ∣ (r ^ e).divisors.sum id := by
  rcases hje with ⟨m, hm⟩
  rw [sigma_prime_pow_eq hr (j - 1), sigma_prime_pow_eq hr e, Nat.sub_add_cancel hj, hm,
    sum_range_mul_geom]
  exact dvd_mul_right _ _

private lemma sigma_prime_pow_dvd_twice_self {N r : ℕ} (hN : N.Perfect) (hr : r ∈ N.primeFactors) :
    (r ^ (N.factorization r)).divisors.sum id ∣ 2 * N := by
  have hNpos : 0 < N := hN.2
  have hN0 : N ≠ 0 := hNpos.ne'
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  set e := N.factorization r
  set M := N / r ^ e
  have hpow_dvd : r ^ e ∣ N := Nat.ordProj_dvd N r
  have hmul : r ^ e * M = N := Nat.mul_div_cancel' hpow_dvd
  have hcop : Nat.Coprime (r ^ e) M := (Nat.coprime_ordCompl hrp hN0).pow_left e
  have hsig_mul :
      ArithmeticFunction.sigma 1 N =
        ArithmeticFunction.sigma 1 (r ^ e) * ArithmeticFunction.sigma 1 M := by
    rw [← hmul]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsig_eq : ∀ n : ℕ, ArithmeticFunction.sigma 1 n = n.divisors.sum id := by
    intro n
    simp [ArithmeticFunction.sigma_apply]
  have hsigN : N.divisors.sum id = 2 * N := by
    have h1 : ∑ i ∈ N.divisors, i = ∑ i ∈ N.properDivisors, i + N :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    have h2 : ∑ i ∈ N.properDivisors, i = N := hN.1
    change (∑ i ∈ N.divisors, i) = 2 * N
    omega
  rw [hsig_eq, hsig_eq, hsig_eq, hsigN] at hsig_mul
  exact ⟨M.divisors.sum id, hsig_mul⟩

private lemma phiNat_dvd_geom_sum {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a) :
    phiNat n a ∣ ∑ i ∈ Finset.range n, a ^ i := by
  have hprod : ∏ i ∈ n.divisors, Polynomial.cyclotomic i ℤ = Polynomial.X ^ n - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega) ℤ
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hnmem : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  have hne : (1 : ℕ) ≠ n := by omega
  have h1mem' : 1 ∈ n.divisors.erase n := Finset.mem_erase.mpr ⟨hne, h1mem⟩
  have hfac :
      Polynomial.X ^ n - (1 : Polynomial ℤ) =
        Polynomial.cyclotomic n ℤ *
          (Polynomial.cyclotomic 1 ℤ *
            ∏ i ∈ (n.divisors.erase n).erase 1, Polynomial.cyclotomic i ℤ) := by
    rw [← hprod, ← Finset.mul_prod_erase _ _ hnmem, ← Finset.mul_prod_erase _ _ h1mem']
  have heval := congrArg (Polynomial.eval (a : ℤ)) hfac
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.cyclotomic_one] at heval
  have hgeom : (∑ i ∈ Finset.range n, (a : ℤ) ^ i) * ((a : ℤ) - 1) = (a : ℤ) ^ n - 1 :=
    geom_sum_mul (a : ℤ) n
  have hsub_ne : (a : ℤ) - 1 ≠ 0 := by omega
  have hdvdZ : (Polynomial.cyclotomic n ℤ).eval (a : ℤ) ∣ ∑ i ∈ Finset.range n, (a : ℤ) ^ i := by
    refine ⟨(∏ i ∈ (n.divisors.erase n).erase 1, Polynomial.cyclotomic i ℤ).eval (a : ℤ), ?_⟩
    apply mul_right_cancel₀ hsub_ne
    rw [hgeom, heval]
    ring
  have hcast : ((∑ i ∈ Finset.range n, a ^ i : ℕ) : ℤ) = ∑ i ∈ Finset.range n, (a : ℤ) ^ i := by
    push_cast
    rfl
  rw [← hcast] at hdvdZ
  have hnat := Int.natAbs_dvd_natAbs.mpr hdvdZ
  rw [Int.natAbs_natCast] at hnat
  exact hnat

private lemma phiNat_dvd_pow_sub_one_int {n a : ℕ} (hn : 0 < n) :
    (Polynomial.cyclotomic n ℤ).eval (a : ℤ) ∣ (a : ℤ) ^ n - 1 := by
  have hprod : ∏ i ∈ n.divisors, Polynomial.cyclotomic i ℤ = Polynomial.X ^ n - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  have hnmem : n ∈ n.divisors := Nat.mem_divisors_self n hn.ne'
  have hfac :
      Polynomial.X ^ n - (1 : Polynomial ℤ) =
        Polynomial.cyclotomic n ℤ * ∏ i ∈ n.divisors.erase n, Polynomial.cyclotomic i ℤ := by
    rw [← hprod, ← Finset.mul_prod_erase _ _ hnmem]
  have heval := congrArg (Polynomial.eval (a : ℤ)) hfac
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul] at heval
  exact ⟨_, heval⟩

private lemma eval_map_intCast (q a : ℕ) (p : Polynomial ℤ) :
    (Polynomial.map (Int.castRingHom (ZMod q)) p).eval (a : ZMod q) =
      ((p.eval (a : ℤ) : ℤ) : ZMod q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp [Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂]
  | monomial n c =>
    simp [Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma eval_cyclotomic_zmod_zero {q n a : ℕ} (hq : q ∣ phiNat n a) :
    (Polynomial.cyclotomic n (ZMod q)).eval (a : ZMod q) = 0 := by
  have hZ : (q : ℤ) ∣ (Polynomial.cyclotomic n ℤ).eval (a : ℤ) :=
    Int.natCast_dvd.mpr hq
  have hcast0 : (((Polynomial.cyclotomic n ℤ).eval (a : ℤ) : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hZ
  have hmap :
      Polynomial.map (Int.castRingHom (ZMod q)) (Polynomial.cyclotomic n ℤ) =
        Polynomial.cyclotomic n (ZMod q) :=
    Polynomial.map_cyclotomic_int n (ZMod q)
  rw [← hmap, eval_map_intCast, hcast0]

private lemma orderOf_eq_of_dvd_phiNat_not_dvd {q n a : ℕ} (hq : q.Prime) (hn : 0 < n)
    (hphi : q ∣ phiNat n a) (hndvd : ¬ q ∣ n) :
    orderOf (a : ZMod q) = n := by
  have : Fact q.Prime := ⟨hq⟩
  have hroot : (Polynomial.cyclotomic n (ZMod q)).eval (a : ZMod q) = 0 :=
    eval_cyclotomic_zmod_zero hphi
  have hpow1 : (a : ZMod q) ^ n = 1 := by
    obtain ⟨c, hc⟩ := phiNat_dvd_pow_sub_one_int (a := a) hn
    have hZ : (q : ℤ) ∣ (a : ℤ) ^ n - 1 := dvd_trans (Int.natCast_dvd.mpr hphi) ⟨c, hc⟩
    have h0 : (((a : ℤ) ^ n - 1 : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hZ
    push_cast at h0
    exact sub_eq_zero.mp h0
  set d := orderOf (a : ZMod q)
  have hd_dvd : d ∣ n := orderOf_dvd_of_pow_eq_one hpow1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
  by_contra hne
  have hsub : d.divisors ⊆ n.divisors.erase n := by
    intro x hx
    rw [Finset.mem_erase, Nat.mem_divisors]
    rw [Nat.mem_divisors] at hx
    refine ⟨?_, dvd_trans hx.1 hd_dvd, hn.ne'⟩
    intro hxn
    subst hxn
    exact hne (Nat.dvd_antisymm hd_dvd hx.1)
  have hprod_n :
      ∏ i ∈ n.divisors, Polynomial.cyclotomic i (ZMod q) = Polynomial.X ^ n - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn (ZMod q)
  have hprod_d :
      ∏ i ∈ d.divisors, Polynomial.cyclotomic i (ZMod q) = Polynomial.X ^ d - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos (ZMod q)
  have hnmem : n ∈ n.divisors := Nat.mem_divisors_self n hn.ne'
  have hfac :
      Polynomial.X ^ n - (1 : Polynomial (ZMod q)) =
        Polynomial.cyclotomic n (ZMod q) * (Polynomial.X ^ d - 1) *
          ∏ i ∈ (n.divisors.erase n) \ d.divisors, Polynomial.cyclotomic i (ZMod q) := by
    rw [← hprod_n, ← Finset.mul_prod_erase _ _ hnmem, ← Finset.prod_sdiff hsub, hprod_d]
    ring
  have hdvd_cyc : Polynomial.X - Polynomial.C (a : ZMod q) ∣ Polynomial.cyclotomic n (ZMod q) :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  have hroot_d : (Polynomial.X ^ d - (1 : Polynomial (ZMod q))).eval (a : ZMod q) = 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [pow_orderOf_eq_one, sub_self]
  have hdvd_d : Polynomial.X - Polynomial.C (a : ZMod q) ∣ Polynomial.X ^ d - 1 :=
    Polynomial.dvd_iff_isRoot.mpr hroot_d
  rcases hdvd_cyc with ⟨P1, hP1⟩
  rcases hdvd_d with ⟨P2, hP2⟩
  set R := P1 * P2 * ∏ i ∈ (n.divisors.erase n) \ d.divisors, Polynomial.cyclotomic i (ZMod q)
  have hsq :
      Polynomial.X ^ n - (1 : Polynomial (ZMod q)) =
        (Polynomial.X - Polynomial.C (a : ZMod q)) ^ 2 * R := by
    rw [hfac, hP1, hP2]
    ring
  have hder := congrArg Polynomial.derivative hsq
  simp only [Polynomial.derivative_sub, Polynomial.derivative_one,
    sub_zero, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_C] at hder
  have hev := congrArg (Polynomial.eval (a : ZMod q)) hder
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_sub, sub_self,
    zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 2 - 1 ≠ 0),
    mul_zero, zero_mul, add_zero, mul_one] at hev
  have ha0 : (a : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hpow1
    exact zero_ne_one hpow1
  have hapow0 : (a : ZMod q) ^ (n - 1) ≠ 0 := pow_ne_zero _ ha0
  have hn0 : (n : ZMod q) = 0 := (mul_eq_zero.mp hev).resolve_right hapow0
  exact hndvd ((ZMod.natCast_eq_zero_iff n q).mp hn0)

private lemma orderOf_eq_ordCompl_of_dvd_phiNat {q n a : ℕ} (hq : q.Prime) (hn : 0 < n)
    (hphi : q ∣ phiNat n a) :
    orderOf (a : ZMod q) = n / q ^ (n.factorization q) := by
  have : Fact q.Prime := ⟨hq⟩
  set k := n.factorization q
  set m := n / q ^ k
  have hmul : q ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
  have hqm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn.ne'
  have : NeZero (m : ZMod q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have hroot_n : (Polynomial.cyclotomic n (ZMod q)).IsRoot (a : ZMod q) :=
    eval_cyclotomic_zmod_zero hphi
  rw [← hmul] at hroot_n
  have hprim : IsPrimitiveRoot (a : ZMod q) m :=
    (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p := q) (k := k) (m := m)).mp hroot_n
  exact hprim.eq_orderOf.symm

private lemma dvd_prime_le_of_dvd_phiNat_and_self {q n a : ℕ} (hq : q.Prime) (hn : 0 < n)
    (hphi : q ∣ phiNat n a) :
    ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q := by
  have : Fact q.Prime := ⟨hq⟩
  set k := n.factorization q
  set m := n / q ^ k
  have hmul : q ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, mul_zero] at hmul; omega)
  have hord : orderOf (a : ZMod q) = m := orderOf_eq_ordCompl_of_dvd_phiNat hq hn hphi
  have ha0 : (a : ZMod q) ≠ 0 := by
    intro h0
    have hpow1 : (a : ZMod q) ^ m = 1 := hord ▸ pow_orderOf_eq_one (a : ZMod q)
    rw [h0, zero_pow hm_pos.ne'] at hpow1
    exact zero_ne_one hpow1
  have hmdvd : m ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one ha0
  have hm_lt : m < q := by
    have hle : m ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hmdvd
    have := hq.two_le
    omega
  intro p hp hpn
  rw [← hmul] at hpn
  rcases hp.dvd_mul.mp hpn with h1 | h2
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1))
  · exact le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd hm_pos h2) hm_lt)

private lemma pow_one_add_mul_modEq (q t i : ℕ) :
    (1 + q * t) ^ i ≡ 1 + i * q * t [MOD q ^ 2] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have h1 : (1 + q * t) ^ (k + 1) = (1 + q * t) ^ k * (1 + q * t) := pow_succ _ _
    rw [h1]
    have h2 : (1 + q * t) ^ k * (1 + q * t) ≡ (1 + k * q * t) * (1 + q * t) [MOD q ^ 2] :=
      ih.mul_right _
    refine h2.trans ?_
    have hexp :
        (1 + k * q * t) * (1 + q * t) = (1 + (k + 1) * q * t) + q ^ 2 * (k * t * t) := by
      ring
    rw [hexp]
    exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))

private lemma not_sq_dvd_phiNat_of_dvd {q n a : ℕ} (hq : q.Prime) (hn : 3 ≤ n) (ha : 3 ≤ a)
    (ha_odd : Odd a) (hphi : q ∣ phiNat n a) (hqn : q ∣ n) :
    ¬ q ^ 2 ∣ phiNat n a := by
  have : Fact q.Prime := ⟨hq⟩
  have hmax : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q :=
    dvd_prime_le_of_dvd_phiNat_and_self hq (by omega) hphi
  set k := n.factorization q
  set m := n / q ^ k
  have hk_pos : 0 < k := hq.factorization_pos_of_dvd (by omega) hqn
  have hmul : q ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, mul_zero] at hmul; omega)
  have hqm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq (by omega)
  by_cases hq2 : q = 2
  · subst hq2
    have hm1 : m = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hne
      have hpn : p ∣ n := hmul ▸ dvd_mul_of_dvd_right hpm _
      have hp2 : p ≤ 2 := hmax p hp hpn
      have hp_eq : p = 2 := le_antisymm hp2 hp.two_le
      subst hp_eq
      exact hqm hpm
    have hn_eq : n = 2 ^ k := by rw [← hmul, hm1, mul_one]
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hn_eq
      omega
    have hcyc :
        Polynomial.cyclotomic (2 ^ k) ℤ =
          Polynomial.X ^ (2 ^ (k - 1)) + 1 := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
      simp [Finset.sum_range_succ, add_comm]
    have hphi_val : phiNat n a = a ^ (2 ^ (k - 1)) + 1 := by
      rw [phiNat, hn_eq, hcyc]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have hcast : ((a ^ (2 ^ (k - 1)) + 1 : ℕ) : ℤ) = (a : ℤ) ^ (2 ^ (k - 1)) + 1 := by
        push_cast; rfl
      rw [← hcast, Int.natAbs_natCast]
    rw [hphi_val]
    have hpow_even : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      have hk_eq : k - 1 = (k - 2) + 1 := by omega
      rw [hk_eq, pow_succ, mul_comm]
    have hodd_pow : Odd (a ^ (2 ^ (k - 2))) := ha_odd.pow
    rcases hodd_pow with ⟨t, ht⟩
    rw [hpow_even, mul_comm, pow_mul, ht]
    intro hdvd4
    rcases hdvd4 with ⟨c, hc⟩
    have : (2 * t + 1) ^ 2 + 1 = 4 * (t * t + t) + 2 := by ring
    omega
  · have hq_odd : Odd q := hq.odd_of_ne_two hq2
    set u := q ^ (k - 1) * m
    have hu_pos : 0 < u := Nat.mul_pos (pow_pos hq.pos _) hm_pos
    have hqu : q * u = n := by
      calc
        q * u = q * q ^ (k - 1) * m := by ring
        _ = q ^ k * m := by
          congr 1
          rw [← pow_succ', Nat.sub_add_cancel hk_pos]
        _ = n := hmul
    set b := a ^ u
    have hphi_dvd_sum : phiNat n a ∣ ∑ i ∈ Finset.range q, b ^ i := by
      have hprod_n : ∏ i ∈ n.divisors, Polynomial.cyclotomic i ℤ = Polynomial.X ^ n - 1 :=
        Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega) ℤ
      have hprod_u : ∏ i ∈ u.divisors, Polynomial.cyclotomic i ℤ = Polynomial.X ^ u - 1 :=
        Polynomial.prod_cyclotomic_eq_X_pow_sub_one hu_pos ℤ
      have hu_lt : u < n := by
        have := hq.two_le
        nlinarith
      have hsub : u.divisors ⊆ n.divisors.erase n := by
        intro x hx
        rw [Finset.mem_erase, Nat.mem_divisors]
        rw [Nat.mem_divisors] at hx
        refine ⟨?_, dvd_trans hx.1 ⟨q, by rw [mul_comm, hqu]⟩, by omega⟩
        intro hxn
        subst hxn
        have := Nat.le_of_dvd hu_pos hx.1
        omega
      have hnmem : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
      have hfac :
          Polynomial.X ^ n - (1 : Polynomial ℤ) =
            Polynomial.cyclotomic n ℤ * (Polynomial.X ^ u - 1) *
              ∏ i ∈ (n.divisors.erase n) \ u.divisors, Polynomial.cyclotomic i ℤ := by
        rw [← hprod_n, ← Finset.mul_prod_erase _ _ hnmem, ← Finset.prod_sdiff hsub, hprod_u]
        ring
      have heval := congrArg (Polynomial.eval (a : ℤ)) hfac
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_mul] at heval
      have hgeom :
          (∑ i ∈ Finset.range q, ((b : ℤ)) ^ i) * ((b : ℤ) - 1) = (a : ℤ) ^ n - 1 := by
        have hbn : (b : ℤ) ^ q = (a : ℤ) ^ n := by
          simp only [b]
          push_cast
          rw [← pow_mul, mul_comm, hqu]
        rw [← hbn]
        exact geom_sum_mul (b : ℤ) q
      have hb_gt : 1 < b := one_lt_pow₀ (by omega) hu_pos.ne'
      have hb_sub_ne : (b : ℤ) - 1 ≠ 0 := by omega
      have hdvdZ : (Polynomial.cyclotomic n ℤ).eval (a : ℤ) ∣ ∑ i ∈ Finset.range q, (b : ℤ) ^ i := by
        refine ⟨(∏ i ∈ (n.divisors.erase n) \ u.divisors, Polynomial.cyclotomic i ℤ).eval (a : ℤ), ?_⟩
        apply mul_right_cancel₀ hb_sub_ne
        rw [hgeom, heval]
        simp only [b]
        push_cast
        ring
      have hcast : ((∑ i ∈ Finset.range q, b ^ i : ℕ) : ℤ) = ∑ i ∈ Finset.range q, (b : ℤ) ^ i := by
        push_cast; rfl
      rw [← hcast] at hdvdZ
      have hnat := Int.natAbs_dvd_natAbs.mpr hdvdZ
      rw [Int.natAbs_natCast] at hnat
      exact hnat
    have hord : orderOf (a : ZMod q) = m := orderOf_eq_ordCompl_of_dvd_phiNat hq (by omega) hphi
    have hb_mod : (b : ZMod q) = 1 := by
      have hmu : m ∣ u := dvd_mul_left m _
      rcases hmu with ⟨c, hc⟩
      simp only [b]
      push_cast
      rw [hc, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
    have hb_ge1 : 1 ≤ b := Nat.one_le_pow _ _ (by omega)
    have hq_dvd_b1 : q ∣ b - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_sub hb_ge1, Nat.cast_one, hb_mod, sub_self]
    rcases hq_dvd_b1 with ⟨t, ht⟩
    have hb_eq : b = 1 + q * t := by omega
    have hsum_mod : (∑ i ∈ Finset.range q, b ^ i) ≡ q [MOD q ^ 2] := by
      have h1 :
          (∑ i ∈ Finset.range q, b ^ i) ≡
            ∑ i ∈ Finset.range q, (1 + i * q * t) [MOD q ^ 2] := by
        rw [hb_eq]
        exact Nat.ModEq.sum fun i _ => pow_one_add_mul_modEq q t i
      refine h1.trans ?_
      have h2 :
          ∑ i ∈ Finset.range q, (1 + i * q * t) =
            q + q * t * ∑ i ∈ Finset.range q, i := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [h2]
      have hq_dvd_tri : q ∣ ∑ i ∈ Finset.range q, i := by
        rcases hq_odd with ⟨s, hs⟩
        have htri : 2 * ∑ i ∈ Finset.range q, i = q * (q - 1) := by
          have := Finset.sum_range_id_mul_two q
          linarith
        have htri' : ∑ i ∈ Finset.range q, i = q * s := by
          have : q - 1 = 2 * s := by omega
          rw [this] at htri
          linarith
        exact ⟨s, htri'⟩
      rcases hq_dvd_tri with ⟨s, hs⟩
      have hdiv : q ^ 2 ∣ q * t * ∑ i ∈ Finset.range q, i := by
        rw [hs]
        exact ⟨t * s, by ring⟩
      simpa using Nat.ModEq.add_left q (Nat.modEq_zero_iff_dvd.mpr hdiv)
    intro hsq
    have hsq_sum : q ^ 2 ∣ ∑ i ∈ Finset.range q, b ^ i := dvd_trans hsq hphi_dvd_sum
    have hsq_q : q ^ 2 ∣ q :=
      Nat.modEq_zero_iff_dvd.mp (hsum_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hsq_sum))
    have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos hsq_q
    have := hq.two_le
    nlinarith

private lemma le_two_pow_sub_one (q : ℕ) (hq : 1 ≤ q) : q ≤ 2 ^ (q - 1) := by
  induction q with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hm := ih (by omega)
      simp only [Nat.add_sub_cancel] at hm ⊢
      rw [pow_succ]
      omega

private lemma exists_primitive_odd_prime {a n : ℕ} (ha : 3 ≤ a) (ha_odd : Odd a) (hn : 3 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ ∑ i ∈ Finset.range n, a ^ i ∧ orderOf (a : ZMod q) = n := by
  have hlt_phi : (a - 1) ^ n.totient < phiNat n a :=
    Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval (by omega) (by omega)
  have h2_le : 2 ^ n.totient ≤ (a - 1) ^ n.totient :=
    Nat.pow_le_pow_left (by omega) _
  have h2_lt_phi : 2 ^ n.totient < phiNat n a := lt_of_le_of_lt h2_le hlt_phi
  have hphi_gt1 : 1 < phiNat n a := by
    have hpos : 1 ≤ 2 ^ n.totient := Nat.one_le_pow _ _ (by decide)
    omega
  have hex : ∃ q ∈ (phiNat n a).primeFactors, ¬ q ∣ n := by
    by_contra hall
    push Not at hall
    have hne_pf : (phiNat n a).primeFactors.Nonempty := by
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : phiNat n a ≠ 1)
      exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqdvd, by omega⟩⟩
    obtain ⟨q, hq_mem⟩ := hne_pf
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_phi : q ∣ phiNat n a := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_n : q ∣ n := hall q hq_mem
    have hsub : (phiNat n a).primeFactors ⊆ {q} := by
      intro p hp_mem
      rw [Finset.mem_singleton]
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_phi : p ∣ phiNat n a := Nat.dvd_of_mem_primeFactors hp_mem
      have hp_n : p ∣ n := hall p hp_mem
      have hle1 : p ≤ q := dvd_prime_le_of_dvd_phiNat_and_self hq (by omega) hq_phi p hp hp_n
      have hle2 : q ≤ p := dvd_prime_le_of_dvd_phiNat_and_self hp (by omega) hp_phi q hq hq_n
      exact le_antisymm hle1 hle2
    have hnsq : ¬ q ^ 2 ∣ phiNat n a := not_sq_dvd_phiNat_of_dvd hq hn ha ha_odd hq_phi hq_n
    have hfac_le : (phiNat n a).factorization q ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (phiNat n a).factorization q := by omega
      have : q ^ 2 ∣ phiNat n a :=
        dvd_trans (pow_dvd_pow q hge2) (Nat.ordProj_dvd _ q)
      exact hnsq this
    have hphi_le_q : phiNat n a ≤ q := by
      set M := phiNat n a / q ^ (phiNat n a).factorization q
      have hmul : q ^ (phiNat n a).factorization q * M = phiNat n a :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd _ q)
      have hM1 : M = 1 := by
        by_contra hMne
        obtain ⟨p, hp, hpM⟩ := Nat.exists_prime_and_dvd hMne
        have hp_phi : p ∣ phiNat n a := hmul ▸ dvd_mul_of_dvd_right hpM _
        have hp_mem : p ∈ (phiNat n a).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hp_phi, by omega⟩
        have hpq : p = q := Finset.mem_singleton.mp (hsub hp_mem)
        subst hpq
        exact Nat.not_dvd_ordCompl hq (by omega) hpM
      rw [← hmul, hM1, mul_one]
      calc
        q ^ (phiNat n a).factorization q ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos hfac_le
        _ = q := pow_one q
    have htot_le : q - 1 ≤ n.totient := by
      have hdvd := Nat.totient_dvd_of_dvd hq_n
      rw [Nat.totient_prime hq] at hdvd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd
    have hq_le : q ≤ 2 ^ n.totient :=
      le_trans (le_two_pow_sub_one q hq.one_lt.le) (Nat.pow_le_pow_right (by decide) htot_le)
    omega
  obtain ⟨q, hq_mem, hq_ndvd⟩ := hex
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_phi : q ∣ phiNat n a := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_sum : q ∣ ∑ i ∈ Finset.range n, a ^ i :=
    dvd_trans hq_phi (phiNat_dvd_geom_sum (by omega) (by omega))
  have hq_odd : Odd q := by
    by_contra hnot_odd
    have hq2 : q = 2 := by
      rcases hq.eq_two_or_odd with h2 | hodd
      · exact h2
      · exfalso
        exact hnot_odd (Nat.odd_iff.mpr hodd)
    subst hq2
    have hmod : (∑ i ∈ Finset.range n, a ^ i) ≡ ∑ i ∈ Finset.range n, 1 [MOD 2] := by
      refine Nat.ModEq.sum fun i _ => ?_
      have hodd_pow : Odd (a ^ i) := ha_odd.pow
      rcases hodd_pow with ⟨t, ht⟩
      rw [ht]
      exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 t))
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hmod
    have h2_n : 2 ∣ n :=
      Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hq_sum))
    exact hq_ndvd h2_n
  exact ⟨q, hq, hq_odd, hq_sum, orderOf_eq_of_dvd_phiNat_not_dvd hq (by omega) hq_phi hq_ndvd⟩

private lemma factorization_finset_prod {α : Type*} (S : Finset α) (g : α → ℕ)
    (hne : ∀ i ∈ S, g i ≠ 0) (q : ℕ) :
    (∏ i ∈ S, g i).factorization q = ∑ i ∈ S, (g i).factorization q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : g a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, g i ≠ 0 := fun i hi => hne i (Finset.mem_insert_of_mem hi)
    have hps0 : (∏ i ∈ s, g i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Nat.factorization_mul ha0 hps0, Finsupp.add_apply, ih hs0]

end QuadraticFieldsPrimitiveOrderLayersAux

open QuadraticFieldsPrimitiveOrderLayersAux in
theorem Conjectures.OddPerfect.QuadraticFieldsPrimitiveOrderLayers : (by
  classical
  exact
    ∀ N : ℕ, Odd N → N.Perfect → ∀ r ∈ N.primeFactors,
      let J := (N.factorization r + 1).divisors.filter (fun j => 2 < j)
      ∃ mark : ℕ → ℕ,
        (∀ j ∈ J, mark j ∈ N.primeFactors.erase r ∧
          mark j ∣ (r^(j-1)).divisors.sum id ∧
          orderOf (r : ZMod (mark j)) = j) ∧
        Set.InjOn mark (↑J : Set ℕ) ∧
        (∀ V : Finset ℕ, V ⊆ J → V.Nonempty → ¬ IsSquare (∏ j ∈ V, mark j)) ∧
        J.card + 1 ≤ N.primeFactors.card) := by
  classical
  intro N hNodd hNperf r hr
  dsimp only
  set J := (N.factorization r + 1).divisors.filter (fun j => 2 < j)
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd_N : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hN0 : N ≠ 0 := hNperf.2.ne'
  have hr_odd : Odd r := by
    by_contra hnot
    have hr2 : r = 2 := by
      rcases hrp.eq_two_or_odd with h2 | hodd
      · exact h2
      · exact False.elim (hnot (Nat.odd_iff.mpr hodd))
    subst hr2
    exact (Nat.not_even_iff_odd.mpr hNodd) (even_iff_two_dvd.mpr hr_dvd_N)
  have hr3 : 3 ≤ r := by
    have := hrp.two_le
    rcases hr_odd with ⟨t, ht⟩
    omega
  have hex_j : ∀ j ∈ J, ∃ q : ℕ,
      q ∈ N.primeFactors.erase r ∧
      q ∣ (r ^ (j - 1)).divisors.sum id ∧
      orderOf (r : ZMod q) = j := by
    intro j hj
    rw [Finset.mem_filter, Nat.mem_divisors] at hj
    obtain ⟨⟨hje, _⟩, hj2⟩ := hj
    obtain ⟨q, hqp, hqodd, hqsum, hqord⟩ := exists_primitive_odd_prime hr3 hr_odd (by omega : 3 ≤ j)
    have hq_sig_j : q ∣ (r ^ (j - 1)).divisors.sum id := by
      rw [sigma_prime_pow_eq hrp (j - 1), Nat.sub_add_cancel (by omega)]
      exact hqsum
    have hq_sig_e : q ∣ (r ^ (N.factorization r)).divisors.sum id :=
      dvd_trans hq_sig_j (sigma_prime_pow_dvd_of_dvd hrp (by omega) hje)
    have hq_2N : q ∣ 2 * N :=
      dvd_trans hq_sig_e (sigma_prime_pow_dvd_twice_self hNperf hr)
    have hq_ne2 : q ≠ 2 := by
      rcases hqodd with ⟨t, ht⟩
      omega
    have hq_dvd_N : q ∣ N := by
      rcases hqp.dvd_mul.mp hq_2N with hq2 | hqN
      · exact False.elim (hq_ne2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hq2))
      · exact hqN
    have hq_ne_r : q ≠ r := by
      intro hqr
      subst hqr
      have : (q : ZMod q) = 0 := ZMod.natCast_self q
      rw [this] at hqord
      have hpow1 : (0 : ZMod q) ^ j = 1 := hqord ▸ pow_orderOf_eq_one (0 : ZMod q)
      rw [zero_pow (by omega)] at hpow1
      have : Fact q.Prime := ⟨hqp⟩
      exact zero_ne_one hpow1
    have hq_mem : q ∈ N.primeFactors.erase r :=
      Finset.mem_erase.mpr ⟨hq_ne_r, Nat.mem_primeFactors.mpr ⟨hqp, hq_dvd_N, hN0⟩⟩
    exact ⟨q, hq_mem, hq_sig_j, hqord⟩
  let mark : ℕ → ℕ := fun j => if h : j ∈ J then Classical.choose (hex_j j h) else 0
  have hmark : ∀ j ∈ J,
      mark j ∈ N.primeFactors.erase r ∧
      mark j ∣ (r ^ (j - 1)).divisors.sum id ∧
      orderOf (r : ZMod (mark j)) = j := by
    intro j hj
    have hmark_eq : mark j = Classical.choose (hex_j j hj) := by dsimp [mark]; split_ifs; rfl
    rw [hmark_eq]
    exact Classical.choose_spec (hex_j j hj)
  have hinj : Set.InjOn mark (↑J : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (hmark j₁ hj₁).2.2
    have h2 := (hmark j₂ hj₂).2.2
    rw [heq] at h1
    exact h1.symm.trans h2
  refine ⟨mark, hmark, hinj, ?_, ?_⟩
  · intro V hVJ hVne hsq
    obtain ⟨j₀, hj₀V⟩ := hVne
    have hj₀J : j₀ ∈ J := hVJ hj₀V
    set q := mark j₀
    have hq_mem : q ∈ N.primeFactors.erase r := (hmark j₀ hj₀J).1
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_mem)
    have hne0 : ∀ j ∈ V, mark j ≠ 0 := fun j hj =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (hmark j (hVJ hj)).1)).ne_zero
    have hprod_ne0 : (∏ j ∈ V, mark j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne0
    have hval1 : (∏ j ∈ V, mark j).factorization q = 1 := by
      rw [factorization_finset_prod V mark hne0 q]
      rw [Finset.sum_eq_single j₀]
      · exact hqp.factorization_self
      · intro j hjV hjj₀
        have hjp : (mark j).Prime :=
          Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (hmark j (hVJ hjV)).1)
        have hne_q : mark j ≠ q := fun heq => hjj₀ (hinj (hVJ hjV) hj₀J heq)
        exact Nat.factorization_eq_zero_of_not_dvd
          (fun hdvd => hne_q ((Nat.prime_dvd_prime_iff_eq hqp hjp).mp hdvd).symm)
      · intro hnot
        exact False.elim (hnot hj₀V)
    rcases hsq with ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      exact hprod_ne0 hk
    have hval_even : (∏ j ∈ V, mark j).factorization q = 2 * k.factorization q := by
      rw [hk, Nat.factorization_mul hk0 hk0, Finsupp.add_apply, two_mul]
    omega
  · have hcard_img : (J.image mark).card = J.card :=
      Finset.card_image_of_injOn hinj
    have hsub_img : J.image mark ⊆ N.primeFactors.erase r := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
      exact (hmark j hj).1
    have hle : J.card ≤ (N.primeFactors.erase r).card := by
      rw [← hcard_img]
      exact Finset.card_le_card hsub_img
    rw [Finset.card_erase_of_mem hr] at hle
    have h1le : 1 ≤ N.primeFactors.card := Finset.one_le_card.mpr ⟨r, hr⟩
    omega
