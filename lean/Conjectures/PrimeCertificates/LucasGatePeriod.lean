import Mathlib

open Polynomial

private lemma lucas_step {L : Type*} [Field L] {x : L} (hx : x ≠ 0) :
    ((x + x⁻¹) ^ 2 - 2) ^ 3 - 3 * ((x + x⁻¹) ^ 2 - 2) = x ^ 6 + (x ^ 6)⁻¹ := by
  have hx6 : x ^ 6 ≠ 0 := pow_ne_zero 6 hx
  field_simp
  ring

private lemma lucas_iter {L : Type*} [Field L] (k : ℕ) {x : L} (hx : x ≠ 0) :
    (fun X : L => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2))^[k] (x + x⁻¹) =
      x ^ (6 ^ k) + (x ^ (6 ^ k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, lucas_step (pow_ne_zero _ hx)]
    rw [← pow_mul, pow_succ]

private lemma lucas_map_iter {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) (w : R) :
    φ ((fun X : R => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2))^[k] w) =
      (fun X : S => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2))^[k] (φ w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp [map_ofNat]

private lemma orderOf_from_lucas_one {L : Type*} [Field L]
    (h2 : (2 : L) ≠ 0) (h3 : (3 : L) ≠ 0) (s : ℕ) (u : Lˣ)
    (hu : (u : L) ^ (6 ^ s) + ((u : L) ^ (6 ^ s))⁻¹ = 1) :
    orderOf u = 6 ^ (s + 1) := by
  set v : Lˣ := u ^ (6 ^ s)
  have hv_val : (v : L) = (u : L) ^ (6 ^ s) := Units.val_pow_eq_pow_val u (6 ^ s)
  have hv_eq : (v : L) + (v : L)⁻¹ = 1 := by simpa [hv_val] using hu
  have hv_quad : (v : L) ^ 2 - (v : L) + 1 = 0 := by
    have hv0 : (v : L) ≠ 0 := v.ne_zero
    have h := congrArg (· * (v : L)) hv_eq
    field_simp at h
    linear_combination h
  have hv3 : v ^ 3 = -1 := by
    apply Units.ext
    push_cast
    have h : (v : L) ^ 3 + 1 = ((v : L) + 1) * ((v : L) ^ 2 - (v : L) + 1) := by ring
    rw [hv_quad, mul_zero] at h
    linear_combination h
  have hv6 : v ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hv3]
    norm_num
  have hv3_ne : v ^ 3 ≠ 1 := by
    intro h
    rw [hv3] at h
    have hval : (-1 : L) = 1 := congrArg Units.val h
    apply h2
    linear_combination -hval
  have hv2_ne : v ^ 2 ≠ 1 := by
    intro h
    have hval : (v : L) ^ 2 = 1 := by simpa using congrArg Units.val h
    have hv_is2 : (v : L) = 2 := by linear_combination hval - hv_quad
    rw [hv_is2] at hv_quad
    apply h3
    linear_combination hv_quad
  have hu_pow : u ^ (6 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul]
    exact hv6
  have hdvd : orderOf u ∣ 6 ^ (s + 1) := orderOf_dvd_iff_pow_eq_one.mpr hu_pow
  obtain ⟨m, hm⟩ := hdvd
  have hm_ne0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    exact (by positivity : (6 : ℕ) ^ (s + 1) ≠ 0) hm
  have hm1 : m = 1 := by
    by_contra hm_ne1
    set q := m.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hm_ne1
    have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
    have hq_dvd_pow : q ∣ 6 ^ (s + 1) := dvd_trans hq_dvd_m ⟨orderOf u, by linarith⟩
    have hq_dvd_6 : q ∣ 6 := hq_prime.dvd_of_dvd_pow hq_dvd_pow
    have hq_le : q ≤ 6 := Nat.le_of_dvd (by norm_num) hq_dvd_6
    have hq23 : q = 2 ∨ q = 3 := by
      have hge := hq_prime.two_le
      interval_cases q
      · left; rfl
      · right; rfl
      · norm_num at hq_dvd_6
      · norm_num at hq_dvd_6
      · norm_num at hq_prime
    rcases hq23 with hq2 | hq3
    · rw [hq2] at hq_dvd_m
      obtain ⟨k, hk⟩ := hq_dvd_m
      have hdvd' : orderOf u ∣ 3 * 6 ^ s := by
        refine ⟨k, ?_⟩
        have h1 : 2 * (3 * 6 ^ s) = 2 * (orderOf u * k) := by
          calc
            2 * (3 * 6 ^ s) = 6 ^ (s + 1) := by rw [pow_succ]; ring
            _ = orderOf u * (2 * k) := by rw [hm, hk]
            _ = 2 * (orderOf u * k) := by ring
        omega
      have hu3 : u ^ (3 * 6 ^ s) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd'
      rw [mul_comm, pow_mul] at hu3
      exact hv3_ne hu3
    · rw [hq3] at hq_dvd_m
      obtain ⟨k, hk⟩ := hq_dvd_m
      have hdvd' : orderOf u ∣ 2 * 6 ^ s := by
        refine ⟨k, ?_⟩
        have h1 : 3 * (2 * 6 ^ s) = 3 * (orderOf u * k) := by
          calc
            3 * (2 * 6 ^ s) = 6 ^ (s + 1) := by rw [pow_succ]; ring
            _ = orderOf u * (3 * k) := by rw [hm, hk]
            _ = 3 * (orderOf u * k) := by ring
        omega
      have hu2 : u ^ (2 * 6 ^ s) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd'
      rw [mul_comm, pow_mul] at hu2
      exact hv2_ne hu2
  rw [hm1, mul_one] at hm
  exact hm.symm

theorem Conjectures.PrimeCertificates.LucasGatePeriod : (by
  classical
  exact
    ∀ (p s : ℕ) [Fact (Nat.Prime p)], 5 ≤ p →
      let f := fun X : ZMod p => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2)
      ∀ w : ZMod p, f^[s] w = 1 →
        let D := fun i : ℕ => (Nat.rec (motive := fun _ => ZMod p × ZMod p)
          (2, w) (fun _ z => (z.2, w * z.2 - z.1)) i).1
        ∀ i j : ℕ, D i = D j ↔
          Nat.ModEq (6 ^ (s + 1)) i j ∨ 6 ^ (s + 1) ∣ i + j) := by
  classical
  intro p s hp hp5 f w hfw D i j
  let L := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* L := algebraMap (ZMod p) L
  have hι_inj : Function.Injective ι := RingHom.injective ι
  have h2Z : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  have h3Z : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd
    omega
  have h2L : (2 : L) ≠ 0 := fun h => h2Z (hι_inj (by rw [map_ofNat, map_zero, h]))
  have h3L : (3 : L) ≠ 0 := fun h => h3Z (hι_inj (by rw [map_ofNat, map_zero, h]))
  let q : L[X] := X ^ 2 - C (ι w) * X + 1
  have hq_c2 : q.coeff 2 = 1 := by
    simp only [q, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    norm_num
  have hq_deg : q.degree ≠ 0 := by
    intro h0
    have hnd : q.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have hc : q.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hq_c2] at hc
    exact one_ne_zero hc
  obtain ⟨u, hu_root⟩ := IsAlgClosed.exists_root q hq_deg
  have hu_quad : u ^ 2 - ι w * u + 1 = 0 := by
    simpa [q, IsRoot.def] using hu_root
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hu_quad
    norm_num at hu_quad
  let u₀ : Lˣ := Units.mk0 u hu0
  have huw : (u₀ : L) + (u₀ : L)⁻¹ = ι w := by
    change u + u⁻¹ = ι w
    field_simp
    linear_combination hu_quad
  have hfu : (u₀ : L) ^ (6 ^ s) + ((u₀ : L) ^ (6 ^ s))⁻¹ = 1 := by
    have h1 : ι (f^[s] w) = 1 := by rw [hfw, map_one]
    rw [lucas_map_iter ι s w, ← huw, lucas_iter s u₀.ne_zero] at h1
    exact h1
  have hord : orderOf u₀ = 6 ^ (s + 1) := orderOf_from_lucas_one h2L h3L s u₀ hfu
  let P : ℕ → ZMod p × ZMod p :=
    fun n => Nat.rec (motive := fun _ => ZMod p × ZMod p) (2, w) (fun _ z => (z.2, w * z.2 - z.1)) n
  have hP : ∀ n : ℕ,
      ι (P n).1 = (u₀ : L) ^ n + ((u₀ : L) ^ n)⁻¹ ∧
      ι (P n).2 = (u₀ : L) ^ (n + 1) + ((u₀ : L) ^ (n + 1))⁻¹ := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [P, map_ofNat]; ring
      · simpa [P] using huw.symm
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change ι (w * (P n).2 - (P n).1) = _
      rw [map_sub, map_mul, ih.1, ih.2, ← huw]
      have hne : (u₀ : L) ≠ 0 := u₀.ne_zero
      have hne_n : (u₀ : L) ^ n ≠ 0 := pow_ne_zero n hne
      have hne_n1 : (u₀ : L) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hne
      have hne_n2 : (u₀ : L) ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) hne
      field_simp
      ring
  have hD : ∀ n : ℕ, ι (D n) = (u₀ : L) ^ n + ((u₀ : L) ^ n)⁻¹ := fun n => (hP n).1
  have hfact :
      ((u₀ : L) ^ i + ((u₀ : L) ^ i)⁻¹) - ((u₀ : L) ^ j + ((u₀ : L) ^ j)⁻¹) =
        ((u₀ : L) ^ i - (u₀ : L) ^ j) * (1 - ((u₀ : L) ^ (i + j))⁻¹) := by
    have hne : (u₀ : L) ≠ 0 := u₀.ne_zero
    have hi0 : (u₀ : L) ^ i ≠ 0 := pow_ne_zero i hne
    have hj0 : (u₀ : L) ^ j ≠ 0 := pow_ne_zero j hne
    have hij0 : (u₀ : L) ^ (i + j) ≠ 0 := pow_ne_zero (i + j) hne
    rw [pow_add]
    field_simp
    ring
  rw [← hι_inj.eq_iff, hD i, hD j, ← sub_eq_zero, hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [← hord]
  have h1 : (u₀ : L) ^ i = (u₀ : L) ^ j ↔ Nat.ModEq (orderOf u₀) i j := by
    rw [← pow_eq_pow_iff_modEq]
    constructor
    · intro h
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val] using h
    · intro h
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
  have h2 : (1 : L) = ((u₀ : L) ^ (i + j))⁻¹ ↔ orderOf u₀ ∣ i + j := by
    rw [orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro h
      apply Units.ext
      have h' : (u₀ : L) ^ (i + j) = 1 := by
        simpa using (congrArg Inv.inv h).symm
      simpa [Units.val_pow_eq_pow_val] using h'
    · intro h
      have h' : (u₀ : L) ^ (i + j) = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
      rw [h', inv_one]
  exact or_congr h1 h2
