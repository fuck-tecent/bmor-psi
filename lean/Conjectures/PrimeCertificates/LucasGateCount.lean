import Mathlib

open Polynomial Finset

private noncomputable def fPoly {K : Type*} [CommRing K] : ℕ → K[X]
  | 0 => X
  | k + 1 => ((fPoly k) ^ 2 - C 2) ^ 3 - C 3 * ((fPoly k) ^ 2 - C 2)

private lemma fPoly_eval {K : Type*} [CommRing K] (k : ℕ) (z : K) :
    (fPoly k).eval z = (fun X : K => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2))^[k] z := by
  induction k with
  | zero => simp [fPoly]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp [fPoly, ih]

private lemma fPoly_monic_deg {K : Type*} [Field K] (k : ℕ) :
    (fPoly k : K[X]).Monic ∧ (fPoly k : K[X]).natDegree = 6 ^ k := by
  induction k with
  | zero => simp [fPoly]
  | succ k ih =>
    obtain ⟨hm, hd⟩ := ih
    have hsq_m : (fPoly k ^ 2 : K[X]).Monic := hm.pow 2
    have hsq_d : (fPoly k ^ 2 : K[X]).natDegree = 2 * 6 ^ k := by
      rw [hm.natDegree_pow, hd]
    have hpos : (0 : ℕ) < 6 ^ k := by positivity
    have hC2_lt : (C 2 : K[X]).degree < (fPoly k ^ 2 : K[X]).degree := by
      rw [Polynomial.degree_eq_natDegree hsq_m.ne_zero, hsq_d]
      refine lt_of_le_of_lt degree_C_le ?_
      have h2 : (0 : ℕ) < 2 * 6 ^ k := by omega
      exact_mod_cast h2
    set Q : K[X] := fPoly k ^ 2 - C 2
    have hQ_m : Q.Monic := hsq_m.sub_of_left hC2_lt
    have hQ_d : Q.natDegree = 2 * 6 ^ k := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact hsq_d
      · rw [natDegree_C, hsq_d]; omega
    have hQ3_m : (Q ^ 3 : K[X]).Monic := hQ_m.pow 3
    have hQ3_d : (Q ^ 3 : K[X]).natDegree = 6 ^ (k + 1) := by
      rw [hQ_m.natDegree_pow, hQ_d, pow_succ]
      ring
    have hC3Q_nd : (C 3 * Q : K[X]).natDegree < (Q ^ 3 : K[X]).natDegree := by
      calc
        (C 3 * Q : K[X]).natDegree ≤ Q.natDegree := natDegree_C_mul_le _ _
        _ = 2 * 6 ^ k := hQ_d
        _ < 6 ^ (k + 1) := by rw [pow_succ]; omega
        _ = (Q ^ 3 : K[X]).natDegree := hQ3_d.symm
    have hC3Q_lt : (C 3 * Q : K[X]).degree < (Q ^ 3 : K[X]).degree := by
      rw [Polynomial.degree_eq_natDegree hQ3_m.ne_zero]
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      exact WithBot.coe_lt_coe.mpr hC3Q_nd
    refine ⟨?_, ?_⟩
    · exact hQ3_m.sub_of_left hC3Q_lt
    · change (Q ^ 3 - C 3 * Q).natDegree = 6 ^ (k + 1)
      rw [natDegree_sub_eq_left_of_natDegree_lt hC3Q_nd, hQ3_d]

private lemma lucas_step' {L : Type*} [Field L] {x : L} (hx : x ≠ 0) :
    ((x + x⁻¹) ^ 2 - 2) ^ 3 - 3 * ((x + x⁻¹) ^ 2 - 2) = x ^ 6 + (x ^ 6)⁻¹ := by
  have hx6 : x ^ 6 ≠ 0 := pow_ne_zero 6 hx
  field_simp
  ring

private lemma lucas_iter' {L : Type*} [Field L] (k : ℕ) {x : L} (hx : x ≠ 0) :
    (fun X : L => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2))^[k] (x + x⁻¹) =
      x ^ (6 ^ k) + (x ^ (6 ^ k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, lucas_step' (pow_ne_zero _ hx)]
    rw [← pow_mul, pow_succ]

private lemma lucas_map_iter' {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) (w : R) :
    φ ((fun X : R => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2))^[k] w) =
      (fun X : S => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2))^[k] (φ w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp [map_ofNat]

private lemma sum_inv_eq_one_of_orderOf_six {K : Type*} [Field K] (v : Kˣ) (hv : orderOf v = 6) :
    (v : K) + (v : K)⁻¹ = 1 := by
  have hv6 : v ^ 6 = 1 := by rw [← hv, pow_orderOf_eq_one]
  have hv3_ne : v ^ 3 ≠ 1 := by
    intro h
    have hd : orderOf v ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [hv] at hd
    norm_num at hd
  have hv_ne_neg1 : (v : K) ≠ -1 := by
    intro h
    have hv2 : v ^ 2 = 1 := by
      apply Units.ext
      push_cast
      rw [h]
      ring
    have hd : orderOf v ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hv2
    rw [hv] at hd
    norm_num at hd
  have hv6K : (v : K) ^ 6 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hv6
  have hv3K_ne : (v : K) ^ 3 ≠ 1 := by
    intro h
    apply hv3_ne
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val] using h
  have hv3_add : (v : K) ^ 3 + 1 = 0 := by
    have hfact : ((v : K) ^ 3 - 1) * ((v : K) ^ 3 + 1) = 0 := by
      linear_combination hv6K
    rcases mul_eq_zero.mp hfact with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hv3K_ne
    · exact h2
  have hv_quad : (v : K) ^ 2 - (v : K) + 1 = 0 := by
    have hfact : ((v : K) + 1) * ((v : K) ^ 2 - (v : K) + 1) = 0 := by
      linear_combination hv3_add
    rcases mul_eq_zero.mp hfact with h1 | h2
    · exact absurd (eq_neg_of_add_eq_zero_left h1) hv_ne_neg1
    · exact h2
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  field_simp
  linear_combination hv_quad

private lemma totient_six_pow (s : ℕ) : Nat.totient (6 ^ (s + 1)) = 2 * 6 ^ s := by
  have h6 : (6 : ℕ) ^ (s + 1) = 2 ^ (s + 1) * 3 ^ (s + 1) := by
    rw [← mul_pow]
    norm_num
  have hcop : Nat.Coprime (2 ^ (s + 1)) (3 ^ (s + 1)) :=
    (by norm_num : Nat.Coprime 2 3).pow _ _
  rw [h6, Nat.totient_mul hcop,
    Nat.totient_prime_pow_succ Nat.prime_two s,
    Nat.totient_prime_pow_succ Nat.prime_three s]
  have h23 : (2 : ℕ) ^ s * 3 ^ s = 6 ^ s := by
    rw [← mul_pow]
    norm_num
  calc
    2 ^ s * (2 - 1) * (3 ^ s * (3 - 1)) = 2 * (2 ^ s * 3 ^ s) := by ring
    _ = 2 * 6 ^ s := by rw [h23]

theorem Conjectures.PrimeCertificates.LucasGateCount : (by
  classical
  exact
    ∀ (p s : ℕ) [Fact (Nat.Prime p)], 5 ≤ p → 6 ^ (s + 1) ∣ p + 1 →
      let f := fun X : ZMod p => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2)
      ((Finset.univ : Finset (ZMod p)).filter (fun w => f^[s] w = 1)).card = 6 ^ s) := by
  classical
  intro p s hp hp5 hdvd f
  set A : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun w => f^[s] w = 1)
  have hle : A.card ≤ 6 ^ s := by
    obtain ⟨hm, hd⟩ := fPoly_monic_deg (K := ZMod p) s
    let R : (ZMod p)[X] := fPoly s - 1
    have hpos : (0 : ℕ) < 6 ^ s := by positivity
    have hlt1 : (1 : (ZMod p)[X]).degree < (fPoly s : (ZMod p)[X]).degree := by
      rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd, degree_one]
      exact_mod_cast hpos
    have hRm : R.Monic := hm.sub_of_left hlt1
    have hRd : R.natDegree = 6 ^ s := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact hd
      · rw [natDegree_one, hd]; exact hpos
    have hsub : A ⊆ R.roots.toFinset := by
      intro w hw
      have hfw : f^[s] w = 1 := (mem_filter.mp hw).2
      rw [Multiset.mem_toFinset, mem_roots hRm.ne_zero, IsRoot.def]
      simp only [R, eval_sub, fPoly_eval, eval_one]
      change f^[s] w - 1 = 0
      rw [hfw, sub_self]
    calc
      A.card ≤ R.roots.toFinset.card := card_le_card hsub
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := card_roots' R
      _ = 6 ^ s := hRd
  have hge : 6 ^ s ≤ A.card := by
    let K := GaloisField p 2
    let : Fintype K := Fintype.ofFinite K
    let ι : ZMod p →+* K := algebraMap (ZMod p) K
    have hι_inj : Function.Injective ι := RingHom.injective ι
    have hKcard : Fintype.card K = p ^ 2 := by
      simpa [K] using GaloisField.card p 2 (by norm_num)
    have hKucard : Fintype.card Kˣ = p ^ 2 - 1 := by
      rw [Fintype.card_units, hKcard]
    set n : ℕ := 6 ^ (s + 1)
    have hn_pos : 0 < n := by positivity
    have hp1_dvd : p + 1 ∣ p ^ 2 - 1 := by
      refine ⟨p - 1, ?_⟩
      zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
      ring
    have hn_dvd_u : n ∣ Fintype.card Kˣ := by
      rw [hKucard]
      exact dvd_trans hdvd hp1_dvd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hg_ord : orderOf g = Fintype.card Kˣ :=
      (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
    obtain ⟨m, hm⟩ := hn_dvd_u
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      have hp2 : 2 ≤ p ^ 2 := by nlinarith
      have hposu : 0 < Fintype.card Kˣ := by rw [hKucard]; omega
      omega
    set ζ : Kˣ := g ^ m
    have hζ_ord : orderOf ζ = n := by
      rw [orderOf_pow g, hg_ord, hm]
      have hgcd : Nat.gcd (n * m) m = m := Nat.gcd_eq_right (dvd_mul_left m n)
      rw [hgcd, Nat.mul_div_cancel _ hm_pos]
    have hfix_img : ∀ x : K, x ^ p = x → ∃ w : ZMod p, ι w = x := by
      intro x hx
      let P : K[X] := X ^ p - X
      have hp1 : 1 < p := by omega
      have hPm : P.Monic := by
        refine (monic_X_pow p).sub_of_left ?_
        rw [degree_X_pow, degree_X]
        exact_mod_cast hp1
      have hPd : P.natDegree = p := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow p
        · rw [natDegree_X, natDegree_X_pow]; exact hp1
      have hsub : (Finset.univ : Finset (ZMod p)).image ι ⊆ P.roots.toFinset := by
        intro y hy
        obtain ⟨w, _, rfl⟩ := mem_image.mp hy
        rw [Multiset.mem_toFinset, mem_roots hPm.ne_zero, IsRoot.def]
        simp only [P, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
      have hcard_img : ((Finset.univ : Finset (ZMod p)).image ι).card = p := by
        rw [card_image_of_injective _ hι_inj, card_univ, ZMod.card]
      have hcard_roots : P.roots.toFinset.card ≤ p := by
        calc
          P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := card_roots' P
          _ = p := hPd
      have heq_set : (Finset.univ : Finset (ZMod p)).image ι = P.roots.toFinset :=
        eq_of_subset_of_card_le hsub (by omega)
      have hx_mem : x ∈ P.roots.toFinset := by
        rw [Multiset.mem_toFinset, mem_roots hPm.ne_zero, IsRoot.def]
        simp [P, hx]
      rw [← heq_set, mem_image] at hx_mem
      obtain ⟨w, _, hw⟩ := hx_mem
      exact ⟨w, hw⟩
    have hex : ∀ k : ℕ, ∃ w : ZMod p, ι w = ((ζ ^ k : Kˣ) : K) + (((ζ ^ k : Kˣ) : K))⁻¹ := by
      intro k
      apply hfix_img
      set u : Kˣ := ζ ^ k
      have hu_dvd : orderOf u ∣ p + 1 := by
        have h1 : orderOf u ∣ n := by
          rw [← hζ_ord]
          exact orderOf_pow_dvd k
        exact dvd_trans h1 hdvd
      have hup1 : u ^ (p + 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hu_dvd
      have hup1K : (u : K) ^ (p + 1) = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hup1
      have hup : (u : K) ^ p = (u : K)⁻¹ := by
        rw [pow_succ] at hup1K
        exact eq_inv_of_mul_eq_one_left hup1K
      have huinvp : ((u : K)⁻¹) ^ p = (u : K) := by
        rw [inv_pow, hup, inv_inv]
      rw [add_pow_char, hup, huinvp, add_comm]
    let φ : ℕ → ZMod p := fun k => Classical.choose (hex k)
    have hφ_spec : ∀ k : ℕ, ι (φ k) = ((ζ ^ k : Kˣ) : K) + (((ζ ^ k : Kˣ) : K))⁻¹ :=
      fun k => Classical.choose_spec (hex k)
    set S : Finset ℕ := (Finset.range n).filter n.Coprime
    have hScard : S.card = 2 * 6 ^ s := by
      rw [← Nat.totient_eq_card_coprime, totient_six_pow]
    have hS_img : S.image φ ⊆ A := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
      have hcop : n.Coprime k := (mem_filter.mp hk).2
      set u : Kˣ := ζ ^ k
      have hu_ord : orderOf u = n := by
        rw [orderOf_pow ζ, hζ_ord, hcop.gcd_eq_one, Nat.div_one]
      set v : Kˣ := u ^ (6 ^ s)
      have hv_ord : orderOf v = 6 := by
        rw [orderOf_pow u, hu_ord]
        have hn6 : n = 6 ^ s * 6 := pow_succ 6 s
        rw [hn6, Nat.gcd_eq_right (dvd_mul_right _ _)]
        exact Nat.mul_div_cancel_left 6 (by positivity)
      have hv1 : (v : K) + (v : K)⁻¹ = 1 := sum_inv_eq_one_of_orderOf_six v hv_ord
      have hιf : ι (f^[s] (φ k)) = ι 1 := by
        rw [lucas_map_iter' ι s (φ k), hφ_spec k, lucas_iter' s u.ne_zero, map_one]
        have hvv : (v : K) = (u : K) ^ (6 ^ s) := Units.val_pow_eq_pow_val u (6 ^ s)
        simpa [hvv] using hv1
      exact mem_filter.mpr ⟨mem_univ _, hι_inj hιf⟩
    have hfiber : ∀ w ∈ S.image φ, (S.filter (fun k => φ k = w)).card ≤ 2 := by
      intro w hw
      obtain ⟨k₀, hk₀S, rfl⟩ := mem_image.mp hw
      have hk₀_lt : k₀ < n := mem_range.mp (mem_filter.mp hk₀S).1
      have hsub : S.filter (fun k => φ k = φ k₀) ⊆ {k₀, n - k₀} := by
        intro k hk
        have hkS : k ∈ S := (mem_filter.mp hk).1
        have hkeq : φ k = φ k₀ := (mem_filter.mp hk).2
        have hk_lt : k < n := mem_range.mp (mem_filter.mp hkS).1
        have hsum_eq :
            (ζ : K) ^ k + ((ζ : K) ^ k)⁻¹ = (ζ : K) ^ k₀ + ((ζ : K) ^ k₀)⁻¹ := by
          have h := congrArg ι hkeq
          rw [hφ_spec k, hφ_spec k₀] at h
          simpa [Units.val_pow_eq_pow_val] using h
        have hfact :
            ((ζ : K) ^ k + ((ζ : K) ^ k)⁻¹) - ((ζ : K) ^ k₀ + ((ζ : K) ^ k₀)⁻¹) =
              ((ζ : K) ^ k - (ζ : K) ^ k₀) * (1 - ((ζ : K) ^ (k + k₀))⁻¹) := by
          have h0 : (ζ : K) ≠ 0 := ζ.ne_zero
          have h1 : (ζ : K) ^ k ≠ 0 := pow_ne_zero k h0
          have h2 : (ζ : K) ^ k₀ ≠ 0 := pow_ne_zero k₀ h0
          have h3 : (ζ : K) ^ (k + k₀) ≠ 0 := pow_ne_zero (k + k₀) h0
          rw [pow_add]
          field_simp
          ring
        rw [← sub_eq_zero, hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hsum_eq
        simp only [mem_insert, mem_singleton]
        rcases hsum_eq with h1 | h2
        · have hu1 : ζ ^ k = ζ ^ k₀ := by
            apply Units.ext
            simpa [Units.val_pow_eq_pow_val] using h1
          have hmod : Nat.ModEq n k k₀ := by
            rw [← hζ_ord, ← pow_eq_pow_iff_modEq]
            exact hu1
          left
          change k % n = k₀ % n at hmod
          rw [Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hk₀_lt] at hmod
          exact hmod
        · have hu2 : ζ ^ (k + k₀) = 1 := by
            apply Units.ext
            have h' : (ζ : K) ^ (k + k₀) = 1 := by
              simpa using (congrArg Inv.inv h2).symm
            simpa [Units.val_pow_eq_pow_val] using h'
          have hd : n ∣ k + k₀ := by
            rw [← hζ_ord]
            exact orderOf_dvd_iff_pow_eq_one.mpr hu2
          obtain ⟨q, hq⟩ := hd
          have hq_lt : q < 2 := by nlinarith
          interval_cases q
          · left; omega
          · right; omega
      calc
        (S.filter (fun k => φ k = φ k₀)).card ≤ ({k₀, n - k₀} : Finset ℕ).card := card_le_card hsub
        _ ≤ 2 := card_le_two
    have hmul : S.card ≤ (S.image φ).card * 2 := by
      simpa [mul_comm] using Finset.card_le_mul_card_image S 2 hfiber
    have hcard_le : (S.image φ).card ≤ A.card := card_le_card hS_img
    omega
  omega
