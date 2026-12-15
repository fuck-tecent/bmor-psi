import Mathlib

namespace LucasReciprocalAux

open Polynomial

private noncomputable def gPoly (R : Type*) [CommRing R] : R[X] := X ^ 2 - C 2
private noncomputable def hPoly (R : Type*) [CommRing R] : R[X] := X ^ 3 - C 3 * X
private noncomputable def fPoly (R : Type*) [CommRing R] : R[X] := (hPoly R).comp (gPoly R)

private noncomputable def gIter (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => X
  | n + 1 => (gPoly R).comp (gIter R n)

private noncomputable def hIter (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => X
  | n + 1 => (hPoly R).comp (hIter R n)

private noncomputable def fIter (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => X
  | n + 1 => (fPoly R).comp (fIter R n)

private theorem gPoly_eval {R : Type*} [CommRing R] (x : R) :
    (gPoly R).eval x = x ^ 2 - 2 := by
  simp [gPoly]

private theorem hPoly_eval {R : Type*} [CommRing R] (x : R) :
    (hPoly R).eval x = x ^ 3 - 3 * x := by
  simp [hPoly]

private theorem fPoly_eval {R : Type*} [CommRing R] (x : R) :
    (fPoly R).eval x = (x ^ 2 - 2) ^ 3 - 3 * (x ^ 2 - 2) := by
  simp [fPoly, eval_comp, hPoly_eval, gPoly_eval]

private theorem gIter_eval {R : Type*} [CommRing R] (l : ℕ) (x : R) :
    (gIter R l).eval x = (fun z : R => z ^ 2 - 2)^[l] x := by
  induction l with
  | zero => simp [gIter]
  | succ l ih =>
    rw [gIter, eval_comp, ih, gPoly_eval, Function.iterate_succ_apply']

private theorem fIter_eval {R : Type*} [CommRing R] (s : ℕ) (x : R) :
    (fIter R s).eval x = (fun z : R => (z ^ 2 - 2) ^ 3 - 3 * (z ^ 2 - 2))^[s] x := by
  induction s with
  | zero => simp [fIter]
  | succ s ih =>
    rw [fIter, eval_comp, ih, fPoly_eval, Function.iterate_succ_apply']

private theorem fIter_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (s : ℕ) :
    (fIter R s).map φ = fIter S s := by
  induction s with
  | zero => simp [fIter]
  | succ s ih =>
    rw [fIter, fIter, Polynomial.map_comp, ih]
    congr 1
    simp [fPoly, gPoly, hPoly, map_ofNat]

private theorem gPoly_comp_hPoly (R : Type*) [CommRing R] :
    (gPoly R).comp (hPoly R) = (hPoly R).comp (gPoly R) := by
  simp only [gPoly, hPoly, sub_comp, pow_comp, mul_comp, C_comp, X_comp]
  have h2 : (C (2 : R) : R[X]) = 2 := map_ofNat C 2
  have h3 : (C (3 : R) : R[X]) = 3 := map_ofNat C 3
  rw [h2, h3]
  ring

private theorem gPoly_comp_hIter (R : Type*) [CommRing R] (l : ℕ) :
    (gPoly R).comp (hIter R l) = (hIter R l).comp (gPoly R) := by
  induction l with
  | zero => simp [hIter]
  | succ l ih =>
    rw [hIter, ← comp_assoc, gPoly_comp_hPoly, comp_assoc, ih, ← comp_assoc]

private theorem fIter_eq_hIter_comp_gIter (R : Type*) [CommRing R] (l : ℕ) :
    fIter R l = (hIter R l).comp (gIter R l) := by
  induction l with
  | zero => simp [fIter, hIter, gIter]
  | succ l ih =>
    rw [fIter, ih, fPoly, hIter, gIter]
    rw [comp_assoc, ← comp_assoc (gPoly R), gPoly_comp_hIter, comp_assoc, ← comp_assoc]

private theorem fIter_add (R : Type*) [CommRing R] (a b : ℕ) :
    fIter R (a + b) = (fIter R a).comp (fIter R b) := by
  induction a with
  | zero => simp [fIter]
  | succ a ih =>
    rw [Nat.succ_add, fIter, ih, fIter, comp_assoc]

private theorem gPoly_monic_deg (K : Type*) [Field K] :
    (gPoly K).Monic ∧ (gPoly K).natDegree = 2 := by
  have h1 : (gPoly K).natDegree = 2 := by
    unfold gPoly
    compute_degree!
  have h2 : (gPoly K).Monic := by
    unfold gPoly
    exact (monic_X_pow 2).sub_of_left (lt_of_le_of_lt degree_C_le (by simp))
  exact ⟨h2, h1⟩

private theorem hPoly_monic_deg (K : Type*) [Field K] :
    (hPoly K).Monic ∧ (hPoly K).natDegree = 3 := by
  have h1 : (hPoly K).natDegree = 3 := by
    unfold hPoly
    compute_degree!
  have h2 : (hPoly K).Monic := by
    unfold hPoly
    refine (monic_X_pow 3).sub_of_left ?_
    calc (C (3 : K) * X).degree ≤ (C (3 : K)).degree + X.degree := degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
      _ < 3 := by norm_num
      _ = (X ^ 3 : K[X]).degree := by simp
  exact ⟨h2, h1⟩

private theorem monic_comp_deg {K : Type*} [Field K] {P Q : K[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hdQ : 0 < Q.natDegree) :
    (P.comp Q).Monic ∧ (P.comp Q).natDegree = P.natDegree * Q.natDegree :=
  ⟨hP.comp hQ hdQ.ne', natDegree_comp⟩

private theorem fPoly_monic_deg (K : Type*) [Field K] :
    (fPoly K).Monic ∧ (fPoly K).natDegree = 6 := by
  obtain ⟨hgm, hgd⟩ := gPoly_monic_deg K
  obtain ⟨hhm, hhd⟩ := hPoly_monic_deg K
  obtain ⟨hm, hd⟩ := monic_comp_deg hhm hgm (by omega)
  exact ⟨hm, by unfold fPoly; rw [hd, hhd, hgd]⟩

private theorem gIter_monic_deg (K : Type*) [Field K] (l : ℕ) :
    (gIter K l).Monic ∧ (gIter K l).natDegree = 2 ^ l := by
  induction l with
  | zero => exact ⟨monic_X, natDegree_X⟩
  | succ l ih =>
    obtain ⟨hgm, hgd⟩ := gPoly_monic_deg K
    have hpos : 0 < (gIter K l).natDegree := by rw [ih.2]; positivity
    obtain ⟨hm, hd⟩ := monic_comp_deg hgm ih.1 hpos
    refine ⟨hm, ?_⟩
    rw [gIter, hd, hgd, ih.2, pow_succ']

private theorem hIter_monic_deg (K : Type*) [Field K] (l : ℕ) :
    (hIter K l).Monic ∧ (hIter K l).natDegree = 3 ^ l := by
  induction l with
  | zero => exact ⟨monic_X, natDegree_X⟩
  | succ l ih =>
    obtain ⟨hhm, hhd⟩ := hPoly_monic_deg K
    have hpos : 0 < (hIter K l).natDegree := by rw [ih.2]; positivity
    obtain ⟨hm, hd⟩ := monic_comp_deg hhm ih.1 hpos
    refine ⟨hm, ?_⟩
    rw [hIter, hd, hhd, ih.2, pow_succ']

private theorem fIter_monic_deg (K : Type*) [Field K] (s : ℕ) :
    (fIter K s).Monic ∧ (fIter K s).natDegree = 6 ^ s := by
  induction s with
  | zero => exact ⟨monic_X, natDegree_X⟩
  | succ s ih =>
    obtain ⟨hfm, hfd⟩ := fPoly_monic_deg K
    have hpos : 0 < (fIter K s).natDegree := by rw [ih.2]; positivity
    obtain ⟨hm, hd⟩ := monic_comp_deg hfm ih.1 hpos
    refine ⟨hm, ?_⟩
    rw [fIter, hd, hfd, ih.2, pow_succ']

private theorem hIter_eval_zero (R : Type*) [CommRing R] (l : ℕ) :
    (hIter R l).eval 0 = 0 := by
  induction l with
  | zero => simp [hIter]
  | succ l ih =>
    rw [hIter, eval_comp, ih, hPoly_eval]
    ring

private theorem fIter_eval_two (R : Type*) [CommRing R] (k : ℕ) :
    (fIter R k).eval 2 = 2 := by
  induction k with
  | zero => simp [fIter]
  | succ k ih =>
    rw [fIter, eval_comp, ih, fPoly_eval]
    ring

private theorem one_sub_fIter_eval_zero_ne_zero {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (k : ℕ) :
    (1 : ZMod p) - (fIter (ZMod p) k).eval 0 ≠ 0 := by
  match k with
  | 0 =>
    simp [fIter]
  | 1 =>
    rw [fIter, fIter, eval_comp, eval_X, fPoly_eval]
    have hval : (1 : ZMod p) - (((0 : ZMod p) ^ 2 - 2) ^ 3 - 3 * ((0 : ZMod p) ^ 2 - 2)) = (3 : ZMod p) := by
      ring
    rw [hval]
    intro h3
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  | k + 2 =>
    have hstep1 : (fIter (ZMod p) 1).eval 0 = (-2 : ZMod p) := by
      rw [fIter, fIter, eval_comp, eval_X, fPoly_eval]
      ring
    have hstep2 : (fIter (ZMod p) 2).eval 0 = (2 : ZMod p) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, fIter, eval_comp, hstep1, fPoly_eval]
      ring
    have hev : (fIter (ZMod p) (k + 2)).eval 0 = (2 : ZMod p) := by
      rw [fIter_add, eval_comp, hstep2, fIter_eval_two]
    rw [hev]
    have hval : (1 : ZMod p) - 2 = -1 := by ring
    rw [hval]
    exact neg_ne_zero.mpr one_ne_zero

private theorem fPoly_chebyshev {K : Type*} [Field K] {v : K} (hv : v ≠ 0) :
    (fPoly K).eval (v + v⁻¹) = v ^ 6 + (v ^ 6)⁻¹ := by
  rw [fPoly_eval]
  field_simp [hv]
  ring

private theorem fIter_chebyshev {K : Type*} [Field K] (s : ℕ) {v : K} (hv : v ≠ 0) :
    (fIter K s).eval (v + v⁻¹) = v ^ (6 ^ s) + (v ^ (6 ^ s))⁻¹ := by
  induction s with
  | zero => simp [fIter]
  | succ s ih =>
    rw [fIter, eval_comp, ih, fPoly_chebyshev (pow_ne_zero _ hv)]
    rw [← pow_mul, ← pow_succ]

private theorem frobenius_mem_zmod {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] (hp : 2 ≤ p) (y : K) (hy : y ^ p = y) :
    ∃ w : ZMod p, algebraMap (ZMod p) K w = y := by
  classical
  let S : Finset K := Finset.univ.image (algebraMap (ZMod p) K)
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective,
        Finset.card_univ, ZMod.card]
  by_contra hnot
  have hynot : y ∉ S := by
    intro hmem
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
    exact hnot ⟨w, hw⟩
  let P : K[X] := X ^ p - X
  have hPdeg : P.natDegree = p := by
    dsimp only [P]
    have h1 : (X : K[X]).natDegree < (X ^ p : K[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      omega
    rw [natDegree_sub_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hPdeg
    omega
  have hsub : insert y S ⊆ P.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]
    dsimp only [P]
    simp only [eval_sub, eval_pow, eval_X]
    rcases Finset.mem_insert.mp hz with rfl | hzS
    · exact sub_eq_zero.mpr hy
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hzS
      rw [← map_pow, ZMod.pow_card, sub_self]
  have hle1 : (insert y S).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hle3 : P.roots.card ≤ P.natDegree := card_roots' P
  rw [Finset.card_insert_of_notMem hynot, hScard] at hle1
  omega

private theorem order_six_sum_eq_one {K : Type*} [Field K] {ζu : Kˣ} (hord : orderOf ζu = 6) :
    (ζu : K) + (ζu : K)⁻¹ = 1 := by
  set ζ : K := (ζu : K)
  have hζ_ne0 : ζ ≠ 0 := Units.ne_zero _
  have hζ6 : ζ ^ 6 = 1 := by
    dsimp only [ζ]
    rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  have hζ3_ne1 : ζ ^ 3 ≠ 1 := by
    intro h3
    have h3u : ζu ^ 3 = 1 := by
      apply Units.ext
      simpa [ζ] using h3
    have h6dvd3 : 6 ∣ 3 := by
      rw [← hord]
      exact orderOf_dvd_iff_pow_eq_one.mpr h3u
    omega
  have hζ3 : ζ ^ 3 = -1 := by
    have hfac : (ζ ^ 3 - 1) * (ζ ^ 3 + 1) = 0 := by linear_combination hζ6
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hζ3_ne1
    · linear_combination h
  have hζ_ne_neg1 : ζ ≠ -1 := by
    intro hm1
    have h2u : ζu ^ 2 = 1 := by
      apply Units.ext
      have : ζ ^ 2 = 1 := by rw [hm1]; ring
      simpa [ζ] using this
    have h6dvd2 : 6 ∣ 2 := by
      rw [← hord]
      exact orderOf_dvd_iff_pow_eq_one.mpr h2u
    omega
  have hquad : ζ ^ 2 - ζ + 1 = 0 := by
    have hfac : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by linear_combination hζ3
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (by linear_combination h : ζ = -1) hζ_ne_neg1
    · exact h
  field_simp [hζ_ne0]
  linear_combination hquad

private theorem exists_unit_of_order {p s : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hdvd : 6 ^ (s + 1) ∣ p + 1) :
    ∃ u : (GaloisField p 2)ˣ, orderOf u = 6 ^ (s + 1) := by
  let K := GaloisField p 2
  let : Fintype Kˣ := Fintype.ofFinite Kˣ
  have hcardK : Nat.card K = p ^ 2 := GaloisField.card p 2 (by norm_num)
  have hcardU : Fintype.card Kˣ = p ^ 2 - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, hcardK]
  have h6dvdU : 6 ^ (s + 1) ∣ p ^ 2 - 1 := by
    have hfact : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rw [hfact]
    exact dvd_mul_of_dvd_right hdvd (p - 1)
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g0 : orderOf g₀ = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, Nat.card_units, hcardK]
  set d := 6 ^ (s + 1)
  set m := (p ^ 2 - 1) / d
  have hdm : d * m = p ^ 2 - 1 := Nat.mul_div_cancel' h6dvdU
  have hp2 : 25 ≤ p ^ 2 := by nlinarith
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm0', mul_zero] at hdm
    have : 24 ≤ p ^ 2 - 1 := by omega
    omega
  refine ⟨g₀ ^ m, ?_⟩
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [← pow_mul, mul_comm, hdm, ← hord_g0, pow_orderOf_eq_one]
  · have h1 : g₀ ^ (m * orderOf (g₀ ^ m)) = 1 := by
      rw [pow_mul, pow_orderOf_eq_one]
    have h2 : d * m ∣ m * orderOf (g₀ ^ m) := by
      rw [hdm, ← hord_g0]
      exact orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [mul_comm d m] at h2
    exact (mul_dvd_mul_iff_left hm_pos.ne').mp h2

private theorem exists_many_roots_of_unit {p s : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] (hp : 5 ≤ p) (hdvd : 6 ^ (s + 1) ∣ p + 1)
    (u : Kˣ) (hord_u : orderOf u = 6 ^ (s + 1)) :
    6 ^ s ≤ (Finset.univ.filter (fun w : ZMod p =>
      (fun X : ZMod p => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2))^[s] w = 1)).card := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  set d := 6 ^ (s + 1)
  have hu_pow_d : u ^ d = 1 := by
    rw [← hord_u, pow_orderOf_eq_one]
  have hu_pow_p1 : u ^ (p + 1) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hord_u]
    exact hdvd
  have hζ_ord6 : orderOf (u ^ (6 ^ s)) = 6 := by
    have h1 : (u ^ (6 ^ s)) ^ 6 = 1 := by
      rw [← pow_mul, ← pow_succ, hu_pow_d]
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_iff_pow_eq_one.mpr h1
    · have h2 : u ^ (6 ^ s * orderOf (u ^ (6 ^ s))) = 1 := by
        rw [pow_mul, pow_orderOf_eq_one]
      have h3 : d ∣ 6 ^ s * orderOf (u ^ (6 ^ s)) := by
        rw [← hord_u]
        exact orderOf_dvd_iff_pow_eq_one.mpr h2
      have h3' : 6 ^ s * 6 ∣ 6 ^ s * orderOf (u ^ (6 ^ s)) := by
        rwa [← pow_succ]
      exact (mul_dvd_mul_iff_left (by positivity : (6 ^ s : ℕ) ≠ 0)).mp h3'
  have hζ_sum : ((u ^ (6 ^ s) : Kˣ) : K) + (((u ^ (6 ^ s) : Kˣ) : K))⁻¹ = 1 :=
    order_six_sum_eq_one hζ_ord6
  let xK : ℕ → K := fun j => ((u ^ (6 * j + 1) : Kˣ) : K) + (((u ^ (6 * j + 1) : Kˣ) : K))⁻¹
  have hxK_frob : ∀ j : ℕ, (xK j) ^ p = xK j := by
    intro j
    set v : Kˣ := u ^ (6 * j + 1)
    have hvp1 : v ^ (p + 1) = 1 := by
      dsimp only [v]
      rw [← pow_mul, mul_comm, pow_mul, hu_pow_p1, one_pow]
    have hvp : (v : K) ^ p = (v : K)⁻¹ := by
      have h1 : (v : K) ^ p * (v : K) = 1 := by
        rw [← pow_succ, ← Units.val_pow_eq_pow_val, hvp1, Units.val_one]
      exact eq_inv_of_mul_eq_one_left h1
    have hvip : ((v : K)⁻¹) ^ p = (v : K) := by
      rw [inv_pow, hvp, inv_inv]
    dsimp only [xK]
    change ((v : K) + (v : K)⁻¹) ^ p = (v : K) + (v : K)⁻¹
    rw [add_pow_char, hvp, hvip, add_comm]
  have hxK_eval : ∀ j : ℕ, (fIter K s).eval (xK j) = 1 := by
    intro j
    set v : Kˣ := u ^ (6 * j + 1)
    have hvpow : (v : K) ^ (6 ^ s) = ((u ^ (6 ^ s) : Kˣ) : K) := by
      dsimp only [v]
      rw [← Units.val_pow_eq_pow_val, ← pow_mul]
      have hexp : (6 * j + 1) * 6 ^ s = d * j + 6 ^ s := by
        dsimp only [d]
        rw [pow_succ']
        ring
      rw [hexp, pow_add, pow_mul, hu_pow_d, one_pow, one_mul]
    dsimp only [xK]
    change (fIter K s).eval ((v : K) + (v : K)⁻¹) = 1
    rw [fIter_chebyshev s (Units.ne_zero v), hvpow, hζ_sum]
  have hxK_inj : ∀ i ∈ Finset.range (6 ^ s), ∀ j ∈ Finset.range (6 ^ s),
      xK i = xK j → i = j := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    set a : K := ((u ^ (6 * i + 1) : Kˣ) : K)
    set b : K := ((u ^ (6 * j + 1) : Kˣ) : K)
    have ha0 : a ≠ 0 := Units.ne_zero _
    have hb0 : b ≠ 0 := Units.ne_zero _
    have hfac : (a - b) * (a * b - 1) = 0 := by
      have h1 : a + a⁻¹ = b + b⁻¹ := hij
      have h2 : a * b * (a + a⁻¹) = a * b * (b + b⁻¹) := congrArg (fun t => a * b * t) h1
      have haa : a * b * a⁻¹ = b := by field_simp [ha0]
      have hbb : a * b * b⁻¹ = a := by field_simp [hb0]
      linear_combination h2 - haa + hbb
    rcases mul_eq_zero.mp hfac with heq | hinv
    · have hab : a = b := sub_eq_zero.mp heq
      have hu_eq : u ^ (6 * i + 1) = u ^ (6 * j + 1) := Units.ext hab
      have hmod : (6 * i + 1) % d = (6 * j + 1) % d := by
        rw [← hord_u]
        exact pow_eq_pow_iff_modEq.mp hu_eq
      have hlt_i : 6 * i + 1 < d := by dsimp only [d]; rw [pow_succ']; omega
      have hlt_j : 6 * j + 1 < d := by dsimp only [d]; rw [pow_succ']; omega
      rw [Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_j] at hmod
      omega
    · have hab1 : a * b = 1 := sub_eq_zero.mp hinv
      have hu1 : u ^ (6 * i + 1 + (6 * j + 1)) = 1 := by
        apply Units.ext
        rw [pow_add, Units.val_mul, Units.val_one]
        exact hab1
      have hd_dvd_sum : d ∣ 6 * i + 1 + (6 * j + 1) := by
        rw [← hord_u]
        exact orderOf_dvd_iff_pow_eq_one.mpr hu1
      have h6_dvd_d : 6 ∣ d := dvd_pow_self 6 (Nat.succ_ne_zero s)
      have h6_dvd_sum : 6 ∣ 6 * i + 1 + (6 * j + 1) := h6_dvd_d.trans hd_dvd_sum
      omega
  let W : Finset (ZMod p) := Finset.univ.filter (fun w : ZMod p =>
    (fun X : ZMod p => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2))^[s] w = 1)
  have hpick : ∀ j : ℕ, ∃ w : ZMod p, algebraMap (ZMod p) K w = xK j :=
    fun j => frobenius_mem_zmod (by omega) (xK j) (hxK_frob j)
  let φ : ℕ → ZMod p := fun j => (hpick j).choose
  have hφ_eq : ∀ j : ℕ, algebraMap (ZMod p) K (φ j) = xK j :=
    fun j => (hpick j).choose_spec
  have hφ_mem : ∀ j ∈ Finset.range (6 ^ s), φ j ∈ W := by
    intro j _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← fIter_eval]
    apply (algebraMap (ZMod p) K).injective
    have hmap : algebraMap (ZMod p) K ((fIter (ZMod p) s).eval (φ j)) =
        (fIter K s).eval (algebraMap (ZMod p) K (φ j)) := by
      rw [← eval_map_apply, fIter_map]
    rw [hmap, hφ_eq, hxK_eval, map_one]
  have hφ_inj : Set.InjOn φ (Finset.range (6 ^ s)) := by
    intro i hi j hj hij
    apply hxK_inj i hi j hj
    rw [← hφ_eq i, ← hφ_eq j, hij]
  calc 6 ^ s = (Finset.range (6 ^ s)).card := (Finset.card_range _).symm
    _ = ((Finset.range (6 ^ s)).image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
    _ ≤ W.card := Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem)

private theorem exists_many_roots {p s : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hdvd : 6 ^ (s + 1) ∣ p + 1) :
    6 ^ s ≤ (Finset.univ.filter (fun w : ZMod p =>
      (fun X : ZMod p => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2))^[s] w = 1)).card := by
  obtain ⟨u, hu⟩ := exists_unit_of_order hp hdvd
  exact exists_many_roots_of_unit hp hdvd u hu

end LucasReciprocalAux

theorem Conjectures.PrimeCertificates.LucasReciprocal : (by
  classical
  exact
    ∀ (p s l : ℕ) [Fact (Nat.Prime p)], 5 ≤ p → 6 ^ (s + 1) ∣ p + 1 → l ≤ s →
      let f := fun X : ZMod p => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2)
      let g := fun X : ZMod p => X ^ 2 - 2
      let ok := fun B : Polynomial (ZMod p) =>
        ∀ w : ZMod p, f^[s] w = 1 → B.eval w * g^[l] w = 1
      (∃ B : Polynomial (ZMod p), ok B ∧ B.natDegree = 6 ^ s - 2 ^ l) ∧
        ∀ B : Polynomial (ZMod p), ok B → 6 ^ s - 2 ^ l ≤ B.natDegree) := by
  classical
  open Polynomial in
  intro p s l _ hp hdvd hls
  dsimp only
  set f := fun X : ZMod p => (X ^ 2 - 2) ^ 3 - 3 * (X ^ 2 - 2)
  set g := fun X : ZMod p => X ^ 2 - 2
  set ok := fun B : (ZMod p)[X] => ∀ w : ZMod p, f^[s] w = 1 → B.eval w * g^[l] w = 1
  obtain ⟨hgm, hgd⟩ := LucasReciprocalAux.gIter_monic_deg (ZMod p) l
  obtain ⟨hhm, hhd⟩ := LucasReciprocalAux.hIter_monic_deg (ZMod p) l
  obtain ⟨hfm, hfd⟩ := LucasReciprocalAux.fIter_monic_deg (ZMod p) (s - l)
  constructor
  · let Q : (ZMod p)[X] := (LucasReciprocalAux.fIter (ZMod p) (s - l)).comp
      (LucasReciprocalAux.hIter (ZMod p) l)
    have hQ_comp : Q.comp (LucasReciprocalAux.gIter (ZMod p) l) =
        LucasReciprocalAux.fIter (ZMod p) s := by
      dsimp only [Q]
      rw [comp_assoc, ← LucasReciprocalAux.fIter_eq_hIter_comp_gIter,
          ← LucasReciprocalAux.fIter_add, Nat.sub_add_cancel hls]
    have hQ_monic_deg : Q.Monic ∧ Q.natDegree = 6 ^ (s - l) * 3 ^ l := by
      have hpos : 0 < (LucasReciprocalAux.hIter (ZMod p) l).natDegree := by rw [hhd]; positivity
      obtain ⟨hm, hd⟩ := LucasReciprocalAux.monic_comp_deg hfm hhm hpos
      exact ⟨hm, by dsimp only [Q]; rw [hd, hfd, hhd]⟩
    set c : ZMod p := Q.eval 0
    have hc_eq : c = (LucasReciprocalAux.fIter (ZMod p) (s - l)).eval 0 := by
      dsimp only [c, Q]
      rw [eval_comp, LucasReciprocalAux.hIter_eval_zero]
    have h1c_ne0 : 1 - c ≠ 0 := by
      rw [hc_eq]
      exact LucasReciprocalAux.one_sub_fIter_eval_zero_ne_zero hp (s - l)
    have hroot0 : (Q - C c).IsRoot 0 := by
      simp [IsRoot.def, c]
    have hXdvd : X ∣ Q - C c := by
      simpa using dvd_iff_isRoot.mpr hroot0
    obtain ⟨R, hR⟩ := hXdvd
    have hQdeg_pos : 1 ≤ Q.natDegree := by
      rw [hQ_monic_deg.2]
      exact Nat.mul_pos (by positivity) (by positivity)
    have hQsub_deg : (Q - C c).natDegree = Q.natDegree := by
      apply natDegree_sub_eq_left_of_natDegree_lt
      rw [natDegree_C]
      omega
    have hRne0 : R ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hR
      have : (Q - C c).natDegree = 0 := by rw [hR, natDegree_zero]
      omega
    have hRdeg : R.natDegree = 6 ^ (s - l) * 3 ^ l - 1 := by
      have h1 : (X * R).natDegree = 1 + R.natDegree := by
        rw [natDegree_mul X_ne_zero hRne0, natDegree_X]
      rw [← hR, hQsub_deg, hQ_monic_deg.2] at h1
      omega
    let B : (ZMod p)[X] := C (1 - c)⁻¹ * R.comp (LucasReciprocalAux.gIter (ZMod p) l)
    refine ⟨B, ?_, ?_⟩
    · intro w hw
      have hfs : (LucasReciprocalAux.fIter (ZMod p) s).eval w = 1 := by
        rw [LucasReciprocalAux.fIter_eval]
        exact hw
      have hgl : (LucasReciprocalAux.gIter (ZMod p) l).eval w = g^[l] w :=
        LucasReciprocalAux.gIter_eval l w
      have hQeval : Q.eval (g^[l] w) = 1 := by
        rw [← hgl, ← eval_comp, hQ_comp, hfs]
      have hXR : g^[l] w * R.eval (g^[l] w) = 1 - c := by
        calc g^[l] w * R.eval (g^[l] w)
            = (X * R).eval (g^[l] w) := by simp
          _ = (Q - C c).eval (g^[l] w) := by rw [← hR]
          _ = Q.eval (g^[l] w) - c := by simp
          _ = 1 - c := by rw [hQeval]
      dsimp only [B]
      rw [eval_mul, eval_C, eval_comp, hgl]
      calc (1 - c)⁻¹ * R.eval (g^[l] w) * g^[l] w
          = (1 - c)⁻¹ * (g^[l] w * R.eval (g^[l] w)) := by ring
        _ = (1 - c)⁻¹ * (1 - c) := by rw [hXR]
        _ = 1 := inv_mul_cancel₀ h1c_ne0
    · dsimp only [B]
      rw [natDegree_C_mul (inv_ne_zero h1c_ne0), natDegree_comp, hRdeg, hgd]
      have hmul_eq : 6 ^ (s - l) * 3 ^ l * 2 ^ l = 6 ^ s := by
        calc 6 ^ (s - l) * 3 ^ l * 2 ^ l = 6 ^ (s - l) * (3 * 2) ^ l := by rw [mul_pow, mul_assoc]
          _ = 6 ^ (s - l) * 6 ^ l := by norm_num
          _ = 6 ^ (s - l + l) := by rw [← pow_add]
          _ = 6 ^ s := by rw [Nat.sub_add_cancel hls]
      have hge1 : 1 ≤ 6 ^ (s - l) * 3 ^ l := Nat.mul_pos (by positivity) (by positivity)
      zify [hge1, show 2 ^ l ≤ 6 ^ s by
        calc 2 ^ l ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hls
          _ ≤ 6 ^ s := Nat.pow_le_pow_left (by omega) s]
      have hmul_z : ((6 ^ (s - l) * 3 ^ l : ℕ) : ℤ) * ((2 ^ l : ℕ) : ℤ) = ((6 ^ s : ℕ) : ℤ) := by
        exact_mod_cast hmul_eq
      linarith
  · intro B hBok
    let W : Finset (ZMod p) := Finset.univ.filter (fun w : ZMod p => f^[s] w = 1)
    have hWcard : 6 ^ s ≤ W.card := LucasReciprocalAux.exists_many_roots hp hdvd
    have hWne : W.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hWcard)
    have hBne0 : B ≠ 0 := by
      intro h0
      obtain ⟨w, hw⟩ := hWne
      have hw1 : f^[s] w = 1 := (Finset.mem_filter.mp hw).2
      have h1 := hBok w hw1
      rw [h0, eval_zero, zero_mul] at h1
      exact zero_ne_one h1
    let D : (ZMod p)[X] := B * LucasReciprocalAux.gIter (ZMod p) l - 1
    have hgne0 : LucasReciprocalAux.gIter (ZMod p) l ≠ 0 := hgm.ne_zero
    have hBg_deg : (B * LucasReciprocalAux.gIter (ZMod p) l).natDegree = B.natDegree + 2 ^ l := by
      rw [natDegree_mul hBne0 hgne0, hgd]
    have hD_deg : D.natDegree = B.natDegree + 2 ^ l := by
      dsimp only [D]
      have hlt : (1 : (ZMod p)[X]).natDegree < (B * LucasReciprocalAux.gIter (ZMod p) l).natDegree := by
        rw [natDegree_one, hBg_deg]
        have : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by omega)
        omega
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hBg_deg]
    have hDne0 : D ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hD_deg
      have : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by omega)
      omega
    have hsub : W ⊆ D.roots.toFinset := by
      intro w hw
      rw [Multiset.mem_toFinset, mem_roots hDne0, IsRoot.def]
      dsimp only [D]
      rw [eval_sub, eval_mul, eval_one, LucasReciprocalAux.gIter_eval,
          hBok w (Finset.mem_filter.mp hw).2, sub_self]
    have hle1 : W.card ≤ D.roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : D.roots.toFinset.card ≤ D.roots.card := Multiset.toFinset_card_le _
    have hle3 : D.roots.card ≤ D.natDegree := card_roots' D
    omega
