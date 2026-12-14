import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section CommonHelpers

omit [CharZero k] [IsAlgClosed k] in
private theorem poly_eq_C_mul_pow_of_rootMult {R : k[X]} {α : k} {d : ℕ}
    (hR : R ≠ 0) (hdeg : R.natDegree = d) (hrm : R.rootMultiplicity α = d) :
    ∃ a : k, a ≠ 0 ∧ R = C a * (X - C α) ^ d := by
  obtain ⟨S, hS⟩ := pow_rootMultiplicity_dvd R α
  rw [hrm] at hS
  have hS_ne : S ≠ 0 := by intro h; apply hR; rw [hS, h, mul_zero]
  have hS_deg : S.natDegree = 0 := by
    have h1 := congrArg natDegree hS
    rw [hdeg, natDegree_mul (pow_ne_zero d (X_sub_C_ne_zero α)) hS_ne, natDegree_pow,
      natDegree_X_sub_C, mul_one] at h1
    omega
  have hS_C : S = C (S.coeff 0) := eq_C_of_natDegree_eq_zero hS_deg
  have ha_ne : S.coeff 0 ≠ 0 := by intro h; apply hS_ne; rw [hS_C, h, map_zero]
  refine ⟨S.coeff 0, ha_ne, ?_⟩
  rw [hS, mul_comm]; conv_lhs => rw [hS_C]

private theorem deg_eq_zero_of_sq_dvd_binomial {p q : k[X]} {N : ℕ} {a b : k}
    (hN : 1 ≤ N) (ha : a ≠ 0) (hb : b ≠ 0) (h : p * q ^ 2 = C a * X ^ N + C b) :
    q.natDegree = 0 := by
  by_contra hpos
  have hq_ne : q ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q (by
    rw [degree_eq_natDegree hq_ne]; exact_mod_cast hpos)
  have h0 : (C a * X ^ N + C b).eval z = 0 := by
    rw [← h, eval_mul, eval_pow, hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hd : (C a * X ^ N + C b).derivative.eval z = 0 := by
    simp [← h, derivative_mul, derivative_pow, IsRoot.def.mp hz]
  have hder : (C a * X ^ N + C b).derivative = C (a * (N : k)) * X ^ (N - 1) := by
    rw [derivative_add, derivative_C, add_zero, derivative_C_mul, derivative_X_pow,
      ← mul_assoc, ← C_mul]
  rw [hder, eval_mul, eval_C, eval_pow, eval_X] at hd
  have hNz : (N : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzpow : z ^ (N - 1) = 0 := (mul_eq_zero.mp hd).resolve_left (mul_ne_zero ha hNz)
  by_cases hN1 : N = 1
  · subst hN1; simp at hzpow
  · have hz0 : z = 0 := eq_zero_of_pow_eq_zero hzpow
    simp [hz0, zero_pow (by omega : N ≠ 0)] at h0
    exact hb h0

omit [CharZero k] [IsAlgClosed k] in
private theorem embedY_C (a : k) : embedY (C a) = (single (0 : ℤ) a : L1 k) := by
  simpa using embedY_monomial 0 a

omit [CharZero k] [IsAlgClosed k] in
private theorem embedY_X_pow (n : ℕ) : embedY ((X : k[X]) ^ n) = (single (n : ℤ) (1 : k) : L1 k) := by
  rw [← monomial_one_right_eq_X_pow, embedY_monomial]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_ofNat_eq_single (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : L1 k) = single (0 : ℤ) (OfNat.ofNat n : k) := by
  rw [← Nat.cast_ofNat (R := L1 k), ← Nat.cast_ofNat (R := k), L1_single_zero_nat]

omit [CharZero k] [IsAlgClosed k] in
private theorem dY_ofNat_mul (n : ℕ) [n.AtLeastTwo] (f : L1 k) :
    dY ((OfNat.ofNat n : L1 k) * f) = (OfNat.ofNat n : L1 k) * dY f := by
  rw [L1_ofNat_eq_single n, ← L1_smul_eq_single_mul, map_smul, L1_smul_eq_single_mul, ← L1_ofNat_eq_single n]

omit [CharZero k] [IsAlgClosed k] in
private theorem dY_sq (f : L1 k) : dY (f ^ 2) = 2 * f * dY f := by
  rw [pow_two, dY_mul]; ring

omit [CharZero k] [IsAlgClosed k] in
private theorem dY_cube (f : L1 k) : dY (f ^ 3) = 3 * f ^ 2 * dY f := by
  rw [pow_succ, pow_two, dY_mul, dY_mul]; ring

omit [CharZero k] [IsAlgClosed k] in
private theorem embedY_injective : Function.Injective (embedY (k := k)) := by
  intro p q h; ext n
  have hc := congrArg (fun f : L1 k => f.coeff (n : ℤ)) h
  rw [embedY_coeff, embedY_coeff] at hc; simpa using hc

omit [CharZero k] [IsAlgClosed k] in
private theorem liftL1_monomial_one_C (c : k) :
    liftL1 (monomial 1 (C c)) = C (single (0 : ℤ) c) * X := by
  ext i
  rw [liftL1_coeff, coeff_monomial]
  rcases i with _ | _ | m <;> simp [embedY_C]

omit [CharZero k] [IsAlgClosed k] in
private theorem jac9_C_mul (a b : k) (P Q : Polynomial (Polynomial k)) :
    jac9 (C (C a) * P) (C (C b) * Q) = C (C (a * b)) * jac9 P Q := by
  have hdy : ∀ (r : k) (F : Polynomial (Polynomial k)), dy9 (C (C r) * F) = C (C r) * dy9 F := by
    intro r F
    apply Polynomial.ext; intro i
    rw [dyCoeff9, coeff_C_mul, derivative_C_mul, coeff_C_mul, dyCoeff9]
  rw [jac9, derivative_C_mul, derivative_C_mul, hdy, hdy, jac9, map_mul, map_mul]
  ring

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_mul_min {f g : L1 k}
    (hsf : f.coeff.support.Nonempty) (hsg : g.coeff.support.Nonempty) :
    (f * g).coeff (f.coeff.support.min' hsf + g.coeff.support.min' hsg) =
      f.coeff (f.coeff.support.min' hsf) * g.coeff (g.coeff.support.min' hsg) := by
  set fmin := f.coeff.support.min' hsf
  set gmin := g.coeff.support.min' hsg
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single fmin]
  · rw [Finsupp.sum_eq_single gmin]
    · simp
    · intro j _ hne; simp [show fmin + j ≠ fmin + gmin by omega]
    · intro _; simp
  · intro i hi _
    rw [Finsupp.sum, Finset.sum_eq_zero]
    intro j hj
    have hi_ge : fmin ≤ i := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hi)
    have hj_ge : gmin ≤ j := Finset.min'_le _ _ hj
    simp [show i + j ≠ fmin + gmin by omega]
  · intro _; simp

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_mul_eq_zero {f g : L1 k} (h : f * g = 0) : f = 0 ∨ g = 0 := by
  by_contra hne; push Not at hne
  have hsf : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun hc => hne.1 (AddMonoidAlgebra.ext hc)
  have hsg : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun hc => hne.2 (AddMonoidAlgebra.ext hc)
  have hfmin := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsf)
  have hgmin := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsg)
  have hz : (f * g).coeff (f.coeff.support.min' hsf + g.coeff.support.min' hsg) = 0 := by
    rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact mul_ne_zero hfmin hgmin ((L1_coeff_mul_min hsf hsg).symm.trans hz)

private theorem L1_sq_ne_binomial {v : L1 k} {m : ℤ} {A B : k}
    (hm : m ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (h : v * v = single m A + single 0 B) : False := by
  have hv_ne : v ≠ 0 := by
    rintro rfl; rw [zero_mul] at h
    have hc := congrArg (fun f : L1 k => f.coeff 0) h
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne hm.symm, Finsupp.single_eq_same, zero_add] at hc
    exact hB hc.symm
  have hsv : v.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun hc => hv_ne (AddMonoidAlgebra.ext hc)
  let lo := v.coeff.support.min' hsv
  have hlo_nz : v.coeff lo ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsv)
  have hlo_mem : lo + lo = m ∨ lo + lo = 0 := by
    have hnz : (v * v).coeff (lo + lo) ≠ 0 :=
      (L1_coeff_mul_min hsv hsv).symm ▸ mul_ne_zero hlo_nz hlo_nz
    rw [h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single] at hnz
    by_contra hnot; push Not at hnot
    rw [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2, add_zero] at hnz
    exact hnz rfl
  have hlo_le : ∀ n ∈ v.coeff.support, lo ≤ n := fun n hn => Finset.min'_le _ _ hn
  have hlo_le_any : ∀ t : ℤ, (v * v).coeff t ≠ 0 → 2 * lo ≤ t := by
    intro t ht; by_contra hgt; apply ht
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
    intro i hi; rw [Finsupp.sum, Finset.sum_eq_zero]; intro j hj
    have := hlo_le i hi; have := hlo_le j hj
    simp [show i + j ≠ t by omega]
  have hlo_le_m : 2 * lo ≤ m := hlo_le_any m (by
    rw [h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hm, add_zero]
    exact hA)
  have hlo_le_0 : 2 * lo ≤ 0 := hlo_le_any 0 (by
    rw [h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hm.symm, Finsupp.single_eq_same, zero_add]
    exact hB)
  obtain ⟨p, hp_eq, _⟩ := L1_to_poly_of_lower_bound hlo_le
  have hp2 : embedY (p * p) = single (-2 * lo + m) A + single (-2 * lo) B := by
    have hs : (single (-lo) (1 : k) : L1 k) * single (-lo) 1 = single (-2 * lo) 1 := by
      rw [L1_single_mul_single, one_mul]; congr 1; ring
    calc embedY (p * p) = single (-lo) 1 * v * (single (-lo) 1 * v) := by rw [map_mul, hp_eq]
      _ = single (-lo) 1 * single (-lo) 1 * (v * v) := by ring
      _ = single (-2 * lo) 1 * (single m A + single 0 B) := by rw [hs, h]
      _ = single (-2 * lo + m) A + single (-2 * lo) B := by
          rw [mul_add, L1_single_mul_single, L1_single_mul_single, one_mul, one_mul, add_zero]
  have hpoly_case : ∃ (N : ℕ) (a b : k), 1 ≤ N ∧ a ≠ 0 ∧ b ≠ 0 ∧ p ^ 2 = C a * X ^ N + C b := by
    rcases hlo_mem with hlm | hl0
    · refine ⟨(-m).toNat, B, A, by omega, hB, hA, ?_⟩
      apply embedY_injective
      rw [pow_two, hp2, show -2 * lo + m = 0 by omega, show -2 * lo = ((-m).toNat : ℤ) by omega,
        map_add, map_mul, embedY_C, embedY_C, embedY_X_pow, L1_single_mul_single, zero_add,
        mul_one, add_comm]
    · refine ⟨m.toNat, A, B, by omega, hA, hB, ?_⟩
      apply embedY_injective
      rw [pow_two, hp2, show -2 * lo + m = (m.toNat : ℤ) by omega, show -2 * lo = 0 by omega,
        map_add, map_mul, embedY_C, embedY_C, embedY_X_pow, L1_single_mul_single, zero_add, mul_one]
  obtain ⟨N, a, b, hN, ha, hb, hp2_eq⟩ := hpoly_case
  have hdeg0 : p.natDegree = 0 :=
    deg_eq_zero_of_sq_dvd_binomial hN ha hb (by rw [one_mul]; exact hp2_eq)
  have hdeg_lhs : (p ^ 2).natDegree = 0 := by rw [natDegree_pow, hdeg0, mul_zero]
  have hdeg_rhs : (C a * X ^ N + C b).natDegree = N := by
    rw [natDegree_add_C, natDegree_C_mul_X_pow N a ha]
  rw [hp2_eq, hdeg_rhs] at hdeg_lhs; omega

private theorem L1jac_add_left (P₁ P₂ Q : (L1 k)[X]) :
    L1jac (P₁ + P₂) Q = L1jac P₁ Q + L1jac P₂ Q := by
  simp only [L1jac, derivative_add, map_add]; ring

private theorem L1jac_add_right (P Q₁ Q₂ : (L1 k)[X]) :
    L1jac P (Q₁ + Q₂) = L1jac P Q₁ + L1jac P Q₂ := by
  simp only [L1jac, derivative_add, map_add]; ring

private theorem L1jac_sub_right (P Q₁ Q₂ : (L1 k)[X]) :
    L1jac P (Q₁ - Q₂) = L1jac P Q₁ - L1jac P Q₂ := by
  simp only [L1jac, derivative_sub, map_sub]; ring

private theorem L1jac_self (P : (L1 k)[X]) : L1jac P P = 0 := by simp only [L1jac]; ring

private theorem L1jac_anticomm (P Q : (L1 k)[X]) : L1jac P Q = -L1jac Q P := by
  simp only [L1jac]; ring

private theorem L1jac_mul_right (P Q₁ Q₂ : (L1 k)[X]) :
    L1jac P (Q₁ * Q₂) = Q₁ * L1jac P Q₂ + Q₂ * L1jac P Q₁ := by
  simp only [L1jac, derivative_mul, dYP_mul]; ring

private theorem L1jac_mul_left (P₁ P₂ Q : (L1 k)[X]) :
    L1jac (P₁ * P₂) Q = P₁ * L1jac P₂ Q + P₂ * L1jac P₁ Q := by
  simp only [L1jac, derivative_mul, dYP_mul]; ring

private theorem L1jac_C_const_left (a : k) (Q : (L1 k)[X]) :
    L1jac (C (single (0 : ℤ) a : L1 k)) Q = 0 := by
  simp only [L1jac, derivative_C, dYP_C, dY_single_zero, map_zero, zero_mul, sub_self]

private theorem L1jac_C_const_right (P : (L1 k)[X]) (a : k) :
    L1jac P (C (single (0 : ℤ) a : L1 k)) = 0 := by
  simp only [L1jac, derivative_C, dYP_C, dY_single_zero, map_zero, mul_zero, sub_self]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_single_mul_coeff (m : ℤ) (a : k) (f : L1 k) (n : ℤ) :
    (single m a * f).coeff n = a * f.coeff (n - m) := by
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_eq_single (n - m)]
  · rw [ite_eq_left (by ring)]
  · intro j _ hne; rw [ite_eq_right (by omega)]
  · intro _; simp

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_cancel_single {m : ℤ} {a : k} (ha : a ≠ 0) {x y : L1 k}
    (h : single m a * x = single m a * y) : x = y := by
  have h1 := congrArg (fun z : L1 k => single (-m) a⁻¹ * z) h
  simpa only [← mul_assoc, L1_single_mul_single, neg_add_cancel, inv_mul_cancel₀ ha,
    show (single (0 : ℤ) (1 : k) : L1 k) = 1 from rfl, one_mul] using h1

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_euler_coeff (f : L1 k) (j : ℕ) (n : ℤ) :
    (single (1 : ℤ) (3 : k) * dY f - (j : L1 k) * f).coeff n =
      ((3 * n - (j : ℤ) : ℤ) : k) * f.coeff n := by
  have h2 : ((j : L1 k) * f).coeff n = (j : k) * f.coeff n := by
    rw [← L1_single_zero_nat j, ← L1_smul_eq_single_mul, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul]
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, L1_single_mul_coeff, h2, dY_coeff,
    show n - 1 + 1 = n by ring]
  push_cast; ring

omit [IsAlgClosed k] in
private theorem L1_euler_eq_zero_of_not_dvd {f : L1 k} {j : ℕ} (hnd : ¬ 3 ∣ j)
    (h : single (1 : ℤ) (3 : k) * dY f - (j : L1 k) * f = 0) : f = 0 := by
  apply AddMonoidAlgebra.ext; ext n
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hc := congrArg (fun g : L1 k => g.coeff n) h
  rw [L1_euler_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hne : ((3 * n - (j : ℤ) : ℤ) : k) ≠ 0 := by
    apply Int.cast_ne_zero.mpr; intro heq; apply hnd
    have : (j : ℤ) = 3 * n := by omega
    exact ⟨n.toNat, by omega⟩
  exact (mul_eq_zero.mp hc).resolve_left hne

omit [IsAlgClosed k] in
private theorem L1_euler_eq_zero_of_mul3 {f : L1 k} {m : ℕ}
    (h : single (1 : ℤ) (3 : k) * dY f - ((3 * m : ℕ) : L1 k) * f = 0) :
    ∃ c : k, f = single (m : ℤ) c := by
  refine ⟨f.coeff (m : ℤ), ?_⟩
  apply AddMonoidAlgebra.ext; ext n
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hn : n = (m : ℤ)
  · subst hn; simp
  · rw [ite_eq_right (Ne.symm hn)]
    have hc := congrArg (fun g : L1 k => g.coeff n) h
    rw [L1_euler_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact (mul_eq_zero.mp hc).resolve_left (Int.cast_ne_zero.mpr (by push_cast; omega))

omit [IsAlgClosed k] in
private theorem L1_euler_eq_single2 {f : L1 k} {a : k}
    (h : single (1 : ℤ) (3 : k) * dY f - (5 : L1 k) * f = single 2 a) :
    f = single 2 a := by
  apply AddMonoidAlgebra.ext; ext n
  have hc := congrArg (fun g : L1 k => g.coeff n) h
  rw [show (5 : L1 k) = ((5 : ℕ) : L1 k) by norm_num, L1_euler_coeff,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hc
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hn : n = 2
  · subst hn; simp only [↓reduceIte] at hc ⊢
    rw [show (((3 : ℤ) * 2 - (5 : ℕ) : ℤ) : k) = 1 by norm_num, one_mul] at hc; exact hc
  · rw [ite_eq_right (Ne.symm hn)] at hc ⊢
    exact (mul_eq_zero.mp hc).resolve_left (Int.cast_ne_zero.mpr (by push_cast; omega))

omit [CharZero k] [IsAlgClosed k] in
private theorem pow_linear_top (a b : L1 k) :
    ∀ n : ℕ, ((C a * X + C b) ^ n).natDegree ≤ n ∧
      ((C a * X + C b) ^ n).coeff n = a ^ n ∧
      (1 ≤ n → ((C a * X + C b) ^ n).coeff (n - 1) = (n : L1 k) * a ^ (n - 1) * b)
  | 0 => ⟨by simp, by simp, fun h => by omega⟩
  | n + 1 => by
    obtain ⟨hd, htop, hsub⟩ := pow_linear_top a b n
    set p := (C a * X + C b) ^ n
    have hlin_d : (C a * X + C b).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    have hsplit : p * (C a * X + C b) = C a * (p * X) + C b * p := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ]; change (p * (C a * X + C b)).natDegree ≤ n + 1
      exact natDegree_mul_le.trans (by omega)
    · rw [pow_succ, hsplit, Polynomial.coeff_add, coeff_C_mul, coeff_C_mul, coeff_mul_X, htop,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 1), mul_zero, add_zero,
        pow_succ, mul_comm]
    · intro _
      rw [Nat.add_sub_cancel, pow_succ, hsplit, Polynomial.coeff_add, coeff_C_mul, coeff_C_mul, htop]
      cases n with
      | zero => simp [p, mul_comm]
      | succ m =>
        have hm := hsub (by omega)
        simp only [Nat.add_sub_cancel] at hm
        rw [coeff_mul_X, hm, Nat.cast_succ, pow_succ]
        push_cast; ring

omit [CharZero k] [IsAlgClosed k] in
private theorem coeff_comp_linear_top (P : (L1 k)[X]) (a b : L1 k) {d : ℕ}
    (hP : ∀ i, d < i → P.coeff i = 0) :
    (∀ i, d < i → (P.comp (C a * X + C b)).coeff i = 0) ∧
    (P.comp (C a * X + C b)).coeff d = P.coeff d * a ^ d ∧
    (1 ≤ d → (P.comp (C a * X + C b)).coeff (d - 1) =
      P.coeff d * (d : L1 k) * a ^ (d - 1) * b + P.coeff (d - 1) * a ^ (d - 1)) := by
  set A : (L1 k)[X] := C a * X + C b
  have hP_deg : P.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr hP
  have hA_deg : A.natDegree ≤ 1 := by simpa [A] using (pow_linear_top a b 1).1
  have hsum : ∀ m : ℕ, (P.comp A).coeff m = ∑ i ∈ P.support, P.coeff i * (A ^ i).coeff m := by
    intro m
    rw [comp_eq_sum_left, Polynomial.sum_def]
    change (Polynomial.lcoeff (L1 k) m) (∑ i ∈ P.support, C (P.coeff i) * A ^ i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [Polynomial.lcoeff_apply]
  refine ⟨fun i hi => coeff_eq_zero_of_natDegree_lt (natDegree_comp_le.trans_lt (by nlinarith)), ?_, ?_⟩
  · rw [hsum d]
    by_cases hd : d ∈ P.support
    · rw [Finset.sum_eq_single d]
      · rw [(pow_linear_top a b d).2.1]
      · intro i hi hne
        have hlt : i < d := lt_of_le_of_ne (le_natDegree_of_mem_supp i hi |>.trans hP_deg) hne
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pow_linear_top a b i).1 hlt), mul_zero]
      · intro h; exact (h hd).elim
    · rw [Finset.sum_eq_zero, notMem_support_iff.mp hd, zero_mul]
      intro i hi
      have hlt : i < d := lt_of_le_of_ne (le_natDegree_of_mem_supp i hi |>.trans hP_deg)
        (fun heq => hd (heq ▸ hi))
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pow_linear_top a b i).1 hlt), mul_zero]
  · intro hd1
    rw [hsum (d - 1)]
    have hsub : P.support ⊆ Finset.range (d + 1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans hP_deg))
    rw [Finset.sum_subset hsub (fun i _ hi => by rw [notMem_support_iff.mp hi, zero_mul])]
    have hsplit : Finset.range (d + 1) = insert d (insert (d - 1) (Finset.range (d - 1))) := by
      have h1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [h1, Finset.range_add_one, Finset.range_add_one, ← h1]
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_eq_zero (fun i hi => by
        have hlt : i < d - 1 := Finset.mem_range.mp hi
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pow_linear_top a b i).1 hlt), mul_zero]), add_zero, (pow_linear_top a b d).2.2 hd1, (pow_linear_top a b (d - 1)).2.1]
    ring

omit [CharZero k] [IsAlgClosed k] in
private theorem coeff_pow_top (H : (L1 k)[X]) {d : ℕ} (hH : H.natDegree ≤ d) :
    ∀ m : ℕ, (H ^ m).natDegree ≤ m * d ∧ (H ^ m).coeff (m * d) = H.coeff d ^ m
  | 0 => ⟨by simp, by simp⟩
  | m + 1 => by
    obtain ⟨hd, ht⟩ := coeff_pow_top H hH m
    refine ⟨by rw [pow_succ]; exact natDegree_mul_le.trans (by linarith), ?_⟩
    rw [pow_succ, show (m + 1) * d = m * d + d by ring, Polynomial.coeff_mul,
      Finset.sum_eq_single (m * d, d)]
    · rw [ht, pow_succ]
    · rintro ⟨u, v⟩ huv hne
      have hsum : u + v = m * d + d := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      by_cases hu : m * d < u
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hu), zero_mul]
      · have hv : d < v := by
          by_contra hle; exact hne (Prod.ext (by omega) (by omega))
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hH hv), mul_zero]
    · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

end CommonHelpers

section BranchA

private def HasPar (b : ℕ) (f : L1 k) : Prop :=
  ∀ n : ℤ, ¬ Even (n + (b : ℤ)) → f.coeff n = 0

omit [CharZero k] [IsAlgClosed k] in
private theorem hasPar_zero (b : ℕ) : HasPar b (0 : L1 k) := fun _ _ => by simp

omit [CharZero k] [IsAlgClosed k] in
private theorem hasPar_add {b : ℕ} {f g : L1 k} (hf : HasPar b f) (hg : HasPar b g) :
    HasPar b (f + g) := fun n hn => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf n hn, hg n hn, add_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem hasPar_neg {b : ℕ} {f : L1 k} (hf : HasPar b f) : HasPar b (-f) := fun n hn => by
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hf n hn, neg_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem hasPar_smul {b : ℕ} (r : k) {f : L1 k} (hf : HasPar b f) :
    HasPar b (r • f) := fun n hn => by
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf n hn, smul_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem hasPar_single {b : ℕ} {m : ℤ} (hm : Even (m + (b : ℤ))) (a : k) :
    HasPar b (single m a : L1 k) := fun n hn => by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · exact (hn (h ▸ hm)).elim
  · rfl

omit [CharZero k] [IsAlgClosed k] in
private theorem hasPar_doubleY (f : L1 k) : HasPar 0 (doubleY f) := fun n hn => by
  rw [doubleY_coeff]
  split_ifs with h2
  · obtain ⟨r, rfl⟩ := h2
    exact (hn ⟨r, by simp; ring⟩).elim
  · rfl

omit [CharZero k] [IsAlgClosed k] in
private theorem hasPar_mul {a b : ℕ} {f g : L1 k} (hf : HasPar a f) (hg : HasPar b g) :
    HasPar (a + b) (f * g) := fun n hn => by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
  intro i hi; rw [Finsupp.sum, Finset.sum_eq_zero]; intro j hj
  by_cases hsum : i + j = n
  · exfalso
    have hi' : Even (i + (a : ℤ)) := by
      by_contra h; exact (Finsupp.mem_support_iff.mp hi) (hf i h)
    have hj' : Even (j + (b : ℤ)) := by
      by_contra h; exact (Finsupp.mem_support_iff.mp hj) (hg j h)
    obtain ⟨r, hr⟩ := hi'; obtain ⟨s, hs⟩ := hj'
    exact hn ⟨r + s, by push_cast; linear_combination -hsum + hr + hs⟩
  · simp [hsum]

omit [CharZero k] [IsAlgClosed k] in
private theorem hasPar_odd_coeff_zero {b : ℕ} {f : L1 k} (hb : Odd b) (hf : HasPar b f) :
    f.coeff 0 = 0 := by
  apply hf 0
  rintro ⟨r, hr⟩
  obtain ⟨m, hm⟩ := hb
  omega

private def ParityPoly (F : (L1 k)[X]) : Prop := ∀ j : ℕ, HasPar j (F.coeff j)

omit [CharZero k] [IsAlgClosed k] in
private theorem parityPoly_add {F G : (L1 k)[X]} (hF : ParityPoly F) (hG : ParityPoly G) :
    ParityPoly (F + G) := fun j => by
  rw [Polynomial.coeff_add]; exact hasPar_add (hF j) (hG j)

omit [CharZero k] [IsAlgClosed k] in
private theorem parityPoly_C {a : L1 k} (ha : HasPar 0 a) : ParityPoly (C a) := fun j => by
  cases j with
  | zero => simpa using ha
  | succ m => simpa using hasPar_zero (m + 1)

omit [CharZero k] [IsAlgClosed k] in
private theorem parityPoly_mul {F G : (L1 k)[X]} (hF : ParityPoly F) (hG : ParityPoly G) :
    ParityPoly (F * G) := fun j => by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_induction (p := HasPar j) _ (fun _ _ => hasPar_add) (hasPar_zero j) ?_
  rintro ⟨u, v⟩ huv
  have hsum : u + v = j := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  exact hsum ▸ hasPar_mul (hF u) (hG v)

omit [CharZero k] [IsAlgClosed k] in
private theorem parityPoly_pow {F : (L1 k)[X]} (hF : ParityPoly F) : ∀ n : ℕ, ParityPoly (F ^ n)
  | 0 => by rw [pow_zero]; exact parityPoly_C (hasPar_single ⟨0, by decide⟩ 1)
  | n + 1 => by rw [pow_succ]; exact parityPoly_mul (parityPoly_pow hF n) hF

omit [CharZero k] [IsAlgClosed k] in
private theorem parityPoly_comp_doubleY (P : (L1 k)[X]) {A : (L1 k)[X]} (hA : ParityPoly A) :
    ParityPoly ((P.map doubleY).comp A) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [Polynomial.map_add, add_comp]; exact parityPoly_add hf hg
  | monomial n c =>
    rw [Polynomial.map_monomial, monomial_comp]
    exact parityPoly_mul (parityPoly_C (hasPar_doubleY c)) (parityPoly_pow hA n)

private def LbL1 (lo : ℤ) (f : L1 k) : Prop := ∀ n : ℤ, n < lo → f.coeff n = 0

omit [CharZero k] [IsAlgClosed k] in
private theorem lbL1_zero (lo : ℤ) : LbL1 lo (0 : L1 k) := fun _ _ => by simp

omit [CharZero k] [IsAlgClosed k] in
private theorem lbL1_mono {a b : ℤ} {f : L1 k} (hab : a ≤ b) (hf : LbL1 b f) : LbL1 a f :=
  fun n hn => hf n (by omega)

omit [CharZero k] [IsAlgClosed k] in
private theorem lbL1_add {lo : ℤ} {f g : L1 k} (hf : LbL1 lo f) (hg : LbL1 lo g) :
    LbL1 lo (f + g) := fun n hn => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf n hn, hg n hn, add_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem lbL1_neg {lo : ℤ} {f : L1 k} (hf : LbL1 lo f) : LbL1 lo (-f) := fun n hn => by
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hf n hn, neg_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem lbL1_smul {lo : ℤ} (r : k) {f : L1 k} (hf : LbL1 lo f) : LbL1 lo (r • f) :=
  fun n hn => by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf n hn, smul_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem lbL1_single {m lo : ℤ} (h : lo ≤ m) (a : k) : LbL1 lo (single m a : L1 k) :=
  fun n hn => by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]

omit [CharZero k] [IsAlgClosed k] in
private theorem lbL1_mul {a b : ℤ} {f g : L1 k} (hf : LbL1 a f) (hg : LbL1 b g) :
    LbL1 (a + b) (f * g) := fun n hn => by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
  intro i hi; rw [Finsupp.sum, Finset.sum_eq_zero]; intro j hj
  have hi_ge : a ≤ i := by by_contra h; exact (Finsupp.mem_support_iff.mp hi) (hf i (by omega))
  have hj_ge : b ≤ j := by by_contra h; exact (Finsupp.mem_support_iff.mp hj) (hg j (by omega))
  simp [show i + j ≠ n by omega]

omit [CharZero k] [IsAlgClosed k] in
private theorem lbL1_doubleY {lo : ℤ} {f : L1 k} (hf : LbL1 lo f) : LbL1 (2 * lo) (doubleY f) :=
  fun n hn => by
    rw [doubleY_coeff]
    split_ifs with h2
    · exact hf (n / 2) (by obtain ⟨r, rfl⟩ := h2; rw [Int.mul_ediv_cancel_left r (by decide)]; omega)
    · rfl

omit [CharZero k] [IsAlgClosed k] in
private theorem lbL1_poly_pow {A : (L1 k)[X]} (hA : ∀ j : ℕ, LbL1 ((j : ℤ) - 6) (A.coeff j)) :
    ∀ (i j : ℕ), LbL1 ((j : ℤ) - 6 * (i : ℤ)) ((A ^ i).coeff j)
  | 0, j => by
    rw [pow_zero]
    cases j with
    | zero => simpa using lbL1_single (k := k) (m := 0) (lo := 0) (le_refl 0) (1 : k)
    | succ m =>
      rw [Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
      exact lbL1_zero _
  | i + 1, j => by
    rw [pow_succ, Polynomial.coeff_mul]
    refine Finset.sum_induction (p := LbL1 ((j : ℤ) - 6 * ((i + 1 : ℕ) : ℤ))) _
      (fun _ _ => lbL1_add) (lbL1_zero _) ?_
    rintro ⟨u, v⟩ huv
    have hsum : u + v = j := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    exact lbL1_mono (by push_cast; omega) (lbL1_mul (lbL1_poly_pow hA i u) (hA v))

private theorem branchA_algebra {P1 Q1 : Polynomial (Polynomial k)} {c' : k}
    (hc' : c' ≠ 0)
    (hP4 : P1.coeff 4 = X ^ 10) (hPgt : ∀ i, 4 < i → P1.coeff i = 0)
    (hQ6 : Q1.coeff 6 = X ^ 15) (hQgt : ∀ i, 6 < i → Q1.coeff i = 0)
    (hP3_11 : (P1.coeff 3).coeff 11 ≠ 0)
    (hPlb : ∀ i j : ℕ, (P1.coeff i).coeff j ≠ 0 → 3 * i ≤ j + 2)
    (hjac : jac9 P1 Q1 = monomial 1 (C c')) : False := by
  let PL : (L1 k)[X] := (liftL1 P1).map doubleY
  let QL : (L1 k)[X] := (liftL1 Q1).map doubleY
  let h : L1 k := single (-10) ((1 : k) / 4) * embedY (P1.coeff 3)
  let H : L1 k := doubleY h
  let lin : (L1 k)[X] := C (single (-5) 1) * X + C (-H)
  let PZ : (L1 k)[X] := PL.comp lin
  let QZ : (L1 k)[X] := QL.comp lin
  have hPL_coeff : ∀ i : ℕ, PL.coeff i = doubleY (embedY (P1.coeff i)) := fun i => by simp [PL, liftL1]
  have hQL_coeff : ∀ i : ℕ, QL.coeff i = doubleY (embedY (Q1.coeff i)) := fun i => by simp [QL, liftL1]
  have hPL4 : PL.coeff 4 = single 20 1 := by
    rw [hPL_coeff, hP4, embedY_X_pow, doubleY_single]; norm_num
  have hQL6 : QL.coeff 6 = single 30 1 := by
    rw [hQL_coeff, hQ6, embedY_X_pow, doubleY_single]; norm_num
  have hP3_eq : PL.coeff 3 = single 20 4 * H := by
    rw [hPL_coeff, show H = doubleY h from rfl,
      show h = single (-10) ((1 : k) / 4) * embedY (P1.coeff 3) from rfl,
      map_mul, doubleY_single, ← mul_assoc, L1_single_mul_single]
    rw [show (20 : ℤ) + 2 * -10 = 0 by decide, show (4 : k) * ((1 : k) / 4) = 1 by norm_num,
      show (single (0 : ℤ) (1 : k) : L1 k) = 1 from rfl, one_mul]
  have hH_coeff2 : H.coeff 2 ≠ 0 := by
    rw [show H = doubleY h from rfl, doubleY_coeff, ite_eq_left (dvd_refl 2),
      show (2 : ℤ) / 2 = 1 by decide, L1_single_mul_coeff, show (1 : ℤ) - -10 = (11 : ℕ) by decide,
      embedY_coeff]
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    exact mul_ne_zero (by norm_num) hP3_11
  have hjac_PZ : L1jac PZ QZ = C (single (-9) (2 * c')) * X + C (single (-4) (-2 * c') * H) := by
    have hL1 : L1jac (liftL1 P1) (liftL1 Q1) = C (single 0 c') * X := by
      rw [← liftL1_jac, hjac, liftL1_monomial_one_C]
    have hD : L1jac PL QL = C (single 1 (2 * c')) * X := by
      rw [show PL = (liftL1 P1).map doubleY from rfl, show QL = (liftL1 Q1).map doubleY from rfl,
        L1jac_doubleY, hL1, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        doubleY_single, mul_zero, ← mul_assoc, ← C_mul, L1_single_mul_single, add_zero]
    rw [show PZ = PL.comp lin from rfl, show QZ = QL.comp lin from rfl,
      show lin = C (single (-5) 1) * X + C (-H) from rfl, L1jac_comp_linear, hD,
      mul_comp, C_comp, X_comp]
    have h1 : C (single (-5) (1 : k)) * (C (single 1 (2 * c')) * (C (single (-5) 1) * X + C (-H))) =
        C (single (-5) 1 * single 1 (2 * c') * single (-5) 1) * X +
        C (single (-5) 1 * single 1 (2 * c') * (-H)) := by
      simp only [map_mul, map_neg]; ring
    rw [h1, L1_single_mul_single, L1_single_mul_single]
    have hL : single (-5 + 1 + -5) (1 * (2 * c') * 1) = single (-9) (2 * c') := by
      congr 1; ring
    have hR : single (-5 + 1) (1 * (2 * c')) * (-H) = single (-4) (-2 * c') * H := by
      have hneg : (-H : L1 k) = single 0 (-1 : k) * H := by rw [← L1_smul_eq_single_mul]; simp
      rw [hneg, ← mul_assoc, L1_single_mul_single]
      congr 1; congr 1; ring
    rw [hL, hR]
  -- Top coefficients of PZ and QZ via coeff_comp_linear_top
  obtain ⟨hPZ_gt, hPZ_4_raw, hPZ_3_raw⟩ :=
    coeff_comp_linear_top PL (single (-5) 1) (-H) (d := 4)
      (fun i hi => by rw [hPL_coeff, hPgt i hi, map_zero, map_zero])
  obtain ⟨hQZ_gt, hQZ_6_raw, _⟩ :=
    coeff_comp_linear_top QL (single (-5) 1) (-H) (d := 6)
      (fun i hi => by rw [hQL_coeff, hQgt i hi, map_zero, map_zero])
  have hPZ_4 : PZ.coeff 4 = 1 := by
    change (PL.comp (C (single (-5) 1) * X + C (-H))).coeff 4 = 1
    rw [hPZ_4_raw, hPL4, pow_succ, pow_succ, pow_succ, pow_one]
    simp only [L1_single_mul_single]; norm_num
  have hPZ_3 : PZ.coeff 3 = 0 := by
    change (PL.comp (C (single (-5) 1) * X + C (-H))).coeff 3 = 0
    have h3 := hPZ_3_raw (by decide)
    rw [show 4 - 1 = 3 by decide] at h3
    rw [h3, hPL4, hP3_eq, ← L1_single_zero_nat 4]
    have hneg : (-H : L1 k) = single 0 (-1 : k) * H := by rw [← L1_smul_eq_single_mul]; simp
    rw [hneg, pow_succ, pow_succ, pow_one, Nat.cast_ofNat]
    have hA : (single 20 (1 : k) : L1 k) * single 0 4 * (single (-5) 1 * single (-5) 1 * single (-5) 1) *
        (single 0 (-1) * H) = single 5 (-4) * H := by
      calc _ = (single 20 1 * single 0 4 * single (-5) 1 * single (-5) 1 * single (-5) 1 * single 0 (-1)) * H := by ring
        _ = single 5 (-4) * H := by simp only [L1_single_mul_single]; norm_num
    have hB : single 20 (4 : k) * H * (single (-5) 1 * single (-5) 1 * single (-5) 1) = single 5 4 * H := by
      calc _ = (single 20 4 * single (-5) 1 * single (-5) 1 * single (-5) 1) * H := by ring
        _ = single 5 4 * H := by simp only [L1_single_mul_single]; norm_num
    rw [hA, hB, ← add_mul, ← single_add, neg_add_cancel, single_zero, zero_mul]
  have hQZ_6 : QZ.coeff 6 = 1 := by
    change (QL.comp (C (single (-5) 1) * X + C (-H))).coeff 6 = 1
    rw [hQZ_6_raw, hQL6, pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    simp only [L1_single_mul_single]; norm_num
  let A : L1 k := ((1 : k) / 2) • PZ.coeff 2
  let B : L1 k := PZ.coeff 1
  let T : L1 k := PZ.coeff 0 - A * A
  let q5 : L1 k := QZ.coeff 5
  let q4 : L1 k := QZ.coeff 4
  let q3 : L1 k := QZ.coeff 3
  let q2 : L1 k := QZ.coeff 2
  let q1 : L1 k := QZ.coeff 1
  let q0 : L1 k := QZ.coeff 0
  have hPZ_eq : PZ = (X ^ 2 + C A) ^ 2 + C B * X + C T := by
    have h2A : (2 : L1 k) * A = PZ.coeff 2 := by
      rw [L1_ofNat_eq_single 2, ← L1_smul_eq_single_mul]
      dsimp only [A]; rw [smul_smul]; norm_num
    have hexp : (X ^ 2 + C A) ^ 2 + C B * X + C T =
        X ^ 4 + C ((2 : L1 k) * A) * X ^ 2 + C B * X + C (A * A + T) := by
      simp only [map_add, map_mul, map_ofNat]; ring
    rw [hexp, h2A, show A * A + T = PZ.coeff 0 by dsimp only [T]; ring]
    apply Polynomial.ext; intro i
    rcases i with _ | _ | _ | _ | _ | m
    · simp
    · simp [B]
    · simp
    · simp [hPZ_3]
    · simp [hPZ_4]
    · simp only [Polynomial.coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      have h0 : PZ.coeff (m + 5) = 0 := hPZ_gt (m + 5) (by omega)
      simp [h0]
  have hQZ_eq : QZ = X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
      C q2 * X ^ 2 + C q1 * X + C q0 := by
    apply Polynomial.ext; intro i
    rcases i with _ | _ | _ | _ | _ | _ | _ | m
    · simp [q0]
    · simp [q1]
    · simp [q2]
    · simp [q3]
    · simp [q4]
    · simp [q5]
    · simp [hQZ_6]
    · simp only [Polynomial.coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      have h0 : QZ.coeff (m + 7) = 0 := hQZ_gt (m + 7) (by omega)
      simp [h0]
  -- Parity of PZ and QZ
  have hlin_par : ParityPoly lin := fun j => by
    rcases j with _ | _ | m
    · simpa [lin] using hasPar_neg (hasPar_doubleY h)
    · simpa [lin] using hasPar_single (b := 1) (m := -5) ⟨-2, by decide⟩ (1 : k)
    · have h0 : lin.coeff (m + 2) = 0 := by simp [lin]
      rw [h0]; exact hasPar_zero (m + 2)
  have hPZ_par : ParityPoly PZ := parityPoly_comp_doubleY (liftL1 P1) hlin_par
  have hQZ_par : ParityPoly QZ := parityPoly_comp_doubleY (liftL1 Q1) hlin_par
  have hA_even : HasPar 2 A := hasPar_smul _ (hPZ_par 2)
  have hB_odd : HasPar 1 B := hPZ_par 1
  have hT_even : HasPar 0 T := by
    have hA0 : HasPar 0 A := fun n hn => hA_even n (fun ⟨r, hr⟩ => hn ⟨r - 1, by omega⟩)
    rw [show T = PZ.coeff 0 + -(A * A) by dsimp only [T]; ring]
    exact hasPar_add (hPZ_par 0) (hasPar_neg (hasPar_mul hA0 hA0))
  -- Lower bounds for A and B
  have hH_lb : LbL1 (-6) H := by
    change LbL1 (2 * (-3)) (doubleY h)
    apply lbL1_doubleY; intro n hn
    rw [show h = single (-10) ((1 : k) / 4) * embedY (P1.coeff 3) from rfl,
      L1_single_mul_coeff, embedY_coeff]
    split_ifs with h0
    · have hle : (P1.coeff 3).coeff (n - -10).toNat = 0 := by
        by_contra hne; have := hPlb 3 (n - -10).toNat hne; omega
      rw [hle, mul_zero]
    · simp
  have hlin_lb : ∀ j : ℕ, LbL1 ((j : ℤ) - 6) (lin.coeff j) := fun j => by
    rcases j with _ | _ | m
    · simpa [lin] using lbL1_neg hH_lb
    · simpa [lin] using lbL1_single (m := -5) (lo := (1 : ℤ) - 6) (by decide) (1 : k)
    · have h0 : lin.coeff (m + 2) = 0 := by simp [lin]
      rw [h0]; exact lbL1_zero _
  have hPZ_lb : ∀ j : ℕ, LbL1 ((j : ℤ) - 4) (PZ.coeff j) := fun j => by
    change LbL1 ((j : ℤ) - 4) ((PL.comp lin).coeff j)
    rw [comp_eq_sum_left, Polynomial.sum_def]
    change LbL1 ((j : ℤ) - 4) ((Polynomial.lcoeff (L1 k) j) (∑ n ∈ PL.support, C (PL.coeff n) * lin ^ n))
    rw [map_sum]
    refine Finset.sum_induction (p := LbL1 ((j : ℤ) - 4)) _ (fun _ _ => lbL1_add) (lbL1_zero _) ?_
    intro i _
    rw [Polynomial.lcoeff_apply, coeff_C_mul]
    have hPi_lb : LbL1 (6 * (i : ℤ) - 4) (PL.coeff i) := by
      rw [hPL_coeff]
      have h1 : LbL1 (3 * (i : ℤ) - 2) (embedY (P1.coeff i)) := fun n hn => by
        rw [embedY_coeff]; split_ifs with h0
        · by_contra hne; have := hPlb i n.toNat hne; omega
        · rfl
      exact lbL1_mono (by ring_nf; exact le_refl _) (lbL1_doubleY h1)
    exact lbL1_mono (by ring_nf; exact le_refl _) (lbL1_mul hPi_lb (lbL1_poly_pow hlin_lb i j))
  have hA_lb : LbL1 (-2) A := lbL1_smul _ (by simpa using hPZ_lb 2)
  have hB_lb : LbL1 (-3) B := by simpa using hPZ_lb 1
  -- Apply deg4_integrals
  have hRHS_c : ∀ i : ℕ, (C (single (-9) (2 * c')) * X + C (single (-4) (-2 * c') * H)).coeff i =
      if i = 1 then single (-9) (2 * c') else if i = 0 then single (-4) (-2 * c') * H else 0 := fun i => by
    rcases i with _ | _ | m <;> simp
  have hJ_coeff : ∀ i : ℕ, (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff i =
      if i = 1 then single (-9) (2 * c') else if i = 0 then single (-4) (-2 * c') * H else 0 := fun i => by
    rw [← hPZ_eq, ← hQZ_eq, hjac_PZ, hRHS_c]
  obtain ⟨c5, c4, c3, c2, c1, c0, hq5_eq, _, hq3_eq, _, hq1_eq, _, hJ2, hJ1, hJ0⟩ :=
    deg4_integrals (A := A) (B := B) (T := T)
      (q5 := q5) (q4 := q4) (q3 := q3) (q2 := q2) (q1 := q1) (q0 := q0)
      (by simpa only [Nat.reduceEqDiff, ↓reduceIte] using hJ_coeff 8)
      (by simpa only [Nat.reduceEqDiff, ↓reduceIte] using hJ_coeff 7)
      (by simpa only [Nat.reduceEqDiff, ↓reduceIte] using hJ_coeff 6)
      (by simpa only [Nat.reduceEqDiff, ↓reduceIte] using hJ_coeff 5)
      (by simpa only [Nat.reduceEqDiff, ↓reduceIte] using hJ_coeff 4)
      (by simpa only [Nat.reduceEqDiff, ↓reduceIte] using hJ_coeff 3)
  have hc5 : c5 = 0 := by
    have h0 := hasPar_odd_coeff_zero (by decide) (hQZ_par 5)
    simpa [q5, hq5_eq] using h0
  have hc3 : c3 = 0 := by
    have h0 := hasPar_odd_coeff_zero (by decide) (hQZ_par 3)
    have hB0 := hasPar_odd_coeff_zero (by decide) hB_odd
    simpa [q3, hq3_eq, hc5, hB0] using h0
  have hc1 : c1 = 0 := by
    have h0 := hasPar_odd_coeff_zero (by decide) (hQZ_par 1)
    have hB0 := hasPar_odd_coeff_zero (by decide) hB_odd
    have hAB0 := hasPar_odd_coeff_zero (by decide) (hasPar_mul hA_even hB_odd)
    simpa [q1, hq1_eq, hc5, hc3, hB0, hAB0] using h0
  have hJ2_zero : dY ((3 : k) • (B * T) + (2 * c2) • B) = 0 := by
    have h2 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 2 = 0 := by
      simpa only [Nat.reduceEqDiff, ↓reduceIte] using hJ_coeff 2
    rw [h2, hc5, hc3, hc1] at hJ2
    simp only [mul_zero, zero_smul, add_zero] at hJ2
    exact neg_eq_zero.mp hJ2.symm
  obtain ⟨k2, hk2⟩ := (dY_eq_zero_iff _).mp hJ2_zero
  have hk2_zero : k2 = 0 := by
    have hBT0 := hasPar_odd_coeff_zero (by decide) (hasPar_mul hB_odd hT_even)
    have hB0 := hasPar_odd_coeff_zero (by decide) hB_odd
    have h0 := congrArg (fun f : L1 k => f.coeff 0) hk2
    simpa [hBT0, hB0] using h0.symm
  have hfac_zero : B * ((3 : k) • T + single 0 (2 * c2)) = 0 := by
    rw [hk2_zero, single_zero] at hk2
    have heq : B * ((3 : k) • T + single 0 (2 * c2)) = (3 : k) • (B * T) + (2 * c2) • B := by
      rw [mul_add, L1_smul_eq_single_mul, L1_smul_eq_single_mul, L1_smul_eq_single_mul]; ring
    rw [heq, hk2]
  have hJ0_eq : dY (((1 : k) / 4) • (B * B * B)) = single (-4) (-2 * c') * H := by
    have h0' : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 0 =
      single (-4) (-2 * c') * H := by
      simpa only [Nat.reduceEqDiff, ↓reduceIte] using hJ_coeff 0
    have h0 := hJ0 hc5 hc3 hc1
    rw [h0', hk2, hk2_zero, single_zero, zero_mul, smul_zero, zero_add] at h0
    exact h0.symm
  rcases L1_mul_eq_zero hfac_zero with hB0 | hT0
  · rw [hB0, zero_mul, zero_mul, smul_zero, map_zero] at hJ0_eq
    have hc2 := congrArg (fun f : L1 k => f.coeff (-2)) hJ0_eq
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, L1_single_mul_coeff,
      show (-2 : ℤ) - -4 = 2 by decide] at hc2
    exact mul_ne_zero (by intro h; exact hc' (by linear_combination -h / 2)) hH_coeff2 hc2.symm
  · have hT_const : T = single 0 (-2 * c2 / 3) := by
      have h1 : (3 : k) • T = single 0 (-2 * c2) := by
        simpa [single_neg] using eq_neg_of_add_eq_zero_left hT0
      have h2 := congrArg (fun x : L1 k => ((3 : k)⁻¹) • x) h1
      rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_single, smul_eq_mul] at h2
      simpa [div_eq_inv_mul] using h2
    have hdT : dY T = 0 := by rw [hT_const, dY_single_zero]
    have hJ1_eq : dY (((3 : k) / 2) • (A * B * B)) = single (-9) (2 * c') := by
      have h1' : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
        (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 1 =
        single (-9) (2 * c') := by
        simpa only [Nat.reduceEqDiff, ↓reduceIte] using hJ_coeff 1
      rw [h1', hc5, hc3, hc1] at hJ1
      simp only [mul_zero, zero_smul, sub_zero, add_zero] at hJ1
      have hdT2 : dY (((3 : k) / 2) • (T * T)) = 0 := by
        rw [map_smul, dY_mul, hdT, mul_zero, zero_mul, add_zero, smul_zero]
      have hdT1 : dY ((2 * c2) • T) = 0 := by rw [map_smul, hdT, smul_zero]
      rw [map_sub, map_sub, hdT2, hdT1, sub_zero, sub_zero] at hJ1
      exact hJ1.symm
    have hJ1_eq' : dY (((3 : k) / 2) • (A * B * B)) = single (-((8 : ℕ) : ℤ) - 1) (2 * c') := hJ1_eq
    obtain ⟨k1, hk1⟩ := dY_eq_single_neg (m := 8) (by decide) hJ1_eq'
    let r8 : k := ((2 : k) / 3) * (-(2 * c') / (8 : k))
    let k1' : k := ((2 : k) / 3) * k1
    have hr8_ne : r8 ≠ 0 := by
      dsimp only [r8]; intro h0; apply hc'
      have : -(4 : k) * c' = 0 := by linear_combination 24 * h0
      linear_combination -this / 4
    have hABB : A * B * B = single (-8) r8 + single 0 k1' := by
      have h1 := congrArg (fun x : L1 k => ((2 : k) / 3) • x) hk1
      rw [smul_smul, show ((2 : k) / 3) * ((3 : k) / 2) = 1 by norm_num, one_smul,
        smul_add, smul_single, smul_single, smul_eq_mul, smul_eq_mul] at h1
      simpa only [r8, k1', Nat.cast_ofNat] using h1
    obtain ⟨pA, hpA, _⟩ := L1_to_poly_of_lower_bound (lo := -2)
      (fun n hn => by by_contra h; exact (Finsupp.mem_support_iff.mp hn) (hA_lb n (by omega)))
    obtain ⟨pB, hpB, _⟩ := L1_to_poly_of_lower_bound (lo := -3)
      (fun n hn => by by_contra h; exact (Finsupp.mem_support_iff.mp hn) (hB_lb n (by omega)))
    have hpoly_eq : pA * pB ^ 2 = C k1' * X ^ 8 + C r8 := by
      apply embedY_injective
      have hs8 : (single (2 : ℤ) (1 : k) : L1 k) * single 3 1 * single 3 1 = single 8 1 := by
        simp only [L1_single_mul_single]; norm_num
      have hLHS : embedY (pA * pB ^ 2) = single 8 1 * (A * B * B) := by
        rw [map_mul, pow_two, map_mul, hpA, hpB]; simp only [neg_neg]
        calc single 2 1 * A * (single 3 1 * B * (single 3 1 * B))
            = single 2 1 * single 3 1 * single 3 1 * (A * B * B) := by ring
          _ = single 8 1 * (A * B * B) := by rw [hs8]
      rw [hLHS, hABB, mul_add, L1_single_mul_single, L1_single_mul_single, one_mul, one_mul,
        show (8 : ℤ) + -8 = 0 by decide, add_zero, map_add, map_mul, embedY_C, embedY_C,
        embedY_X_pow, L1_single_mul_single, zero_add, mul_one, add_comm]
      rfl
    have hpB_deg : pB.natDegree = 0 := by
      by_cases hk1z : k1' = 0
      · rw [hk1z, map_zero, zero_mul, zero_add] at hpoly_eq
        have hpA_ne : pA ≠ 0 := fun h => hr8_ne (C_eq_zero.mp (by rw [← hpoly_eq, h, zero_mul]))
        have hpB_ne : pB ≠ 0 := fun h => hr8_ne (C_eq_zero.mp (by rw [← hpoly_eq, h, zero_pow (by decide), mul_zero]))
        have hd := congrArg natDegree hpoly_eq
        rw [natDegree_mul hpA_ne (pow_ne_zero 2 hpB_ne), natDegree_pow, natDegree_C] at hd; omega
      · exact deg_eq_zero_of_sq_dvd_binomial (by decide) hk1z hr8_ne hpoly_eq
    have hpB_C : pB = C (pB.coeff 0) := eq_C_of_natDegree_eq_zero hpB_deg
    have hB_single : B = single (-3) (pB.coeff 0) := by
      rw [hpB_C, embedY_C] at hpB
      have h1 := congrArg (fun x : L1 k => single (-3) (1 : k) * x) hpB
      simp only [neg_neg, ← mul_assoc, L1_single_mul_single, neg_add_cancel, one_mul, add_zero,
        show (single (0 : ℤ) (1 : k) : L1 k) = 1 from rfl, one_mul] at h1
      exact h1.symm
    rw [hB_single] at hJ0_eq
    have hLHS_eq : dY (((1 : k) / 4) • (single (-3) (pB.coeff 0) * single (-3) (pB.coeff 0) *
        single (-3) (pB.coeff 0))) = single (-10) (-(9 : k) / 4 * pB.coeff 0 ^ 3) := by
      simp only [L1_single_mul_single, smul_single, smul_eq_mul, dY_single]
      congr 1; push_cast; ring
    rw [hLHS_eq] at hJ0_eq
    have hc_neg2 := congrArg (fun f : L1 k => f.coeff (-2)) hJ0_eq
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by decide),
      L1_single_mul_coeff, show (-2 : ℤ) - -4 = 2 by decide] at hc_neg2
    exact mul_ne_zero (by intro h; exact hc' (by linear_combination -h / 2)) hH_coeff2 hc_neg2.symm

private theorem branchA_exclude {P' Q' : Plane k} {u v c : k} {f : k[X]}
    (s : StandardPQ P' Q' 2 3 7 21)
    (hcorner1 : AtCorner (rotated P') ((2 * 21 : ℕ) : ℤ) (2 * 7) 1)
    (hQ_cap1 : capped 1 (-1) ((3 * (21 - 7) : ℕ) : ℤ) (rotated Q'))
    (hQ_corner : (rotated Q').coeff ((3 * 21 : ℕ), 3 * 7) ≠ 0)
    (hQ_supp : ∀ e ∈ (rotated Q').coeff.support, e.2 ≤ 3 * 7)
    (hc : c ≠ 0) (hj : jac (rotated P') (rotated Q') = single (0, 0) c)
    (l : LatticePQ 2 3 (start 7 21) (embed P') (embed Q') 5 20 u v f)
    (u_root : k) (hu_ne : u_root ≠ 0) (hu_rm : f.rootMultiplicity u_root = 5) : False := by
  have hrowP_emb : RowAt 4 (-1) (embed P') 14 (C u * f ^ 2) :=
    reweight (r := 4) (t := -1) (e := 14) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.left
  have hrowQ_emb : RowAt 4 (-1) (embed Q') 21 (C v * f ^ 3) :=
    reweight (r := 4) (t := -1) (e := 21) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.right
  obtain ⟨Rp, hRp_eq, hrowP_rot⟩ :=
    rotate_face_offset (B := 4) (M := 4) (r := 2) (by decide) (by decide) (by decide) hrowP_emb
  obtain ⟨Rq, hRq_eq, hrowQ_rot⟩ :=
    rotate_face_offset (B := 4) (M := 6) (r := 3) (by decide) (by decide) (by decide) hrowQ_emb
  let α : k := u_root ^ 4
  have hα_ne : α ≠ 0 := pow_ne_zero 4 hu_ne
  have hRp_ne : Rp ≠ 0 := by intro h; apply hrowP_emb.nz; rw [hRp_eq, h, zero_comp, mul_zero]
  have hRq_ne : Rq ≠ 0 := by intro h; apply hrowQ_emb.nz; rw [hRq_eq, h, zero_comp, mul_zero]
  have hf_deg : f.natDegree = 21 := l.face.degree
  have hRp_comp_ne : Rp.comp (X ^ 4) ≠ 0 := fun h => hrowP_emb.nz (by rw [hRp_eq, h, mul_zero])
  have hRq_comp_ne : Rq.comp (X ^ 4) ≠ 0 := fun h => hrowQ_emb.nz (by rw [hRq_eq, h, mul_zero])
  have hRp_deg : Rp.natDegree = 10 := by
    have h1 := congrArg natDegree hRp_eq
    rw [natDegree_C_mul l.face.scaleP, natDegree_pow, hf_deg,
      natDegree_mul (pow_ne_zero 2 X_ne_zero) hRp_comp_ne, natDegree_X_pow,
      natDegree_comp, natDegree_X_pow] at h1; omega
  have hRq_deg : Rq.natDegree = 15 := by
    have h1 := congrArg natDegree hRq_eq
    rw [natDegree_C_mul l.face.scaleQ, natDegree_pow, hf_deg,
      natDegree_mul (pow_ne_zero 3 X_ne_zero) hRq_comp_ne, natDegree_X_pow,
      natDegree_comp, natDegree_X_pow] at h1; omega
  have hXpow_rm : ∀ m : ℕ, ((X : k[X]) ^ m).rootMultiplicity u_root = 0 := fun m =>
    rootMultiplicity_eq_zero (by simp [IsRoot, pow_ne_zero m hu_ne])
  have hRp_rm : Rp.rootMultiplicity α = 10 := by
    have h1 : (C u * f ^ 2).rootMultiplicity u_root = 10 := by
      rw [rootMultiplicity_C_mul l.face.scaleP, pow_two,
        rootMultiplicity_mul (mul_ne_zero l.face.root l.face.root), hu_rm]
    rw [hRp_eq, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hRp_comp_ne),
      hXpow_rm 2, zero_add, pullback_order hRp_ne hu_ne (by decide : 0 < 4)] at h1
    exact h1
  have hRq_rm : Rq.rootMultiplicity α = 15 := by
    have h1 : (C v * f ^ 3).rootMultiplicity u_root = 15 := by
      rw [rootMultiplicity_C_mul l.face.scaleQ, pow_succ, pow_two,
        rootMultiplicity_mul (mul_ne_zero (mul_ne_zero l.face.root l.face.root) l.face.root),
        rootMultiplicity_mul (mul_ne_zero l.face.root l.face.root), hu_rm]
    rw [hRq_eq, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 3 X_ne_zero) hRq_comp_ne),
      hXpow_rm 3, zero_add, pullback_order hRq_ne hu_ne (by decide : 0 < 4)] at h1
    exact h1
  obtain ⟨aP, haP_ne, hRp_form⟩ := poly_eq_C_mul_pow_of_rootMult hRp_ne hRp_deg hRp_rm
  obtain ⟨aQ, haQ_ne, hRq_form⟩ := poly_eq_C_mul_pow_of_rootMult hRq_ne hRq_deg hRq_rm
  have hmainP : RowAt (-1) 4 (rotated P') 14 (C aP * X ^ 4 * (X - C α) ^ 10) := by
    have h1 : X ^ 4 * Rp = C aP * X ^ 4 * (X - C α) ^ 10 := by rw [hRp_form, ← mul_assoc, mul_comm (X ^ 4)]
    change RowAt (-1) 4 (rotated P') 14 _ at hrowP_rot; rwa [h1] at hrowP_rot
  have hmainQ : RowAt (-1) 4 (rotated Q') 21 (C aQ * X ^ 6 * (X - C α) ^ 15) := by
    have h1 : X ^ 6 * Rq = C aQ * X ^ 6 * (X - C α) ^ 15 := by rw [hRq_form, ← mul_assoc, mul_comm (X ^ 6)]
    change RowAt (-1) 4 (rotated Q') 21 _ at hrowQ_rot; rwa [h1] at hrowQ_rot
  have hP_supp : ∀ e ∈ (rotated P').coeff.support, e.2 ≤ 2 * 7 := by
    intro e he; rw [rotated_support] at he; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he; exact (s.left w hw).1
  have hdgP : (C aP * X ^ 4 * (X - C α) ^ 10).natDegree = 2 * 7 := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr haP_ne) (pow_ne_zero 4 X_ne_zero))
      (pow_ne_zero 10 (X_sub_C_ne_zero α)), natDegree_C_mul haP_ne, natDegree_X_pow,
      natDegree_pow, natDegree_X_sub_C]
  obtain ⟨β, hcapP1, hcapQ1, hrowP1, _, _, hj1⟩ :=
    advance_to_three (p := 2) (q := 3) (a := 7) (A := 1) (B := 4) (d0 := 14)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hmainP hdgP (by decide) (by simp [IsRoot]) (by simp [IsRoot]) hα_ne.symm
      (fun m hm _ => (by decide : Nat.Coprime 14 3).dvd_of_dvd_mul_left hm)
      hcorner1 hP_supp hQ_cap1 hQ_corner hQ_supp hc hj
  let F1 := shiftMap 2 β (rotated P')
  let G1 := shiftMap 2 β (rotated Q')
  have hrowQ1 : RowAt (-1) 4 G1 21 (C aQ * X ^ 6 * (X - C α) ^ 15) :=
    shiftMap_preserves_neg_face (A := 1) (B := 4) (N := 2) (by decide) (by decide) hmainQ
  let F2 := shiftMap 4 α F1
  let G2 := shiftMap 4 α G1
  have hcapP2 : capped 1 (-3) 0 F2 := shiftMap_preserves_capped_below (K := 3) (N := 4) (by decide) α hcapP1
  have hcapQ2 : capped 1 (-3) 0 G2 := shiftMap_preserves_capped_below (K := 3) (N := 4) (by decide) α hcapQ1
  have hj2 : jac F2 G2 = single (0, 0) c := by rw [shiftMap_jac, hj1, shiftMap_constant]
  have hrowP2 : RowAt (-1) 4 F2 14 (C aP * (X + C α) ^ 4 * X ^ 10) := by
    have h := shiftMap_self_row α (by simpa using hrowP1 : RowAt (-1) 4 F1 14 _)
    rwa [show ((C aP * X ^ 4 * (X - C α) ^ 10 : k[X]).comp (X + C α)) = C aP * (X + C α) ^ 4 * X ^ 10 by
      simp [mul_comp, pow_comp, sub_comp]] at h
  have hrowQ2 : RowAt (-1) 4 G2 21 (C aQ * (X + C α) ^ 6 * X ^ 15) := by
    have h := shiftMap_self_row α hrowQ1
    rwa [show ((C aQ * X ^ 6 * (X - C α) ^ 15 : k[X]).comp (X + C α)) = C aQ * (X + C α) ^ 6 * X ^ 15 by
      simp [mul_comp, pow_comp, sub_comp]] at h
  have hF2corn : F2.coeff (((2 * 13 : ℕ) : ℤ), 2 * 5) ≠ 0 := by
    have h1 := topRow_coeff (ρ := -1) (σ := 4) (d := ((14 : ℕ) : ℤ)) (by decide) (i := 26) (j := 10) (by decide) F2
    rw [hrowP2.row] at h1
    change F2.coeff (26, 10) ≠ 0
    rw [← h1, mul_comm (C aP * (X + C α) ^ 4), coeff_X_pow_mul, coeff_C_mul, coeff_zero_eq_eval_zero]
    simp [haP_ne, pow_ne_zero 4 hα_ne]
  have hG2corn : G2.coeff (((3 * 13 : ℕ) : ℤ), 3 * 5) ≠ 0 := by
    have h1 := topRow_coeff (ρ := -1) (σ := 4) (d := ((21 : ℕ) : ℤ)) (by decide) (i := 39) (j := 15) (by decide) G2
    rw [hrowQ2.row] at h1
    change G2.coeff (39, 15) ≠ 0
    rw [← h1, mul_comm (C aQ * (X + C α) ^ 6), coeff_X_pow_mul, coeff_C_mul, coeff_zero_eq_eval_zero]
    simp [haQ_ne, pow_ne_zero 6 hα_ne]
  have hF2clear : ∀ e ∈ F2.coeff.support, wt (-1) 4 e = 2 * ((-1) * 13 + 4 * 5) → 2 * 5 ≤ e.2 := by
    intro e he hwt
    have h1 := topRow_coeff (ρ := -1) (σ := 4) (d := ((14 : ℕ) : ℤ)) (by decide) (by simpa using hwt) F2
    rw [hrowP2.row] at h1
    have hne : (C aP * (X + C α) ^ 4 * X ^ 10).coeff e.2 ≠ 0 := h1.symm ▸ Finsupp.mem_support_iff.mp he
    by_contra hlt; rw [mul_comm _ (X ^ 10), coeff_X_pow_mul', ite_eq_right (by omega)] at hne; exact hne rfl
  have hG2clear : ∀ e ∈ G2.coeff.support, wt (-1) 4 e = 3 * ((-1) * 13 + 4 * 5) → 3 * 5 ≤ e.2 := by
    intro e he hwt
    have h1 := topRow_coeff (ρ := -1) (σ := 4) (d := ((21 : ℕ) : ℤ)) (by decide) (by simpa using hwt) G2
    rw [hrowQ2.row] at h1
    have hne : (C aQ * (X + C α) ^ 6 * X ^ 15).coeff e.2 ≠ 0 := h1.symm ▸ Finsupp.mem_support_iff.mp he
    by_contra hlt; rw [mul_comm _ (X ^ 15), coeff_X_pow_mul', ite_eq_right (by omega)] at hne; exact hne rfl
  obtain ⟨hcapP2_3, hcapQ2_3⟩ :=
    coprime_lower_sweep (p := 2) (q := 3) (i0 := 13) (j0 := 5) (Rhi := 1) (Shi := 4) (Rlo := 1) (Slo := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun n h => by omega) (by simpa using hrowP2.cap) (by simpa using hrowQ2.cap)
      hF2clear hG2clear hF2corn hG2corn hc hj2
  obtain ⟨γ, a3, b3, ha3_ne, hb3_ne, hrowP3_3, hrowQ3_3, hF3corn, hG3corn, hF3clear, hG3clear, hj3⟩ :=
    integer_slope_shift (p := 2) (q := 3) (i0 := 13) (j0 := 5) (n := 3) (Rhi := 1) (Shi := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa using hrowP2.cap) (by simpa using hrowQ2.cap) hcapP2_3 hcapQ2_3 hF2corn hG2corn hc hj2
  let F3 := shiftMap 3 γ F2
  let G3 := shiftMap 3 γ G2
  have hrowP3_3' : RowAt (-1) 3 F3 4 (C a3 * X ^ 10) := by simpa [F3] using hrowP3_3
  have hrowQ3_3' : RowAt (-1) 3 G3 6 (C b3 * X ^ 15) := by simpa [G3] using hrowQ3_3
  have hcapP3 : capped 1 (-3) 0 F3 := shiftMap_preserves_capped_below (K := 3) (N := 3) (by decide) γ hcapP2
  have hcapQ3 : capped 1 (-3) 0 G3 := shiftMap_preserves_capped_below (K := 3) (N := 3) (by decide) γ hcapQ2
  have hrowP3_4 : RowAt (-1) 4 F3 14 (C aP * (X + C α) ^ 4 * X ^ 10) :=
    shiftMap_preserves_neg_face (A := 1) (B := 4) (N := 3) (by decide) (by decide) hrowP2
  obtain ⟨hcapP3_38, _⟩ :=
    coprime_lower_sweep (p := 2) (q := 3) (i0 := 13) (j0 := 5) (Rhi := 1) (Shi := 3) (Rlo := 3) (Slo := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun n h => by omega) (by simpa using hrowP3_3.cap) (by simpa using hrowQ3_3.cap)
      hF3clear hG3clear hF3corn hG3corn hc hj3
  obtain ⟨P0, hP0_ins, hP0_coeff⟩ := realizeK 3 F3 hcapP3
  obtain ⟨Q0, hQ0_ins, hQ0_coeff⟩ := realizeK 3 G3 hcapQ3
  have hjac0 : jac9 P0 Q0 = monomial 1 (C (-c)) := realizeK_jac (K := 3) (by decide) hP0_ins hQ0_ins hj3
  let P1 : Polynomial (Polynomial k) := C (C a3⁻¹) * P0
  let Q1 : Polynomial (Polynomial k) := C (C b3⁻¹) * Q0
  have hP1_coeff : ∀ i j : ℕ, (P1.coeff i).coeff j = a3⁻¹ * F3.coeff (3 * (j : ℤ) - i, j) := fun i j => by
    simp only [P1, coeff_C_mul, hP0_coeff]; norm_cast
  have hQ1_coeff : ∀ i j : ℕ, (Q1.coeff i).coeff j = b3⁻¹ * G3.coeff (3 * (j : ℤ) - i, j) := fun i j => by
    simp only [Q1, coeff_C_mul, hQ0_coeff]; norm_cast
  have hP1_4 : P1.coeff 4 = X ^ 10 := by
    ext j; rw [hP1_coeff, coeff_X_pow]
    have h1 := topRow_coeff (ρ := -1) (σ := 3) (d := ((4 : ℕ) : ℤ)) (by decide)
      (i := 3 * (j : ℤ) - ((4 : ℕ) : ℤ)) (j := j) (by simp only [wt]; ring) F3
    rw [hrowP3_3'.row] at h1
    rw [← h1, coeff_C_mul, coeff_X_pow, ← mul_assoc, inv_mul_cancel₀ ha3_ne, one_mul]
  have hP1_gt : ∀ i, 4 < i → P1.coeff i = 0 := fun i hi => by
    ext j; rw [hP1_coeff, Polynomial.coeff_zero]
    have h0 : F3.coeff (3 * (j : ℤ) - i, j) = 0 := by
      by_contra hne; have hcap := hrowP3_3'.cap _ (Finsupp.mem_support_iff.mpr hne); simp only [wt] at hcap; omega
    rw [h0, mul_zero]
  have hQ1_6 : Q1.coeff 6 = X ^ 15 := by
    ext j; rw [hQ1_coeff, coeff_X_pow]
    have h1 := topRow_coeff (ρ := -1) (σ := 3) (d := ((6 : ℕ) : ℤ)) (by decide)
      (i := 3 * (j : ℤ) - ((6 : ℕ) : ℤ)) (j := j) (by simp only [wt]; ring) G3
    rw [hrowQ3_3'.row] at h1
    rw [← h1, coeff_C_mul, coeff_X_pow, ← mul_assoc, inv_mul_cancel₀ hb3_ne, one_mul]
  have hQ1_gt : ∀ i, 6 < i → Q1.coeff i = 0 := fun i hi => by
    ext j; rw [hQ1_coeff, Polynomial.coeff_zero]
    have h0 : G3.coeff (3 * (j : ℤ) - i, j) = 0 := by
      by_contra hne; have hcap := hrowQ3_3'.cap _ (Finsupp.mem_support_iff.mpr hne); simp only [wt] at hcap; omega
    rw [h0, mul_zero]
  have hP1_3_11 : (P1.coeff 3).coeff 11 ≠ 0 := by
    rw [hP1_coeff]
    have h1 := topRow_coeff (ρ := -1) (σ := 4) (d := ((14 : ℕ) : ℤ)) (by decide)
      (i := 3 * ((11 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) (j := 11) (by decide) F3
    rw [hrowP3_4.row] at h1
    rw [← h1, mul_comm (C aP * (X + C α) ^ 4), coeff_X_pow_mul', ite_eq_left (by decide),
      show 11 - 10 = 1 by decide, coeff_C_mul]
    have hX1 : ((X + C α : k[X]) ^ 4).coeff 1 = 4 * α ^ 3 := by
      have hexp : (X + C α : k[X]) ^ 4 = X ^ 4 + C (4 * α) * X ^ 3 + C (6 * α ^ 2) * X ^ 2 +
          C (4 * α ^ 3) * X + C (α ^ 4) := by simp only [map_mul, map_pow, map_ofNat]; ring
      rw [hexp]
      simp only [Polynomial.coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
        Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero]
    rw [hX1]
    exact mul_ne_zero (inv_ne_zero ha3_ne) (mul_ne_zero haP_ne (mul_ne_zero (by norm_num) (pow_ne_zero 3 hα_ne)))
  have hP1_lb : ∀ i j : ℕ, (P1.coeff i).coeff j ≠ 0 → 3 * i ≤ j + 2 := by
    intro i j hne; rw [hP1_coeff] at hne
    have hFne : F3.coeff (3 * (j : ℤ) - i, j) ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have hcap := hcapP3_38 (3 * (j : ℤ) - i, j) (Finsupp.mem_support_iff.mpr hFne)
    simp only [wt] at hcap; omega
  have hjac1 : jac9 P1 Q1 = monomial 1 (C (a3⁻¹ * b3⁻¹ * (-c))) := by
    rw [show P1 = C (C a3⁻¹) * P0 from rfl, show Q1 = C (C b3⁻¹) * Q0 from rfl,
      jac9_C_mul, hjac0, C_mul_monomial, ← C_mul]
  exact branchA_algebra (mul_ne_zero (mul_ne_zero (inv_ne_zero ha3_ne) (inv_ne_zero hb3_ne)) (neg_ne_zero.mpr hc))
    hP1_4 hP1_gt hQ1_6 hQ1_gt hP1_3_11 hP1_lb hjac1

end BranchA

section BranchB

private theorem branchB_jac_form (H E D : (L1 k)[X]) :
    (2 : (L1 k)[X]) * L1jac (H ^ 2 + E) (H ^ 3 + C (single (0 : ℤ) ((3 : k) / 2)) * E * H + D) =
      (4 : (L1 k)[X]) * H * L1jac H D + (3 : (L1 k)[X]) * E * L1jac E H + (2 : (L1 k)[X]) * L1jac E D := by
  have h23 : (2 : (L1 k)[X]) * C (single (0 : ℤ) ((3 : k) / 2)) = (3 : (L1 k)[X]) := by
    rw [show (2 : (L1 k)[X]) = C (single 0 (2 : k)) by rw [← L1_ofNat_eq_single 2, map_ofNat],
      ← C_mul, L1_single_mul_single, zero_add, show (2 : k) * ((3 : k) / 2) = 3 by norm_num,
      ← L1_ofNat_eq_single 3, map_ofNat]
  have hH2 : ∀ A : (L1 k)[X], L1jac (H ^ 2) A = (2 : (L1 k)[X]) * H * L1jac H A := fun A => by
    rw [pow_two, L1jac_mul_left]; ring
  have hH3 : ∀ A : (L1 k)[X], L1jac A (H ^ 3) = (3 : (L1 k)[X]) * H ^ 2 * L1jac A H := fun A => by
    rw [pow_succ, pow_two, L1jac_mul_right, L1jac_mul_right]; ring
  simp only [L1jac_add_left, L1jac_add_right, hH2, hH3, L1jac_mul_right,
    L1jac_self, L1jac_C_const_right, L1jac_anticomm H E,
    mul_zero, zero_mul, add_zero, zero_add]
  linear_combination (E * L1jac E H - 2 * H ^ 2 * L1jac E H) * h23

private theorem natDegree_L1jac_le {P Q : (L1 k)[X]} {dP dQ : ℕ}
    (hP : P.natDegree ≤ dP) (hQ : Q.natDegree ≤ dQ) : (L1jac P Q).natDegree ≤ dP + dQ - 1 := by
  have hdP : (dYP P).natDegree ≤ dP := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [dYP_coeff, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i), map_zero]
  have hdQ : (dYP Q).natDegree ≤ dQ := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [dYP_coeff, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i), map_zero]
  have h1 : (P.derivative * dYP Q).natDegree ≤ dP + dQ - 1 := by
    by_cases hp0 : dP = 0
    · rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0), derivative_C, zero_mul, natDegree_zero]; omega
    · exact natDegree_mul_le.trans (by have := natDegree_derivative_le (p := P); omega)
  have h2 : (dYP P * Q.derivative).natDegree ≤ dP + dQ - 1 := by
    by_cases hq0 : dQ = 0
    · rw [eq_C_of_natDegree_eq_zero (by omega : Q.natDegree = 0), derivative_C, mul_zero, natDegree_zero]; omega
    · exact natDegree_mul_le.trans (by have := natDegree_derivative_le (p := Q); omega)
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

private theorem branchB_top_coeff {a b e2 e1 e0 : L1 k} {D : (L1 k)[X]} {j : ℕ}
    (hj : 2 ≤ j) (hD : ∀ i, j < i → D.coeff i = 0) :
    ((4 : (L1 k)[X]) * (C (single 1 1) * X ^ 3 + C a * X + C b) *
        L1jac (C (single 1 1) * X ^ 3 + C a * X + C b) D +
      (3 : (L1 k)[X]) * (C e2 * X ^ 2 + C e1 * X + C e0) *
        L1jac (C e2 * X ^ 2 + C e1 * X + C e0) (C (single 1 1) * X ^ 3 + C a * X + C b) +
      (2 : (L1 k)[X]) * L1jac (C e2 * X ^ 2 + C e1 * X + C e0) D).coeff (j + 5) =
      single 1 4 * (single 1 3 * dY (D.coeff j) - (j : L1 k) * D.coeff j) := by
  set H : (L1 k)[X] := C (single 1 1) * X ^ 3 + C a * X + C b
  set E : (L1 k)[X] := C e2 * X ^ 2 + C e1 * X + C e0
  set H0 : (L1 k)[X] := C (single 1 1) * X ^ 3
  set H1 : (L1 k)[X] := C a * X + C b
  have hD_deg : D.natDegree ≤ j := natDegree_le_iff_coeff_eq_zero.mpr hD
  have hH0_deg : H0.natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans (by simp)
  have hH1_deg : H1.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hH_deg : H.natDegree ≤ 3 := by
    rw [show H = H0 + H1 by simp [H, H0, H1, add_assoc]]
    exact (natDegree_add_le _ _).trans (max_le hH0_deg (by omega))
  have hE_deg : E.natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
        ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
  have h3E_deg : ((3 : (L1 k)[X]) * E).natDegree ≤ 2 := natDegree_mul_le.trans (by simp; omega)
  have h4H1_deg : ((4 : (L1 k)[X]) * H1).natDegree ≤ 1 := natDegree_mul_le.trans (by simp; omega)
  have h4H0_deg : ((4 : (L1 k)[X]) * H0).natDegree ≤ 3 := natDegree_mul_le.trans (by simp; omega)
  have ht2 : ((3 : (L1 k)[X]) * E * L1jac E H).coeff (j + 5) = 0 :=
    coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by
      have := natDegree_L1jac_le hE_deg hH_deg; omega))
  have ht3 : ((2 : (L1 k)[X]) * L1jac E D).coeff (j + 5) = 0 :=
    coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by
      have := natDegree_L1jac_le hE_deg hD_deg; simp; omega))
  have ht1b : ((4 : (L1 k)[X]) * H1 * L1jac H D).coeff (j + 5) = 0 :=
    coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by
      have := natDegree_L1jac_le hH_deg hD_deg; omega))
  have ht1c : ((4 : (L1 k)[X]) * H0 * L1jac H1 D).coeff (j + 5) = 0 :=
    coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by
      have := natDegree_L1jac_le hH1_deg hD_deg; omega))
  have ht1a : ((4 : (L1 k)[X]) * H0 * L1jac H0 D).coeff (j + 5) =
      single 1 4 * (single 1 3 * dY (D.coeff j) - (j : L1 k) * D.coeff j) := by
    have hH0' : H0.derivative = C (single 1 3) * X ^ 2 := by
      simp only [H0, derivative_C_mul, derivative_X_pow]
      rw [← mul_assoc, ← C_mul, ← L1_single_zero_nat 3, L1_single_mul_single]; norm_num
    have hdH0 : dYP H0 = X ^ 3 := by
      rw [show H0 = C (single 1 (1 : k)) * X ^ 3 from rfl, dYP_mul, dYP_C, dYP_pow, dYP_X,
        mul_zero, mul_zero, add_zero, dY_single]
      simp [show (single (0 : ℤ) (1 : k) : L1 k) = 1 from rfl]
    have h4H0 : (4 : (L1 k)[X]) * H0 = C (single 1 4) * X ^ 3 := by
      rw [show H0 = C (single 1 (1 : k)) * X ^ 3 from rfl, ← mul_assoc,
        show (4 : (L1 k)[X]) = C (single 0 4) by rw [← L1_ofNat_eq_single 4, map_ofNat],
        ← C_mul, L1_single_mul_single]; norm_num
    rw [h4H0, L1jac, hH0', hdH0, mul_sub]
    have hA : (C (single 1 (4 : k)) * X ^ 3 * (C (single 1 3) * X ^ 2 * dYP D)).coeff (j + 5) =
        single 1 4 * (single 1 3 * dY (D.coeff j)) := by
      rw [show C (single 1 (4 : k)) * X ^ 3 * (C (single 1 3) * X ^ 2 * dYP D) =
          C (single 1 4 * single 1 3) * (X ^ 5 * dYP D) by simp only [map_mul]; ring,
        coeff_C_mul, coeff_X_pow_mul, dYP_coeff, mul_assoc]
    have hB : (C (single 1 (4 : k)) * X ^ 3 * (X ^ 3 * D.derivative)).coeff (j + 5) =
        single 1 4 * ((j : L1 k) * D.coeff j) := by
      have hj' : ((j - 1 : ℕ) : L1 k) + 1 = (j : L1 k) := by
        rw [← Nat.cast_succ, show (j - 1).succ = j by omega]
      rw [show C (single 1 (4 : k)) * X ^ 3 * (X ^ 3 * D.derivative) =
          C (single 1 4) * (X ^ 6 * D.derivative) by ring,
        coeff_C_mul, show j + 5 = (j - 1) + 6 by omega, coeff_X_pow_mul, coeff_derivative,
        Nat.sub_add_cancel (by omega : 1 ≤ j), mul_comm (D.coeff j), hj']
    rw [Polynomial.coeff_sub, hA, hB, ← mul_sub]
  have hsplit : (4 : (L1 k)[X]) * H * L1jac H D =
      (4 : (L1 k)[X]) * H0 * L1jac H0 D + (4 : (L1 k)[X]) * H0 * L1jac H1 D +
      (4 : (L1 k)[X]) * H1 * L1jac H D := by
    rw [show H = H0 + H1 by simp [H, H0, H1, add_assoc], L1jac_add_left]; ring
  rw [Polynomial.coeff_add, Polynomial.coeff_add, ht2, ht3, add_zero, add_zero,
    hsplit, Polynomial.coeff_add, Polynomial.coeff_add, ht1a, ht1c, ht1b, add_zero, add_zero]

private theorem branchB_expand_deg1 (a b e2 e1 e0 r1 r0 : L1 k) :
    let Y : L1 k := single 1 1
    let H : (L1 k)[X] := C Y * X ^ 3 + C a * X + C b
    let E : (L1 k)[X] := C e2 * X ^ 2 + C e1 * X + C e0
    let D : (L1 k)[X] := C r1 * X + C r0
    (4 : (L1 k)[X]) * H * L1jac H D + (3 : (L1 k)[X]) * E * L1jac E H + (2 : (L1 k)[X]) * L1jac E D =
      C (12 * Y ^ 2 * dY r1 - 9 * Y * e2 * dY e2 - 4 * Y * r1 + 6 * e2 ^ 2) * X ^ 6 +
      C (12 * Y ^ 2 * dY r0 - 9 * Y * e1 * dY e2 - 9 * Y * e2 * dY e1 + 9 * e1 * e2) * X ^ 5 +
      C (16 * Y * a * dY r1 - 9 * Y * e0 * dY e2 - 9 * Y * e1 * dY e1 - 9 * Y * e2 * dY e0 -
         4 * Y * r1 * dY a - 3 * a * e2 * dY e2 - 4 * a * r1 + 6 * e0 * e2 + 3 * e1 ^ 2 + 6 * e2 ^ 2 * dY a) * X ^ 4 +
      C (16 * Y * a * dY r0 + 12 * Y * b * dY r1 - 9 * Y * e0 * dY e1 - 9 * Y * e1 * dY e0 -
         4 * Y * r1 * dY b - 3 * a * e1 * dY e2 - 3 * a * e2 * dY e1 - 4 * b * r1 +
         3 * e0 * e1 + 9 * e1 * e2 * dY a + 6 * e2 ^ 2 * dY b) * X ^ 3 +
      C (12 * Y * b * dY r0 - 9 * Y * e0 * dY e0 + 4 * a ^ 2 * dY r1 -
         3 * a * e0 * dY e2 - 3 * a * e1 * dY e1 - 3 * a * e2 * dY e0 - 4 * a * r1 * dY a +
         6 * e0 * e2 * dY a + 3 * e1 ^ 2 * dY a + 9 * e1 * e2 * dY b +
         4 * e2 * dY r1 - 2 * r1 * dY e2) * X ^ 2 +
      C (4 * a ^ 2 * dY r0 + 4 * a * b * dY r1 - 3 * a * e0 * dY e1 - 3 * a * e1 * dY e0 -
         4 * a * r1 * dY b - 4 * b * r1 * dY a + 3 * e0 * e1 * dY a +
         6 * e0 * e2 * dY b + 3 * e1 ^ 2 * dY b + 2 * e1 * dY r1 + 4 * e2 * dY r0 - 2 * r1 * dY e1) * X +
      C (4 * a * b * dY r0 - 3 * a * e0 * dY e0 - 4 * b * r1 * dY b + 3 * e0 * e1 * dY b +
         2 * e1 * dY r0 - 2 * r1 * dY e0) := by
  dsimp only
  set Y : L1 k := single 1 1
  set H : (L1 k)[X] := C Y * X ^ 3 + C a * X + C b
  set E : (L1 k)[X] := C e2 * X ^ 2 + C e1 * X + C e0
  set D : (L1 k)[X] := C r1 * X + C r0
  have hdY_Y : dY Y = 1 := by rw [show Y = single 1 (1 : k) from rfl, dY_single]; simp
  have hH' : H.derivative = (3 : (L1 k)[X]) * C Y * X ^ 2 + C a := by
    simp only [H, derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_ofNat]; ring
  have hdH : dYP H = X ^ 3 + C (dY a) * X + C (dY b) := by
    simp only [H, map_add, dYP_mul, dYP_C, dYP_pow, dYP_X, mul_zero, add_zero, hdY_Y, map_one, one_mul]
  have hE' : E.derivative = (2 : (L1 k)[X]) * C e2 * X + C e1 := by
    simp only [E, derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_ofNat]; ring
  have hdE : dYP E = C (dY e2) * X ^ 2 + C (dY e1) * X + C (dY e0) := by
    simp only [E, map_add, dYP_mul, dYP_C, dYP_pow, dYP_X, mul_zero, add_zero]
  have hD' : D.derivative = C r1 := by
    simp only [D, derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, add_zero, mul_one]
  have hdD : dYP D = C (dY r1) * X + C (dY r0) := by
    simp only [D, map_add, dYP_mul, dYP_C, dYP_X, mul_zero, add_zero]
  simp only [L1jac, hH', hdH, hE', hdE, hD', hdD, H, E, map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 1600000 in
private theorem branchB_solve_deg1 {a b e2 e1 e0 r1 r0 s : L1 k} {c' : k}
    (hc' : c' ≠ 0)
    (hs_supp : ∀ n : ℤ, n < -2 ∨ 2 < n → s.coeff n = 0)
    (hJ : (4 : (L1 k)[X]) * (C (single 1 1) * X ^ 3 + C a * X + C b) *
        L1jac (C (single 1 1) * X ^ 3 + C a * X + C b) (C r1 * X + C r0) +
      (3 : (L1 k)[X]) * (C e2 * X ^ 2 + C e1 * X + C e0) *
        L1jac (C e2 * X ^ 2 + C e1 * X + C e0) (C (single 1 1) * X ^ 3 + C a * X + C b) +
      (2 : (L1 k)[X]) * L1jac (C e2 * X ^ 2 + C e1 * X + C e0) (C r1 * X + C r0) =
      C (single 0 (2 * c')) * X - C (single 0 (2 * c') * s)) : False := by
  set Y : L1 k := single 1 1
  have hY_dY : dY Y = 1 := by rw [show Y = single 1 (1 : k) from rfl, dY_single]; simp
  have hY3 : single (1 : ℤ) (3 : k) = (3 : L1 k) * Y := by
    rw [show Y = single 1 (1 : k) from rfl, L1_ofNat_eq_single 3, L1_single_mul_single]; norm_num
  have hY_pow : ∀ m : ℕ, Y ^ m = single (m : ℤ) (1 : k) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, ih, show Y = single 1 (1 : k) from rfl, L1_single_mul_single, one_mul, Nat.cast_succ]
  have hJexp := branchB_expand_deg1 a b e2 e1 e0 r1 r0
  dsimp only at hJexp
  rw [hJ] at hJexp
  have hRHS_coeff : ∀ i : ℕ, (C (single (0 : ℤ) (2 * c')) * X - C (single 0 (2 * c') * s)).coeff i =
      if i = 1 then single 0 (2 * c') else if i = 0 then -(single 0 (2 * c') * s) else 0 := fun i => by
    rcases i with _ | _ | m <;> simp
  have hC6 : 12 * Y ^ 2 * dY r1 - 9 * Y * e2 * dY e2 - 4 * Y * r1 + 6 * e2 ^ 2 = 0 := by
    have h := congrArg (fun F => F.coeff 6) hJexp; rw [hRHS_coeff 6] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero] at h
    exact h.symm
  have hC5 : 12 * Y ^ 2 * dY r0 - 9 * Y * e1 * dY e2 - 9 * Y * e2 * dY e1 + 9 * e1 * e2 = 0 := by
    have h := congrArg (fun F => F.coeff 5) hJexp; rw [hRHS_coeff 5] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hC4 : 16 * Y * a * dY r1 - 9 * Y * e0 * dY e2 - 9 * Y * e1 * dY e1 - 9 * Y * e2 * dY e0 -
      4 * Y * r1 * dY a - 3 * a * e2 * dY e2 - 4 * a * r1 + 6 * e0 * e2 + 3 * e1 ^ 2 +
      6 * e2 ^ 2 * dY a = 0 := by
    have h := congrArg (fun F => F.coeff 4) hJexp; rw [hRHS_coeff 4] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hC3 : 16 * Y * a * dY r0 + 12 * Y * b * dY r1 - 9 * Y * e0 * dY e1 - 9 * Y * e1 * dY e0 -
      4 * Y * r1 * dY b - 3 * a * e1 * dY e2 - 3 * a * e2 * dY e1 - 4 * b * r1 +
      3 * e0 * e1 + 9 * e1 * e2 * dY a + 6 * e2 ^ 2 * dY b = 0 := by
    have h := congrArg (fun F => F.coeff 3) hJexp; rw [hRHS_coeff 3] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hC2 : 12 * Y * b * dY r0 - 9 * Y * e0 * dY e0 + 4 * a ^ 2 * dY r1 -
      3 * a * e0 * dY e2 - 3 * a * e1 * dY e1 - 3 * a * e2 * dY e0 - 4 * a * r1 * dY a +
      6 * e0 * e2 * dY a + 3 * e1 ^ 2 * dY a + 9 * e1 * e2 * dY b +
      4 * e2 * dY r1 - 2 * r1 * dY e2 = 0 := by
    have h := congrArg (fun F => F.coeff 2) hJexp; rw [hRHS_coeff 2] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hC1 : 4 * a ^ 2 * dY r0 + 4 * a * b * dY r1 - 3 * a * e0 * dY e1 - 3 * a * e1 * dY e0 -
      4 * a * r1 * dY b - 4 * b * r1 * dY a + 3 * e0 * e1 * dY a +
      6 * e0 * e2 * dY b + 3 * e1 ^ 2 * dY b + 2 * e1 * dY r1 + 4 * e2 * dY r0 -
      2 * r1 * dY e1 = single 0 (2 * c') := by
    have h := congrArg (fun F => F.coeff 1) hJexp; rw [hRHS_coeff 1] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hC0 : 4 * a * b * dY r0 - 3 * a * e0 * dY e0 - 4 * b * r1 * dY b + 3 * e0 * e1 * dY b +
      2 * e1 * dY r0 - 2 * r1 * dY e0 = -(single 0 (2 * c') * s) := by
    have h := congrArg (fun F => F.coeff 0) hJexp; rw [hRHS_coeff 0] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hr1_eq : 8 * Y * r1 = 3 * e2 ^ 2 := by
    apply sub_eq_zero.mp
    apply L1_euler_eq_zero_of_not_dvd (j := 4) (by decide)
    rw [hY3, map_sub, mul_assoc (8 : L1 k), dY_ofNat_mul 8, dY_ofNat_mul 3, dY_mul, hY_dY, one_mul, dY_sq]
    push_cast; linear_combination 2 * hC6
  have hdr1_eq : 8 * Y ^ 2 * dY r1 = 6 * Y * e2 * dY e2 - 3 * e2 ^ 2 := by
    have hd := congrArg dY hr1_eq
    rw [mul_assoc (8 : L1 k), dY_ofNat_mul 8, dY_ofNat_mul 3, dY_mul, hY_dY, one_mul, dY_sq] at hd
    linear_combination Y * hd - hr1_eq
  have hdr0_eq : 4 * Y ^ 2 * dY r0 = 3 * Y * (dY e1 * e2 + e1 * dY e2) - 3 * e1 * e2 := by
    apply sub_eq_zero.mp
    apply L1_cancel_single (m := 0) (a := (3 : k)) (by norm_num)
    rw [mul_zero, ← L1_ofNat_eq_single 3]; linear_combination hC5
  let W4 : L1 k := Y * (2 * e0 * e2 + e1 ^ 2) - a * e2 ^ 2
  have hdW4 : dY W4 = (2 * e0 * e2 + e1 ^ 2) + Y * (2 * dY e0 * e2 + 2 * e0 * dY e2 + 2 * e1 * dY e1) -
      dY a * e2 ^ 2 - 2 * a * e2 * dY e2 := by
    dsimp only [W4]
    rw [map_sub, dY_mul, hY_dY, one_mul, map_add, mul_assoc (2 : L1 k), dY_ofNat_mul 2, dY_mul, dY_sq, dY_mul, dY_sq]
    ring
  have hW4 : W4 = 0 := by
    apply L1_euler_eq_zero_of_not_dvd (j := 5) (by decide)
    apply L1_cancel_single (m := 1) (a := (6 : k)) (by norm_num)
    rw [mul_zero, show single (1 : ℤ) (6 : k) = 6 * Y by
      rw [show Y = single 1 (1 : k) from rfl, L1_ofNat_eq_single 6, L1_single_mul_single]; norm_num, hY3, hdW4]
    dsimp only [W4]; push_cast
    linear_combination -(4 * Y ^ 2 * hC4) + 8 * Y * a * hdr1_eq - (2 * Y ^ 2 * dY a + 2 * Y * a) * hr1_eq
  let W3 : L1 k := 2 * Y * e0 * e1 - 2 * a * e1 * e2 - b * e2 ^ 2
  have hdW3 : dY W3 = 2 * e0 * e1 + 2 * Y * (dY e0 * e1 + e0 * dY e1) -
      2 * dY a * e1 * e2 - 2 * a * (dY e1 * e2 + e1 * dY e2) - dY b * e2 ^ 2 - 2 * b * e2 * dY e2 := by
    dsimp only [W3]
    rw [map_sub, map_sub, mul_assoc (2 : L1 k), mul_assoc (2 : L1 k),
      mul_assoc (2 : L1 k), mul_assoc (2 : L1 k),
      dY_ofNat_mul 2, dY_ofNat_mul 2, dY_mul, dY_mul, hY_dY, one_mul, dY_mul, dY_mul, dY_mul, dY_sq]
    ring
  have hW3 : W3 = 0 := by
    apply L1_euler_eq_zero_of_not_dvd (j := 4) (by decide)
    apply L1_cancel_single (m := 1) (a := (6 : k)) (by norm_num)
    rw [mul_zero, show single (1 : ℤ) (6 : k) = 6 * Y by
      rw [show Y = single 1 (1 : k) from rfl, L1_ofNat_eq_single 6, L1_single_mul_single]; norm_num, hY3, hdW3]
    dsimp only [W3]; push_cast
    linear_combination -(4 * Y ^ 2 * hC3) + 16 * Y * a * hdr0_eq + 6 * Y * b * hdr1_eq - (2 * Y ^ 2 * dY b + 2 * Y * b) * hr1_eq
  have hdW3_zero : dY W3 = 0 := by rw [hW3, map_zero]
  have he1e2_ode : single 1 (3 : k) * dY (e1 * e2 ^ 2) - (5 : L1 k) * (e1 * e2 ^ 2) =
      single 2 ((8 : k) / 3 * c') := by
    have hd_prod : dY (e1 * e2 ^ 2) = dY e1 * e2 ^ 2 + 2 * e1 * e2 * dY e2 := by
      rw [dY_mul, dY_sq]; ring
    apply L1_cancel_single (m := 0) (a := (3 : k)) (by norm_num)
    rw [L1_single_mul_single, zero_add, show (3 : k) * ((8 : k) / 3 * c') = 8 * c' by ring,
      show single 2 (8 * c') = 4 * Y ^ 2 * single 0 (2 * c') by
        rw [hY_pow 2, L1_ofNat_eq_single 4, L1_single_mul_single, L1_single_mul_single]
        congr 1; ring,
      ← L1_ofNat_eq_single 3, hY3, hd_prod]
    linear_combination 4 * Y ^ 2 * hC1 - 4 * (a ^ 2 + e2) * hdr0_eq -
      (2 * a * b + e1) * hdr1_eq + (2 * Y * a * dY b + 2 * Y * b * dY a + Y * dY e1) * hr1_eq -
      12 * Y * dY b * hW4 + 6 * Y * a * (hdW3.symm.trans hdW3_zero) - (6 * Y * dY a + 6 * a) * hW3
  have he1e2_eq : e1 * e2 ^ 2 = single 2 ((8 : k) / 3 * c') := L1_euler_eq_single2 he1e2_ode
  have h83_ne : (8 : k) / 3 * c' ≠ 0 := mul_ne_zero (by norm_num) hc'
  obtain ⟨n1, f0, n2, d2, he1_s, he2sq_s, hn12, hf0d2⟩ := L1_mul_eq_single h83_ne he1e2_eq
  have hd2_ne : d2 ≠ 0 := fun h => h83_ne (by rw [← hf0d2, h, mul_zero])
  obtain ⟨r, d0, r', d0', he2_s, he2_s', hrr', hd02⟩ := L1_mul_eq_single hd2_ne (by rwa [pow_two] at he2sq_s)
  have hd0_ne : d0 ≠ 0 := fun h => hd2_ne (by rw [← hd02, h, zero_mul])
  have hrr'_eq : r' = r ∧ d0' = d0 := by
    have hc := congrArg (fun x : L1 k => x.coeff r) (he2_s.symm.trans he2_s')
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_apply] at hc
    by_cases hre : r' = r
    · subst hre; simp at hc; exact ⟨rfl, hc.symm⟩
    · rw [ite_eq_right hre] at hc; exact (hd0_ne hc).elim
  have he1_mono : e1 = single (2 - 2 * r) f0 := (show n1 = 2 - 2 * r by omega) ▸ he1_s
  let e2inv : L1 k := single (-r) d0⁻¹
  have he2_inv : e2 * e2inv = 1 := by
    rw [he2_s, show e2inv = single (-r) d0⁻¹ from rfl, L1_single_mul_single, add_neg_cancel, mul_inv_cancel₀ hd0_ne]; rfl
  let v : L1 k := e0 + 2 * e1 ^ 2 * e2inv
  have hE0 : e2 * e0 = v * e2 - 2 * e1 ^ 2 := by dsimp only [v]; linear_combination -2 * e1 ^ 2 * he2_inv
  have hDE0 : e2 ^ 2 * dY e0 = dY v * e2 ^ 2 - 4 * e1 * dY e1 * e2 + 2 * e1 ^ 2 * dY e2 := by
    have hd := congrArg dY hE0
    rw [dY_mul, map_sub, dY_mul, dY_ofNat_mul 2, dY_sq] at hd
    linear_combination e2 * hd - dY e2 * hE0
  have hA : e2 ^ 2 * a = Y * (2 * v * e2 - 3 * e1 ^ 2) := by linear_combination -hW4 + 2 * Y * hE0
  have hDA : e2 ^ 3 * dY a = (2 * v * e2 - 3 * e1 ^ 2) * e2 +
      Y * (2 * dY v * e2 ^ 2 - 2 * v * dY e2 * e2 - 6 * e1 * dY e1 * e2 + 6 * e1 ^ 2 * dY e2) := by
    have hd := congrArg dY hA
    rw [dY_mul, dY_sq, dY_mul, hY_dY, one_mul, map_sub, show (2 : L1 k) * v * e2 = 2 * (v * e2) by ring,
      dY_ofNat_mul 2, dY_ofNat_mul 3, dY_mul, dY_sq] at hd
    linear_combination e2 * hd - 2 * dY e2 * hA
  have hB : e2 ^ 3 * b = Y * (-2 * v * e1 * e2 + 2 * e1 ^ 3) := by
    linear_combination -e2 * hW3 + 2 * Y * e1 * hE0 - 2 * e1 * hA
  have hDB : e2 ^ 4 * dY b = (-2 * v * e1 * e2 + 2 * e1 ^ 3) * e2 +
      Y * (-2 * dY v * e1 * e2 ^ 2 - 2 * v * dY e1 * e2 ^ 2 + 4 * v * e1 * dY e2 * e2 +
        6 * e1 ^ 2 * dY e1 * e2 - 6 * e1 ^ 3 * dY e2) := by
    have hd := congrArg dY hB
    rw [dY_mul, dY_cube, dY_mul, hY_dY, one_mul, map_add,
      show -(2 : L1 k) * v * e1 * e2 = -(2 * (v * (e1 * e2))) by ring,
      map_neg, dY_ofNat_mul 2, dY_ofNat_mul 2, dY_mul, dY_mul, dY_cube] at hd
    linear_combination e2 * hd - 3 * dY e2 * hB
  -- [U^2] = 0
  have hU2_red : 3 * e2 ^ 4 * (-12 * Y ^ 3 * v * dY v + 3 * Y * e2 ^ 2 * dY e2 - 2 * e2 ^ 3) = 0 := by
    set J2 : L1 k := -36 * Y ^ 3 * dY e0 * e0 - 12 * Y ^ 2 * a * dY e0 * e2 - 12 * Y ^ 2 * a * dY e1 * e1 -
        12 * Y ^ 2 * a * dY e2 * e0 + 36 * Y ^ 2 * b * dY e1 * e2 + 36 * Y ^ 2 * b * dY e2 * e1 +
        24 * Y ^ 2 * dY a * e0 * e2 + 12 * Y ^ 2 * dY a * e1 ^ 2 + 36 * Y ^ 2 * dY b * e1 * e2 +
        12 * Y * a ^ 2 * dY e2 * e2 - 6 * Y * a * dY a * e2 ^ 2 - 36 * Y * b * e1 * e2 +
        9 * Y * dY e2 * e2 ^ 2 - 6 * a ^ 2 * e2 ^ 2 - 6 * e2 ^ 3
    have hJ2 : J2 = 0 := by
      dsimp only [J2]
      linear_combination 4 * Y ^ 2 * hC2 - 12 * Y * b * hdr0_eq - 2 * (a ^ 2 + e2) * hdr1_eq +
        (2 * Y * a * dY a + Y * dY e2) * hr1_eq
    have hpow4 : e2 ^ 4 * J2 = 0 := by rw [hJ2, mul_zero]
    have hrw : e2 ^ 4 * J2 =
        -36 * Y ^ 3 * e2 * (e2 ^ 2 * dY e0) * (e2 * e0) - 12 * Y ^ 2 * e2 * (e2 ^ 2 * a) * (e2 ^ 2 * dY e0) -
        12 * Y ^ 2 * e2 ^ 2 * (e2 ^ 2 * a) * dY e1 * e1 - 12 * Y ^ 2 * e2 * (e2 ^ 2 * a) * dY e2 * (e2 * e0) +
        36 * Y ^ 2 * e2 ^ 2 * (e2 ^ 3 * b) * dY e1 + 36 * Y ^ 2 * e2 * (e2 ^ 3 * b) * dY e2 * e1 +
        24 * Y ^ 2 * e2 * (e2 ^ 3 * dY a) * (e2 * e0) + 12 * Y ^ 2 * e2 * (e2 ^ 3 * dY a) * e1 ^ 2 +
        36 * Y ^ 2 * e2 * (e2 ^ 4 * dY b) * e1 + 12 * Y * e2 * (e2 ^ 2 * a) ^ 2 * dY e2 -
        6 * Y * e2 * (e2 ^ 2 * a) * (e2 ^ 3 * dY a) - 36 * Y * e2 ^ 2 * (e2 ^ 3 * b) * e1 +
        9 * Y * e2 ^ 6 * dY e2 - 6 * e2 ^ 2 * (e2 ^ 2 * a) ^ 2 - 6 * e2 ^ 7 := by dsimp only [J2]; ring
    rw [hrw, hE0, hDE0, hA, hDA, hB, hDB] at hpow4
    linear_combination hpow4
  have hU2_inner : -12 * Y ^ 3 * v * dY v + 3 * Y * e2 ^ 2 * dY e2 - 2 * e2 ^ 3 = 0 := by
    apply L1_cancel_single (m := 4 * r) (a := 3 * d0 ^ 4) (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd0_ne))
    have h3e2 : (3 : L1 k) * e2 ^ 4 = single (4 * r) (3 * d0 ^ 4) := by
      rw [he2_s, L1_ofNat_eq_single 3, pow_succ, pow_succ, pow_succ, pow_one]
      simp only [L1_single_mul_single]; congr 1 <;> ring
    rw [mul_zero, ← h3e2]; exact hU2_red
  have hd_const : dY (single (-2) (1 : k) * e2 ^ 3 - (6 : k) • (v * v)) = 0 := by
    apply L1_cancel_single (m := 3) (a := (1 : k)) one_ne_zero
    rw [mul_zero, map_sub, dY_mul, dY_single, dY_cube, map_smul, dY_mul, L1_smul_eq_single_mul,
      ← L1_ofNat_eq_single 6]
    have hs1 : (single (3 : ℤ) (1 : k) : L1 k) * single (-2 - 1) ((-2 : ℤ) * (1 : k)) = -2 := by
      rw [L1_single_mul_single, show (3 : ℤ) + (-2 - 1) = 0 by decide,
        show (1 : k) * ((-2 : ℤ) * (1 : k)) = -(2 : k) by norm_num, single_neg, ← L1_ofNat_eq_single 2]
    have hs2 : (single (3 : ℤ) (1 : k) : L1 k) * single (-2) (1 : k) = Y := by
      rw [L1_single_mul_single, show (3 : ℤ) + -2 = 1 by decide, one_mul]
    have hs3 : (single (3 : ℤ) (1 : k) : L1 k) = Y ^ 3 := (hY_pow 3).symm
    calc (single (3 : ℤ) (1 : k) : L1 k) * (single (-2 - 1) ((-2 : ℤ) * (1 : k)) * e2 ^ 3 +
            single (-2) (1 : k) * (3 * e2 ^ 2 * dY e2) - 6 * (dY v * v + v * dY v))
        = ((single (3 : ℤ) (1 : k) : L1 k) * single (-2 - 1) ((-2 : ℤ) * (1 : k))) * e2 ^ 3 +
          ((single (3 : ℤ) (1 : k) : L1 k) * single (-2) (1 : k)) * (3 * e2 ^ 2 * dY e2) -
          (single (3 : ℤ) (1 : k) : L1 k) * (6 * (dY v * v + v * dY v)) := by ring
      _ = (-2) * e2 ^ 3 + Y * (3 * e2 ^ 2 * dY e2) - Y ^ 3 * (6 * (dY v * v + v * dY v)) := by
          rw [hs1, hs2, hs3]
      _ = -12 * Y ^ 3 * v * dY v + 3 * Y * e2 ^ 2 * dY e2 - 2 * e2 ^ 3 := by ring
      _ = 0 := hU2_inner
  obtain ⟨C1, hC1_eq⟩ := (dY_eq_zero_iff _).mp hd_const
  have hv2_eq : v * v = single (3 * r - 2) (d0 ^ 3 / 6) + single 0 (-C1 / 6) := by
    have he23 : single (-2) (1 : k) * e2 ^ 3 = single (3 * r - 2) (d0 ^ 3) := by
      rw [he2_s, pow_succ, pow_two]; simp only [L1_single_mul_single]; congr 1 <;> ring
    rw [he23] at hC1_eq
    have h6 : (6 : k) • (v * v) = single (3 * r - 2) (d0 ^ 3) + single 0 (-C1) := by
      rw [single_neg, ← sub_eq_add_neg]
      exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hC1_eq).symm))
    have h1 := congrArg (fun x : L1 k => ((6 : k)⁻¹) • x) h6
    rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_add, smul_single, smul_single,
      smul_eq_mul, smul_eq_mul] at h1
    simpa [div_eq_inv_mul] using h1
  have hC1_zero : C1 = 0 := by
    by_contra hC1_ne
    exact L1_sq_ne_binomial (m := 3 * r - 2) (by omega)
      (div_ne_zero (pow_ne_zero 3 hd0_ne) (by norm_num))
      (div_ne_zero (neg_ne_zero.mpr hC1_ne) (by norm_num)) hv2_eq
  rw [hC1_zero, neg_zero, zero_div, single_zero, add_zero] at hv2_eq
  obtain ⟨mv, v0, mv', v0', hv_s, hv_s', hm_sum, hv0_mul⟩ :=
    L1_mul_eq_single (div_ne_zero (pow_ne_zero 3 hd0_ne) (by norm_num)) hv2_eq
  have hv0_ne : v0 ≠ 0 := fun h =>
    div_ne_zero (pow_ne_zero 3 hd0_ne) (by norm_num : (6 : k) ≠ 0) (by rw [← hv0_mul, h, zero_mul])
  have hmv_eq : mv' = mv ∧ v0' = v0 := by
    have hc := congrArg (fun x : L1 k => x.coeff mv) (hv_s.symm.trans hv_s')
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_apply] at hc
    by_cases hme : mv' = mv
    · subst hme; simp at hc; exact ⟨rfl, hc.symm⟩
    · rw [ite_eq_right hme] at hc; exact (hv0_ne hc).elim
  obtain ⟨k0, hk0⟩ : 2 ∣ r := by omega
  have hv_mono : v = single (3 * k0 - 1) v0 := (show mv = 3 * k0 - 1 by omega) ▸ hv_s
  have h6v02 : 6 * v0 ^ 2 = d0 ^ 3 := by
    rw [hmv_eq.2] at hv0_mul; linear_combination 6 * (by rwa [pow_two] : v0 ^ 2 = d0 ^ 3 / 6)
  -- [U^0] gives contradiction at coeff (11*k0 - 1)
  have hU0_cancel : e2 ^ 2 * (4 * Y ^ 2 * (-(single 0 (2 * c') * s))) =
      3 * (12 * Y ^ 3 * e1 ^ 2 * v * dY v - 8 * Y ^ 3 * e2 * v ^ 2 * dY v +
        6 * Y * e1 * dY e1 * e2 ^ 3 - Y * e2 ^ 4 * dY v - 2 * e1 ^ 2 * e2 ^ 3) := by
    have he23 : e2 ^ 3 = single (3 * r) (d0 ^ 3) := by
      rw [he2_s, pow_succ, pow_two]; simp only [L1_single_mul_single]; congr 1 <;> ring
    apply L1_cancel_single (m := 3 * r) (a := d0 ^ 3) (pow_ne_zero 3 hd0_ne)
    rw [← he23, show e2 ^ 3 * (e2 ^ 2 * (4 * Y ^ 2 * -(single 0 (2 * c') * s))) =
      e2 ^ 5 * (4 * Y ^ 2 * -(single 0 (2 * c') * s)) by ring]
    set J0 : L1 k := -12 * Y ^ 2 * a * dY e0 * e0 + 12 * Y ^ 2 * dY b * e0 * e1 +
        12 * Y * a * b * dY e1 * e2 + 12 * Y * a * b * dY e2 * e1 - 6 * Y * b * dY b * e2 ^ 2 -
        3 * Y * dY e0 * e2 ^ 2 + 6 * Y * dY e1 * e1 * e2 + 6 * Y * dY e2 * e1 ^ 2 -
        12 * a * b * e1 * e2 - 6 * e1 ^ 2 * e2
    have hJ0 : 4 * Y ^ 2 * -(single 0 (2 * c') * s) = J0 := by
      dsimp only [J0]
      linear_combination -(4 * Y ^ 2 * hC0) + (4 * a * b + 2 * e1) * hdr0_eq - (2 * Y * b * dY b + Y * dY e0) * hr1_eq
    have hrw : e2 ^ 5 * J0 =
        -12 * Y ^ 2 * (e2 ^ 2 * a) * (e2 ^ 2 * dY e0) * (e2 * e0) +
        12 * Y ^ 2 * (e2 ^ 4 * dY b) * (e2 * e0) * e1 +
        12 * Y * e2 * (e2 ^ 2 * a) * (e2 ^ 3 * b) * dY e1 +
        12 * Y * (e2 ^ 2 * a) * (e2 ^ 3 * b) * dY e2 * e1 -
        6 * Y * (e2 ^ 3 * b) * (e2 ^ 4 * dY b) - 3 * Y * e2 ^ 5 * (e2 ^ 2 * dY e0) +
        6 * Y * e2 ^ 6 * dY e1 * e1 + 6 * Y * e2 ^ 5 * dY e2 * e1 ^ 2 -
        12 * e2 * (e2 ^ 2 * a) * (e2 ^ 3 * b) * e1 - 6 * e2 ^ 6 * e1 ^ 2 := by dsimp only [J0]; ring
    rw [hJ0, hrw, hE0, hDE0, hA, hB, hDB]; ring
  have hLHS_zero : (e2 ^ 2 * (4 * Y ^ 2 * (-(single 0 (2 * c') * s)))).coeff (11 * k0 - 1) = 0 := by
    have hsimp : e2 ^ 2 * (4 * Y ^ 2 * (-(single 0 (2 * c') * s))) =
        single (4 * k0 + 2) (-8 * c' * d0 ^ 2) * s := by
      rw [he2_s, hk0, hY_pow 2, pow_two, L1_ofNat_eq_single 4,
        show -(single (0 : ℤ) (2 * c') * s) = single 0 (-(2 * c')) * s by
          rw [← L1_smul_eq_single_mul, ← L1_smul_eq_single_mul, neg_smul]]
      calc _ = (single (2 * k0) d0 * single (2 * k0) d0 * single 0 4 * single 2 1 * single 0 (-(2 * c'))) * s := by ring
        _ = single (4 * k0 + 2) (-8 * c' * d0 ^ 2) * s := by
            simp only [L1_single_mul_single]; congr 1; congr 1 <;> ring
    rw [hsimp, L1_single_mul_coeff, hs_supp _ (by omega), mul_zero]
  have hRHS_val : (3 * (12 * Y ^ 3 * e1 ^ 2 * v * dY v - 8 * Y ^ 3 * e2 * v ^ 2 * dY v +
      6 * Y * e1 * dY e1 * e2 ^ 3 - Y * e2 ^ 4 * dY v - 2 * e1 ^ 2 * e2 ^ 3)).coeff (11 * k0 - 1) =
      -(7 : k) * ((3 * k0 - 1 : ℤ) : k) * d0 ^ 4 * v0 := by
    have he2_k : e2 = single (2 * k0) d0 := by rw [he2_s, hk0]
    have he1_k : e1 = single (2 - 4 * k0) f0 := by rw [he1_mono, hk0]; congr 1; ring
    have hde1_k : dY e1 = single (1 - 4 * k0) (((2 - 4 * k0 : ℤ) : k) * f0) := by rw [he1_k, dY_single]; congr 1; ring
    have hdv_k : dY v = single (3 * k0 - 2) (((3 * k0 - 1 : ℤ) : k) * v0) := by rw [hv_mono, dY_single]; congr 1; ring
    have ht1 : 12 * Y ^ 3 * e1 ^ 2 * v * dY v =
        single (4 - 2 * k0) (12 * f0 ^ 2 * ((3 * k0 - 1 : ℤ) : k) * v0 ^ 2) := by
      rw [hY_pow 3, he1_k, hdv_k, hv_mono, pow_two, L1_ofNat_eq_single 12]
      simp only [L1_single_mul_single]; congr 1 <;> ring
    have ht2 : 8 * Y ^ 3 * e2 * v ^ 2 * dY v =
        single (11 * k0 - 1) (8 * d0 * v0 ^ 3 * ((3 * k0 - 1 : ℤ) : k)) := by
      rw [hY_pow 3, he2_k, hdv_k, hv_mono, pow_two, L1_ofNat_eq_single 8]
      simp only [L1_single_mul_single]; congr 1 <;> ring
    have ht3 : 6 * Y * e1 * dY e1 * e2 ^ 3 =
        single (4 - 2 * k0) (6 * f0 ^ 2 * ((2 - 4 * k0 : ℤ) : k) * d0 ^ 3) := by
      rw [show Y = single 1 (1 : k) from rfl, hde1_k, he1_k, he2_k, pow_succ, pow_two, L1_ofNat_eq_single 6]
      simp only [L1_single_mul_single]; congr 1 <;> ring
    have ht4 : Y * e2 ^ 4 * dY v = single (11 * k0 - 1) (d0 ^ 4 * ((3 * k0 - 1 : ℤ) : k) * v0) := by
      rw [show Y = single 1 (1 : k) from rfl, he2_k, hdv_k, pow_succ, pow_succ, pow_succ, pow_one]
      simp only [L1_single_mul_single]; congr 1 <;> ring
    have ht5 : 2 * e1 ^ 2 * e2 ^ 3 = single (4 - 2 * k0) (2 * f0 ^ 2 * d0 ^ 3) := by
      rw [he1_k, he2_k, pow_two, pow_succ, pow_two, L1_ofNat_eq_single 2]
      simp only [L1_single_mul_single]; congr 1 <;> ring
    rw [ht1, ht2, ht3, ht4, ht5, L1_ofNat_eq_single 3, L1_single_mul_coeff, sub_zero]
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      Finsupp.add_apply, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne' (show 4 - 2 * k0 ≠ 11 * k0 - 1 by omega)]
    have h24 : (24 : k) * v0 ^ 3 = 4 * d0 ^ 3 * v0 := by linear_combination 4 * v0 * h6v02
    linear_combination -((3 * k0 - 1 : ℤ) : k) * d0 * h24
  have hcontra : -(7 : k) * ((3 * k0 - 1 : ℤ) : k) * d0 ^ 4 * v0 = 0 := by
    rw [← hRHS_val, ← hU0_cancel, hLHS_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (by omega)))
    (pow_ne_zero 4 hd0_ne)) hv0_ne hcontra

private theorem branchB_algebra {P1 Q1 : Polynomial (Polynomial k)} {c' : k}
    (hc' : c' ≠ 0)
    (hP6 : P1.coeff 6 = X ^ 2) (hPgt : ∀ i, 6 < i → P1.coeff i = 0)
    (hQ9 : Q1.coeff 9 = X ^ 3) (hQgt : ∀ i, 9 < i → Q1.coeff i = 0)
    (hP5_deg : ∀ j, 4 < j → (P1.coeff 5).coeff j = 0)
    (hjac : jac9 P1 Q1 = monomial 1 (C c')) : False := by
  let PL : (L1 k)[X] := liftL1 P1
  let QL : (L1 k)[X] := liftL1 Q1
  let s : L1 k := single (-2) ((1 : k) / 6) * PL.coeff 5
  have hs_supp : ∀ n : ℤ, n < -2 ∨ 2 < n → s.coeff n = 0 := fun n hn => by
    rw [show s = single (-2) ((1 : k) / 6) * PL.coeff 5 from rfl,
      L1_single_mul_coeff, liftL1_coeff, embedY_coeff]
    split_ifs with h0
    · rcases hn with hlt | hgt
      · omega
      · rw [hP5_deg _ (by omega), mul_zero]
    · simp
  let PU : (L1 k)[X] := PL.comp (C 1 * X + C (-s))
  let QU : (L1 k)[X] := QL.comp (C 1 * X + C (-s))
  have hjac_U : L1jac PU QU = C (single 0 c') * X - C (single 0 c' * s) := by
    have hL1 : L1jac PL QL = C (single 0 c') * X := by
      rw [show PL = liftL1 P1 from rfl, show QL = liftL1 Q1 from rfl, ← liftL1_jac, hjac, liftL1_monomial_one_C]
    rw [show PU = PL.comp (C 1 * X + C (-s)) from rfl, show QU = QL.comp (C 1 * X + C (-s)) from rfl,
      L1jac_comp_linear, hL1, mul_comp, C_comp, X_comp]
    simp only [map_one, one_mul, map_neg, C_mul]; ring
  have hPL6 : PL.coeff 6 = single 2 1 := by rw [liftL1_coeff, hP6, embedY_X_pow]; norm_num
  have hQL9 : QL.coeff 9 = single 3 1 := by rw [liftL1_coeff, hQ9, embedY_X_pow]; norm_num
  obtain ⟨hPU_gt, hPU_6_raw, hPU_5_raw⟩ :=
    coeff_comp_linear_top PL 1 (-s) (d := 6) (fun i hi => by rw [liftL1_coeff, hPgt i hi, map_zero])
  obtain ⟨hQU_gt, hQU_9_raw, _⟩ :=
    coeff_comp_linear_top QL 1 (-s) (d := 9) (fun i hi => by rw [liftL1_coeff, hQgt i hi, map_zero])
  have hPU_6 : PU.coeff 6 = single 2 1 := by simpa [PU, hPL6] using hPU_6_raw
  have hPU_5 : PU.coeff 5 = 0 := by
    have h5 := hPU_5_raw (by decide)
    rw [show 6 - 1 = 5 by decide, one_pow, mul_one, mul_one, hPL6] at h5
    change (PL.comp (C 1 * X + C (-s))).coeff 5 = 0
    rw [h5, show s = single (-2) ((1 : k) / 6) * PL.coeff 5 from rfl, ← L1_single_zero_nat 6]
    have hneg : -(single (-2) ((1 : k) / 6) * PL.coeff 5) = single (-2) (-(1 : k) / 6) * PL.coeff 5 := by
      rw [← neg_mul, ← single_neg]; congr 2; ring
    rw [hneg, ← mul_assoc, L1_single_mul_single, L1_single_mul_single]
    norm_num
  have hQU_9 : QU.coeff 9 = single 3 1 := by simpa [QU, hQL9] using hQU_9_raw
  let a : L1 k := single (-1) ((1 : k) / 2) * PU.coeff 4
  let b : L1 k := single (-1) ((1 : k) / 2) * PU.coeff 3
  let e2 : L1 k := PU.coeff 2 - a * a
  let e1 : L1 k := PU.coeff 1 - (2 : L1 k) * a * b
  let e0 : L1 k := PU.coeff 0 - b * b
  let H : (L1 k)[X] := C (single 1 1) * X ^ 3 + C a * X + C b
  let E : (L1 k)[X] := C e2 * X ^ 2 + C e1 * X + C e0
  have hPU_eq : PU = H ^ 2 + E := by
    have h2Ya : (2 : L1 k) * single 1 1 * a = PU.coeff 4 := by
      dsimp only [a]; rw [L1_ofNat_eq_single 2, ← mul_assoc, L1_single_mul_single, L1_single_mul_single]
      norm_num
    have h2Yb : (2 : L1 k) * single 1 1 * b = PU.coeff 3 := by
      dsimp only [b]; rw [L1_ofNat_eq_single 2, ← mul_assoc, L1_single_mul_single, L1_single_mul_single]
      norm_num
    have hY2 : (single (1 : ℤ) (1 : k) : L1 k) ^ 2 = single 2 1 := by
      rw [pow_two, L1_single_mul_single]; norm_num
    have hexp : H ^ 2 + E = C (single 2 1) * X ^ 6 + C (PU.coeff 4) * X ^ 4 +
        C (PU.coeff 3) * X ^ 3 + C (PU.coeff 2) * X ^ 2 + C (PU.coeff 1) * X + C (PU.coeff 0) := by
      rw [← hY2, ← h2Ya, ← h2Yb]
      simp only [H, E, e2, e1, e0, map_sub, map_mul, map_pow, map_ofNat]; ring
    rw [hexp]; apply Polynomial.ext; intro i
    rcases i with _ | _ | _ | _ | _ | _ | _ | m
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp [hPU_5]
    · simp [hPU_6]
    · simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      have h0 : PU.coeff (m + 7) = 0 := hPU_gt (m + 7) (by omega)
      simp [h0]
  let D0 : (L1 k)[X] := QU - H ^ 3 - C (single 0 ((3 : k) / 2)) * E * H
  have hQU_eq : QU = H ^ 3 + C (single 0 ((3 : k) / 2)) * E * H + D0 := by dsimp only [D0]; ring
  have hH_deg : H.natDegree ≤ 3 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simp)) ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
  have hE_deg : E.natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simp)) ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
  have hD0_gt : ∀ i, 8 < i → D0.coeff i = 0 := by
    intro i hi
    have hEH_deg : (C (single 0 ((3 : k) / 2)) * E * H).natDegree ≤ 5 :=
      natDegree_mul_le.trans (by have := (natDegree_C_mul_le (single 0 ((3 : k) / 2)) E).trans hE_deg; omega)
    obtain ⟨hH3_d, hH3_9'⟩ := coeff_pow_top H hH_deg 3
    have hH3_9 : (H ^ 3).coeff 9 = single 3 1 := by
      rw [show (9 : ℕ) = 3 * 3 by decide, hH3_9', show H.coeff 3 = single 1 1 by simp [H],
        pow_succ, pow_two, L1_single_mul_single, L1_single_mul_single]; norm_num
    dsimp only [D0]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub,
      coeff_eq_zero_of_natDegree_lt (p := C (single 0 ((3 : k) / 2)) * E * H) (by omega), sub_zero]
    rcases (show i = 9 ∨ 9 < i by omega) with rfl | hgt
    · rw [hQU_9, hH3_9, sub_self]
    · rw [hQU_gt i hgt, coeff_eq_zero_of_natDegree_lt (p := H ^ 3) (by omega), sub_self]
  have hRHS_hi : ∀ m, 1 < m → (C (single (0 : ℤ) (2 * c')) * X - C (single 0 (2 * c') * s)).coeff m = 0 := by
    intro m hm; rcases m with _ | _ | r <;> [omega; omega; simp]
  have hstep : ∀ (e0' : L1 k) (D' : (L1 k)[X]) (j : ℕ), 2 ≤ j → (∀ i, j < i → D'.coeff i = 0) →
      (4 : (L1 k)[X]) * H * L1jac H D' +
      (3 : (L1 k)[X]) * (C e2 * X ^ 2 + C e1 * X + C e0') * L1jac (C e2 * X ^ 2 + C e1 * X + C e0') H +
      (2 : (L1 k)[X]) * L1jac (C e2 * X ^ 2 + C e1 * X + C e0') D' =
        C (single 0 (2 * c')) * X - C (single 0 (2 * c') * s) →
      single 1 (3 : k) * dY (D'.coeff j) - (j : L1 k) * D'.coeff j = 0 := by
    intro e0' D' j hj hD' hEq
    have hc := congrArg (fun F => F.coeff (j + 5)) hEq
    rw [branchB_top_coeff hj hD', hRHS_hi (j + 5) (by omega)] at hc
    exact L1_cancel_single (m := 1) (a := (4 : k)) (by norm_num) (by simpa using hc)
  have hJ0_eq : (4 : (L1 k)[X]) * H * L1jac H D0 + (3 : (L1 k)[X]) * E * L1jac E H +
      (2 : (L1 k)[X]) * L1jac E D0 = C (single 0 (2 * c')) * X - C (single 0 (2 * c') * s) := by
    rw [← branchB_jac_form H E D0, ← hPU_eq, ← hQU_eq, hjac_U,
      show (2 : (L1 k)[X]) = C (single 0 (2 : k)) by rw [← L1_ofNat_eq_single 2, map_ofNat]]
    simp only [mul_sub, ← mul_assoc, ← C_mul, L1_single_mul_single, zero_add]
  have hd8 : D0.coeff 8 = 0 := L1_euler_eq_zero_of_not_dvd (j := 8) (by decide) (hstep e0 D0 8 (by decide) hD0_gt hJ0_eq)
  have hD0_gt7 : ∀ i, 7 < i → D0.coeff i = 0 := fun i hi => if h8 : i = 8 then h8 ▸ hd8 else hD0_gt i (by omega)
  have hd7 : D0.coeff 7 = 0 := L1_euler_eq_zero_of_not_dvd (j := 7) (by decide) (hstep e0 D0 7 (by decide) hD0_gt7 hJ0_eq)
  have hD0_gt6 : ∀ i, 6 < i → D0.coeff i = 0 := fun i hi => if h7 : i = 7 then h7 ▸ hd7 else hD0_gt7 i (by omega)
  obtain ⟨c6, hc6⟩ := L1_euler_eq_zero_of_mul3 (m := 2) (by simpa using hstep e0 D0 6 (by decide) hD0_gt6 hJ0_eq)
  let D1 : (L1 k)[X] := D0 - C (single 0 c6) * (H ^ 2 + E)
  have hJ1_eq : (4 : (L1 k)[X]) * H * L1jac H D1 + (3 : (L1 k)[X]) * E * L1jac E H +
      (2 : (L1 k)[X]) * L1jac E D1 = C (single 0 (2 * c')) * X - C (single 0 (2 * c') * s) := by
    rw [← branchB_jac_form H E D1,
      show H ^ 3 + C (single 0 ((3 : k) / 2)) * E * H + D1 =
        (H ^ 3 + C (single 0 ((3 : k) / 2)) * E * H + D0) - C (single 0 c6) * (H ^ 2 + E) by dsimp only [D1]; ring,
      L1jac_sub_right, L1jac_mul_right, L1jac_self, mul_zero, L1jac_C_const_right, mul_zero, add_zero, sub_zero, branchB_jac_form]
    exact hJ0_eq
  have hD1_gt5 : ∀ i, 5 < i → D1.coeff i = 0 := fun i hi => by
    dsimp only [D1]; rw [Polynomial.coeff_sub, coeff_C_mul, ← hPU_eq]
    rcases (show i = 6 ∨ 6 < i by omega) with rfl | hgt
    · rw [hc6, hPU_6, L1_single_mul_single, zero_add, mul_one]; norm_num
    · rw [hD0_gt6 i hgt, hPU_gt i hgt, mul_zero, sub_self]
  have hd5 : D1.coeff 5 = 0 := L1_euler_eq_zero_of_not_dvd (j := 5) (by decide) (hstep e0 D1 5 (by decide) hD1_gt5 hJ1_eq)
  have hD1_gt4 : ∀ i, 4 < i → D1.coeff i = 0 := fun i hi => if h5 : i = 5 then h5 ▸ hd5 else hD1_gt5 i (by omega)
  have hd4 : D1.coeff 4 = 0 := L1_euler_eq_zero_of_not_dvd (j := 4) (by decide) (hstep e0 D1 4 (by decide) hD1_gt4 hJ1_eq)
  have hD1_gt3 : ∀ i, 3 < i → D1.coeff i = 0 := fun i hi => if h4 : i = 4 then h4 ▸ hd4 else hD1_gt4 i (by omega)
  obtain ⟨c3, hc3⟩ := L1_euler_eq_zero_of_mul3 (m := 1) (by simpa using hstep e0 D1 3 (by decide) hD1_gt3 hJ1_eq)
  let e0' : L1 k := e0 + single 0 ((2 : k) / 3 * c3)
  let E' : (L1 k)[X] := C e2 * X ^ 2 + C e1 * X + C e0'
  let D2 : (L1 k)[X] := D1 - C (single 0 c3) * H
  have hJ2_eq : (4 : (L1 k)[X]) * H * L1jac H D2 + (3 : (L1 k)[X]) * E' * L1jac E' H +
      (2 : (L1 k)[X]) * L1jac E' D2 = C (single 0 (2 * c')) * X - C (single 0 (2 * c') * s) := by
    rw [← branchB_jac_form H E' D2]
    have hE'_eq : E' = E + C (single 0 ((2 : k) / 3 * c3)) := by simp only [E', E, e0', map_add]; ring
    have hQ_eq : H ^ 3 + C (single 0 ((3 : k) / 2)) * E' * H + D2 =
        H ^ 3 + C (single 0 ((3 : k) / 2)) * E * H + D1 := by
      rw [hE'_eq]; dsimp only [D2]
      have h32 : C (single (0 : ℤ) ((3 : k) / 2)) * C (single 0 ((2 : k) / 3 * c3)) = C (single 0 c3) := by
        rw [← C_mul, L1_single_mul_single, zero_add]; congr 2; ring
      linear_combination H * h32
    rw [hQ_eq, hE'_eq, ← add_assoc, L1jac_add_left, L1jac_C_const_left, add_zero, branchB_jac_form]
    exact hJ1_eq
  have hD2_gt2 : ∀ i, 2 < i → D2.coeff i = 0 := fun i hi => by
    dsimp only [D2]; rw [Polynomial.coeff_sub, coeff_C_mul]
    rcases (show i = 3 ∨ 3 < i by omega) with rfl | hgt
    · rw [hc3, show H.coeff 3 = single 1 1 by simp [H], L1_single_mul_single, zero_add, mul_one]; norm_num
    · rw [hD1_gt3 i hgt, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hH_deg hgt), mul_zero, sub_self]
  have hd2 : D2.coeff 2 = 0 := L1_euler_eq_zero_of_not_dvd (j := 2) (by decide) (hstep e0' D2 2 (by decide) hD2_gt2 hJ2_eq)
  have hD2_form : D2 = C (D2.coeff 1) * X + C (D2.coeff 0) := by
    ext i; rcases i with _ | _ | _ | m <;> simp [hd2, hD2_gt2]
  rw [hD2_form] at hJ2_eq
  exact branchB_solve_deg1 hc' hs_supp hJ2_eq

private def shiftY (u : k) : Polynomial (Polynomial k) →+* Polynomial (Polynomial k) :=
  Polynomial.mapRingHom (Polynomial.eval₂RingHom C (X + C u))

omit [CharZero k] [IsAlgClosed k] in
private theorem shiftY_coeff (u : k) (P : Polynomial (Polynomial k)) (i : ℕ) :
    (shiftY u P).coeff i = (P.coeff i).comp (X + C u) := by simp [shiftY, Polynomial.comp]

omit [CharZero k] [IsAlgClosed k] in
private theorem shiftY_jac9 (u : k) (P Q : Polynomial (Polynomial k)) :
    jac9 (shiftY u P) (shiftY u Q) = shiftY u (jac9 P Q) := by
  have hd : ∀ F : Polynomial (Polynomial k),
      (shiftY u F).derivative = shiftY u F.derivative ∧ dy9 (shiftY u F) = shiftY u (dy9 F) := fun F => by
    constructor
    · exact Polynomial.derivative_map (p := F) (f := Polynomial.eval₂RingHom C (X + C u))
    · apply Polynomial.ext; intro i
      rw [dyCoeff9, shiftY_coeff, shiftY_coeff, dyCoeff9, derivative_comp, derivative_add,
        derivative_X, derivative_C, add_zero, one_mul]
  rw [jac9, (hd P).1, (hd Q).1, (hd P).2, (hd Q).2, jac9, map_sub, map_mul, map_mul]

private theorem branchB_exclude {P' Q' : Plane k} {u v c : k} {f : k[X]}
    (s : StandardPQ P' Q' 2 3 7 21)
    (hcorner1 : AtCorner (rotated P') ((2 * 21 : ℕ) : ℤ) (2 * 7) 1)
    (hQ_cap1 : capped 1 (-1) ((3 * (21 - 7) : ℕ) : ℤ) (rotated Q'))
    (hQ_corner : (rotated Q').coeff ((3 * 21 : ℕ), 3 * 7) ≠ 0)
    (hQ_supp : ∀ e ∈ (rotated Q').coeff.support, e.2 ≤ 3 * 7)
    (hc : c ≠ 0) (hj : jac (rotated P') (rotated Q') = single (0, 0) c)
    (l : LatticePQ 2 3 (start 7 21) (embed P') (embed Q') 6 21 u v f)
    (u_root : k) (hu_ne : u_root ≠ 0) (hu_rm : f.rootMultiplicity u_root = 2) : False := by
  have hrowP_emb : RowAt 7 (-2) (embed P') 14 (C u * f ^ 2) :=
    reweight (r := 7) (t := -2) (e := 14) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.left
  have hrowQ_emb : RowAt 7 (-2) (embed Q') 21 (C v * f ^ 3) :=
    reweight (r := 7) (t := -2) (e := 21) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.right
  obtain ⟨Rp, hRp_eq, hrowP_rot⟩ :=
    rotate_face_general (A := 2) (B := 7) (M := 2) (by decide) (by decide) (by decide) hrowP_emb
  let gF : k[X] := X ^ 2 * Rp.comp (X ^ 2)
  have hmainP : RowAt (-2) 7 (rotated P') 14 gF := hrowP_rot
  have hf_deg : f.natDegree = 21 := l.face.degree
  have hRp_deg : Rp.natDegree = 6 := by
    have h1 := congrArg natDegree hRp_eq
    rw [natDegree_C_mul l.face.scaleP, natDegree_pow, hf_deg, natDegree_comp, natDegree_X_pow] at h1; omega
  have hRp_comp2_ne : Rp.comp (X ^ 2) ≠ 0 := fun h => hmainP.nz (by simp [gF, h])
  have hdgF : gF.natDegree = 2 * 7 := by
    dsimp only [gF]
    rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) hRp_comp2_ne, natDegree_X_pow, natDegree_comp, hRp_deg, natDegree_X_pow]
  obtain ⟨w, hw_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C (u_root ^ 7)) (by
    rw [degree_X_pow_sub_C (by decide)]; decide)
  have hw2 : w ^ 2 = u_root ^ 7 := by
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hw_root; exact sub_eq_zero.mp hw_root
  have hw_ne : w ≠ 0 := fun h => pow_ne_zero 7 hu_ne (by rw [← hw2, h, zero_pow (by decide)])
  have hgF_r0 : gF.IsRoot 0 := by simp [gF, IsRoot]
  have hgF_rw : gF.IsRoot w := by
    have hfu : f.eval u_root = 0 := (rootMultiplicity_pos l.face.root).mp (by omega)
    have hRp_u7 : Rp.eval (u_root ^ 7) = 0 := by
      have h1 := congrArg (Polynomial.eval u_root) hRp_eq
      simp only [eval_mul, eval_C, eval_pow, hfu, zero_pow (by decide : 2 ≠ 0), mul_zero,
        eval_comp, eval_X] at h1
      exact h1.symm
    simp only [gF, IsRoot, eval_mul, eval_pow, eval_X, eval_comp, hw2, hRp_u7, mul_zero]
  have hP_supp : ∀ e ∈ (rotated P').coeff.support, e.2 ≤ 2 * 7 := by
    intro e he; rw [rotated_support] at he; obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp he; exact (s.left w' hw').1
  obtain ⟨β, hcapP1, hcapQ1, hrowP1_raw, _, _, hj1⟩ :=
    advance_to_three (p := 2) (q := 3) (a := 7) (A := 2) (B := 7) (d0 := 14)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hmainP hdgF (by decide) hgF_r0 hgF_rw hw_ne.symm
      (fun m hm _ => (by decide : Nat.Coprime 14 5).dvd_of_dvd_mul_left hm)
      hcorner1 hP_supp hQ_cap1 hQ_corner hQ_supp hc hj
  let F1 := shiftMap 2 β (rotated P')
  let G1 := shiftMap 2 β (rotated Q')
  have hrowP1 : RowAt (-2) 7 F1 14 gF := by simpa [F1] using hrowP1_raw
  have hQrot_cap : capped (-2) 7 21 (rotated Q') := by
    rintro ⟨i, j⟩ he; rw [rotated_support] at he; obtain ⟨e, he', eq⟩ := Finset.mem_image.mp he
    have hu' : includeExp e ∈ (embed Q').coeff.support := by
      rw [support_embed_eq]; exact Finset.mem_image_of_mem _ he'
    have hle := hrowQ_emb.cap _ hu'; simp only [Prod.mk.injEq] at eq; rcases eq with ⟨rfl, rfl⟩
    change (7 : ℤ) * (e 0 : ℤ) + (-2 : ℤ) * (e 1 : ℤ) ≤ 21 at hle
    change (-2 : ℤ) * (e 1 : ℤ) + (7 : ℤ) * (e 0 : ℤ) ≤ 21; omega
  have hG1_cap27 : capped (-2) 7 21 G1 := by
    rintro ⟨i, j⟩ he; obtain ⟨n, hle, hn⟩ := (shiftMap_spec (N := 2) β (rotated Q')).source he
    have h := hQrot_cap _ hn; simp only [wt] at h ⊢; omega
  have hF1_cap13 : capped (-1) 3 6 F1 := by
    rintro ⟨i, j⟩ he; have h27 := hrowP1.cap (i, j) he; simp only [wt] at h27 ⊢
    by_cases hj0 : j = 0
    · subst hj0; by_contra hgt
      have hi7 : i = -7 := by omega
      subst hi7
      have h1 := topRow_coeff (ρ := -2) (σ := 7) (d := ((14 : ℕ) : ℤ)) (by decide) (i := -7) (j := 0) (by decide) F1
      rw [hrowP1.row] at h1
      exact Finsupp.mem_support_iff.mp he (h1.symm.trans (by simp [gF]))
    · omega
  have hf0_ne : f.eval 0 ≠ 0 := by
    have hbot : f.rootMultiplicity 0 = 0 := by simpa [start] using l.bottom
    intro h0; have := (rootMultiplicity_pos l.face.root).mpr h0; omega
  have hF1_02_ne : F1.coeff (0, 2) ≠ 0 := by
    have h1 := topRow_coeff (ρ := -2) (σ := 7) (d := ((14 : ℕ) : ℤ)) (by decide) (i := 0) (j := 2) (by decide) F1
    rw [hrowP1.row] at h1; rw [← h1]
    have hg2 : gF.coeff 2 = u * (f.eval 0) ^ 2 := by
      dsimp only [gF]
      rw [coeff_X_pow_mul, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow (by decide)]
      have hRp0 := congrArg (Polynomial.eval 0) hRp_eq
      simp only [eval_mul, eval_C, eval_pow, eval_comp, eval_X, zero_pow (by decide : 7 ≠ 0)] at hRp0
      exact hRp0.symm
    rw [hg2]; exact mul_ne_zero l.face.scaleP (pow_ne_zero 2 hf0_ne)
  let bP : k[X] := topRow (-1) 3 6 F1
  have hbP_deg : bP.natDegree = 2 := by
    refine le_antisymm ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]; intro j hj; by_contra hne
      obtain ⟨i, hi⟩ := topRow_grid (-1) 3 6 F1 j (mem_support_iff.mpr hne)
      have hsupp : (i, j) ∈ F1.coeff.support := by
        rw [Finsupp.mem_support_iff, ← topRow_coeff (ρ := -1) (σ := 3) (d := 6) (by decide) hi]; exact hne
      have h27 := hrowP1.cap (i, j) hsupp; simp only [wt] at h27; omega
    · apply le_natDegree_of_ne_zero
      rw [show bP = topRow (-1) 3 6 F1 from rfl,
        topRow_coeff (ρ := -1) (σ := 3) (d := 6) (by decide) (i := 0) (j := 2) (by decide) F1]
      exact hF1_02_ne
  have hrowP_13 : RowAt (-1) 3 F1 6 bP := ⟨hF1_cap13, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
  have hG1_cap10 : capped (-1) 3 10 G1 := by
    rintro ⟨i, j⟩ he; have h27 := hG1_cap27 (i, j) he; simp only [wt] at h27 ⊢; omega
  have hG1_cap13 : capped (-1) 3 9 G1 := by
    by_contra hnot; simp only [capped, not_forall, not_le] at hnot
    obtain ⟨⟨i0, j0⟩, he0, hgt⟩ := hnot
    have h10 := hG1_cap10 (i0, j0) he0
    have heq10 : wt (-1) 3 (i0, j0) = 10 := by omega
    have htop10_nz : topRow (-1) 3 ((10 : ℕ) : ℤ) G1 ≠ 0 := by
      intro h0; have hc0 := congrArg (fun p : k[X] => p.coeff j0) h0
      rw [topRow_coeff (ρ := -1) (σ := 3) (d := ((10 : ℕ) : ℤ)) (by decide) (by simpa using heq10) G1,
        Polynomial.coeff_zero] at hc0
      exact Finsupp.mem_support_iff.mp he0 hc0
    have hG10 : RowAt (-1) 3 G1 10 (topRow (-1) 3 ((10 : ℕ) : ℤ) G1) := ⟨hG1_cap10, rfl, htop10_nz⟩
    have hpar := parallel_above (d := 6) (n := 10) (by decide) hrowP_13 hG10 hj1
    have hbal : 6 * (topRow (-1) 3 ((10 : ℕ) : ℤ) G1).natDegree = bP.natDegree * 10 :=
      homogeneous_degree hrowP_13.nz hG10.nz hpar
    rw [hbP_deg] at hbal; omega
  have hG1_03_ne : G1.coeff (0, 3) ≠ 0 := by
    have hrot03 : (rotated Q').coeff (0, 3) ≠ 0 := by
      rw [show ((0 : ℤ), (3 : ℕ)) = (((0 : ℕ) : ℤ), 3) from rfl, rotated_coeff_nat]
      have h1 := topRow_coeff (ρ := 7) (σ := -2) (d := ((21 : ℕ) : ℤ)) (by decide)
        (i := ((3 : ℕ) : ℤ)) (j := 0) (by decide) (embed Q')
      rw [hrowQ_emb.row] at h1; rw [← h1, coeff_zero_eq_eval_zero, eval_mul, eval_C, eval_pow]
      exact mul_ne_zero l.face.scaleQ (pow_ne_zero 3 hf0_ne)
    have hst := (shiftMap_spec (N := 2) β (rotated Q')).stable_at (i := 0) (j := 3) (fun n hn => by
      have h27 := hQrot_cap _ hn; simp only [wt] at h27; omega)
    change (shiftMap 2 β (rotated Q')).coeff (0, 3) ≠ 0; rwa [hst]
  let bQ : k[X] := topRow (-1) 3 9 G1
  have hbQ_deg : bQ.natDegree = 3 := by
    refine le_antisymm ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]; intro j hj; by_contra hne
      obtain ⟨i, hi⟩ := topRow_grid (-1) 3 9 G1 j (mem_support_iff.mpr hne)
      have hsupp : (i, j) ∈ G1.coeff.support := by
        rw [Finsupp.mem_support_iff, ← topRow_coeff (ρ := -1) (σ := 3) (d := 9) (by decide) hi]; exact hne
      have h27 := hG1_cap27 (i, j) hsupp; simp only [wt] at h27; omega
    · apply le_natDegree_of_ne_zero
      rw [show bQ = topRow (-1) 3 9 G1 from rfl,
        topRow_coeff (ρ := -1) (σ := 3) (d := 9) (by decide) (i := 0) (j := 3) (by decide) G1]
      exact hG1_03_ne
  have hcomm := row_commute_pq (p := 2) (q := 3) (ρ := -1) (σ := 3) (d := 3)
    (by decide) (by decide) (by decide) (by decide) hF1_cap13 hG1_cap13 hj1
  obtain ⟨f0, a0, b0, hf0_deg, ha0_ne, hb0_ne, hbP_eq, hbQ_eq⟩ :=
    face_root_pq (by decide : 0 < 2) (by decide : 0 < 3) (by decide) (by decide : 0 < 1) hbP_deg hbQ_deg hcomm
  have hf0_ne : f0 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  obtain ⟨u0, hu0⟩ := IsAlgClosed.exists_root f0 (by rw [degree_eq_natDegree hf0_ne, hf0_deg]; decide)
  have hrm1 : f0.rootMultiplicity u0 = 1 := by
    classical
    have := (rootMultiplicity_pos hf0_ne).mpr hu0
    have hle : f0.rootMultiplicity u0 ≤ f0.natDegree := by
      rw [← count_roots]; exact (Multiset.count_le_card _ _).trans (card_roots' f0)
    omega
  obtain ⟨lc, hlc_ne, hf0_f⟩ := poly_eq_C_mul_pow_of_rootMult hf0_ne hf0_deg hrm1
  have hf0_form : f0 = C lc * (X - C u0) := by simpa using hf0_f
  let aP' : k := a0 * lc ^ 2
  let aQ' : k := b0 * lc ^ 3
  have haP'_ne : aP' ≠ 0 := mul_ne_zero ha0_ne (pow_ne_zero 2 hlc_ne)
  have haQ'_ne : aQ' ≠ 0 := mul_ne_zero hb0_ne (pow_ne_zero 3 hlc_ne)
  have hbP_form : bP = C aP' * (X - C u0) ^ 2 := by rw [hbP_eq, hf0_form, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
  have hbQ_form : bQ = C aQ' * (X - C u0) ^ 3 := by rw [hbQ_eq, hf0_form, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
  obtain ⟨P0, hP0_ins, hP0_coeff⟩ := realizeK 3 F1 hcapP1
  obtain ⟨Q0, hQ0_ins, hQ0_coeff⟩ := realizeK 3 G1 hcapQ1
  have hjac0 : jac9 P0 Q0 = monomial 1 (C (-c)) := realizeK_jac (K := 3) (by decide) hP0_ins hQ0_ins hj1
  let P1 : Polynomial (Polynomial k) := C (C aP'⁻¹) * shiftY u0 P0
  let Q1 : Polynomial (Polynomial k) := C (C aQ'⁻¹) * shiftY u0 Q0
  have hP0_6 : P0.coeff 6 = bP := by
    ext j; rw [hP0_coeff, show bP = topRow (-1) 3 6 F1 from rfl,
      topRow_coeff (ρ := -1) (σ := 3) (d := 6) (by decide) (i := 3 * (j : ℤ) - 6) (j := j) (by simp only [wt]; ring) F1]
    norm_cast
  have hQ0_9 : Q0.coeff 9 = bQ := by
    ext j; rw [hQ0_coeff, show bQ = topRow (-1) 3 9 G1 from rfl,
      topRow_coeff (ρ := -1) (σ := 3) (d := 9) (by decide) (i := 3 * (j : ℤ) - 9) (j := j) (by simp only [wt]; ring) G1]
    norm_cast
  have hP1_6 : P1.coeff 6 = X ^ 2 := by
    simp only [P1, coeff_C_mul, shiftY_coeff, hP0_6, hbP_form, mul_comp, C_comp, pow_comp,
      sub_comp, X_comp, add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ haP'_ne, map_one, one_mul]
  have hQ1_9 : Q1.coeff 9 = X ^ 3 := by
    simp only [Q1, coeff_C_mul, shiftY_coeff, hQ0_9, hbQ_form, mul_comp, C_comp, pow_comp,
      sub_comp, X_comp, add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ haQ'_ne, map_one, one_mul]
  have hP1_gt : ∀ i, 6 < i → P1.coeff i = 0 := fun i hi => by
    have hP0i : P0.coeff i = 0 := by
      ext j; rw [hP0_coeff, Polynomial.coeff_zero]; by_contra hne
      have hcap := hF1_cap13 (3 * (j : ℤ) - i, j) (Finsupp.mem_support_iff.mpr hne); simp only [wt] at hcap; omega
    simp [P1, shiftY_coeff, hP0i]
  have hQ1_gt : ∀ i, 9 < i → Q1.coeff i = 0 := fun i hi => by
    have hQ0i : Q0.coeff i = 0 := by
      ext j; rw [hQ0_coeff, Polynomial.coeff_zero]; by_contra hne
      have hcap := hG1_cap13 (3 * (j : ℤ) - i, j) (Finsupp.mem_support_iff.mpr hne); simp only [wt] at hcap; omega
    simp [Q1, shiftY_coeff, hQ0i]
  have hP1_5_deg : ∀ j, 4 < j → (P1.coeff 5).coeff j = 0 := fun j hj => by
    have hP05_deg : (P0.coeff 5).natDegree ≤ 4 := by
      rw [natDegree_le_iff_coeff_eq_zero]; intro m hm; rw [hP0_coeff]; by_contra hne
      have h27 := hrowP1.cap (3 * (m : ℤ) - 5, m) (Finsupp.mem_support_iff.mpr hne); simp only [wt] at h27; omega
    have hcomp_deg : ((P0.coeff 5).comp (X + C u0)).natDegree ≤ 4 :=
      natDegree_comp_le.trans (by rw [natDegree_X_add_C, mul_one]; exact hP05_deg)
    simp only [P1, coeff_C_mul, shiftY_coeff]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : _ < j), mul_zero]
  have hjac1 : jac9 P1 Q1 = monomial 1 (C (aP'⁻¹ * aQ'⁻¹ * (-c))) := by
    rw [show P1 = C (C aP'⁻¹) * shiftY u0 P0 from rfl, show Q1 = C (C aQ'⁻¹) * shiftY u0 Q0 from rfl,
      jac9_C_mul, shiftY_jac9, hjac0]
    have hsh : shiftY u0 (monomial 1 (C (-c))) = monomial 1 (C (-c)) := by
      apply Polynomial.ext; intro i
      rw [shiftY_coeff, coeff_monomial]
      rcases i with _ | _ | m <;> simp
    rw [hsh, C_mul_monomial, ← C_mul]
  exact branchB_algebra
    (mul_ne_zero (mul_ne_zero (inv_ne_zero haP'_ne) (inv_ne_zero haQ'_ne)) (neg_ne_zero.mpr hc))
    hP1_6 hP1_gt hQ1_9 hQ1_gt hP1_5_deg hjac1

end BranchB

/-- Exclusion of `(2, 3), (7, 21)` (`deg = (56, 84)`). -/
theorem exclude_7_21_23 {P Q : Plane k} (s0 : StandardPQ P Q 2 3 7 21) : False := by
  obtain ⟨P', Q', s, hcorner1, hQ_cap1, hQ_corner, hQ_supp⟩ := s0.diagonal_center
  obtain ⟨c, hc, hj⟩ := rotated_bracket (P := P') (Q := Q') s.jacobian
  obtain ⟨dx, dy, g, u, v, f, l, step, hg_root, _⟩ := s.record
  have hdy_le : dy ≤ 21 := l.bound
  rcases step_7_21 step with ⟨hx, hy, hg⟩ | ⟨hx, hy, hg⟩
  · change 7 - dx = 2 at hx; change 21 - dy = 1 at hy
    have hdx : dx = 5 := by omega
    have hdy : dy = 20 := by omega
    subst hdx; subst hdy; subst hg
    obtain ⟨u_root, hu_ne, hu_rm⟩ := hg_root.resolve_left (by decide)
    exact branchA_exclude s hcorner1 hQ_cap1 hQ_corner hQ_supp hc hj l u_root hu_ne hu_rm
  · change 7 - dx = 1 at hx; change 21 - dy = 0 at hy
    have hdx : dx = 6 := by omega
    have hdy : dy = 21 := by omega
    subst hdx; subst hdy; subst hg
    obtain ⟨u_root, hu_ne, hu_rm⟩ := hg_root.resolve_left (by decide)
    exact branchB_exclude s hcorner1 hQ_cap1 hQ_corner hQ_supp hc hj l u_root hu_ne hu_rm

end BlueWindowClass
