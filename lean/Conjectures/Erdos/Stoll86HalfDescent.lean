import Conjectures.Erdos.Stoll86HalfDescent.Hensel
import Conjectures.Erdos.Stoll86HalfDescent.Compare
import Mathlib.NumberTheory.Padics.PadicVal.Basic

noncomputable section

namespace Conjectures.Erdos.Stoll86HalfDescentAux

open Polynomial IsUltrametricDist Filter Topology
open Conjectures.Erdos.Stoll86HalfDescent.Hensel
open Conjectures.Erdos.Stoll86HalfDescent.Compare
open scoped NNReal Classical

/-! ### Part 1: Witness half construction from upgraded Hensel `(Qt, Rtt)` -/

private lemma norm_eval_le_one (P : Polynomial (Padic 2)) (a : Padic 2)
    (hP : ∀ j, ‖P.coeff j‖ ≤ 1) (ha : ‖a‖ ≤ 1) : ‖P.eval a‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine norm_sum_le_of_forall _ _ 1 (by norm_num) fun j _ => ?_
  rw [norm_mul, norm_pow]
  have h1 : ‖a‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg a) ha
  calc ‖P.coeff j‖ * ‖a‖ ^ j ≤ 1 * 1 := mul_le_mul (hP j) h1 (by positivity) (by norm_num)
    _ = 1 := mul_one 1

private lemma isCoprime_u_v_of_sq_eq {f u v A q : Polynomial (Padic 2)} {b x : Padic 2}
    (hb : b ≠ 0) (hf_sep : IsCoprime f (Polynomial.derivative f))
    (hAv : A + C b * v = u * q)
    (hsq : A ^ 2 - C (b ^ 2) * f = (X - 1) * (X - C x) * u ^ 2) :
    IsCoprime u (C 2 * v) := by
  have huv : IsCoprime u v := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    set d := EuclideanDomain.gcd u v
    have hdu : d ∣ u := EuclideanDomain.gcd_dvd_left u v
    have hdv : d ∣ v := EuclideanDomain.gcd_dvd_right u v
    have hdA : d ∣ A := by
      have h1 : A = u * q - C b * v := by linear_combination hAv
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_left hdu q) (dvd_mul_of_dvd_right hdv _)
    have hd2f : d ^ 2 ∣ f := by
      have h1 : C (b ^ 2) * f = A ^ 2 - (X - 1) * (X - C x) * u ^ 2 := by
        linear_combination -hsq
      have hd2_bf : d ^ 2 ∣ C (b ^ 2) * f := by
        rw [h1]
        exact dvd_sub (pow_dvd_pow_of_dvd hdA 2)
          (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdu 2) _)
      rcases hd2_bf with ⟨r, hr⟩
      refine ⟨C ((b ^ 2)⁻¹) * r, ?_⟩
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      calc f = C ((b ^ 2)⁻¹) * (C (b ^ 2) * f) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb2, map_one, one_mul]
        _ = C ((b ^ 2)⁻¹) * (d ^ 2 * r) := by rw [hr]
        _ = d ^ 2 * (C ((b ^ 2)⁻¹) * r) := by ring
    rcases hd2f with ⟨r, hr⟩
    have hdf : d ∣ f := ⟨d * r, by rw [hr]; ring⟩
    have hdf' : d ∣ Polynomial.derivative f := by
      rw [hr, derivative_mul, derivative_pow]
      refine ⟨2 * Polynomial.derivative d * r + d * Polynomial.derivative r, ?_⟩
      simp only [Nat.cast_ofNat, map_ofNat]
      ring
    rcases hf_sep with ⟨s, t, hst⟩
    have hd1 : d ∣ 1 := by
      rw [← hst]
      exact dvd_add (dvd_mul_of_dvd_right hdf s) (dvd_mul_of_dvd_right hdf' t)
    exact isUnit_of_dvd_one hd1
  have h2u : IsUnit (C (2 : Padic 2)) := by
    have h2 : (2 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 h2)
  rw [mul_comm]
  exact (isCoprime_mul_unit_right_right h2u u v).2 huv

private lemma span_of_inter_coprime {R : Type*} [CommRing R] {S : Type*} [CommRing S]
    (φ : R →+* S) {a b : R} (hc : IsCoprime a b) {z : S}
    (ha : z ∈ Ideal.span ({φ a} : Set S)) (hb : z ∈ Ideal.span ({φ b} : Set S)) :
    z ∈ Ideal.span ({φ (a * b)} : Set S) := by
  rcases Ideal.mem_span_singleton.1 ha with ⟨w₁, hw₁⟩
  rcases Ideal.mem_span_singleton.1 hb with ⟨w₂, hw₂⟩
  rcases hc with ⟨r, s, hrs⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨φ r * w₂ + φ s * w₁, ?_⟩
  have h1 : φ r * φ a + φ s * φ b = 1 := by
    have := congrArg φ hrs
    simpa [map_add, map_mul, map_one] using this
  calc z = (φ r * φ a + φ s * φ b) * z := by rw [h1, one_mul]
    _ = φ r * φ a * z + φ s * φ b * z := by ring
    _ = φ r * φ a * (φ b * w₂) + φ s * φ b * (φ a * w₁) := by rw [← hw₂, ← hw₁]
    _ = φ (a * b) * (φ r * w₂ + φ s * w₁) := by rw [map_mul]; ring

private lemma mem_mul_of_coprime_three {S : Type*} [CommRing S] {I₁ I₂ I₃ : Ideal S}
    (h12 : I₁ ⊔ I₂ = ⊤) (h13 : I₁ ⊔ I₃ = ⊤) (h23 : I₂ ⊔ I₃ = ⊤)
    {z : S} (hz1 : z ∈ I₁) (hz2 : z ∈ I₂) (hz3 : z ∈ I₃) :
    z ∈ I₁ * I₂ * I₃ := by
  have hm12 : z ∈ I₁ * I₂ := by
    have h1 : (1 : S) ∈ I₁ ⊔ I₂ := by rw [h12]; trivial
    rcases Submodule.mem_sup.1 h1 with ⟨a, ha, b, hb, hab⟩
    have heq : z = a * z + z * b := by
      calc z = (a + b) * z := by rw [hab, one_mul]
        _ = a * z + z * b := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul ha hz2) (Ideal.mul_mem_mul hz1 hb)
  have h12_3 : (I₁ * I₂) ⊔ I₃ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : S) ∈ I₁ ⊔ I₃ := by rw [h13]; trivial
    have h2 : (1 : S) ∈ I₂ ⊔ I₃ := by rw [h23]; trivial
    rcases Submodule.mem_sup.1 h1 with ⟨a₁, ha₁, c₁, hc₁, h1eq⟩
    rcases Submodule.mem_sup.1 h2 with ⟨a₂, ha₂, c₂, hc₂, h2eq⟩
    have hx : x = (a₁ * a₂) * x + (a₁ * c₂ + c₁ * a₂ + c₁ * c₂) * x := by
      have : (a₁ + c₁) * (a₂ + c₂) = 1 := by rw [h1eq, h2eq, one_mul]
      linear_combination -x * this
    rw [hx]
    refine Submodule.mem_sup.2 ⟨(a₁ * a₂) * x,
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ha₁ ha₂),
      (a₁ * c₂ + c₁ * a₂ + c₁ * c₂) * x, ?_, rfl⟩
    have hmem : a₁ * c₂ + c₁ * a₂ + c₁ * c₂ ∈ I₃ :=
      Ideal.add_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hc₂) (Ideal.mul_mem_right _ _ hc₁))
        (Ideal.mul_mem_right _ _ hc₁)
    exact Ideal.mul_mem_right _ _ hmem
  have h1 : (1 : S) ∈ (I₁ * I₂) ⊔ I₃ := by rw [h12_3]; trivial
  rcases Submodule.mem_sup.1 h1 with ⟨a, ha, b, hb, hab⟩
  have heq : z = a * z + z * b := by
    calc z = (a + b) * z := by rw [hab, one_mul]
      _ = a * z + z * b := by ring
  rw [heq]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul ha hz3) (Ideal.mul_mem_mul hm12 hb)

private lemma witness_poly_of_QR (g : ℕ) (hg : 1 ≤ g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (x y : Padic 2) (hx_eq : x = 1 + 4 * (ε : Padic 2))
    (hy_eq : 5 * y ^ 2 = 4 * x ^ (2 * g + 1) + 1) (hy_norm : ‖y - 1‖ ≤ (1 : ℝ) / 4)
    (Qt Rtt : Polynomial (Padic 2))
    (hQt_deg : Qt.natDegree = g)
    (hQt_norm : ∀ j, ‖Qt.coeff j‖ ≤ 1) (hRtt_norm : ∀ j, ‖Rtt.coeff j‖ ≤ 1)
    (hQt0_norm : ‖Qt.coeff 0 - 1‖ ≤ (1 : ℝ) / 2)
    (hE_padic : Qt * (C (-5) + X * Rtt) - C 10 * Rtt + X * Rtt ^ 2 + C (ε : Padic 2) * Qt ^ 2 -
      C 20 * (rhsPoly g).map (Int.castRingHom (Padic 2)) = 0) :
    let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
    let u₀ : Polynomial (Padic 2) := C (Qt.coeff g)⁻¹ * Qt.comp (X - 1)
    ∃ (v₀ A q : Polynomial (Padic 2)) (b : Padic 2),
      b ≠ 0 ∧ u₀.Monic ∧ u₀.natDegree = g ∧ v₀.natDegree < u₀.natDegree ∧
      A + C b * v₀ = u₀ * q ∧
      A ^ 2 - C (b ^ 2) * f = (X - 1) * (X - C x) * u₀ ^ 2 ∧
      u₀ ∣ f - v₀ ^ 2 ∧
      A.eval 1 = -5 * b ∧ A.eval x = 5 * b * y ∧
      u₀.eval 1 ≠ 0 ∧ u₀.eval x ≠ 0 := by
  intro f u₀
  let T : Polynomial (Padic 2) := X - 1
  let Q : Polynomial (Padic 2) := Qt.comp T
  let Rt : Polynomial (Padic 2) := Rtt.comp T
  let R : Polynomial (Padic 2) := C (-5) + T * Rt
  let P : Polynomial (Padic 2) := T * Q + C 2 * R
  have hE_comp : T * Q * R + R ^ 2 + C (ε : Padic 2) * T * Q ^ 2 = f := by
    have hmulT := congrArg (fun p : Polynomial (Padic 2) => (X * p).comp T) hE_padic
    simp only [mul_zero, zero_comp] at hmulT
    have hrhs_comp :
        T * ((rhsPoly g).map (Int.castRingHom (Padic 2))).comp T = X ^ (2 * g + 1) - 1 := by
      have hmap_rhs : X * (rhsPoly g).map (Int.castRingHom (Padic 2)) = (1 + X) ^ (2 * g + 1) - 1 := by
        have h := congrArg (Polynomial.map (Int.castRingHom (Padic 2))) (X_mul_rhsPoly g)
        simpa [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_one, Polynomial.map_X] using h
      have hcomp := congrArg (fun p => p.comp T) hmap_rhs
      rw [mul_comp, X_comp, sub_comp, pow_comp, add_comp, one_comp, X_comp] at hcomp
      have h1T : (1 : Polynomial (Padic 2)) + T = X := by dsimp only [T]; ring
      rwa [h1T] at hcomp
    have hlhs :
        X * (Qt * (C (-5) + X * Rtt) - C 10 * Rtt + X * Rtt ^ 2 +
          C (ε : Padic 2) * Qt ^ 2 -
          C 20 * (rhsPoly g).map (Int.castRingHom (Padic 2))) =
        X * Qt * (C (-5) + X * Rtt) + (C (-5) + X * Rtt) ^ 2 +
          C (ε : Padic 2) * X * Qt ^ 2 - C 25 -
          C 20 * (X * (rhsPoly g).map (Int.castRingHom (Padic 2))) := by
      simp only [map_neg, map_ofNat]
      ring
    rw [hlhs] at hmulT
    simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp] at hmulT
    rw [hrhs_comp] at hmulT
    have hf_eq : f = C 25 + C 20 * (X ^ (2 * g + 1) - 1) := by
      dsimp only [f]; simp only [map_ofNat]; ring
    rw [hf_eq]
    change T * Q * R + R ^ 2 + C (ε : Padic 2) * T * Q ^ 2 - C 25 -
      C 20 * (X ^ (2 * g + 1) - 1) = 0 at hmulT
    linear_combination hmulT
  have hP_sq : P ^ 2 - C 4 * f = (X - 1) * (X - C x) * Q ^ 2 := by
    have hTx : X - C x = T - C (4 * (ε : Padic 2)) := by
      dsimp only [T]
      rw [hx_eq, map_add, map_one, map_mul, map_ofNat]
      ring
    rw [hTx, ← hE_comp]
    dsimp only [P]
    simp only [map_mul, map_ofNat]
    ring
  have hT_deg : T.natDegree = 1 := natDegree_X_sub_C 1
  have hT_monic : T.Monic := monic_X_sub_C 1
  have hQ_deg : Q.natDegree = g := by
    dsimp only [Q]
    rw [natDegree_comp, hQt_deg, hT_deg, mul_one]
  have hQ_lc : Q.leadingCoeff = Qt.coeff g := by
    dsimp only [Q]
    rw [leadingCoeff_comp (by rw [hT_deg]; omega), hT_monic.leadingCoeff, one_pow, mul_one,
      leadingCoeff, hQt_deg]
  let c : Padic 2 := Qt.coeff g
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hQ_deg; omega
  have hc_ne : c ≠ 0 := by dsimp only [c]; rw [← hQ_lc]; exact leadingCoeff_ne_zero.2 hQ_ne
  let b : Padic 2 := 2 / c
  have h2_ne : (2 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)
  have hb_ne : b ≠ 0 := div_ne_zero h2_ne hc_ne
  let A : Polynomial (Padic 2) := C c⁻¹ * P
  have hu_eq : u₀ = C c⁻¹ * Q := rfl
  have hu_monic : u₀.Monic := by
    rw [hu_eq]; dsimp only [Monic]
    rw [leadingCoeff_mul, leadingCoeff_C, hQ_lc, inv_mul_cancel₀ hc_ne]
  have hu_deg : u₀.natDegree = g := by
    rw [hu_eq, natDegree_C_mul (inv_ne_zero hc_ne), hQ_deg]
  have hu_ne1 : u₀ ≠ 1 := by
    intro h1; have := congrArg Polynomial.natDegree h1; rw [hu_deg, natDegree_one] at this; omega
  have hA_sq : A ^ 2 - C (b ^ 2) * f = (X - 1) * (X - C x) * u₀ ^ 2 := by
    have hcb : C ((c⁻¹) ^ 2) * C (4 : Padic 2) = C (b ^ 2) := by
      rw [← map_mul]; congr 1; dsimp only [b]; rw [div_eq_mul_inv]; ring
    have hA2 : A ^ 2 = C ((c⁻¹) ^ 2) * P ^ 2 := by
      dsimp only [A]; rw [mul_pow, ← map_pow]
    have hu2 : u₀ ^ 2 = C ((c⁻¹) ^ 2) * Q ^ 2 := by
      rw [hu_eq, mul_pow, ← map_pow]
    rw [hA2, hu2, ← hcb, mul_assoc, ← mul_sub, hP_sq]
    ring
  let v₀ : Polynomial (Padic 2) := (-(C b⁻¹ * A)) %ₘ u₀
  have hv_deg : v₀.natDegree < u₀.natDegree := natDegree_modByMonic_lt _ hu_monic hu_ne1
  let q : Polynomial (Padic 2) := -(C b * ((-(C b⁻¹ * A)) /ₘ u₀))
  have hAv : A + C b * v₀ = u₀ * q := by
    have hdm : v₀ + u₀ * ((-(C b⁻¹ * A)) /ₘ u₀) = -(C b⁻¹ * A) :=
      modByMonic_add_div (-(C b⁻¹ * A)) u₀
    have hmul := congrArg (fun p => C b * p) hdm
    have hbb : C b * C b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb_ne, map_one]
    dsimp only [q]
    linear_combination hmul - A * hbb
  have hu_dvd : u₀ ∣ f - v₀ ^ 2 := by
    have hbf : C (b ^ 2) * (f - v₀ ^ 2) =
        u₀ * (q * (A - C b * v₀) - (X - 1) * (X - C x) * u₀) := by
      have h1 : A ^ 2 - C (b ^ 2) * v₀ ^ 2 = (A + C b * v₀) * (A - C b * v₀) := by
        rw [map_pow]; ring
      have h2 : C (b ^ 2) * f = A ^ 2 - (X - 1) * (X - C x) * u₀ ^ 2 := by
        linear_combination -hA_sq
      linear_combination h2 + h1 + (A - C b * v₀) * hAv
    refine ⟨C ((b ^ 2)⁻¹) * (q * (A - C b * v₀) - (X - 1) * (X - C x) * u₀), ?_⟩
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb_ne
    calc f - v₀ ^ 2 = C ((b ^ 2)⁻¹) * (C (b ^ 2) * (f - v₀ ^ 2)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb2, map_one, one_mul]
      _ = C ((b ^ 2)⁻¹) * (u₀ * (q * (A - C b * v₀) - (X - 1) * (X - C x) * u₀)) := by rw [hbf]
      _ = u₀ * (C ((b ^ 2)⁻¹) * (q * (A - C b * v₀) - (X - 1) * (X - C x) * u₀)) := by ring
  have hQ_eval1_norm : ‖Q.eval 1‖ = 1 := by
    have hQ1 : Q.eval 1 = Qt.coeff 0 := by
      dsimp only [Q, T]
      rw [eval_comp, eval_sub, eval_X, eval_one, sub_self, coeff_zero_eq_eval_zero]
    rw [hQ1, show Qt.coeff 0 = (Qt.coeff 0 - 1) + 1 by ring,
      norm_add_eq_max_of_norm_ne_norm]
    · rw [norm_one]; exact max_eq_right (hQt0_norm.trans (by norm_num))
    · rw [norm_one]; exact ne_of_lt (lt_of_le_of_lt hQt0_norm (by norm_num))
  have hQ_evalx_norm : ‖Q.eval x‖ = 1 := by
    have h4ε : ‖(4 * (ε : Padic 2))‖ = (1 : ℝ) / 4 := by
      rw [norm_mul, norm_four_padic]
      rcases hε with h1 | h1 <;> simp [h1]
    have hQx_sub : ‖Q.eval x - Qt.coeff 0‖ ≤ (1 : ℝ) / 4 := by
      have hQx : Q.eval x = Qt.eval (4 * (ε : Padic 2)) := by
        dsimp only [Q, T]
        rw [eval_comp, eval_sub, eval_X, eval_one, hx_eq, add_sub_cancel_left]
      rw [hQx]
      have hdvd : (X : Polynomial (Padic 2)) ∣ (Qt - C (Qt.coeff 0)) := by
        rw [show (X : Polynomial (Padic 2)) = X - C 0 by simp, dvd_iff_isRoot, IsRoot.def,
          eval_sub, eval_C, coeff_zero_eq_eval_zero, sub_self]
      rcases hdvd with ⟨S, hS⟩
      have hS_norm : ∀ j, ‖S.coeff j‖ ≤ 1 := by
        intro j
        have hc := congrArg (fun p : Polynomial (Padic 2) => p.coeff (j + 1)) hS
        simp only [coeff_sub, coeff_C_succ, sub_zero, coeff_X_mul] at hc
        rw [← hc]
        exact hQt_norm (j + 1)
      have hev := congrArg (Polynomial.eval (4 * (ε : Padic 2))) hS
      simp only [eval_sub, eval_C, eval_mul, eval_X] at hev
      rw [hev, norm_mul, h4ε]
      have hSev : ‖S.eval (4 * (ε : Padic 2))‖ ≤ 1 :=
        norm_eval_le_one S _ hS_norm (by rw [h4ε]; norm_num)
      linarith
    have hQ0 : ‖Qt.coeff 0‖ = 1 := by
      rw [show Qt.coeff 0 = (Qt.coeff 0 - 1) + 1 by ring, norm_add_eq_max_of_norm_ne_norm]
      · rw [norm_one]; exact max_eq_right (hQt0_norm.trans (by norm_num))
      · rw [norm_one]; exact ne_of_lt (lt_of_le_of_lt hQt0_norm (by norm_num))
    rw [show Q.eval x = (Q.eval x - Qt.coeff 0) + Qt.coeff 0 by ring,
      norm_add_eq_max_of_norm_ne_norm]
    · rw [hQ0]; exact max_eq_right (hQx_sub.trans (by norm_num))
    · rw [hQ0]; exact ne_of_lt (lt_of_le_of_lt hQx_sub (by norm_num))
  have hA_eval1 : A.eval 1 = -5 * b := by
    dsimp only [A, P, R, T, b]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_one, sub_self, zero_mul, zero_add]
    rw [div_eq_mul_inv]
    ring
  have hA_evalx : A.eval x = 5 * b * y := by
    have hsqx := congrArg (Polynomial.eval x) hA_sq
    simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X, sub_self, mul_zero, zero_mul,
      sub_eq_zero] at hsqx
    have hfx : f.eval x = 25 * y ^ 2 := by
      have hf' : f = C 5 * (C 4 * X ^ (2 * g + 1) + 1) := by
        dsimp only [f]; simp only [map_ofNat]
      rw [hf']
      simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
      linear_combination -5 * hy_eq
    rw [hfx] at hsqx
    have hpm : A.eval x = 5 * b * y ∨ A.eval x = -(5 * b * y) := by
      have h0 : (A.eval x - 5 * b * y) * (A.eval x + 5 * b * y) = 0 := by linear_combination hsqx
      rcases mul_eq_zero.1 h0 with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    rcases hpm with hpos | hneg
    · exact hpos
    · exfalso
      have hAx_expr : A.eval x = b * (R.eval x + 2 * (ε : Padic 2) * Q.eval x) := by
        dsimp only [A, P, T, b]
        simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_one]
        rw [hx_eq, div_eq_mul_inv]
        ring
      have hrel : 2 * (ε : Padic 2) * Q.eval x = (-5 * (y - 1)) - (R.eval x + 5) := by
        have hb_eq : b * (R.eval x + 2 * (ε : Padic 2) * Q.eval x) = b * (-5 * y) := by
          rw [← hAx_expr, hneg]; ring
        have := mul_left_cancel₀ hb_ne hb_eq
        linear_combination this
      have hR_sub : ‖R.eval x + 5‖ ≤ (1 : ℝ) / 4 := by
        have hRx : R.eval x + 5 = 4 * (ε : Padic 2) * Rtt.eval (4 * (ε : Padic 2)) := by
          dsimp only [R, Rt, T]
          simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_one, eval_comp]
          rw [hx_eq, add_sub_cancel_left]
          ring
        rw [hRx, norm_mul]
        have h4ε : ‖(4 * (ε : Padic 2))‖ = (1 : ℝ) / 4 := by
          rw [norm_mul, norm_four_padic]
          rcases hε with h1 | h1 <;> simp [h1]
        rw [h4ε]
        have hRtt_ev : ‖Rtt.eval (4 * (ε : Padic 2))‖ ≤ 1 :=
          norm_eval_le_one Rtt _ hRtt_norm (by rw [h4ε]; norm_num)
        linarith
      have h5y : ‖-5 * (y - 1)‖ ≤ (1 : ℝ) / 4 := by
        rw [norm_mul, norm_neg, norm_five_padic, one_mul]
        exact hy_norm
      have hrhs_le : ‖(-5 * (y - 1)) - (R.eval x + 5)‖ ≤ (1 : ℝ) / 4 := by
        rw [sub_eq_add_neg]
        exact (norm_add_le_max _ _).trans (max_le h5y (by rw [norm_neg]; exact hR_sub))
      have hlhs_eq : ‖2 * (ε : Padic 2) * Q.eval x‖ = (1 : ℝ) / 2 := by
        rw [norm_mul, norm_mul, norm_two_padic, hQ_evalx_norm, mul_one]
        rcases hε with h1 | h1 <;> simp [h1]
      rw [hrel] at hlhs_eq
      linarith
  have hu_eval1 : u₀.eval 1 ≠ 0 := by
    rw [hu_eq, eval_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero hc_ne) (norm_pos_iff.mp (by rw [hQ_eval1_norm]; norm_num))
  have hu_evalx : u₀.eval x ≠ 0 := by
    rw [hu_eq, eval_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero hc_ne) (norm_pos_iff.mp (by rw [hQ_evalx_norm]; norm_num))
  exact ⟨v₀, A, q, b, hb_ne, hu_monic, hu_deg, hv_deg, hAv, hA_sq, hu_dvd,
    hA_eval1, hA_evalx, hu_eval1, hu_evalx⟩

private lemma witness_ideal_of_QR (g : ℕ) (x y b : Padic 2)
    (u v A q : Polynomial (Padic 2))
    (hx_ne1 : x ≠ 1) (hy_eq : 5 * y ^ 2 = 4 * x ^ (2 * g + 1) + 1)
    (hb_ne : b ≠ 0) (hu_monic : u.Monic)
    (hAv : A + C b * v = u * q)
    (hA_sq : A ^ 2 - C (b ^ 2) * (5 * (4 * X ^ (2 * g + 1) + 1)) = (X - 1) * (X - C x) * u ^ 2)
    (hu_dvd : u ∣ 5 * (4 * X ^ (2 * g + 1) + 1) - v ^ 2)
    (hA_eval1 : A.eval 1 = -5 * b) (hA_evalx : A.eval x = 5 * b * y)
    (hu_eval1 : u.eval 1 ≠ 0) (hu_evalx : u.eval x ≠ 0) :
    let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
    let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
    let I := fun (u₀ v₀ : Polynomial (Padic 2)) =>
      Ideal.span ({AdjoinRoot.of F u₀, AdjoinRoot.root F - AdjoinRoot.of F v₀} : Set (AdjoinRoot F))
    ∃ α : AdjoinRoot F,
      (I u v) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5) = Ideal.span {α} ∧
      α * conjF f α = AdjoinRoot.of F ((X - 1) * (X - C x) * u ^ 2) ∧
      ∀ z ∈ I (X - C x) (C (-5 * y)) * I (X - 1) (C 5),
        conjF f α * z ∈ Ideal.span ({AdjoinRoot.of F ((X - 1) * (X - C x))} : Set (AdjoinRoot F)) := by
  intro f F I
  have hcop_uv : IsCoprime u (C 2 * v) :=
    isCoprime_u_v_of_sq_eq hb_ne (isCoprime_f_deriv g) hAv hA_sq
  have hcop_u2_2v : IsCoprime (u ^ 2) (C 2 * v) := hcop_uv.pow_left
  have hcop_u_1 : IsCoprime u (X - 1) := by
    simpa [map_one] using isCoprime_linear_of_eval_ne hu_eval1
  have hcop_u_x : IsCoprime u (X - C x) := isCoprime_linear_of_eval_ne hu_evalx
  have hcop_x_1 : IsCoprime (X - C x) (X - 1) := by
    have hev : (X - C x).eval 1 ≠ 0 := by
      simp only [eval_sub, eval_X, eval_C]
      intro h0; exact hx_ne1 (by linear_combination -h0)
    simpa [map_one] using isCoprime_linear_of_eval_ne hev
  let ofF := AdjoinRoot.of F
  let Y := AdjoinRoot.root F
  have hY2 : Y ^ 2 = ofF f := root_sq_eq f
  let α : AdjoinRoot F := ofF A + ofF (C b) * Y
  let αbar : AdjoinRoot F := ofF A - ofF (C b) * Y
  have hconj_α : conjF f α = αbar := by
    dsimp only [α, αbar]
    rw [(conjF f).map_add, (conjF f).map_mul, conjF_of, conjF_of, conjF_root]; ring
  let D : Polynomial (Padic 2) := (X - 1) * (X - C x) * u ^ 2
  have hD_ne : D ≠ 0 := by
    have h1 : X - (1 : Polynomial (Padic 2)) ≠ 0 := by
      simpa [map_one] using X_sub_C_ne_zero (1 : Padic 2)
    exact mul_ne_zero (mul_ne_zero h1 (X_sub_C_ne_zero x)) (pow_ne_zero 2 hu_monic.ne_zero)
  have hα_prod : α * αbar = ofF D := by
    calc α * αbar = (ofF A) ^ 2 - (ofF (C b)) ^ 2 * Y ^ 2 := by dsimp only [α, αbar]; ring
      _ = ofF (A ^ 2 - C (b ^ 2) * f) := by
          rw [hY2, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_sub]
      _ = ofF D := by rw [hA_sq]
  let J₁ : Ideal (AdjoinRoot F) := (I u v) ^ 2
  let J₂ : Ideal (AdjoinRoot F) := I (X - C x) (C (-5 * y))
  let J₃ : Ideal (AdjoinRoot F) := I (X - 1) (C 5)
  have hsup_cop : ∀ {p₁ p₂ : Polynomial (Padic 2)} {K₁ K₂ : Ideal (AdjoinRoot F)},
      IsCoprime p₁ p₂ → ofF p₁ ∈ K₁ → ofF p₂ ∈ K₂ → K₁ ⊔ K₂ = ⊤ := by
    intro p₁ p₂ K₁ K₂ hcop hp₁ hp₂
    rcases hcop with ⟨r, s, hrs⟩
    rw [eq_top_iff]
    intro z _
    have h1 : ofF r * ofF p₁ + ofF s * ofF p₂ = 1 := by
      have := congrArg ofF hrs
      simpa [map_add, map_mul, map_one] using this
    rw [show z = (ofF r * ofF p₁) * z + (ofF s * ofF p₂) * z by
      rw [← add_mul, h1, one_mul]]
    exact Submodule.mem_sup.2 ⟨(ofF r * ofF p₁) * z,
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hp₁),
      (ofF s * ofF p₂) * z,
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hp₂), rfl⟩
  have hu_mem : ofF u ∈ I u v := Ideal.subset_span (Set.mem_insert _ _)
  have hYv_mem : Y - ofF v ∈ I u v := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hu2_mem : ofF (u ^ 2) ∈ J₁ := by
    change ofF (u ^ 2) ∈ (I u v) ^ 2
    rw [map_pow, pow_two, pow_two]
    exact Ideal.mul_mem_mul hu_mem hu_mem
  have hXx_mem : ofF (X - C x) ∈ J₂ := Ideal.subset_span (Set.mem_insert _ _)
  have hYx_mem : Y - ofF (C (-5 * y)) ∈ J₂ :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hX1_mem : ofF (X - 1) ∈ J₃ := Ideal.subset_span (Set.mem_insert _ _)
  have hY1_mem : Y - ofF (C 5) ∈ J₃ :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hA1_dvd : (X - 1) ∣ (A + C (5 * b)) := by
    have hroot : (A + C (5 * b)).IsRoot 1 := by
      rw [IsRoot.def, eval_add, eval_C, hA_eval1]; ring
    simpa [map_one] using dvd_iff_isRoot.2 hroot
  have hAx_dvd : (X - C x) ∣ (A - C (5 * b * y)) := by
    have hroot : (A - C (5 * b * y)).IsRoot x := by
      rw [IsRoot.def, eval_sub, eval_C, hA_evalx]; ring
    exact dvd_iff_isRoot.2 hroot
  have hα_J₃ : α ∈ J₃ := by
    rcases hA1_dvd with ⟨w₃, hw₃⟩
    have heq : α = ofF (X - 1) * ofF w₃ + ofF (C b) * (Y - ofF (C 5)) := by
      have hA : A = (X - 1) * w₃ - C (5 * b) := by linear_combination hw₃
      dsimp only [α]
      rw [hA, map_sub, map_mul]
      have h5b : ofF (C (5 * b)) = ofF (C b) * ofF (C 5) := by
        rw [← map_mul, ← map_mul, mul_comm]
      rw [h5b]; ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hX1_mem) (Ideal.mul_mem_left _ _ hY1_mem)
  have hα_J₂ : α ∈ J₂ := by
    rcases hAx_dvd with ⟨w₂, hw₂⟩
    have heq : α = ofF (X - C x) * ofF w₂ + ofF (C b) * (Y - ofF (C (-5 * y))) := by
      have hA : A = (X - C x) * w₂ + C (5 * b * y) := by linear_combination hw₂
      dsimp only [α]
      rw [hA, map_add, map_mul]
      have h5by : ofF (C (5 * b * y)) = -(ofF (C b) * ofF (C (-5 * y))) := by
        rw [← map_mul, ← map_mul, ← map_neg, ← map_neg]; congr 2; ring
      rw [h5by]; ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hXx_mem) (Ideal.mul_mem_left _ _ hYx_mem)
  let Cpoly : Polynomial (Padic 2) := q ^ 2 - (X - 1) * (X - C x)
  have hbf_Cpoly : C (b ^ 2) * f = u ^ 2 * Cpoly - C (2 * b) * v * u * q + C (b ^ 2) * v ^ 2 := by
    have h1 : A = u * q - C b * v := by linear_combination hAv
    have h2 : C (b ^ 2) * f = A ^ 2 - (X - 1) * (X - C x) * u ^ 2 := by
      linear_combination -hA_sq
    rw [h2, h1]
    dsimp only [Cpoly]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have hα_J₁ : α ∈ J₁ := by
    rcases hcop_u2_2v with ⟨s, t, hst⟩
    have h1 : ofF s * ofF (u ^ 2) + ofF t * ofF (C 2 * v) = 1 := by
      have := congrArg ofF hst
      simpa [map_add, map_mul, map_one] using this
    have h2vα : ofF (C 2 * v) * α =
        ofF (C b⁻¹ * Cpoly) * ofF (u ^ 2) - ofF (C b) * (Y - ofF v) ^ 2 := by
      have hpoly : C 2 * v * A = C b⁻¹ * Cpoly * u ^ 2 - C b * f - C b * v ^ 2 := by
        have hCb_ne : C b ≠ 0 := C_ne_zero.2 hb_ne
        apply mul_left_cancel₀ hCb_ne
        have hbb : C b * C b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb_ne, map_one]
        have hsqb : C b * C b = C (b ^ 2) := by rw [← map_mul, sq]
        have h1' : C b * (C b⁻¹ * Cpoly * u ^ 2 - C b * f - C b * v ^ 2) =
            u ^ 2 * Cpoly - C (b ^ 2) * f - C (b ^ 2) * v ^ 2 := by
          linear_combination Cpoly * u ^ 2 * hbb - f * hsqb - v ^ 2 * hsqb
        rw [h1', hbf_Cpoly]
        have hA_eq : A = u * q - C b * v := by linear_combination hAv
        rw [hA_eq]
        simp only [map_mul, map_pow, map_ofNat]
        ring
      have hLHS : ofF (C 2 * v) * α = ofF (C 2 * v * A) + ofF (C 2 * v * C b) * Y := by
        calc ofF (C 2 * v) * (ofF A + ofF (C b) * Y)
            = ofF (C 2 * v) * ofF A + (ofF (C 2 * v) * ofF (C b)) * Y := by ring
          _ = ofF (C 2 * v * A) + ofF (C 2 * v * C b) * Y := by rw [← map_mul, ← map_mul]
      have hYsq : (Y - ofF v) ^ 2 = ofF f - ofF (C 2 * v) * Y + ofF (v ^ 2) := by
        have h2 : ofF (C 2 * v) = 2 * ofF v := by rw [map_mul]; simp only [map_ofNat]
        rw [h2, map_pow]
        linear_combination hY2
      have hRHS : ofF (C b⁻¹ * Cpoly) * ofF (u ^ 2) - ofF (C b) * (Y - ofF v) ^ 2 =
          ofF (C b⁻¹ * Cpoly * u ^ 2 - C b * f - C b * v ^ 2) + ofF (C 2 * v * C b) * Y := by
        rw [hYsq, ← map_mul]
        simp only [map_sub, map_mul]
        ring
      rw [hLHS, hRHS, hpoly]
    have hmem2v : ofF (C 2 * v) * α ∈ J₁ := by
      rw [h2vα]
      have hsqY : (Y - ofF v) ^ 2 ∈ J₁ := by
        change (Y - ofF v) ^ 2 ∈ (I u v) ^ 2
        rw [pow_two, pow_two]
        exact Ideal.mul_mem_mul hYv_mem hYv_mem
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hu2_mem) (Ideal.mul_mem_left _ _ hsqY)
    rw [show α = ofF s * (ofF (u ^ 2) * α) + ofF t * (ofF (C 2 * v) * α) by
      calc α = (ofF s * ofF (u ^ 2) + ofF t * ofF (C 2 * v)) * α := by rw [h1, one_mul]
        _ = ofF s * (ofF (u ^ 2) * α) + ofF t * (ofF (C 2 * v) * α) := by ring]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hu2_mem))
      (Ideal.mul_mem_left _ _ hmem2v)
  have hα_in_J : α ∈ J₁ * J₂ * J₃ :=
    mem_mul_of_coprime_three
      (hsup_cop hcop_u_x.pow_left hu2_mem hXx_mem)
      (hsup_cop hcop_u_1.pow_left hu2_mem hX1_mem)
      (hsup_cop hcop_x_1 hXx_mem hX1_mem)
      hα_J₁ hα_J₂ hα_J₃
  have hbar_J₃ : ∀ w ∈ J₃, αbar * w ∈ Ideal.span ({ofF (X - 1)} : Set (AdjoinRoot F)) := by
    intro w hw
    have hle : J₃ ≤ Submodule.comap (LinearMap.mulLeft (AdjoinRoot F) αbar)
        (Ideal.span ({ofF (X - 1)} : Set (AdjoinRoot F))) := by
      rw [Ideal.span_le]
      intro z hz
      rcases Set.mem_insert_iff.1 hz with rfl | hz'
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rcases Set.mem_singleton_iff.1 hz' with rfl
        show αbar * (Y - ofF (C 5)) ∈ Ideal.span ({ofF (X - 1)} : Set (AdjoinRoot F))
        have hmul : αbar * (Y - ofF (C 5)) =
            ofF (A + C (5 * b)) * Y - ofF (C 5 * A + C b * f) := by
          dsimp only [αbar]
          rw [map_add (f := ofF), map_add (f := ofF), map_mul (f := ofF), map_mul (f := ofF),
            map_mul (f := C), map_mul (f := ofF)]
          linear_combination -ofF (C b) * hY2
        have hdvd2 : (X - 1) ∣ (C 5 * A + C b * f) := by
          have hf1 : f.eval 1 = 25 := by dsimp only [f]; norm_num
          have hroot : (C 5 * A + C b * f).IsRoot 1 := by
            rw [IsRoot.def, eval_add, eval_mul, eval_C, eval_mul, eval_C, hA_eval1, hf1]; ring
          simpa [map_one] using dvd_iff_isRoot.2 hroot
        rcases hA1_dvd with ⟨w₁, hw₁⟩
        rcases hdvd2 with ⟨w₂, hw₂⟩
        rw [hmul, hw₁, hw₂, map_mul, map_mul]
        exact Ideal.sub_mem _
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
    exact hle hw
  have hbar_J₂ : ∀ w ∈ J₂, αbar * w ∈ Ideal.span ({ofF (X - C x)} : Set (AdjoinRoot F)) := by
    intro w hw
    have hle : J₂ ≤ Submodule.comap (LinearMap.mulLeft (AdjoinRoot F) αbar)
        (Ideal.span ({ofF (X - C x)} : Set (AdjoinRoot F))) := by
      rw [Ideal.span_le]
      intro z hz
      rcases Set.mem_insert_iff.1 hz with rfl | hz'
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rcases Set.mem_singleton_iff.1 hz' with rfl
        show αbar * (Y - ofF (C (-5 * y))) ∈ Ideal.span ({ofF (X - C x)} : Set (AdjoinRoot F))
        have hmul : αbar * (Y - ofF (C (-5 * y))) =
            ofF (A - C (5 * b * y)) * Y + ofF (C (5 * y) * A - C b * f) := by
          dsimp only [αbar]
          have h1 : ofF (C (5 * b * y)) = -(ofF (C b) * ofF (C (-5 * y))) := by
            rw [← map_mul, ← map_mul, ← map_neg, ← map_neg]; congr 2; ring
          have h2 : ofF (C (5 * y)) = -ofF (C (-5 * y)) := by
            rw [← map_neg, ← map_neg]; congr 2; ring
          rw [map_sub (f := ofF), map_sub (f := ofF), map_mul (f := ofF), map_mul (f := ofF), h1, h2]
          linear_combination -ofF (C b) * hY2
        have hdvd2 : (X - C x) ∣ (C (5 * y) * A - C b * f) := by
          have hfx : f.eval x = 25 * y ^ 2 := by
            have hf' : f = C 5 * (C 4 * X ^ (2 * g + 1) + 1) := by
              dsimp only [f]; simp only [map_ofNat]
            rw [hf']
            simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
            linear_combination -5 * hy_eq
          have hroot : (C (5 * y) * A - C b * f).IsRoot x := by
            rw [IsRoot.def, eval_sub, eval_mul, eval_C, eval_mul, eval_C, hA_evalx, hfx]; ring
          exact dvd_iff_isRoot.2 hroot
        rcases hAx_dvd with ⟨w₁, hw₁⟩
        rcases hdvd2 with ⟨w₂, hw₂⟩
        rw [hmul, hw₁, hw₂, map_mul, map_mul]
        exact Ideal.add_mem _
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
    exact hle hw
  have hbar_J₁ : ∀ w ∈ J₁, αbar * w ∈ Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F)) := by
    have hbar_uYv : αbar * (ofF u * (Y - ofF v)) ∈ Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F)) := by
      have hmul : αbar * (Y - ofF v) = ofF (A + C b * v) * Y - ofF (v * A + C b * f) := by
        dsimp only [αbar]
        simp only [map_add, map_mul]
        linear_combination -ofF (C b) * hY2
      rcases hu_dvd with ⟨r, hr⟩
      have hdvd2 : u ∣ (v * A + C b * f) := by
        refine ⟨v * q + C b * r, ?_⟩
        have h1 : A = u * q - C b * v := by linear_combination hAv
        have h2 : f = v ^ 2 + u * r := by linear_combination hr
        rw [h1, h2]; ring
      rcases hdvd2 with ⟨w₂, hw₂⟩
      have heq : αbar * (ofF u * (Y - ofF v)) = ofF (u ^ 2) * (ofF q * Y - ofF w₂) := by
        calc αbar * (ofF u * (Y - ofF v)) = ofF u * (αbar * (Y - ofF v)) := by ring
          _ = ofF u * (ofF (u * q) * Y - ofF (u * w₂)) := by rw [hmul, hAv, hw₂]
          _ = ofF (u ^ 2) * (ofF q * Y - ofF w₂) := by
              rw [map_pow, map_mul, map_mul]; ring
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hbar_Yv2 : αbar * ((Y - ofF v) * (Y - ofF v)) ∈ Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F)) := by
      have hmul : αbar * ((Y - ofF v) * (Y - ofF v)) =
          ofF (A * (f + v ^ 2) + C (2 * b) * v * f) -
          ofF (C 2 * v * A + C b * (f + v ^ 2)) * Y := by
        have hstep : αbar * ((Y - ofF v) * (Y - ofF v)) =
            (ofF A * (ofF f + ofF v ^ 2) + 2 * ofF (C b) * ofF v * ofF f) -
            (2 * ofF v * ofF A + ofF (C b) * (ofF f + ofF v ^ 2)) * Y := by
          dsimp only [αbar]
          linear_combination (ofF A + 2 * ofF (C b) * ofF v - ofF (C b) * Y) * hY2
        have h2b : 2 * ofF (C b) = ofF (C (2 * b)) := by
          rw [map_mul, map_ofNat, map_mul, map_ofNat]
        have h2 : (2 : AdjoinRoot F) = ofF (C 2) := by
          rw [map_ofNat, map_ofNat]
        rw [hstep, h2b]
        have hL : ofF A * (ofF f + ofF v ^ 2) + ofF (C (2 * b)) * ofF v * ofF f =
            ofF (A * (f + v ^ 2) + C (2 * b) * v * f) := by
          rw [← map_pow, ← map_add, ← map_mul, ← map_mul, ← map_mul, ← map_add]
        have hR : 2 * ofF v * ofF A + ofF (C b) * (ofF f + ofF v ^ 2) =
            ofF (C 2 * v * A + C b * (f + v ^ 2)) := by
          rw [h2, ← map_pow, ← map_add, ← map_mul, ← map_mul, ← map_mul, ← map_add]
        rw [hL, hR]
      have hdvd1 : u ^ 2 ∣ (C 2 * v * A + C b * (f + v ^ 2)) := by
        refine ⟨C b⁻¹ * Cpoly, ?_⟩
        have hCb_ne : C b ≠ 0 := C_ne_zero.2 hb_ne
        apply mul_left_cancel₀ hCb_ne
        have hbb : C b * C b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb_ne, map_one]
        have hA_eq : A = u * q - C b * v := by linear_combination hAv
        calc C b * (C 2 * v * A + C b * (f + v ^ 2))
            = C (2 * b) * v * (u * q - C b * v) + C (b ^ 2) * f + C (b ^ 2) * v ^ 2 := by
              rw [hA_eq]; simp only [map_mul, map_pow, map_ofNat]; ring
          _ = u ^ 2 * Cpoly := by rw [hbf_Cpoly]; simp only [map_mul, map_pow, map_ofNat]; ring
          _ = C b * (u ^ 2 * (C b⁻¹ * Cpoly)) := by linear_combination -(u ^ 2 * Cpoly) * hbb
      have hdvd2 : u ^ 2 ∣ (A * (f + v ^ 2) + C (2 * b) * v * f) := by
        refine ⟨C ((b ^ 2)⁻¹) * (u * q * Cpoly - C (2 * b) * v * q ^ 2 + C b * v * Cpoly), ?_⟩
        have hCb2_ne : C (b ^ 2) ≠ 0 := C_ne_zero.2 (pow_ne_zero 2 hb_ne)
        apply mul_left_cancel₀ hCb2_ne
        have hbb2 : C (b ^ 2) * C ((b ^ 2)⁻¹) = 1 := by
          rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hb_ne), map_one]
        have hA_eq : A = u * q - C b * v := by linear_combination hAv
        calc C (b ^ 2) * (A * (f + v ^ 2) + C (2 * b) * v * f)
            = (u * q - C b * v) * (C (b ^ 2) * f + C (b ^ 2) * v ^ 2) +
                C (2 * b) * v * (C (b ^ 2) * f) := by rw [hA_eq]; ring
          _ = u ^ 2 * (u * q * Cpoly - C (2 * b) * v * q ^ 2 + C b * v * Cpoly) := by
              rw [hbf_Cpoly]; simp only [map_mul, map_pow, map_ofNat]; ring
          _ = C (b ^ 2) * (u ^ 2 * (C ((b ^ 2)⁻¹) *
                (u * q * Cpoly - C (2 * b) * v * q ^ 2 + C b * v * Cpoly))) := by
              linear_combination -(u ^ 2 * (u * q * Cpoly - C (2 * b) * v * q ^ 2 + C b * v * Cpoly)) * hbb2
      rcases hdvd1 with ⟨w₁, hw₁⟩
      rcases hdvd2 with ⟨w₂, hw₂⟩
      rw [hmul, hw₁, hw₂, map_mul, map_mul]
      exact Ideal.sub_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
    have hmul_span : J₁ = Ideal.span ({ofF u * ofF u, ofF u * (Y - ofF v),
        (Y - ofF v) * ofF u, (Y - ofF v) * (Y - ofF v)} : Set (AdjoinRoot F)) := by
      dsimp only [J₁, I]
      rw [sq, Ideal.span_mul_span]
      congr 1
      ext z
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, ha, b', hb', rfl⟩
        rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨ofF u, Or.inl rfl, ofF u, Or.inl rfl, rfl⟩
        · exact ⟨ofF u, Or.inl rfl, Y - ofF v, Or.inr rfl, rfl⟩
        · exact ⟨Y - ofF v, Or.inr rfl, ofF u, Or.inl rfl, rfl⟩
        · exact ⟨Y - ofF v, Or.inr rfl, Y - ofF v, Or.inr rfl, rfl⟩
    intro w hw
    have hle : J₁ ≤ Submodule.comap (LinearMap.mulLeft (AdjoinRoot F) αbar)
        (Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F))) := by
      rw [hmul_span, Ideal.span_le]
      intro z hz
      rcases hz with rfl | rfl | rfl | rfl
      · show αbar * (ofF u * ofF u) ∈ Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F))
        rw [← map_mul, ← sq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · exact hbar_uYv
      · show αbar * ((Y - ofF v) * ofF u) ∈ Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F))
        rw [mul_comm (Y - ofF v) (ofF u)]
        exact hbar_uYv
      · exact hbar_Yv2
    exact hle hw
  have hbar_J23 : ∀ z ∈ J₂ * J₃,
      αbar * z ∈ Ideal.span ({ofF ((X - 1) * (X - C x))} : Set (AdjoinRoot F)) := by
    intro z hz
    exact span_of_inter_coprime ofF hcop_x_1.symm
      (hbar_J₃ z (Ideal.mul_le_right hz)) (hbar_J₂ z (Ideal.mul_le_left hz))
  have hJ_le : J₁ * J₂ * J₃ ≤ Ideal.span ({α} : Set (AdjoinRoot F)) := by
    intro z hz
    have hz12 : z ∈ J₁ * J₂ := Ideal.mul_le_left hz
    have hz1 : z ∈ J₁ := Ideal.mul_le_left hz12
    have hz23 : z ∈ J₂ * J₃ := by
      rw [mul_assoc] at hz; exact Ideal.mul_le_right hz
    have h1 := hbar_J₁ z hz1
    have h32 := hbar_J23 z hz23
    have hcop_1x_u2 : IsCoprime ((X - 1) * (X - C x)) (u ^ 2) :=
      (hcop_u_1.symm.mul_left hcop_u_x.symm).pow_right
    have hD_mem : αbar * z ∈ Ideal.span ({ofF D} : Set (AdjoinRoot F)) :=
      span_of_inter_coprime ofF hcop_1x_u2 h32 h1
    rcases Ideal.mem_span_singleton.1 hD_mem with ⟨w, hw⟩
    have hcancel : ofF D * (z - α * w) = 0 := by
      calc ofF D * (z - α * w) = α * αbar * (z - α * w) := by rw [hα_prod]
        _ = α * (αbar * z - α * αbar * w) := by ring
        _ = α * (αbar * z - ofF D * w) := by rw [hα_prod]
        _ = 0 := by rw [hw, sub_self, mul_zero]
    have hsub0 : z - α * w = 0 := adjoinRoot_of_mul_cancel hD_ne (z - α * w) hcancel
    rw [Ideal.mem_span_singleton]
    exact ⟨w, sub_eq_zero.1 hsub0⟩
  refine ⟨α, le_antisymm hJ_le ((Ideal.span_singleton_le_iff_mem _).2 hα_in_J), ?_, ?_⟩
  · rw [hconj_α]; exact hα_prod
  · intro z hz; rw [hconj_α]; exact hbar_J23 z hz

/-! ### Part 2: Exact ultrametric approximation of `Pz` and `B_Z(t)/A_Z(t)` -/

private lemma norm_sum_sq_sub_sum_sq_le {K : Type} [NormedField K] [IsUltrametricDist K]
    (h2K : ‖(2 : K)‖ = (1 : ℝ) / 2) {α : Type*} (s : Finset α) (a : α → K) (B : ℝ)
    (hB : 0 ≤ B) (ha : ∀ i ∈ s, ‖a i‖ ≤ B) :
    ‖(∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, (a i) ^ 2‖ ≤ ((1 : ℝ) / 2) * B ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp; positivity
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hrew : (a x + ∑ i ∈ s, a i) ^ 2 - ((a x) ^ 2 + ∑ i ∈ s, (a i) ^ 2) =
        ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, (a i) ^ 2) + 2 * a x * (∑ i ∈ s, a i) := by ring
    rw [hrew]
    have ha_s : ∀ i ∈ s, ‖a i‖ ≤ B := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hS : ‖∑ i ∈ s, a i‖ ≤ B := norm_sum_le_of_forall s a B hB ha_s
    have hcross : ‖2 * a x * ∑ i ∈ s, a i‖ ≤ ((1 : ℝ) / 2) * B ^ 2 := by
      rw [norm_mul, norm_mul, h2K, sq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul (ha x (Finset.mem_insert_self x s)) hS (norm_nonneg _) hB
    exact (norm_add_le_max _ _).trans (max_le (ih ha_s) hcross)

private lemma geom_sum_shift {K : Type} [CommRing K] (r : K) (g : ℕ) :
    (1 - r) * (∑ j ∈ Finset.range g, r ^ (j + 1)) = r - r ^ (g + 1) := by
  induction g with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma pz_quad_approx {K : Type} [NormedField K] [IsUltrametricDist K]
    (h2K : ‖(2 : K)‖ = (1 : ℝ) / 2) {g : ℕ} (hg : 1 ≤ g) {w : K} (hw : w ^ (2 * g + 1) = 2) :
    let Pz : K := ∑ j ∈ Finset.range g,
      if Even (padicValNat 2 (j + 1)) then w ^ (2 * (j + 1)) else (0 : K)
    let t : K := -(w ^ 2)⁻¹ - 1
    ‖Pz‖ ≤ ‖w‖ ^ 2 ∧ ‖Pz ^ 2 + Pz - t⁻¹‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
  intro Pz t
  have hwl : ‖w‖ ^ (2 * g + 1) = (1 : ℝ) / 2 := by rw [← norm_pow, hw, h2K]
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖w‖ = 0 := le_antisymm hle (norm_nonneg w)
    rw [h0, zero_pow (by omega : 2 * g + 1 ≠ 0)] at hwl; norm_num at hwl
  have hw_lt1 : ‖w‖ < 1 := by
    by_contra hge; push Not at hge
    have h1 : 1 ≤ ‖w‖ ^ (2 * g + 1) := one_le_pow₀ hge
    linarith
  have hw_le1 : ‖w‖ ≤ 1 := hw_lt1.le
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hPz_le : ‖Pz‖ ≤ ‖w‖ ^ 2 := by
    refine norm_sum_le_of_forall _ _ (‖w‖ ^ 2) (by positivity) fun j _ => ?_
    split_ifs
    · rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (by omega)
    · simp
  refine ⟨hPz_le, ?_⟩
  let a : ℕ → K := fun k => if Even (padicValNat 2 k) then w ^ (2 * k) else 0
  have hPz_Icc : Pz = ∑ k ∈ Finset.Icc 1 g, a k := by
    dsimp only [Pz, a]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro j _; rfl
  have ha_le : ∀ k ∈ Finset.Icc 1 g, ‖a k‖ ≤ ‖w‖ ^ 2 := by
    intro k hk; rw [Finset.mem_Icc] at hk; dsimp only [a]
    split_ifs
    · rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (by omega)
    · simp
  have hsq_diff : ‖Pz ^ 2 - ∑ k ∈ Finset.Icc 1 g, (a k) ^ 2‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
    rw [hPz_Icc]
    refine (norm_sum_sq_sub_sum_sq_le h2K (Finset.Icc 1 g) a (‖w‖ ^ 2) (by positivity) ha_le).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← pow_mul]
    exact (pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (by omega : 1 ≤ 2 * 2)).trans (by simp)
  let S_in : Finset ℕ := (Finset.Icc 1 g).filter (fun k => 2 * k ≤ g)
  let S_out : Finset ℕ := (Finset.Icc 1 g).filter (fun k => ¬ 2 * k ≤ g)
  have hsplit_sq : ∑ k ∈ Finset.Icc 1 g, (a k) ^ 2 =
      (∑ k ∈ S_in, (a k) ^ 2) + (∑ k ∈ S_out, (a k) ^ 2) := by
    symm; exact Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 g) (fun k => 2 * k ≤ g) (fun k => (a k) ^ 2)
  have hSout_le : ‖∑ k ∈ S_out, (a k) ^ 2‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
    refine norm_sum_le_of_forall _ _ (((1 : ℝ) / 2) * ‖w‖) (by positivity) fun k hk => ?_
    have hk_mem := Finset.mem_filter.1 hk
    have hk_gt : g < 2 * k := by omega
    dsimp only [a]
    split_ifs
    · rw [← pow_mul, norm_pow]
      have hle : ‖w‖ ^ (2 * k * 2) ≤ ‖w‖ ^ (2 * g + 2) :=
        pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (by omega)
      calc ‖w‖ ^ (2 * k * 2) ≤ ‖w‖ ^ (2 * g + 2) := hle
        _ = ‖w‖ ^ (2 * g + 1) * ‖w‖ := by rw [pow_succ]
        _ = ((1 : ℝ) / 2) * ‖w‖ := by rw [hwl]
    · simp
  have hSin_eq : ∑ k ∈ S_in, (a k) ^ 2 =
      ∑ m ∈ (Finset.Icc 1 g).filter (fun m => ¬ Even (padicValNat 2 m)), w ^ (2 * m) := by
    have h1 : ∑ k ∈ S_in, (a k) ^ 2 =
        ∑ k ∈ S_in.filter (fun k => Even (padicValNat 2 k)), w ^ (2 * (2 * k)) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [a]; split_ifs
      · rw [← pow_mul]; congr 1; ring
      · simp
    rw [h1]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S_in, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨by omega, hk.1.2⟩, ?_⟩
      have hv : padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
        rw [Nat.padicValNat_def, Nat.padicValNat_def,
          Nat.multiplicity_mul (by norm_num) (by omega), Nat.multiplicity_self (by norm_num), add_comm]
      rw [hv, Nat.even_add_one]; exact not_not.2 hk.2
    · intro k₁ _ k₂ _ h; omega
    · intro m hm
      simp only [S_in, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hpos : 0 < padicValNat 2 m := by
        by_contra h0; push Not at h0
        have heq0 : padicValNat 2 m = 0 := Nat.eq_zero_of_le_zero h0
        exact hm.2 (by rw [heq0]; exact ⟨0, rfl⟩)
      have h2dvd : 2 ∣ m := by
        by_contra hndvd
        have heq0 : padicValNat 2 m = 0 := by
          rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hndvd
        omega
      rcases h2dvd with ⟨k, rfl⟩
      refine ⟨k, ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩, rfl⟩
      have hv : padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
        rw [Nat.padicValNat_def, Nat.padicValNat_def,
          Nat.multiplicity_mul (by norm_num) (by omega), Nat.multiplicity_self (by norm_num), add_comm]
      rw [hv, Nat.even_add_one] at hm
      exact not_not.1 hm.2
    · intro k _; rfl
  have hPz_plus_Sin : Pz + ∑ k ∈ S_in, (a k) ^ 2 = ∑ m ∈ Finset.Icc 1 g, w ^ (2 * m) := by
    rw [hPz_Icc, hSin_eq]
    have hPz_filt : ∑ k ∈ Finset.Icc 1 g, a k =
        ∑ m ∈ (Finset.Icc 1 g).filter (fun m => Even (padicValNat 2 m)), w ^ (2 * m) := by
      rw [Finset.sum_filter]
    rw [hPz_filt]
    exact Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 g)
      (fun m => Even (padicValNat 2 m)) (fun m => w ^ (2 * m))
  let G : K := ∑ m ∈ Finset.Icc 1 g, w ^ (2 * m)
  have hG_range : G = ∑ j ∈ Finset.range g, (w ^ 2) ^ (j + 1) := by
    dsimp only [G]
    symm
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro j _; rw [← pow_mul]
  have hG_le : ‖G‖ ≤ ‖w‖ ^ 2 := by
    refine norm_sum_le_of_forall _ _ (‖w‖ ^ 2) (by positivity) fun m hm => ?_
    rw [Finset.mem_Icc] at hm; rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (by omega)
  have hG_geom : (1 - w ^ 2) * G = w ^ 2 - w ^ (2 * g + 2) := by
    rw [hG_range, geom_sum_shift (w ^ 2) g, ← pow_mul, mul_add, mul_one]
  have h1w2_norm : ‖(1 : K) + w ^ 2‖ = 1 := by
    rw [norm_add_eq_max_of_norm_ne_norm]
    · rw [norm_one, norm_pow]
      exact max_eq_left (pow_le_one₀ (norm_nonneg w) hw_le1)
    · rw [norm_one, norm_pow]
      exact ne_of_gt (pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega))
  have h1w2_ne : (1 : K) + w ^ 2 ≠ 0 := norm_pos_iff.mp (by rw [h1w2_norm]; norm_num)
  have ht_inv : (1 + w ^ 2) * t⁻¹ = -w ^ 2 := by
    have ht_eq : t = -(1 + w ^ 2) / w ^ 2 := by
      dsimp only [t]; field_simp [hw_ne]; ring
    rw [ht_eq, inv_div]
    have hneg : -(1 + w ^ 2) ≠ 0 := neg_ne_zero.2 h1w2_ne
    field_simp [h1w2_ne, hneg]
  have hmul_id : (1 + w ^ 2) * (Pz ^ 2 + Pz - t⁻¹) =
      (1 + w ^ 2) * (Pz ^ 2 - ∑ k ∈ Finset.Icc 1 g, (a k) ^ 2) +
      (1 + w ^ 2) * (∑ k ∈ S_out, (a k) ^ 2) +
      2 * w ^ 2 * G + 2 * w ^ 2 - w ^ (2 * g + 2) := by
    have hsum : Pz ^ 2 + Pz =
        (Pz ^ 2 - ∑ k ∈ Finset.Icc 1 g, (a k) ^ 2) + (∑ k ∈ S_out, (a k) ^ 2) + G := by
      have : G = Pz + ∑ k ∈ S_in, (a k) ^ 2 := hPz_plus_Sin.symm
      linear_combination hsplit_sq - this
    have h1 : (1 + w ^ 2) * G = (1 - w ^ 2) * G + 2 * w ^ 2 * G := by ring
    calc (1 + w ^ 2) * (Pz ^ 2 + Pz - t⁻¹)
        = (1 + w ^ 2) * (Pz ^ 2 + Pz) - (1 + w ^ 2) * t⁻¹ := by ring
      _ = (1 + w ^ 2) * (Pz ^ 2 - ∑ k ∈ Finset.Icc 1 g, (a k) ^ 2) +
          (1 + w ^ 2) * (∑ k ∈ S_out, (a k) ^ 2) + (1 + w ^ 2) * G + w ^ 2 := by
            rw [hsum, ht_inv]; ring
      _ = (1 + w ^ 2) * (Pz ^ 2 - ∑ k ∈ Finset.Icc 1 g, (a k) ^ 2) +
          (1 + w ^ 2) * (∑ k ∈ S_out, (a k) ^ 2) +
          2 * w ^ 2 * G + 2 * w ^ 2 - w ^ (2 * g + 2) := by
            rw [h1, hG_geom]; ring
  have hbound : ‖(1 + w ^ 2) * (Pz ^ 2 + Pz - t⁻¹)‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
    rw [hmul_id, sub_eq_add_neg]
    have hb1 : ‖(1 + w ^ 2) * (Pz ^ 2 - ∑ k ∈ Finset.Icc 1 g, (a k) ^ 2)‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_mul, h1w2_norm, one_mul]; exact hsq_diff
    have hb2 : ‖(1 + w ^ 2) * (∑ k ∈ S_out, (a k) ^ 2)‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_mul, h1w2_norm, one_mul]; exact hSout_le
    have hb3 : ‖2 * w ^ 2 * G‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_mul, norm_mul, h2K, norm_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h1 : ‖w‖ ^ 2 * ‖G‖ ≤ ‖w‖ ^ 2 * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hG_le (by positivity)
      exact h1.trans (by
        rw [← pow_add]
        exact (pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (by omega : 1 ≤ 2 + 2)).trans (by simp))
    have hb4 : ‖2 * w ^ 2‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_mul, h2K, norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (by omega : 1 ≤ 2)).trans (by simp)
    have hb5 : ‖-(w ^ (2 * g + 2))‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_neg, norm_pow, pow_succ, hwl]
    refine (norm_add_le_max _ _).trans (max_le ?_ hb5)
    refine (norm_add_le_max _ _).trans (max_le ?_ hb4)
    refine (norm_add_le_max _ _).trans (max_le ?_ hb3)
    exact (norm_add_le_max _ _).trans (max_le hb1 hb2)
  rwa [norm_mul, h1w2_norm, one_mul] at hbound

private lemma eval₂_norm_le_of_deg_le {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {P : Polynomial (Padic 2)} {t : K}
    {d : ℕ} {B : ℝ} (hB : 0 ≤ B) (ht : 1 ≤ ‖t‖)
    (hdeg : P.natDegree ≤ d) (hcoeff : ∀ j, ‖P.coeff j‖ ≤ B) :
    ‖P.eval₂ ι t‖ ≤ B * ‖t‖ ^ d := by
  rw [eval₂_eq_sum_range]
  refine norm_sum_le_of_forall _ _ (B * ‖t‖ ^ d) (by positivity) fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [norm_mul, hi.norm_map_of_map_zero (map_zero ι), norm_pow]
  have htp : ‖t‖ ^ j ≤ ‖t‖ ^ d := pow_le_pow_right₀ ht (by omega)
  exact mul_le_mul (hcoeff j) htp (by positivity) hB

private lemma eval₂_monic_sub_pow {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {P : Polynomial (Padic 2)} {t : K}
    (ht : 1 < ‖t‖) (hPm : P.Monic) (hcoeff : ∀ j, ‖P.coeff j‖ ≤ 1) :
    ‖P.eval₂ ι t - t ^ P.natDegree‖ ≤ ‖t‖ ^ P.natDegree / ‖t‖ ∧
    ‖P.eval₂ ι t‖ = ‖t‖ ^ P.natDegree := by
  set d := P.natDegree
  have ht_pos : 0 < ‖t‖ := lt_trans (by norm_num) ht
  have hsub : ‖P.eval₂ ι t - t ^ d‖ ≤ ‖t‖ ^ d / ‖t‖ := by
    by_cases hd0 : d = 0
    · have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hPm hd0
      rw [hd0, hP1, eval₂_one, pow_zero, sub_self, norm_zero]
      positivity
    · let R : Polynomial (Padic 2) := P - X ^ d
      have hR_deg : R.natDegree ≤ d - 1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro j hj
        dsimp only [R]; rw [coeff_sub, coeff_X_pow]
        by_cases hjd : j = d
        · rw [hjd]; simp only [ite_true]; change P.leadingCoeff - 1 = 0; rw [hPm.leadingCoeff, sub_self]
        · simp only [hjd, ite_false, sub_zero]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hR_coeff : ∀ j, ‖R.coeff j‖ ≤ 1 := by
        intro j; dsimp only [R]; rw [coeff_sub, coeff_X_pow, sub_eq_add_neg]
        refine (norm_add_le_max _ _).trans (max_le (hcoeff j) ?_)
        rw [norm_neg]; split_ifs <;> simp
      have hRev : R.eval₂ ι t = P.eval₂ ι t - t ^ d := by
        dsimp only [R]; rw [eval₂_sub, eval₂_X_pow]
      rw [← hRev]
      have hle := eval₂_norm_le_of_deg_le hi (by norm_num : (0 : ℝ) ≤ 1) ht.le hR_deg hR_coeff
      rw [one_mul] at hle
      refine hle.trans ?_
      rw [le_div_iff₀ ht_pos, ← pow_succ, show d - 1 + 1 = d by omega]
  refine ⟨hsub, ?_⟩
  have hlt : ‖P.eval₂ ι t - t ^ d‖ < ‖t ^ d‖ := by
    rw [norm_pow]
    refine lt_of_le_of_lt hsub ?_
    rw [div_lt_iff₀ ht_pos]
    exact lt_mul_of_one_lt_right (pow_pos ht_pos d) ht
  rw [show P.eval₂ ι t = (P.eval₂ ι t - t ^ d) + t ^ d by ring,
    norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt), max_eq_right hlt.le, norm_pow]

private lemma ba_approx_pz {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {g : ℕ} (hg : 1 ≤ g) {w : K} (hw : w ^ (2 * g + 1) = 2) :
    let AZp : Polynomial (Padic 2) := (liftZ2 (A0 g)).map (Int.castRingHom (Padic 2))
    let BZp : Polynomial (Padic 2) := (liftZ2 (B0 g)).map (Int.castRingHom (Padic 2))
    let Pz : K := ∑ j ∈ Finset.range g,
      if Even (padicValNat 2 (j + 1)) then w ^ (2 * (j + 1)) else (0 : K)
    let t : K := -(w ^ 2)⁻¹ - 1
    AZp.eval₂ ι t ≠ 0 ∧
    (Even g → ‖BZp.eval₂ ι t / AZp.eval₂ ι t - Pz‖ ≤ ((1 : ℝ) / 2) * ‖w‖) ∧
    (¬ Even g → ‖(BZp.eval₂ ι t / AZp.eval₂ ι t - 1) - Pz + w ^ (2 * g)‖ ≤ ((1 : ℝ) / 2) * ‖w‖) := by
  intro AZp BZp Pz t
  have hι : ∀ a : Padic 2, ‖ι a‖ = ‖a‖ := fun a => hi.norm_map_of_map_zero (map_zero ι) a
  have h2K : ‖(2 : K)‖ = (1 : ℝ) / 2 := by have h := hι 2; rw [map_ofNat, norm_two_padic] at h; exact h
  have hwl : ‖w‖ ^ (2 * g + 1) = (1 : ℝ) / 2 := by rw [← norm_pow, hw, h2K]
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖w‖ = 0 := le_antisymm hle (norm_nonneg w)
    rw [h0, zero_pow (by omega : 2 * g + 1 ≠ 0)] at hwl; norm_num at hwl
  have hw_lt1 : ‖w‖ < 1 := by
    by_contra hge; push Not at hge
    have h1 : 1 ≤ ‖w‖ ^ (2 * g + 1) := one_le_pow₀ hge
    linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have ht_norm : ‖t‖ = (‖w‖ ^ 2)⁻¹ := by
    dsimp only [t]
    have hgt : ‖-(1 : K)‖ < ‖-(w ^ 2)⁻¹‖ := by
      rw [norm_neg, norm_one, norm_neg, norm_inv, norm_pow]
      exact (one_lt_inv₀ (pow_pos hw_pos 2)).2 (pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega))
    rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (ne_of_gt hgt), max_eq_left hgt.le,
      norm_neg, norm_inv, norm_pow]
  have ht_gt1 : 1 < ‖t‖ := by
    rw [ht_norm]; exact (one_lt_inv₀ (pow_pos hw_pos 2)).2 (pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega))
  have ht_ne : t ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) ht_gt1)
  have ht_inv_norm : ‖t⁻¹‖ = ‖w‖ ^ 2 := by rw [norm_inv, ht_norm, inv_inv]
  -- Properties of AZp and BZp
  have hA0 := A0_monic_deg g
  have hB0 := B0_monic_deg g hg
  have hAZ_md := liftZ2_monic_deg hA0.1
  have hBZ_md := liftZ2_monic_deg hB0.1
  have hAZp_monic : AZp.Monic := hAZ_md.1.map (Int.castRingHom (Padic 2))
  have hBZp_monic : BZp.Monic := hBZ_md.1.map (Int.castRingHom (Padic 2))
  have hAZp_deg : AZp.natDegree = g / 2 := by
    rw [hAZ_md.1.natDegree_map, hAZ_md.2, hA0.2]
  have hBZp_deg : BZp.natDegree = if Even g then g / 2 - 1 else g / 2 := by
    rw [hBZ_md.1.natDegree_map, hBZ_md.2, hB0.2]
  have hAZp_coeff : ∀ j, ‖AZp.coeff j‖ ≤ 1 := fun j => by
    dsimp only [AZp]; rw [coeff_map]; exact norm_int_le_one _
  have hBZp_coeff : ∀ j, ‖BZp.coeff j‖ ≤ 1 := fun j => by
    dsimp only [BZp]; rw [coeff_map]; exact norm_int_le_one _
  have hAZ_ev := eval₂_monic_sub_pow hi ht_gt1 hAZp_monic hAZp_coeff
  have hBZ_ev := eval₂_monic_sub_pow hi ht_gt1 hBZp_monic hBZp_coeff
  have hAZ_ne : AZp.eval₂ ι t ≠ 0 := by
    apply norm_pos_iff.mp; rw [hAZ_ev.2]; exact pow_pos (lt_trans (by norm_num) ht_gt1) _
  -- Construct W1 over ℤ: AZ^2 + X*AZ*BZ + X*BZ^2 - 1 = C 2 * (X * W1)
  set AZ : Polynomial ℤ := liftZ2 (A0 g)
  set BZ : Polynomial ℤ := liftZ2 (B0 g)
  set S : Polynomial ℤ := AZ ^ 2 + X * AZ * BZ + X * BZ ^ 2 - 1
  have hS_mod2 : S.map (Int.castRingHom (ZMod 2)) = 0 := by
    dsimp only [S, AZ, BZ]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, map_liftZ2]
    rw [A0_B0_id g, sub_self]
  have hS_dvd2 : ∀ j, (2 : ℤ) ^ (0 + 1) ∣ S.coeff j := by
    intro j
    rw [pow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) hS_mod2
    rw [coeff_map, coeff_zero] at hc; exact hc
  obtain ⟨W, hW_eq, _⟩ := poly_div_two_pow_map hS_dvd2
  have hS_deg : S.natDegree ≤ g := by
    have h1 : (AZ ^ 2).natDegree ≤ g := by
      have := natDegree_pow_le (p := AZ) (n := 2); rw [hAZ_md.2, hA0.2] at this; omega
    have h2 : (X * AZ * BZ).natDegree ≤ g := by
      have h2a := (natDegree_mul_le (p := X * AZ) (q := BZ)).trans
        (Nat.add_le_add_right ((natDegree_mul_le (p := X) (q := AZ)).trans (by rw [natDegree_X, hAZ_md.2, hA0.2])) _)
      rw [hBZ_md.2, hB0.2] at h2a
      by_cases he : Even g
      · simp only [he, ite_true] at h2a; rcases he with ⟨m, hm⟩; omega
      · simp only [he, ite_false] at h2a; rw [Nat.even_iff] at he; omega
    have h3 : (X * BZ ^ 2).natDegree ≤ g := by
      have h3a : (X * BZ ^ 2).natDegree ≤ 1 + 2 * BZ.natDegree := by
        have h1' := natDegree_mul_le (p := X) (q := BZ ^ 2)
        rw [natDegree_X] at h1'
        have h2' := natDegree_pow_le (p := BZ) (n := 2)
        omega
      rw [hBZ_md.2, hB0.2] at h3a
      by_cases he : Even g
      · simp only [he, ite_true] at h3a; rcases he with ⟨m, hm⟩; omega
      · simp only [he, ite_false] at h3a; rw [Nat.even_iff] at he; omega
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
  have hW_deg : W.natDegree ≤ g := by
    have : S.natDegree = W.natDegree := by
      rw [hW_eq, natDegree_C_mul (by decide : (2 : ℤ) ^ (0 + 1) ≠ 0)]
    omega
  have hW0 : W.coeff 0 = 0 := by
    have hAZ0 : AZ.coeff 0 = 1 := by
      dsimp only [AZ]; rw [liftZ2_coeff]
      simp only [show 0 < (A0 g).natDegree + 1 by omega, ite_true]
      have : (A0 g).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; exact A0_eval_zero g
      rw [this]; decide
    have hS0 : S.coeff 0 = 0 := by
      dsimp only [S]
      rw [coeff_sub, coeff_add, coeff_add, sq, mul_coeff_zero, mul_assoc, coeff_X_mul_zero,
        coeff_X_mul_zero, coeff_one, hAZ0]
      simp
    have hc0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hW_eq
    rw [hS0, coeff_C_mul] at hc0; omega
  have hX_dvd_W : X ∣ W := by
    rw [show (X : Polynomial ℤ) = X - C 0 by simp, dvd_iff_isRoot, IsRoot.def,
      ← coeff_zero_eq_eval_zero, hW0]
  rcases hX_dvd_W with ⟨W1, hW1⟩
  have hW1_deg : W1.natDegree ≤ g - 1 := by
    by_cases h0 : W1 = 0
    · simp [h0]
    · have : W.natDegree = 1 + W1.natDegree := by
        rw [hW1, monic_X.natDegree_mul' h0, natDegree_X]
      omega
  let W1p : Polynomial (Padic 2) := W1.map (Int.castRingHom (Padic 2))
  have hW1p_deg : W1p.natDegree ≤ g - 1 := natDegree_map_le.trans hW1_deg
  have hW1p_coeff : ∀ j, ‖W1p.coeff j‖ ≤ 1 := fun j => by
    dsimp only [W1p]; rw [coeff_map]; exact norm_int_le_one _
  have hAB_poly : AZp ^ 2 + X * AZp * BZp + X * BZp ^ 2 - 1 = C 2 * (X * W1p) := by
    have h1 : S = C 2 * (X * W1) := by simpa [pow_one, hW1] using hW_eq
    have h2 := congrArg (Polynomial.map (Int.castRingHom (Padic 2))) h1
    simpa [S, AZ, BZ, AZp, BZp, W1p, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, map_ofNat] using h2
  have hAB_ev : (AZp.eval₂ ι t) ^ 2 + t * AZp.eval₂ ι t * BZp.eval₂ ι t +
      t * (BZp.eval₂ ι t) ^ 2 - 1 = 2 * (t * W1p.eval₂ ι t) := by
    have h := congrArg (Polynomial.eval₂ ι t) hAB_poly
    simpa [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one, eval₂_C, map_ofNat] using h
  set r : K := BZp.eval₂ ι t / AZp.eval₂ ι t
  have hr_eq : r ^ 2 + r + t⁻¹ = (t * (AZp.eval₂ ι t) ^ 2)⁻¹ + 2 * (W1p.eval₂ ι t / (AZp.eval₂ ι t) ^ 2) := by
    dsimp only [r]
    field_simp [ht_ne, hAZ_ne]
    linear_combination hAB_ev
  obtain ⟨hPz_le, hPz_quad⟩ := pz_quad_approx h2K hg hw
  refine ⟨hAZ_ne, ?_, ?_⟩
  · -- Even g case
    intro heven
    have hB_deg : BZp.natDegree = g / 2 - 1 := by rw [hBZp_deg]; simp only [heven, ite_true]
    have hg_eq : 2 * (g / 2) = g := by rcases heven with ⟨m, rfl⟩; omega
    have hr_norm : ‖r‖ = ‖w‖ ^ 2 := by
      dsimp only [r]
      rw [norm_div, hBZ_ev.2, hAZ_ev.2, hB_deg, hAZp_deg]
      have hm1 : 1 ≤ g / 2 := by omega
      have hpow : ‖t‖ ^ (g / 2) = ‖t‖ ^ (g / 2 - 1) * ‖t‖ := by
        rw [← pow_succ, show g / 2 - 1 + 1 = g / 2 by omega]
      rw [hpow, div_mul_eq_div_div,
        div_self (pow_ne_zero _ (ne_of_gt (lt_trans (by norm_num) ht_gt1))), one_div, ht_norm, inv_inv]
    have hterm1 : ‖(t * (AZp.eval₂ ι t) ^ 2)⁻¹‖ = ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_inv, norm_mul, norm_pow, hAZ_ev.2, hAZp_deg, ← pow_mul, mul_comm (g / 2) 2, hg_eq,
        ← pow_succ', ht_norm, inv_pow, inv_inv, ← pow_mul, mul_comm 2 (g + 1),
        show (g + 1) * 2 = (2 * g + 1) + 1 by omega, pow_succ, hwl]
    have hterm2 : ‖2 * (W1p.eval₂ ι t / (AZp.eval₂ ι t) ^ 2)‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_mul, h2K, norm_div, norm_pow, hAZ_ev.2, hAZp_deg, ← pow_mul, mul_comm (g / 2) 2, hg_eq]
      have hW1_le := eval₂_norm_le_of_deg_le hi (by norm_num : (0 : ℝ) ≤ 1) ht_gt1.le hW1p_deg hW1p_coeff
      rw [one_mul] at hW1_le
      have hdiv : ‖W1p.eval₂ ι t‖ / ‖t‖ ^ g ≤ ‖w‖ ^ 2 := by
        calc ‖W1p.eval₂ ι t‖ / ‖t‖ ^ g ≤ ‖t‖ ^ (g - 1) / ‖t‖ ^ g :=
              div_le_div_of_nonneg_right hW1_le (by positivity)
          _ = ‖t‖⁻¹ := by
              have hpow : ‖t‖ ^ g = ‖t‖ ^ (g - 1) * ‖t‖ := by
                rw [← pow_succ, show g - 1 + 1 = g by omega]
              rw [hpow, div_mul_eq_div_div,
                div_self (pow_ne_zero _ (ne_of_gt (lt_trans (by norm_num) ht_gt1))), one_div]
          _ = ‖w‖ ^ 2 := by rw [ht_norm, inv_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact hdiv.trans (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg w) hw_lt1.le)
    have h2tinv : ‖2 * t⁻¹‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_mul, h2K, ht_inv_norm]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [sq]; exact mul_le_of_le_one_right (norm_nonneg w) hw_lt1.le
    set δ : K := r - Pz
    have hδ_le : ‖δ‖ ≤ ‖w‖ ^ 2 := by
      dsimp only [δ]; rw [sub_eq_add_neg]
      exact (norm_add_le_max _ _).trans (max_le hr_norm.le (by rw [norm_neg]; exact hPz_le))
    have hδ_lt1 : ‖δ‖ < 1 := lt_of_le_of_lt hδ_le (pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega))
    have hδ_quad : ‖δ ^ 2 + δ‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      have hid : δ ^ 2 + δ =
          (t * (AZp.eval₂ ι t) ^ 2)⁻¹ + 2 * (W1p.eval₂ ι t / (AZp.eval₂ ι t) ^ 2) -
          (Pz ^ 2 + Pz - t⁻¹) - 2 * t⁻¹ + 2 * (Pz ^ 2 - r * Pz) := by
        dsimp only [δ]; linear_combination hr_eq
      rw [hid]
      have hcross : ‖2 * (Pz ^ 2 - r * Pz)‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
        rw [norm_mul, h2K]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [sub_eq_add_neg]
        refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hPz_le 2).trans
            (by rw [← pow_mul]; exact (pow_le_pow_of_le_one (norm_nonneg w) hw_lt1.le (by omega : 1 ≤ 2 * 2)).trans (by simp))
        · rw [norm_neg, norm_mul, hr_norm]
          exact (mul_le_mul_of_nonneg_left hPz_le (by positivity)).trans
            (by rw [← pow_add]; exact (pow_le_pow_of_le_one (norm_nonneg w) hw_lt1.le (by omega : 1 ≤ 2 + 2)).trans (by simp))
      refine (norm_add_le_max _ _).trans (max_le ?_ hcross)
      rw [sub_eq_add_neg]; refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact h2tinv))
      rw [sub_eq_add_neg]; refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact hPz_quad))
      exact (norm_add_le_max _ _).trans (max_le hterm1.le hterm2)
    have hδ1 : ‖δ + 1‖ = 1 := by
      rw [norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ne_of_lt hδ_lt1),
        norm_one, max_eq_right hδ_lt1.le]
    have hprod : ‖δ * (δ + 1)‖ = ‖δ‖ := by rw [norm_mul, hδ1, mul_one]
    rw [← hprod, show δ * (δ + 1) = δ ^ 2 + δ by ring]
    exact hδ_quad
  · -- Odd g case
    intro hodd
    have hmod2 : g % 2 = 1 := by rw [Nat.even_iff] at hodd; omega
    set m := g / 2
    have hg_eq : 2 * m + 1 = g := by omega
    have hB_deg : BZp.natDegree = m := by rw [hBZp_deg]; simp only [hodd, ite_false]
    -- Show W1 - AZ^2 has degree ≤ g - 2 (or = 0 if g = 1), so ‖W1p(t) - AZp(t)^2‖ ≤ ‖t‖^(2*m - 1)
    have hW1_sub_AZ2 : ‖W1p.eval₂ ι t - (AZp.eval₂ ι t) ^ 2‖ ≤ ‖t‖ ^ (2 * m) / ‖t‖ := by
      have hS_g : S.coeff g = 2 := by
        dsimp only [S]
        rw [coeff_sub, coeff_add, coeff_add]
        have h1 : (AZ ^ 2).coeff g = 0 := by
          refine coeff_eq_zero_of_natDegree_lt ?_
          have := natDegree_pow_le (p := AZ) (n := 2); rw [hAZ_md.2, hA0.2] at this; omega
        have h2 : (X * AZ * BZ).coeff g = 1 := by
          have hm1 : (X * AZ * BZ).Monic := (monic_X.mul hAZ_md.1).mul hBZ_md.1
          have hd1 : (X * AZ * BZ).natDegree = g := by
            rw [(monic_X.mul hAZ_md.1).natDegree_mul hBZ_md.1, monic_X.natDegree_mul hAZ_md.1,
              natDegree_X, hAZ_md.2, hBZ_md.2, hA0.2, hB0.2]
            simp only [hodd, ite_false]; omega
          rw [← hd1]; exact hm1.leadingCoeff
        have h3 : (X * BZ ^ 2).coeff g = 1 := by
          have hm1 : (X * BZ ^ 2).Monic := monic_X.mul (hBZ_md.1.pow 2)
          have hd1 : (X * BZ ^ 2).natDegree = g := by
            rw [monic_X.natDegree_mul (hBZ_md.1.pow 2), natDegree_X, hBZ_md.1.natDegree_pow,
              hBZ_md.2, hB0.2]
            simp only [hodd, ite_false]; omega
          rw [← hd1]; exact hm1.leadingCoeff
        have h4 : (1 : Polynomial ℤ).coeff g = 0 := by
          rw [coeff_one]; simp only [show g ≠ 0 by omega, ite_false]
        rw [h1, h2, h3, h4]; norm_num
      have hW1_lc : W1.coeff (2 * m) = 1 := by
        have hc := congrArg (fun p : Polynomial ℤ => p.coeff g) hW_eq
        rw [hS_g, hW1, coeff_C_mul, pow_one, show g = 2 * m + 1 by omega, coeff_X_mul] at hc
        omega
      let D : Polynomial (Padic 2) := W1p - AZp ^ 2
      have hD_ev : D.eval₂ ι t = W1p.eval₂ ι t - (AZp.eval₂ ι t) ^ 2 := by
        dsimp only [D]; rw [eval₂_sub, eval₂_pow]
      have hD_coeff : ∀ j, ‖D.coeff j‖ ≤ 1 := by
        intro j; dsimp only [D]; rw [coeff_sub, sub_eq_add_neg]
        refine (norm_add_le_max _ _).trans (max_le (hW1p_coeff j) ?_)
        rw [norm_neg, sq, coeff_mul]
        exact norm_sum_le_of_forall _ _ 1 (by norm_num) fun ij _ => by
          rw [norm_mul]
          exact (mul_le_mul (hAZp_coeff ij.1) (hAZp_coeff ij.2) (norm_nonneg _) (by norm_num)).trans (by norm_num)
      have hAZ2_deg : (AZp ^ 2).natDegree = 2 * m := by
        rw [hAZp_monic.natDegree_pow, hAZp_deg]
      have hAZ2_lc : (AZp ^ 2).coeff (2 * m) = 1 := by
        rw [← hAZ2_deg]; exact (hAZp_monic.pow 2).leadingCoeff
      have hD_2m : D.coeff (2 * m) = 0 := by
        dsimp only [D]; rw [coeff_sub, hAZ2_lc]
        dsimp only [W1p]; rw [coeff_map, hW1_lc, map_one, sub_self]
      have hD_gt : ∀ j, 2 * m < j → D.coeff j = 0 := by
        intro j hj; dsimp only [D]; rw [coeff_sub]
        rw [coeff_eq_zero_of_natDegree_lt (p := W1p) (by omega),
          coeff_eq_zero_of_natDegree_lt (p := AZp ^ 2) (by omega), sub_zero]
      rw [← hD_ev]
      by_cases hm0 : m = 0
      · have hD0 : D = 0 := by
          ext j
          by_cases hj0 : j = 0
          · rw [hj0, coeff_zero]; simpa [hm0] using hD_2m
          · rw [coeff_zero]; exact hD_gt j (by omega)
        rw [hD0, eval₂_zero, norm_zero]; positivity
      · have hD_deg : D.natDegree ≤ 2 * m - 1 := by
          rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
          by_cases hje : j = 2 * m
          · rw [hje]; exact hD_2m
          · exact hD_gt j (by omega)
        have hle := eval₂_norm_le_of_deg_le hi (by norm_num : (0 : ℝ) ≤ 1) ht_gt1.le hD_deg hD_coeff
        rw [one_mul] at hle
        refine hle.trans ?_
        rw [le_div_iff₀ (lt_trans (by norm_num) ht_gt1), ← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
    set u : K := r - 1
    have hu_le : ‖u‖ ≤ ‖w‖ ^ 2 := by
      dsimp only [u, r]
      rw [show BZp.eval₂ ι t / AZp.eval₂ ι t - 1 =
        ((BZp.eval₂ ι t - t ^ m) - (AZp.eval₂ ι t - t ^ m)) / AZp.eval₂ ι t by
        field_simp [hAZ_ne]; ring]
      rw [norm_div, hAZ_ev.2, hAZp_deg, sub_eq_add_neg]
      have h1 : ‖BZp.eval₂ ι t - t ^ m‖ ≤ ‖t‖ ^ m / ‖t‖ := by simpa [hB_deg] using hBZ_ev.1
      have h2 : ‖AZp.eval₂ ι t - t ^ m‖ ≤ ‖t‖ ^ m / ‖t‖ := by simpa [hAZp_deg] using hAZ_ev.1
      have hnum := (norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact h2))
      calc ‖(BZp.eval₂ ι t - t ^ m) + -(AZp.eval₂ ι t - t ^ m)‖ / ‖t‖ ^ m
          ≤ (‖t‖ ^ m / ‖t‖) / ‖t‖ ^ m := div_le_div_of_nonneg_right hnum (by positivity)
        _ = ‖t‖⁻¹ := by
            rw [div_right_comm, div_self (pow_ne_zero _ (ne_of_gt (lt_trans (by norm_num) ht_gt1))), one_div]
        _ = ‖w‖ ^ 2 := by rw [ht_norm, inv_inv]
    have hu_eq : u ^ 2 + u + t⁻¹ =
        (t * (AZp.eval₂ ι t) ^ 2)⁻¹ - 2 * u +
        2 * ((W1p.eval₂ ι t - (AZp.eval₂ ι t) ^ 2) / (AZp.eval₂ ι t) ^ 2) := by
      have hru : r = u + 1 := by dsimp only [u]; ring
      have hsplit : 2 * (W1p.eval₂ ι t / (AZp.eval₂ ι t) ^ 2) =
          2 + 2 * ((W1p.eval₂ ι t - (AZp.eval₂ ι t) ^ 2) / (AZp.eval₂ ι t) ^ 2) := by
        field_simp [hAZ_ne]; ring
      rw [hru, hsplit] at hr_eq
      linear_combination hr_eq
    -- Estimate (t * AZp(t)^2)⁻¹ + w^(2*g)
    have hterm_inv : ‖(t * (AZp.eval₂ ι t) ^ 2)⁻¹ + w ^ (2 * g)‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      have htg_eq : t ^ g = -((1 + w ^ 2) ^ g / w ^ (2 * g)) := by
        have ht_eq : t = -(1 + w ^ 2) / w ^ 2 := by dsimp only [t]; field_simp [hw_ne]; ring
        rw [ht_eq, div_pow, neg_pow, Odd.neg_one_pow ⟨m, by omega⟩, ← pow_mul, mul_comm 2 g]
        ring
      have hpow_1w2 : ‖(1 + w ^ 2) ^ g - 1‖ ≤ ‖w‖ ^ 2 := by
        suffices ∀ n : ℕ, ‖(1 + w ^ 2) ^ n - 1‖ ≤ ‖w‖ ^ 2 from this g
        intro n; induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, show (1 + w ^ 2) ^ k * (1 + w ^ 2) - 1 =
            ((1 + w ^ 2) ^ k - 1) * (1 + w ^ 2) + w ^ 2 by ring]
          have h1w2 : ‖(1 : K) + w ^ 2‖ = 1 := by
            rw [norm_add_eq_max_of_norm_ne_norm]
            · rw [norm_one, norm_pow]; exact max_eq_left (pow_le_one₀ (norm_nonneg w) hw_lt1.le)
            · rw [norm_one, norm_pow]; exact ne_of_gt (pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega))
          exact (norm_add_le_max _ _).trans (max_le (by rw [norm_mul, h1w2, mul_one]; exact ih)
            (by rw [norm_pow]))
      have hAZ2_diff : ‖(AZp.eval₂ ι t) ^ 2 - t ^ (2 * m)‖ ≤ ‖t‖ ^ (2 * m) / ‖t‖ := by
        rw [show (AZp.eval₂ ι t) ^ 2 - t ^ (2 * m) =
          (AZp.eval₂ ι t - t ^ m) * (AZp.eval₂ ι t + t ^ m) by ring, norm_mul]
        have h1 : ‖AZp.eval₂ ι t - t ^ m‖ ≤ ‖t‖ ^ m / ‖t‖ := by simpa [hAZp_deg] using hAZ_ev.1
        have h2 : ‖AZp.eval₂ ι t + t ^ m‖ ≤ ‖t‖ ^ m := by
          refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_pow]))
          rw [hAZ_ev.2, hAZp_deg]
        calc ‖AZp.eval₂ ι t - t ^ m‖ * ‖AZp.eval₂ ι t + t ^ m‖
            ≤ (‖t‖ ^ m / ‖t‖) * ‖t‖ ^ m := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = ‖t‖ ^ (2 * m) / ‖t‖ := by rw [div_mul_eq_mul_div, ← pow_add, two_mul]
      have hprod_diff : ‖t * (AZp.eval₂ ι t) ^ 2 + (w ^ (2 * g))⁻¹‖ ≤ ‖t‖ ^ g / ‖t‖ := by
        have h1 : t * (AZp.eval₂ ι t) ^ 2 + (w ^ (2 * g))⁻¹ =
            t * ((AZp.eval₂ ι t) ^ 2 - t ^ (2 * m)) - ((1 + w ^ 2) ^ g - 1) / w ^ (2 * g) := by
          have htpow : t * t ^ (2 * m) = t ^ g := by rw [← pow_succ', show 2 * m + 1 = g by omega]
          calc t * (AZp.eval₂ ι t) ^ 2 + (w ^ (2 * g))⁻¹
              = t * ((AZp.eval₂ ι t) ^ 2 - t ^ (2 * m)) + (t * t ^ (2 * m) + (w ^ (2 * g))⁻¹) := by ring
            _ = t * ((AZp.eval₂ ι t) ^ 2 - t ^ (2 * m)) + (-((1 + w ^ 2) ^ g / w ^ (2 * g)) + (w ^ (2 * g))⁻¹) := by
                rw [htpow, htg_eq]
            _ = t * ((AZp.eval₂ ι t) ^ 2 - t ^ (2 * m)) - ((1 + w ^ 2) ^ g - 1) / w ^ (2 * g) := by
                field_simp [hw_ne]; ring
        rw [h1, sub_eq_add_neg]
        refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul]
          have ht_pos : 0 < ‖t‖ := lt_trans (by norm_num) ht_gt1
          calc ‖t‖ * ‖(AZp.eval₂ ι t) ^ 2 - t ^ (2 * m)‖
              ≤ ‖t‖ * (‖t‖ ^ (2 * m) / ‖t‖) := mul_le_mul_of_nonneg_left hAZ2_diff (norm_nonneg t)
            _ = ‖t‖ ^ (2 * m) := by field_simp [ne_of_gt ht_pos]
            _ = ‖t‖ ^ g / ‖t‖ := by
                rw [show g = 2 * m + 1 by omega, pow_succ, mul_div_cancel_right₀ _ (ne_of_gt ht_pos)]
        · rw [norm_neg, norm_div, norm_pow]
          have htg : ‖t‖ ^ g = (‖w‖ ^ (2 * g))⁻¹ := by
            rw [ht_norm, inv_pow, ← pow_mul]
          calc ‖(1 + w ^ 2) ^ g - 1‖ / ‖w‖ ^ (2 * g)
              ≤ ‖w‖ ^ 2 / ‖w‖ ^ (2 * g) := div_le_div_of_nonneg_right hpow_1w2 (by positivity)
            _ = ‖t‖ ^ g / ‖t‖ := by rw [htg, ht_norm, div_inv_eq_mul, inv_mul_eq_div]
      have hden_norm : ‖t * (AZp.eval₂ ι t) ^ 2‖ = ‖t‖ ^ g := by
        rw [norm_mul, norm_pow, hAZ_ev.2, hAZp_deg, ← pow_mul, mul_comm m 2, ← pow_succ',
          show 2 * m + 1 = g by omega]
      have hrew : (t * (AZp.eval₂ ι t) ^ 2)⁻¹ + w ^ (2 * g) =
          w ^ (2 * g) * (t * (AZp.eval₂ ι t) ^ 2 + (w ^ (2 * g))⁻¹) / (t * (AZp.eval₂ ι t) ^ 2) := by
        field_simp [ht_ne, hAZ_ne, hw_ne]; ring
      rw [hrew, norm_div, norm_mul, hden_norm, norm_pow]
      calc ‖w‖ ^ (2 * g) * ‖t * (AZp.eval₂ ι t) ^ 2 + (w ^ (2 * g))⁻¹‖ / ‖t‖ ^ g
          ≤ ‖w‖ ^ (2 * g) * (‖t‖ ^ g / ‖t‖) / ‖t‖ ^ g :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_diff (by positivity)) (by positivity)
        _ = ‖w‖ ^ (2 * g) * ‖t‖⁻¹ := by
            have ht_pos : 0 < ‖t‖ := lt_trans (by norm_num) ht_gt1
            field_simp [ne_of_gt ht_pos]
        _ = ‖w‖ ^ (2 * g + 2) := by rw [ht_norm, inv_inv, ← pow_add]
        _ = ((1 : ℝ) / 2) * ‖w‖ := by rw [pow_succ, hwl]
    have hterm_2u : ‖2 * u‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_mul, h2K]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact hu_le.trans (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg w) hw_lt1.le)
    have hterm_W1 : ‖2 * ((W1p.eval₂ ι t - (AZp.eval₂ ι t) ^ 2) / (AZp.eval₂ ι t) ^ 2)‖ ≤
        ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_mul, h2K, norm_div, norm_pow, hAZ_ev.2, hAZp_deg, ← pow_mul, mul_comm m 2]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc ‖W1p.eval₂ ι t - (AZp.eval₂ ι t) ^ 2‖ / ‖t‖ ^ (2 * m)
          ≤ (‖t‖ ^ (2 * m) / ‖t‖) / ‖t‖ ^ (2 * m) :=
            div_le_div_of_nonneg_right hW1_sub_AZ2 (by positivity)
        _ = ‖w‖ ^ 2 := by
            rw [div_right_comm, div_self (pow_ne_zero _ (ne_of_gt (lt_trans (by norm_num) ht_gt1))),
              one_div, ht_norm, inv_inv]
        _ ≤ ‖w‖ := by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg w) hw_lt1.le
    have h2tinv : ‖2 * t⁻¹‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_mul, h2K, ht_inv_norm]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [sq]; exact mul_le_of_le_one_right (norm_nonneg w) hw_lt1.le
    have hw4g : ‖w ^ (4 * g)‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      rw [norm_pow]
      calc ‖w‖ ^ (4 * g) ≤ ‖w‖ ^ (2 * g + 2) :=
            pow_le_pow_of_le_one (norm_nonneg w) hw_lt1.le (by omega)
        _ = ((1 : ℝ) / 2) * ‖w‖ := by rw [pow_succ, hwl]
    set δ' : K := u - Pz + w ^ (2 * g)
    have hw2g_le : ‖w ^ (2 * g)‖ ≤ ‖w‖ ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg w) hw_lt1.le (by omega)
    have hδ'_le : ‖δ'‖ ≤ ‖w‖ ^ 2 := by
      dsimp only [δ']
      refine (norm_add_le_max _ _).trans (max_le ?_ hw2g_le)
      rw [sub_eq_add_neg]
      exact (norm_add_le_max _ _).trans (max_le hu_le (by rw [norm_neg]; exact hPz_le))
    have hδ'_lt1 : ‖δ'‖ < 1 := lt_of_le_of_lt hδ'_le (pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega))
    have hδ'_quad : ‖δ' ^ 2 + δ'‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
      have hid : δ' ^ 2 + δ' =
          ((t * (AZp.eval₂ ι t) ^ 2)⁻¹ + w ^ (2 * g)) - 2 * u +
          2 * ((W1p.eval₂ ι t - (AZp.eval₂ ι t) ^ 2) / (AZp.eval₂ ι t) ^ 2) -
          (Pz ^ 2 + Pz - t⁻¹) - 2 * t⁻¹ + w ^ (4 * g) +
          2 * (Pz ^ 2 - u * Pz + (u - Pz) * w ^ (2 * g)) := by
        dsimp only [δ']
        have hw4 : (w ^ (2 * g)) ^ 2 = w ^ (4 * g) := by rw [← pow_mul]; congr 1; ring
        linear_combination hu_eq + hw4
      rw [hid]
      have hcross : ‖2 * (Pz ^ 2 - u * Pz + (u - Pz) * w ^ (2 * g))‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
        rw [norm_mul, h2K]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hup : ‖u - Pz‖ ≤ ‖w‖ ^ 2 := by
          rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le hu_le (by rw [norm_neg]; exact hPz_le))
        have h3 : ‖Pz ^ 2 - u * Pz + (u - Pz) * w ^ (2 * g)‖ ≤ ‖w‖ ^ 4 := by
          refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [sub_eq_add_neg]; refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
            · rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hPz_le 2).trans (by rw [← pow_mul])
            · rw [norm_neg, norm_mul]
              exact (mul_le_mul hu_le hPz_le (norm_nonneg _) (by positivity)).trans (by rw [← pow_add])
          · rw [norm_mul]
            exact (mul_le_mul hup hw2g_le (norm_nonneg _) (by positivity)).trans (by rw [← pow_add])
        exact h3.trans ((pow_le_pow_of_le_one (norm_nonneg w) hw_lt1.le (by omega : 1 ≤ 4)).trans (by simp))
      refine (norm_add_le_max _ _).trans (max_le ?_ hcross)
      refine (norm_add_le_max _ _).trans (max_le ?_ hw4g)
      rw [sub_eq_add_neg]; refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact h2tinv))
      rw [sub_eq_add_neg]; refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact hPz_quad))
      refine (norm_add_le_max _ _).trans (max_le ?_ hterm_W1)
      rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le hterm_inv (by rw [norm_neg]; exact hterm_2u))
    have hδ'1 : ‖δ' + 1‖ = 1 := by
      rw [norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ne_of_lt hδ'_lt1),
        norm_one, max_eq_right hδ'_lt1.le]
    have hprod : ‖δ' * (δ' + 1)‖ = ‖δ'‖ := by rw [norm_mul, hδ'1, mul_one]
    rw [← hprod, show δ' * (δ' + 1) = δ' ^ 2 + δ' by ring]
    exact hδ'_quad

/-! ### Part 3: Witness descent value `IsSquare (d₀ / z)` via `nearSquare` -/

private lemma witness_descent_isSquare {K : Type} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {ι : Padic 2 →+* K} (hi : Isometry ι)
    {g : ℕ} (hg : 1 ≤ g) {w : K} (hw : w ^ (2 * g + 1) = 2)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (Qt Q2 : Polynomial (Padic 2))
    (hQt_deg : Qt.natDegree = g) (hQ2_deg : Q2.natDegree ≤ g)
    (hQ2_norm : ∀ j, ‖Q2.coeff j‖ ≤ 1)
    (hQ_mod4 : Qt = C (2 - (ε : Padic 2)) * ((liftZ2 (A0 g)).map (Int.castRingHom (Padic 2))) ^ 2 +
      C 2 * ((liftZ2 (A0 g)).map (Int.castRingHom (Padic 2))) *
        ((liftZ2 (B0 g)).map (Int.castRingHom (Padic 2))) + C 4 * Q2)
    (hodd_mod8 : ¬ Even g → ‖Qt.coeff g / 4‖ = 1 ∧ ‖Qt.coeff (g - 1) + Qt.coeff g / 4‖ ≤ (1 : ℝ) / 8) :
    let z : K := 1 + 2 * ∑ j ∈ Finset.range g,
      if Even (padicValNat 2 (j + 1)) then w ^ (2 * (j + 1)) else (0 : K)
    let u₀ : Polynomial (Padic 2) := C (Qt.coeff g)⁻¹ * Qt.comp (X - 1)
    let d₀ : K := (-5 : K) ^ g * u₀.eval₂ ι (-(w ^ 2)⁻¹)
    d₀ ≠ 0 ∧ z ≠ 0 ∧ IsSquare (d₀ / z) := by
  intro z u₀ d₀
  let AZp : Polynomial (Padic 2) := (liftZ2 (A0 g)).map (Int.castRingHom (Padic 2))
  let BZp : Polynomial (Padic 2) := (liftZ2 (B0 g)).map (Int.castRingHom (Padic 2))
  let Pz : K := ∑ j ∈ Finset.range g,
    if Even (padicValNat 2 (j + 1)) then w ^ (2 * (j + 1)) else (0 : K)
  let θ : K := -(w ^ 2)⁻¹
  let t : K := θ - 1
  have hι : ∀ a : Padic 2, ‖ι a‖ = ‖a‖ := fun a => hi.norm_map_of_map_zero (map_zero ι) a
  have h2K : ‖(2 : K)‖ = (1 : ℝ) / 2 := by have h := hι 2; rw [map_ofNat, norm_two_padic] at h; exact h
  have h4K : ‖(4 : K)‖ = (1 : ℝ) / 4 := by have h := hι 4; rw [map_ofNat, norm_four_padic] at h; exact h
  have h8K : ‖(8 : K)‖ = (1 : ℝ) / 8 := by have h := hι 8; rw [map_ofNat, norm_eight_padic] at h; exact h
  have h5K : ‖(5 : K)‖ = 1 := by have h := hι 5; rw [map_ofNat, norm_five_padic] at h; exact h
  have h5_ne : (-5 : K) ≠ 0 := norm_pos_iff.mp (by rw [norm_neg, h5K]; norm_num)
  have h2_ne : (2 : K) ≠ 0 := norm_pos_iff.mp (by rw [h2K]; norm_num)
  have hwl : ‖w‖ ^ (2 * g + 1) = (1 : ℝ) / 2 := by rw [← norm_pow, hw, h2K]
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖w‖ = 0 := le_antisymm hle (norm_nonneg w)
    rw [h0, zero_pow (by omega : 2 * g + 1 ≠ 0)] at hwl; norm_num at hwl
  have hw_lt1 : ‖w‖ < 1 := by
    by_contra hge; push Not at hge
    have h1 : 1 ≤ ‖w‖ ^ (2 * g + 1) := one_le_pow₀ hge
    linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have ht_norm : ‖t‖ = (‖w‖ ^ 2)⁻¹ := by
    dsimp only [t, θ]
    have hgt : ‖-(1 : K)‖ < ‖-(w ^ 2)⁻¹‖ := by
      rw [norm_neg, norm_one, norm_neg, norm_inv, norm_pow]
      exact (one_lt_inv₀ (pow_pos hw_pos 2)).2 (pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega))
    rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (ne_of_gt hgt), max_eq_left hgt.le,
      norm_neg, norm_inv, norm_pow]
  have ht_gt1 : 1 < ‖t‖ := by
    rw [ht_norm]; exact (one_lt_inv₀ (pow_pos hw_pos 2)).2 (pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega))
  obtain ⟨hPz_le, _⟩ := pz_quad_approx h2K hg hw
  obtain ⟨hAZ_ne, hba_even, hba_odd⟩ := ba_approx_pz hi hg hw
  change AZp.eval₂ ι t ≠ 0 at hAZ_ne
  have hz_norm : ‖z‖ = 1 := by
    change ‖(1 : K) + 2 * Pz‖ = 1
    have h2Pz : ‖2 * Pz‖ < 1 := by
      rw [norm_mul, h2K]
      have : ‖Pz‖ < 1 := lt_of_le_of_lt hPz_le (pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega))
      linarith
    rw [norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ne_of_gt h2Pz),
      norm_one, max_eq_left h2Pz.le]
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by rw [hz_norm]; norm_num)
  have hqg_ne : Qt.coeff g ≠ 0 := by
    have hne : Qt ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hQt_deg; omega
    rw [← hQt_deg]; exact leadingCoeff_ne_zero.2 hne
  have hX1_deg : ((X : Polynomial (Padic 2)) - 1).natDegree = 1 := by
    simpa [map_one] using natDegree_X_sub_C (1 : Padic 2)
  have hu₀_ne : u₀ ≠ 0 := by
    dsimp only [u₀]
    refine mul_ne_zero (C_ne_zero.2 (inv_ne_zero hqg_ne)) ?_
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [natDegree_comp, hQt_deg, hX1_deg, mul_one, natDegree_zero] at hdeg
    omega
  have hu₀_deg : u₀.natDegree = g := by
    dsimp only [u₀]
    rw [natDegree_C_mul (inv_ne_zero hqg_ne), natDegree_comp, hQt_deg, hX1_deg, mul_one]
  have hd₀_ne : d₀ ≠ 0 := by
    dsimp only [d₀]
    exact mul_ne_zero (pow_ne_zero g h5_ne)
      (eval₂_ne_zero_of_deg_lt hi hw u₀ hu₀_ne (by rw [hu₀_deg]; omega))
  have hd₀_eval : d₀ = (-5 : K) ^ g * (ι (Qt.coeff g))⁻¹ * Qt.eval₂ ι t := by
    dsimp only [d₀, u₀, t, θ]
    rw [eval₂_mul, eval₂_C, map_inv₀, eval₂_comp, eval₂_sub, eval₂_X, eval₂_one, mul_assoc]
  have hA0 := A0_monic_deg g
  have hB0 := B0_monic_deg g hg
  have hAZ_md := liftZ2_monic_deg hA0.1
  have hBZ_md := liftZ2_monic_deg hB0.1
  have hAZp_monic : AZp.Monic := hAZ_md.1.map (Int.castRingHom (Padic 2))
  have hBZp_monic : BZp.Monic := hBZ_md.1.map (Int.castRingHom (Padic 2))
  have hAZp_deg : AZp.natDegree = g / 2 := by rw [hAZ_md.1.natDegree_map, hAZ_md.2, hA0.2]
  have hBZp_deg : BZp.natDegree = if Even g then g / 2 - 1 else g / 2 := by
    rw [hBZ_md.1.natDegree_map, hBZ_md.2, hB0.2]
  have hAZp_coeff : ∀ j, ‖AZp.coeff j‖ ≤ 1 := fun j => by
    dsimp only [AZp]; rw [coeff_map]; exact norm_int_le_one _
  have hBZp_coeff : ∀ j, ‖BZp.coeff j‖ ≤ 1 := fun j => by
    dsimp only [BZp]; rw [coeff_map]; exact norm_int_le_one _
  have hAZ_ev := eval₂_monic_sub_pow hi ht_gt1 hAZp_monic hAZp_coeff
  have hBZ_ev := eval₂_monic_sub_pow hi ht_gt1 hBZp_monic hBZp_coeff
  have hAZ2_coeff : ∀ j, ‖(AZp ^ 2).coeff j‖ ≤ 1 := fun j => by
    rw [sq, coeff_mul]
    exact norm_sum_le_of_forall _ _ 1 (by norm_num) fun ij _ => by
      rw [norm_mul]
      exact (mul_le_mul (hAZp_coeff ij.1) (hAZp_coeff ij.2) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨hd₀_ne, hz_ne, ?_⟩
  by_cases heven : Even g
  · -- EVEN g = 2*m
    set m := g / 2
    have hg_eq : 2 * m = g := by rcases heven with ⟨k, rfl⟩; omega
    have hB_deg : BZp.natDegree = m - 1 := by rw [hBZp_deg]; simp only [heven, ite_true]
    have hAZ2_deg : (AZp ^ 2).natDegree = g := by rw [hAZp_monic.natDegree_pow, hAZp_deg, hg_eq]
    have hAZ2_g : (AZp ^ 2).coeff g = 1 := by rw [← hAZ2_deg]; exact (hAZp_monic.pow 2).leadingCoeff
    have hAB_g : (AZp * BZp).coeff g = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      have := natDegree_mul_le (p := AZp) (q := BZp)
      rw [hAZp_deg, hB_deg] at this; omega
    set c : Padic 2 := Qt.coeff g
    have hc_eq : c = (2 - (ε : Padic 2)) + 4 * Q2.coeff g := by
      have hc := congrArg (fun p : Polynomial (Padic 2) => p.coeff g) hQ_mod4
      change c = (C (2 - (ε : Padic 2)) * AZp ^ 2 + C 2 * AZp * BZp + C 4 * Q2).coeff g at hc
      rw [coeff_add, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_C_mul, hAZ2_g, hAB_g] at hc
      simpa using hc
    have hc_sub1 : ‖c - 1‖ ≤ (1 : ℝ) / 2 := by
      rw [hc_eq, show (2 - (ε : Padic 2)) + 4 * Q2.coeff g - 1 = (1 - (ε : Padic 2)) + 4 * Q2.coeff g by ring]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rcases hε with rfl | rfl
        · simp
        · rw [show (1 : Padic 2) - ((-1 : ℤ) : Padic 2) = 2 by push_cast; ring, norm_two_padic]
      · rw [norm_mul, norm_four_padic]; linarith [hQ2_norm g]
    have hc_norm : ‖c‖ = 1 := by
      rw [show c = (c - 1) + 1 by ring, norm_add_eq_max_of_norm_ne_norm]
      · rw [norm_one]; exact max_eq_right (hc_sub1.trans (by norm_num))
      · rw [norm_one]; exact ne_of_lt (lt_of_le_of_lt hc_sub1 (by norm_num))
    let Q2' : Polynomial (Padic 2) := Q2 - C (Q2.coeff g) * AZp ^ 2
    have hQ2'_deg : Q2'.natDegree ≤ g - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
      dsimp only [Q2']; rw [coeff_sub, coeff_C_mul]
      by_cases hjg : j = g
      · rw [hjg, hAZ2_g, mul_one, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (p := Q2) (by omega),
          coeff_eq_zero_of_natDegree_lt (p := AZp ^ 2) (by omega), mul_zero, sub_zero]
    have hQ2'_coeff : ∀ j, ‖Q2'.coeff j‖ ≤ 1 := fun j => by
      dsimp only [Q2']; rw [coeff_sub, coeff_C_mul, sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le (hQ2_norm j) ?_)
      rw [norm_neg, norm_mul]
      exact (mul_le_mul (hQ2_norm g) (hAZ2_coeff j) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have hQt_rew : Qt = C c * AZp ^ 2 + C 2 * AZp * BZp + C 4 * Q2' := by
      dsimp only [Q2']
      have hcC : C c = C (2 - (ε : Padic 2)) + C 4 * C (Q2.coeff g) := by
        rw [hc_eq, map_add, map_mul, map_ofNat]
      rw [hcC]; change Qt = _ at hQ_mod4; linear_combination hQ_mod4
    let S : K := (-5 : K) ^ m * AZp.eval₂ ι t
    have hS_ne : S ≠ 0 := mul_ne_zero (pow_ne_zero m h5_ne) hAZ_ne
    have hratio : d₀ / (S ^ 2 * z) - 1 =
        (2 * ((ι c)⁻¹ - 1) * (BZp.eval₂ ι t / AZp.eval₂ ι t) +
         2 * (BZp.eval₂ ι t / AZp.eval₂ ι t - Pz) +
         4 * (ι c)⁻¹ * (Q2'.eval₂ ι t / (AZp.eval₂ ι t) ^ 2)) / z := by
      have hQev : Qt.eval₂ ι t = ι c * (AZp.eval₂ ι t) ^ 2 + 2 * AZp.eval₂ ι t * BZp.eval₂ ι t +
          4 * Q2'.eval₂ ι t := by
        have := congrArg (Polynomial.eval₂ ι t) hQt_rew
        simpa [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, map_ofNat] using this
      have h5pow : ((-5 : K) ^ m) ^ 2 = (-5 : K) ^ g := by rw [← pow_mul, mul_comm m 2, hg_eq]
      have hιc_ne : ι c ≠ 0 := norm_pos_iff.mp (by rw [hι, hc_norm]; norm_num)
      have hd₀_eval' : d₀ = (-5 : K) ^ g * (ι c)⁻¹ * Qt.eval₂ ι t := hd₀_eval
      have hdS : d₀ / S ^ 2 = 1 + 2 * (ι c)⁻¹ * (BZp.eval₂ ι t / AZp.eval₂ ι t) +
          4 * (ι c)⁻¹ * (Q2'.eval₂ ι t / (AZp.eval₂ ι t) ^ 2) := by
        rw [hd₀_eval', hQev]; dsimp only [S]
        rw [mul_pow, h5pow]
        field_simp [h5_ne, hAZ_ne, hιc_ne]
      have h1 : d₀ / (S ^ 2 * z) - 1 = (d₀ / S ^ 2 - z) / z := by field_simp [hS_ne, hz_ne]
      rw [h1, hdS]
      change (1 + 2 * (ι c)⁻¹ * (BZp.eval₂ ι t / AZp.eval₂ ι t) +
        4 * (ι c)⁻¹ * (Q2'.eval₂ ι t / (AZp.eval₂ ι t) ^ 2) - (1 + 2 * Pz)) / z = _
      ring
    have hnear : ‖d₀ / (S ^ 2 * z) - 1‖ < (1 : ℝ) / 4 := by
      rw [hratio, norm_div, hz_norm, div_one]
      have hba_norm : ‖BZp.eval₂ ι t / AZp.eval₂ ι t‖ = ‖w‖ ^ 2 := by
        rw [norm_div, hBZ_ev.2, hAZ_ev.2, hB_deg, hAZp_deg]
        have hm1 : 1 ≤ m := by omega
        have hpow : ‖t‖ ^ m = ‖t‖ ^ (m - 1) * ‖t‖ := by
          rw [← pow_succ, show m - 1 + 1 = m by omega]
        rw [hpow, div_mul_eq_div_div,
          div_self (pow_ne_zero _ (ne_of_gt (lt_trans (by norm_num) ht_gt1))), one_div, ht_norm, inv_inv]
      have hcinv_sub : ‖(ι c)⁻¹ - 1‖ ≤ (1 : ℝ) / 2 := by
        have hιc_ne : ι c ≠ 0 := norm_pos_iff.mp (by rw [hι, hc_norm]; norm_num)
        rw [show (ι c)⁻¹ - 1 = (1 - ι c) / ι c by field_simp [hιc_ne], norm_div, hι, hc_norm, div_one,
          show (1 : K) - ι c = ι (1 - c) by rw [map_sub, map_one], hι, norm_sub_rev]
        exact hc_sub1
      have h1 : ‖2 * ((ι c)⁻¹ - 1) * (BZp.eval₂ ι t / AZp.eval₂ ι t)‖ < (1 : ℝ) / 4 := by
        rw [norm_mul, norm_mul, h2K, hba_norm]
        have hw2_lt1 : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega)
        have h12 : ((1 : ℝ) / 2) * ‖(ι c)⁻¹ - 1‖ ≤ (1 : ℝ) / 4 := by linarith
        calc ((1 : ℝ) / 2) * ‖(ι c)⁻¹ - 1‖ * ‖w‖ ^ 2
            ≤ ((1 : ℝ) / 4) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right h12 (by positivity)
          _ < ((1 : ℝ) / 4) * 1 := mul_lt_mul_of_pos_left hw2_lt1 (by norm_num)
          _ = (1 : ℝ) / 4 := mul_one _
      have h2 : ‖2 * (BZp.eval₂ ι t / AZp.eval₂ ι t - Pz)‖ < (1 : ℝ) / 4 := by
        rw [norm_mul, h2K]
        have hba := hba_even heven
        calc ((1 : ℝ) / 2) * ‖BZp.eval₂ ι t / AZp.eval₂ ι t - Pz‖
            ≤ ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ‖w‖) := mul_le_mul_of_nonneg_left hba (by norm_num)
          _ = ((1 : ℝ) / 4) * ‖w‖ := by ring
          _ < ((1 : ℝ) / 4) * 1 := mul_lt_mul_of_pos_left hw_lt1 (by norm_num)
          _ = (1 : ℝ) / 4 := mul_one _
      have h3 : ‖4 * (ι c)⁻¹ * (Q2'.eval₂ ι t / (AZp.eval₂ ι t) ^ 2)‖ < (1 : ℝ) / 4 := by
        rw [norm_mul, norm_mul, h4K, norm_inv, hι, hc_norm, inv_one, mul_one,
          norm_div, norm_pow, hAZ_ev.2, hAZp_deg, ← pow_mul, mul_comm m 2, hg_eq]
        have hQ2'_ev := eval₂_norm_le_of_deg_le hi (by norm_num : (0 : ℝ) ≤ 1) ht_gt1.le hQ2'_deg hQ2'_coeff
        rw [one_mul] at hQ2'_ev
        have hdiv : ‖Q2'.eval₂ ι t‖ / ‖t‖ ^ g ≤ ‖w‖ ^ 2 := by
          calc ‖Q2'.eval₂ ι t‖ / ‖t‖ ^ g ≤ ‖t‖ ^ (g - 1) / ‖t‖ ^ g :=
                div_le_div_of_nonneg_right hQ2'_ev (by positivity)
            _ = ‖t‖⁻¹ := by
                have hpow : ‖t‖ ^ g = ‖t‖ ^ (g - 1) * ‖t‖ := by
                  rw [← pow_succ, show g - 1 + 1 = g by omega]
                rw [hpow, div_mul_eq_div_div,
                  div_self (pow_ne_zero _ (ne_of_gt (lt_trans (by norm_num) ht_gt1))), one_div]
            _ = ‖w‖ ^ 2 := by rw [ht_norm, inv_inv]
        have hw2_lt1 : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega)
        calc ((1 : ℝ) / 4) * (‖Q2'.eval₂ ι t‖ / ‖t‖ ^ g)
            ≤ ((1 : ℝ) / 4) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv (by norm_num)
          _ < ((1 : ℝ) / 4) * 1 := mul_lt_mul_of_pos_left hw2_lt1 (by norm_num)
          _ = (1 : ℝ) / 4 := mul_one _
      exact lt_of_le_of_lt (norm_add_le_max _ _)
        (max_lt (lt_of_le_of_lt (norm_add_le_max _ _) (max_lt h1 h2)) h3)
    obtain ⟨r, hr⟩ := nearSquare h2K _ hnear
    refine ⟨S * r, ?_⟩
    have h1 : d₀ / z = S ^ 2 * (d₀ / (S ^ 2 * z)) := by field_simp [hS_ne, hz_ne]
    rw [h1, hr]; ring
  · -- ODD g = 2*m + 1
    have hmod2 : g % 2 = 1 := by rw [Nat.even_iff] at heven; omega
    set m := g / 2
    have hg_eq : 2 * m + 1 = g := by omega
    have hB_deg : BZp.natDegree = m := by rw [hBZp_deg]; simp only [heven, ite_false]
    have hAZ2_deg : (AZp ^ 2).natDegree = g - 1 := by
      rw [hAZp_monic.natDegree_pow, hAZp_deg]; omega
    have hAZ2_lc : (AZp ^ 2).coeff (g - 1) = 1 := by
      rw [← hAZ2_deg]; exact (hAZp_monic.pow 2).leadingCoeff
    have hAB_deg : (AZp * BZp).natDegree = g - 1 := by
      rw [hAZp_monic.natDegree_mul hBZp_monic, hAZp_deg, hB_deg]; omega
    have hAB_lc : (AZp * BZp).coeff (g - 1) = 1 := by
      rw [← hAB_deg]; exact (hAZp_monic.mul hBZp_monic).leadingCoeff
    obtain ⟨hqg_norm, hmod8⟩ := hodd_mod8 heven
    set qg : Padic 2 := Qt.coeff g / 4
    have h4p_ne : (4 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_four_padic]; norm_num)
    have hQt_g_eq : Qt.coeff g = 4 * qg := by dsimp only [qg]; rw [mul_div_cancel₀ _ h4p_ne]
    have hqg_ne_padic : qg ≠ 0 := norm_pos_iff.mp (by rw [hqg_norm]; norm_num)
    have hιqg_norm : ‖ι qg‖ = 1 := by rw [hι, hqg_norm]
    have hιqg_ne : ι qg ≠ 0 := norm_pos_iff.mp (by rw [hιqg_norm]; norm_num)
    have hQt_gm1_eq : Qt.coeff (g - 1) = (4 - (ε : Padic 2)) + 4 * Q2.coeff (g - 1) := by
      have hc := congrArg (fun p : Polynomial (Padic 2) => p.coeff (g - 1)) hQ_mod4
      change Qt.coeff (g - 1) =
        (C (2 - (ε : Padic 2)) * AZp ^ 2 + C 2 * AZp * BZp + C 4 * Q2).coeff (g - 1) at hc
      rw [coeff_add, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_C_mul, hAZ2_lc, hAB_lc] at hc
      linear_combination hc
    have hQt_gm1_sub1 : ‖Qt.coeff (g - 1) - 1‖ ≤ (1 : ℝ) / 2 := by
      rw [hQt_gm1_eq, show (4 - (ε : Padic 2)) + 4 * Q2.coeff (g - 1) - 1 =
        (3 - (ε : Padic 2)) + 4 * Q2.coeff (g - 1) by ring]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rcases hε with rfl | rfl
        · rw [show (3 : Padic 2) - ((1 : ℤ) : Padic 2) = 2 by push_cast; ring, norm_two_padic]
        · rw [show (3 : Padic 2) - ((-1 : ℤ) : Padic 2) = 4 by push_cast; ring, norm_four_padic]; norm_num
      · rw [norm_mul, norm_four_padic]; linarith [hQ2_norm (g - 1)]
    have hqg_add5 : ‖-5 - ι qg‖ ≤ (1 : ℝ) / 2 := by
      have hq1 : ‖qg - 1‖ ≤ (1 : ℝ) / 2 := by
        rw [show qg - 1 = (Qt.coeff (g - 1) + qg) - (Qt.coeff (g - 1) - 1) - 2 by ring, sub_eq_add_neg]
        refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg, norm_two_padic]))
        rw [sub_eq_add_neg]
        exact (norm_add_le_max _ _).trans (max_le (hmod8.trans (by norm_num)) (by rw [norm_neg]; exact hQt_gm1_sub1))
      rw [show (-5 : K) - ι qg = ι (-6 - (qg - 1)) by
        rw [map_sub, map_sub, map_neg, map_ofNat, map_one]; ring, hι, sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact hq1))
      have h3 : ‖((-3 : ℤ) : Padic 2)‖ ≤ 1 := norm_int_le_one (-3)
      rw [show (-6 : Padic 2) = 2 * ((-3 : ℤ) : Padic 2) by norm_num, norm_mul, norm_two_padic]
      exact mul_le_of_le_one_right (by norm_num) h3
    -- Decompose Qt = C (4 * qg) * X ^ g + C (Qt.coeff (g - 1) - 2) * AZp ^ 2 + C 2 * AZp * BZp + C 4 * Q2'
    let Q2' : Polynomial (Padic 2) := Q2 - C qg * X ^ g - C (Q2.coeff (g - 1)) * AZp ^ 2
    have hQ2_g_eq : Q2.coeff g = qg := by
      have hc := congrArg (fun p : Polynomial (Padic 2) => p.coeff g) hQ_mod4
      change Qt.coeff g = (C (2 - (ε : Padic 2)) * AZp ^ 2 + C 2 * AZp * BZp + C 4 * Q2).coeff g at hc
      rw [coeff_add, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (p := AZp ^ 2) (by omega),
        coeff_eq_zero_of_natDegree_lt (p := AZp * BZp) (by omega), hQt_g_eq] at hc
      apply mul_left_cancel₀ h4p_ne; linear_combination -hc
    have hQ2'_coeff : ∀ j, ‖Q2'.coeff j‖ ≤ 1 := fun j => by
      dsimp only [Q2']; rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow,
        sub_eq_add_neg, sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (norm_add_le_max _ _).trans (max_le (hQ2_norm j) ?_)
        rw [norm_neg, norm_mul]; split_ifs
        · rw [hqg_norm, norm_one, mul_one]
        · simp
      · rw [norm_neg, norm_mul]
        exact (mul_le_mul (hQ2_norm (g - 1)) (hAZ2_coeff j) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have hQ2'_high : ∀ j, g - 1 ≤ j → Q2'.coeff j = 0 := by
      intro j hj
      dsimp only [Q2']; rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow]
      by_cases hjg : j = g
      · rw [hjg, hQ2_g_eq]; simp only [ite_true]
        rw [mul_one, coeff_eq_zero_of_natDegree_lt (p := AZp ^ 2) (by omega), mul_zero, sub_self, sub_zero]
      · by_cases hjm : j = g - 1
        · rw [hjm]; simp only [show g - 1 ≠ g by omega, ite_false]
          rw [mul_zero, sub_zero, hAZ2_lc, mul_one, sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt (p := Q2) (by omega)]
          simp only [hjg, ite_false]
          rw [mul_zero, sub_zero, coeff_eq_zero_of_natDegree_lt (p := AZp ^ 2) (by omega), mul_zero, sub_zero]
    have hQ2'_ev_div : ‖Q2'.eval₂ ι t / (AZp.eval₂ ι t) ^ 2‖ ≤ ‖w‖ ^ 2 := by
      by_cases hg1 : g = 1
      · have h0 : Q2' = 0 := by ext j; rw [coeff_zero]; exact hQ2'_high j (by omega)
        rw [h0, eval₂_zero, zero_div, norm_zero]; positivity
      · have hdeg : Q2'.natDegree ≤ g - 2 := by
          rw [natDegree_le_iff_coeff_eq_zero]; intro j hj; exact hQ2'_high j (by omega)
        have hle := eval₂_norm_le_of_deg_le hi (by norm_num : (0 : ℝ) ≤ 1) ht_gt1.le hdeg hQ2'_coeff
        rw [one_mul] at hle
        rw [norm_div, norm_pow, hAZ_ev.2, hAZp_deg, ← pow_mul, mul_comm m 2]
        calc ‖Q2'.eval₂ ι t‖ / ‖t‖ ^ (2 * m)
            ≤ ‖t‖ ^ (g - 2) / ‖t‖ ^ (2 * m) := div_le_div_of_nonneg_right hle (by positivity)
          _ = ‖t‖⁻¹ := by
              rw [show 2 * m = (g - 2) + 1 by omega, pow_succ, div_mul_eq_div_div,
                div_self (pow_ne_zero _ (ne_of_gt (lt_trans (by norm_num) ht_gt1))), one_div]
          _ = ‖w‖ ^ 2 := by rw [ht_norm, inv_inv]
    have hQt_rew : Qt = C (4 * qg) * X ^ g + C (Qt.coeff (g - 1) - 2) * AZp ^ 2 +
        C 2 * AZp * BZp + C 4 * Q2' := by
      dsimp only [Q2']
      have hC_gm1 : C (Qt.coeff (g - 1) - 2) = C (2 - (ε : Padic 2)) + C 4 * C (Q2.coeff (g - 1)) := by
        rw [hQt_gm1_eq, ← map_mul, ← map_add]; congr 1; ring
      have hC4qg : C (4 * qg) = C 4 * C qg := by rw [map_mul, map_ofNat]
      rw [hC_gm1, hC4qg]; change Qt = _ at hQ_mod4; linear_combination hQ_mod4
    -- Estimate ‖4 * qg * t ^ g / AZp(t)^2 - 4 * qg * t‖ < 1 / 4
    have htg_div : ‖(4 : K) * ι qg * t ^ g / (AZp.eval₂ ι t) ^ 2 - 4 * ι qg * t‖ < (1 : ℝ) / 4 := by
      have h1 : (4 : K) * ι qg * t ^ g / (AZp.eval₂ ι t) ^ 2 - 4 * ι qg * t =
          -(4 * ι qg * t * (2 * t ^ m * (AZp.eval₂ ι t - t ^ m) + (AZp.eval₂ ι t - t ^ m) ^ 2)) /
          (AZp.eval₂ ι t) ^ 2 := by
        set tm : K := t ^ m
        have htpow : t ^ g = t * tm ^ 2 := by
          dsimp only [tm]; rw [← pow_mul, mul_comm m 2, ← pow_succ', hg_eq]
        rw [htpow]
        field_simp [hAZ_ne]; ring
      rw [h1, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, h4K, hιqg_norm, mul_one,
        norm_pow, hAZ_ev.2, hAZp_deg, ← pow_mul, mul_comm m 2]
      have hRA : ‖AZp.eval₂ ι t - t ^ m‖ ≤ ‖t‖ ^ m / ‖t‖ := by simpa [hAZp_deg] using hAZ_ev.1
      have hterm_a : ‖2 * t ^ m * (AZp.eval₂ ι t - t ^ m)‖ ≤ ((1 : ℝ) / 2) * (‖t‖ ^ (2 * m) / ‖t‖) := by
        rw [norm_mul, norm_mul, h2K, norm_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc ‖t‖ ^ m * ‖AZp.eval₂ ι t - t ^ m‖
            ≤ ‖t‖ ^ m * (‖t‖ ^ m / ‖t‖) := mul_le_mul_of_nonneg_left hRA (by positivity)
          _ = ‖t‖ ^ (2 * m) / ‖t‖ := by rw [mul_div_assoc', ← pow_add, two_mul]
      have hterm_b : ‖(AZp.eval₂ ι t - t ^ m) ^ 2‖ ≤ ‖t‖ ^ (2 * m) / ‖t‖ ^ 2 := by
        rw [norm_pow]
        calc ‖AZp.eval₂ ι t - t ^ m‖ ^ 2
            ≤ (‖t‖ ^ m / ‖t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hRA 2
          _ = ‖t‖ ^ (2 * m) / ‖t‖ ^ 2 := by rw [div_pow, ← pow_mul, mul_comm m 2]
      have ht_pos : 0 < ‖t‖ := lt_trans (by norm_num) ht_gt1
      have hsum_lt : ‖2 * t ^ m * (AZp.eval₂ ι t - t ^ m) + (AZp.eval₂ ι t - t ^ m) ^ 2‖ <
          ‖t‖ ^ (2 * m) / ‖t‖ := by
        refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt hterm_a (by
            have hpos : 0 < ‖t‖ ^ (2 * m) / ‖t‖ := div_pos (pow_pos ht_pos _) ht_pos
            linarith)
        · exact lt_of_le_of_lt hterm_b (by
            rw [sq, ← div_div]
            exact div_lt_self (div_pos (pow_pos ht_pos _) ht_pos) ht_gt1)
      calc ((1 : ℝ) / 4) * ‖t‖ * ‖2 * t ^ m * (AZp.eval₂ ι t - t ^ m) + (AZp.eval₂ ι t - t ^ m) ^ 2‖ /
            ‖t‖ ^ (2 * m)
          < ((1 : ℝ) / 4) * ‖t‖ * (‖t‖ ^ (2 * m) / ‖t‖) / ‖t‖ ^ (2 * m) :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsum_lt (by positivity)) (pow_pos ht_pos _)
        _ = (1 : ℝ) / 4 := by field_simp [ne_of_gt ht_pos]
    -- Define S = ((-5)^m / 2) * AZp(t) * (1 + w^(2*g))
    let S : K := ((-5 : K) ^ m / 2) * AZp.eval₂ ι t * (1 + w ^ (2 * g))
    have h1w2g_norm : ‖(1 : K) + w ^ (2 * g)‖ = 1 := by
      have hlt : ‖w ^ (2 * g)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega)
      rw [norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ne_of_gt hlt),
        norm_one, max_eq_left hlt.le]
    have h1w2g_ne : (1 : K) + w ^ (2 * g) ≠ 0 := norm_pos_iff.mp (by rw [h1w2g_norm]; norm_num)
    have hS_ne : S ≠ 0 :=
      mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero m h5_ne) h2_ne) hAZ_ne) h1w2g_ne
    have hw4g_eq : (4 : K) * (w ^ 2)⁻¹ = w ^ (4 * g) := by
      have h4w : (4 : K) = w ^ (4 * g + 2) := by
        calc (4 : K) = 2 ^ 2 := by norm_num
          _ = (w ^ (2 * g + 1)) ^ 2 := by rw [hw]
          _ = w ^ (4 * g + 2) := by rw [← pow_mul]; congr 1; ring
      rw [h4w, pow_add]; field_simp [hw_ne]
    have h4t_eq : (-5 : K) / ι qg * (4 * ι qg * t) = 5 * w ^ (4 * g) + 20 := by
      have ht_val : t = -(w ^ 2)⁻¹ - 1 := rfl
      calc (-5 : K) / ι qg * (4 * ι qg * t) = (-5 : K) * (4 * (-(w ^ 2)⁻¹ - 1)) := by
            rw [ht_val]; field_simp [hιqg_ne]
        _ = 5 * (4 * (w ^ 2)⁻¹) + 20 := by ring
        _ = 5 * w ^ (4 * g) + 20 := by rw [hw4g_eq]
    have hmain_id : (-5 : K) / ι qg * (Qt.eval₂ ι t / (AZp.eval₂ ι t) ^ 2) - (1 + w ^ (2 * g)) ^ 2 * z =
        ((-5 : K) / ι qg) * (4 * ι qg * t ^ g / (AZp.eval₂ ι t) ^ 2 - 4 * ι qg * t) +
        (24 - (5 : K) / ι qg * (ι (Qt.coeff (g - 1)) + ι qg)) +
        4 * w ^ (4 * g) +
        2 * ((-5 - ι qg) / ι qg) * (BZp.eval₂ ι t / AZp.eval₂ ι t - 1) +
        2 * ((BZp.eval₂ ι t / AZp.eval₂ ι t - 1) - Pz + w ^ (2 * g)) -
        4 * w ^ (2 * g) -
        4 * w ^ (2 * g) * Pz -
        2 * w ^ (4 * g) * Pz +
        ((-5 : K) / ι qg) * (4 * (Q2'.eval₂ ι t / (AZp.eval₂ ι t) ^ 2)) := by
      have hQev : Qt.eval₂ ι t = 4 * ι qg * t ^ g + (ι (Qt.coeff (g - 1)) - 2) * (AZp.eval₂ ι t) ^ 2 +
          2 * AZp.eval₂ ι t * BZp.eval₂ ι t + 4 * Q2'.eval₂ ι t := by
        have := congrArg (Polynomial.eval₂ ι t) hQt_rew
        simpa [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, map_mul, map_sub, map_ofNat] using this
      have hQdiv : Qt.eval₂ ι t / (AZp.eval₂ ι t) ^ 2 =
          4 * ι qg * t ^ g / (AZp.eval₂ ι t) ^ 2 +
          ι (Qt.coeff (g - 1)) +
          2 * (BZp.eval₂ ι t / AZp.eval₂ ι t - 1) +
          4 * (Q2'.eval₂ ι t / (AZp.eval₂ ι t) ^ 2) := by
        rw [hQev]; field_simp [hAZ_ne]; ring
      have hz_val : z = 1 + 2 * Pz := rfl
      have hw_sq : (w ^ (2 * g)) ^ 2 = w ^ (4 * g) := by rw [← pow_mul]; congr 1; ring
      rw [hQdiv, hz_val]
      have hstep : (-5 : K) / ι qg * (4 * ι qg * t ^ g / (AZp.eval₂ ι t) ^ 2) =
          (-5 : K) / ι qg * (4 * ι qg * t ^ g / (AZp.eval₂ ι t) ^ 2 - 4 * ι qg * t) +
          (5 * w ^ (4 * g) + 20) := by
        rw [mul_sub, h4t_eq]; ring
      have hcoef : (-5 : K) / ι qg = 1 + (-5 - ι qg) / ι qg := by field_simp [hιqg_ne]; ring
      have h5q : (-5 : K) / ι qg * ι qg = -5 := by field_simp [hιqg_ne]
      calc (-5 : K) / ι qg * (4 * ι qg * t ^ g / (AZp.eval₂ ι t) ^ 2 + ι (Qt.coeff (g - 1)) +
              2 * (BZp.eval₂ ι t / AZp.eval₂ ι t - 1) + 4 * (Q2'.eval₂ ι t / (AZp.eval₂ ι t) ^ 2)) -
            (1 + w ^ (2 * g)) ^ 2 * (1 + 2 * Pz)
          = (-5 : K) / ι qg * (4 * ι qg * t ^ g / (AZp.eval₂ ι t) ^ 2 - 4 * ι qg * t) +
            (5 * w ^ (4 * g) + 20) +
            (-5 : K) / ι qg * ι (Qt.coeff (g - 1)) +
            (1 + (-5 - ι qg) / ι qg) * (2 * (BZp.eval₂ ι t / AZp.eval₂ ι t - 1)) +
            (-5 : K) / ι qg * (4 * (Q2'.eval₂ ι t / (AZp.eval₂ ι t) ^ 2)) -
            (1 + 2 * w ^ (2 * g) + w ^ (4 * g)) * (1 + 2 * Pz) := by
              rw [mul_add, mul_add, mul_add, hstep, ← hcoef]
              linear_combination (1 + 2 * Pz) * hw_sq
        _ = _ := by linear_combination -h5q
    have hmain_lt : ‖(-5 : K) / ι qg * (Qt.eval₂ ι t / (AZp.eval₂ ι t) ^ 2) -
        (1 + w ^ (2 * g)) ^ 2 * z‖ < (1 : ℝ) / 4 := by
      rw [hmain_id]
      have h5q_norm : ‖(-5 : K) / ι qg‖ = 1 := by rw [norm_div, norm_neg, h5K, hιqg_norm, div_one]
      have h5q_pos_norm : ‖(5 : K) / ι qg‖ = 1 := by rw [norm_div, h5K, hιqg_norm, div_one]
      have hw4g_le : ‖w ^ (4 * g)‖ ≤ ((1 : ℝ) / 2) * ‖w‖ := by
        rw [norm_pow]
        calc ‖w‖ ^ (4 * g) ≤ ‖w‖ ^ (2 * g + 2) :=
              pow_le_pow_of_le_one (norm_nonneg w) hw_lt1.le (by omega)
          _ = ((1 : ℝ) / 2) * ‖w‖ := by rw [pow_succ, hwl]
      have hw2g_lt1 : ‖w ^ (2 * g)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega)
      have hw2_lt1 : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega)
      have hb1 : ‖((-5 : K) / ι qg) * (4 * ι qg * t ^ g / (AZp.eval₂ ι t) ^ 2 - 4 * ι qg * t)‖ <
          (1 : ℝ) / 4 := by rw [norm_mul, h5q_norm, one_mul]; exact htg_div
      have hb2 : ‖24 - (5 : K) / ι qg * (ι (Qt.coeff (g - 1)) + ι qg)‖ < (1 : ℝ) / 4 := by
        have h24 : ‖(24 : K)‖ ≤ (1 : ℝ) / 8 := by
          have h3 : ‖((3 : ℤ) : Padic 2)‖ ≤ 1 := norm_int_le_one 3
          rw [show (24 : K) = 8 * ι ((3 : ℤ) : Padic 2) by rw [map_intCast]; norm_num, norm_mul, h8K, hι]
          exact mul_le_of_le_one_right (by norm_num) h3
        have hsum : ‖(5 : K) / ι qg * (ι (Qt.coeff (g - 1)) + ι qg)‖ ≤ (1 : ℝ) / 8 := by
          rw [norm_mul, h5q_pos_norm, one_mul, ← map_add, hι]; exact hmod8
        rw [sub_eq_add_neg]
        exact lt_of_le_of_lt ((norm_add_le_max _ _).trans (max_le h24 (by rw [norm_neg]; exact hsum))) (by norm_num)
      have hb3 : ‖4 * w ^ (4 * g)‖ < (1 : ℝ) / 4 := by
        rw [norm_mul, h4K]
        have : ‖w ^ (4 * g)‖ < 1 := lt_of_le_of_lt hw4g_le (by linarith)
        linarith
      have hb4 : ‖2 * ((-5 - ι qg) / ι qg) * (BZp.eval₂ ι t / AZp.eval₂ ι t - 1)‖ < (1 : ℝ) / 4 := by
        have hu_le : ‖BZp.eval₂ ι t / AZp.eval₂ ι t - 1‖ ≤ ‖w‖ ^ 2 := by
          rw [show BZp.eval₂ ι t / AZp.eval₂ ι t - 1 =
            ((BZp.eval₂ ι t - t ^ m) - (AZp.eval₂ ι t - t ^ m)) / AZp.eval₂ ι t by
            field_simp [hAZ_ne]; ring]
          rw [norm_div, hAZ_ev.2, hAZp_deg, sub_eq_add_neg]
          have h1 : ‖BZp.eval₂ ι t - t ^ m‖ ≤ ‖t‖ ^ m / ‖t‖ := by simpa [hB_deg] using hBZ_ev.1
          have h2 : ‖AZp.eval₂ ι t - t ^ m‖ ≤ ‖t‖ ^ m / ‖t‖ := by simpa [hAZp_deg] using hAZ_ev.1
          have hnum := (norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact h2))
          calc ‖(BZp.eval₂ ι t - t ^ m) + -(AZp.eval₂ ι t - t ^ m)‖ / ‖t‖ ^ m
              ≤ (‖t‖ ^ m / ‖t‖) / ‖t‖ ^ m := div_le_div_of_nonneg_right hnum (by positivity)
            _ = ‖w‖ ^ 2 := by
                rw [div_right_comm, div_self (pow_ne_zero _ (ne_of_gt (lt_trans (by norm_num) ht_gt1))),
                  one_div, ht_norm, inv_inv]
        rw [norm_mul, norm_mul, h2K, norm_div, hιqg_norm, div_one]
        have h12 : ((1 : ℝ) / 2) * ‖-5 - ι qg‖ ≤ (1 : ℝ) / 4 := by linarith
        calc ((1 : ℝ) / 2) * ‖-5 - ι qg‖ * ‖BZp.eval₂ ι t / AZp.eval₂ ι t - 1‖
            ≤ ((1 : ℝ) / 4) * ‖w‖ ^ 2 := mul_le_mul h12 hu_le (norm_nonneg _) (by norm_num)
          _ < ((1 : ℝ) / 4) * 1 := mul_lt_mul_of_pos_left hw2_lt1 (by norm_num)
          _ = (1 : ℝ) / 4 := mul_one _
      have hb5 : ‖2 * ((BZp.eval₂ ι t / AZp.eval₂ ι t - 1) - Pz + w ^ (2 * g))‖ < (1 : ℝ) / 4 := by
        rw [norm_mul, h2K]
        have hba := hba_odd heven
        calc ((1 : ℝ) / 2) * ‖(BZp.eval₂ ι t / AZp.eval₂ ι t - 1) - Pz + w ^ (2 * g)‖
            ≤ ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ‖w‖) := mul_le_mul_of_nonneg_left hba (by norm_num)
          _ = ((1 : ℝ) / 4) * ‖w‖ := by ring
          _ < ((1 : ℝ) / 4) * 1 := mul_lt_mul_of_pos_left hw_lt1 (by norm_num)
          _ = (1 : ℝ) / 4 := mul_one _
      have hb6 : ‖4 * w ^ (2 * g)‖ < (1 : ℝ) / 4 := by rw [norm_mul, h4K]; linarith
      have hb7 : ‖4 * w ^ (2 * g) * Pz‖ < (1 : ℝ) / 4 := by
        rw [norm_mul, norm_mul, h4K]
        have hlt : ‖w ^ (2 * g)‖ * ‖Pz‖ < 1 :=
          calc ‖w ^ (2 * g)‖ * ‖Pz‖ ≤ ‖w ^ (2 * g)‖ * 1 :=
                mul_le_mul_of_nonneg_left (hPz_le.trans hw2_lt1.le) (norm_nonneg _)
            _ < 1 * 1 := by linarith
            _ = 1 := mul_one 1
        linarith
      have hb8 : ‖2 * w ^ (4 * g) * Pz‖ < (1 : ℝ) / 4 := by
        rw [norm_mul, norm_mul, h2K]
        have h1 : ‖w ^ (4 * g)‖ * ‖Pz‖ ≤ ((1 : ℝ) / 2) * ‖w‖ * ‖w‖ ^ 2 :=
          mul_le_mul hw4g_le hPz_le (norm_nonneg _) (by positivity)
        have hw3 : ‖w‖ * ‖w‖ ^ 2 < 1 := by
          rw [← pow_succ']; exact pow_lt_one₀ (norm_nonneg w) hw_lt1 (by omega)
        linarith
      have hb9 : ‖((-5 : K) / ι qg) * (4 * (Q2'.eval₂ ι t / (AZp.eval₂ ι t) ^ 2))‖ < (1 : ℝ) / 4 := by
        rw [norm_mul, h5q_norm, one_mul, norm_mul, h4K]
        calc ((1 : ℝ) / 4) * ‖Q2'.eval₂ ι t / (AZp.eval₂ ι t) ^ 2‖
            ≤ ((1 : ℝ) / 4) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hQ2'_ev_div (by norm_num)
          _ < ((1 : ℝ) / 4) * 1 := mul_lt_mul_of_pos_left hw2_lt1 (by norm_num)
          _ = (1 : ℝ) / 4 := mul_one _
      refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ hb9)
      rw [sub_eq_add_neg]; refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ (by rw [norm_neg]; exact hb8))
      rw [sub_eq_add_neg]; refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ (by rw [norm_neg]; exact hb7))
      rw [sub_eq_add_neg]; refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ (by rw [norm_neg]; exact hb6))
      refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ hb5)
      refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ hb4)
      refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ hb3)
      exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt hb1 hb2)
    have hnear : ‖d₀ / (S ^ 2 * z) - 1‖ < (1 : ℝ) / 4 := by
      have hrat : d₀ / (S ^ 2 * z) - 1 =
          ((-5 : K) / ι qg * (Qt.eval₂ ι t / (AZp.eval₂ ι t) ^ 2) - (1 + w ^ (2 * g)) ^ 2 * z) /
          ((1 + w ^ (2 * g)) ^ 2 * z) := by
        have hdS : d₀ / S ^ 2 =
            (-5 : K) / ι qg * (Qt.eval₂ ι t / (AZp.eval₂ ι t) ^ 2) / (1 + w ^ (2 * g)) ^ 2 := by
          rw [hd₀_eval, hQt_g_eq, map_mul, map_ofNat]
          dsimp only [S]
          have h5pow : (-5 : K) ^ g = (-5 : K) * ((-5 : K) ^ m) ^ 2 := by
            rw [← pow_mul, mul_comm m 2, ← pow_succ', hg_eq]
          have h4_ne : (4 : K) ≠ 0 := norm_pos_iff.mp (by rw [h4K]; norm_num)
          rw [h5pow]
          field_simp [h5_ne, h2_ne, h4_ne, hAZ_ne, h1w2g_ne, hιqg_ne]
          ring
        have h1 : d₀ / (S ^ 2 * z) - 1 = (d₀ / S ^ 2 - z) / z := by field_simp [hS_ne, hz_ne]
        rw [h1, hdS]
        field_simp [h1w2g_ne, hz_ne]
      rw [hrat, norm_div, norm_mul, norm_pow, h1w2g_norm, one_pow, hz_norm, mul_one, div_one]
      exact hmain_lt
    obtain ⟨r, hr⟩ := nearSquare h2K _ hnear
    refine ⟨S * r, ?_⟩
    have h1 : d₀ / z = S ^ 2 * (d₀ / (S ^ 2 * z)) := by field_simp [hS_ne, hz_ne]
    rw [h1, hr]; ring

end Conjectures.Erdos.Stoll86HalfDescentAux

end

open Conjectures.Erdos.Stoll86HalfDescent.Hensel in
open Conjectures.Erdos.Stoll86HalfDescent.Compare in
open Conjectures.Erdos.Stoll86HalfDescentAux in
theorem Conjectures.Erdos.Stoll86HalfDescent : (by
  classical
  exact
    ∀ g : ℕ, 1 ≤ g →
    let l := 2*g+1
    ∀ (K : Type) [NormedField K] [CompleteSpace K] [IsUltrametricDist K],
    ∀ (ι : Padic 2 →+* K), Isometry ι →
    ∀ w : K, w^l = 2 →
    let z := 1 + 2 * ∑ j ∈ Finset.range g,
      if Even (padicValNat 2 (j+1)) then w^(2*(j+1)) else (0 : K)
    let X := (Polynomial.X : Polynomial (Padic 2))
    let C := Polynomial.C (R := Padic 2)
    let f := 5*(4*X^l+1)
    let F := (Polynomial.X : Polynomial (Polynomial (Padic 2)))^2 - Polynomial.C f
    let I := fun (u v : Polynomial (Padic 2)) =>
      Ideal.span ({AdjoinRoot.of F u, AdjoinRoot.root F - AdjoinRoot.of F v} : Set (AdjoinRoot F))
    ∀ x : Padic 2, (x = 1+4 ∨ x = 1-4) →
    let good := fun y : Padic 2 => 5*y^2 = 4*x^l+1 ∧ ‖y-1‖ ≤ (1:ℝ)/4
    let half := fun (y : Padic 2) (u v : Polynomial (Padic 2)) =>
      u.Monic ∧ u.natDegree ≤ g ∧ v.natDegree < u.natDegree ∧ u ∣ f - v^2 ∧
      Submodule.IsPrincipal ((I u v)^2 * I (X-C x) (C (-5*y)) * I (X-1) (C 5))
    ∀ y u v, good y → half y u v →
    let d := (-5 : K)^u.natDegree * Polynomial.eval₂ ι (-(w^2)⁻¹) u
    d ≠ 0 ∧ z ≠ 0 ∧ IsSquare (d / z)) := by
  classical
  intro g hg
  dsimp only
  intro K _ _ _ ι hi w hw x hx y u v hgood hhalf
  let ε : ℤ := if x = 1 + 4 then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
  have hx_eq : x = 1 + 4 * (ε : Padic 2) := by
    rcases hx with hx1 | hx2
    · dsimp only [ε]; simp only [hx1, ite_true]; norm_num
    · by_cases heq : x = 1 + 4
      · dsimp only [ε]; simp only [heq, ite_true]; norm_num
      · dsimp only [ε]; simp only [heq, ite_false]; rw [hx2]; norm_num
  have hx_ne1 : x ≠ 1 := by
    intro h1
    rcases hx with h4 | h4
    · have : (4 : Padic 2) = 0 := by linear_combination h1 - h4
      exact norm_pos_iff.mp (by rw [norm_four_padic]; norm_num) this
    · have : (4 : Padic 2) = 0 := by linear_combination h4 - h1
      exact norm_pos_iff.mp (by rw [norm_four_padic]; norm_num) this
  obtain ⟨Qt, Rtt, Q2, hQt_deg, _, hQ2_deg, hQt_norm, hRtt_norm, hQ2_norm,
    hQt0_norm, hQ_mod4, hE_padic, hodd_mod8⟩ := exists_padic_QR_descent g hg ε hε
  obtain ⟨v₀, A, q, b, hb_ne, hu₀_m, hu₀_deg, _, hAv, hA_sq, hu₀_dvd,
    hA_eval1, hA_evalx, hu₀_eval1, hu₀_evalx⟩ :=
    witness_poly_of_QR g hg ε hε x y hx_eq hgood.1 hgood.2 Qt Rtt
      hQt_deg hQt_norm hRtt_norm hQt0_norm hE_padic
  let u₀ : Polynomial (Padic 2) := Polynomial.C (Qt.coeff g)⁻¹ * Qt.comp (Polynomial.X - 1)
  obtain ⟨α₀, hα₀_gen, hα₀_norm, hα₀_bar_x1⟩ :=
    witness_ideal_of_QR g x y b u₀ v₀ A q hx_ne1 hgood.1 hb_ne hu₀_m
      hAv hA_sq hu₀_dvd hA_eval1 hA_evalx hu₀_eval1 hu₀_evalx
  obtain ⟨hd₀_ne, hz_ne, hsq₀⟩ :=
    witness_descent_isSquare hi hg hw ε hε Qt Q2 hQt_deg hQ2_deg hQ2_norm hQ_mod4 hodd_mod8
  have hsq_cmp :=
    half_compare_isSquare hi hg hw hx_ne1 hgood.1 hhalf.1 hhalf.2.1 hhalf.2.2.2.1
      hu₀_m hu₀_deg hu₀_dvd hhalf.2.2.2.2 α₀ hα₀_gen hα₀_norm hα₀_bar_x1
  have hd_ne : (-5 : K) ^ u.natDegree * Polynomial.eval₂ ι (-(w ^ 2)⁻¹) u ≠ 0 := by
    have h5_ne : (-5 : K) ≠ 0 := by
      have h := hi.norm_map_of_map_zero (map_zero ι) (5 : Padic 2)
      rw [map_ofNat, norm_five_padic] at h
      exact norm_pos_iff.mp (by rw [norm_neg, h]; norm_num)
    exact mul_ne_zero (pow_ne_zero _ h5_ne)
      (eval₂_ne_zero_of_deg_lt hi hw u hhalf.1.ne_zero (by omega))
  refine ⟨hd_ne, hz_ne, ?_⟩
  set d : K := (-5 : K) ^ u.natDegree * Polynomial.eval₂ ι (-(w ^ 2)⁻¹) u
  set d₀ : K := (-5 : K) ^ g * u₀.eval₂ ι (-(w ^ 2)⁻¹)
  set z : K := 1 + 2 * ∑ j ∈ Finset.range g,
    if Even (padicValNat 2 (j + 1)) then w ^ (2 * (j + 1)) else (0 : K)
  have hsq_cmp' : IsSquare (d / d₀) := by dsimp only [d, d₀]; rw [← hu₀_deg]; exact hsq_cmp
  have hmul : d / z = (d / d₀) * (d₀ / z) := by field_simp [hd₀_ne, hz_ne]
  rw [hmul]
  exact hsq_cmp'.mul hsq₀
