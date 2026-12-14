import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.BinaryDisc40
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Core01
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.MinkowskiKernel

/- Adapted from the Conway–Schneeberger fifteen theorem formalization
by Kenta Kitamura. Copyright 2026 Kenta Kitamura.
Apache License, Version 2.0. Ported to the Goldbach toolchain. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

namespace T5M
open Ankeny Disc20 Disc40

lemma gamma_five_half' :
    Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

def formQT (c B h' v x y z : ℤ) : ℤ :=
  (c * x + B * y + v * z) ^ 2 + formPsi c B h' x y

theorem c_mul_formQT {c B h' v : ℤ} (hch : c * h' = B ^ 2 + 5 * v) (x y z : ℤ) :
    c * formQT c B h' v x y z
      = (c + 1) * (c * x + B * y) ^ 2
        + v * (2 * c * (c * x + B * y) * z + c * v * z ^ 2 + 5 * y ^ 2) := by
  have h := c_mul_formPsi (m := 5 * v) (c := c) (b := B) (h' := h')
    (by linear_combination hch) x y
  unfold formQT
  linear_combination h

theorem formQT_pos {c B h' v : ℤ} (hc : 0 < c) (hv : 0 < v)
    (hch : c * h' = B ^ 2 + 5 * v) {x y z : ℤ}
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQT c B h' v x y z := by
  unfold formQT
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := by
      intro h0
      exact hne ⟨rfl, rfl, h0⟩
    have h1 : formPsi c B h' 0 0 = 0 := by unfold formPsi; ring
    rw [h1]
    have h2 : (c * 0 + B * 0 + v * z) = v * z := by ring
    rw [h2]
    have h3 : v * z ≠ 0 := mul_ne_zero (by omega) hz
    positivity
  · have h1 : 0 < formPsi c B h' x y :=
      formPsi_pos (m := 5 * v) (c := c) (b := B) (h' := h') hc (by positivity) hch
        (not_and_or.mp hxy)
    nlinarith [sq_nonneg (c * x + B * y + v * z)]

theorem v_dvd_formQT {c B h' v : ℤ} (hv : 0 < v)
    (hch : c * h' = B ^ 2 + 5 * v) (hc1 : v ∣ c + 1)
    (hcop : IsCoprime v c) (x y z : ℤ) :
    v ∣ formQT c B h' v x y z := by
  have h := c_mul_formQT hch x y z
  have hdvd : v ∣ c * formQT c B h' v x y z := by
    obtain ⟨d, hd⟩ := hc1
    refine ⟨d * (c * x + B * y) ^ 2
      + (2 * c * (c * x + B * y) * z + c * v * z ^ 2 + 5 * y ^ 2), ?_⟩
    linear_combination h + (c * x + B * y) ^ 2 * hd
  exact (IsCoprime.dvd_of_dvd_mul_left hcop hdvd)

theorem sandwich_T5 {Q v : ℤ} (hv : 0 < v) (hQ : 0 < Q) (hdvd : v ∣ Q)
    (hwin : 20 * Q < 53 * v) : Q = v ∨ Q = 2 * v := by
  obtain ⟨j, rfl⟩ := hdvd
  have hj : 0 < j := by
    rcases (by omega : j ≤ 0 ∨ 0 < j) with h | h
    · exfalso; nlinarith
    · exact h
  have hj3 : j < 3 := by nlinarith
  interval_cases j
  · exact Or.inl (by ring)
  · exact Or.inr (by ring)

theorem exists_prime_T5 (v : ℕ) (hv : 0 < v) (hv5 : ¬ 5 ∣ v) :
    ∃ q : ℕ, q.Prime ∧ 5 * v < q ∧
      ((v : ℕ) : ℤ) ∣ (q : ℤ) + 1 ∧ ((q : ℕ) : ZMod 5) = 2 := by
  haveI : NeZero v := ⟨by omega⟩
  haveI : NeZero (v * 5) := ⟨by positivity⟩
  have hcopv5 : Nat.Coprime v 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hv5).symm
  set wv : ZMod v := -1 with hwv
  have hwvu : IsUnit wv := IsUnit.neg isUnit_one
  set w5 : ZMod 5 := 2 with hw5
  have hw5u : IsUnit w5 := by
    refine ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  set e2 := ZMod.chineseRemainder hcopv5 with he2
  set α : ZMod (v * 5) := e2.symm (wv, w5) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hwvu, hw5u⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα (5 * v)
  have hsplit : ((q : ZMod v), (q : ZMod 5)) = (wv, w5) := by
    have h1 : e2 ((q : ℕ) : ZMod (v * 5)) = (wv, w5) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  refine ⟨q, hqp, hqgt, ?_, ?_⟩
  · have h1 : (q : ZMod v) = wv := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : (((q : ℤ) + 1 : ℤ) : ZMod v) = 0 := by
      push_cast
      rw [h1, hwv]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ v).mp h2
  · have h1 : (q : ZMod 5) = w5 := (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    rw [h1, hw5]

open scoped NumberTheorySymbols in
theorem jacobi_chain_T5 (v q : ℕ) (hv4 : (Nat.mod v 4) = 3) (hv5 : ¬ 5 ∣ v)
    (hq : q.Prime) (hq2 : (Nat.mod q 2) = 1) (hq5' : 5 < q)
    (hdvd : ((v : ℕ) : ℤ) ∣ (q : ℤ) + 1) (hq5 : ((q : ℕ) : ZMod 5) = 2) :
    J((-(5 * ((v : ℕ) : ℤ))) | q) = 1 := by
  simp only [natRemainder_eq] at *
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have hvodd : (HMod.hMod v 2) = 1 := by omega
  have hoddv : Odd v := Nat.odd_iff.mpr hvodd
  have hsplit : J((-(5 * ((v : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((5 : ℤ) | q) * J(((v : ℕ) : ℤ) | q)) := by
    rw [show (-(5 * ((v : ℕ) : ℤ))) = (-1) * (5 * ((v : ℕ) : ℤ)) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left]

  have e5 : J((5 : ℤ) | q) = -1 := by
    have h5q : J(((5 : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | 5) :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hoddq
    have hq25 : ((q : ℤ)) ≡ (2 : ℤ) [ZMOD (5 : ℕ)] := by
      have h0 : (((q : ℤ) - 2 : ℤ) : ZMod 5) = 0 := by
        push_cast
        rw [hq5]
        ring
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0
      exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hd)
    have hq5J : J(((q : ℕ) : ℤ) | 5) = J((2 : ℤ) | 5) := jacobiSym.mod_left' hq25
    have h25 : J((2 : ℤ) | 5) = -1 := by
      rw [jacobiSym.at_two (by decide : Odd 5), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    calc J((5 : ℤ) | q) = J(((5 : ℕ) : ℤ) | q) := by norm_num
      _ = J(((q : ℕ) : ℤ) | 5) := h5q
      _ = J((2 : ℤ) | 5) := hq5J
      _ = -1 := h25

  have hqv : J(((q : ℕ) : ℤ) | v) = -1 := by
    have hmodeq : ((q : ℤ)) ≡ (-1 : ℤ) [ZMOD (v : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (q : ℤ) - (-1) = (q : ℤ) + 1 by ring]
        exact hdvd))
    have h1 : J(((q : ℕ) : ℤ) | v) = J((-1 : ℤ) | v) := jacobiSym.mod_left' hmodeq
    rw [h1, jacobiSym.at_neg_one hoddv, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hvodd, hv4]

  rcases (by omega : (HMod.hMod q 4) = 1 ∨ (HMod.hMod q 4) = 3) with hq4 | hq4
  · have e1 : J((-1 : ℤ) | q) = 1 := by
      rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hq2, hq4]
    have ev : J(((v : ℕ) : ℤ) | q) = -1 := by
      have hvq : J(((q : ℕ) : ℤ) | v) = J(((v : ℕ) : ℤ) | q) :=
        jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddv
      rw [← hvq, hqv]
    rw [hsplit, e1, e5, ev]
    ring
  · have e1 : J((-1 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hq2, hq4]
    have ev : J(((v : ℕ) : ℤ) | q) = 1 := by
      have hvq : J(((v : ℕ) : ℤ) | q) = -J(((q : ℕ) : ℤ) | v) :=
        jacobiSym.quadratic_reciprocity_three_mod_four hv4 hq4
      rw [hvq, hqv]
      ring
    rw [hsplit, e1, e5, ev]
    ring

lemma sqrt_five_lt : Real.sqrt 5 < 2.23607 := by
  rw [show (2.23607 : ℝ) = Real.sqrt (2.23607 ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sqrt_5320_gt : (1.6278 : ℝ) < Real.sqrt (53 / 20) := by
  rw [show (1.6278 : ℝ) = Real.sqrt (1.6278 ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma volume_const_T5 {x : ℝ} (hx : 0 < x) :
    8 * (Real.sqrt 5 * (x * Real.sqrt x))
      < Real.sqrt (53 / 20 * x) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs53 : 0 < Real.sqrt (53 / 20) := Real.sqrt_pos.mpr (by norm_num)
  have h53x : Real.sqrt (53 / 20 * x) = Real.sqrt (53 / 20) * Real.sqrt x :=
    Real.sqrt_mul (by norm_num) x
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h5353 : Real.sqrt (53 / 20) * Real.sqrt (53 / 20) = 53 / 20 :=
    Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h5lt := sqrt_five_lt
  have h53gt := sqrt_5320_gt
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt (53 / 20) * Real.sqrt x) ^ 3
      = 53 / 20 * Real.sqrt (53 / 20) * (x * Real.sqrt x) := by
    linear_combination (Real.sqrt (53 / 20) * Real.sqrt x ^ 3) * h5353
      + (53 / 20 * Real.sqrt (53 / 20) * Real.sqrt x) * hxx
  rw [gamma_five_half', h53x, hgam, hcube,
    show 53 / 20 * Real.sqrt (53 / 20) * (x * Real.sqrt x) * (4 / 3 * Real.pi)
      = 53 / 20 * Real.sqrt (53 / 20) * (4 / 3 * Real.pi) * (x * Real.sqrt x) by ring,
    show (8 : ℝ) * (Real.sqrt 5 * (x * Real.sqrt x))
      = 8 * Real.sqrt 5 * (x * Real.sqrt x) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hx hsx)
  have h1 : (4.186 : ℝ) < 4 / 3 * Real.pi := by nlinarith
  have h2 : (4.313670 : ℝ) < 53 / 20 * Real.sqrt (53 / 20) := by nlinarith
  nlinarith [mul_pos hs53 (mul_pos hx hsx), h1, h2, hs53]

private noncomputable def matMT5 (v c B : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c, B, v;
     Real.sqrt c, B / Real.sqrt c, 0;
     0, Real.sqrt (5 * v / c), 0]

lemma matMT5_entries (v c B : ℝ) (w : Fin 3 → ℝ) :
    (matMT5 v c B).mulVec w 0 = c * w 0 + B * w 1 + v * w 2
    ∧ (matMT5 v c B).mulVec w 1 = Real.sqrt c * w 0 + B / Real.sqrt c * w 1
    ∧ (matMT5 v c B).mulVec w 2 = Real.sqrt (5 * v / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matMT5, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma matMT5_det {v c B : ℝ} (hc : 0 < c) (hv : 0 < v) :
    (matMT5 v c B).det = Real.sqrt 5 * (v * Real.sqrt v) := by
  have h1 : Real.sqrt c * Real.sqrt (5 * v / c) = Real.sqrt (5 * v) := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  have h2 : Real.sqrt (5 * v) = Real.sqrt 5 * Real.sqrt v :=
    Real.sqrt_mul (by norm_num) v
  rw [matMT5, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination v * h1 + v * h2 * 1 + (v * Real.sqrt 5 * Real.sqrt v
    - v * Real.sqrt (5 * v)) * 1 + v * (Real.sqrt (5*v) - Real.sqrt 5 * Real.sqrt v) * 1

lemma matMT5_normsq {v c B h' : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 5 * v) (w : Fin 3 → ℝ) :
    ((matMT5 v c B).mulVec w 0) ^ 2 + ((matMT5 v c B).mulVec w 1) ^ 2
      + ((matMT5 v c B).mulVec w 2) ^ 2
      = (c * w 0 + B * w 1 + v * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * B * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matMT5_entries v c B w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set u : ℝ := Real.sqrt (5 * v / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hu : u * u * c = 5 * v := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : B / sc = B * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-B) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + B * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch

open MeasureTheory in
theorem exists_point_T5_real {v c B h' : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 5 * v) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (c * (n 0 : ℝ) + B * (n 1 : ℝ) + v * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * B * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 53 / 20 * v := by
  have hdet : LinearMap.det (Matrix.toLin' (matMT5 v c B))
      = Real.sqrt 5 * (v * Real.sqrt v) := by
    rw [LinearMap.det_toLin']
    exact matMT5_det hc hv
  have hdetpos : (0 : ℝ) < Real.sqrt 5 * (v * Real.sqrt v) := by
    have h1 := Real.sqrt_pos.mpr hv
    have h2 : (0:ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  obtain ⟨n, hn0, hnlt⟩ := exists_int_point_of_det (M := matMT5 v c B)
    (lam := 53 / 20 * v) (by positivity)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]
        have := volume_const_T5 hv
        linarith)
  refine ⟨n, hn0, ?_⟩
  have hgot := hnlt
  rwa [matMT5_normsq hv hc hch] at hgot

theorem exists_point_T5 {v : ℕ} (hv : 0 < v) {c B h' : ℤ} (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 5 * (v : ℤ)) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      20 * formQT c B h' (v : ℤ) x y z < 53 * (v : ℤ) := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (B : ℝ) ^ 2 + 5 * (v : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point_T5_real hvR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((20 * formQT c B h' (v : ℤ) (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((53 * (v : ℤ) : ℤ) : ℝ) := by
    unfold formQT formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

lemma pow5_mod8 : ∀ g : ℕ,
    ((Nat.mod g 2) = 0 ∧ (Nat.mod (5 ^ g) 8) = 1) ∨ ((Nat.mod g 2) = 1 ∧ (Nat.mod (5 ^ g) 8) = 5) := by
  simp only [natRemainder_eq] at *
  intro g
  induction g with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨he, h8⟩ | ⟨he, h8⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [pow_succ, Nat.mul_mod, h8]
    · refine Or.inl ⟨by omega, ?_⟩
      rw [pow_succ, Nat.mul_mod, h8]

lemma extract5 : ∀ n : ℕ, 0 < n → ∃ f u : ℕ, n = 5 ^ f * u ∧ ¬ 5 ∣ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h5 : 5 ∣ n
    · obtain ⟨n', rfl⟩ := h5
      have hn' : 0 < n' := by omega
      obtain ⟨f, u, hfu, hu⟩ := IH n' (by omega) hn'
      exact ⟨f + 1, u, by rw [hfu]; ring, hu⟩
    · exact ⟨0, n, by ring_nf, h5⟩

lemma bad_pv_key {p v : ℕ} [hp : Fact p.Prime]
    (hpv : (p:ℕ) ∣ v) (hsf : Squarefree v)
    {c ψ A y R z jw : ℤ}
    (hc1 : ((v:ℕ):ℤ) ∣ c + 1) (hcψ : c * ψ = A ^ 2 + 5 * (v:ℤ) * y ^ 2)
    (hR : R = A + (v:ℤ) * z) (hval : jw * ((v:ℕ):ℤ) = R ^ 2 + ψ)
    (hpψ : ((p:ℕ):ℤ) ∣ ψ) :
    (5 : ZMod p) * ((y : ℤ) : ZMod p) ^ 2 = -(jw : ZMod p) := by
  have hpZ : Prime ((p:ℕ):ℤ) := by
    rw [Int.prime_iff_natAbs_prime]; simpa using hp.out
  have hpne : ((p:ℕ):ℤ) ≠ 0 := by
    have := hp.out.pos
    positivity
  obtain ⟨v₁, hv₁⟩ := hpv
  have hvz : ((v:ℕ):ℤ) = ((p:ℕ):ℤ) * (v₁:ℤ) := by exact_mod_cast hv₁
  have hpv₁ : ¬ (p:ℕ) ∣ v₁ := by
    intro hd
    obtain ⟨w, rfl⟩ := hd
    exact absurd (Nat.isUnit_iff.mp (hsf p ⟨w, by rw [hv₁]; ring⟩))
      (by have := hp.out.two_le; omega)
  obtain ⟨ψ₁, hψ₁⟩ := hpψ
  have hpR : ((p:ℕ):ℤ) ∣ R := by
    refine hpZ.dvd_of_dvd_pow (n := 2) ⟨jw * (v₁:ℤ) - ψ₁, ?_⟩
    rw [hψ₁, hvz] at hval
    linear_combination -hval
  obtain ⟨R₁, hR₁⟩ := hpR
  have hpA : ((p:ℕ):ℤ) ∣ A := ⟨R₁ - (v₁:ℤ) * z, by
    rw [hR₁, hvz] at hR
    linear_combination -hR⟩
  obtain ⟨A₁, hA₁⟩ := hpA
  have hψeq : jw * (v₁:ℤ) = ((p:ℕ):ℤ) * R₁ ^ 2 + ψ₁ := by
    have h := hval
    rw [hψ₁, hR₁, hvz] at h
    refine mul_left_cancel₀ hpne ?_
    linear_combination h
  have hcψ₁ : c * ψ₁ = ((p:ℕ):ℤ) * A₁ ^ 2 + 5 * (v₁:ℤ) * y ^ 2 := by
    have h := hcψ
    rw [hψ₁, hA₁, hvz] at h
    refine mul_left_cancel₀ hpne ?_
    linear_combination h
  have hpc1 : ((p:ℕ):ℤ) ∣ c + 1 :=
    dvd_trans (by exact_mod_cast Int.natCast_dvd_natCast.mpr ⟨v₁, hv₁⟩) hc1

  have hp0 : (((p:ℕ):ℤ) : ZMod p) = 0 := by
    push_cast
    exact_mod_cast ZMod.natCast_self p
  have hcm : ((c : ℤ) : ZMod p) = -1 := by
    have h0 : (((c + 1 : ℤ)) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpc1
    push_cast at h0
    linear_combination h0
  have hψv : ((ψ₁ : ℤ) : ZMod p) = ((jw : ℤ) : ZMod p) * ((v₁:ℤ) : ZMod p) := by
    have h := congrArg (fun t : ℤ => (t : ZMod p)) hψeq
    push_cast at h
    rw [ZMod.natCast_self] at h
    push_cast
    linear_combination -h
  have hcψm : ((c : ℤ) : ZMod p) * ((ψ₁ : ℤ) : ZMod p)
      = 5 * ((v₁:ℤ) : ZMod p) * ((y : ℤ) : ZMod p) ^ 2 := by
    have h := congrArg (fun t : ℤ => (t : ZMod p)) hcψ₁
    push_cast at h
    rw [ZMod.natCast_self] at h
    push_cast
    linear_combination h
  have hv₁ne : ((v₁:ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have : (p:ℕ) ∣ v₁ := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (v₁:ℤ) p).mp h0
      exact_mod_cast this
    exact hpv₁ this
  have hkey : ((v₁:ℤ) : ZMod p)
      * (5 * ((y : ℤ) : ZMod p) ^ 2 + ((jw : ℤ) : ZMod p)) = 0 := by
    rw [hψv, hcm] at hcψm
    push_cast at hcψm ⊢
    linear_combination -hcψm
  rcases mul_eq_zero.mp hkey with h | h
  · exact absurd h hv₁ne
  · push_cast at h ⊢
    linear_combination h

lemma bad_pv_j1 {p v : ℕ} [hp : Fact p.Prime]
    (hbad : ¬ IsSquare (-5 : ZMod p)) (hpv : (p:ℕ) ∣ v) (hsf : Squarefree v)
    {c ψ A y R z : ℤ}
    (hc1 : ((v:ℕ):ℤ) ∣ c + 1) (hcψ : c * ψ = A ^ 2 + 5 * (v:ℤ) * y ^ 2)
    (hR : R = A + (v:ℤ) * z) (hval : ((v:ℕ):ℤ) = R ^ 2 + ψ) :
    ¬ ((p:ℕ):ℤ) ∣ ψ := by
  intro hpψ
  have hkey := bad_pv_key (jw := 1) hpv hsf hc1 hcψ hR
    (by linear_combination hval) hpψ
  refine hbad ⟨5 * ((y : ℤ) : ZMod p), ?_⟩
  push_cast at hkey
  linear_combination -(5 : ZMod p) * hkey

lemma bad_pv_j2 {p v : ℕ} [hp : Fact p.Prime]
    (hbad : ¬ IsSquare (-10 : ZMod p)) (hpv : (p:ℕ) ∣ v) (hsf : Squarefree v)
    {c ψ A y R z : ℤ}
    (hc1 : ((v:ℕ):ℤ) ∣ c + 1) (hcψ : c * ψ = A ^ 2 + 5 * (v:ℤ) * y ^ 2)
    (hR : R = A + (v:ℤ) * z) (hval : 2 * ((v:ℕ):ℤ) = R ^ 2 + ψ) :
    ¬ ((p:ℕ):ℤ) ∣ ψ := by
  intro hpψ
  have hkey := bad_pv_key (jw := 2) hpv hsf hc1 hcψ hR hval hpψ
  refine hbad ⟨5 * ((y : ℤ) : ZMod p), ?_⟩
  push_cast at hkey
  linear_combination -(5 : ZMod p) * hkey

theorem exists_data_T5 (v : ℕ) (hv4 : (Nat.mod v 4) = 3) (hv5 : ¬ 5 ∣ v) :
    ∃ (q : ℕ) (B h' : ℤ), q.Prime ∧ 5 * v < q ∧
      ((q : ℤ)) * h' = B ^ 2 + 5 * (v : ℤ) ∧
      (((v:ℕ):ℤ) ∣ (q : ℤ) + 1) ∧ IsCoprime ((v : ℤ) : ℤ) ((q : ℕ) : ℤ) := by
  simp only [natRemainder_eq] at *
  have hv0 : 0 < v := by omega
  obtain ⟨q, hqp, hqgt, hdvd, hq5⟩ := exists_prime_T5 v hv0 hv5
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : (HMod.hMod q 2) = 1 := by
    rcases hqp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hJ := jacobi_chain_T5 v q (by omega) hv5 hqp hq2 (by omega) hdvd hq5
  have hsq : IsSquare ((-(5 * ((v : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + 5 * (v : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_val, ZMod.cast_id]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hb₀
  refine ⟨q, (r.val : ℤ), h', hqp, hqgt, by linarith [hh'], hdvd, ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨k, -1, by linear_combination -hk⟩

lemma ns5v_of_anchor {p v : ℕ} [hp : Fact p.Prime] {jw : ℤ}
    (hp2 : p ≠ 2) (hjw : jw = 1 ∨ jw = 2) (hpv : ¬ p ∣ v)
    (hanch : IsSquare (((jw : ℤ) : ZMod p) * ((v:ℕ) : ZMod p)))
    (htar : ¬ IsSquare ((-5 : ZMod p) * ((jw : ℤ) : ZMod p))) :
    ¬ IsSquare (-((5 * v : ℕ) : ZMod p)) := by
  rintro ⟨r, hr⟩
  obtain ⟨w, hw⟩ := hanch
  have hvne : ((v:ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have h0' : (((v:ℕ):ℤ) : ZMod p) = 0 := by push_cast; exact_mod_cast h0
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0'
    exact hpv (by exact_mod_cast hd)
  refine htar ⟨r * w * (((v:ℕ) : ZMod p))⁻¹, ?_⟩
  have hr' : -(5 * ((v:ℕ) : ZMod p)) = r * r := by
    push_cast at hr
    linear_combination hr
  field_simp
  linear_combination (w * w) * hr' + (-(5 : ZMod p)) * ((v:ℕ) : ZMod p) * hw

lemma even_val_psi {p q v : ℕ} [hp : Fact p.Prime] (hqp : q.Prime)
    {ψ A y : ℤ} (hψpos : 0 < ψ) (hψlt : ψ < (q:ℤ))
    (hcψ : (q:ℤ) * ψ = A ^ 2 + 5 * (v:ℤ) * y ^ 2)
    (hpψ : p ∣ ψ.toNat)
    (hns : ¬ IsSquare (-((5 * v : ℕ) : ZMod p))) :
    Even (multiplicity p ψ.toNat) := by
  have hψZ : ((ψ.toNat : ℕ) : ℤ) = ψ := Int.toNat_of_nonneg hψpos.le
  have hψN0 : ψ.toNat ≠ 0 := by omega
  have hEqN : q * ψ.toNat = A.natAbs ^ 2 + (5 * v) * y.natAbs ^ 2 := by
    have hcast : ((q * ψ.toNat : ℕ) : ℤ)
        = ((A.natAbs ^ 2 + (5 * v) * y.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, hψZ]
      linarith [hcψ]
    exact_mod_cast hcast
  have hprod0 : q * ψ.toNat ≠ 0 := Nat.mul_ne_zero hqp.pos.ne' hψN0
  have heven := even_padicValNat_of_not_isSquare (p := p) (m := 5 * v) hns
    (q * ψ.toNat) A.natAbs y.natAbs hEqN hprod0
  have hpq : p ≠ q := by
    intro hpq
    subst hpq
    have h1 := Nat.le_of_dvd (by omega) hpψ
    have h2 : ψ.toNat < p := by omega
    omega
  have hval : multiplicity p (q * ψ.toNat) = multiplicity p ψ.toNat :=
    Disc20.val_transfer hp.out
      (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp.out hqp).mp hd))
      hqp.pos.ne' hψN0
  rwa [hval] at heven

lemma zmod8_kill : ∀ c ψ a b : ZMod 8,
    (c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 7) → (ψ = 2 ∨ ψ = 6) →
    c * ψ ≠ a ^ 2 + 3 * b ^ 2 := by decide

lemma psi_mod8_kill {c ψ A y : ℤ} {v : ℕ} (hv7 : (Nat.mod v 8) = 7)
    (hcodd : (Int.emod c 2) = 1) (hcψ : c * ψ = A ^ 2 + 5 * ((v:ℕ):ℤ) * y ^ 2) :
    (Int.emod ψ 8) ≠ 2 ∧ (Int.emod ψ 8) ≠ 6 := by
  simp only [natRemainder_eq, intRemainder_eq] at *
  have h5v : ((5 * ((v:ℕ):ℤ) - 3 : ℤ) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr ⟨(5 * (v:ℤ) - 3) / 8, by omega⟩
  have h5v' : ((5 * ((v:ℕ):ℤ) : ℤ) : ZMod 8) = 3 := by
    push_cast at h5v ⊢
    linear_combination h5v
  have hcast := congrArg (fun t : ℤ => (t : ZMod 8)) hcψ
  push_cast at hcast
  have hkey : ((c : ℤ) : ZMod 8) * ((ψ : ℤ) : ZMod 8)
      = ((A : ℤ) : ZMod 8) ^ 2 + 3 * ((y : ℤ) : ZMod 8) ^ 2 := by
    push_cast at h5v'
    linear_combination hcast + (((y : ℤ) : ZMod 8)) ^ 2 * h5v'
  have hcm : ((c : ℤ) : ZMod 8) = 1 ∨ ((c : ℤ) : ZMod 8) = 3 ∨
      ((c : ℤ) : ZMod 8) = 5 ∨ ((c : ℤ) : ZMod 8) = 7 := by
    rcases (by omega : (HMod.hMod c 8) = 1 ∨ (HMod.hMod c 8) = 3 ∨ (HMod.hMod c 8) = 5 ∨ (HMod.hMod c 8) = 7) with h | h | h | h
    · refine Or.inl ?_
      have h0 : ((c - 1 : ℤ) : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr ⟨(c - 1) / 8, by omega⟩
      push_cast at h0
      linear_combination h0
    · refine Or.inr (Or.inl ?_)
      have h0 : ((c - 3 : ℤ) : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr ⟨(c - 3) / 8, by omega⟩
      push_cast at h0
      linear_combination h0
    · refine Or.inr (Or.inr (Or.inl ?_))
      have h0 : ((c - 5 : ℤ) : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr ⟨(c - 5) / 8, by omega⟩
      push_cast at h0
      linear_combination h0
    · refine Or.inr (Or.inr (Or.inr ?_))
      have h0 : ((c - 7 : ℤ) : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr ⟨(c - 7) / 8, by omega⟩
      push_cast at h0
      linear_combination h0
  constructor <;> intro hψ8
  · have hψm : ((ψ : ℤ) : ZMod 8) = 2 := by
      have h0 : ((ψ - 2 : ℤ) : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr ⟨(ψ - 2) / 8, by omega⟩
      push_cast at h0
      linear_combination h0
    exact zmod8_kill _ _ _ _ hcm (Or.inl hψm) hkey
  · have hψm : ((ψ : ℤ) : ZMod 8) = 6 := by
      have h0 : ((ψ - 6 : ℤ) : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr ⟨(ψ - 6) / 8, by omega⟩
      push_cast at h0
      linear_combination h0
    exact zmod8_kill _ _ _ _ hcm (Or.inr hψm) hkey

theorem represents_125_even_core (v : ℕ) (hv4 : (Nat.mod v 4) = 3) (hv5 : ¬ 5 ∣ v)
    (hsf : Squarefree v) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = 2 * (v : ℤ) := by
  simp only [natRemainder_eq] at *
  have hv0 : 0 < v := by omega
  obtain ⟨q, B, h', hqp, hqgt, hch, hdvd, hcop⟩ := exists_data_T5 v hv4 hv5
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq0 : (0:ℤ) < (q:ℤ) := by exact_mod_cast hqp.pos
  obtain ⟨x, y, z, hne, hlt⟩ := exists_point_T5 hv0 hq0 hch
  set A : ℤ := (q:ℤ) * x + B * y with hA
  set R : ℤ := A + (v:ℤ) * z with hRdef
  set ψ : ℤ := formPsi (q:ℤ) B h' x y with hψdef
  have hQR : formQT (q:ℤ) B h' (v:ℤ) x y z = R ^ 2 + ψ := by
    unfold formQT
    rw [hRdef, hA, hψdef]
  have hcψ : (q:ℤ) * ψ = A ^ 2 + 5 * (v:ℤ) * y ^ 2 := by
    rw [hψdef, hA]
    exact c_mul_formPsi (m := 5 * (v:ℤ)) (c := (q:ℤ)) (b := B) (h' := h')
      (by linear_combination hch) x y
  have hψ0 : 0 ≤ ψ := by
    rw [hψdef]
    exact formPsi_nonneg (m := 5 * (v:ℤ)) (c := (q:ℤ)) (b := B) (h' := h')
      hq0 (by positivity) (by linear_combination hch) x y
  have hQpos : 0 < formQT (q:ℤ) B h' (v:ℤ) x y z :=
    formQT_pos hq0 (by exact_mod_cast hv0) (by linear_combination hch) hne
  have hvQ : ((v:ℕ):ℤ) ∣ formQT (q:ℤ) B h' (v:ℤ) x y z :=
    v_dvd_formQT (by exact_mod_cast hv0) (by linear_combination hch) hdvd hcop x y z
  have hsand := sandwich_T5 (by exact_mod_cast hv0) hQpos hvQ (by linarith)

  have hsq8 : ∀ w : ℤ, ∃ s : ℤ, w ^ 2 = 8 * s ∨ w ^ 2 = 8 * s + 1 ∨ w ^ 2 = 8 * s + 4 := by
    intro w
    rcases Int.even_or_odd w with ⟨a, ha⟩ | ⟨a, ha⟩
    · rcases Int.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact ⟨2 * b ^ 2, by rw [ha, hb]; left; ring⟩
      · refine ⟨2 * (b ^ 2 + b), by rw [ha, hb]; right; right; ring⟩
    · obtain ⟨c, hc⟩ := Int.even_mul_succ_self a
      exact ⟨c, by rw [ha]; right; left; linear_combination 4 * hc⟩
  obtain ⟨tv, htv⟩ : ∃ t : ℤ, ((v:ℕ):ℤ) = 4 * t + 3 := ⟨((v:ℤ) - 3) / 4, by omega⟩
  have hqodd : (HMod.hMod q 2) = 1 := by
    rcases hqp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hqoddZ : (HMod.hMod ((q:ℤ)) 2) = 1 := by omega
  have hqgtZ : 5 * ((v:ℕ):ℤ) < (q:ℤ) := by exact_mod_cast hqgt
  have hv0Z : (0:ℤ) < ((v:ℕ):ℤ) := by exact_mod_cast hv0
  have hψlt : ψ < (q:ℤ) := by
    have h1 : formQT (q:ℤ) B h' (v:ℤ) x y z ≤ 2 * (v:ℤ) := by
      rcases hsand with hj | hj <;> omega
    nlinarith [sq_nonneg R, hQR, hqgtZ, hv0Z]
  rcases hsand with hj | hj
  ·
    have hval : ((v:ℕ):ℤ) = R ^ 2 + ψ := by rw [← hj, hQR]
    have hψpos : 0 < ψ := by
      rcases hψ0.lt_or_eq with h | h
      · exact h
      · exfalso
        obtain ⟨s, hs⟩ := hsq8 R
        rcases hs with h8 | h8 | h8 <;> omega
    set N : ℕ := (2 * ψ).toNat with hNdef
    have hNeq : ((N:ℕ):ℤ) = 2 * ψ := Int.toNat_of_nonneg (by omega)
    have hψtoZ : ((ψ.toNat : ℕ) : ℤ) = ψ := Int.toNat_of_nonneg hψ0
    have hN2 : N = 2 * ψ.toNat := by omega
    have hbadval : ∀ p : ℕ, p.Prime → ¬ IsSquare (-5 : ZMod p) →
        Even (multiplicity p N) := by
      intro p hp hbad
      haveI : Fact p.Prime := ⟨hp⟩
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        exact hbad (by decide)
      have hvala : multiplicity p N = multiplicity p ψ.toNat := by
        rw [hN2]
        exact Disc20.val_transfer hp
          (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd))
          (by norm_num) (by omega)
      rw [hvala]
      by_cases hpψ : p ∣ ψ.toNat
      · have hpψZ : ((p:ℕ):ℤ) ∣ ψ := by
          rw [← hψtoZ]
          exact_mod_cast Int.natCast_dvd_natCast.mpr hpψ
        by_cases hpv : p ∣ v
        · exact absurd hpψZ (bad_pv_j1 hbad hpv hsf hdvd hcψ hRdef hval)
        · have hanch : IsSquare (((v:ℕ) : ZMod p)) := by
            refine ⟨((R : ℤ) : ZMod p), ?_⟩
            have hc := congrArg (fun t : ℤ => (t : ZMod p)) hval
            have hψm : ((ψ : ℤ) : ZMod p) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpψZ
            push_cast at hc ⊢
            rw [hψm] at hc
            linear_combination hc
          exact even_val_psi hqp hψpos hψlt hcψ hpψ
            (ns5v_of_anchor (jw := 1) hp2 (by norm_num) hpv
              (by simpa using hanch) (by simpa using hbad))
      · rw [multiplicity_eq_zero_of_not_dvd hpψ]
        exact Even.zero
    have hN0 : 0 < N := by omega
    rcases Int.even_or_odd R with ⟨r0, hr0⟩ | ⟨r0, hr0⟩
    ·
      have hψ4 : (HMod.hMod ψ.toNat 4) = 3 := by
        obtain ⟨s, hs⟩ : ∃ s : ℤ, R ^ 2 = 4 * s := ⟨r0 ^ 2, by rw [hr0]; ring⟩
        omega
      have hψodd : (HMod.hMod ψ.toNat 2) = 1 := by omega
      obtain ⟨X, Y, hXY⟩ := Disc20.sq5_of_conditions N hN0 hbadval
        ⟨1, ψ.toNat, by rw [pow_one]; omega, hψodd, Or.inr ⟨by norm_num, hψ4⟩⟩
      refine ⟨X, R, Y, ?_⟩
      rw [hNeq] at hXY
      linear_combination hXY - 2 * hval
    ·
      obtain ⟨s, hs⟩ : ∃ s : ℤ, R ^ 2 = 8 * s + 1 := by
        obtain ⟨c, hc⟩ := Int.even_mul_succ_self r0
        exact ⟨c, by rw [hr0]; linear_combination 4 * hc⟩
      rcases (by omega : (HMod.hMod v 8) = 3 ∨ (HMod.hMod v 8) = 7) with hv83 | hv87
      case inr =>
        exfalso
        have hψ6 : (HMod.hMod ψ 8) = 6 := by
          obtain ⟨t8, ht8⟩ : ∃ t : ℤ, ((v:ℕ):ℤ) = 8 * t + 7 :=
            ⟨((v:ℤ) - 7) / 8, by omega⟩
          omega
        exact (psi_mod8_kill hv87 hqoddZ hcψ).2 hψ6
      have hw2 : (HMod.hMod ψ.toNat 8) = 2 := by
        obtain ⟨t8, ht8⟩ : ∃ t : ℤ, ((v:ℕ):ℤ) = 8 * t + 3 :=
          ⟨((v:ℤ) - 3) / 8, by omega⟩
        omega
      obtain ⟨w, hwdef⟩ : ∃ w : ℕ, ψ.toNat = 2 * w := ⟨ψ.toNat / 2, by omega⟩
      have hwodd : (HMod.hMod w 2) = 1 := by omega
      have hw4 : (HMod.hMod w 4) = 1 := by omega
      obtain ⟨X, Y, hXY⟩ := Disc20.sq5_of_conditions N hN0 hbadval
        ⟨2, w, by rw [hN2, hwdef]; ring, hwodd, Or.inl ⟨by norm_num, hw4⟩⟩
      refine ⟨X, R, Y, ?_⟩
      rw [hNeq] at hXY
      linear_combination hXY - 2 * hval
  ·
    have hval : 2 * ((v:ℕ):ℤ) = R ^ 2 + ψ := by rw [← hj, hQR]
    have hψpos : 0 < ψ := by
      rcases hψ0.lt_or_eq with h | h
      · exact h
      · exfalso
        obtain ⟨s, hs⟩ := hsq8 R
        rcases hs with h8 | h8 | h8 <;> omega
    set N : ℕ := (2 * ψ).toNat with hNdef
    have hNeq : ((N:ℕ):ℤ) = 2 * ψ := Int.toNat_of_nonneg (by omega)
    have hψtoZ : ((ψ.toNat : ℕ) : ℤ) = ψ := Int.toNat_of_nonneg hψ0
    have hN2 : N = 2 * ψ.toNat := by omega
    have hbadval : ∀ p : ℕ, p.Prime → ¬ IsSquare (-10 : ZMod p) →
        Even (multiplicity p N) := by
      intro p hp hbad
      haveI : Fact p.Prime := ⟨hp⟩
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        exact hbad (by decide)
      have hvala : multiplicity p N = multiplicity p ψ.toNat := by
        rw [hN2]
        exact Disc20.val_transfer hp
          (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd))
          (by norm_num) (by omega)
      rw [hvala]
      by_cases hpψ : p ∣ ψ.toNat
      · have hpψZ : ((p:ℕ):ℤ) ∣ ψ := by
          rw [← hψtoZ]
          exact_mod_cast Int.natCast_dvd_natCast.mpr hpψ
        by_cases hpv : p ∣ v
        · exact absurd hpψZ (bad_pv_j2 hbad hpv hsf hdvd hcψ hRdef hval)
        · have hanch : IsSquare ((2 : ZMod p) * ((v:ℕ) : ZMod p)) := by
            refine ⟨((R : ℤ) : ZMod p), ?_⟩
            have hc := congrArg (fun t : ℤ => (t : ZMod p)) hval
            have hψm : ((ψ : ℤ) : ZMod p) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpψZ
            push_cast at hc ⊢
            rw [hψm] at hc
            linear_combination hc
          exact even_val_psi hqp hψpos hψlt hcψ hpψ
            (ns5v_of_anchor (jw := 2) hp2 (by norm_num) hpv
              (by push_cast; exact hanch)
              (fun hsq => hbad (by
                rwa [show ((-5 : ZMod p)) * (((2:ℤ)) : ZMod p) = -10 by
                  push_cast; ring] at hsq)))
      · rw [multiplicity_eq_zero_of_not_dvd hpψ]
        exact Even.zero
    have hN0 : 0 < N := by omega

    have hψtoN0 : 0 < ψ.toNat := by omega
    obtain ⟨f, u, hfu, hu5⟩ := extract5 ψ.toNat hψtoN0
    have hu0 : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h; simp at hfu; omega
      · exact h
    have hχsup : ∃ e f₀ u₀ : ℕ, N = 2 ^ e * (5 ^ f₀ * u₀) ∧ (HMod.hMod u₀ 2) = 1 ∧ ¬ 5 ∣ u₀ ∧
        (((HMod.hMod (e + f₀) 2) = 0 ∧ ((HMod.hMod u₀ 8) = 1 ∨ (HMod.hMod u₀ 8) = 3)) ∨
         ((HMod.hMod (e + f₀) 2) = 1 ∧ ((HMod.hMod u₀ 8) = 5 ∨ (HMod.hMod u₀ 8) = 7))) := by
      rcases Int.even_or_odd R with ⟨r0, hr0⟩ | ⟨r0, hr0⟩
      ·
        obtain ⟨s, hs⟩ : ∃ s : ℤ, R ^ 2 = 16 * s ∨ R ^ 2 = 16 * s + 4 := by
          rcases Int.even_or_odd r0 with ⟨a, ha⟩ | ⟨a, ha⟩
          · exact ⟨a ^ 2, Or.inl (by rw [hr0, ha]; ring)⟩
          · obtain ⟨c, hc⟩ := Int.even_mul_succ_self a
            exact ⟨2 * c, Or.inr (by rw [hr0, ha]; linear_combination 16 * hc)⟩
        rcases (by omega : (HMod.hMod v 8) = 3 ∨ (HMod.hMod v 8) = 7) with hv83 | hv87
        case inr =>
          exfalso
          have hψ26 : (HMod.hMod ψ 8) = 2 ∨ (HMod.hMod ψ 8) = 6 := by
            obtain ⟨t8, ht8⟩ : ∃ t : ℤ, ((v:ℕ):ℤ) = 8 * t + 7 :=
              ⟨((v:ℤ) - 7) / 8, by omega⟩
            omega
          rcases hψ26 with h | h
          · exact (psi_mod8_kill hv87 hqoddZ hcψ).1 h
          · exact (psi_mod8_kill hv87 hqoddZ hcψ).2 h
        obtain ⟨t8, ht8⟩ : ∃ t : ℤ, ((v:ℕ):ℤ) = 8 * t + 3 :=
          ⟨((v:ℤ) - 3) / 8, by omega⟩
        obtain ⟨w, hwdef⟩ : ∃ w : ℕ, ψ.toNat = 2 * w := ⟨ψ.toNat / 2, by omega⟩
        have hw8 : (HMod.hMod w 8) = 1 ∨ (HMod.hMod w 8) = 3 := by omega
        obtain ⟨f', u', hfu', hu5'⟩ := extract5 w (by omega)
        rcases pow5_mod8 f' with ⟨hf, h58⟩ | ⟨hf, h58⟩
        · have hw8' : (HMod.hMod w 8) = (HMod.hMod (1 * (HMod.hMod u' 8)) 8) := by
            conv_lhs => rw [hfu']
            simp only [natRemainder_eq] at h58
            rw [Nat.mul_mod, h58]
          have hu'odd : (HMod.hMod u' 2) = 1 := by omega
          exact ⟨2, f', u', by rw [hN2, hwdef, hfu']; ring, hu'odd, hu5',
            Or.inl ⟨by (simp only [natRemainder_eq] at * <;> omega), by (simp only [natRemainder_eq] at * <;> omega)⟩⟩
        · have hw8' : (HMod.hMod w 8) = (HMod.hMod (5 * (HMod.hMod u' 8)) 8) := by
            conv_lhs => rw [hfu']
            simp only [natRemainder_eq] at h58
            rw [Nat.mul_mod, h58]
          have hu'odd : (HMod.hMod u' 2) = 1 := by omega
          exact ⟨2, f', u', by rw [hN2, hwdef, hfu']; ring, hu'odd, hu5',
            Or.inr ⟨by (simp only [natRemainder_eq] at * <;> omega), by (simp only [natRemainder_eq] at * <;> omega)⟩⟩
      ·
        obtain ⟨s, hs⟩ : ∃ s : ℤ, R ^ 2 = 8 * s + 1 := by
          obtain ⟨c, hc⟩ := Int.even_mul_succ_self r0
          exact ⟨c, by rw [hr0]; linear_combination 4 * hc⟩
        have hψ8 : (HMod.hMod ψ.toNat 8) = 5 := by omega
        rcases pow5_mod8 f with ⟨hf, h58⟩ | ⟨hf, h58⟩
        · have hψ8' : (HMod.hMod ψ.toNat 8) = (HMod.hMod (1 * (HMod.hMod u 8)) 8) := by
            conv_lhs => rw [hfu]
            simp only [natRemainder_eq] at h58
            rw [Nat.mul_mod, h58]
          have huodd : (HMod.hMod u 2) = 1 := by omega
          exact ⟨1, f, u, by rw [hN2, hfu]; ring, huodd, hu5,
            Or.inr ⟨by (simp only [natRemainder_eq] at * <;> omega), by (simp only [natRemainder_eq] at * <;> omega)⟩⟩
        · have hψ8' : (HMod.hMod ψ.toNat 8) = (HMod.hMod (5 * (HMod.hMod u 8)) 8) := by
            conv_lhs => rw [hfu]
            simp only [natRemainder_eq] at h58
            rw [Nat.mul_mod, h58]
          have huodd : (HMod.hMod u 2) = 1 := by omega
          exact ⟨1, f, u, by rw [hN2, hfu]; ring, huodd, hu5,
            Or.inl ⟨by (simp only [natRemainder_eq] at * <;> omega), by (simp only [natRemainder_eq] at * <;> omega)⟩⟩
    obtain ⟨X, Y, hXY⟩ := Disc40.sq10_of_conditions N hN0 hbadval hχsup

    rw [hNeq] at hXY
    obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℤ, X = 2 * X₀ := by
      rcases Int.even_or_odd X with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨a, by omega⟩
      · exfalso
        rcases Int.even_or_odd Y with ⟨b, hb⟩ | ⟨b, hb⟩ <;> rw [ha, hb] at hXY
        · have hK : 4 * (a ^ 2 + a + 10 * b ^ 2) + 1 = 2 * ψ := by
            linear_combination hXY
          omega
        · have hK : 4 * (a ^ 2 + a + 10 * b ^ 2 + 10 * b) + 11 = 2 * ψ := by
            linear_combination hXY
          omega
    refine ⟨R, X₀, Y, ?_⟩
    rw [hX₀] at hXY
    have h2ne : (2 : ℤ) ≠ 0 := by norm_num
    refine mul_left_cancel₀ h2ne ?_
    linear_combination (-2) * hval + hXY

theorem represents_125_even (v : ℕ) (hv4 : (Nat.mod v 4) = 3) (hv5 : ¬ 5 ∣ v) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = 2 * (v : ℤ) := by
  simp only [natRemainder_eq] at *
  obtain ⟨v₀, k, hkv, hsf⟩ := Nat.sq_mul_squarefree v
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [show (0:ℕ) ^ 2 * v₀ = 0 by ring] at hkv
    omega
  have hv₀0 : 0 < v₀ := by
    rcases Nat.eq_zero_or_pos v₀ with h | h
    · exfalso
      subst h
      rw [show k ^ 2 * 0 = 0 by ring] at hkv
      omega
    · exact h
  have hkodd : (HMod.hMod k 2) = 1 := by
    by_contra h2
    have h2' : (2:ℕ) ∣ k := by omega
    obtain ⟨j, rfl⟩ := h2'
    have : (4:ℕ) ∣ v := ⟨j ^ 2 * v₀, by rw [← hkv]; ring⟩
    omega
  have hk28 : (HMod.hMod (k ^ 2) 8) = 1 := by
    obtain ⟨a, ha⟩ : ∃ a, k = 2 * a + 1 := ⟨k / 2, by omega⟩
    obtain ⟨c, hc⟩ := Nat.even_mul_succ_self a
    have hexp : k ^ 2 = 8 * c + 1 := by
      rw [ha]
      have : (2*a+1)^2 = 4 * (a * (a+1)) + 1 := by ring
      omega
    omega
  have hv₀4 : (HMod.hMod v₀ 4) = 3 := by
    have hmul : (HMod.hMod v 4) = (HMod.hMod ((HMod.hMod (k ^ 2) 4) * (HMod.hMod v₀ 4)) 4) := by
      conv_lhs => rw [← hkv]
      rw [Nat.mul_mod]
    have hk24 : (HMod.hMod (k ^ 2) 4) = 1 := by omega
    rw [hk24] at hmul
    omega
  have hv₀5 : ¬ 5 ∣ v₀ := by
    intro hd
    exact hv5 (hkv ▸ hd.mul_left (k ^ 2))
  obtain ⟨x, y, z, hxyz⟩ := represents_125_even_core v₀ hv₀4 hv₀5 hsf
  refine ⟨(k:ℤ) * x, (k:ℤ) * y, (k:ℤ) * z, ?_⟩
  have hcast : ((k:ℤ)) ^ 2 * ((v₀ : ℕ) : ℤ) = ((v : ℕ) : ℤ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hkv
  linear_combination ((k:ℤ) ^ 2) * hxyz + 2 * hcast

end T5M

lemma odd_sign_choice_125 (X Y Z : ℤ) (hX : Odd X) (hY : Odd Y) (hZ : Odd Z) :
    ∃ X' Y' Z' q : ℤ,
      (X' = X ∨ X' = -X) ∧ (Y' = Y ∨ Y' = -Y) ∧ (Z' = Z ∨ Z' = -Z) ∧
      X' + 2 * Y' + 5 * Z' = 8 * q + 4 := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hY
  obtain ⟨c, hc⟩ := hZ
  have hcases :
      (HMod.hMod (X + 2 * Y + 5 * Z) 8) = 4 ∨ (HMod.hMod (X + 2 * Y - 5 * Z) 8) = 4 ∨
      (HMod.hMod (X - 2 * Y + 5 * Z) 8) = 4 ∨ (HMod.hMod (X - 2 * Y - 5 * Z) 8) = 4 := by
    omega
  rcases hcases with hcase | hcase | hcase | hcase
  · exact ⟨X, Y, Z, (X + 2 * Y + 5 * Z - 4) / 8,
      Or.inl rfl, Or.inl rfl, Or.inl rfl, by omega⟩
  · exact ⟨X, Y, -Z, (X + 2 * Y - 5 * Z - 4) / 8,
      Or.inl rfl, Or.inl rfl, Or.inr rfl, by omega⟩
  · exact ⟨X, -Y, Z, (X - 2 * Y + 5 * Z - 4) / 8,
      Or.inl rfl, Or.inr rfl, Or.inl rfl, by omega⟩
  · exact ⟨X, -Y, -Z, (X - 2 * Y - 5 * Z - 4) / 8,
      Or.inl rfl, Or.inr rfl, Or.inr rfl, by omega⟩

theorem descent_125_all_odd {v X Y Z : ℤ}
    (hX : Odd X) (hY : Odd Y) (hZ : Odd Z)
    (h : X ^ 2 + 2 * Y ^ 2 + 5 * Z ^ 2 = 8 * v) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = 2 * v := by
  obtain ⟨X', Y', Z', q, hXs, hYs, hZs, hsum⟩ :=
    odd_sign_choice_125 X Y Z hX hY hZ
  have hX'o : Odd X' := by
    rcases hXs with rfl | rfl
    · exact hX
    · exact hX.neg
  have hY'o : Odd Y' := by
    rcases hYs with rfl | rfl
    · exact hY
    · exact hY.neg
  have hZ'o : Odd Z' := by
    rcases hZs with rfl | rfl
    · exact hZ
    · exact hZ.neg
  obtain ⟨a, ha⟩ := hX'o
  obtain ⟨b, hb⟩ := hY'o
  obtain ⟨c, hc⟩ := hZ'o
  have h' : X' ^ 2 + 2 * Y' ^ 2 + 5 * Z' ^ 2 = 8 * v := by
    rcases hXs with rfl | rfl <;> rcases hYs with rfl | rfl <;>
      rcases hZs with rfl | rfl <;> nlinarith
  refine ⟨a - q, b - q, c - q, ?_⟩
  rw [ha, hb, hc] at hsum h'
  have hlin : a + 2 * b + 5 * c + 2 = 4 * q := by omega
  have hfour :
      4 * ((a - q) ^ 2 + 2 * (b - q) ^ 2 + 5 * (c - q) ^ 2) =
        4 * (2 * v) := by
    linear_combination h' + 4 * (-1 - 2 * q) * hlin
  nlinarith only [hfour]

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
