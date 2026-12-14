import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Ternary125Even

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.M6

open Ankeny Disc20 Disc40

def formQ6 (c B h' v x y z : ℤ) : ℤ :=
  (c * x + B * y + 2 * v * z) ^ 2 + formPsi c B h' x y

theorem c_mul_formQ6 {c B h' v : ℤ} (hch : c * h' = B ^ 2 + 20 * v)
    (x y z : ℤ) :
    c * formQ6 c B h' v x y z
      = (c + 1) * (c * x + B * y) ^ 2
        + 2 * v * (2 * c * (c * x + B * y) * z + 2 * c * v * z ^ 2 + 10 * y ^ 2) := by
  have h := c_mul_formPsi (m := 20 * v) (c := c) (b := B) (h' := h')
    (by linear_combination hch) x y
  unfold formQ6
  linear_combination h

theorem formQ6_pos {c B h' v : ℤ} (hc : 0 < c) (hv : 0 < v)
    (hch : c * h' = B ^ 2 + 20 * v) {x y z : ℤ}
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ6 c B h' v x y z := by
  unfold formQ6
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := by
      intro h0
      exact hne ⟨rfl, rfl, h0⟩
    have h1 : formPsi c B h' 0 0 = 0 := by unfold formPsi; ring
    rw [h1]
    have h2 : c * 0 + B * 0 + 2 * v * z = 2 * v * z := by ring
    rw [h2]
    positivity
  · have h1 : 0 < formPsi c B h' x y :=
      formPsi_pos (m := 20 * v) (c := c) (b := B) (h' := h') hc (by positivity) hch
        (not_and_or.mp hxy)
    nlinarith [sq_nonneg (c * x + B * y + 2 * v * z)]

theorem two_v_dvd_formQ6 {c B h' v : ℤ}
    (hch : c * h' = B ^ 2 + 20 * v) (hc1 : 2 * v ∣ c + 1)
    (hcop : IsCoprime (2 * v) c) (x y z : ℤ) :
    2 * v ∣ formQ6 c B h' v x y z := by
  have h := c_mul_formQ6 hch x y z
  have hdvd : 2 * v ∣ c * formQ6 c B h' v x y z := by
    obtain ⟨d, hd⟩ := hc1
    refine ⟨d * (c * x + B * y) ^ 2
      + (2 * c * (c * x + B * y) * z + 2 * c * v * z ^ 2 + 10 * y ^ 2), ?_⟩
    linear_combination h + (c * x + B * y) ^ 2 * hd
  exact IsCoprime.dvd_of_dvd_mul_left hcop hdvd

theorem sandwich6 {Q v : ℤ} (hv : 0 < v) (hQ : 0 < Q) (hdvd : 2 * v ∣ Q)
    (hwin : Q < 8 * v) : Q = 2 * v ∨ Q = 4 * v ∨ Q = 6 * v := by
  obtain ⟨j, rfl⟩ := hdvd
  have hj : 0 < j := by
    rcases (by omega : j ≤ 0 ∨ 0 < j) with h | h
    · exfalso
      nlinarith
    · exact h
  have hj4 : j < 4 := by nlinarith
  interval_cases j
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inr (by ring))

theorem exists_prime6 (v : ℕ) (hv : 0 < v) (hv5 : ¬ 5 ∣ v) :
    ∃ q : ℕ, q.Prime ∧ 8 * v < q ∧
      (((4 * v : ℕ) : ℤ) ∣ (q : ℤ) + 1) ∧ ((q : ℕ) : ZMod 5) = 2 := by
  haveI : NeZero (4 * v) := ⟨by positivity⟩
  haveI : NeZero ((4 * v) * 5) := ⟨by positivity⟩
  have hnot : ¬ 5 ∣ 4 * v := by
    intro h
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h with h | h
    · norm_num at h
    · exact hv5 h
  have hcop : Nat.Coprime (4 * v) 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnot).symm
  set wv : ZMod (4 * v) := -1 with hwv
  have hwvu : IsUnit wv := IsUnit.neg isUnit_one
  set w5 : ZMod 5 := 2 with hw5
  have hw5u : IsUnit w5 := by
    refine ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  set e2 := ZMod.chineseRemainder hcop with he2
  set α : ZMod ((4 * v) * 5) := e2.symm (wv, w5) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hwvu, hw5u⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod hunitα (8 * v)
  have hsplit : ((q : ZMod (4 * v)), (q : ZMod 5)) = (wv, w5) := by
    have h1 : e2 ((q : ℕ) : ZMod ((4 * v) * 5)) = (wv, w5) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  refine ⟨q, hqp, hqgt, ?_, ?_⟩
  · have h1 : (q : ZMod (4 * v)) = wv := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : (((q : ℤ) + 1 : ℤ) : ZMod (4 * v)) = 0 := by
      push_cast
      rw [h1, hwv]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * v)).mp h2
  · have h1 : (q : ZMod 5) = w5 := (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    rw [h1, hw5]

open scoped NumberTheorySymbols in
theorem jacobi_chain6 (v q : ℕ) (hv4 : (Nat.mod v 4) = 1)
    (hq2 : (Nat.mod q 2) = 1) (hdvd4 : (((4 * v : ℕ) : ℤ) ∣ (q : ℤ) + 1))
    (hq5 : ((q : ℕ) : ZMod 5) = 2) :
    J((-(5 * ((v : ℕ) : ℤ))) | q) = 1 := by
  simp only [natRemainder_eq] at *
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have hvodd : (HMod.hMod v 2) = 1 := by omega
  have hoddv : Odd v := Nat.odd_iff.mpr hvodd
  have hq4 : (HMod.hMod q 4) = 3 := by
    have h4dvd : (4 : ℤ) ∣ (((4 * v : ℕ) : ℤ)) := by
      refine ⟨(v : ℤ), ?_⟩
      push_cast
      ring
    obtain ⟨k, hk⟩ := dvd_trans h4dvd hdvd4
    omega
  have hsplit : J((-(5 * ((v : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((5 : ℤ) | q) * J(((v : ℕ) : ℤ) | q)) := by
    rw [show (-(5 * ((v : ℕ) : ℤ))) = (-1) * (5 * ((v : ℕ) : ℤ)) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left]
  have e1 : J((-1 : ℤ) | q) = -1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hq2, hq4]
  have e5 : J((5 : ℤ) | q) = -1 := by
    have h5q : J(((5 : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | 5) :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hoddq
    have hq25 : ((q : ℤ)) ≡ (2 : ℤ) [ZMOD (5 : ℕ)] := by
      have h0 : (((q : ℤ) - 2 : ℤ) : ZMod 5) = 0 := by
        push_cast
        rw [hq5]
        ring
      exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0))
    have hq5J : J(((q : ℕ) : ℤ) | 5) = J((2 : ℤ) | 5) := jacobiSym.mod_left' hq25
    have h25 : J((2 : ℤ) | 5) = -1 := by
      rw [jacobiSym.at_two (by decide : Odd 5), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    calc J((5 : ℤ) | q) = J(((5 : ℕ) : ℤ) | q) := by norm_num
      _ = J(((q : ℕ) : ℤ) | 5) := h5q
      _ = J((2 : ℤ) | 5) := hq5J
      _ = -1 := h25
  have hqv : J(((q : ℕ) : ℤ) | v) = 1 := by
    have hdvdv : (((v : ℕ) : ℤ) ∣ (q : ℤ) + 1) := by
      apply dvd_trans ?_ hdvd4
      refine ⟨4, ?_⟩
      push_cast
      ring
    have hmodeq : ((q : ℤ)) ≡ (-1 : ℤ) [ZMOD (v : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (q : ℤ) - (-1) = (q : ℤ) + 1 by ring]
        exact hdvdv))
    have h1 : J(((q : ℕ) : ℤ) | v) = J((-1 : ℤ) | v) := jacobiSym.mod_left' hmodeq
    rw [h1, jacobiSym.at_neg_one hoddv, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hvodd, hv4]
  have ev : J(((v : ℕ) : ℤ) | q) = 1 := by
    have hvq : J(((v : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | v) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hv4 hoddq
    rw [hvq, hqv]
  rw [hsplit, e1, e5, ev]
  ring

theorem exists_data6 (v : ℕ) (hv4 : (Nat.mod v 4) = 1) (hv5 : ¬ 5 ∣ v) :
    ∃ (q : ℕ) (B h' : ℤ), q.Prime ∧ 8 * v < q ∧
      (q : ℤ) * h' = B ^ 2 + 20 * (v : ℤ) ∧
      (2 * (v : ℤ) ∣ (q : ℤ) + 1) ∧
      IsCoprime (2 * (v : ℤ)) (q : ℤ) ∧ (Nat.mod q 4) = 3 := by
  simp only [natRemainder_eq] at *
  have hv0 : 0 < v := by omega
  obtain ⟨q, hqp, hqgt, hdvd4, hq5⟩ := exists_prime6 v hv0 hv5
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : (HMod.hMod q 2) = 1 := by
    rcases hqp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hJ := jacobi_chain6 v q hv4 hq2 hdvd4 hq5
  have hsq : IsSquare ((-(5 * ((v : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ (2 * (r.val : ℤ)) ^ 2 + 20 * (v : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_val, ZMod.cast_id]
    linear_combination -4 * hr
  obtain ⟨h', hh'⟩ := hb₀
  have hdvd2 : 2 * (v : ℤ) ∣ (q : ℤ) + 1 := by
    apply dvd_trans ?_ hdvd4
    refine ⟨2, ?_⟩
    push_cast
    ring
  have hcop : IsCoprime (2 * (v : ℤ)) (q : ℤ) := by
    obtain ⟨k, hk⟩ := hdvd2
    exact ⟨k, -1, by linear_combination -hk⟩
  have hq4 : (HMod.hMod q 4) = 3 := by
    have h4dvd : (4 : ℤ) ∣ (((4 * v : ℕ) : ℤ)) := by
      refine ⟨(v : ℤ), ?_⟩
      push_cast
      ring
    obtain ⟨k, hk⟩ := dvd_trans h4dvd hdvd4
    omega
  refine ⟨q, 2 * (r.val : ℤ), h', hqp, hqgt, ?_, hdvd2, hcop, hq4⟩
  linarith [hh']

private lemma gamma_five_half6 :
    Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma sqrt_five_lt6 : Real.sqrt 5 < 2.237 := by
  rw [show (2.237 : ℝ) = Real.sqrt (2.237 ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_eight_gt6 : (2.828 : ℝ) < Real.sqrt 8 := by
  rw [show (2.828 : ℝ) = Real.sqrt (2.828 ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma volume_const6 {x : ℝ} (hx : 0 < x) :
    8 * (4 * Real.sqrt 5 * (x * Real.sqrt x))
      < Real.sqrt (8 * x) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have h8x : Real.sqrt (8 * x) = Real.sqrt 8 * Real.sqrt x :=
    Real.sqrt_mul (by norm_num) x
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h88 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 8 * Real.sqrt x) ^ 3
      = 8 * Real.sqrt 8 * (x * Real.sqrt x) := by
    calc
      (Real.sqrt 8 * Real.sqrt x) ^ 3 =
          (Real.sqrt 8 * Real.sqrt 8) * Real.sqrt 8 *
            ((Real.sqrt x * Real.sqrt x) * Real.sqrt x) := by ring
      _ = 8 * Real.sqrt 8 * (x * Real.sqrt x) := by rw [h88, hxx]
  rw [gamma_five_half6, h8x, hgam, hcube]
  rw [show 8 * Real.sqrt 8 * (x * Real.sqrt x) * (4 / 3 * Real.pi)
      = (8 * Real.sqrt 8 * (4 / 3 * Real.pi)) * (x * Real.sqrt x) by ring,
    show 8 * (4 * Real.sqrt 5 * (x * Real.sqrt x))
      = (32 * Real.sqrt 5) * (x * Real.sqrt x) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hx hsx)
  have hcoef : (4.186 : ℝ) < 4 / 3 * Real.pi := by nlinarith
  have hprod : (2.828 : ℝ) * 4.186 < Real.sqrt 8 * (4 / 3 * Real.pi) := by
    calc
      (2.828 : ℝ) * 4.186 < Real.sqrt 8 * 4.186 :=
        mul_lt_mul_of_pos_right sqrt_eight_gt6 (by norm_num)
      _ < Real.sqrt 8 * (4 / 3 * Real.pi) :=
        mul_lt_mul_of_pos_left hcoef (by positivity)
  nlinarith [sqrt_five_lt6]

private noncomputable def matM6 (v c B : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c, B, 2 * v;
     Real.sqrt c, B / Real.sqrt c, 0;
     0, Real.sqrt (20 * v / c), 0]

private lemma matM6_entries (v c B : ℝ) (w : Fin 3 → ℝ) :
    (matM6 v c B).mulVec w 0 = c * w 0 + B * w 1 + 2 * v * w 2
    ∧ (matM6 v c B).mulVec w 1 = Real.sqrt c * w 0 + B / Real.sqrt c * w 1
    ∧ (matM6 v c B).mulVec w 2 = Real.sqrt (20 * v / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM6, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM6_det {v c B : ℝ} (hc : 0 < c) :
    (matM6 v c B).det = 4 * Real.sqrt 5 * (v * Real.sqrt v) := by
  have h1 : Real.sqrt c * Real.sqrt (20 * v / c) = Real.sqrt (20 * v) := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  have h20 : Real.sqrt (20 * v) = 2 * Real.sqrt 5 * Real.sqrt v := by
    have hsplit : Real.sqrt (20 * v) = Real.sqrt 20 * Real.sqrt v :=
      Real.sqrt_mul (by norm_num) v
    have hs20 : Real.sqrt 20 = 2 * Real.sqrt 5 := by
      have hs4 : Real.sqrt (4 : ℝ) = 2 :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
      calc
        Real.sqrt 20 = Real.sqrt 4 * Real.sqrt 5 := by
          rw [show (20 : ℝ) = 4 * 5 by norm_num, Real.sqrt_mul (by norm_num)]
        _ = 2 * Real.sqrt 5 := by rw [hs4]
    rw [hsplit, hs20]
  rw [matM6, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (2 * v) * h1 + (2 * v) * h20

private lemma matM6_normsq {v c B h' : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 20 * v) (w : Fin 3 → ℝ) :
    ((matM6 v c B).mulVec w 0) ^ 2 + ((matM6 v c B).mulVec w 1) ^ 2
      + ((matM6 v c B).mulVec w 2) ^ 2
      = (c * w 0 + B * w 1 + 2 * v * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * B * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM6_entries v c B w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set u : ℝ := Real.sqrt (20 * v / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hu : u * u * c = 20 * v := by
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
private theorem exists_point6_real {v c B h' : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 20 * v) :
    ∃ n : Fin 3 → ℤ, ¬ (n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (c * (n 0 : ℝ) + B * (n 1 : ℝ) + 2 * v * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * B * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 8 * v := by
  have hdet : LinearMap.det (Matrix.toLin' (matM6 v c B))
      = 4 * Real.sqrt 5 * (v * Real.sqrt v) := by
    rw [LinearMap.det_toLin']
    exact matM6_det hc
  have hdetpos : (0 : ℝ) < 4 * Real.sqrt 5 * (v * Real.sqrt v) := by
    positivity
  obtain ⟨n, hn0, hnlt⟩ := exists_int_point_of_det (M := matM6 v c B)
    (lam := 8 * v) (by positivity)
    (by rw [hdet]; exact hdetpos.ne')
    (by
      rw [hdet, abs_of_pos hdetpos]
      exact volume_const6 hv)
  refine ⟨n, hn0, ?_⟩
  rwa [matM6_normsq hv hc hch] at hnlt

theorem exists_point6 {v : ℕ} (hv : 0 < v) {c B h' : ℤ} (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 20 * (v : ℤ)) :
    ∃ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧
      formQ6 c B h' (v : ℤ) x y z < 8 * (v : ℤ) := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (B : ℝ) ^ 2 + 20 * (v : ℝ) := by
    exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point6_real hvR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ6 c B h' (v : ℤ) (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((8 * (v : ℤ) : ℤ) : ℝ) := by
    unfold formQ6 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

private lemma zmod4_lattice6 : ∀ c B h v x y z : ZMod 4,
    c = 3 → v = 1 → c * h = B ^ 2 →
      (c * x + B * y + 2 * v * z) ^ 2 +
        (c * x ^ 2 + 2 * B * x * y + h * y ^ 2) = 0 := by decide

theorem four_dvd_formQ6 {c B h' v : ℤ} (hc4 : (Int.emod c 4) = 3) (hv4 : (Int.emod v 4) = 1)
    (hch : c * h' = B ^ 2 + 20 * v) (x y z : ℤ) :
    (4 : ℤ) ∣ formQ6 c B h' v x y z := by
  simp only [intRemainder_eq] at *
  have hcm : ((c : ℤ) : ZMod 4) = 3 := by
    have h0 : ((c - 3 : ℤ) : ZMod 4) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨(c - 3) / 4, by omega⟩
    push_cast at h0 ⊢
    linear_combination h0
  have hvm : ((v : ℤ) : ZMod 4) = 1 := by
    have h0 : ((v - 1 : ℤ) : ZMod 4) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨v / 4, by omega⟩
    push_cast at h0 ⊢
    linear_combination h0
  have hrel : ((c : ℤ) : ZMod 4) * ((h' : ℤ) : ZMod 4)
      = ((B : ℤ) : ZMod 4) ^ 2 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 4)) hch
    push_cast at h
    have h20 : (20 : ZMod 4) = 0 := by decide
    rw [h20, zero_mul, add_zero] at h
    exact h
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp ?_
  have hkey := zmod4_lattice6 ((c : ℤ) : ZMod 4) ((B : ℤ) : ZMod 4)
    ((h' : ℤ) : ZMod 4) ((v : ℤ) : ZMod 4) ((x : ℤ) : ZMod 4)
    ((y : ℤ) : ZMod 4) ((z : ℤ) : ZMod 4) hcm hvm hrel
  unfold formQ6 formPsi
  push_cast
  exact hkey

theorem exists_value6 (v : ℕ) (hv4 : (Nat.mod v 4) = 1) (hv5 : ¬ 5 ∣ v) :
    ∃ (q : ℕ) (B h' x y z : ℤ), q.Prime ∧ 8 * v < q ∧
      (q : ℤ) * h' = B ^ 2 + 20 * (v : ℤ) ∧
      formQ6 (q : ℤ) B h' (v : ℤ) x y z = 4 * (v : ℤ) := by
  simp only [natRemainder_eq] at *
  have hv0 : 0 < v := by omega
  obtain ⟨q, B, h', hqp, hqgt, hch, hdvd2, hcop, hq4⟩ := exists_data6 v hv4 hv5
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  obtain ⟨x, y, z, hne, hlt⟩ := exists_point6 hv0 hq0 hch
  have hQpos := formQ6_pos hq0 (by exact_mod_cast hv0) hch hne
  have hQdvd := two_v_dvd_formQ6 hch hdvd2 hcop x y z
  have hsand := sandwich6 (by exact_mod_cast hv0) hQpos hQdvd hlt
  have h4dvd := four_dvd_formQ6 (by (simp only [natRemainder_eq, intRemainder_eq] at * <;> omega)) (by (simp only [natRemainder_eq, intRemainder_eq] at * <;> omega)) hch x y z
  rcases hsand with hQ | hQ | hQ
  · exfalso
    obtain ⟨k, hk⟩ := h4dvd
    have hvodd : (HMod.hMod (v : ℤ) 2) = 1 := by omega
    omega
  · exact ⟨q, B, h', x, y, z, hqp, hqgt, hch, hQ⟩
  · exfalso
    obtain ⟨k, hk⟩ := h4dvd
    have hvodd : (HMod.hMod (v : ℤ) 2) = 1 := by omega
    omega

private lemma zmod4_odd_base6 : ∀ q v s a y : ZMod 4,
    q = 3 → v = 1 → (s = 1 ∨ s = 3) →
      q * s = a ^ 2 + 5 * v * y ^ 2 → s = 3 := by decide

private lemma zmod8_two_base6 : ∀ q v s a y : ZMod 8,
    (q = 3 ∨ q = 7) → v = 1 → (s = 2 ∨ s = 6) →
      q * s = a ^ 2 + 5 * v * y ^ 2 → s = 2 := by decide

private lemma zmod4_even_variables6 : ∀ q v a y : ZMod 4,
    q = 3 → v = 1 → a ^ 2 + 5 * v * y ^ 2 = 0 →
      (a = 0 ∨ a = 2) ∧ (y = 0 ∨ y = 2) := by decide

private lemma odd_base6 {q v s : ℕ} {a y : ℤ}
    (hq4 : (Nat.mod q 4) = 3) (hv4 : (Nat.mod v 4) = 1) (hsodd : (Nat.mod s 2) = 1)
    (heq : (q : ℤ) * (s : ℤ) = a ^ 2 + 5 * (v : ℤ) * y ^ 2) :
    (Nat.mod s 4) = 3 := by
  simp only [natRemainder_eq] at *
  have hqm : (q : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod q 4, hq4]
    norm_num
  have hvm : (v : ZMod 4) = 1 := by
    rw [← ZMod.natCast_mod v 4, hv4]
    norm_num
  have hscases : (HMod.hMod s 4) = 1 ∨ (HMod.hMod s 4) = 3 := by omega
  have hsmc : (s : ZMod 4) = 1 ∨ (s : ZMod 4) = 3 := by
    rcases hscases with hs | hs
    · refine Or.inl ?_
      rw [← ZMod.natCast_mod s 4, hs]
      norm_num
    · refine Or.inr ?_
      rw [← ZMod.natCast_mod s 4, hs]
      norm_num
  have heqm : (q : ZMod 4) * (s : ZMod 4)
      = ((a : ℤ) : ZMod 4) ^ 2 + 5 * (v : ZMod 4) * ((y : ℤ) : ZMod 4) ^ 2 := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 4)) heq
  have hsm := zmod4_odd_base6 (q : ZMod 4) (v : ZMod 4) (s : ZMod 4)
    ((a : ℤ) : ZMod 4) ((y : ℤ) : ZMod 4) hqm hvm hsmc heqm
  rcases hscases with hs | hs
  · exfalso
    have : (1 : ZMod 4) = 3 := by
      rw [← hsm, ← ZMod.natCast_mod s 4, hs]
      norm_num
    exact (by decide : (1 : ZMod 4) ≠ 3) this
  · exact hs

private lemma two_base6 {q v s : ℕ} {a y : ℤ}
    (hq4 : (Nat.mod q 4) = 3) (hv8 : (Nat.mod v 8) = 1) (hs2 : (Nat.mod s 4) = 2)
    (heq : (q : ℤ) * (s : ℤ) = a ^ 2 + 5 * (v : ℤ) * y ^ 2) :
    (Nat.mod s 8) = 2 := by
  simp only [natRemainder_eq] at *
  have hqcases : (HMod.hMod q 8) = 3 ∨ (HMod.hMod q 8) = 7 := by omega
  have hqm : (q : ZMod 8) = 3 ∨ (q : ZMod 8) = 7 := by
    rcases hqcases with hq | hq
    · refine Or.inl ?_
      rw [← ZMod.natCast_mod q 8, hq]
      norm_num
    · refine Or.inr ?_
      rw [← ZMod.natCast_mod q 8, hq]
      norm_num
  have hvm : (v : ZMod 8) = 1 := by
    rw [← ZMod.natCast_mod v 8, hv8]
    norm_num
  have hscases : (HMod.hMod s 8) = 2 ∨ (HMod.hMod s 8) = 6 := by omega
  have hsmc : (s : ZMod 8) = 2 ∨ (s : ZMod 8) = 6 := by
    rcases hscases with hs | hs
    · refine Or.inl ?_
      rw [← ZMod.natCast_mod s 8, hs]
      norm_num
    · refine Or.inr ?_
      rw [← ZMod.natCast_mod s 8, hs]
      norm_num
  have heqm : (q : ZMod 8) * (s : ZMod 8)
      = ((a : ℤ) : ZMod 8) ^ 2 + 5 * (v : ZMod 8) * ((y : ℤ) : ZMod 8) ^ 2 := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 8)) heq
  have hsm := zmod8_two_base6 (q : ZMod 8) (v : ZMod 8) (s : ZMod 8)
    ((a : ℤ) : ZMod 8) ((y : ℤ) : ZMod 8) hqm hvm hsmc heqm
  rcases hscases with hs | hs
  · exact hs
  · exfalso
    have : (6 : ZMod 8) = 2 := by
      rw [← hsm, ← ZMod.natCast_mod s 8, hs]
      norm_num
    exact (by decide : (6 : ZMod 8) ≠ 2) this

private lemma even_variables6 {q v s : ℕ} {a y : ℤ}
    (hq4 : (Nat.mod q 4) = 3) (hv4 : (Nat.mod v 4) = 1) (hs4 : 4 ∣ s)
    (heq : (q : ℤ) * (s : ℤ) = a ^ 2 + 5 * (v : ℤ) * y ^ 2) :
    (∃ a₀ : ℤ, a = 2 * a₀) ∧ ∃ y₀ : ℤ, y = 2 * y₀ := by
  simp only [natRemainder_eq] at *
  have hqm : (q : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod q 4, hq4]
    norm_num
  have hvm : (v : ZMod 4) = 1 := by
    rw [← ZMod.natCast_mod v 4, hv4]
    norm_num
  have hsz : (s : ZMod 4) = 0 := by
    obtain ⟨k, rfl⟩ := hs4
    push_cast
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul]
  have heqm : ((a : ℤ) : ZMod 4) ^ 2
      + 5 * (v : ZMod 4) * ((y : ℤ) : ZMod 4) ^ 2 = 0 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 4)) heq
    push_cast at h
    rw [hsz, mul_zero] at h
    exact h.symm
  obtain ⟨ha, hy⟩ := zmod4_even_variables6 (q : ZMod 4) (v : ZMod 4)
    ((a : ℤ) : ZMod 4) ((y : ℤ) : ZMod 4) hqm hvm heqm
  have lift_even : ∀ w : ℤ, (((w : ℤ) : ZMod 4) = 0 ∨ ((w : ℤ) : ZMod 4) = 2) →
      ∃ w₀ : ℤ, w = 2 * w₀ := by
    intro w hw
    rcases hw with hw | hw
    · have hd : (4 : ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hw
      obtain ⟨k, hk⟩ := hd
      exact ⟨2 * k, by linear_combination hk⟩
    · have hz : (((w - 2 : ℤ)) : ZMod 4) = 0 := by
        push_cast
        linear_combination hw
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hz
      exact ⟨2 * k + 1, by linear_combination hk⟩
  exact ⟨lift_even a ha, lift_even y hy⟩

private theorem shape_aux6 (q v : ℕ) (hq4 : (Nat.mod q 4) = 3) (hv8 : (Nat.mod v 8) = 1) :
    ∀ s : ℕ, 0 < s → ∀ a y : ℤ,
      (q : ℤ) * (s : ℤ) = a ^ 2 + 5 * (v : ℤ) * y ^ 2 →
      ∃ e m : ℕ, s = 2 ^ e * m ∧ (Nat.mod m 2) = 1 ∧
        (((Nat.mod e 2) = 0 ∧ (Nat.mod m 4) = 3) ∨ ((Nat.mod e 2) = 1 ∧ (Nat.mod m 4) = 1)) := by
  simp only [natRemainder_eq] at *
  intro s
  induction s using Nat.strong_induction_on with
  | _ s IH =>
    intro hs0 a y heq
    have hv4 : (HMod.hMod v 4) = 1 := by omega
    rcases (by omega : (HMod.hMod s 2) = 1 ∨ (HMod.hMod s 4) = 2 ∨ (HMod.hMod s 4) = 0) with hsodd | hs2 | hs4
    · exact ⟨0, s, by simp, hsodd, Or.inl ⟨by norm_num, odd_base6 hq4 hv4 hsodd heq⟩⟩
    · set m := s / 2 with hm
      have hsm : s = 2 * m := by omega
      have hmod8 := two_base6 hq4 hv8 hs2 heq
      have hmod4 : (HMod.hMod m 4) = 1 := by (simp only [natRemainder_eq] at * <;> omega)
      exact ⟨1, m, by rw [hsm]; ring, by omega, Or.inr ⟨by norm_num, hmod4⟩⟩
    · have h4dvd : 4 ∣ s := ⟨s / 4, by omega⟩
      obtain ⟨⟨a₀, ha₀⟩, y₀, hy₀⟩ := even_variables6 hq4 hv4 h4dvd heq
      set s₀ := s / 4 with hs₀def
      have hsdec : s = 4 * s₀ := by omega
      have hs₀0 : 0 < s₀ := by omega
      have hs₀lt : s₀ < s := by omega
      have heq₀ : (q : ℤ) * (s₀ : ℤ)
          = a₀ ^ 2 + 5 * (v : ℤ) * y₀ ^ 2 := by
        rw [ha₀, hy₀, hsdec] at heq
        push_cast at heq
        have hfour : 4 * ((q : ℤ) * (s₀ : ℤ)) =
            4 * (a₀ ^ 2 + 5 * (v : ℤ) * y₀ ^ 2) := by
          linear_combination heq
        nlinarith only [hfour]
      obtain ⟨e, m, hfac, hmod2, hshape⟩ := IH s₀ hs₀lt hs₀0 a₀ y₀ heq₀
      refine ⟨e + 2, m, ?_, hmod2, ?_⟩
      · rw [hsdec, hfac, pow_add]
        norm_num
        ring
      · rcases hshape with ⟨he, hm⟩ | ⟨he, hm⟩
        · exact Or.inl ⟨by omega, hm⟩
        · exact Or.inr ⟨by omega, hm⟩

private lemma zmod4_r_odd6 : ∀ q v s r a y z : ZMod 4,
    q = 3 → v = 1 → s = v - r ^ 2 →
      q * s = a ^ 2 + 5 * v * y ^ 2 → r = a + v * z →
      r = 1 ∨ r = 3 := by decide

private theorem shape_even_branch6 {q v : ℕ} {R A y z ψ : ℤ}
    (hq4 : (Nat.mod q 4) = 3) (hv4 : (Nat.mod v 4) = 1) (hψ0 : 0 < ψ)
    (hRpar : ∃ r : ℤ, R = 2 * r)
    (hval : 4 * (v : ℤ) = R ^ 2 + ψ)
    (hR : R = A + 2 * (v : ℤ) * z)
    (hcψ : (q : ℤ) * ψ = A ^ 2 + 20 * (v : ℤ) * y ^ 2) :
    ∃ e m : ℕ, (2 * ψ).toNat = 2 ^ e * m ∧ (Nat.mod m 2) = 1 ∧
      (((Nat.mod e 2) = 0 ∧ (Nat.mod m 4) = 1) ∨ ((Nat.mod e 2) = 1 ∧ (Nat.mod m 4) = 3)) := by
  simp only [natRemainder_eq] at *
  obtain ⟨r, hr⟩ := hRpar
  obtain ⟨a, ha⟩ : ∃ a : ℤ, A = 2 * a := by
    refine ⟨r - (v : ℤ) * z, ?_⟩
    rw [hr] at hR
    linear_combination -hR
  have hspos : 0 < (v : ℤ) - r ^ 2 := by
    rw [hr] at hval
    nlinarith
  set s : ℕ := ((v : ℤ) - r ^ 2).toNat with hsdef
  have hsZ : (s : ℤ) = (v : ℤ) - r ^ 2 := Int.toNat_of_nonneg hspos.le
  have hs0 : 0 < s := by omega
  have hψs : ψ = 4 * (s : ℤ) := by
    rw [hr] at hval
    linear_combination -hval - 4 * hsZ
  have heq : (q : ℤ) * (s : ℤ) = a ^ 2 + 5 * (v : ℤ) * y ^ 2 := by
    rw [ha, hψs] at hcψ
    have hfour : 4 * ((q : ℤ) * (s : ℤ)) =
        4 * (a ^ 2 + 5 * (v : ℤ) * y ^ 2) := by
      linear_combination hcψ
    nlinarith only [hfour]
  have hra : r = a + (v : ℤ) * z := by
    rw [hr, ha] at hR
    have htwo : 2 * r = 2 * (a + (v : ℤ) * z) := by linear_combination hR
    nlinarith only [htwo]
  have hqm : (q : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod q 4, hq4]
    norm_num
  have hvm : (v : ZMod 4) = 1 := by
    rw [← ZMod.natCast_mod v 4, hv4]
    norm_num
  have hsrelm : (s : ZMod 4) = (v : ZMod 4) - ((r : ℤ) : ZMod 4) ^ 2 := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 4)) hsZ
  have heqm : (q : ZMod 4) * (s : ZMod 4) = ((a : ℤ) : ZMod 4) ^ 2
      + 5 * (v : ZMod 4) * ((y : ℤ) : ZMod 4) ^ 2 := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 4)) heq
  have hram : ((r : ℤ) : ZMod 4) = ((a : ℤ) : ZMod 4)
      + (v : ZMod 4) * ((z : ℤ) : ZMod 4) := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 4)) hra
  have hrm := zmod4_r_odd6 (q : ZMod 4) (v : ZMod 4) (s : ZMod 4)
    ((r : ℤ) : ZMod 4) ((a : ℤ) : ZMod 4) ((y : ℤ) : ZMod 4)
    ((z : ℤ) : ZMod 4) hqm hvm hsrelm heqm hram
  have hrmod : (HMod.hMod r 4) = 1 ∨ (HMod.hMod r 4) = 3 := by
    rcases (by omega : (HMod.hMod r 4) = 0 ∨ (HMod.hMod r 4) = 1 ∨ (HMod.hMod r 4) = 2 ∨ (HMod.hMod r 4) = 3) with
      h0 | h1 | h2 | h3
    · exfalso
      have hcast : ((r : ℤ) : ZMod 4) = 0 := by
        rw [← ZMod.intCast_mod r 4]
        change ((((HMod.hMod r (4 : ℤ)) : ℤ)) : ZMod 4) = 0
        rw [h0]
        norm_num
      rcases hrm with h | h
      · exact (by decide : (0 : ZMod 4) ≠ 1) (hcast.symm.trans h)
      · exact (by decide : (0 : ZMod 4) ≠ 3) (hcast.symm.trans h)
    · exact Or.inl h1
    · exfalso
      have hcast : ((r : ℤ) : ZMod 4) = 2 := by
        rw [← ZMod.intCast_mod r 4]
        change ((((HMod.hMod r (4 : ℤ)) : ℤ)) : ZMod 4) = 2
        rw [h2]
        norm_num
      rcases hrm with h | h
      · exact (by decide : (2 : ZMod 4) ≠ 1) (hcast.symm.trans h)
      · exact (by decide : (2 : ZMod 4) ≠ 3) (hcast.symm.trans h)
    · exact Or.inr h3
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℤ, r = 2 * r₀ + 1 := ⟨r / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, v = 4 * t + 1 := ⟨v / 4, by omega⟩
  have hs4Z : (s : ℤ) = 4 * ((t : ℤ) - r₀ ^ 2 - r₀) := by
    rw [hsZ, ht, hr₀]
    push_cast
    ring
  have hs4 : 4 ∣ s := by
    have hs4I : (4 : ℤ) ∣ (s : ℤ) :=
      ⟨(t : ℤ) - r₀ ^ 2 - r₀, hs4Z⟩
    exact Int.natCast_dvd_natCast.mp hs4I
  obtain ⟨⟨a₀, ha₀⟩, y₀, hy₀⟩ := even_variables6 hq4 hv4 hs4 heq
  set s₀ := s / 4 with hs₀def
  have hsdec : s = 4 * s₀ := by omega
  have hs₀0 : 0 < s₀ := by omega
  have heq₀ : (q : ℤ) * (s₀ : ℤ) = a₀ ^ 2 + 5 * (v : ℤ) * y₀ ^ 2 := by
    rw [ha₀, hy₀, hsdec] at heq
    push_cast at heq
    have hfour : 4 * ((q : ℤ) * (s₀ : ℤ)) =
        4 * (a₀ ^ 2 + 5 * (v : ℤ) * y₀ ^ 2) := by
      linear_combination heq
    nlinarith only [hfour]
  have hN : (2 * ψ).toNat = 8 * s := by
    have hcast : (((2 * ψ).toNat : ℕ) : ℤ) = 8 * (s : ℤ) := by
      rw [Int.toNat_of_nonneg (by positivity), hψs]
      ring
    exact_mod_cast hcast
  rcases (by omega : (HMod.hMod s₀ 2) = 1 ∨ (HMod.hMod s₀ 2) = 0) with hs₀odd | hs₀even
  · have hm4 := odd_base6 hq4 hv4 hs₀odd heq₀
    refine ⟨5, s₀, ?_, hs₀odd, Or.inr ⟨by norm_num, hm4⟩⟩
    rw [hN, hsdec]
    norm_num
    ring
  · have hs8 : 8 ∣ s := ⟨s₀ / 2, by omega⟩
    obtain ⟨w, hw⟩ := Int.even_mul_succ_self r₀
    have hr8 : r ^ 2 = 8 * w + 1 := by
      rw [hr₀]
      linear_combination 4 * hw
    have hv8 : (HMod.hMod v 8) = 1 := by
      obtain ⟨d, hd⟩ := hs8
      have hvr : (v : ℤ) = (s : ℤ) + r ^ 2 := by linear_combination -hsZ
      omega
    obtain ⟨e, m, hfac, hm2, hshape⟩ := shape_aux6 q v hq4 hv8 s₀ hs₀0 a₀ y₀ heq₀
    refine ⟨e + 5, m, ?_, hm2, ?_⟩
    · rw [hN, hsdec, hfac, pow_add]
      norm_num
      ring
    · rcases hshape with ⟨he, hm⟩ | ⟨he, hm⟩
      · exact Or.inr ⟨by (simp only [natRemainder_eq] at * <;> omega), hm⟩
      · exact Or.inl ⟨by (simp only [natRemainder_eq] at * <;> omega), hm⟩

private lemma bad_pv6 {p v : ℕ} [hp : Fact p.Prime]
    (hbad : ¬ IsSquare (-5 : ZMod p)) (hpv : p ∣ v) (hsf : Squarefree v)
    {c ψ A y R z : ℤ}
    (hc1 : 2 * (v : ℤ) ∣ c + 1) (hcψ : c * ψ = A ^ 2 + 20 * (v : ℤ) * y ^ 2)
    (hR : R = A + 2 * (v : ℤ) * z) (hval : 4 * (v : ℤ) = R ^ 2 + ψ) :
    ¬ (p : ℤ) ∣ ψ := by
  intro hpψ
  have hp2 : p ≠ 2 := by
    intro h2
    refine hbad ⟨1, ?_⟩
    have htwo : (2 : ZMod p) = 0 := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) h2
      rw [ZMod.natCast_self] at hcast
      exact hcast.symm
    linear_combination (-3 : ZMod p) * htwo
  have hpZ : Prime (p : ℤ) := by
    rw [Int.prime_iff_natAbs_prime]
    simpa using hp.out
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨v₁, hv₁⟩ := hpv
  have hvz : (v : ℤ) = (p : ℤ) * (v₁ : ℤ) := by exact_mod_cast hv₁
  have hpv₁ : ¬ p ∣ v₁ := by
    intro hd
    obtain ⟨w, rfl⟩ := hd
    exact absurd (Nat.isUnit_iff.mp (hsf p ⟨w, by rw [hv₁]; ring⟩))
      (by have := hp.out.two_le; omega)
  obtain ⟨ψ₁, hψ₁⟩ := hpψ
  have hpR : (p : ℤ) ∣ R := by
    refine hpZ.dvd_of_dvd_pow (n := 2) ⟨4 * (v₁ : ℤ) - ψ₁, ?_⟩
    rw [hψ₁, hvz] at hval
    linear_combination -hval
  obtain ⟨R₁, hR₁⟩ := hpR
  have hpA : (p : ℤ) ∣ A := ⟨R₁ - 2 * (v₁ : ℤ) * z, by
    rw [hR₁, hvz] at hR
    linear_combination -hR⟩
  obtain ⟨A₁, hA₁⟩ := hpA
  have hψeq : 4 * (v₁ : ℤ) = (p : ℤ) * R₁ ^ 2 + ψ₁ := by
    rw [hψ₁, hR₁, hvz] at hval
    refine mul_left_cancel₀ hpne ?_
    linear_combination hval
  have hcψ₁ : c * ψ₁ = (p : ℤ) * A₁ ^ 2 + 20 * (v₁ : ℤ) * y ^ 2 := by
    rw [hψ₁, hA₁, hvz] at hcψ
    refine mul_left_cancel₀ hpne ?_
    linear_combination hcψ
  have hpc1 : (p : ℤ) ∣ c + 1 := by
    apply dvd_trans ?_ hc1
    refine ⟨2 * (v₁ : ℤ), ?_⟩
    rw [hvz]
    ring
  have hcm : ((c : ℤ) : ZMod p) = -1 := by
    have h0 : (((c + 1 : ℤ)) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpc1
    push_cast at h0
    linear_combination h0
  have hψv : ((ψ₁ : ℤ) : ZMod p) = 4 * ((v₁ : ℤ) : ZMod p) := by
    have h := congrArg (fun t : ℤ => (t : ZMod p)) hψeq
    push_cast at h
    rw [ZMod.natCast_self] at h
    push_cast
    linear_combination -h
  have hcψm : ((c : ℤ) : ZMod p) * ((ψ₁ : ℤ) : ZMod p)
      = 20 * ((v₁ : ℤ) : ZMod p) * ((y : ℤ) : ZMod p) ^ 2 := by
    have h := congrArg (fun t : ℤ => (t : ZMod p)) hcψ₁
    push_cast at h
    rw [ZMod.natCast_self] at h
    push_cast
    linear_combination h
  have hv₁ne : ((v₁ : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (v₁ : ℤ) p).mp h0
    exact hpv₁ (by exact_mod_cast hd)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h0
    have hp2dvd : p ∣ 2 := hp.out.dvd_of_dvd_pow (n := 2) (by
      norm_num
      exact hd)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp hp2dvd)
  have hkey : (4 : ZMod p) * ((v₁ : ℤ) : ZMod p) *
      (5 * ((y : ℤ) : ZMod p) ^ 2 + 1) = 0 := by
    rw [hψv, hcm] at hcψm
    linear_combination -hcψm
  rcases mul_eq_zero.mp hkey with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact h4ne h
    · exact hv₁ne h
  · refine hbad ⟨5 * ((y : ℤ) : ZMod p), ?_⟩
    linear_combination (-(5 : ZMod p)) * h

private lemma ns5v_of_square_v6 {p v : ℕ} [hp : Fact p.Prime]
    (hpv : ¬ p ∣ v) (hanch : IsSquare ((v : ℕ) : ZMod p))
    (hbad : ¬ IsSquare (-5 : ZMod p)) :
    ¬ IsSquare (-((5 * v : ℕ) : ZMod p)) := by
  rintro ⟨r, hr⟩
  obtain ⟨w, hw⟩ := hanch
  have hvne : ((v : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have h0' : (((v : ℕ) : ℤ) : ZMod p) = 0 := by
      push_cast
      exact_mod_cast h0
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0'
    exact hpv (by exact_mod_cast hd)
  refine hbad ⟨r * w * (((v : ℕ) : ZMod p))⁻¹, ?_⟩
  have hr' : -(5 * ((v : ℕ) : ZMod p)) = r * r := by
    push_cast at hr
    linear_combination hr
  field_simp
  linear_combination (w * w) * hr' + (-(5 : ZMod p)) * ((v : ℕ) : ZMod p) * hw

private lemma val_transfer6 {p c N' : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c)
    (hc0 : c ≠ 0) (hN'0 : N' ≠ 0) :
    multiplicity p (c * N') = multiplicity p N' := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.multiplicity_mul hc0 hN'0, multiplicity_eq_zero_of_not_dvd hc, zero_add]

private lemma even_val_psi6 {p q v : ℕ} [hp : Fact p.Prime] (hqp : q.Prime)
    {ψ A Y : ℤ} (hψpos : 0 < ψ) (hψlt : ψ < (q : ℤ))
    (hcψ : (q : ℤ) * ψ = A ^ 2 + 5 * (v : ℤ) * Y ^ 2)
    (hpψ : p ∣ ψ.toNat)
    (hns : ¬ IsSquare (-((5 * v : ℕ) : ZMod p))) :
    Even (multiplicity p ψ.toNat) := by
  have hψZ : ((ψ.toNat : ℕ) : ℤ) = ψ := Int.toNat_of_nonneg hψpos.le
  have hψN0 : ψ.toNat ≠ 0 := by omega
  have hEqN : q * ψ.toNat = A.natAbs ^ 2 + (5 * v) * Y.natAbs ^ 2 := by
    have hcast : ((q * ψ.toNat : ℕ) : ℤ)
        = ((A.natAbs ^ 2 + (5 * v) * Y.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, hψZ]
      linarith [hcψ]
    exact_mod_cast hcast
  have hprod0 : q * ψ.toNat ≠ 0 := Nat.mul_ne_zero hqp.pos.ne' hψN0
  have heven := even_padicValNat_of_not_isSquare (p := p) (m := 5 * v) hns
    (q * ψ.toNat) A.natAbs Y.natAbs hEqN hprod0
  have hpq : p ≠ q := by
    intro hpq
    subst hpq
    have h1 := Nat.le_of_dvd (by omega) hpψ
    have h2 : ψ.toNat < p := by omega
    omega
  have hval : multiplicity p (q * ψ.toNat) = multiplicity p ψ.toNat :=
    val_transfer6 hp.out
      (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp.out hqp).mp hd))
      hqp.pos.ne' hψN0
  rwa [hval] at heven

private lemma halves_sq5_of_eight {X Y s : ℤ}
    (h : X ^ 2 + 5 * Y ^ 2 = 8 * s) :
    ∃ X₀ Y₀ : ℤ, X = 2 * X₀ ∧ Y = 2 * Y₀ := by
  rcases Int.even_or_odd X with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Int.even_or_odd Y with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨a, b, by omega, by omega⟩
  · rw [ha, hb] at h
    ring_nf at h
    omega
  · rw [ha, hb] at h
    ring_nf at h
    omega
  · rw [ha, hb] at h
    ring_nf at h
    omega

private lemma odds_sq5_of_six {X Y s : ℤ}
    (h : X ^ 2 + 5 * Y ^ 2 = 8 * s + 6) : Odd X ∧ Odd Y := by
  rcases Int.even_or_odd X with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Int.even_or_odd Y with ⟨b, hb⟩ | ⟨b, hb⟩
  · rw [ha, hb] at h
    ring_nf at h
    omega
  · rw [ha, hb] at h
    ring_nf at h
    omega
  · rw [ha, hb] at h
    ring_nf at h
    omega
  · exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

theorem represents_125_even_one_core (v : ℕ) (hv4 : (Nat.mod v 4) = 1) (hv5 : ¬ 5 ∣ v)
    (hsf : Squarefree v) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = 2 * (v : ℤ) := by
  simp only [natRemainder_eq] at *
  have hv0 : 0 < v := by omega
  obtain ⟨q, B, h', hqp, hqgt, hch, hdvd2, hcop, hq4⟩ := exists_data6 v hv4 hv5
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  obtain ⟨x, y, z, hne, hlt⟩ := exists_point6 hv0 hq0 hch
  set A : ℤ := (q : ℤ) * x + B * y with hA
  set R : ℤ := A + 2 * (v : ℤ) * z with hR
  set ψ : ℤ := formPsi (q : ℤ) B h' x y with hψ
  have hQR : formQ6 (q : ℤ) B h' (v : ℤ) x y z = R ^ 2 + ψ := by
    unfold formQ6
    rw [hR, hA, hψ]
  have hcψ : (q : ℤ) * ψ = A ^ 2 + 20 * (v : ℤ) * y ^ 2 := by
    rw [hψ, hA]
    exact c_mul_formPsi (m := 20 * (v : ℤ)) (c := (q : ℤ)) (b := B) (h' := h')
      (by linear_combination hch) x y
  have hψ0 : 0 ≤ ψ := by
    rw [hψ]
    exact formPsi_nonneg (m := 20 * (v : ℤ)) (c := (q : ℤ)) (b := B) (h' := h')
      hq0 (by positivity) (by linear_combination hch) x y
  have hQpos := formQ6_pos hq0 (by exact_mod_cast hv0) hch hne
  have hQdvd := two_v_dvd_formQ6 hch hdvd2 hcop x y z
  have hsand := sandwich6 (by exact_mod_cast hv0) hQpos hQdvd hlt
  have h4dvd := four_dvd_formQ6 (by (simp only [natRemainder_eq, intRemainder_eq] at * <;> omega)) (by (simp only [natRemainder_eq, intRemainder_eq] at * <;> omega)) hch x y z
  have hQval : formQ6 (q : ℤ) B h' (v : ℤ) x y z = 4 * (v : ℤ) := by
    rcases hsand with hQ | hQ | hQ
    · exfalso
      obtain ⟨k, hk⟩ := h4dvd
      have hvodd : (HMod.hMod (v : ℤ) 2) = 1 := by omega
      omega
    · exact hQ
    · exfalso
      obtain ⟨k, hk⟩ := h4dvd
      have hvodd : (HMod.hMod (v : ℤ) 2) = 1 := by omega
      omega
  have hval : 4 * (v : ℤ) = R ^ 2 + ψ := by rw [← hQval, hQR]
  rcases hψ0.lt_or_eq with hψpos | hψzero
  · have hψlt : ψ < (q : ℤ) := by
      have hqgtZ : 8 * (v : ℤ) < (q : ℤ) := by exact_mod_cast hqgt
      nlinarith [sq_nonneg R]
    set N : ℕ := (2 * ψ).toNat with hNdef
    have hNeq : (N : ℤ) = 2 * ψ := Int.toNat_of_nonneg (by positivity)
    have hψZ : (ψ.toNat : ℤ) = ψ := Int.toNat_of_nonneg hψpos.le
    have hN2 : N = 2 * ψ.toNat := by omega
    have hN0 : 0 < N := by omega
    have hbadval : ∀ p : ℕ, p.Prime → ¬ IsSquare (-5 : ZMod p) →
        Even (multiplicity p N) := by
      intro p hp hbad
      haveI : Fact p.Prime := ⟨hp⟩
      have hp2 : p ≠ 2 := by
        intro h2
        refine hbad ⟨1, ?_⟩
        have htwo : (2 : ZMod p) = 0 := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod p)) h2
          rw [ZMod.natCast_self] at hcast
          exact hcast.symm
        linear_combination (-3 : ZMod p) * htwo
      have hvala : multiplicity p N = multiplicity p ψ.toNat := by
        rw [hN2]
        exact val_transfer6 hp
          (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd))
          (by norm_num) (by omega)
      rw [hvala]
      by_cases hpψ : p ∣ ψ.toNat
      · have hpψZ : (p : ℤ) ∣ ψ := by
          rw [← hψZ]
          exact_mod_cast Int.natCast_dvd_natCast.mpr hpψ
        by_cases hpv : p ∣ v
        · exact absurd hpψZ (bad_pv6 hbad hpv hsf hdvd2 hcψ hR hval)
        · have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h20
            have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
          have hanch : IsSquare ((v : ℕ) : ZMod p) := by
            refine ⟨((R : ℤ) : ZMod p) * (2 : ZMod p)⁻¹, ?_⟩
            have hc := congrArg (fun t : ℤ => (t : ZMod p)) hval
            have hψm : ((ψ : ℤ) : ZMod p) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpψZ
            push_cast at hc ⊢
            rw [hψm] at hc
            field_simp
            linear_combination hc
          have hcψ5 : (q : ℤ) * ψ = A ^ 2 + 5 * (v : ℤ) * (2 * y) ^ 2 := by
            linear_combination hcψ
          exact even_val_psi6 hqp hψpos hψlt hcψ5 hpψ
            (ns5v_of_square_v6 hpv hanch hbad)
      · rw [multiplicity_eq_zero_of_not_dvd hpψ]
        exact Even.zero
    have hχ : ∃ e m : ℕ, N = 2 ^ e * m ∧ (HMod.hMod m 2) = 1 ∧
        (((HMod.hMod e 2) = 0 ∧ (HMod.hMod m 4) = 1) ∨ ((HMod.hMod e 2) = 1 ∧ (HMod.hMod m 4) = 3)) := by
      rcases Int.even_or_odd R with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hs := shape_even_branch6 hq4 hv4 hψpos ⟨r, by omega⟩
          hval hR hcψ
        simpa [N, hNdef, natRemainder_eq] using hs
      · obtain ⟨c, hc⟩ := Int.even_mul_succ_self r
        have hR8 : R ^ 2 = 8 * c + 1 := by
          rw [hr]
          linear_combination 4 * hc
        have hψ4 : (HMod.hMod ψ.toNat 4) = 3 := by
          obtain ⟨t, ht⟩ : ∃ t : ℕ, v = 4 * t + 1 := ⟨v / 4, by omega⟩
          omega
        have hψodd : (HMod.hMod ψ.toNat 2) = 1 := by omega
        exact ⟨1, ψ.toNat, by rw [hN2]; ring, hψodd,
          Or.inr ⟨by norm_num, hψ4⟩⟩
    obtain ⟨X, Y, hXY⟩ := Disc20.sq5_of_conditions N hN0 hbadval hχ
    rw [hNeq] at hXY
    rcases Int.even_or_odd R with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hψeight : ∃ s : ℤ, 2 * ψ = 8 * s := by
        refine ⟨(v : ℤ) - r ^ 2, ?_⟩
        rw [hr] at hval
        linear_combination -2 * hval
      obtain ⟨s, hψs⟩ := hψeight
      obtain ⟨X₀, Y₀, hX₀, hY₀⟩ := halves_sq5_of_eight (hXY.trans hψs)
      refine ⟨X₀, r, Y₀, ?_⟩
      rw [hr] at hval
      rw [hX₀, hY₀] at hXY
      have hfour : 4 * (X₀ ^ 2 + 2 * r ^ 2 + 5 * Y₀ ^ 2) =
          4 * (2 * (v : ℤ)) := by
        linear_combination hXY - 2 * hval
      nlinarith only [hfour]
    · obtain ⟨c, hc⟩ := Int.even_mul_succ_self r
      have hR8 : R ^ 2 = 8 * c + 1 := by
        rw [hr]
        linear_combination 4 * hc
      obtain ⟨t, ht⟩ : ∃ t : ℤ, ψ = 8 * t + 3 :=
        ⟨(ψ - 3) / 8, by
          obtain ⟨u, hu⟩ : ∃ u : ℕ, v = 4 * u + 1 := ⟨v / 4, by omega⟩
          omega⟩
      have hXY6 : X ^ 2 + 5 * Y ^ 2 = 8 * (2 * t) + 6 := by
        linear_combination hXY + 2 * ht
      obtain ⟨hXodd, hYodd⟩ := odds_sq5_of_six hXY6
      have h8 : X ^ 2 + 2 * R ^ 2 + 5 * Y ^ 2 = 8 * (v : ℤ) := by
        linear_combination hXY - 2 * hval
      exact descent_125_all_odd hXodd ⟨r, hr⟩ hYodd h8
  · have hAz : A = 0 ∧ y = 0 := by
      rw [← hψzero, mul_zero] at hcψ
      constructor <;> nlinarith [sq_nonneg A, sq_nonneg y]
    obtain ⟨hA0, hy0⟩ := hAz
    have hRz : R = 2 * (v : ℤ) * z := by rw [hR, hA0, zero_add]
    have hvz : (v : ℤ) * z ^ 2 = 1 := by
      rw [hψzero.symm, add_zero, hRz] at hval
      apply mul_left_cancel₀ (show 4 * (v : ℤ) ≠ 0 by positivity)
      linear_combination -hval
    have hvnat : v * z.natAbs ^ 2 = 1 := by
      have hcast : ((v * z.natAbs ^ 2 : ℕ) : ℤ) = 1 := by
        push_cast
        rw [sq_abs]
        exact hvz
      exact_mod_cast hcast
    have hv1 : v = 1 := Nat.dvd_one.mp ⟨z.natAbs ^ 2, hvnat.symm⟩
    subst v
    exact ⟨0, 1, 0, by norm_num⟩

/-- The `v ≡ 1 (mod 4)` half of the even representation theorem. -/
theorem represents_125_even_one (v : ℕ) (hv4 : (Nat.mod v 4) = 1) (hv5 : ¬ 5 ∣ v) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = 2 * (v : ℤ) := by
  simp only [natRemainder_eq] at *
  obtain ⟨v₀, k, hkv, hsf⟩ := Nat.sq_mul_squarefree v
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [show (0 : ℕ) ^ 2 * v₀ = 0 by ring] at hkv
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
    have h2' : 2 ∣ k := by omega
    obtain ⟨j, rfl⟩ := h2'
    have : 4 ∣ v := ⟨j ^ 2 * v₀, by rw [← hkv]; ring⟩
    omega
  have hk24 : (HMod.hMod (k ^ 2) 4) = 1 := by
    obtain ⟨a, ha⟩ : ∃ a, k = 2 * a + 1 := ⟨k / 2, by omega⟩
    obtain ⟨c, hc⟩ := Nat.even_mul_succ_self a
    have hexp : k ^ 2 = 8 * c + 1 := by
      rw [ha]
      have : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
      omega
    omega
  have hv₀4 : (HMod.hMod v₀ 4) = 1 := by
    have hmul : (HMod.hMod v 4) = (HMod.hMod ((HMod.hMod (k ^ 2) 4) * (HMod.hMod v₀ 4)) 4) := by
      conv_lhs => rw [← hkv]
      rw [Nat.mul_mod]
    rw [hk24] at hmul
    omega
  have hv₀5 : ¬ 5 ∣ v₀ := by
    intro hd
    exact hv5 (hkv ▸ hd.mul_left (k ^ 2))
  obtain ⟨x, y, z, hxyz⟩ := represents_125_even_one_core v₀ hv₀4 hv₀5 hsf
  refine ⟨(k : ℤ) * x, (k : ℤ) * y, (k : ℤ) * z, ?_⟩
  have hcast : (k : ℤ) ^ 2 * (v₀ : ℤ) = (v : ℤ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hkv
  linear_combination ((k : ℤ) ^ 2) * hxyz + 2 * hcast

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.M6
