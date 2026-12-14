import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Ternary125Odd
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenM2510Finite

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.M2510

open Ankeny Ankeny125 Disc20 Disc40

/-!
The second even machine.  For odd `u`, prime to `5`, in the two good
classes modulo `5`, it represents `2u` by `x² + 5y² + 10z²`.  Multiplying
that identity by `5` then gives the required `⟨1,2,5⟩` representation of
`10u`.

The decisive normalization is

  `Q = 5 R² + ψ`, `c ψ = A² + u y²`, `R = A + u z`.

The Minkowski window is `Q < 53u/20 < 3u`, so only the two useful values
`Q=u,2u` can occur; the former lands in the `M₂₀` class and the latter in
the `P₄₀` class.
-/

def formQ25 (c B h' u x y z : ℤ) : ℤ :=
  5 * (c * x + B * y + u * z) ^ 2 + formPsi c B h' x y

theorem c_mul_formQ25 {c B h' u : ℤ} (hch : c * h' = B ^ 2 + u)
    (x y z : ℤ) :
    c * formQ25 c B h' u x y z
      = (5 * c + 1) * (c * x + B * y) ^ 2
        + u * (10 * c * (c * x + B * y) * z + 5 * c * u * z ^ 2 + y ^ 2) := by
  have h := c_mul_formPsi (m := u) (c := c) (b := B) (h' := h') hch x y
  unfold formQ25
  linear_combination h

theorem formQ25_pos {c B h' u : ℤ} (hc : 0 < c) (hu : 0 < u)
    (hch : c * h' = B ^ 2 + u) {x y z : ℤ}
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ25 c B h' u x y z := by
  unfold formQ25
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := by
      intro h0
      exact hne ⟨rfl, rfl, h0⟩
    have h1 : formPsi c B h' 0 0 = 0 := by unfold formPsi; ring
    rw [h1]
    have h2 : c * 0 + B * 0 + u * z = u * z := by ring
    rw [h2]
    positivity
  · have h1 : 0 < formPsi c B h' x y :=
      formPsi_pos (m := u) (c := c) (b := B) (h' := h') hc hu hch
        (not_and_or.mp hxy)
    nlinarith [sq_nonneg (c * x + B * y + u * z)]

theorem u_dvd_formQ25 {c B h' u : ℤ}
    (hch : c * h' = B ^ 2 + u) (hc1 : u ∣ 5 * c + 1)
    (hcop : IsCoprime u c) (x y z : ℤ) :
    u ∣ formQ25 c B h' u x y z := by
  have h := c_mul_formQ25 hch x y z
  have hdvd : u ∣ c * formQ25 c B h' u x y z := by
    obtain ⟨d, hd⟩ := hc1
    refine ⟨d * (c * x + B * y) ^ 2
      + (10 * c * (c * x + B * y) * z + 5 * c * u * z ^ 2 + y ^ 2), ?_⟩
    linear_combination h + (c * x + B * y) ^ 2 * hd
  exact IsCoprime.dvd_of_dvd_mul_left hcop hdvd

theorem sandwich25 {Q u : ℤ} (hu : 0 < u) (hQ : 0 < Q) (hdvd : u ∣ Q)
    (hwin : 20 * Q < 53 * u) : Q = u ∨ Q = 2 * u := by
  obtain ⟨j, rfl⟩ := hdvd
  have hj : 0 < j := by
    rcases (by omega : j ≤ 0 ∨ 0 < j) with h | h
    · exfalso
      nlinarith
    · exact h
  have hj3 : j < 3 := by nlinarith
  interval_cases j
  · exact Or.inl (by ring)
  · exact Or.inr (by ring)

open scoped NumberTheorySymbols in
private lemma zmod5_mul_two_eq_one : ∀ a : ZMod 5, a * 2 = 1 → a = 3 := by decide

open scoped NumberTheorySymbols in
private lemma zmod5_mul_three_eq_one : ∀ a : ZMod 5, a * 3 = 1 → a = 2 := by decide

open scoped NumberTheorySymbols in
theorem jacobi_chain25 (u q : ℕ) (hu5 : (Nat.mod u 5) = 2 ∨ (Nat.mod u 5) = 3)
    (hq : q.Prime) (hq8 : (Nat.mod q 8) = 3)
    (hqu5 : ((q * u : ℕ) : ZMod 5) = 1)
    (hbase : J((-(40 * ((u : ℕ) : ℤ))) | q) = 1) :
    J((-((u : ℕ) : ℤ)) | q) = 1 := by
  simp only [natRemainder_eq] at *
  have hq2 : (HMod.hMod q 2) = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have h2 : J((2 : ℤ) | q) = -1 := by
    rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hq2, hq8]
  have hq5 : ((q : ℕ) : ZMod 5) = 2 ∨ ((q : ℕ) : ZMod 5) = 3 := by
    rcases hu5 with hu | hu
    · right
      have hu' : ((u : ℕ) : ZMod 5) = 2 := by
        rw [← ZMod.natCast_mod u 5, hu]
        norm_num
      push_cast at hqu5
      have h3 : (q : ZMod 5) * 2 = 1 := by simpa [hu'] using hqu5
      exact zmod5_mul_two_eq_one _ h3
    · left
      have hu' : ((u : ℕ) : ZMod 5) = 3 := by
        rw [← ZMod.natCast_mod u 5, hu]
        norm_num
      push_cast at hqu5
      have h2' : (q : ZMod 5) * 3 = 1 := by simpa [hu'] using hqu5
      exact zmod5_mul_three_eq_one _ h2'
  have h5 : J((5 : ℤ) | q) = -1 := by
    have h5q : J(((5 : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | 5) :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hoddq
    have hqJ : J(((q : ℕ) : ℤ) | 5) = -1 := by
      rcases hq5 with hq5 | hq5
      · have hm : ((q : ℤ)) ≡ (2 : ℤ) [ZMOD (5 : ℕ)] := by
          apply Int.ModEq.symm
          apply Int.modEq_iff_dvd.mpr
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
          push_cast
          linear_combination hq5
        rw [jacobiSym.mod_left' hm, jacobiSym.at_two (by decide : Odd 5),
          ZMod.χ₈_nat_eq_if_mod_eight]
        norm_num
      · have hm : ((q : ℤ)) ≡ (3 : ℤ) [ZMOD (5 : ℕ)] := by
          apply Int.ModEq.symm
          apply Int.modEq_iff_dvd.mpr
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
          push_cast
          linear_combination hq5
        have h3J : J((3 : ℤ) | 5) = -1 := by decide +kernel
        rw [jacobiSym.mod_left' hm, h3J]
    calc J((5 : ℤ) | q) = J(((5 : ℕ) : ℤ) | q) := by norm_num
      _ = J(((q : ℕ) : ℤ) | 5) := h5q
      _ = -1 := hqJ
  have h40 : J((40 : ℤ) | q) = 1 := by
    rw [show (40 : ℤ) = 2 * (2 * (2 * 5)) by norm_num,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, h2, h5]
    norm_num
  have hsplit : J((-(40 * ((u : ℕ) : ℤ))) | q)
      = J((40 : ℤ) | q) * J((-((u : ℕ) : ℤ)) | q) := by
    rw [show -(40 * ((u : ℕ) : ℤ)) = 40 * (-((u : ℕ) : ℤ)) by ring,
      jacobiSym.mul_left]
  rw [hsplit, h40] at hbase
  simpa using hbase

theorem exists_data25 (u : ℕ) (huodd : (Nat.mod u 2) = 1)
    (hu5 : (Nat.mod u 5) = 2 ∨ (Nat.mod u 5) = 3) :
    ∃ (q : ℕ) (B h' : ℤ), q.Prime ∧ 4 * u < q ∧ (Nat.mod q 8) = 3 ∧
      (q : ℤ) * h' = B ^ 2 + (u : ℤ) ∧
      ((u : ℕ) : ℤ) ∣ 5 * (q : ℤ) + 1 ∧
      IsCoprime ((u : ℕ) : ℤ) (q : ℤ) := by
  simp only [natRemainder_eq] at *
  have hu0 : 0 < u := by omega
  have hu5n : ¬ 5 ∣ u := by omega
  obtain ⟨q, hqp, hqgt, hq8, hdiv, hqu5⟩ :=
    Ankeny125.exists_prime_125I u hu0 huodd hu5n
  simp only [natRemainder_eq] at hq8
  haveI : Fact q.Prime := ⟨hqp⟩
  have hqodd : (HMod.hMod q 2) = 1 := by omega
  have hbase := Ankeny125.jacobi_chain_125I hu0 huodd hu5n hqodd hq8 hdiv hqu5
  have hJ := jacobi_chain25 u q hu5 hqp hq8 hqu5 hbase
  have hsq : IsSquare ((-((u : ℕ) : ℤ) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hd : (q : ℤ) ∣ (r.val : ℤ) ^ 2 + (u : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast at hr ⊢
    rw [ZMod.natCast_val, ZMod.cast_id]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hd
  have hcop : IsCoprime ((u : ℕ) : ℤ) (q : ℤ) := by
    obtain ⟨k, hk⟩ := hdiv
    exact ⟨k, -5, by linear_combination -hk⟩
  refine ⟨q, r.val, h', hqp, hqgt, hq8, ?_, hdiv, hcop⟩
  linarith [hh']

private lemma gamma_five_half25 :
    Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma sqrt_five_lt25 : Real.sqrt 5 < 2.23607 := by
  rw [show (2.23607 : ℝ) = Real.sqrt (2.23607 ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_5320_gt25 : (1.6278 : ℝ) < Real.sqrt (53 / 20) := by
  rw [show (1.6278 : ℝ) = Real.sqrt (1.6278 ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma volume_const25 {x : ℝ} (hx : 0 < x) :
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
  have h5lt := sqrt_five_lt25
  have h53gt := sqrt_5320_gt25
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt (53 / 20) * Real.sqrt x) ^ 3
      = 53 / 20 * Real.sqrt (53 / 20) * (x * Real.sqrt x) := by
    linear_combination (Real.sqrt (53 / 20) * Real.sqrt x ^ 3) * h5353
      + (53 / 20 * Real.sqrt (53 / 20) * Real.sqrt x) * hxx
  rw [gamma_five_half25, h53x, hgam, hcube,
    show 53 / 20 * Real.sqrt (53 / 20) * (x * Real.sqrt x) * (4 / 3 * Real.pi)
      = 53 / 20 * Real.sqrt (53 / 20) * (4 / 3 * Real.pi) *
          (x * Real.sqrt x) by ring,
    show (8 : ℝ) * (Real.sqrt 5 * (x * Real.sqrt x))
      = 8 * Real.sqrt 5 * (x * Real.sqrt x) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hx hsx)
  have h1 : (4.186 : ℝ) < 4 / 3 * Real.pi := by nlinarith
  have h2 : (4.313670 : ℝ) < 53 / 20 * Real.sqrt (53 / 20) := by nlinarith
  nlinarith [mul_pos hs53 (mul_pos hx hsx), h1, h2, hs53]

private noncomputable def matM25 (u c B : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 5 * c, Real.sqrt 5 * B, Real.sqrt 5 * u;
     Real.sqrt c, B / Real.sqrt c, 0;
     0, Real.sqrt (u / c), 0]

private lemma matM25_entries (u c B : ℝ) (w : Fin 3 → ℝ) :
    (matM25 u c B).mulVec w 0 = Real.sqrt 5 * (c * w 0 + B * w 1 + u * w 2)
    ∧ (matM25 u c B).mulVec w 1 = Real.sqrt c * w 0 + B / Real.sqrt c * w 1
    ∧ (matM25 u c B).mulVec w 2 = Real.sqrt (u / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [matM25, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [matM25, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [matM25, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM25_det {u c B : ℝ} (hc : 0 < c) :
    (matM25 u c B).det = Real.sqrt 5 * (u * Real.sqrt u) := by
  have h1 : Real.sqrt c * Real.sqrt (u / c) = Real.sqrt u := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  rw [matM25, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (Real.sqrt 5 * u) * h1

private lemma matM25_normsq {u c B h' : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + u) (w : Fin 3 → ℝ) :
    ((matM25 u c B).mulVec w 0) ^ 2 + ((matM25 u c B).mulVec w 1) ^ 2
      + ((matM25 u c B).mulVec w 2) ^ 2
      = 5 * (c * w 0 + B * w 1 + u * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * B * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM25_entries u c B w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set t : ℝ := Real.sqrt (u / c) with htdef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have ht : t * t * c = u := by
    rw [htdef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : B / sc = B * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-B) * hsc
  have hs5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hfirst : (Real.sqrt 5 * (c * w 0 + B * w 1 + u * w 2)) ^ 2
      = 5 * (c * w 0 + B * w 1 + u * w 2) ^ 2 := by
    linear_combination (c * w 0 + B * w 1 + u * w 2) ^ 2 * hs5
  rw [hbs, hfirst]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * ht + ((c * w 0 + B * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch

open MeasureTheory in
private theorem exists_point25_real {u c B h' : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + u) :
    ∃ n : Fin 3 → ℤ, ¬ (n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      5 * (c * (n 0 : ℝ) + B * (n 1 : ℝ) + u * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * B * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 53 / 20 * u := by
  have hdet : LinearMap.det (Matrix.toLin' (matM25 u c B))
      = Real.sqrt 5 * (u * Real.sqrt u) := by
    rw [LinearMap.det_toLin']
    exact matM25_det hc
  have hdetpos : (0 : ℝ) < Real.sqrt 5 * (u * Real.sqrt u) := by
    positivity
  obtain ⟨n, hn0, hnlt⟩ := exists_int_point_of_det (M := matM25 u c B)
    (lam := 53 / 20 * u) (by positivity)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]
        have := volume_const25 hu
        linarith)
  refine ⟨n, hn0, ?_⟩
  rwa [matM25_normsq hu hc hch] at hnlt

theorem exists_point25 {u : ℕ} (hu : 0 < u) {c B h' : ℤ} (hc : 0 < c)
    (hch : c * h' = B ^ 2 + (u : ℤ)) :
    ∃ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧
      20 * formQ25 c B h' (u : ℤ) x y z < 53 * (u : ℤ) := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (B : ℝ) ^ 2 + (u : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point25_real huR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((20 * formQ25 c B h' (u : ℤ) (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((53 * (u : ℤ) : ℤ) : ℝ) := by
    unfold formQ25 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

/-! Local prime control for the two binary endgames. -/

private lemma bad_pu_key25 {p u : ℕ} [hp : Fact p.Prime]
    (hp5 : p ≠ 5) (hpu : p ∣ u) (hsf : Squarefree u)
    {c ψ A y R z jw : ℤ}
    (hc1 : (u : ℤ) ∣ 5 * c + 1)
    (hcψ : c * ψ = A ^ 2 + (u : ℤ) * y ^ 2)
    (hR : R = A + (u : ℤ) * z)
    (hval : jw * (u : ℤ) = 5 * R ^ 2 + ψ)
    (hpψ : (p : ℤ) ∣ ψ) :
    (5 : ZMod p) * ((y : ℤ) : ZMod p) ^ 2 = -(jw : ZMod p) := by
  have hpZ : Prime (p : ℤ) := by
    rw [Int.prime_iff_natAbs_prime]
    simpa using hp.out
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨u₁, hu₁⟩ := hpu
  have huz : (u : ℤ) = (p : ℤ) * (u₁ : ℤ) := by exact_mod_cast hu₁
  have hpu₁ : ¬ p ∣ u₁ := by
    intro hd
    obtain ⟨w, rfl⟩ := hd
    exact absurd (Nat.isUnit_iff.mp (hsf p ⟨w, by rw [hu₁]; ring⟩))
      (by have := hp.out.two_le; omega)
  obtain ⟨ψ₁, hψ₁⟩ := hpψ
  have hpR : (p : ℤ) ∣ R := by
    have hp5Z : ¬ (p : ℤ) ∣ (5 : ℤ) := by
      intro h
      have hp5' : p ∣ 5 := by exact_mod_cast h
      exact hp5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp hp5')
    have hd : (p : ℤ) ∣ 5 * R ^ 2 := by
      refine ⟨jw * (u₁ : ℤ) - ψ₁, ?_⟩
      rw [hψ₁, huz] at hval
      linear_combination -hval
    rcases hpZ.dvd_mul.mp hd with h | h
    · exact absurd h hp5Z
    · exact hpZ.dvd_of_dvd_pow (n := 2) h
  obtain ⟨R₁, hR₁⟩ := hpR
  have hpA : (p : ℤ) ∣ A := ⟨R₁ - (u₁ : ℤ) * z, by
    rw [hR₁, huz] at hR
    linear_combination -hR⟩
  obtain ⟨A₁, hA₁⟩ := hpA
  have hψeq : jw * (u₁ : ℤ) = 5 * (p : ℤ) * R₁ ^ 2 + ψ₁ := by
    rw [hψ₁, hR₁, huz] at hval
    refine mul_left_cancel₀ hpne ?_
    linear_combination hval
  have hcψ₁ : c * ψ₁ = (p : ℤ) * A₁ ^ 2 + (u₁ : ℤ) * y ^ 2 := by
    rw [hψ₁, hA₁, huz] at hcψ
    refine mul_left_cancel₀ hpne ?_
    linear_combination hcψ
  have hpc1 : (p : ℤ) ∣ 5 * c + 1 :=
    dvd_trans ⟨(u₁ : ℤ), huz⟩ hc1
  have hcm : (5 : ZMod p) * ((c : ℤ) : ZMod p) = -1 := by
    have h0 : (((5 * c + 1 : ℤ)) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpc1
    push_cast at h0
    linear_combination h0
  have hψv : ((ψ₁ : ℤ) : ZMod p)
      = ((jw : ℤ) : ZMod p) * ((u₁ : ℤ) : ZMod p) := by
    have h := congrArg (fun t : ℤ => (t : ZMod p)) hψeq
    push_cast at h
    rw [ZMod.natCast_self] at h
    push_cast
    linear_combination -h
  have hcψm : ((c : ℤ) : ZMod p) * ((ψ₁ : ℤ) : ZMod p)
      = ((u₁ : ℤ) : ZMod p) * ((y : ℤ) : ZMod p) ^ 2 := by
    have h := congrArg (fun t : ℤ => (t : ZMod p)) hcψ₁
    push_cast at h
    rw [ZMod.natCast_self] at h
    push_cast
    linear_combination h
  have hu₁ne : ((u₁ : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ (u₁ : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    exact hpu₁ (by exact_mod_cast hd)
  have hu₁cast : (((u₁ : ℕ) : ℤ) : ZMod p) = (u₁ : ZMod p) := by push_cast; rfl
  rw [hu₁cast] at hψv hcψm
  have hkey : ((u₁ : ℤ) : ZMod p)
      * (5 * ((y : ℤ) : ZMod p) ^ 2 + ((jw : ℤ) : ZMod p)) = 0 := by
    rw [hψv] at hcψm
    rw [hu₁cast]
    linear_combination -5 * hcψm
      + (((jw : ℤ) : ZMod p) * (u₁ : ZMod p)) * hcm
  rcases mul_eq_zero.mp hkey with h | h
  · exact absurd h hu₁ne
  · linear_combination h

private lemma bad_pu25 {p u : ℕ} [hp : Fact p.Prime] {jw : ℤ}
    (hp5 : p ≠ 5)
    (hbad : ¬ IsSquare ((-5 : ZMod p) * ((jw : ℤ) : ZMod p)))
    (hpu : p ∣ u) (hsf : Squarefree u)
    {c ψ A y R z : ℤ}
    (hc1 : (u : ℤ) ∣ 5 * c + 1)
    (hcψ : c * ψ = A ^ 2 + (u : ℤ) * y ^ 2)
    (hR : R = A + (u : ℤ) * z)
    (hval : jw * (u : ℤ) = 5 * R ^ 2 + ψ) :
    ¬ (p : ℤ) ∣ ψ := by
  intro hpψ
  have hkey := bad_pu_key25 hp5 hpu hsf hc1 hcψ hR hval hpψ
  refine hbad ⟨5 * ((y : ℤ) : ZMod p), ?_⟩
  linear_combination -(5 : ZMod p) * hkey

private lemma nsu_of_anchor25 {p u : ℕ} [hp : Fact p.Prime] {jw : ℤ}
    (hpu : ¬ p ∣ u)
    (hanch : IsSquare ((5 : ZMod p) * ((jw : ℤ) : ZMod p) * (u : ZMod p)))
    (htar : ¬ IsSquare ((-5 : ZMod p) * ((jw : ℤ) : ZMod p))) :
    ¬ IsSquare (-(u : ZMod p)) := by
  rintro ⟨r, hr⟩
  obtain ⟨w, hw⟩ := hanch
  have hune : (u : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ (u : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      exact_mod_cast h0
    exact hpu (by exact_mod_cast hd)
  refine htar ⟨w * r * ((u : ZMod p))⁻¹, ?_⟩
  have hinv := mul_inv_cancel₀ hune
  calc ((-5 : ZMod p) * ((jw : ℤ) : ZMod p))
      = ((5 : ZMod p) * ((jw : ℤ) : ZMod p) * (u : ZMod p))
          * (-(u : ZMod p)) * ((u : ZMod p)⁻¹) ^ 2 := by
            field_simp
    _ = (w * w) * (r * r) * ((u : ZMod p)⁻¹) ^ 2 := by rw [← hw, ← hr]
    _ = (w * r * ((u : ZMod p))⁻¹) *
        (w * r * ((u : ZMod p))⁻¹) := by ring

theorem val_transfer25 {p c n : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c)
    (hc0 : c ≠ 0) (hn0 : n ≠ 0) :
    multiplicity p (c * n) = multiplicity p n := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.multiplicity_mul hc0 hn0, multiplicity_eq_zero_of_not_dvd hc, zero_add]

private lemma even_val_psi25 {p q u : ℕ} [hp : Fact p.Prime] (hqp : q.Prime)
    {ψ A y : ℤ} (hψpos : 0 < ψ) (hψlt : ψ < (q : ℤ))
    (hcψ : (q : ℤ) * ψ = A ^ 2 + (u : ℤ) * y ^ 2)
    (hpψ : p ∣ ψ.toNat) (hns : ¬ IsSquare (-(u : ZMod p))) :
    Even (multiplicity p ψ.toNat) := by
  have hψZ : (ψ.toNat : ℤ) = ψ := Int.toNat_of_nonneg hψpos.le
  have hψN0 : ψ.toNat ≠ 0 := by omega
  have hEqN : q * ψ.toNat = A.natAbs ^ 2 + u * y.natAbs ^ 2 := by
    have hcast : ((q * ψ.toNat : ℕ) : ℤ)
        = ((A.natAbs ^ 2 + u * y.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, hψZ]
      linarith [hcψ]
    exact_mod_cast hcast
  have hprod0 : q * ψ.toNat ≠ 0 := Nat.mul_ne_zero hqp.pos.ne' hψN0
  have heven := even_padicValNat_of_not_isSquare (p := p) (m := u) hns
    (q * ψ.toNat) A.natAbs y.natAbs hEqN hprod0
  have hpq : p ≠ q := by
    intro hpq
    subst hpq
    have h1 := Nat.le_of_dvd (by omega) hpψ
    have h2 : ψ.toNat < p := by omega
    omega
  have hval : multiplicity p (q * ψ.toNat) = multiplicity p ψ.toNat :=
    val_transfer25 hp.out
      (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp.out hqp).mp hd))
      hqp.pos.ne' hψN0
  rwa [hval] at heven

/-! The 2-adic character forced in the `Q=u` branch. -/

private lemma zmod4_odd_base25 : ∀ q u s a y : ZMod 4,
    q = 3 → u = 1 → (s = 1 ∨ s = 3) →
      q * s = a ^ 2 + u * y ^ 2 → s = 3 := by decide

private lemma zmod8_two_base25 : ∀ q u s a y : ZMod 8,
    q = 3 → u = 5 → (s = 2 ∨ s = 6) →
      q * s = a ^ 2 + u * y ^ 2 → s = 2 := by decide

private lemma zmod4_even_variables25 : ∀ q u a y : ZMod 4,
    q = 3 → u = 1 → a ^ 2 + u * y ^ 2 = 0 →
      (a = 0 ∨ a = 2) ∧ (y = 0 ∨ y = 2) := by decide

private lemma odd_base25 {q u s : ℕ} {a y : ℤ}
    (hq4 : (Nat.mod q 4) = 3) (hu4 : (Nat.mod u 4) = 1) (hsodd : (Nat.mod s 2) = 1)
    (heq : (q : ℤ) * (s : ℤ) = a ^ 2 + (u : ℤ) * y ^ 2) :
    (Nat.mod s 4) = 3 := by
  simp only [natRemainder_eq] at *
  have hqm : (q : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod q 4, hq4]
    norm_num
  have hum : (u : ZMod 4) = 1 := by
    rw [← ZMod.natCast_mod u 4, hu4]
    norm_num
  have hscases : (HMod.hMod s 4) = 1 ∨ (HMod.hMod s 4) = 3 := by omega
  have hsmc : (s : ZMod 4) = 1 ∨ (s : ZMod 4) = 3 := by
    rcases hscases with hs | hs
    · left
      rw [← ZMod.natCast_mod s 4, hs]
      norm_num
    · right
      rw [← ZMod.natCast_mod s 4, hs]
      norm_num
  have heqm : (q : ZMod 4) * (s : ZMod 4)
      = ((a : ℤ) : ZMod 4) ^ 2 + (u : ZMod 4) * ((y : ℤ) : ZMod 4) ^ 2 := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 4)) heq
  have hsm := zmod4_odd_base25 _ _ _ _ _ hqm hum hsmc heqm
  have hsmod : (HMod.hMod s 4) = (HMod.hMod 3 4) := (ZMod.natCast_eq_natCast_iff' s 3 4).mp hsm
  omega

private lemma two_base25 {q u s : ℕ} {a y : ℤ}
    (hq8 : (Nat.mod q 8) = 3) (hu8 : (Nat.mod u 8) = 5) (hs2 : (Nat.mod s 4) = 2)
    (heq : (q : ℤ) * (s : ℤ) = a ^ 2 + (u : ℤ) * y ^ 2) :
    (Nat.mod s 8) = 2 := by
  simp only [natRemainder_eq] at *
  have hqm : (q : ZMod 8) = 3 := by
    rw [← ZMod.natCast_mod q 8, hq8]
    norm_num
  have hum : (u : ZMod 8) = 5 := by
    rw [← ZMod.natCast_mod u 8, hu8]
    norm_num
  have hscases : (HMod.hMod s 8) = 2 ∨ (HMod.hMod s 8) = 6 := by omega
  have hsmc : (s : ZMod 8) = 2 ∨ (s : ZMod 8) = 6 := by
    rcases hscases with hs | hs
    · left
      rw [← ZMod.natCast_mod s 8, hs]
      norm_num
    · right
      rw [← ZMod.natCast_mod s 8, hs]
      norm_num
  have heqm : (q : ZMod 8) * (s : ZMod 8)
      = ((a : ℤ) : ZMod 8) ^ 2 + (u : ZMod 8) * ((y : ℤ) : ZMod 8) ^ 2 := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 8)) heq
  have hsm := zmod8_two_base25 _ _ _ _ _ hqm hum hsmc heqm
  have hsmod : (HMod.hMod s 8) = (HMod.hMod 2 8) := (ZMod.natCast_eq_natCast_iff' s 2 8).mp hsm
  omega

private lemma even_variables25 {q u s : ℕ} {a y : ℤ}
    (hq4 : (Nat.mod q 4) = 3) (hu4 : (Nat.mod u 4) = 1) (hs4 : 4 ∣ s)
    (heq : (q : ℤ) * (s : ℤ) = a ^ 2 + (u : ℤ) * y ^ 2) :
    (∃ a₀ : ℤ, a = 2 * a₀) ∧ ∃ y₀ : ℤ, y = 2 * y₀ := by
  simp only [natRemainder_eq] at *
  have hqm : (q : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod q 4, hq4]
    norm_num
  have hum : (u : ZMod 4) = 1 := by
    rw [← ZMod.natCast_mod u 4, hu4]
    norm_num
  have hsz : (s : ZMod 4) = 0 := by
    obtain ⟨k, rfl⟩ := hs4
    push_cast
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul]
  have heqm : ((a : ℤ) : ZMod 4) ^ 2
      + (u : ZMod 4) * ((y : ℤ) : ZMod 4) ^ 2 = 0 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 4)) heq
    push_cast at h
    rw [hsz, mul_zero] at h
    exact h.symm
  obtain ⟨ha, hy⟩ := zmod4_even_variables25 _ _ _ _ hqm hum heqm
  have lift_even : ∀ w : ℤ, (((w : ℤ) : ZMod 4) = 0 ∨ ((w : ℤ) : ZMod 4) = 2) →
      ∃ w₀ : ℤ, w = 2 * w₀ := by
    intro w hw
    rcases hw with hw | hw
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hw
      exact ⟨2 * k, by linear_combination hk⟩
    · have hz : (((w - 2 : ℤ)) : ZMod 4) = 0 := by
        push_cast
        linear_combination hw
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hz
      exact ⟨2 * k + 1, by linear_combination hk⟩
  exact ⟨lift_even a ha, lift_even y hy⟩

theorem shape_aux25 (q u : ℕ) (hq8 : (Nat.mod q 8) = 3) (hu8 : (Nat.mod u 8) = 5) :
    ∀ s : ℕ, 0 < s → ∀ a y : ℤ,
      (q : ℤ) * (s : ℤ) = a ^ 2 + (u : ℤ) * y ^ 2 →
      ∃ e m : ℕ, s = 2 ^ e * m ∧ (Nat.mod m 2) = 1 ∧
        (((Nat.mod e 2) = 0 ∧ (Nat.mod m 4) = 3) ∨ ((Nat.mod e 2) = 1 ∧ (Nat.mod m 4) = 1)) := by
  simp only [natRemainder_eq] at *
  intro s
  induction s using Nat.strong_induction_on with
  | _ s IH =>
    intro hs0 a y heq
    have hq4 : (HMod.hMod q 4) = 3 := by omega
    have hu4 : (HMod.hMod u 4) = 1 := by omega
    rcases (by omega : (HMod.hMod s 2) = 1 ∨ (HMod.hMod s 4) = 2 ∨ (HMod.hMod s 4) = 0) with hsodd | hs2 | hs4
    · exact ⟨0, s, by simp, hsodd, Or.inl ⟨by norm_num, odd_base25 hq4 hu4 hsodd heq⟩⟩
    · set m := s / 2 with hm
      have hsm : s = 2 * m := by omega
      have hm4 : (HMod.hMod m 4) = 1 := by
        have := two_base25 hq8 hu8 hs2 heq
        (simp only [natRemainder_eq] at * <;> omega)
      exact ⟨1, m, by rw [hsm]; ring, by omega, Or.inr ⟨by norm_num, hm4⟩⟩
    · have h4dvd : 4 ∣ s := ⟨s / 4, by omega⟩
      obtain ⟨⟨a₀, ha₀⟩, y₀, hy₀⟩ := even_variables25 hq4 hu4 h4dvd heq
      set s₀ := s / 4 with hs₀def
      have hsdec : s = 4 * s₀ := by omega
      have hs₀0 : 0 < s₀ := by omega
      have hs₀lt : s₀ < s := by omega
      have heq₀ : (q : ℤ) * (s₀ : ℤ) = a₀ ^ 2 + (u : ℤ) * y₀ ^ 2 := by
        rw [ha₀, hy₀, hsdec] at heq
        push_cast at heq
        have hfour : 4 * ((q : ℤ) * (s₀ : ℤ))
            = 4 * (a₀ ^ 2 + (u : ℤ) * y₀ ^ 2) := by linear_combination heq
        nlinarith only [hfour]
      obtain ⟨e, m, hfac, hm2, hshape⟩ := IH s₀ hs₀lt hs₀0 a₀ y₀ heq₀
      refine ⟨e + 2, m, ?_, hm2, ?_⟩
      · rw [hsdec, hfac, pow_add]
        norm_num
        ring
      · rcases hshape with ⟨he, hm⟩ | ⟨he, hm⟩
        · exact Or.inl ⟨by omega, hm⟩
        · exact Or.inr ⟨by omega, hm⟩

theorem local_even_psi25 {p q u : ℕ} (hp : p.Prime) (hqp : q.Prime)
    {jw ψ A y R z : ℤ}
    (hbad : ¬ IsSquare ((-5 : ZMod p) * ((jw : ℤ) : ZMod p)))
    (hsf : Squarefree u)
    (hc1 : (u : ℤ) ∣ 5 * (q : ℤ) + 1)
    (hcψ : (q : ℤ) * ψ = A ^ 2 + (u : ℤ) * y ^ 2)
    (hR : R = A + (u : ℤ) * z)
    (hval : jw * (u : ℤ) = 5 * R ^ 2 + ψ)
    (hψpos : 0 < ψ) (hψlt : ψ < (q : ℤ))
    (hpψ : p ∣ ψ.toNat) :
    Even (multiplicity p ψ.toNat) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp5 : p ≠ 5 := by
    intro hp5
    subst p
    refine hbad ⟨0, ?_⟩
    have hfive : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
    have hzero : (-5 : ZMod 5) = 0 := by rw [neg_eq_zero]; exact hfive
    rw [hzero]
    ring
  have hψZ : (ψ.toNat : ℤ) = ψ := Int.toNat_of_nonneg hψpos.le
  have hpψZ : (p : ℤ) ∣ ψ := by
    rw [← hψZ]
    exact_mod_cast Int.natCast_dvd_natCast.mpr hpψ
  by_cases hpu : p ∣ u
  · exact absurd hpψZ (bad_pu25 hp5 hbad hpu hsf hc1 hcψ hR hval)
  · have hanch : IsSquare
        ((5 : ZMod p) * ((jw : ℤ) : ZMod p) * (u : ZMod p)) := by
      refine ⟨5 * ((R : ℤ) : ZMod p), ?_⟩
      have hc := congrArg (fun t : ℤ => (t : ZMod p)) hval
      have hψm : ((ψ : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpψZ
      push_cast at hc ⊢
      rw [hψm] at hc
      linear_combination (5 : ZMod p) * hc
    exact even_val_psi25 hqp hψpos hψlt hcψ hpψ
      (nsu_of_anchor25 hpu hanch hbad)

private lemma nat_mod16_of_cast_eq25 {n r : ℕ}
    (h : (n : ZMod 16) = (r : ZMod 16)) : (Nat.mod n 16) = (Nat.mod r 16) :=
  (ZMod.natCast_eq_natCast_iff' n r 16).mp h

theorem j1_shape_nat25 {q u s : ℕ} {A y R : ℤ}
    (hq8 : (Nat.mod q 8) = 3) (huodd : (Nat.mod u 2) = 1)
    (heq : q * s = A.natAbs ^ 2 + u * y.natAbs ^ 2)
    (hval : u = 5 * R.natAbs ^ 2 + s) :
    ((Nat.mod s 16) = 3 ∨ (Nat.mod s 16) = 7 ∨ (Nat.mod s 16) = 11 ∨ (Nat.mod s 16) = 15) ∨
      (Nat.mod s 16) = 12 ∨
        (((Nat.mod u 16) = 5 ∨ (Nat.mod u 16) = 13) ∧ ((Nat.mod s 16) = 0 ∨ (Nat.mod s 16) = 8)) := by
  simp only [natRemainder_eq] at *
  have hq : (q : ZMod 16) = 3 ∨ (q : ZMod 16) = 11 := by
    rcases (by omega : (HMod.hMod q 16) = 3 ∨ (HMod.hMod q 16) = 11) with h | h
    · left
      rw [← ZMod.natCast_mod q 16, h]
      norm_num
    · right
      rw [← ZMod.natCast_mod q 16, h]
      norm_num
  have hu : (u : ZMod 16) = 1 ∨ (u : ZMod 16) = 3 ∨
      (u : ZMod 16) = 5 ∨ (u : ZMod 16) = 7 ∨ (u : ZMod 16) = 9 ∨
      (u : ZMod 16) = 11 ∨ (u : ZMod 16) = 13 ∨ (u : ZMod 16) = 15 := by
    have hm : (HMod.hMod u 16) = 1 ∨ (HMod.hMod u 16) = 3 ∨ (HMod.hMod u 16) = 5 ∨ (HMod.hMod u 16) = 7 ∨
        (HMod.hMod u 16) = 9 ∨ (HMod.hMod u 16) = 11 ∨ (HMod.hMod u 16) = 13 ∨ (HMod.hMod u 16) = 15 := by omega
    rcases hm with h | h | h | h | h | h | h | h
    all_goals simp only [← ZMod.natCast_mod u 16, h]; norm_num
  have heqm := congrArg (fun n : ℕ => (n : ZMod 16)) heq
  have hvalm := congrArg (fun n : ℕ => (n : ZMod 16)) hval
  push_cast at heqm hvalm
  have hs := zmod16_j1_shape25 (q : ZMod 16) (u : ZMod 16) (s : ZMod 16)
    (A.natAbs : ZMod 16) (y.natAbs : ZMod 16) (R.natAbs : ZMod 16)
    hq hu heqm hvalm
  rcases hs with hs | hs | ⟨hu, hs⟩
  · rcases hs with hs | hs | hs | hs
    all_goals left
    · exact Or.inl (nat_mod16_of_cast_eq25 hs)
    · exact Or.inr (Or.inl (nat_mod16_of_cast_eq25 hs))
    · exact Or.inr (Or.inr (Or.inl (nat_mod16_of_cast_eq25 hs)))
    · exact Or.inr (Or.inr (Or.inr (nat_mod16_of_cast_eq25 hs)))
  · exact Or.inr (Or.inl (nat_mod16_of_cast_eq25 hs))
  · right; right
    constructor
    · rcases hu with hu | hu
      · exact Or.inl (nat_mod16_of_cast_eq25 hu)
      · exact Or.inr (nat_mod16_of_cast_eq25 hu)
    · rcases hs with hs | hs
      · exact Or.inl (nat_mod16_of_cast_eq25 hs)
      · exact Or.inr (nat_mod16_of_cast_eq25 hs)

theorem j2_shape_nat25 {q u s : ℕ} {A y R : ℤ}
    (hq8 : (Nat.mod q 8) = 3) (huodd : (Nat.mod u 2) = 1)
    (heq : q * s = A.natAbs ^ 2 + u * y.natAbs ^ 2)
    (hval : 2 * u = 5 * R.natAbs ^ 2 + s) :
    (Nat.mod s 16) = 1 ∨ (Nat.mod s 16) = 9 ∨ (Nat.mod s 16) = 10 ∨ (Nat.mod s 16) = 14 := by
  simp only [natRemainder_eq] at *
  have hq : (q : ZMod 16) = 3 ∨ (q : ZMod 16) = 11 := by
    rcases (by omega : (HMod.hMod q 16) = 3 ∨ (HMod.hMod q 16) = 11) with h | h
    · left
      rw [← ZMod.natCast_mod q 16, h]
      norm_num
    · right
      rw [← ZMod.natCast_mod q 16, h]
      norm_num
  have hu : (u : ZMod 16) = 1 ∨ (u : ZMod 16) = 3 ∨
      (u : ZMod 16) = 5 ∨ (u : ZMod 16) = 7 ∨ (u : ZMod 16) = 9 ∨
      (u : ZMod 16) = 11 ∨ (u : ZMod 16) = 13 ∨ (u : ZMod 16) = 15 := by
    have hm : (HMod.hMod u 16) = 1 ∨ (HMod.hMod u 16) = 3 ∨ (HMod.hMod u 16) = 5 ∨ (HMod.hMod u 16) = 7 ∨
        (HMod.hMod u 16) = 9 ∨ (HMod.hMod u 16) = 11 ∨ (HMod.hMod u 16) = 13 ∨ (HMod.hMod u 16) = 15 := by omega
    rcases hm with h | h | h | h | h | h | h | h
    all_goals simp only [← ZMod.natCast_mod u 16, h]; norm_num
  have heqm := congrArg (fun n : ℕ => (n : ZMod 16)) heq
  have hvalm := congrArg (fun n : ℕ => (n : ZMod 16)) hval
  push_cast at heqm hvalm
  have hs := zmod16_j2_shape25 (q : ZMod 16) (u : ZMod 16) (s : ZMod 16)
    (A.natAbs : ZMod 16) (y.natAbs : ZMod 16) (R.natAbs : ZMod 16)
    hq hu heqm hvalm
  rcases hs with hs | hs | hs | hs
  · exact Or.inl (nat_mod16_of_cast_eq25 hs)
  · exact Or.inr (Or.inl (nat_mod16_of_cast_eq25 hs))
  · exact Or.inr (Or.inr (Or.inl (nat_mod16_of_cast_eq25 hs)))
  · exact Or.inr (Or.inr (Or.inr (nat_mod16_of_cast_eq25 hs)))

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.M2510
