import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.DoublyRuledPrep

namespace Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.DoublyRuled

open MvPolynomial Polynomial Finset BigOperators
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.PolyAlgebra
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Flecnode

noncomputable section

variable {K : Type*} [Field K]

/-! ### Part 7: Resultant covering lemma (`line_family_cover`) -/

/-- Convenience polynomial `W f = fz f * T0 f * HessDisc f`. -/
def nondegPoly (f : Poly3 K) : Poly3 K := fz f * T0 f * HessDisc f

/-- Over an algebraically closed field, two nonzero univariate polynomials have resultant `0`
iff they share a common root in `K`. -/
lemma resultant_eq_zero_iff_exists_common_root [IsAlgClosed K] {P Q : K[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    Polynomial.resultant P Q = 0 ↔ ∃ s : K, P.eval s = 0 ∧ Q.eval s = 0 := by
  classical
  rw [Polynomial.resultant_eq_zero_iff]
  have hne : P ≠ 0 ∨ Q ≠ 0 := Or.inl hP
  simp only [hne, true_and]
  constructor
  · intro hnc
    let g := EuclideanDomain.gcd P Q
    have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
    have hgQ : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
    have hg0 : g ≠ 0 := fun h0 => hP (zero_dvd_iff.mp (h0 ▸ hgP))
    have hg_notu : ¬ IsUnit g := by
      intro hu
      apply hnc
      have hbez : P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q = g :=
        (EuclideanDomain.gcd_eq_gcd_ab P Q).symm
      obtain ⟨u, hu'⟩ := hu
      let ui : K[X] := ((u⁻¹ : K[X]ˣ) : K[X])
      refine ⟨EuclideanDomain.gcdA P Q * ui, EuclideanDomain.gcdB P Q * ui, ?_⟩
      calc (EuclideanDomain.gcdA P Q * ui) * P + (EuclideanDomain.gcdB P Q * ui) * Q
          = (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) * ui := by ring
        _ = (u : K[X]) * ui := by rw [hbez, hu']
        _ = 1 := Units.mul_inv u
    have hg_deg : g.degree ≠ 0 := by
      intro h0
      have hnat : g.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hnat] at hg_notu hg0
      exact hg_notu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h => hg0 (by rw [h, map_zero]))))
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root g hg_deg
    obtain ⟨a, ha⟩ := hgP
    obtain ⟨b, hb⟩ := hgQ
    refine ⟨s, ?_, ?_⟩
    · rw [ha, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hs, zero_mul]
    · rw [hb, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hs, zero_mul]
  · rintro ⟨s, hsP, hsQ⟩ ⟨a, b, hab⟩
    have hv := congrArg (Polynomial.eval s) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hsP, hsQ,
      mul_zero, add_zero] at hv
    exact zero_ne_one hv

/-- Helper: if a rational line family `lamRat s = (ℓ.point s) + t*(1, A0(s)/D0(s), C0(s)/D0(s))`
lies in `V(f)` for all `s` where `W_poly.eval s ≠ 0` (`W_poly ≠ 0`), then it lies in `V(f)` for
every `s` with `D0.eval s ≠ 0`. -/
private lemma rational_line_family_extension [Infinite K]
    (f : Poly3 K) (ℓ : Line3 K) (m0 n0 : K) (hℓv : ℓ.v = (1, m0, n0))
    (D0 A0 C0 W_poly : K[X]) (hW_ne : W_poly ≠ 0)
    (hgood : ∀ s : K, W_poly.eval s ≠ 0 → D0.eval s ≠ 0 ∧
      (⟨ℓ.point s, (1, A0.eval s / D0.eval s, C0.eval s / D0.eval s),
        by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩ : Line3 K).restrict f = 0) :
    ∀ s : K, D0.eval s ≠ 0 →
      (⟨ℓ.point s, (1, A0.eval s / D0.eval s, C0.eval s / D0.eval s),
        by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩ : Line3 K).restrict f = 0 := by
  let lamRat (s : K) : Line3 K :=
    ⟨ℓ.point s, (1, A0.eval s / D0.eval s, C0.eval s / D0.eval s),
      by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩
  intro s hD0_s
  rw [Line3.restrict_eq_zero_iff_forall]
  intro t
  let d := f.totalDegree
  let x_s : K[X] := Polynomial.C ℓ.p0.1 + Polynomial.X + Polynomial.C t
  let y_s : K[X] := (Polynomial.C ℓ.p0.2.1 + Polynomial.C m0 * Polynomial.X) * D0 + Polynomial.C t * A0
  let z_s : K[X] := (Polynomial.C ℓ.p0.2.2 + Polynomial.C n0 * Polynomial.X) * D0 + Polynomial.C t * C0
  let Ft : K[X] := ∑ e ∈ f.support,
    Polynomial.C (f.coeff e) * (x_s * D0) ^ (e 0) * y_s ^ (e 1) * z_s ^ (e 2) *
      D0 ^ (d - (e 0 + e 1 + e 2))
  have hFt_eval : ∀ r : K, D0.eval r ≠ 0 →
      Ft.eval r = (D0.eval r) ^ d * eval3 f ((lamRat r).point t) := by
    intro r hDr
    have hx_ev : (x_s * D0).eval r = (D0.eval r) * ((lamRat r).point t).1 := by
      simp [x_s, lamRat, Line3.point, hℓv]; ring
    have hy_ev : y_s.eval r = (D0.eval r) * ((lamRat r).point t).2.1 := by
      simp [y_s, lamRat, Line3.point, hℓv]; field_simp [hDr]
    have hz_ev : z_s.eval r = (D0.eval r) * ((lamRat r).point t).2.2 := by
      simp [z_s, lamRat, Line3.point, hℓv]; field_simp [hDr]
    have heval_sum : Ft.eval r = ∑ e ∈ f.support,
        f.coeff e * (D0.eval r) ^ d *
          (((lamRat r).point t).1 ^ (e 0) * ((lamRat r).point t).2.1 ^ (e 1) *
            ((lamRat r).point t).2.2 ^ (e 2)) := by
      have hsum_ev : Ft.eval r = ∑ e ∈ f.support,
          (Polynomial.C (f.coeff e) * (x_s * D0) ^ (e 0) * y_s ^ (e 1) * z_s ^ (e 2) *
            D0 ^ (d - (e 0 + e 1 + e 2))).eval r :=
        map_sum (Polynomial.evalRingHom r) _ f.support
      rw [hsum_ev]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hx_ev, hy_ev, hz_ev]
      have hle : e 0 + e 1 + e 2 ≤ d := by
        have := MvPolynomial.le_totalDegree he
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this
        exact this
      have hpow : (D0.eval r) ^ (e 0) * (D0.eval r) ^ (e 1) * (D0.eval r) ^ (e 2) *
          (D0.eval r) ^ (d - (e 0 + e 1 + e 2)) = (D0.eval r) ^ d := by
        rw [← pow_add, ← pow_add, ← pow_add, Nat.add_sub_cancel' hle]
      rw [mul_pow, mul_pow, mul_pow]
      linear_combination f.coeff e * ((lamRat r).point t).1 ^ e 0 *
        ((lamRat r).point t).2.1 ^ e 1 * ((lamRat r).point t).2.2 ^ e 2 * hpow
    rw [heval_sum]
    unfold eval3
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fin.prod_univ_three]
    have hv0 : (![((lamRat r).point t).1, ((lamRat r).point t).2.1, ((lamRat r).point t).2.2] : Fin 3 → K) 0 =
        ((lamRat r).point t).1 := rfl
    have hv1 : (![((lamRat r).point t).1, ((lamRat r).point t).2.1, ((lamRat r).point t).2.2] : Fin 3 → K) 1 =
        ((lamRat r).point t).2.1 := rfl
    have hv2 : (![((lamRat r).point t).1, ((lamRat r).point t).2.1, ((lamRat r).point t).2.2] : Fin 3 → K) 2 =
        ((lamRat r).point t).2.2 := rfl
    rw [hv0, hv1, hv2]
    ring
  have hFt0 : Ft = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := exists_eval_ne_zero_poly (mul_ne_zero hne hW_ne)
    rw [Polynomial.eval_mul] at hr
    have hFr : Ft.eval r ≠ 0 := fun h => hr (by simp [h])
    have hWr : W_poly.eval r ≠ 0 := fun h => hr (by simp [h])
    have hg_r := hgood r hWr
    have hval := hFt_eval r hg_r.1
    have h0 := (Line3.restrict_eq_zero_iff_forall (lamRat r) f).mp hg_r.2 t
    rw [h0, mul_zero] at hval
    exact hFr hval
  have hval := hFt_eval s hD0_s
  rw [hFt0, Polynomial.eval_zero] at hval
  exact (mul_eq_zero.mp hval.symm).resolve_left (pow_ne_zero d hD0_s)

/-- Helper for `line_family_cover`: given a rational line family `lamRat s` of lines in `V(f)`
intersecting `ℓ`, construct the non-multiple `Z` via the resultant of `P1` and `P2`. -/
private lemma line_family_cover_of_rat [IsAlgClosed K]
    (f : Poly3 K) (hf : Irreducible f) (hdeg3 : 3 ≤ f.totalDegree)
    (ℓ : Line3 K) (m0 n0 : K) (hℓv : ℓ.v = (1, m0, n0))
    (W_poly D0 A0 C0 : K[X]) (hW_ne : W_poly ≠ 0) (hD0_ne : D0 ≠ 0)
    (hno_common_root : ∀ r : K, ¬ (D0.eval r = 0 ∧ A0.eval r = 0 ∧ C0.eval r = 0))
    (hlam_good : ∀ s : K, W_poly.eval s ≠ 0 →
      D0.eval s ≠ 0 ∧ A0.eval s / D0.eval s ≠ m0 ∧
      (⟨ℓ.point s, (1, A0.eval s / D0.eval s, C0.eval s / D0.eval s),
        by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩ : Line3 K).restrict f = 0)
    (hlam_all : ∀ s : K, D0.eval s ≠ 0 →
      (⟨ℓ.point s, (1, A0.eval s / D0.eval s, C0.eval s / D0.eval s),
        by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩ : Line3 K).restrict f = 0) :
    ∃ Z : Poly3 K, ¬ f ∣ Z ∧
      ∀ q : Pt3 K, eval3 f q = 0 → eval3 Z q ≠ 0 →
        ∃ μ : Line3 K, μ.restrict f = 0 ∧ q ∈ μ.pts ∧ ∃ s : K, ℓ.point s ∈ μ.pts := by
  classical
  let lamRat (s : K) : Line3 K :=
    ⟨ℓ.point s, (1, A0.eval s / D0.eval s, C0.eval s / D0.eval s),
      by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩
  have hlam_inj : ∀ s1 s2 : K, W_poly.eval s1 ≠ 0 → W_poly.eval s2 ≠ 0 →
      (lamRat s1).pts = (lamRat s2).pts → s1 = s2 := by
    intro s1 s2 hs1 hs2 hpts
    have hg1 := hlam_good s1 hs1
    have hmem2 : ℓ.point s2 ∈ (lamRat s1).pts := by
      rw [hpts]; exact ⟨0, by simp [lamRat, Line3.point]⟩
    obtain ⟨t, ht⟩ := hmem2
    have hx := congrArg Prod.fst ht
    have hy := congrArg (fun z => z.2.1) ht
    simp only [lamRat, Line3.point, hℓv, mul_one] at hx hy
    have ht_eq : t = s2 - s1 := by linear_combination hx
    rw [ht_eq] at hy
    have hmul : (A0.eval s1 / D0.eval s1 - m0) * (s2 - s1) = 0 := by linear_combination hy
    have hsub : s2 - s1 = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hg1.2.1)
    exact (sub_eq_zero.mp hsub).symm
  let liftK : K[X] →+* (Poly3 K)[X] := Polynomial.mapRingHom MvPolynomial.C
  let P1 : (Poly3 K)[X] :=
    liftK D0 * (Polynomial.C (MvPolynomial.X 1 - MvPolynomial.C ℓ.p0.2.1) -
      Polynomial.C (MvPolynomial.C m0) * Polynomial.X) -
    liftK A0 * (Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C ℓ.p0.1) - Polynomial.X)
  let P2 : (Poly3 K)[X] :=
    liftK D0 * (Polynomial.C (MvPolynomial.X 2 - MvPolynomial.C ℓ.p0.2.2) -
      Polynomial.C (MvPolynomial.C n0) * Polynomial.X) -
    liftK C0 * (Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C ℓ.p0.1) - Polynomial.X)
  let evalPt (q : Pt3 K) : Poly3 K →+* K := MvPolynomial.eval ![q.1, q.2.1, q.2.2]
  have hmap_lift : ∀ (q : Pt3 K) (U : K[X]), (liftK U).map (evalPt q) = U := by
    intro q U
    dsimp only [liftK]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_map]
    have hcomp : (evalPt q).comp MvPolynomial.C = RingHom.id K := by
      ext x; simp [evalPt]
    rw [hcomp, Polynomial.map_id]
  have hP1_eval : ∀ (q : Pt3 K) (s : K),
      (P1.map (evalPt q)).eval s =
        D0.eval s * (q.2.1 - (ℓ.p0.2.1 + m0 * s)) - A0.eval s * (q.1 - (ℓ.p0.1 + s)) := by
    intro q s
    simp only [P1, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      hmap_lift, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      evalPt, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hP2_eval : ∀ (q : Pt3 K) (s : K),
      (P2.map (evalPt q)).eval s =
        D0.eval s * (q.2.2 - (ℓ.p0.2.2 + n0 * s)) - C0.eval s * (q.1 - (ℓ.p0.1 + s)) := by
    intro q s
    have hq2 : (![q.1, q.2.1, q.2.2] : Fin 3 → K) 2 = q.2.2 := rfl
    simp only [P2, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      hmap_lift, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      evalPt, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero, hq2]
    ring
  have hmem_lam_iff : ∀ (q : Pt3 K) (s : K), D0.eval s ≠ 0 →
      (q ∈ (lamRat s).pts ↔ (P1.map (evalPt q)).eval s = 0 ∧ (P2.map (evalPt q)).eval s = 0) := by
    intro q s hDs
    rw [hP1_eval, hP2_eval]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [lamRat, Line3.point, hℓv, mul_one]
      constructor <;> field_simp [hDs] <;> ring
    · rintro ⟨h1, h2⟩
      refine ⟨q.1 - (ℓ.p0.1 + s), ?_⟩
      simp only [lamRat, Line3.point, hℓv, mul_one]
      refine Prod.ext (by ring) (Prod.ext ?_ ?_)
      · field_simp [hDs]; linear_combination -h1
      · field_simp [hDs]; linear_combination -h2
  have hlin_deg : ∀ (a c : K) (i : Fin 3),
      (MvPolynomial.C a * (MvPolynomial.X i - MvPolynomial.C c) : Poly3 K).totalDegree ≤ 1 := by
    intro a c i
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X i).le ?_)
    rw [← map_neg MvPolynomial.C, MvPolynomial.totalDegree_C]; omega
  have hsub_deg : ∀ A B : Poly3 K, A.totalDegree ≤ 1 → B.totalDegree ≤ 1 → (A - B).totalDegree ≤ 1 := by
    intro A B hA hB
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hA ?_)
    rw [← neg_one_smul K]; exact (MvPolynomial.totalDegree_smul_le (-1 : K) B).trans hB
  have hlc_lift : ∀ (U : K[X]) (j : ℕ), (liftK U).coeff j = MvPolynomial.C (U.coeff j) := fun U j => by
    simp [liftK]
  have hP1_coeff_deg : ∀ k : ℕ, (P1.coeff k).totalDegree ≤ 1 := by
    intro k
    have hexp : P1.coeff k =
        MvPolynomial.C (D0.coeff k) * (MvPolynomial.X 1 - MvPolynomial.C ℓ.p0.2.1) -
        MvPolynomial.C (m0 * (if k = 0 then 0 else D0.coeff (k - 1))) -
        MvPolynomial.C (A0.coeff k) * (MvPolynomial.X 0 - MvPolynomial.C ℓ.p0.1) +
        MvPolynomial.C (if k = 0 then 0 else A0.coeff (k - 1)) := by
      have hmul_X : ∀ (U : K[X]) (c : K),
          (liftK U * (Polynomial.C (MvPolynomial.C c) * Polynomial.X)).coeff k =
            MvPolynomial.C (c * (if k = 0 then 0 else U.coeff (k - 1))) := by
        intro U c
        rw [← mul_assoc, coeff_mul_X_eq]
        cases k with
        | zero => simp
        | succ j => simp [Polynomial.coeff_mul_C, hlc_lift, mul_comm]
      have hmul_X1 : ∀ U : K[X],
          (liftK U * Polynomial.X).coeff k = MvPolynomial.C (if k = 0 then 0 else U.coeff (k - 1)) := by
        intro U
        rw [coeff_mul_X_eq]
        cases k with
        | zero => simp
        | succ j => simp [hlc_lift]
      simp only [P1, mul_sub, Polynomial.coeff_sub]
      rw [hmul_X, hmul_X1, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, hlc_lift, hlc_lift]
      ring
    rw [hexp]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    refine hsub_deg _ _ (hsub_deg _ _ (hlin_deg _ _ 1) (by rw [MvPolynomial.totalDegree_C]; omega)) (hlin_deg _ _ 0)
  have hP2_coeff_deg : ∀ k : ℕ, (P2.coeff k).totalDegree ≤ 1 := by
    intro k
    have hexp : P2.coeff k =
        MvPolynomial.C (D0.coeff k) * (MvPolynomial.X 2 - MvPolynomial.C ℓ.p0.2.2) -
        MvPolynomial.C (n0 * (if k = 0 then 0 else D0.coeff (k - 1))) -
        MvPolynomial.C (C0.coeff k) * (MvPolynomial.X 0 - MvPolynomial.C ℓ.p0.1) +
        MvPolynomial.C (if k = 0 then 0 else C0.coeff (k - 1)) := by
      have hmul_X : ∀ (U : K[X]) (c : K),
          (liftK U * (Polynomial.C (MvPolynomial.C c) * Polynomial.X)).coeff k =
            MvPolynomial.C (c * (if k = 0 then 0 else U.coeff (k - 1))) := by
        intro U c
        rw [← mul_assoc, coeff_mul_X_eq]
        cases k with
        | zero => simp
        | succ j => simp [Polynomial.coeff_mul_C, hlc_lift, mul_comm]
      have hmul_X1 : ∀ U : K[X],
          (liftK U * Polynomial.X).coeff k = MvPolynomial.C (if k = 0 then 0 else U.coeff (k - 1)) := by
        intro U
        rw [coeff_mul_X_eq]
        cases k with
        | zero => simp
        | succ j => simp [hlc_lift]
      simp only [P2, mul_sub, Polynomial.coeff_sub]
      rw [hmul_X, hmul_X1, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, hlc_lift, hlc_lift]
      ring
    rw [hexp]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    refine hsub_deg _ _ (hsub_deg _ _ (hlin_deg _ _ 2) (by rw [MvPolynomial.totalDegree_C]; omega)) (hlin_deg _ _ 0)
  have hP1_ne : P1 ≠ 0 := by
    intro h0
    obtain ⟨s, hs⟩ := exists_eval_ne_zero_poly hD0_ne
    have hv1 := hP1_eval (0, 0, 0) s
    have hv2 := hP1_eval (0, 1, 0) s
    rw [h0, Polynomial.map_zero, Polynomial.eval_zero] at hv1 hv2
    have hdiff : D0.eval s = 0 := by linear_combination hv1 - hv2
    exact hs hdiff
  have hP2_ne : P2 ≠ 0 := by
    intro h0
    obtain ⟨s, hs⟩ := exists_eval_ne_zero_poly hD0_ne
    have hv1 := hP2_eval (0, 0, 0) s
    have hv2 := hP2_eval (0, 0, 1) s
    rw [h0, Polynomial.map_zero, Polynomial.eval_zero] at hv1 hv2
    have hdiff : D0.eval s = 0 := by linear_combination hv1 - hv2
    exact hs hdiff
  have hP1_lc_ne : P1.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP1_ne
  have hP2_lc_ne : P2.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP2_ne
  have hP1_lc_not_dvd : ¬ f ∣ P1.leadingCoeff :=
    not_dvd_of_totalDegree_lt hP1_lc_ne (lt_of_le_of_lt (hP1_coeff_deg _) (by omega))
  have hP2_lc_not_dvd : ¬ f ∣ P2.leadingCoeff :=
    not_dvd_of_totalDegree_lt hP2_lc_ne (lt_of_le_of_lt (hP2_coeff_deg _) (by omega))
  have hinf_W : ({s : K | W_poly.eval s ≠ 0}).Infinite := by
    intro hfin
    have hne_all : (Set.univ \ {s : K | W_poly.eval s ≠ 0}).Finite := by
      refine W_poly.roots.toFinset.finite_toSet.subset ?_
      intro s hs
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_ofPred_eq, not_not, true_and] at hs
      simp [Polynomial.mem_roots hW_ne, Polynomial.IsRoot.def, hs]
    have huniv : (Set.univ : Set K).Finite :=
      (hfin.union hne_all).subset (fun x _ => by by_cases hx : W_poly.eval x ≠ 0 <;> simp [hx])
    exact Set.infinite_univ huniv
  have hP1_deg_pos : 0 < P1.natDegree := by
    by_contra h0
    have hnat0 : P1.natDegree = 0 := by omega
    have hP1_C : P1 = Polynomial.C (P1.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnat0
    have hc0_ne : P1.coeff 0 ≠ 0 := fun h => hP1_ne (by rw [hP1_C, h, map_zero])
    have hc0_ndvd : ¬ f ∣ P1.coeff 0 :=
      not_dvd_of_totalDegree_lt hc0_ne (lt_of_le_of_lt (hP1_coeff_deg 0) (by omega))
    obtain ⟨S, hS_sub, hS_card⟩ := hinf_W.exists_subset_card_eq (f.totalDegree * (P1.coeff 0).totalDegree + 1)
    let Lset : Finset (Line3 K) := S.image lamRat
    have hLset_card : Lset.card = S.card := by
      apply Finset.card_image_of_injOn
      intro s1 hs1 s2 hs2 heq
      exact hlam_inj s1 s2 (hS_sub hs1) (hS_sub hs2) (congrArg Line3.pts heq)
    have hbound := card_lines_le_mul_deg hf hc0_ndvd Lset
      (by
        intro L1 hL1' L2 hL2' hne
        obtain ⟨s1, hs1, rfl⟩ := Finset.mem_image.mp hL1'
        obtain ⟨s2, hs2, rfl⟩ := Finset.mem_image.mp hL2'
        intro hpts
        exact hne (congrArg lamRat (hlam_inj s1 s2 (hS_sub hs1) (hS_sub hs2) hpts)))
      (by
        intro L hL'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL'
        exact (hlam_good s (hS_sub hs)).2.2)
      (by
        intro L hL'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL'
        rw [Line3.restrict_eq_zero_iff_forall]
        intro t
        have h1 := ((hmem_lam_iff ((lamRat s).point t) s (hlam_good s (hS_sub hs)).1).mp ⟨t, rfl⟩).1
        rw [hP1_C, Polynomial.map_C, Polynomial.eval_C] at h1
        exact h1)
    omega
  set R : Poly3 K := Polynomial.resultant P1 P2 P1.natDegree P2.natDegree with hR_def
  have hf_dvd_R : f ∣ R := by
    by_contra hndvd
    obtain ⟨U, V, _, _, hbez⟩ :=
      Polynomial.exists_mul_add_mul_eq_C_resultant P1 P2 le_rfl le_rfl (Or.inl (by omega))
    obtain ⟨S, hS_sub, hS_card⟩ := hinf_W.exists_subset_card_eq (f.totalDegree * R.totalDegree + 1)
    let Lset : Finset (Line3 K) := S.image lamRat
    have hLset_card : Lset.card = S.card := by
      apply Finset.card_image_of_injOn
      intro s1 hs1 s2 hs2 heq
      exact hlam_inj s1 s2 (hS_sub hs1) (hS_sub hs2) (congrArg Line3.pts heq)
    have hbound := card_lines_le_mul_deg hf hndvd Lset
      (by
        intro L1 hL1' L2 hL2' hne
        obtain ⟨s1, hs1, rfl⟩ := Finset.mem_image.mp hL1'
        obtain ⟨s2, hs2, rfl⟩ := Finset.mem_image.mp hL2'
        intro hpts
        exact hne (congrArg lamRat (hlam_inj s1 s2 (hS_sub hs1) (hS_sub hs2) hpts)))
      (by
        intro L hL'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL'
        exact (hlam_good s (hS_sub hs)).2.2)
      (by
        intro L hL'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL'
        rw [Line3.restrict_eq_zero_iff_forall]
        intro t
        have h12 := (hmem_lam_iff ((lamRat s).point t) s (hlam_good s (hS_sub hs)).1).mp ⟨t, rfl⟩
        have hb := congrArg (fun G => (G.map (evalPt ((lamRat s).point t))).eval s) hbez
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, h12.1, h12.2,
          zero_mul, add_zero] at hb
        exact hb.symm)
    omega
  let badX : Poly3 K := ∏ r ∈ D0.roots.toFinset, (MvPolynomial.X 0 - MvPolynomial.C (ℓ.p0.1 + r))
  let Z : Poly3 K := P1.leadingCoeff * P2.leadingCoeff * badX
  have hf_not_dvd_badX : ¬ f ∣ badX := by
    have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
    have hdvd_prod : ∀ (S : Finset K), f ∣ ∏ r ∈ S, (MvPolynomial.X 0 - MvPolynomial.C (ℓ.p0.1 + r)) →
        ∃ r ∈ S, f ∣ (MvPolynomial.X 0 - MvPolynomial.C (ℓ.p0.1 + r)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro h1; exfalso; exact hf.not_isUnit (isUnit_of_dvd_one (by simpa using h1))
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        intro h
        rcases hprime.dvd_or_dvd h with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨r, hr, hfr⟩ := ih h2
          exact ⟨r, Finset.mem_insert_of_mem hr, hfr⟩
    intro hdvd
    obtain ⟨r, _, hfr⟩ := hdvd_prod _ hdvd
    have hne : (MvPolynomial.X 0 - MvPolynomial.C (ℓ.p0.1 + r) : Poly3 K) ≠ 0 := by
      intro h0
      have := congrArg (fun P => eval3 P (ℓ.p0.1 + r + 1, 0, 0)) h0
      simp [eval3] at this
    have hdeg1 : (MvPolynomial.X 0 - MvPolynomial.C (ℓ.p0.1 + r) : Poly3 K).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X 0).le ?_)
      rw [← map_neg MvPolynomial.C, MvPolynomial.totalDegree_C]; omega
    exact not_dvd_of_totalDegree_lt hne (by omega) hfr
  have hf_not_dvd_Z : ¬ f ∣ Z := by
    have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
    intro hdvd
    rcases hprime.dvd_or_dvd hdvd with h12 | h3
    · rcases hprime.dvd_or_dvd h12 with h1 | h2
      · exact hP1_lc_not_dvd h1
      · exact hP2_lc_not_dvd h2
    · exact hf_not_dvd_badX h3
  refine ⟨Z, hf_not_dvd_Z, ?_⟩
  intro q hfq hZq
  simp only [Z, eval3_mul] at hZq
  have hlc1 : eval3 P1.leadingCoeff q ≠ 0 := fun h => hZq (by simp [h])
  have hlc2 : eval3 P2.leadingCoeff q ≠ 0 := fun h => hZq (by simp [h])
  have hbadX : eval3 badX q ≠ 0 := fun h => hZq (by simp [h])
  have hdeg1_eq : (P1.map (evalPt q)).natDegree = P1.natDegree :=
    le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map, Polynomial.coeff_natDegree]; exact hlc1))
  have hdeg2_eq : (P2.map (evalPt q)).natDegree = P2.natDegree :=
    le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map, Polynomial.coeff_natDegree]; exact hlc2))
  have hP1q_ne : P1.map (evalPt q) ≠ 0 := fun h => by
    have := congrArg (fun G => G.coeff P1.natDegree) h
    rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at this
    exact hlc1 this
  have hP2q_ne : P2.map (evalPt q) ≠ 0 := fun h => by
    have := congrArg (fun G => G.coeff P2.natDegree) h
    rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at this
    exact hlc2 this
  have hRq : evalPt q R = 0 := by
    obtain ⟨U, hU⟩ := hf_dvd_R
    rw [hU, map_mul]
    have hfq' : evalPt q f = 0 := hfq
    rw [hfq', zero_mul]
  have hres0 : Polynomial.resultant (P1.map (evalPt q)) (P2.map (evalPt q)) = 0 := by
    have hmap := Polynomial.resultant_map_map (evalPt q) (f := P1) (g := P2)
      (m := P1.natDegree) (n := P2.natDegree)
    rw [← hR_def, ← hdeg1_eq, ← hdeg2_eq] at hmap
    exact hmap.trans hRq
  obtain ⟨s, hs1, hs2⟩ := (resultant_eq_zero_iff_exists_common_root hP1q_ne hP2q_ne).mp hres0
  have hD0s : D0.eval s ≠ 0 := by
    intro hD0_0
    have hs_mem : s ∈ D0.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hD0_ne, Polynomial.IsRoot.def]; exact hD0_0
    rw [hP1_eval, hD0_0, zero_mul, zero_sub, neg_eq_zero] at hs1
    rw [hP2_eval, hD0_0, zero_mul, zero_sub, neg_eq_zero] at hs2
    have hq1 : q.1 - (ℓ.p0.1 + s) = 0 := by
      by_contra hne
      have hA0 : A0.eval s = 0 := (mul_eq_zero.mp hs1).resolve_right hne
      have hC0 : C0.eval s = 0 := (mul_eq_zero.mp hs2).resolve_right hne
      exact hno_common_root s ⟨hD0_0, hA0, hC0⟩
    have hfac0 : eval3 (MvPolynomial.X 0 - MvPolynomial.C (ℓ.p0.1 + s)) q = 0 := by
      simpa [eval3] using hq1
    have hprod0 : eval3 badX q = 0 := by
      have hev_prod : eval3 badX q =
          ∏ r ∈ D0.roots.toFinset, eval3 (MvPolynomial.X 0 - MvPolynomial.C (ℓ.p0.1 + r)) q := by
        unfold badX eval3; exact map_prod _ _ _
      rw [hev_prod]
      exact Finset.prod_eq_zero hs_mem hfac0
    exact hbadX hprod0
  refine ⟨lamRat s, hlam_all s hD0s, (hmem_lam_iff q s hD0s).mpr ⟨hs1, hs2⟩, s, ?_⟩
  exact ⟨0, by simp [lamRat, Line3.point]⟩

/-- For a line `ℓ ⊂ V(f)` with `ℓ.v = (1, m*, n*)` and `ℓ.restrict (nondegPoly f) ≠ 0`,
under `f ∣ L1Poly f ∧ f ∣ L0Poly f` (with `Irreducible f`, `3 ≤ deg f < p`),
there exists `Z : Poly3 K` with `¬ f ∣ Z` such that every `p ∈ V(f)` with `eval3 Z p ≠ 0`
lies on a line `μ ⊂ V(f)` intersecting `ℓ`. -/
theorem line_family_cover [IsAlgClosed K] {p : ℕ} [CharP K p] (hchar2 : (2 : K) ≠ 0)
    (f : Poly3 K) (hf : Irreducible f) (hdeg3 : 3 ≤ f.totalDegree) (hdegp : f.totalDegree < p)
    (hL1 : f ∣ L1Poly f) (hL0 : f ∣ L0Poly f)
    (ℓ : Line3 K) (m0 n0 : K) (hℓv : ℓ.v = (1, m0, n0))
    (hℓf : ℓ.restrict f = 0) (hℓW : ℓ.restrict (nondegPoly f) ≠ 0) :
    ∃ Z : Poly3 K, ¬ f ∣ Z ∧
      ∀ q : Pt3 K, eval3 f q = 0 → eval3 Z q ≠ 0 →
        ∃ μ : Line3 K, μ.restrict f = 0 ∧ q ∈ μ.pts ∧ ∃ s : K, ℓ.point s ∈ μ.pts := by
  classical
  -- Unpack Vieta polynomials along ℓ
  let rFz : K[X] := ℓ.restrict (fz f)
  let rFx : K[X] := ℓ.restrict (fx f)
  let rFy : K[X] := ℓ.restrict (fy f)
  let rS0 : K[X] := ℓ.restrict (S0 f)
  let rT0 : K[X] := ℓ.restrict (T0 f)
  let rH : K[X] := ℓ.restrict (HessDisc f)
  have hW_eq : ℓ.restrict (nondegPoly f) = rFz * rT0 * rH := by
    simp [nondegPoly, Line3.restrict_mul, rFz, rT0, rH]
  have hrFz_ne : rFz ≠ 0 := fun h => hℓW (by rw [hW_eq, h, zero_mul, zero_mul])
  have hrT0_ne : rT0 ≠ 0 := fun h => hℓW (by rw [hW_eq, h, mul_zero, zero_mul])
  have hrH_ne : rH ≠ 0 := fun h => hℓW (by rw [hW_eq, h, mul_zero])
  -- Vieta second slope: m(s) = A(s) / rT0(s), where A(s) = -C(m0)*rT0 - 2*rS0
  let A_raw : K[X] := -(Polynomial.C m0 * rT0) - 2 * rS0
  let D_raw : K[X] := rFz * rT0
  let A1_raw : K[X] := rFz * A_raw
  let C1_raw : K[X] := -(rFx * rT0 + rFy * A_raw)
  have hD_raw_ne : D_raw ≠ 0 := mul_ne_zero hrFz_ne hrT0_ne
  -- Reduce (D_raw, A1_raw, C1_raw) by their common gcd
  let g := EuclideanDomain.gcd D_raw (EuclideanDomain.gcd A1_raw C1_raw)
  have hgD : g ∣ D_raw := EuclideanDomain.gcd_dvd_left _ _
  have hgA1 : g ∣ A1_raw := (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
  have hgC1 : g ∣ C1_raw := (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
  obtain ⟨D0, hD_eq⟩ := hgD
  obtain ⟨A0, hA_eq⟩ := hgA1
  obtain ⟨C0, hC_eq⟩ := hgC1
  have hg_ne : g ≠ 0 := fun h0 => hD_raw_ne (by rw [hD_eq, h0, zero_mul])
  have hD0_ne : D0 ≠ 0 := fun h0 => hD_raw_ne (by rw [hD_eq, h0, mul_zero])
  -- No s : K is a common root of D0, A0, C0
  have hno_common_root : ∀ s : K, ¬ (D0.eval s = 0 ∧ A0.eval s = 0 ∧ C0.eval s = 0) := by
    rintro s ⟨hDs, hAs, hCs⟩
    have hdD : (Polynomial.X - Polynomial.C s) ∣ D0 := Polynomial.dvd_iff_isRoot.mpr hDs
    have hdA : (Polynomial.X - Polynomial.C s) ∣ A0 := Polynomial.dvd_iff_isRoot.mpr hAs
    have hdC : (Polynomial.X - Polynomial.C s) ∣ C0 := Polynomial.dvd_iff_isRoot.mpr hCs
    have hd1 : g * (Polynomial.X - Polynomial.C s) ∣ D_raw := by
      rw [hD_eq]; exact mul_dvd_mul_left g hdD
    have hd2 : g * (Polynomial.X - Polynomial.C s) ∣ A1_raw := by
      rw [hA_eq]; exact mul_dvd_mul_left g hdA
    have hd3 : g * (Polynomial.X - Polynomial.C s) ∣ C1_raw := by
      rw [hC_eq]; exact mul_dvd_mul_left g hdC
    have hdg : g * (Polynomial.X - Polynomial.C s) ∣ g :=
      EuclideanDomain.dvd_gcd hd1 (EuclideanDomain.dvd_gcd hd2 hd3)
    obtain ⟨u, hu⟩ := hdg
    have h1 : (Polynomial.X - Polynomial.C s) * u = 1 :=
      mul_left_cancel₀ hg_ne (by linear_combination -hu)
    have hdeg1 := congrArg Polynomial.natDegree h1
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero s) hu0,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_one] at hdeg1
    omega
  -- Rational line family λ_rat(s) for any s with D0.eval s ≠ 0
  let lamRat (s : K) : Line3 K :=
    ⟨ℓ.point s, (1, A0.eval s / D0.eval s, C0.eval s / D0.eval s),
      by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩
  -- For every s with (ℓ.restrict (nondegPoly f)).eval s ≠ 0, lamRat s ⊂ V(f) and meets ℓ at s with slope ≠ m0!
  have hlam_good : ∀ s : K, (ℓ.restrict (nondegPoly f)).eval s ≠ 0 →
      D0.eval s ≠ 0 ∧ A0.eval s / D0.eval s ≠ m0 ∧ (lamRat s).restrict f = 0 := by
    intro s hsW
    rw [hW_eq, Polynomial.eval_mul, Polynomial.eval_mul] at hsW
    have hfz_s : rFz.eval s ≠ 0 := fun h => hsW (by simp [h])
    have hT0_s : rT0.eval s ≠ 0 := fun h => hsW (by simp [h])
    have hH_s : rH.eval s ≠ 0 := fun h => hsW (by simp [h])
    have hD_raw_s : D_raw.eval s ≠ 0 := by simp [D_raw, hfz_s, hT0_s]
    have hg_s : g.eval s ≠ 0 := fun h => hD_raw_s (by rw [hD_eq, Polynomial.eval_mul, h, zero_mul])
    have hD0_s : D0.eval s ≠ 0 := fun h => hD_raw_s (by rw [hD_eq, Polynomial.eval_mul, h, mul_zero])
    have hvan := line_vanishing_Q2_Q3_Flec f ℓ m0 n0 hℓv hℓf s
    have hfp : eval3 f (ℓ.point s) = 0 := (Line3.restrict_eq_zero_iff_forall ℓ f).mp hℓf s
    have hm_eq : A0.eval s / D0.eval s = -(m0) - 2 * eval3 (S0 f) (ℓ.point s) / eval3 (T0 f) (ℓ.point s) := by
      have hA_val : g.eval s * A0.eval s = rFz.eval s * (-m0 * rT0.eval s - 2 * rS0.eval s) := by
        have := congrArg (Polynomial.eval s) hA_eq
        simp [A1_raw, A_raw] at this; linear_combination -this
      have hD_val : g.eval s * D0.eval s = rFz.eval s * rT0.eval s := by
        have := congrArg (Polynomial.eval s) hD_eq
        simp [D_raw] at this; exact this.symm
      have hT_eq : rT0.eval s = eval3 (T0 f) (ℓ.point s) := Line3.eval_restrict ℓ (T0 f) s
      have hS_eq : rS0.eval s = eval3 (S0 f) (ℓ.point s) := Line3.eval_restrict ℓ (S0 f) s
      rw [← hT_eq, ← hS_eq]
      field_simp [hD0_s, hT0_s]
      have hmul : g.eval s * (A0.eval s * rT0.eval s - D0.eval s * (-m0 * rT0.eval s - 2 * rS0.eval s)) = 0 := by
        linear_combination rT0.eval s * hA_val - (-m0 * rT0.eval s - 2 * rS0.eval s) * hD_val
      have hzero := (mul_eq_zero.mp hmul).resolve_left hg_s
      linear_combination hzero
    have hm_ne : A0.eval s / D0.eval s ≠ m0 := by
      intro heq
      rw [hm_eq] at heq
      have hS_rel : eval3 (T0 f) (ℓ.point s) * m0 + eval3 (S0 f) (ℓ.point s) = 0 := by
        have hT' : eval3 (T0 f) (ℓ.point s) ≠ 0 := by rwa [← Line3.eval_restrict ℓ (T0 f) s]
        have h2 := congrArg (· * eval3 (T0 f) (ℓ.point s)) heq
        have h3 : -(m0 * eval3 (T0 f) (ℓ.point s)) - 2 * eval3 (S0 f) (ℓ.point s) =
            m0 * eval3 (T0 f) (ℓ.point s) := by
          have hdiv : (-(m0) - 2 * eval3 (S0 f) (ℓ.point s) / eval3 (T0 f) (ℓ.point s)) *
              eval3 (T0 f) (ℓ.point s) = -(m0 * eval3 (T0 f) (ℓ.point s)) - 2 * eval3 (S0 f) (ℓ.point s) := by
            field_simp [hT']
          rw [← hdiv]; exact h2
        have : 2 * (eval3 (T0 f) (ℓ.point s) * m0 + eval3 (S0 f) (ℓ.point s)) = 0 := by
          linear_combination -h3
        exact (mul_eq_zero.mp this).resolve_left hchar2
      have hH_val : eval3 (HessDisc f) (ℓ.point s) = 0 := by
        have hH_exp : eval3 (HessDisc f) (ℓ.point s) =
            eval3 (S0 f) (ℓ.point s) ^ 2 - eval3 (R0 f) (ℓ.point s) * eval3 (T0 f) (ℓ.point s) := by
          unfold HessDisc eval3; simp
        rw [hH_exp]
        have hsq : (eval3 (T0 f) (ℓ.point s) * m0 + eval3 (S0 f) (ℓ.point s)) ^ 2 = 0 := by
          rw [hS_rel, zero_pow (by omega)]
        linear_combination hsq - eval3 (T0 f) (ℓ.point s) * hvan.2.1
      rw [← Line3.eval_restrict ℓ (HessDisc f) s] at hH_val
      exact hH_s hH_val
    have hQ2_m : eval3 (R0 f) (ℓ.point s) + 2 * eval3 (S0 f) (ℓ.point s) * (A0.eval s / D0.eval s) +
        eval3 (T0 f) (ℓ.point s) * (A0.eval s / D0.eval s) ^ 2 = 0 := by
      have hT' : eval3 (T0 f) (ℓ.point s) ≠ 0 := by rwa [← Line3.eval_restrict ℓ (T0 f) s]
      rw [hm_eq]
      have hident : eval3 (R0 f) (ℓ.point s) +
          2 * eval3 (S0 f) (ℓ.point s) * (-(m0) - 2 * eval3 (S0 f) (ℓ.point s) / eval3 (T0 f) (ℓ.point s)) +
          eval3 (T0 f) (ℓ.point s) * (-(m0) - 2 * eval3 (S0 f) (ℓ.point s) / eval3 (T0 f) (ℓ.point s)) ^ 2 =
          eval3 (R0 f) (ℓ.point s) + 2 * eval3 (S0 f) (ℓ.point s) * m0 + eval3 (T0 f) (ℓ.point s) * m0 ^ 2 := by
        field_simp [hT']; ring
      rw [hident]
      exact hvan.2.1
    have hC_eq_n : C0.eval s / D0.eval s =
        -(eval3 (fx f) (ℓ.point s) + (A0.eval s / D0.eval s) * eval3 (fy f) (ℓ.point s)) /
          eval3 (fz f) (ℓ.point s) := by
      have hC_val : g.eval s * C0.eval s = -(rFx.eval s * rT0.eval s + rFy.eval s * A_raw.eval s) := by
        have := congrArg (Polynomial.eval s) hC_eq
        simp [C1_raw] at this; linear_combination -this
      have hA_val : g.eval s * A0.eval s = rFz.eval s * A_raw.eval s := by
        have := congrArg (Polynomial.eval s) hA_eq
        simp [A1_raw] at this; exact this.symm
      have hD_val : g.eval s * D0.eval s = rFz.eval s * rT0.eval s := by
        have := congrArg (Polynomial.eval s) hD_eq
        simp [D_raw] at this; exact this.symm
      have hfx_eq : rFx.eval s = eval3 (fx f) (ℓ.point s) := Line3.eval_restrict ℓ (fx f) s
      have hfy_eq : rFy.eval s = eval3 (fy f) (ℓ.point s) := Line3.eval_restrict ℓ (fy f) s
      have hfz_eq : rFz.eval s = eval3 (fz f) (ℓ.point s) := Line3.eval_restrict ℓ (fz f) s
      rw [← hfx_eq, ← hfy_eq, ← hfz_eq]
      field_simp [hD0_s, hfz_s]
      have hmul : g.eval s * (C0.eval s * rFz.eval s + rFx.eval s * D0.eval s + A0.eval s * rFy.eval s) = 0 := by
        linear_combination rFz.eval s * hC_val + rFx.eval s * hD_val + rFy.eval s * hA_val
      have hzero := (mul_eq_zero.mp hmul).resolve_left hg_s
      linear_combination hzero
    have hlam_eq : lamRat s = tangentLine f (ℓ.point s) (A0.eval s / D0.eval s) := by
      unfold lamRat tangentLine
      congr 1; exact Prod.ext rfl (Prod.ext rfl hC_eq_n)
    refine ⟨hD0_s, hm_ne, ?_⟩
    rw [hlam_eq]
    have hfz' : eval3 (fz f) (ℓ.point s) ≠ 0 := by rwa [← Line3.eval_restrict ℓ (fz f) s]
    have hT' : eval3 (T0 f) (ℓ.point s) ≠ 0 := by rwa [← Line3.eval_restrict ℓ (T0 f) s]
    exact tangentLine_restrict_eq_zero f hdegp hL1 hL0 (ℓ.point s) (A0.eval s / D0.eval s)
      hfp hfz' hT' hQ2_m
  -- Extension by polynomial continuity: lamRat s ⊂ V(f) for EVERY s with D0.eval s ≠ 0!
  have hlam_all : ∀ s : K, D0.eval s ≠ 0 → (lamRat s).restrict f = 0 :=
    rational_line_family_extension f ℓ m0 n0 hℓv D0 A0 C0 (ℓ.restrict (nondegPoly f)) hℓW
      (fun s hs => ⟨(hlam_good s hs).1, (hlam_good s hs).2.2⟩)
  exact line_family_cover_of_rat f hf hdeg3 ℓ m0 n0 hℓv (ℓ.restrict (nondegPoly f)) D0 A0 C0
    hℓW hD0_ne hno_common_root hlam_good hlam_all

/-! ### Part 8: Main Theorem — Doubly Ruled Surfaces Have Degree `≤ 2` -/

/-- Case 4 impossibility: an irreducible surface `f : Poly3 K` over an algebraically closed field
of characteristic `p` with `3 ≤ deg f < p`, `¬ f ∣ fz f`, `¬ f ∣ T0 f`, `¬ f ∣ HessDisc f`
CANNOT have both `f ∣ L1Poly f` and `f ∣ L0Poly f`. -/
theorem not_both_L1_L0_dvd [IsAlgClosed K] {p : ℕ} [CharP K p]
    (f : Poly3 K) (hf : Irreducible f) (hdeg3 : 3 ≤ f.totalDegree) (hdegp : f.totalDegree < p)
    (hfz : ¬ f ∣ fz f) (hT0 : ¬ f ∣ T0 f) (hHess : ¬ f ∣ HessDisc f) :
    ¬ (f ∣ L1Poly f ∧ f ∣ L0Poly f) := by
  classical
  rintro ⟨hL1, hL0⟩
  have hchar2 : (2 : K) ≠ 0 := by
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff K p 2).mp h0
    have hp_le := Nat.le_of_dvd (by omega) hdvd
    omega
  have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  have hW_ndvd : ¬ f ∣ nondegPoly f := by
    intro hdvd
    unfold nondegPoly at hdvd
    rcases hprime.dvd_or_dvd hdvd with h12 | h3
    · rcases hprime.dvd_or_dvd h12 with h1 | h2
      · exact hfz h1
      · exact hT0 h2
    · exact hHess h3
  -- Step 1: Pick a generic point p0 ∈ V(f) with nondegPoly f (p0) ≠ 0
  have hex_p0 : ∃ p0 : Pt3 K, eval3 f p0 = 0 ∧ eval3 (nondegPoly f) p0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hW_ndvd
    exact dvd_of_vanish_open (W := (1 : Poly3 K)) hf
      (by intro h; exact hf.not_isUnit (isUnit_of_dvd_one h))
      (fun q hfq _ => hall q hfq)
  obtain ⟨p0, hfp0, hWp0⟩ := hex_p0
  simp only [nondegPoly, eval3_mul] at hWp0
  have hfz0 : eval3 (fz f) p0 ≠ 0 := fun h => hWp0 (by simp [h])
  have hT0_0 : eval3 (T0 f) p0 ≠ 0 := fun h => hWp0 (by simp [h])
  have hH0 : eval3 (HessDisc f) p0 ≠ 0 := fun h => hWp0 (by simp [h])
  have hdisc0 : eval3 (S0 f) p0 ^ 2 - eval3 (R0 f) p0 * eval3 (T0 f) p0 ≠ 0 := by
    simpa [HessDisc, eval3_sub, eval3_mul, eval3, map_pow] using hH0
  obtain ⟨m0, _, _, hm0, _, _, _⟩ :=
    quadratic_two_roots hchar2 (eval3 (R0 f) p0) (eval3 (S0 f) p0) (eval3 (T0 f) p0) hT0_0 hdisc0
  -- Step 2: Fix first line ℓ0 = tangentLine f p0 m0 ⊂ V(f)
  let ℓ0 := tangentLine f p0 m0
  let n0 := -(eval3 (fx f) p0 + m0 * eval3 (fy f) p0) / eval3 (fz f) p0
  have hℓ0v : ℓ0.v = (1, m0, n0) := rfl
  have hℓ0f : ℓ0.restrict f = 0 :=
    tangentLine_restrict_eq_zero f hdegp hL1 hL0 p0 m0 hfp0 hfz0 hT0_0 hm0
  have hℓ0W : ℓ0.restrict (nondegPoly f) ≠ 0 := by
    intro h0
    have hv := congrArg (Polynomial.eval 0) h0
    rw [Line3.eval_restrict, Polynomial.eval_zero] at hv
    simp only [ℓ0, tangentLine, Line3.point, zero_mul, add_zero, nondegPoly, eval3_mul] at hv
    exact hWp0 hv
  have hsec : ∀ s : K, (ℓ0.restrict (nondegPoly f)).eval s ≠ 0 →
      ∃ m : K, m ≠ m0 ∧
        let L := tangentLine f (ℓ0.point s) m
        L.restrict f = 0 ∧ L.restrict (nondegPoly f) ≠ 0 := by
    intro s hsW
    have hvan := line_vanishing_Q2_Q3_Flec f ℓ0 m0 n0 hℓ0v hℓ0f s
    have hfp : eval3 f (ℓ0.point s) = 0 := (Line3.restrict_eq_zero_iff_forall ℓ0 f).mp hℓ0f s
    rw [Line3.eval_restrict] at hsW
    have hsW' := hsW
    simp only [nondegPoly, eval3_mul] at hsW'
    have hfz_s : eval3 (fz f) (ℓ0.point s) ≠ 0 := fun h => hsW' (by simp [h])
    have hT0_s : eval3 (T0 f) (ℓ0.point s) ≠ 0 := fun h => hsW' (by simp [h])
    have hH_s : eval3 (HessDisc f) (ℓ0.point s) ≠ 0 := fun h => hsW' (by simp [h])
    have hdisc_s : eval3 (S0 f) (ℓ0.point s) ^ 2 - eval3 (R0 f) (ℓ0.point s) * eval3 (T0 f) (ℓ0.point s) ≠ 0 := by
      simpa [HessDisc, eval3_sub, eval3_mul, eval3, map_pow] using hH_s
    obtain ⟨r1, r2, hr12, hr1, hr2, hall, _⟩ :=
      quadratic_two_roots hchar2 (eval3 (R0 f) (ℓ0.point s)) (eval3 (S0 f) (ℓ0.point s))
        (eval3 (T0 f) (ℓ0.point s)) hT0_s hdisc_s
    have hpick : ∃ m : K, m ≠ m0 ∧
        eval3 (R0 f) (ℓ0.point s) + 2 * eval3 (S0 f) (ℓ0.point s) * m +
        eval3 (T0 f) (ℓ0.point s) * m ^ 2 = 0 := by
      rcases hall m0 hvan.2.1 with rfl | rfl
      · exact ⟨r2, hr12.symm, hr2⟩
      · exact ⟨r1, hr12, hr1⟩
    obtain ⟨m, hm_ne, hQ2m⟩ := hpick
    refine ⟨m, hm_ne, tangentLine_restrict_eq_zero f hdegp hL1 hL0 (ℓ0.point s) m hfp hfz_s hT0_s hQ2m, ?_⟩
    intro h0
    have hv := congrArg (Polynomial.eval 0) h0
    rw [Line3.eval_restrict, Polynomial.eval_zero] at hv
    have hpt0 : (tangentLine f (ℓ0.point s) m).point 0 = ℓ0.point s := by
      simp [tangentLine, Line3.point]
    rw [hpt0] at hv
    exact hsW hv
  have hex_good_s : ∀ (planes : Finset (Poly3 K)),
      (∀ H ∈ planes, H ≠ 0 ∧ H.totalDegree ≤ 1) →
      ∃ s : K, (ℓ0.restrict (nondegPoly f)).eval s ≠ 0 ∧
        ∃ m : K, m ≠ m0 ∧
          let L := tangentLine f (ℓ0.point s) m
          L.restrict f = 0 ∧ L.restrict (nondegPoly f) ≠ 0 ∧
          ∀ H ∈ planes, L.restrict H ≠ 0 := by
    intro planes hplanes
    have hinf : ({s : K | (ℓ0.restrict (nondegPoly f)).eval s ≠ 0}).Infinite := by
      intro hfin
      have hne_all : (Set.univ \ {s : K | (ℓ0.restrict (nondegPoly f)).eval s ≠ 0}).Finite := by
        refine (ℓ0.restrict (nondegPoly f)).roots.toFinset.finite_toSet.subset ?_
        intro s hs
        simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_ofPred_eq, not_not, true_and] at hs
        simp [Polynomial.mem_roots hℓ0W, Polynomial.IsRoot.def, hs]
      have huniv : (Set.univ : Set K).Finite :=
        (hfin.union hne_all).subset (fun x _ => by by_cases hx : (ℓ0.restrict (nondegPoly f)).eval x ≠ 0 <;> simp [hx])
      exact Set.infinite_univ huniv
    obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq (planes.card * f.totalDegree + 1)
    have hchoose : ∀ s : K, ∃ m : K,
        (ℓ0.restrict (nondegPoly f)).eval s ≠ 0 →
        m ≠ m0 ∧ (tangentLine f (ℓ0.point s) m).restrict f = 0 ∧
          (tangentLine f (ℓ0.point s) m).restrict (nondegPoly f) ≠ 0 := by
      intro s
      by_cases hs : (ℓ0.restrict (nondegPoly f)).eval s ≠ 0
      · obtain ⟨m, hm⟩ := hsec s hs; exact ⟨m, fun _ => hm⟩
      · exact ⟨0, fun h => absurd h hs⟩
    choose mfun hmfun using hchoose
    let Lfun (s : K) : Line3 K := tangentLine f (ℓ0.point s) (mfun s)
    have hLfun_inj : ∀ s1 ∈ S, ∀ s2 ∈ S, (Lfun s1).pts = (Lfun s2).pts → s1 = s2 := by
      intro s1 hs1 s2 hs2 hpts
      have h1 := hmfun s1 (hS_sub hs1)
      have hmem2 : ℓ0.point s2 ∈ (Lfun s1).pts := by
        rw [hpts]; exact ⟨0, by simp [Lfun, tangentLine, Line3.point]⟩
      obtain ⟨t, ht⟩ := hmem2
      have hx := congrArg Prod.fst ht
      have hy := congrArg (fun z => z.2.1) ht
      simp only [Lfun, tangentLine, ℓ0, Line3.point, mul_one] at hx hy
      have ht_eq : t = s2 - s1 := by linear_combination hx
      rw [ht_eq] at hy
      have hmul : (mfun s1 - m0) * (s2 - s1) = 0 := by linear_combination hy
      have hsub := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h1.1)
      exact (sub_eq_zero.mp hsub).symm
    have hbad_card : ∀ H ∈ planes, (S.filter (fun s => (Lfun s).restrict H = 0)).card ≤ f.totalDegree := by
      intro H hH
      obtain ⟨hHne, hHdeg⟩ := hplanes H hH
      have hH_ndvd : ¬ f ∣ H := not_dvd_of_totalDegree_lt hHne (by omega)
      let SH := S.filter (fun s => (Lfun s).restrict H = 0)
      let LH := SH.image Lfun
      have hLH_card : LH.card = SH.card := by
        apply Finset.card_image_of_injOn
        intro s1 hs1 s2 hs2 heq
        exact hLfun_inj s1 (Finset.mem_filter.mp hs1).1 s2 (Finset.mem_filter.mp hs2).1
          (congrArg Line3.pts heq)
      have hbound := card_lines_le_mul_deg hf hH_ndvd LH
        (by
          intro L1 hL1' L2 hL2' hne
          obtain ⟨s1, hs1, rfl⟩ := Finset.mem_image.mp hL1'
          obtain ⟨s2, hs2, rfl⟩ := Finset.mem_image.mp hL2'
          intro hpts
          exact hne (congrArg Lfun (hLfun_inj s1 (Finset.mem_filter.mp hs1).1
            s2 (Finset.mem_filter.mp hs2).1 hpts)))
        (by
          intro L hL'
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL'
          exact (hmfun s (hS_sub (Finset.mem_filter.mp hs).1)).2.1)
        (by
          intro L hL'
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL'
          exact (Finset.mem_filter.mp hs).2)
      calc SH.card = LH.card := hLH_card.symm
        _ ≤ f.totalDegree * H.totalDegree := hbound
        _ ≤ f.totalDegree * 1 := Nat.mul_le_mul_left _ hHdeg
        _ = f.totalDegree := mul_one _
    let badAll := planes.biUnion (fun H => S.filter (fun s => (Lfun s).restrict H = 0))
    have hbad_lt : badAll.card < S.card := by
      calc badAll.card ≤ ∑ H ∈ planes, (S.filter (fun s => (Lfun s).restrict H = 0)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _H ∈ planes, f.totalDegree := Finset.sum_le_sum hbad_card
        _ = planes.card * f.totalDegree := by simp
        _ < S.card := by omega
    have hgood_nonempty : (S \ badAll).Nonempty := by
      rw [← Finset.card_pos]
      have hle : (S ∩ badAll).card ≤ badAll.card := Finset.card_le_card Finset.inter_subset_right
      have hpart := Finset.card_sdiff_add_card_inter S badAll
      omega
    obtain ⟨s, hs⟩ := hgood_nonempty
    rw [Finset.mem_sdiff] at hs
    have hm := hmfun s (hS_sub hs.1)
    refine ⟨s, hS_sub hs.1, mfun s, hm.1, hm.2.1, hm.2.2, ?_⟩
    intro H hH hvan
    apply hs.2
    exact Finset.mem_biUnion.mpr ⟨H, hH, Finset.mem_filter.mpr ⟨hs.1, hvan⟩⟩
  -- Step 3: Pick 3 pairwise-disjoint lines L1, L2, L3 meeting ℓ0 at distinct points
  obtain ⟨s1, hs1W, m1, hm1_ne, hL1f, hL1W, _⟩ := hex_good_s ∅ (by simp)
  let L1 := tangentLine f (ℓ0.point s1) m1
  let n1 := -(eval3 (fx f) (ℓ0.point s1) + m1 * eval3 (fy f) (ℓ0.point s1)) / eval3 (fz f) (ℓ0.point s1)
  let H1 := planeThroughTwoLines (ℓ0.point s1) m0 n0 m1 n1
  have hH1_ne : H1 ≠ 0 := planeThroughTwoLines_ne_zero _ m0 n0 m1 n1 hm1_ne.symm
  have hH1_deg : H1.totalDegree ≤ 1 := totalDegree_planeThroughTwoLines_le _ m0 n0 m1 n1
  obtain ⟨s2, hs2W, m2, hm2_ne, hL2f, hL2W, hL2_notH1⟩ :=
    hex_good_s {H1} (by intro H hH; rw [Finset.mem_singleton.mp hH]; exact ⟨hH1_ne, hH1_deg⟩)
  let L2 := tangentLine f (ℓ0.point s2) m2
  let n2 := -(eval3 (fx f) (ℓ0.point s2) + m2 * eval3 (fy f) (ℓ0.point s2)) / eval3 (fz f) (ℓ0.point s2)
  let H2 := planeThroughTwoLines (ℓ0.point s2) m0 n0 m2 n2
  have hH2_ne : H2 ≠ 0 := planeThroughTwoLines_ne_zero _ m0 n0 m2 n2 hm2_ne.symm
  have hH2_deg : H2.totalDegree ≤ 1 := totalDegree_planeThroughTwoLines_le _ m0 n0 m2 n2
  obtain ⟨s3, hs3W, m3, hm3_ne, hL3f, hL3W, hL3_notH12⟩ :=
    hex_good_s {H1, H2} (by
      intro H hH; simp only [Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl
      · exact ⟨hH1_ne, hH1_deg⟩
      · exact ⟨hH2_ne, hH2_deg⟩)
  let L3 := tangentLine f (ℓ0.point s3) m3
  let n3 := -(eval3 (fx f) (ℓ0.point s3) + m3 * eval3 (fy f) (ℓ0.point s3)) / eval3 (fz f) (ℓ0.point s3)
  let H3 := planeThroughTwoLines (ℓ0.point s3) m0 n0 m3 n3
  have hH3_ne : H3 ≠ 0 := planeThroughTwoLines_ne_zero _ m0 n0 m3 n3 hm3_ne.symm
  have hH3_deg : H3.totalDegree ≤ 1 := totalDegree_planeThroughTwoLines_le _ m0 n0 m3 n3
  have hdisj_helper : ∀ (si sj : K) (mi ni mj nj : K),
      (ℓ0.restrict (nondegPoly f)).eval si ≠ 0 →
      mi ≠ m0 → mj ≠ m0 →
      (tangentLine f (ℓ0.point si) mi).restrict f = 0 →
      (tangentLine f (ℓ0.point sj) mj).restrict f = 0 →
      (tangentLine f (ℓ0.point sj) mj).restrict (planeThroughTwoLines (ℓ0.point si) m0 n0 mi ni) ≠ 0 →
      (tangentLine f (ℓ0.point si) mi).v = (1, mi, ni) →
      Disjoint (tangentLine f (ℓ0.point si) mi).pts (tangentLine f (ℓ0.point sj) mj).pts := by
    intro si sj mi ni mj nj hsiW hmi hmj hLif hLjf hnotH hvi
    rw [Set.disjoint_left]
    intro q hqi hqj
    let Hi := planeThroughTwoLines (ℓ0.point si) m0 n0 mi ni
    have hHi_deg : Hi.totalDegree ≤ 1 := totalDegree_planeThroughTwoLines_le _ m0 n0 mi ni
    have hHi_q : eval3 Hi q = 0 :=
      planeThroughTwoLines_vanish_line (ℓ0.point si) m0 n0 mi ni
        (tangentLine f (ℓ0.point si) mi) ⟨0, by simp [tangentLine, Line3.point]⟩ (Or.inr hvi) q hqi
    have hHi_sj : eval3 Hi (ℓ0.point sj) = 0 :=
      planeThroughTwoLines_vanish_line (ℓ0.point si) m0 n0 mi ni ℓ0 ⟨si, rfl⟩ (Or.inl hℓ0v)
        (ℓ0.point sj) ⟨sj, rfl⟩
    by_cases hq_eq : q = ℓ0.point sj
    · obtain ⟨t, ht⟩ := hqi
      rw [hq_eq] at ht
      have hx := congrArg Prod.fst ht; have hy := congrArg (fun z => z.2.1) ht
      simp only [tangentLine, ℓ0, Line3.point, mul_one] at hx hy
      have ht_eq : t = sj - si := by linear_combination hx
      rw [ht_eq] at hy
      have hmul : (mi - m0) * (sj - si) = 0 := by linear_combination hy
      have hs_eq : sj = si := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hmi))
      rw [hs_eq] at hLjf hnotH
      rw [Line3.eval_restrict] at hsiW
      simp only [nondegPoly, eval3_mul] at hsiW
      have hfz_i : eval3 (fz f) (ℓ0.point si) ≠ 0 := fun h => hsiW (by simp [h])
      have hT0_i : eval3 (T0 f) (ℓ0.point si) ≠ 0 := fun h => hsiW (by simp [h])
      have hH_i : eval3 (HessDisc f) (ℓ0.point si) ≠ 0 := fun h => hsiW (by simp [h])
      have htri := at_most_two_lines_through_point hchar2 f (ℓ0.point si) hfz_i hT0_i hH_i
        ℓ0 (tangentLine f (ℓ0.point si) mi) (tangentLine f (ℓ0.point si) mj)
        hℓ0f hLif hLjf ⟨si, rfl⟩ ⟨0, by simp [tangentLine, Line3.point]⟩
        ⟨0, by simp [tangentLine, Line3.point]⟩
      have hne_0i : ℓ0.pts ≠ (tangentLine f (ℓ0.point si) mi).pts := by
        intro heq
        have hmem : (tangentLine f (ℓ0.point si) mi).point 1 ∈ ℓ0.pts := heq ▸ ⟨1, rfl⟩
        obtain ⟨u, hu⟩ := hmem
        have hx' := congrArg Prod.fst hu; have hy' := congrArg (fun z => z.2.1) hu
        simp only [tangentLine, ℓ0, Line3.point, mul_one, one_mul] at hx' hy'
        have hu_eq : u = si + 1 := by linear_combination hx'
        rw [hu_eq] at hy'
        exact hmi (by linear_combination -hy')
      have hne_0j : ℓ0.pts ≠ (tangentLine f (ℓ0.point si) mj).pts := by
        intro heq
        have hmem : (tangentLine f (ℓ0.point si) mj).point 1 ∈ ℓ0.pts := heq ▸ ⟨1, rfl⟩
        obtain ⟨u, hu⟩ := hmem
        have hx' := congrArg Prod.fst hu; have hy' := congrArg (fun z => z.2.1) hu
        simp only [tangentLine, ℓ0, Line3.point, mul_one, one_mul] at hx' hy'
        have hu_eq : u = si + 1 := by linear_combination hx'
        rw [hu_eq] at hy'
        exact hmj (by linear_combination -hy')
      have hij : (tangentLine f (ℓ0.point si) mi).pts = (tangentLine f (ℓ0.point si) mj).pts := by
        rcases htri with h1 | h2 | h3
        · exact absurd h1 hne_0i
        · exact absurd h2 hne_0j
        · exact h3
      apply hnotH
      rw [Line3.restrict_eq_zero_iff_forall]
      intro u
      exact planeThroughTwoLines_vanish_line (ℓ0.point si) m0 n0 mi ni
        (tangentLine f (ℓ0.point si) mi) ⟨0, by simp [tangentLine, Line3.point]⟩ (Or.inr hvi)
        _ (hij ▸ ⟨u, rfl⟩)
    · have hall := line_subset_plane_of_two_pts Hi hHi_deg (tangentLine f (ℓ0.point sj) mj)
        q (ℓ0.point sj) hq_eq hqj ⟨0, by simp [tangentLine, Line3.point]⟩ hHi_q hHi_sj
      apply hnotH
      rw [Line3.restrict_eq_zero_iff_forall]
      intro t; exact hall _ ⟨t, rfl⟩
  have hdisj12 : Disjoint L1.pts L2.pts :=
    hdisj_helper s1 s2 m1 n1 m2 n2 hs1W hm1_ne hm2_ne hL1f hL2f
      (hL2_notH1 H1 (Finset.mem_singleton_self H1)) rfl
  have hdisj13 : Disjoint L1.pts L3.pts :=
    hdisj_helper s1 s3 m1 n1 m3 n3 hs1W hm1_ne hm3_ne hL1f hL3f
      (hL3_notH12 H1 (by simp)) rfl
  have hdisj23 : Disjoint L2.pts L3.pts :=
    hdisj_helper s2 s3 m2 n2 m3 n3 hs2W hm2_ne hm3_ne hL2f hL3f
      (hL3_notH12 H2 (by simp)) rfl
  -- Step 4: Apply line_family_cover to ℓ0, L1, L2, L3!
  obtain ⟨Z0, hZ0_ndvd, hcov0⟩ :=
    line_family_cover hchar2 f hf hdeg3 hdegp hL1 hL0 ℓ0 m0 n0 hℓ0v hℓ0f hℓ0W
  obtain ⟨Z1, hZ1_ndvd, hcov1⟩ :=
    line_family_cover hchar2 f hf hdeg3 hdegp hL1 hL0 L1 m1 n1 rfl hL1f hL1W
  obtain ⟨Z2, hZ2_ndvd, hcov2⟩ :=
    line_family_cover hchar2 f hf hdeg3 hdegp hL1 hL0 L2 m2 n2 rfl hL2f hL2W
  obtain ⟨Z3, hZ3_ndvd, hcov3⟩ :=
    line_family_cover hchar2 f hf hdeg3 hdegp hL1 hL0 L3 m3 n3 rfl hL3f hL3W
  -- Step 5: Combine exceptional loci into Z = W * Z0 * Z1 * Z2 * Z3 * H1 * H2 * H3
  let Z : Poly3 K := nondegPoly f * Z0 * Z1 * Z2 * Z3 * H1 * H2 * H3
  have hH1_ndvd : ¬ f ∣ H1 := not_dvd_of_totalDegree_lt hH1_ne (by omega)
  have hH2_ndvd : ¬ f ∣ H2 := not_dvd_of_totalDegree_lt hH2_ne (by omega)
  have hH3_ndvd : ¬ f ∣ H3 := not_dvd_of_totalDegree_lt hH3_ne (by omega)
  have hZ_ndvd : ¬ f ∣ Z := by
    intro hdvd
    have hmul : ∀ A B : Poly3 K, ¬ f ∣ A → ¬ f ∣ B → ¬ f ∣ (A * B) := fun A B hA hB hAB =>
      (hprime.dvd_or_dvd hAB).elim hA hB
    exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ hW_ndvd hZ0_ndvd)
      hZ1_ndvd) hZ2_ndvd) hZ3_ndvd) hH1_ndvd) hH2_ndvd) hH3_ndvd hdvd
  -- Step 6: Take a nonzero quadric g (deg ≤ 2) vanishing on L1, L2, L3
  obtain ⟨g, hg_ne, hg_deg, hg1, hg2, hg3⟩ := exists_quadric_through_three_lines L1 L2 L3
  -- Step 7: Show g vanishes at EVERY point q ∈ V(f) with eval3 Z q ≠ 0!
  have hg_van : ∀ q : Pt3 K, eval3 f q = 0 → eval3 Z q ≠ 0 → eval3 g q = 0 := by
    intro q hfq hZq
    simp only [Z, eval3_mul] at hZq
    have hWq : eval3 (nondegPoly f) q ≠ 0 := fun h => hZq (by simp [h])
    have hZ0q : eval3 Z0 q ≠ 0 := fun h => hZq (by simp [h])
    have hZ1q : eval3 Z1 q ≠ 0 := fun h => hZq (by simp [h])
    have hZ2q : eval3 Z2 q ≠ 0 := fun h => hZq (by simp [h])
    have hZ3q : eval3 Z3 q ≠ 0 := fun h => hZq (by simp [h])
    have hH1q : eval3 H1 q ≠ 0 := fun h => hZq (by simp [h])
    have hH2q : eval3 H2 q ≠ 0 := fun h => hZq (by simp [h])
    have hH3q : eval3 H3 q ≠ 0 := fun h => hZq (by simp [h])
    simp only [nondegPoly, eval3_mul] at hWq
    have hfzq : eval3 (fz f) q ≠ 0 := fun h => hWq (by simp [h])
    have hT0q : eval3 (T0 f) q ≠ 0 := fun h => hWq (by simp [h])
    have hHq : eval3 (HessDisc f) q ≠ 0 := fun h => hWq (by simp [h])
    obtain ⟨μ0, hμ0f, hqμ0, t0, ht0μ0⟩ := hcov0 q hfq hZ0q
    obtain ⟨μ1, hμ1f, hqμ1, t1, ht1μ1⟩ := hcov1 q hfq hZ1q
    obtain ⟨μ2, hμ2f, hqμ2, t2, ht2μ2⟩ := hcov2 q hfq hZ2q
    obtain ⟨μ3, hμ3f, hqμ3, t3, ht3μ3⟩ := hcov3 q hfq hZ3q
    have hμ0_ne : ∀ (si : K) (mi ni : K) (Li : Line3 K) (Hi : Poly3 K) (μi : Line3 K) (ti : K),
        (ℓ0.restrict (nondegPoly f)).eval si ≠ 0 →
        mi ≠ m0 →
        Li = tangentLine f (ℓ0.point si) mi →
        Li.v = (1, mi, ni) →
        Li.restrict f = 0 →
        Hi = planeThroughTwoLines (ℓ0.point si) m0 n0 mi ni →
        Hi.totalDegree ≤ 1 →
        eval3 Hi q ≠ 0 →
        Li.point ti ∈ μi.pts →
        μ0.pts ≠ μi.pts := by
      intro si mi ni Li Hi μi ti hsiW hmi_ne hLi hvi hLif hHi hHideg hHiq hti heq
      have hti0 : Li.point ti ∈ μ0.pts := heq ▸ hti
      have hHi_t0 : eval3 Hi (ℓ0.point t0) = 0 := by
        rw [hHi]
        exact planeThroughTwoLines_vanish_line (ℓ0.point si) m0 n0 mi ni ℓ0 ⟨si, rfl⟩ (Or.inl hℓ0v)
          (ℓ0.point t0) ⟨t0, rfl⟩
      have hHi_ti : eval3 Hi (Li.point ti) = 0 := by
        rw [hHi]
        exact planeThroughTwoLines_vanish_line (ℓ0.point si) m0 n0 mi ni Li
          ⟨0, by simp [hLi, tangentLine, Line3.point]⟩ (Or.inr hvi) (Li.point ti) ⟨ti, rfl⟩
      by_cases hsame : ℓ0.point t0 = Li.point ti
      · have hsi_eq : Li.point ti = ℓ0.point si := by
          have hmem : ℓ0.point t0 ∈ Li.pts := hsame ▸ ⟨ti, rfl⟩
          rw [hLi] at hmem
          obtain ⟨u, hu⟩ := hmem
          have hx := congrArg Prod.fst hu; have hy := congrArg (fun z => z.2.1) hu
          simp only [tangentLine, ℓ0, Line3.point, mul_one] at hx hy
          have hu_eq : u = t0 - si := by linear_combination hx
          rw [hu_eq] at hy
          have ht0_eq : t0 = si :=
            sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hy : (mi - m0) * (t0 - si) = 0)).resolve_left
              (sub_ne_zero.mpr hmi_ne))
          rw [← hsame, ht0_eq]
        have hsi_μ0 : ℓ0.point si ∈ μ0.pts := hsi_eq ▸ hti0
        rw [Line3.eval_restrict] at hsiW; simp only [nondegPoly, eval3_mul] at hsiW
        have hfz_i : eval3 (fz f) (ℓ0.point si) ≠ 0 := fun h => hsiW (by simp [h])
        have hT0_i : eval3 (T0 f) (ℓ0.point si) ≠ 0 := fun h => hsiW (by simp [h])
        have hH_i : eval3 (HessDisc f) (ℓ0.point si) ≠ 0 := fun h => hsiW (by simp [h])
        have htri := at_most_two_lines_through_point hchar2 f (ℓ0.point si) hfz_i hT0_i hH_i
          ℓ0 Li μ0 hℓ0f hLif hμ0f ⟨si, rfl⟩
          ⟨0, by simp [hLi, tangentLine, Line3.point]⟩ hsi_μ0
        have hℓ0_ne_Li : ℓ0.pts ≠ Li.pts := by
          intro hpts
          have hmem : Li.point 1 ∈ ℓ0.pts := hpts ▸ ⟨1, rfl⟩
          obtain ⟨u, hu⟩ := hmem
          have hx := congrArg Prod.fst hu; have hy := congrArg (fun z => z.2.1) hu
          simp only [hLi, tangentLine, ℓ0, Line3.point, mul_one, one_mul] at hx hy
          have hu_eq : u = si + 1 := by linear_combination hx
          rw [hu_eq] at hy
          exact hmi_ne (by linear_combination -hy)
        rcases htri with h1 | h2 | h3
        · exact absurd h1 hℓ0_ne_Li
        · exact hHiq (by
            rw [hHi]
            exact planeThroughTwoLines_vanish_line (ℓ0.point si) m0 n0 mi ni ℓ0 ⟨si, rfl⟩
              (Or.inl hℓ0v) q (h2 ▸ hqμ0))
        · exact hHiq (by
            rw [hHi]
            exact planeThroughTwoLines_vanish_line (ℓ0.point si) m0 n0 mi ni Li
              ⟨0, by simp [hLi, tangentLine, Line3.point]⟩ (Or.inr hvi) q (h3 ▸ hqμ0))
      · exact hHiq (line_subset_plane_of_two_pts Hi hHideg μ0 (ℓ0.point t0) (Li.point ti)
          hsame ht0μ0 hti0 hHi_t0 hHi_ti q hqμ0)
    have h01 : μ0.pts ≠ μ1.pts := hμ0_ne s1 m1 n1 L1 H1 μ1 t1 hs1W hm1_ne rfl rfl hL1f rfl hH1_deg hH1q ht1μ1
    have h02 : μ0.pts ≠ μ2.pts := hμ0_ne s2 m2 n2 L2 H2 μ2 t2 hs2W hm2_ne rfl rfl hL2f rfl hH2_deg hH2q ht2μ2
    have h03 : μ0.pts ≠ μ3.pts := hμ0_ne s3 m3 n3 L3 H3 μ3 t3 hs3W hm3_ne rfl rfl hL3f rfl hH3_deg hH3q ht3μ3
    have h12 : μ1.pts = μ2.pts := by
      rcases at_most_two_lines_through_point hchar2 f q hfzq hT0q hHq μ0 μ1 μ2
          hμ0f hμ1f hμ2f hqμ0 hqμ1 hqμ2 with h | h | h
      · exact absurd h h01
      · exact absurd h h02
      · exact h
    have h13 : μ1.pts = μ3.pts := by
      rcases at_most_two_lines_through_point hchar2 f q hfzq hT0q hHq μ0 μ1 μ3
          hμ0f hμ1f hμ3f hqμ0 hqμ1 hqμ3 with h | h | h
      · exact absurd h h01
      · exact absurd h h03
      · exact h
    have hq1_mem : L1.point t1 ∈ μ1.pts := ht1μ1
    have hq2_mem : L2.point t2 ∈ μ1.pts := h12 ▸ ht2μ2
    have hq3_mem : L3.point t3 ∈ μ1.pts := h13 ▸ ht3μ3
    obtain ⟨u1, hu1⟩ := hq1_mem
    obtain ⟨u2, hu2⟩ := hq2_mem
    obtain ⟨u3, hu3⟩ := hq3_mem
    have hu12 : u1 ≠ u2 := fun h =>
      Set.disjoint_left.mp hdisj12 ⟨t1, rfl⟩ (by rw [← hu1, h, hu2]; exact ⟨t2, rfl⟩)
    have hu13 : u1 ≠ u3 := fun h =>
      Set.disjoint_left.mp hdisj13 ⟨t1, rfl⟩ (by rw [← hu1, h, hu3]; exact ⟨t3, rfl⟩)
    have hu23 : u2 ≠ u3 := fun h =>
      Set.disjoint_left.mp hdisj23 ⟨t2, rfl⟩ (by rw [← hu2, h, hu3]; exact ⟨t3, rfl⟩)
    have hdeg_g : (μ1.restrict g).natDegree ≤ 2 := (Line3.natDegree_restrict_le μ1 g).trans hg_deg
    have hg_r1 : (μ1.restrict g).eval u1 = 0 := by
      rw [Line3.eval_restrict, hu1]; exact (Line3.restrict_eq_zero_iff_forall L1 g).mp hg1 t1
    have hg_r2 : (μ1.restrict g).eval u2 = 0 := by
      rw [Line3.eval_restrict, hu2]; exact (Line3.restrict_eq_zero_iff_forall L2 g).mp hg2 t2
    have hg_r3 : (μ1.restrict g).eval u3 = 0 := by
      rw [Line3.eval_restrict, hu3]; exact (Line3.restrict_eq_zero_iff_forall L3 g).mp hg3 t3
    have hμ1g : μ1.restrict g = 0 := by
      by_contra hne
      have hcard := Polynomial.card_roots' (μ1.restrict g)
      have hsub : ({u1, u2, u3} : Finset K).val ⊆ (μ1.restrict g).roots := by
        intro x hx
        simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [Polynomial.mem_roots hne, Polynomial.IsRoot.def, hg_r1, hg_r2, hg_r3]
      have hcard3 : ({u1, u2, u3} : Finset K).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23]
      have hle := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
      simp only [Finset.card_val, hcard3] at hle
      omega
    obtain ⟨tq, htq⟩ := hqμ1
    rw [← htq]
    exact (Line3.restrict_eq_zero_iff_forall μ1 g).mp hμ1g tq
  -- Step 8: By dvd_of_vanish_open, f ∣ g, forcing f.totalDegree ≤ 2 — contradiction!
  have hf_dvd_g : f ∣ g := dvd_of_vanish_open (W := Z) hf hZ_ndvd hg_van
  exact not_dvd_of_totalDegree_lt hg_ne (by omega) hf_dvd_g

end

end Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.DoublyRuled
