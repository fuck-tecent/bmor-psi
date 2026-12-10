import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.PolyAlgebra

namespace Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Quadrics

open MvPolynomial Polynomial Finset BigOperators
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.PolyAlgebra

noncomputable section

/-- An `X`-family line of de Zeeuw's map: `t ↦ (t, y0, u * t + b)` (direction `(1, 0, u)`). -/
def xLine {K : Type*} [Field K] (y0 u b : K) : Line3 K :=
  ⟨(0, y0, b), (1, 0, u), by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩

/-- A `Y`-family line of de Zeeuw's map: `s ↦ (x0, s, v * s + c)` (direction `(0, 1, v)`). -/
def yLine {K : Type*} [Field K] (x0 v c : K) : Line3 K :=
  ⟨(x0, 0, c), (0, 1, v), by intro h; exact one_ne_zero (congrArg (fun z => z.2.1) h)⟩

/-- Incidence condition between an `xLine` and a `yLine`: they intersect in `K^3` iff
their `z`-values agree at `(x0, y0)`. -/
lemma xLine_yLine_intersect_iff {K : Type*} [Field K] (y0 u b x0 v c : K) :
    (∃ q : Pt3 K, q ∈ (xLine y0 u b).pts ∧ q ∈ (yLine x0 v c).pts) ↔
      u * x0 + b = v * y0 + c := by
  constructor
  · rintro ⟨q, ⟨t, ht⟩, ⟨s, hs⟩⟩
    have hx := (congrArg Prod.fst ht).trans (congrArg Prod.fst hs).symm
    have hy := (congrArg (fun z => z.2.1) ht).trans (congrArg (fun z => z.2.1) hs).symm
    have hz := (congrArg (fun z => z.2.2) ht).trans (congrArg (fun z => z.2.2) hs).symm
    simp only [xLine, yLine, Line3.point, zero_add, mul_one, mul_zero, add_zero] at hx hy hz
    rw [hx, ← hy] at hz
    linear_combination hz
  · intro heq
    refine ⟨(x0, y0, u * x0 + b), ⟨x0, ?_⟩, ⟨y0, ?_⟩⟩
    · simp only [xLine, Line3.point, zero_add, mul_one, mul_zero, add_zero]
      exact Prod.ext rfl (Prod.ext rfl (by ring))
    · simp only [yLine, Line3.point, zero_add, mul_one, mul_zero, add_zero]
      exact Prod.ext rfl (Prod.ext rfl (by linear_combination -heq))

/-- Explicit expansion of any polynomial `f : Poly3 K` of total degree `≤ 2`. -/
private lemma poly3_deg_le_two_expand {K : Type*} [Field K] (f : Poly3 K)
    (hf : f.totalDegree ≤ 2) :
    ∃ cxx cxy cxz cyy cyz czz cx cy cz c0 : K,
      ∀ x y z : K, eval3 f (x, y, z) =
        cxx * x ^ 2 + cxy * x * y + cxz * x * z + cyy * y ^ 2 + cyz * y * z + czz * z ^ 2 +
        cx * x + cy * y + cz * z + c0 := by
  let e : ℕ → ℕ → ℕ → (Fin 3 →₀ ℕ) := fun a b c => Finsupp.equivFunOnFinite.symm ![a, b, c]
  refine ⟨f.coeff (e 2 0 0), f.coeff (e 1 1 0), f.coeff (e 1 0 1),
          f.coeff (e 0 2 0), f.coeff (e 0 1 1), f.coeff (e 0 0 2),
          f.coeff (e 1 0 0), f.coeff (e 0 1 0), f.coeff (e 0 0 1),
          f.coeff (e 0 0 0), ?_⟩
  let g : Poly3 K :=
    MvPolynomial.monomial (e 2 0 0) (f.coeff (e 2 0 0)) +
    MvPolynomial.monomial (e 1 1 0) (f.coeff (e 1 1 0)) +
    MvPolynomial.monomial (e 1 0 1) (f.coeff (e 1 0 1)) +
    MvPolynomial.monomial (e 0 2 0) (f.coeff (e 0 2 0)) +
    MvPolynomial.monomial (e 0 1 1) (f.coeff (e 0 1 1)) +
    MvPolynomial.monomial (e 0 0 2) (f.coeff (e 0 0 2)) +
    MvPolynomial.monomial (e 1 0 0) (f.coeff (e 1 0 0)) +
    MvPolynomial.monomial (e 0 1 0) (f.coeff (e 0 1 0)) +
    MvPolynomial.monomial (e 0 0 1) (f.coeff (e 0 0 1)) +
    MvPolynomial.monomial (e 0 0 0) (f.coeff (e 0 0 0))
  have h10 : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ, e a₁ b₁ c₁ = e a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
    intro a₁ b₁ c₁ a₂ b₂ c₂
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simpa [e] using this
      · have := congrArg (fun u : Fin 3 →₀ ℕ => u 1) h; simpa [e] using this
      · have := congrArg (fun u : Fin 3 →₀ ℕ => u 2) h; simpa [e] using this
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  have hfg : f = g := by
    ext s
    have hs_eq : s = e (s 0) (s 1) (s 2) := by ext i; fin_cases i <;> simp [e]
    by_cases hsum : s 0 + s 1 + s 2 ≤ 2
    · have h0 : s 0 ≤ 2 := by omega
      have h1 : s 1 ≤ 2 := by omega
      have h2 : s 2 ≤ 2 := by omega
      rw [hs_eq]
      simp only [g, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, h10]
      interval_cases (s 0) <;> interval_cases (s 1) <;> interval_cases (s 2) <;> simp_all
    · have hf0 : f.coeff s = 0 := by
        by_contra hne
        have hmem : s ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
        have hle := MvPolynomial.le_totalDegree hmem
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hle
        omega
      rw [hf0, hs_eq]
      simp only [g, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, h10]
      have hne_all : ∀ a b c : ℕ, a + b + c ≤ 2 → ¬ (a = s 0 ∧ b = s 1 ∧ c = s 2) := by
        intro a b c hab ⟨h0, h1, h2⟩; omega
      simp [hne_all 2 0 0 (by omega), hne_all 1 1 0 (by omega), hne_all 1 0 1 (by omega),
            hne_all 0 2 0 (by omega), hne_all 0 1 1 (by omega), hne_all 0 0 2 (by omega),
            hne_all 1 0 0 (by omega), hne_all 0 1 0 (by omega), hne_all 0 0 1 (by omega),
            hne_all 0 0 0 (by omega)]
  intro x y z
  conv_lhs => rw [hfg]
  have hev : ∀ (a b c : ℕ) (r : K),
      eval3 (MvPolynomial.monomial (e a b c) r) (x, y, z) = r * x ^ a * y ^ b * z ^ c := by
    intro a b c r
    unfold eval3
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
    simp [e]; ring
  simp only [g, eval3_add, hev]
  ring

/-- A quadratic polynomial vanishing at 3 distinct points is identically 0. -/
private lemma quad_zero_of_three_roots {K : Type*} [Field K]
    (a b c u1 u2 u3 : K) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hr1 : a + b * u1 + c * u1 ^ 2 = 0)
    (hr2 : a + b * u2 + c * u2 ^ 2 = 0)
    (hr3 : a + b * u3 + c * u3 ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd12 : u1 - u2 ≠ 0 := sub_ne_zero.mpr h12
  have hd13 : u1 - u3 ≠ 0 := sub_ne_zero.mpr h13
  have hd23 : u2 - u3 ≠ 0 := sub_ne_zero.mpr h23
  have hsub1 : (u1 - u2) * (b + c * (u1 + u2)) = 0 := by linear_combination hr1 - hr2
  have hsub2 : (u1 - u3) * (b + c * (u1 + u3)) = 0 := by linear_combination hr1 - hr3
  have heq1 : b + c * (u1 + u2) = 0 := (mul_eq_zero.mp hsub1).resolve_left hd12
  have heq2 : b + c * (u1 + u3) = 0 := (mul_eq_zero.mp hsub2).resolve_left hd13
  have hc_mul : c * (u2 - u3) = 0 := by linear_combination heq1 - heq2
  have hc : c = 0 := (mul_eq_zero.mp hc_mul).resolve_right hd23
  have hb : b = 0 := by rw [hc, zero_mul, add_zero] at heq1; exact heq1
  have ha : a = 0 := by rw [hb, hc, zero_mul, zero_mul, add_zero, add_zero] at hr1; exact hr1
  exact ⟨ha, hb, hc⟩

/-- Incidence bound on any nonzero surface of degree `≤ 2` for de Zeeuw's two line families:
if `Lf` consists of `xLine`s with distinct `y`-coordinates and distinct slopes `u`,
`Mf` consists of `yLine`s with distinct `x`-coordinates and distinct slopes `v`,
every two distinct lines in `Mf` share at most `k` common intersecting lines in `Lf`,
and `f ≠ 0` of total degree `≤ 2` vanishes on all lines of `Lf` and `Mf`,
then the number of intersecting pairs `(L, M) ∈ Lf ×ˢ Mf` is at most `2 * Lf.card + (k + 2) * Mf.card`. -/
theorem card_intersections_deg_le_two {K : Type*} [Field K] [Infinite K] [DecidableEq K]
    (f : Poly3 K) (hf_ne : f ≠ 0) (hf_deg : f.totalDegree ≤ 2) (k : ℕ)
    (Lf : Finset (K × K × K)) (Mf : Finset (K × K × K))
    (hL_y : ∀ a ∈ Lf, ∀ b ∈ Lf, a ≠ b → a.1 ≠ b.1)
    (hL_u : ∀ a ∈ Lf, ∀ b ∈ Lf, a ≠ b → a.2.1 ≠ b.2.1)
    (hM_v : ∀ a ∈ Mf, ∀ b ∈ Mf, a ≠ b → a.2.1 ≠ b.2.1)
    (hL_van : ∀ a ∈ Lf, (xLine a.1 a.2.1 a.2.2).restrict f = 0)
    (hM_van : ∀ b ∈ Mf, (yLine b.1 b.2.1 b.2.2).restrict f = 0)
    (hcap : ∀ m1 ∈ Mf, ∀ m2 ∈ Mf, m1 ≠ m2 →
      (Lf.filter (fun l : K × K × K => l.2.1 * m1.1 + l.2.2 = m1.2.1 * l.1 + m1.2.2 ∧
        l.2.1 * m2.1 + l.2.2 = m2.2.1 * l.1 + m2.2.2)).card ≤ k) :
    ((Lf ×ˢ Mf).filter (fun z : (K × K × K) × (K × K × K) =>
      z.1.2.1 * z.2.1 + z.1.2.2 = z.2.2.1 * z.1.1 + z.2.2.2)).card ≤
      2 * Lf.card + (k + 2) * Mf.card := by
  classical
  by_cases hL_small : Lf.card ≤ 2
  · calc
      ((Lf ×ˢ Mf).filter _).card ≤ (Lf ×ˢ Mf).card := Finset.card_filter_le _ _
      _ = Lf.card * Mf.card := Finset.card_product Lf Mf
      _ ≤ 2 * Mf.card := Nat.mul_le_mul_right _ hL_small
      _ ≤ 2 * Lf.card + (k + 2) * Mf.card := by nlinarith
  by_cases hM_small : Mf.card ≤ 2
  · calc
      ((Lf ×ˢ Mf).filter _).card ≤ (Lf ×ˢ Mf).card := Finset.card_filter_le _ _
      _ = Lf.card * Mf.card := Finset.card_product Lf Mf
      _ ≤ Lf.card * 2 := Nat.mul_le_mul_left _ hM_small
      _ ≤ 2 * Lf.card + (k + 2) * Mf.card := by nlinarith
  push Not at hL_small hM_small
  -- Both Lf and Mf have at least 3 elements!
  obtain ⟨cxx, cxy, cxz, cyy, cyz, czz, cx, cy, cz, c0, hexp⟩ := poly3_deg_le_two_expand f hf_deg
  have h3L : ∃ l1 ∈ Lf, ∃ l2 ∈ Lf, ∃ l3 ∈ Lf, l1 ≠ l2 ∧ l1 ≠ l3 ∧ l2 ≠ l3 := by
    obtain ⟨l1, hl1⟩ := Finset.card_pos.mp (by omega : 0 < Lf.card)
    obtain ⟨l2, hl2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hl1]; omega : 0 < (Lf.erase l1).card)
    have hl2' := Finset.mem_erase.mp hl2
    obtain ⟨l3, hl3⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hl2, Finset.card_erase_of_mem hl1]; omega : 0 < ((Lf.erase l1).erase l2).card)
    have hl3' := Finset.mem_erase.mp hl3
    have hl3'' := Finset.mem_erase.mp hl3'.2
    exact ⟨l1, hl1, l2, hl2'.2, l3, hl3''.2, hl2'.1.symm, hl3''.1.symm, hl3'.1.symm⟩
  have h3M : ∃ m1 ∈ Mf, ∃ m2 ∈ Mf, ∃ m3 ∈ Mf, m1 ≠ m2 ∧ m1 ≠ m3 ∧ m2 ≠ m3 := by
    obtain ⟨m1, hm1⟩ := Finset.card_pos.mp (by omega : 0 < Mf.card)
    obtain ⟨m2, hm2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hm1]; omega : 0 < (Mf.erase m1).card)
    have hm2' := Finset.mem_erase.mp hm2
    obtain ⟨m3, hm3⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1]; omega : 0 < ((Mf.erase m1).erase m2).card)
    have hm3' := Finset.mem_erase.mp hm3
    have hm3'' := Finset.mem_erase.mp hm3'.2
    exact ⟨m1, hm1, m2, hm2'.2, m3, hm3''.2, hm2'.1.symm, hm3''.1.symm, hm3'.1.symm⟩
  obtain ⟨l1, hl1, l2, hl2, l3, hl3, hl12, hl13, hl23⟩ := h3L
  obtain ⟨m1, hm1, m2, hm2, m3, hm3, hm12, hm13, hm23⟩ := h3M
  -- For any l ∈ Lf, the t^2 coeff of eval3 f (t, l.1, l.2.1 * t + l.2.2) is cxx + cxz * l.2.1 + czz * l.2.1^2 = 0
  have hL_t2 : ∀ l ∈ Lf, cxx + cxz * l.2.1 + czz * l.2.1 ^ 2 = 0 := by
    intro l hl
    have hv := (Line3.restrict_eq_zero_iff_forall (xLine l.1 l.2.1 l.2.2) f).mp (hL_van l hl)
    have hpoly : ∀ t : K,
        (cxx + cxz * l.2.1 + czz * l.2.1 ^ 2) * t ^ 2 +
        (cxy * l.1 + cxz * l.2.2 + cyz * l.1 * l.2.1 + 2 * czz * l.2.1 * l.2.2 + cx + cz * l.2.1) * t +
        (cyy * l.1 ^ 2 + cyz * l.1 * l.2.2 + czz * l.2.2 ^ 2 + cy * l.1 + cz * l.2.2 + c0) = 0 := by
      intro t
      have h0 := hv t
      simp only [xLine, Line3.point, zero_add, mul_one, mul_zero, add_zero] at h0
      rw [hexp] at h0
      linear_combination h0
    -- An infinite field has 3 distinct elements (pick 0, and two others, or just use Polynomial!)
    let P : K[X] :=
      Polynomial.C (cyy * l.1 ^ 2 + cyz * l.1 * l.2.2 + czz * l.2.2 ^ 2 + cy * l.1 + cz * l.2.2 + c0) +
      Polynomial.C (cxy * l.1 + cxz * l.2.2 + cyz * l.1 * l.2.1 + 2 * czz * l.2.1 * l.2.2 + cx + cz * l.2.1) * Polynomial.X +
      Polynomial.C (cxx + cxz * l.2.1 + czz * l.2.1 ^ 2) * Polynomial.X ^ 2
    have hP0 : P = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := exists_eval_ne_zero_poly hne
      apply ht
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      linear_combination hpoly t
    have hc2 := congrArg (fun p : K[X] => p.coeff 2) hP0
    have hcoeff2 : P.coeff 2 = cxx + cxz * l.2.1 + czz * l.2.1 ^ 2 := by
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow]
      simp
    rw [hcoeff2, Polynomial.coeff_zero] at hc2
    exact hc2
  have hM_s2 : ∀ m ∈ Mf, cyy + cyz * m.2.1 + czz * m.2.1 ^ 2 = 0 := by
    intro m hm
    have hv := (Line3.restrict_eq_zero_iff_forall (yLine m.1 m.2.1 m.2.2) f).mp (hM_van m hm)
    let P : K[X] :=
      Polynomial.C (cxx * m.1 ^ 2 + cxz * m.1 * m.2.2 + czz * m.2.2 ^ 2 + cx * m.1 + cz * m.2.2 + c0) +
      Polynomial.C (cxy * m.1 + cxz * m.1 * m.2.1 + cyz * m.2.2 + 2 * czz * m.2.1 * m.2.2 + cy + cz * m.2.1) * Polynomial.X +
      Polynomial.C (cyy + cyz * m.2.1 + czz * m.2.1 ^ 2) * Polynomial.X ^ 2
    have hP0 : P = 0 := by
      by_contra hne
      obtain ⟨s, hs⟩ := exists_eval_ne_zero_poly hne
      apply hs
      have h0 := hv s
      simp only [yLine, Line3.point, zero_add, mul_one, mul_zero, add_zero] at h0
      rw [hexp] at h0
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      linear_combination h0
    have hc2 := congrArg (fun p : K[X] => p.coeff 2) hP0
    have hcoeff2 : P.coeff 2 = cyy + cyz * m.2.1 + czz * m.2.1 ^ 2 := by
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow]
      simp
    rw [hcoeff2, Polynomial.coeff_zero] at hc2
    exact hc2
  obtain ⟨hcxx, hcxz, hczz⟩ := quad_zero_of_three_roots cxx cxz czz l1.2.1 l2.2.1 l3.2.1
    (hL_u l1 hl1 l2 hl2 hl12) (hL_u l1 hl1 l3 hl3 hl13) (hL_u l2 hl2 l3 hl3 hl23)
    (hL_t2 l1 hl1) (hL_t2 l2 hl2) (hL_t2 l3 hl3)
  obtain ⟨hcyy, hcyz, _⟩ := quad_zero_of_three_roots cyy cyz czz m1.2.1 m2.2.1 m3.2.1
    (hM_v m1 hm1 m2 hm2 hm12) (hM_v m1 hm1 m3 hm3 hm13) (hM_v m2 hm2 m3 hm3 hm23)
    (hM_s2 m1 hm1) (hM_s2 m2 hm2) (hM_s2 m3 hm3)
  have hcz_ne : cz ≠ 0 := by
    intro hcz
    -- If cz = 0, then f(x, y, z) = cxy * x * y + cx * x + cy * y + c0 vanishes on all l ∈ Lf
    have hlin : ∀ l ∈ Lf, cxy * l.1 + cx = 0 ∧ cy * l.1 + c0 = 0 := by
      intro l hl
      have hv := (Line3.restrict_eq_zero_iff_forall (xLine l.1 l.2.1 l.2.2) f).mp (hL_van l hl)
      have h0 := hv 0
      have h1 := hv 1
      simp only [xLine, Line3.point, zero_add, mul_one, mul_zero, add_zero] at h0 h1
      rw [hexp] at h0 h1
      rw [hcxx, hcxz, hcyy, hcyz, hczz, hcz] at h0 h1
      exact ⟨by linear_combination h1 - h0, by linear_combination h0⟩
    have h1 := hlin l1 hl1
    have h2 := hlin l2 hl2
    have hy12 : l1.1 - l2.1 ≠ 0 := sub_ne_zero.mpr (hL_y l1 hl1 l2 hl2 hl12)
    have hcxy : cxy = 0 := (mul_eq_zero.mp (by linear_combination h1.1 - h2.1 : cxy * (l1.1 - l2.1) = 0)).resolve_right hy12
    have hcx : cx = 0 := by rw [hcxy, zero_mul, zero_add] at h1; exact h1.1
    have hcy : cy = 0 := (mul_eq_zero.mp (by linear_combination h1.2 - h2.2 : cy * (l1.1 - l2.1) = 0)).resolve_right hy12
    have hc0 : c0 = 0 := by rw [hcy, zero_mul, zero_add] at h1; exact h1.2
    obtain ⟨pt, hpt⟩ := exists_eval_ne_zero_mv hf_ne
    apply hpt
    have hval := hexp (pt 0) (pt 1) (pt 2)
    have hvec : ![pt 0, pt 1, pt 2] = pt := by ext i; fin_cases i <;> rfl
    unfold eval3 at hval
    rw [hvec, hcxx, hcxy, hcxz, hcyy, hcyz, hczz, hcx, hcy, hcz, hc0] at hval
    linear_combination hval
  -- Now cz ≠ 0, so f(x, y, z) = 0 uniquely determines z from (x, y)!
  -- Hence EVERY l ∈ Lf intersects EVERY m ∈ Mf!
  have hall_hit : ∀ l ∈ Lf, ∀ m ∈ Mf, l.2.1 * m.1 + l.2.2 = m.2.1 * l.1 + m.2.2 := by
    intro l hl m hm
    have hvl := (Line3.restrict_eq_zero_iff_forall (xLine l.1 l.2.1 l.2.2) f).mp (hL_van l hl) m.1
    have hvm := (Line3.restrict_eq_zero_iff_forall (yLine m.1 m.2.1 m.2.2) f).mp (hM_van m hm) l.1
    simp only [xLine, yLine, Line3.point, zero_add, mul_one, mul_zero, add_zero] at hvl hvm
    rw [hexp] at hvl hvm
    rw [hcxx, hcxz, hcyy, hcyz, hczz] at hvl hvm
    have hmul : cz * ((l.2.1 * m.1 + l.2.2) - (m.2.1 * l.1 + m.2.2)) = 0 := by
      linear_combination hvl - hvm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcz_ne)
  have hLf_le_k : Lf.card ≤ k := by
    have hfilt : Lf.filter (fun l => l.2.1 * m1.1 + l.2.2 = m1.2.1 * l.1 + m1.2.2 ∧
        l.2.1 * m2.1 + l.2.2 = m2.2.1 * l.1 + m2.2.2) = Lf := by
      ext l
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hl
      exact ⟨hall_hit l hl m1 hm1, hall_hit l hl m2 hm2⟩
    rw [← hfilt]
    exact hcap m1 hm1 m2 hm2 hm12
  calc
    ((Lf ×ˢ Mf).filter _).card ≤ (Lf ×ˢ Mf).card := Finset.card_filter_le _ _
    _ = Lf.card * Mf.card := Finset.card_product Lf Mf
    _ ≤ k * Mf.card := Nat.mul_le_mul_right _ hLf_le_k
    _ ≤ 2 * Lf.card + (k + 2) * Mf.card := by nlinarith

end

end Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Quadrics
