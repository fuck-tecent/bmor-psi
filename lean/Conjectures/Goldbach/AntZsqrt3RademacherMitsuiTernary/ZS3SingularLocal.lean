import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Totient
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Torus
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Shared

/-!
# ZS3SingularLocal: local Gauss sums and the singular series of Z[sqrt 3], sections 1-4

Port of sections 1-4 of the template file QGold5SingularSeries (definitions, character helpers,
reality, coprimality, CRT multiplicativity, vanishing on non-squarefree moduli).

Reused from the template modules (field free, NOT redefined here; a consumer must use the same objects):
* `QGold5Mitsui.e1` with `e1_zero`, `e1_add`, `e1_neg`, `e1_int` (module QGold5Torus);
* `QGold5Mitsui.majorCenters` (module QGold5Shared).
Taken from the ZS3 modules: `ZS3`, `zs3_mul_star` (ZS3Arithmetic), `qTotientNat` (ZS3Totient).

Declarations of this file, all in namespace `ZS3Mitsui`:
* definitions `localGaussSum`, `singularSeries`, `reducedCenters`, `singularTerm`: verbatim
  transcriptions of the template with `ZS3` in place of the template ring (elements are written
  `⟨a, b⟩` in the basis 1, sqrt 3). `reducedCenters` is a local copy (type free, same body).
* `e1_add_int`, `e1_sub`, `e1_div_eq_of_dvd_sub`, `e1_div_eq_one_iff`, `sum_e1_range`: local copies
  of the template helpers (same names and statements, living in `ZS3Mitsui`).

Differences from the template (name / statement / constants):
* `zs3_natCast_dvd_iff` replaces the template lemma `qgold_natCast_dvd_iff` (same statement for `ZS3`).
* every other public declaration keeps the template name and statement with `ZS3` substituted:
  `singularSeries_eq_sum_singularTerm`, `star_singularTerm`, `singularTerm_im_eq_zero`,
  `singularSeries_im_eq_zero`, `isCoprime_iff_of_sub_dvd`, `isCoprime_mod_q`,
  `isCoprime_natCast_of_nat_coprime`, `qTotientNat_one`, `qTotientNat_pos`, `singularTerm_one`,
  `qTotientNat_mul`, `localGaussSum_mul`, `singularTerm_mul`, `localGaussSum_prime_pow_eq_zero`,
  `singularTerm_prime_pow_eq_zero`, `singularTerm_eq_zero_of_not_squarefree`.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real
open QGold5Mitsui (e1 e1_zero e1_add e1_neg e1_int majorCenters)

/-! ### Section 1: Local Gauss sums and truncated singular series -/

/-- Local Gauss / Ramanujan sum over units of `ZS3 / (q)`. -/
noncomputable def localGaussSum (q a1 a2 : ℕ) : ℂ :=
  ∑ p ∈ ((Finset.range q) ×ˢ (Finset.range q)).filter
    (fun p => IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ZS3) (q : ZS3)),
    e1 (((a1 * p.1 + a2 * p.2 : ℕ) : ℝ) / (q : ℝ))

/-- Truncated ternary singular series for `ZS3`. -/
noncomputable def singularSeries (Q : ℕ) (z : ZS3) : ℂ :=
  ∑ c ∈ majorCenters Q,
    (localGaussSum c.1 c.2.1 c.2.2 / (qTotientNat c.1 : ℂ)) ^ 3 *
      e1 (-(((c.2.1 : ℤ) * z.re + (c.2.2 : ℤ) * z.im : ℤ) : ℝ) / (c.1 : ℝ))

/-- Reduced centers for a fixed denominator `q`. -/
def reducedCenters (q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range q) ×ˢ (Finset.range q)).filter
    (fun p => Nat.gcd (Nat.gcd p.1 p.2) q = 1)

/-- The `q`-th term `A(q, z)` of the singular series. -/
noncomputable def singularTerm (q : ℕ) (z : ZS3) : ℂ :=
  ∑ a ∈ reducedCenters q,
    (localGaussSum q a.1 a.2 / (qTotientNat q : ℂ)) ^ 3 *
      e1 (-(((a.1 : ℤ) * z.re + (a.2 : ℤ) * z.im : ℤ) : ℝ) / (q : ℝ))

lemma singularSeries_eq_sum_singularTerm (Q : ℕ) (z : ZS3) :
    singularSeries Q z = ∑ q ∈ Finset.Icc 1 Q, singularTerm q z := by
  unfold singularSeries singularTerm reducedCenters majorCenters
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun c _ => ⟨c.1, (c.2.1, c.2.2)⟩) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hc
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    exact ⟨hc.1.1, ⟨hc.2.1, hc.2.2.1⟩, hc.2.2.2⟩
  · intro c1 _ c2 _ h
    cases c1 with | mk q1 p1 =>
    cases p1 with | mk a1 b1 =>
    cases c2 with | mk q2 p2 =>
    cases p2 with | mk a2 b2 =>
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hs
    refine ⟨(s.1, (s.2.1, s.2.2)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨hs.1, ⟨lt_of_lt_of_le hs.2.1.1 hs.1.2, lt_of_lt_of_le hs.2.1.2 hs.1.2⟩⟩,
      hs.2.1.1, hs.2.1.2, hs.2.2⟩
  · intro c _; rfl

/-! ### Section 2: Character helpers and reality of `singularTerm` -/

lemma e1_add_int (t : ℝ) (n : ℤ) : e1 (t + (n : ℝ)) = e1 t := by
  rw [e1_add, e1_int, mul_one]

lemma e1_sub (s t : ℝ) : e1 (s - t) = e1 s * star (e1 t) := by
  rw [sub_eq_add_neg, e1_add, e1_neg]

lemma e1_div_eq_of_dvd_sub {q : ℕ} (hq : q ≠ 0) {a b : ℤ} (h : (q : ℤ) ∣ a - b) :
    e1 ((a : ℝ) / (q : ℝ)) = e1 ((b : ℝ) / (q : ℝ)) := by
  rcases h with ⟨k, hk⟩
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have ha : (a : ℝ) / (q : ℝ) = (b : ℝ) / (q : ℝ) + (k : ℝ) := by
    have hkR : (a : ℝ) - (b : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hqR]
    linarith
  rw [ha, e1_add_int]

lemma e1_div_eq_one_iff {q : ℕ} (hq : q ≠ 0) (a : ℤ) :
    e1 ((a : ℝ) / (q : ℝ)) = 1 ↔ (q : ℤ) ∣ a := by
  constructor
  · intro h
    unfold e1 at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num) Real.pi_ne_zero) Complex.I_ne_zero
    have h1 : (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) =
        (k : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
      push_cast at hk ⊢
      linear_combination hk
    have h2 : (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := mul_right_cancel₀ hpi h1
    have h3 : (a : ℝ) / (q : ℝ) = (k : ℝ) := by exact_mod_cast h2
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have h4 : (a : ℝ) = (q : ℝ) * (k : ℝ) := by
      rw [div_eq_iff hqR] at h3; linarith
    have h5 : a = (q : ℤ) * k := by exact_mod_cast h4
    exact ⟨k, h5⟩
  · rintro ⟨k, rfl⟩
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have : (((q : ℤ) * k : ℤ) : ℝ) / (q : ℝ) = (k : ℝ) := by
      push_cast; field_simp [hqR]
    rw [this, e1_int]

lemma sum_e1_range (q : ℕ) (hq : 0 < q) (a : ℤ) :
    ∑ x ∈ Finset.range q, e1 (((a * (x : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  have hq0 : q ≠ 0 := hq.ne'
  set w : ℂ := e1 ((a : ℝ) / (q : ℝ))
  have hterm : ∀ x : ℕ, e1 (((a * (x : ℤ) : ℤ) : ℝ) / (q : ℝ)) = w ^ x := by
    intro x
    induction x with
    | zero => simp [e1_zero]
    | succ n ih =>
      rw [pow_succ, ← ih]
      push_cast
      rw [← e1_add]
      congr 1; ring
  simp_rw [hterm]
  by_cases hdvd : (q : ℤ) ∣ a
  · rw [if_pos hdvd]
    have hw : w = 1 := (e1_div_eq_one_iff hq0 a).mpr hdvd
    simp [hw]
  · rw [if_neg hdvd]
    have hw : w ≠ 1 := fun h => hdvd ((e1_div_eq_one_iff hq0 a).mp h)
    have hgeom : (∑ x ∈ Finset.range q, w ^ x) * (w - 1) = w ^ q - 1 := by
      simpa [mul_comm] using geom_sum_mul w q
    have hwq : w ^ q = 1 := by
      rw [← hterm q]
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
      have : (((a * (q : ℤ) : ℤ) : ℝ) / (q : ℝ)) = (a : ℝ) := by
        push_cast; field_simp [hqR]
      rw [this, e1_int]
    rw [hwq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw)

private def negMod (q a : ℕ) : ℕ := if a = 0 then 0 else q - a

private lemma negMod_lt {q a : ℕ} (ha : a < q) : negMod q a < q := by
  unfold negMod; split_ifs <;> omega

private lemma negMod_negMod {q a : ℕ} (ha : a < q) : negMod q (negMod q a) = a := by
  unfold negMod
  by_cases h0 : a = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hne : q - a ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega

private lemma negMod_add_dvd {q a : ℕ} (ha : a < q) : (q : ℤ) ∣ (negMod q a : ℤ) + (a : ℤ) := by
  unfold negMod
  split_ifs with h0
  · subst h0; simp
  · refine ⟨1, ?_⟩; omega

private lemma gcd_negMod {q a b : ℕ} (ha : a < q) (hb : b < q) :
    Nat.gcd (Nat.gcd (negMod q a) (negMod q b)) q = Nat.gcd (Nat.gcd a b) q := by
  have hdvd_iff : ∀ d : ℕ, d ∣ negMod q a ∧ d ∣ negMod q b ∧ d ∣ q ↔ d ∣ a ∧ d ∣ b ∧ d ∣ q := by
    intro d
    have h1 : ∀ x : ℕ, x < q → d ∣ q → (d ∣ negMod q x ↔ d ∣ x) := by
      intro x hx hdq
      unfold negMod
      split_ifs with h0
      · subst h0; simp
      · exact Nat.dvd_sub_iff_right (le_of_lt hx) hdq
    constructor
    · rintro ⟨h1a, h1b, hdq⟩
      exact ⟨(h1 a ha hdq).mp h1a, (h1 b hb hdq).mp h1b, hdq⟩
    · rintro ⟨h1a, h1b, hdq⟩
      exact ⟨(h1 a ha hdq).mpr h1a, (h1 b hb hdq).mpr h1b, hdq⟩
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    have h := (hdvd_iff (Nat.gcd (Nat.gcd (negMod q a) (negMod q b)) q)).mp
      ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),
       (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _),
       Nat.gcd_dvd_right _ _⟩
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    have h := (hdvd_iff (Nat.gcd (Nat.gcd a b) q)).mpr
      ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),
       (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _),
       Nat.gcd_dvd_right _ _⟩
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

private lemma localGaussSum_negMod {q a1 a2 : ℕ} (hq : 1 ≤ q) (ha1 : a1 < q) (ha2 : a2 < q) :
    localGaussSum q (negMod q a1) (negMod q a2) = star (localGaussSum q a1 a2) := by
  unfold localGaussSum
  rw [star_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← e1_neg]
  have h1 : (q : ℤ) ∣ ((negMod q a1 * p.1 + negMod q a2 * p.2 : ℕ) : ℤ) -
      (-((a1 * p.1 + a2 * p.2 : ℕ) : ℤ)) := by
    have hd1 := negMod_add_dvd ha1
    have hd2 := negMod_add_dvd ha2
    have hsub : ((negMod q a1 * p.1 + negMod q a2 * p.2 : ℕ) : ℤ) -
        (-((a1 * p.1 + a2 * p.2 : ℕ) : ℤ)) =
        ((negMod q a1 : ℤ) + (a1 : ℤ)) * (p.1 : ℤ) + ((negMod q a2 : ℤ) + (a2 : ℤ)) * (p.2 : ℤ) := by
      push_cast; ring
    rw [hsub]
    exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
  have heq := e1_div_eq_of_dvd_sub (by omega : q ≠ 0) h1
  convert heq using 2
  push_cast; ring

lemma star_singularTerm (q : ℕ) (hq : 1 ≤ q) (z : ZS3) :
    star (singularTerm q z) = singularTerm q z := by
  unfold singularTerm
  rw [star_sum]
  refine Finset.sum_bij (fun a _ => (negMod q a.1, negMod q a.2)) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ⊢
    exact ⟨⟨negMod_lt ha.1.1, negMod_lt ha.1.2⟩, by rw [gcd_negMod ha.1.1 ha.1.2, ha.2]⟩
  · intro a1 ha1 a2 ha2 h
    simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha1 ha2
    simp only [Prod.mk.injEq] at h
    ext
    · have := congrArg (negMod q) h.1
      rwa [negMod_negMod ha1.1.1, negMod_negMod ha2.1.1] at this
    · have := congrArg (negMod q) h.2
      rwa [negMod_negMod ha1.1.2, negMod_negMod ha2.1.2] at this
  · intro b hb
    simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
    refine ⟨(negMod q b.1, negMod q b.2), ?_, ?_⟩
    · simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨negMod_lt hb.1.1, negMod_lt hb.1.2⟩, by rw [gcd_negMod hb.1.1 hb.1.2, hb.2]⟩
    · exact Prod.ext (negMod_negMod hb.1.1) (negMod_negMod hb.1.2)
  · intro a ha
    simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha
    rw [star_mul', star_pow, star_div₀, Complex.star_def, Complex.conj_natCast, ← Complex.star_def,
      ← localGaussSum_negMod hq ha.1.1 ha.1.2]
    congr 1
    rw [← e1_neg]
    have hd1 := negMod_add_dvd ha.1.1
    have hd2 := negMod_add_dvd ha.1.2
    have hdvd : (q : ℤ) ∣ (((a.1 : ℤ) * z.re + (a.2 : ℤ) * z.im : ℤ)) -
        (-(((negMod q a.1 : ℤ) * z.re + (negMod q a.2 : ℤ) * z.im : ℤ))) := by
      have hsub : ((a.1 : ℤ) * z.re + (a.2 : ℤ) * z.im) -
          (-(((negMod q a.1 : ℤ) * z.re + (negMod q a.2 : ℤ) * z.im))) =
          ((negMod q a.1 : ℤ) + (a.1 : ℤ)) * z.re + ((negMod q a.2 : ℤ) + (a.2 : ℤ)) * z.im := by
        ring
      rw [hsub]
      exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
    have heq := e1_div_eq_of_dvd_sub (by omega : q ≠ 0) hdvd
    convert heq using 2
    · push_cast; ring
    · push_cast; ring

lemma singularTerm_im_eq_zero (q : ℕ) (hq : 1 ≤ q) (z : ZS3) :
    (singularTerm q z).im = 0 := by
  have h := congrArg Complex.im (star_singularTerm q hq z)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

lemma singularSeries_im_eq_zero (Q : ℕ) (z : ZS3) :
    (singularSeries Q z).im = 0 := by
  rw [singularSeries_eq_sum_singularTerm, Complex.im_sum]
  exact Finset.sum_eq_zero fun q hq =>
    singularTerm_im_eq_zero q (Finset.mem_Icc.mp hq).1 z

/-! ### Section 3: Coprimality in `ZS3`, CRT, and multiplicativity -/

lemma zs3_natCast_dvd_iff (q : ℕ) (x : ZS3) :
    (q : ZS3) ∣ x ↔ (q : ℤ) ∣ x.re ∧ (q : ℤ) ∣ x.im := by
  rw [← Zsqrtd.intCast_dvd]
  simp

lemma isCoprime_iff_of_sub_dvd {q : ZS3} {x y : ZS3} (h : q ∣ x - y) :
    IsCoprime x q ↔ IsCoprime y q := by
  rcases h with ⟨k, hk⟩
  have hx : x = y + q * k := by linear_combination hk
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b + a * k, ?_⟩
    linear_combination hab - a * hx
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b - a * k, ?_⟩
    linear_combination hab + a * hx

lemma isCoprime_mod_q (q : ℕ) (x1 x2 : ℕ) :
    IsCoprime (⟨(x1 : ℤ), (x2 : ℤ)⟩ : ZS3) (q : ZS3) ↔
      IsCoprime (⟨((x1 % q : ℕ) : ℤ), ((x2 % q : ℕ) : ℤ)⟩ : ZS3) (q : ZS3) := by
  apply isCoprime_iff_of_sub_dvd
  rw [zs3_natCast_dvd_iff]
  constructor
  · refine ⟨(x1 / q : ℕ), ?_⟩
    have h := Nat.div_add_mod x1 q
    change (x1 : ℤ) - ((x1 % q : ℕ) : ℤ) = (q : ℤ) * ((x1 / q : ℕ) : ℤ)
    omega
  · refine ⟨(x2 / q : ℕ), ?_⟩
    have h := Nat.div_add_mod x2 q
    change (x2 : ℤ) - ((x2 % q : ℕ) : ℤ) = (q : ℤ) * ((x2 / q : ℕ) : ℤ)
    omega

lemma isCoprime_natCast_of_nat_coprime {q1 q2 : ℕ} (h : Nat.Coprime q1 q2) :
    IsCoprime (q1 : ZS3) (q2 : ZS3) := by
  have hz : IsCoprime (q1 : ℤ) (q2 : ℤ) := Int.isCoprime_iff_nat_coprime.mpr h
  rcases hz with ⟨a, b, hab⟩
  refine ⟨(a : ZS3), (b : ZS3), ?_⟩
  have := congrArg (Int.cast : ℤ → ZS3) hab
  simpa using this

lemma qTotientNat_one : qTotientNat 1 = 1 := by
  unfold qTotientNat
  have h : (((Finset.range 1) ×ˢ (Finset.range 1)).filter
      (fun p => IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ZS3) ((1 : ℕ) : ZS3))) = {(0, 0)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Nat.cast_one, isCoprime_one_right, and_true]
    constructor
    · rintro ⟨h1, h2⟩; exact Prod.ext (by omega) (by omega)
    · rintro rfl; exact ⟨by omega, by omega⟩
  rw [h]; simp

lemma qTotientNat_pos (q : ℕ) (hq : 1 ≤ q) : 0 < qTotientNat q := by
  by_cases h1 : q = 1
  · subst h1; rw [qTotientNat_one]; omega
  · unfold qTotientNat
    apply Finset.card_pos.mpr
    refine ⟨(1, 0), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : (⟨((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩ : ZS3) = 1 := by
      ext <;> simp
    rw [this]
    exact isCoprime_one_left

lemma singularTerm_one (z : ZS3) : singularTerm 1 z = 1 := by
  have hrc : reducedCenters 1 = {(0, 0)} := by
    ext a
    simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩; exact Prod.ext (by omega) (by omega)
    · rintro rfl; simp
  have hlg : localGaussSum 1 0 0 = 1 := by
    unfold localGaussSum
    have hf : (((Finset.range 1) ×ˢ (Finset.range 1)).filter
        (fun p => IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ZS3) ((1 : ℕ) : ZS3))) = {(0, 0)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
        Nat.cast_one, isCoprime_one_right, and_true]
      constructor
      · rintro ⟨h1, h2⟩; exact Prod.ext (by omega) (by omega)
      · rintro rfl; exact ⟨by omega, by omega⟩
    rw [hf]
    simp [e1_zero]
  unfold singularTerm
  rw [hrc, Finset.sum_singleton, hlg, qTotientNat_one]
  simp [e1_zero]

private lemma crt_range_bij {q1 q2 : ℕ} (hcop : Nat.Coprime q1 q2) :
    ∀ p : (ℕ × ℕ) × (ℕ × ℕ),
      p ∈ ((Finset.range q1) ×ˢ (Finset.range q1)) ×ˢ ((Finset.range q2) ×ˢ (Finset.range q2)) →
      ∃! x : ℕ × ℕ, x ∈ (Finset.range (q1 * q2)) ×ˢ (Finset.range (q1 * q2)) ∧
        x.1 % q1 = p.1.1 ∧ x.2 % q1 = p.1.2 ∧ x.1 % q2 = p.2.1 ∧ x.2 % q2 = p.2.2 := by
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  rcases hp with ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩
  have hq1 : 0 < q1 := by omega
  have hq2 : 0 < q2 := by omega
  have h1 := Nat.chineseRemainder hcop p.1.1 p.2.1
  have h2 := Nat.chineseRemainder hcop p.1.2 p.2.2
  set x1 := h1.val % (q1 * q2)
  set x2 := h2.val % (q1 * q2)
  have hx1_lt : x1 < q1 * q2 := Nat.mod_lt _ (Nat.mul_pos hq1 hq2)
  have hx2_lt : x2 < q1 * q2 := Nat.mod_lt _ (Nat.mul_pos hq1 hq2)
  have hx1_m1 : x1 % q1 = p.1.1 := by
    have : x1 ≡ h1.val [MOD q1] := Nat.ModEq.of_mul_right q2 (Nat.mod_modEq h1.val (q1 * q2))
    have htr := this.trans h1.property.1
    simpa [Nat.ModEq, Nat.mod_eq_of_lt h11] using htr
  have hx1_m2 : x1 % q2 = p.2.1 := by
    have : x1 ≡ h1.val [MOD q2] := Nat.ModEq.of_mul_left q1 (Nat.mod_modEq h1.val (q1 * q2))
    have htr := this.trans h1.property.2
    simpa [Nat.ModEq, Nat.mod_eq_of_lt h21] using htr
  have hx2_m1 : x2 % q1 = p.1.2 := by
    have : x2 ≡ h2.val [MOD q1] := Nat.ModEq.of_mul_right q2 (Nat.mod_modEq h2.val (q1 * q2))
    have htr := this.trans h2.property.1
    simpa [Nat.ModEq, Nat.mod_eq_of_lt h12] using htr
  have hx2_m2 : x2 % q2 = p.2.2 := by
    have : x2 ≡ h2.val [MOD q2] := Nat.ModEq.of_mul_left q1 (Nat.mod_modEq h2.val (q1 * q2))
    have htr := this.trans h2.property.2
    simpa [Nat.ModEq, Nat.mod_eq_of_lt h22] using htr
  refine ⟨(x1, x2), ⟨by simp [hx1_lt, hx2_lt], hx1_m1, hx2_m1, hx1_m2, hx2_m2⟩, ?_⟩
  rintro ⟨y1, y2⟩ ⟨hy, hy11, hy21, hy12, hy22⟩
  simp only [Finset.mem_product, Finset.mem_range] at hy
  ext
  · have hm : y1 ≡ x1 [MOD q1 * q2] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨by simp [Nat.ModEq, hy11, hx1_m1], by simp [Nat.ModEq, hy12, hx1_m2]⟩
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hy.1, Nat.mod_eq_of_lt hx1_lt] using hm
  · have hm : y2 ≡ x2 [MOD q1 * q2] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨by simp [Nat.ModEq, hy21, hx2_m1], by simp [Nat.ModEq, hy22, hx2_m2]⟩
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hy.2, Nat.mod_eq_of_lt hx2_lt] using hm

lemma qTotientNat_mul {q1 q2 : ℕ} (hcop : Nat.Coprime q1 q2) :
    qTotientNat (q1 * q2) = qTotientNat q1 * qTotientNat q2 := by
  by_cases hq1 : q1 = 0
  · subst hq1; simp [qTotientNat]
  by_cases hq2 : q2 = 0
  · subst hq2; simp [qTotientNat]
  unfold qTotientNat
  rw [← Finset.card_product]
  refine Finset.card_bij (fun p _ => ((p.1 % q1, p.2 % q1), (p.1 % q2, p.2 % q2))) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    have hmul : IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ZS3) ((q1 : ZS3) * (q2 : ZS3)) := by
      simpa [Nat.cast_mul] using hp.2
    rw [IsCoprime.mul_right_iff] at hmul
    refine ⟨⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hq1), Nat.mod_lt _ (Nat.pos_of_ne_zero hq1)⟩,
        (isCoprime_mod_q q1 p.1 p.2).mp hmul.1⟩,
      ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hq2), Nat.mod_lt _ (Nat.pos_of_ne_zero hq2)⟩,
        (isCoprime_mod_q q2 p.1 p.2).mp hmul.2⟩⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
    simp only [Prod.mk.injEq] at heq
    have h1 := crt_range_bij hcop ((p1.1 % q1, p1.2 % q1), (p1.1 % q2, p1.2 % q2)) (by
      simp [Nat.mod_lt _ (Nat.pos_of_ne_zero hq1), Nat.mod_lt _ (Nat.pos_of_ne_zero hq2)])
    have u1 := h1.unique ⟨by simp [hp1.1.1, hp1.1.2], rfl, rfl, rfl, rfl⟩
      ⟨by simp [hp2.1.1, hp2.1.2], heq.1.1.symm, heq.1.2.symm, heq.2.1.symm, heq.2.2.symm⟩
    exact u1
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hy
    have hbij := crt_range_bij hcop y (by simp [hy.1.1.1, hy.1.1.2, hy.2.1.1, hy.2.1.2])
    rcases hbij.exists with ⟨x, hx, hm1, hm2, hm3, hm4⟩
    refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      refine ⟨hx, ?_⟩
      rw [Nat.cast_mul, IsCoprime.mul_right_iff]
      exact ⟨(isCoprime_mod_q q1 x.1 x.2).mpr (by simpa [hm1, hm2] using hy.1.2),
             (isCoprime_mod_q q2 x.1 x.2).mpr (by simpa [hm3, hm4] using hy.2.2)⟩
    · exact Prod.ext (Prod.ext hm1 hm2) (Prod.ext hm3 hm4)

private lemma exists_crt_inverses {q1 q2 : ℕ} (hcop : Nat.Coprime q1 q2) (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) :
    ∃ u1 u2 : ℕ, u1 < q1 ∧ u2 < q2 ∧
      ((u1 * q2 : ℕ) : ℤ) ≡ 1 [ZMOD q1] ∧ ((u2 * q1 : ℕ) : ℤ) ≡ 1 [ZMOD q2] ∧
      ((q1 * q2 : ℕ) : ℤ) ∣ ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - 1 := by
  have hc1 := Nat.chineseRemainder hcop 1 0
  have hc2 := Nat.chineseRemainder hcop 0 1
  -- Better: use Bezout directly from Int.gcd_eq_gcd_ab
  have hbez := Int.gcd_eq_gcd_ab (q1 : ℤ) (q2 : ℤ)
  have hg : Int.gcd (q1 : ℤ) (q2 : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop
  rw [hg] at hbez
  -- 1 = q1 * a + q2 * b
  set a : ℤ := Int.gcdA (q1 : ℤ) (q2 : ℤ)
  set b : ℤ := Int.gcdB (q1 : ℤ) (q2 : ℤ)
  set u1 : ℕ := (b % (q1 : ℤ)).toNat
  set u2 : ℕ := (a % (q2 : ℤ)).toNat
  have hu1_cast : (u1 : ℤ) = b % (q1 : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg b (by omega))
  have hu2_cast : (u2 : ℤ) = a % (q2 : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have hu1_lt : u1 < q1 := by
    have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < q1)
    omega
  have hu2_lt : u2 < q2 := by
    have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < q2)
    omega
  have hm1 : ((u1 * q2 : ℕ) : ℤ) ≡ 1 [ZMOD q1] := by
    rw [Int.modEq_iff_dvd]
    have hdiv := Int.mul_ediv_add_emod b (q1 : ℤ)
    refine ⟨a + (b / (q1 : ℤ)) * (q2 : ℤ), ?_⟩
    push_cast
    rw [hu1_cast]
    linear_combination hbez - (q2 : ℤ) * hdiv
  have hm2 : ((u2 * q1 : ℕ) : ℤ) ≡ 1 [ZMOD q2] := by
    rw [Int.modEq_iff_dvd]
    have hdiv := Int.mul_ediv_add_emod a (q2 : ℤ)
    refine ⟨b + (a / (q2 : ℤ)) * (q1 : ℤ), ?_⟩
    push_cast
    rw [hu2_cast]
    linear_combination hbez - (q1 : ℤ) * hdiv
  have hdvd1 : (q1 : ℤ) ∣ ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - 1 := by
    have h := Int.modEq_iff_dvd.mp hm1.symm
    push_cast at h ⊢
    have : (u1 : ℤ) * (q2 : ℤ) + (u2 : ℤ) * (q1 : ℤ) - 1 =
        ((u1 : ℤ) * (q2 : ℤ) - 1) + (q1 : ℤ) * (u2 : ℤ) := by ring
    rw [this]
    exact dvd_add h (dvd_mul_right _ _)
  have hdvd2 : (q2 : ℤ) ∣ ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - 1 := by
    have h := Int.modEq_iff_dvd.mp hm2.symm
    push_cast at h ⊢
    have : (u1 : ℤ) * (q2 : ℤ) + (u2 : ℤ) * (q1 : ℤ) - 1 =
        ((u2 : ℤ) * (q1 : ℤ) - 1) + (q2 : ℤ) * (u1 : ℤ) := by ring
    rw [this]
    exact dvd_add h (dvd_mul_right _ _)
  have hdvd12 : ((q1 * q2 : ℕ) : ℤ) ∣ ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - 1 := by
    push_cast
    have hcopZ : IsCoprime (q1 : ℤ) (q2 : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
    exact hcopZ.mul_dvd hdvd1 hdvd2
  exact ⟨u1, u2, hu1_lt, hu2_lt, hm1, hm2, hdvd12⟩

lemma localGaussSum_mul {q1 q2 a1 a2 u1 u2 : ℕ} (hcop : Nat.Coprime q1 q2)
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2)
    (hdiv : ((q1 * q2 : ℕ) : ℤ) ∣ ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - 1) :
    localGaussSum (q1 * q2) a1 a2 =
      localGaussSum q1 ((a1 * u1) % q1) ((a2 * u1) % q1) *
        localGaussSum q2 ((a1 * u2) % q2) ((a2 * u2) % q2) := by
  unfold localGaussSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => ((p.1 % q1, p.2 % q1), (p.1 % q2, p.2 % q2))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    have hmul : IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ZS3) ((q1 : ZS3) * (q2 : ZS3)) := by
      simpa [Nat.cast_mul] using hp.2
    rw [IsCoprime.mul_right_iff] at hmul
    exact ⟨⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩,
        (isCoprime_mod_q q1 p.1 p.2).mp hmul.1⟩,
      ⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩,
        (isCoprime_mod_q q2 p.1 p.2).mp hmul.2⟩⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
    simp only [Prod.mk.injEq] at heq
    have h1 := crt_range_bij hcop ((p1.1 % q1, p1.2 % q1), (p1.1 % q2, p1.2 % q2)) (by
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩,
        ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩⟩)
    exact h1.unique ⟨by simp [hp1.1.1, hp1.1.2], rfl, rfl, rfl, rfl⟩
      ⟨by simp [hp2.1.1, hp2.1.2], heq.1.1.symm, heq.1.2.symm, heq.2.1.symm, heq.2.2.symm⟩
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hy
    have hbij := crt_range_bij hcop y (by simp [hy.1.1.1, hy.1.1.2, hy.2.1.1, hy.2.1.2])
    rcases hbij.exists with ⟨x, hx, hm1, hm2, hm3, hm4⟩
    refine ⟨x, ?_, Prod.ext (Prod.ext hm1 hm2) (Prod.ext hm3 hm4)⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
    refine ⟨hx, ?_⟩
    rw [Nat.cast_mul, IsCoprime.mul_right_iff]
    exact ⟨(isCoprime_mod_q q1 x.1 x.2).mpr (by simpa [hm1, hm2] using hy.1.2),
           (isCoprime_mod_q q2 x.1 x.2).mpr (by simpa [hm3, hm4] using hy.2.2)⟩
  · intro p _
    rw [← e1_add]
    have hq1R : (q1 : ℝ) ≠ 0 := by positivity
    have hq2R : (q2 : ℝ) ≠ 0 := by positivity
    have hsum_eq : ((((a1 * u1 % q1 * (p.1 % q1) + a2 * u1 % q1 * (p.2 % q1) : ℕ) : ℝ) / (q1 : ℝ)) +
        (((a1 * u2 % q2 * (p.1 % q2) + a2 * u2 % q2 * (p.2 % q2) : ℕ) : ℝ) / (q2 : ℝ))) =
        ((((a1 * u1 % q1 * (p.1 % q1) + a2 * u1 % q1 * (p.2 % q1)) * q2 +
          (a1 * u2 % q2 * (p.1 % q2) + a2 * u2 % q2 * (p.2 % q2)) * q1 : ℕ) : ℤ) : ℝ) /
        ((q1 * q2 : ℕ) : ℝ) := by
      have hcast1 : (((a1 * u1 % q1 * (p.1 % q1) + a2 * u1 % q1 * (p.2 % q1)) * q2 +
          (a1 * u2 % q2 * (p.1 % q2) + a2 * u2 % q2 * (p.2 % q2)) * q1 : ℕ) : ℤ) =
          (((a1 * u1 % q1 * (p.1 % q1) + a2 * u1 % q1 * (p.2 % q1) : ℕ) : ℤ) * (q2 : ℤ) +
          ((a1 * u2 % q2 * (p.1 % q2) + a2 * u2 % q2 * (p.2 % q2) : ℕ) : ℤ) * (q1 : ℤ)) := by
        simp only [Nat.cast_add, Nat.cast_mul]
      rw [hcast1, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]
      field_simp [hq1R, hq2R]
    rw [hsum_eq]
    have hlhs : (((a1 * p.1 + a2 * p.2 : ℕ) : ℝ) / ((q1 * q2 : ℕ) : ℝ)) =
        ((((a1 * p.1 + a2 * p.2 : ℕ) : ℤ) : ℝ) / ((q1 * q2 : ℕ) : ℝ)) := by simp
    rw [hlhs]
    apply e1_div_eq_of_dvd_sub (by positivity)
    set N1 : ℤ := ((a1 * p.1 + a2 * p.2 : ℕ) : ℤ)
    set N2 : ℤ := (((a1 * u1 % q1 * (p.1 % q1) + a2 * u1 % q1 * (p.2 % q1)) * q2 +
      (a1 * u2 % q2 * (p.1 % q2) + a2 * u2 % q2 * (p.2 % q2)) * q1 : ℕ) : ℤ)
    have hstep : ((q1 * q2 : ℕ) : ℤ) ∣ N1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - N1 := by
      have : N1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - N1 = N1 * (((u1 * q2 + u2 * q1 : ℕ) : ℤ) - 1) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right hdiv N1
    have hmod_nat : ∀ x m : ℕ, (m : ℤ) ∣ ((x % m : ℕ) : ℤ) - (x : ℤ) := by
      intro x m
      refine ⟨-((x / m : ℕ) : ℤ), ?_⟩
      have h : (m : ℤ) * ((x / m : ℕ) : ℤ) + ((x % m : ℕ) : ℤ) = (x : ℤ) := by
        exact_mod_cast Nat.div_add_mod x m
      linarith
    have hd1 : (q1 : ℤ) ∣ N1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - N2 := by
      have hmod1 : (q1 : ℤ) ∣ ((a1 * u1 % q1 : ℕ) : ℤ) - ((a1 * u1 : ℕ) : ℤ) := hmod_nat _ _
      have hmod2 : (q1 : ℤ) ∣ ((a2 * u1 % q1 : ℕ) : ℤ) - ((a2 * u1 : ℕ) : ℤ) := hmod_nat _ _
      have hmod3 : (q1 : ℤ) ∣ ((p.1 % q1 : ℕ) : ℤ) - (p.1 : ℤ) := hmod_nat _ _
      have hmod4 : (q1 : ℤ) ∣ ((p.2 % q1 : ℕ) : ℤ) - (p.2 : ℤ) := hmod_nat _ _
      have hsub1 : (q1 : ℤ) ∣ ((a1 * u1 : ℕ) : ℤ) * (p.1 : ℤ) -
          ((a1 * u1 % q1 : ℕ) : ℤ) * ((p.1 % q1 : ℕ) : ℤ) := by
        have : ((a1 * u1 : ℕ) : ℤ) * (p.1 : ℤ) -
            ((a1 * u1 % q1 : ℕ) : ℤ) * ((p.1 % q1 : ℕ) : ℤ) =
            -(((a1 * u1 % q1 : ℕ) : ℤ) - ((a1 * u1 : ℕ) : ℤ)) * (p.1 : ℤ) -
            ((a1 * u1 % q1 : ℕ) : ℤ) * (((p.1 % q1 : ℕ) : ℤ) - (p.1 : ℤ)) := by ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr hmod1) _) (dvd_mul_of_dvd_right hmod3 _)
      have hsub2 : (q1 : ℤ) ∣ ((a2 * u1 : ℕ) : ℤ) * (p.2 : ℤ) -
          ((a2 * u1 % q1 : ℕ) : ℤ) * ((p.2 % q1 : ℕ) : ℤ) := by
        have : ((a2 * u1 : ℕ) : ℤ) * (p.2 : ℤ) -
            ((a2 * u1 % q1 : ℕ) : ℤ) * ((p.2 % q1 : ℕ) : ℤ) =
            -(((a2 * u1 % q1 : ℕ) : ℤ) - ((a2 * u1 : ℕ) : ℤ)) * (p.2 : ℤ) -
            ((a2 * u1 % q1 : ℕ) : ℤ) * (((p.2 % q1 : ℕ) : ℤ) - (p.2 : ℤ)) := by ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr hmod2) _) (dvd_mul_of_dvd_right hmod4 _)
      have hrew : N1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - N2 =
          ((((a1 * u1 : ℕ) : ℤ) * (p.1 : ℤ) - ((a1 * u1 % q1 : ℕ) : ℤ) * ((p.1 % q1 : ℕ) : ℤ)) +
           (((a2 * u1 : ℕ) : ℤ) * (p.2 : ℤ) - ((a2 * u1 % q1 : ℕ) : ℤ) * ((p.2 % q1 : ℕ) : ℤ))) * (q2 : ℤ) +
          (q1 : ℤ) * (N1 * (u2 : ℤ) -
            ((a1 * u2 % q2 * (p.1 % q2) + a2 * u2 % q2 * (p.2 % q2) : ℕ) : ℤ)) := by
        dsimp [N1, N2]; push_cast; ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_add hsub1 hsub2) _) (dvd_mul_right _ _)
    have hd2 : (q2 : ℤ) ∣ N1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - N2 := by
      have hmod1 : (q2 : ℤ) ∣ ((a1 * u2 % q2 : ℕ) : ℤ) - ((a1 * u2 : ℕ) : ℤ) := hmod_nat _ _
      have hmod2 : (q2 : ℤ) ∣ ((a2 * u2 % q2 : ℕ) : ℤ) - ((a2 * u2 : ℕ) : ℤ) := hmod_nat _ _
      have hmod3 : (q2 : ℤ) ∣ ((p.1 % q2 : ℕ) : ℤ) - (p.1 : ℤ) := hmod_nat _ _
      have hmod4 : (q2 : ℤ) ∣ ((p.2 % q2 : ℕ) : ℤ) - (p.2 : ℤ) := hmod_nat _ _
      have hsub1 : (q2 : ℤ) ∣ ((a1 * u2 : ℕ) : ℤ) * (p.1 : ℤ) -
          ((a1 * u2 % q2 : ℕ) : ℤ) * ((p.1 % q2 : ℕ) : ℤ) := by
        have : ((a1 * u2 : ℕ) : ℤ) * (p.1 : ℤ) -
            ((a1 * u2 % q2 : ℕ) : ℤ) * ((p.1 % q2 : ℕ) : ℤ) =
            -(((a1 * u2 % q2 : ℕ) : ℤ) - ((a1 * u2 : ℕ) : ℤ)) * (p.1 : ℤ) -
            ((a1 * u2 % q2 : ℕ) : ℤ) * (((p.1 % q2 : ℕ) : ℤ) - (p.1 : ℤ)) := by ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr hmod1) _) (dvd_mul_of_dvd_right hmod3 _)
      have hsub2 : (q2 : ℤ) ∣ ((a2 * u2 : ℕ) : ℤ) * (p.2 : ℤ) -
          ((a2 * u2 % q2 : ℕ) : ℤ) * ((p.2 % q2 : ℕ) : ℤ) := by
        have : ((a2 * u2 : ℕ) : ℤ) * (p.2 : ℤ) -
            ((a2 * u2 % q2 : ℕ) : ℤ) * ((p.2 % q2 : ℕ) : ℤ) =
            -(((a2 * u2 % q2 : ℕ) : ℤ) - ((a2 * u2 : ℕ) : ℤ)) * (p.2 : ℤ) -
            ((a2 * u2 % q2 : ℕ) : ℤ) * (((p.2 % q2 : ℕ) : ℤ) - (p.2 : ℤ)) := by ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr hmod2) _) (dvd_mul_of_dvd_right hmod4 _)
      have hrew : N1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - N2 =
          ((((a1 * u2 : ℕ) : ℤ) * (p.1 : ℤ) - ((a1 * u2 % q2 : ℕ) : ℤ) * ((p.1 % q2 : ℕ) : ℤ)) +
           (((a2 * u2 : ℕ) : ℤ) * (p.2 : ℤ) - ((a2 * u2 % q2 : ℕ) : ℤ) * ((p.2 % q2 : ℕ) : ℤ))) * (q1 : ℤ) +
          (q2 : ℤ) * (N1 * (u1 : ℤ) -
            ((a1 * u1 % q1 * (p.1 % q1) + a2 * u1 % q1 * (p.2 % q1) : ℕ) : ℤ)) := by
        dsimp [N1, N2]; push_cast; ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_add hsub1 hsub2) _) (dvd_mul_right _ _)
    have hd12 : ((q1 * q2 : ℕ) : ℤ) ∣ N1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - N2 := by
      push_cast
      have hcopZ : IsCoprime (q1 : ℤ) (q2 : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
      exact hcopZ.mul_dvd hd1 hd2
    have hfinal : N1 - N2 = (N1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - N2) -
        (N1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - N1) := by ring
    rw [hfinal]
    exact dvd_sub hd12 hstep

private lemma coprime_of_mul_modEq_one {q u m : ℕ} (h : ((u * m : ℕ) : ℤ) ≡ 1 [ZMOD q]) :
    Nat.Coprime u q := by
  have hdvd : (q : ℤ) ∣ (u : ℤ) * (m : ℤ) - 1 := by
    simpa [Nat.cast_mul] using Int.modEq_iff_dvd.mp h.symm
  rcases hdvd with ⟨k, hk⟩
  have hcopZ : IsCoprime (u : ℤ) (q : ℤ) := ⟨(m : ℤ), -k, by linarith⟩
  exact Int.isCoprime_iff_nat_coprime.mp hcopZ

private lemma gcd_mul_unit_mod {q a b u : ℕ} (hu : Nat.Coprime u q) :
    Nat.gcd (Nat.gcd ((a * u) % q) ((b * u) % q)) q = Nat.gcd (Nat.gcd a b) q := by
  have hdvd_iff : ∀ d : ℕ, d ∣ (a * u) % q ∧ d ∣ (b * u) % q ∧ d ∣ q ↔ d ∣ a ∧ d ∣ b ∧ d ∣ q := by
    intro d
    have h1 : ∀ x : ℕ, d ∣ q → (d ∣ (x * u) % q ↔ d ∣ x) := by
      intro x hdq
      have hdm : d ∣ (x * u) % q ↔ d ∣ x * u := by
        have h := Nat.div_add_mod (x * u) q
        constructor
        · intro h1; rw [← h]; exact dvd_add (dvd_mul_of_dvd_left hdq _) h1
        · intro h1; exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hdq _)).mp (h.symm ▸ h1)
      rw [hdm]
      have hdu : Nat.Coprime d u := (hu.coprime_dvd_right hdq).symm
      exact ⟨fun h => hdu.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h u⟩
    constructor
    · rintro ⟨h1a, h1b, hdq⟩; exact ⟨(h1 a hdq).mp h1a, (h1 b hdq).mp h1b, hdq⟩
    · rintro ⟨h1a, h1b, hdq⟩; exact ⟨(h1 a hdq).mpr h1a, (h1 b hdq).mpr h1b, hdq⟩
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    have h := (hdvd_iff (Nat.gcd (Nat.gcd ((a * u) % q) ((b * u) % q)) q)).mp
      ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),
       (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _),
       Nat.gcd_dvd_right _ _⟩
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    have h := (hdvd_iff (Nat.gcd (Nat.gcd a b) q)).mpr
      ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),
       (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _),
       Nat.gcd_dvd_right _ _⟩
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

lemma singularTerm_mul {q1 q2 : ℕ} (hcop : Nat.Coprime q1 q2) (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2)
    (z : ZS3) :
    singularTerm (q1 * q2) z = singularTerm q1 z * singularTerm q2 z := by
  rcases exists_crt_inverses hcop hq1 hq2 with ⟨u1, u2, _, _, hm1, hm2, hdiv⟩
  have hu1 : Nat.Coprime u1 q1 := coprime_of_mul_modEq_one hm1
  have hu2 : Nat.Coprime u2 q2 := coprime_of_mul_modEq_one hm2
  unfold singularTerm
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun a _ => (((a.1 * u1) % q1, (a.2 * u1) % q1),
      ((a.1 * u2) % q2, (a.2 * u2) % q2))) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ⊢
    have hg1 : Nat.gcd (Nat.gcd a.1 a.2) q1 = 1 :=
      Nat.eq_one_of_dvd_one (ha.2 ▸ Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_right q1 q2))
    have hg2 : Nat.gcd (Nat.gcd a.1 a.2) q2 = 1 :=
      Nat.eq_one_of_dvd_one (ha.2 ▸ Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_left q2 q1))
    exact ⟨⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩,
        by rw [gcd_mul_unit_mod hu1, hg1]⟩,
      ⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩,
        by rw [gcd_mul_unit_mod hu2, hg2]⟩⟩
  · intro a ha b hb heq
    simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha hb
    simp only [Prod.mk.injEq] at heq
    have hmod_eq : ∀ x y : ℕ, (x * u1) % q1 = (y * u1) % q1 → (x * u2) % q2 = (y * u2) % q2 →
        x < q1 * q2 → y < q1 * q2 → x = y := by
      intro x y h1 h2 hx hy
      have h1' : x * u1 ≡ y * u1 [MOD q1] := h1
      have h2' : x * u2 ≡ y * u2 [MOD q2] := h2
      have hx1 : x ≡ y [MOD q1] := Nat.ModEq.cancel_right_of_coprime hu1.symm h1'
      have hx2 : x ≡ y [MOD q2] := Nat.ModEq.cancel_right_of_coprime hu2.symm h2'
      have hx12 : x ≡ y [MOD q1 * q2] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hx1, hx2⟩
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hx12
    exact Prod.ext (hmod_eq a.1 b.1 heq.1.1 heq.2.1 ha.1.1 hb.1.1)
      (hmod_eq a.2 b.2 heq.1.2 heq.2.2 ha.1.2 hb.1.2)
  · intro y hy
    simp only [Finset.mem_product, reducedCenters, Finset.mem_filter, Finset.mem_range] at hy
    -- Given y = ((b1, c1), (b2, c2)), take a1 = (b1 * q2 + b2 * q1) % (q1 * q2), a2 = (c1 * q2 + c2 * q1) % (q1 * q2)
    set a1 := (y.1.1 * q2 + y.2.1 * q1) % (q1 * q2)
    set a2 := (y.1.2 * q2 + y.2.2 * q1) % (q1 * q2)
    have hmul_u1 : ∀ b1 b2 : ℕ, b1 < q1 → ((b1 * q2 + b2 * q1) % (q1 * q2) * u1) % q1 = b1 := by
      intro b1 b2 hb1
      have h1 : (b1 * q2 + b2 * q1) % (q1 * q2) ≡ b1 * q2 + b2 * q1 [MOD q1] :=
        Nat.ModEq.of_mul_right q2 (Nat.mod_modEq _ (q1 * q2))
      have h2 : (b1 * q2 + b2 * q1) % (q1 * q2) * u1 ≡ (b1 * q2 + b2 * q1) * u1 [MOD q1] :=
        h1.mul_right u1
      have h3 : (((b1 * q2 + b2 * q1) * u1 : ℕ) : ℤ) ≡ (b1 : ℤ) [ZMOD q1] := by
        have hstep : (((b1 * q2 + b2 * q1) * u1 : ℕ) : ℤ) - (b1 : ℤ) =
            (b1 : ℤ) * (((u1 * q2 : ℕ) : ℤ) - 1) + (q1 : ℤ) * ((b2 * u1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [Int.modEq_iff_dvd]
        have hm1' := Int.modEq_iff_dvd.mp hm1.symm
        have : (b1 : ℤ) - (((b1 * q2 + b2 * q1) * u1 : ℕ) : ℤ) =
            -((((b1 * q2 + b2 * q1) * u1 : ℕ) : ℤ) - (b1 : ℤ)) := by ring
        rw [this, hstep]
        exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hm1' _) (dvd_mul_right _ _))
      have h3' : (b1 * q2 + b2 * q1) * u1 ≡ b1 [MOD q1] := Int.natCast_modEq_iff.mp h3
      have htr := h2.trans h3'
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hb1] using htr
    have hmul_u2 : ∀ b1 b2 : ℕ, b2 < q2 → ((b1 * q2 + b2 * q1) % (q1 * q2) * u2) % q2 = b2 := by
      intro b1 b2 hb2
      have h1 : (b1 * q2 + b2 * q1) % (q1 * q2) ≡ b1 * q2 + b2 * q1 [MOD q2] :=
        Nat.ModEq.of_mul_left q1 (Nat.mod_modEq _ (q1 * q2))
      have h2 : (b1 * q2 + b2 * q1) % (q1 * q2) * u2 ≡ (b1 * q2 + b2 * q1) * u2 [MOD q2] :=
        h1.mul_right u2
      have h3 : (((b1 * q2 + b2 * q1) * u2 : ℕ) : ℤ) ≡ (b2 : ℤ) [ZMOD q2] := by
        have hstep : (((b1 * q2 + b2 * q1) * u2 : ℕ) : ℤ) - (b2 : ℤ) =
            (b2 : ℤ) * (((u2 * q1 : ℕ) : ℤ) - 1) + (q2 : ℤ) * ((b1 * u2 : ℕ) : ℤ) := by
          push_cast; ring
        rw [Int.modEq_iff_dvd]
        have hm2' := Int.modEq_iff_dvd.mp hm2.symm
        have : (b2 : ℤ) - (((b1 * q2 + b2 * q1) * u2 : ℕ) : ℤ) =
            -((((b1 * q2 + b2 * q1) * u2 : ℕ) : ℤ) - (b2 : ℤ)) := by ring
        rw [this, hstep]
        exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hm2' _) (dvd_mul_right _ _))
      have h3' : (b1 * q2 + b2 * q1) * u2 ≡ b2 [MOD q2] := Int.natCast_modEq_iff.mp h3
      have htr := h2.trans h3'
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hb2] using htr
    have ha1_u1 := hmul_u1 y.1.1 y.2.1 hy.1.1.1
    have ha2_u1 := hmul_u1 y.1.2 y.2.2 hy.1.1.2
    have ha1_u2 := hmul_u2 y.1.1 y.2.1 hy.2.1.1
    have ha2_u2 := hmul_u2 y.1.2 y.2.2 hy.2.1.2
    refine ⟨(a1, a2), ?_, Prod.ext (Prod.ext ha1_u1 ha2_u1) (Prod.ext ha1_u2 ha2_u2)⟩
    simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)),
      Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩, ?_⟩
    have hg1 : Nat.Coprime (Nat.gcd a1 a2) q1 := by
      show Nat.gcd (Nat.gcd a1 a2) q1 = 1
      rw [← gcd_mul_unit_mod hu1, ha1_u1, ha2_u1, hy.1.2]
    have hg2 : Nat.Coprime (Nat.gcd a1 a2) q2 := by
      show Nat.gcd (Nat.gcd a1 a2) q2 = 1
      rw [← gcd_mul_unit_mod hu2, ha1_u2, ha2_u2, hy.2.2]
    exact hg1.mul_right hg2
  · intro a _
    rw [localGaussSum_mul hcop hq1 hq2 hdiv, qTotientNat_mul hcop, Nat.cast_mul]
    have hpow :
        (localGaussSum q1 (a.1 * u1 % q1) (a.2 * u1 % q1) *
          localGaussSum q2 (a.1 * u2 % q2) (a.2 * u2 % q2) /
          ((qTotientNat q1 : ℂ) * (qTotientNat q2 : ℂ))) ^ 3 =
        (localGaussSum q1 (a.1 * u1 % q1) (a.2 * u1 % q1) / (qTotientNat q1 : ℂ)) ^ 3 *
          (localGaussSum q2 (a.1 * u2 % q2) (a.2 * u2 % q2) / (qTotientNat q2 : ℂ)) ^ 3 := by
      ring
    have he1 :
        e1 (-(((a.1 : ℤ) * z.re + (a.2 : ℤ) * z.im : ℤ) : ℝ) / ((q1 * q2 : ℕ) : ℝ)) =
        e1 (-((((a.1 * u1 % q1 : ℕ) : ℤ) * z.re + ((a.2 * u1 % q1 : ℕ) : ℤ) * z.im : ℤ) : ℝ) / (q1 : ℝ)) *
        e1 (-((((a.1 * u2 % q2 : ℕ) : ℤ) * z.re + ((a.2 * u2 % q2 : ℕ) : ℤ) * z.im : ℤ) : ℝ) / (q2 : ℝ)) := by
      rw [← e1_add]
      have hq1R : (q1 : ℝ) ≠ 0 := by positivity
      have hq2R : (q2 : ℝ) ≠ 0 := by positivity
      have hcomb :
          (-((((a.1 * u1 % q1 : ℕ) : ℤ) * z.re + ((a.2 * u1 % q1 : ℕ) : ℤ) * z.im : ℤ) : ℝ) / (q1 : ℝ)) +
          (-((((a.1 * u2 % q2 : ℕ) : ℤ) * z.re + ((a.2 * u2 % q2 : ℕ) : ℤ) * z.im : ℤ) : ℝ) / (q2 : ℝ)) =
          (((-((((a.1 * u1 % q1 : ℕ) : ℤ) * z.re + ((a.2 * u1 % q1 : ℕ) : ℤ) * z.im) * (q2 : ℤ) +
              (((a.1 * u2 % q2 : ℕ) : ℤ) * z.re + ((a.2 * u2 % q2 : ℕ) : ℤ) * z.im) * (q1 : ℤ)) : ℤ)) : ℝ) /
          ((q1 * q2 : ℕ) : ℝ) := by
        push_cast; field_simp [hq1R, hq2R]; ring
      rw [hcomb]
      have hlhs : (-(((a.1 : ℤ) * z.re + (a.2 : ℤ) * z.im : ℤ) : ℝ) / ((q1 * q2 : ℕ) : ℝ)) =
          (((-((a.1 : ℤ) * z.re + (a.2 : ℤ) * z.im) : ℤ)) : ℝ) / ((q1 * q2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hlhs]
      apply e1_div_eq_of_dvd_sub (by positivity)
      set L1 : ℤ := (a.1 : ℤ) * z.re + (a.2 : ℤ) * z.im
      set L2 : ℤ := (((a.1 * u1 % q1 : ℕ) : ℤ) * z.re + ((a.2 * u1 % q1 : ℕ) : ℤ) * z.im) * (q2 : ℤ) +
          (((a.1 * u2 % q2 : ℕ) : ℤ) * z.re + ((a.2 * u2 % q2 : ℕ) : ℤ) * z.im) * (q1 : ℤ)
      have hneg : (-L1) - (-L2) = -(L1 - L2) := by ring
      rw [hneg]
      apply dvd_neg.mpr
      have hstep : ((q1 * q2 : ℕ) : ℤ) ∣ L1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - L1 := by
        have : L1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - L1 = L1 * (((u1 * q2 + u2 * q1 : ℕ) : ℤ) - 1) := by ring
        rw [this]; exact dvd_mul_of_dvd_right hdiv L1
      have hmod_nat : ∀ x m : ℕ, (m : ℤ) ∣ ((x % m : ℕ) : ℤ) - (x : ℤ) := by
        intro x m
        refine ⟨-((x / m : ℕ) : ℤ), ?_⟩
        have h : (m : ℤ) * ((x / m : ℕ) : ℤ) + ((x % m : ℕ) : ℤ) = (x : ℤ) := by
          exact_mod_cast Nat.div_add_mod x m
        linarith
      have hd1 : (q1 : ℤ) ∣ L1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - L2 := by
        have hmod1 : (q1 : ℤ) ∣ ((a.1 * u1 % q1 : ℕ) : ℤ) - ((a.1 * u1 : ℕ) : ℤ) := hmod_nat _ _
        have hmod2 : (q1 : ℤ) ∣ ((a.2 * u1 % q1 : ℕ) : ℤ) - ((a.2 * u1 : ℕ) : ℤ) := hmod_nat _ _
        have hrew : L1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - L2 =
            (-(((a.1 * u1 % q1 : ℕ) : ℤ) - ((a.1 * u1 : ℕ) : ℤ)) * z.re -
             (((a.2 * u1 % q1 : ℕ) : ℤ) - ((a.2 * u1 : ℕ) : ℤ)) * z.im) * (q2 : ℤ) +
            (q1 : ℤ) * (L1 * (u2 : ℤ) -
              (((a.1 * u2 % q2 : ℕ) : ℤ) * z.re + ((a.2 * u2 % q2 : ℕ) : ℤ) * z.im)) := by
          dsimp [L1, L2]; push_cast; ring
        rw [hrew]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr hmod1) _)
          (dvd_mul_of_dvd_left hmod2 _)) _) (dvd_mul_right _ _)
      have hd2 : (q2 : ℤ) ∣ L1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - L2 := by
        have hmod1 : (q2 : ℤ) ∣ ((a.1 * u2 % q2 : ℕ) : ℤ) - ((a.1 * u2 : ℕ) : ℤ) := hmod_nat _ _
        have hmod2 : (q2 : ℤ) ∣ ((a.2 * u2 % q2 : ℕ) : ℤ) - ((a.2 * u2 : ℕ) : ℤ) := hmod_nat _ _
        have hrew : L1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - L2 =
            (-(((a.1 * u2 % q2 : ℕ) : ℤ) - ((a.1 * u2 : ℕ) : ℤ)) * z.re -
             (((a.2 * u2 % q2 : ℕ) : ℤ) - ((a.2 * u2 : ℕ) : ℤ)) * z.im) * (q1 : ℤ) +
            (q2 : ℤ) * (L1 * (u1 : ℤ) -
              (((a.1 * u1 % q1 : ℕ) : ℤ) * z.re + ((a.2 * u1 % q1 : ℕ) : ℤ) * z.im)) := by
          dsimp [L1, L2]; push_cast; ring
        rw [hrew]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr hmod1) _)
          (dvd_mul_of_dvd_left hmod2 _)) _) (dvd_mul_right _ _)
      have hd12 : ((q1 * q2 : ℕ) : ℤ) ∣ L1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - L2 := by
        push_cast
        have hcopZ : IsCoprime (q1 : ℤ) (q2 : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
        exact hcopZ.mul_dvd hd1 hd2
      have hfin : L1 - L2 = (L1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - L2) -
          (L1 * ((u1 * q2 + u2 * q1 : ℕ) : ℤ) - L1) := by ring
      rw [hfin]; exact dvd_sub hd12 hstep
    rw [hpow, he1]; ring

/-! ### Section 4: Vanishing on higher prime powers (`k ≥ 2`) and non-squarefree moduli -/

lemma localGaussSum_prime_pow_eq_zero {p k a1 a2 : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k)
    (hg : Nat.gcd (Nat.gcd a1 a2) (p ^ k) = 1) :
    localGaussSum (p ^ k) a1 a2 = 0 := by
  set m := p ^ (k - 1)
  have hm_pos : 0 < m := pow_pos hp.pos _
  have hpk_eq : p ^ k = m * p := by
    dsimp [m]; rw [← pow_succ]; congr 1; omega
  have hp_dvd_m : p ∣ m := dvd_pow_self p (by omega)
  have hp_not_both : ¬ ((p : ℤ) ∣ (a1 : ℤ) ∧ (p : ℤ) ∣ (a2 : ℤ)) := by
    rintro ⟨h1, h2⟩
    have h1' : p ∣ a1 := Int.natCast_dvd_natCast.mp h1
    have h2' : p ∣ a2 := Int.natCast_dvd_natCast.mp h2
    have h3 : p ∣ p ^ k := dvd_pow_self p (by omega)
    have h4 : p ∣ Nat.gcd (Nat.gcd a1 a2) (p ^ k) := Nat.dvd_gcd (Nat.dvd_gcd h1' h2') h3
    rw [hg] at h4
    exact hp.not_dvd_one h4
  have hcop_lift : ∀ x1 x2 y1 y2 : ℕ,
      IsCoprime (⟨((x1 + m * y1 : ℕ) : ℤ), ((x2 + m * y2 : ℕ) : ℤ)⟩ : ZS3) ((p ^ k : ℕ) : ZS3) ↔
        IsCoprime (⟨(x1 : ℤ), (x2 : ℤ)⟩ : ZS3) (p : ZS3) := by
    intro x1 x2 y1 y2
    rw [Nat.cast_pow, IsCoprime.pow_right_iff (by omega : 0 < k)]
    apply isCoprime_iff_of_sub_dvd
    rw [zs3_natCast_dvd_iff]
    rcases hp_dvd_m with ⟨t, ht⟩
    constructor
    · refine ⟨(t * y1 : ℕ), ?_⟩
      change ((x1 + m * y1 : ℕ) : ℤ) - (x1 : ℤ) = (p : ℤ) * ((t * y1 : ℕ) : ℤ)
      push_cast [ht]; ring
    · refine ⟨(t * y2 : ℕ), ?_⟩
      change ((x2 + m * y2 : ℕ) : ℤ) - (x2 : ℤ) = (p : ℤ) * ((t * y2 : ℕ) : ℤ)
      push_cast [ht]; ring
  -- Reindex the filtered sum as a product over x ∈ filtered(range m × range m) and y ∈ range p × range p
  unfold localGaussSum
  let Sx := ((Finset.range m) ×ˢ (Finset.range m)).filter
    (fun x => IsCoprime (⟨(x.1 : ℤ), (x.2 : ℤ)⟩ : ZS3) (p : ZS3))
  let Sy := (Finset.range p) ×ˢ (Finset.range p)
  have hrew :
      (∑ r ∈ ((Finset.range (p ^ k)) ×ˢ (Finset.range (p ^ k))).filter
          (fun r => IsCoprime (⟨(r.1 : ℤ), (r.2 : ℤ)⟩ : ZS3) ((p ^ k : ℕ) : ZS3)),
          e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))) =
      ∑ x ∈ Sx, ∑ y ∈ Sy,
        e1 (((a1 * (x.1 + m * y.1) + a2 * (x.2 + m * y.2) : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun r _ => ((r.1 % m, r.2 % m), (r.1 / m, r.2 / m))) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hr
      simp only [Finset.mem_product, Sx, Sy, Finset.mem_filter, Finset.mem_range]
      have h1 : r.1 % m + m * (r.1 / m) = r.1 := by rw [add_comm]; exact Nat.div_add_mod r.1 m
      have h2 : r.2 % m + m * (r.2 / m) = r.2 := by rw [add_comm]; exact Nat.div_add_mod r.2 m
      have hcop' : IsCoprime (⟨((r.1 % m : ℕ) : ℤ), ((r.2 % m : ℕ) : ℤ)⟩ : ZS3) (p : ZS3) :=
        (hcop_lift (r.1 % m) (r.2 % m) (r.1 / m) (r.2 / m)).mp (by simpa [h1, h2] using hr.2)
      exact ⟨⟨⟨Nat.mod_lt _ hm_pos, Nat.mod_lt _ hm_pos⟩, hcop'⟩,
        ⟨Nat.div_lt_of_lt_mul (hpk_eq ▸ hr.1.1), Nat.div_lt_of_lt_mul (hpk_eq ▸ hr.1.2)⟩⟩
    · intro r1 _ r2 _ heq
      simp only [Prod.mk.injEq] at heq
      ext
      · rw [← Nat.div_add_mod r1.1 m, ← Nat.div_add_mod r2.1 m, heq.1.1, heq.2.1]
      · rw [← Nat.div_add_mod r1.2 m, ← Nat.div_add_mod r2.2 m, heq.1.2, heq.2.2]
    · intro xy hxy
      simp only [Finset.mem_product, Sx, Sy, Finset.mem_filter, Finset.mem_range] at hxy
      refine ⟨(xy.1.1 + m * xy.2.1, xy.1.2 + m * xy.2.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨?_, ?_⟩, (hcop_lift xy.1.1 xy.1.2 xy.2.1 xy.2.2).mpr hxy.1.2⟩
        · rw [hpk_eq]; nlinarith [hxy.1.1.1, hxy.2.1]
        · rw [hpk_eq]; nlinarith [hxy.1.1.2, hxy.2.2]
      · have hmod1 : (xy.1.1 + m * xy.2.1) % m = xy.1.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxy.1.1.1]
        have hmod2 : (xy.1.2 + m * xy.2.2) % m = xy.1.2 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxy.1.1.2]
        have hdiv1 : (xy.1.1 + m * xy.2.1) / m = xy.2.1 := by
          rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hxy.1.1.1, zero_add]
        have hdiv2 : (xy.1.2 + m * xy.2.2) / m = xy.2.2 := by
          rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hxy.1.1.2, zero_add]
        exact Prod.ext (Prod.ext hmod1 hmod2) (Prod.ext hdiv1 hdiv2)
    · intro r _
      have h1 : r.1 % m + m * (r.1 / m) = r.1 := by rw [add_comm]; exact Nat.div_add_mod r.1 m
      have h2 : r.2 % m + m * (r.2 / m) = r.2 := by rw [add_comm]; exact Nat.div_add_mod r.2 m
      simp only [h1, h2]
  rw [hrew]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hsplit : ∀ y : ℕ × ℕ,
      e1 (((a1 * (x.1 + m * y.1) + a2 * (x.2 + m * y.2) : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ)) =
      e1 (((a1 * x.1 + a2 * x.2 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ)) *
        (e1 (((((a1 : ℤ) * (y.1 : ℤ) : ℤ)) : ℝ) / (p : ℝ)) *
         e1 (((((a2 : ℤ) * (y.2 : ℤ) : ℤ)) : ℝ) / (p : ℝ))) := by
    intro y
    rw [← e1_add, ← e1_add]
    congr 1
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [hpk_eq]
    push_cast
    field_simp [hmR, hpR]
    ring
  simp_rw [hsplit, ← Finset.mul_sum]
  have hprod :
      (∑ y ∈ Sy,
        e1 (((((a1 : ℤ) * (y.1 : ℤ) : ℤ)) : ℝ) / (p : ℝ)) *
        e1 (((((a2 : ℤ) * (y.2 : ℤ) : ℤ)) : ℝ) / (p : ℝ))) =
      (∑ y1 ∈ Finset.range p, e1 (((((a1 : ℤ) * (y1 : ℤ) : ℤ)) : ℝ) / (p : ℝ))) *
      (∑ y2 ∈ Finset.range p, e1 (((((a2 : ℤ) * (y2 : ℤ) : ℤ)) : ℝ) / (p : ℝ))) := by
    dsimp [Sy]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hprod, sum_e1_range p hp.pos (a1 : ℤ), sum_e1_range p hp.pos (a2 : ℤ)]
  split_ifs with h1 h2
  · exact absurd ⟨h1, h2⟩ hp_not_both
  · simp
  · simp
  · simp

lemma singularTerm_prime_pow_eq_zero {p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k) (z : ZS3) :
    singularTerm (p ^ k) z = 0 := by
  unfold singularTerm
  refine Finset.sum_eq_zero fun a ha => ?_
  have hg : Nat.gcd (Nat.gcd a.1 a.2) (p ^ k) = 1 := (Finset.mem_filter.mp ha).2
  rw [localGaussSum_prime_pow_eq_zero hp hk hg]
  simp

lemma singularTerm_eq_zero_of_not_squarefree {q : ℕ} (hq : 1 ≤ q) (hns : ¬ Squarefree q) (z : ZS3) :
    singularTerm q z = 0 := by
  have hq0 : q ≠ 0 := by omega
  have hex : ∃ p : ℕ, Nat.Prime p ∧ p * p ∣ q := by
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push_neg at hns
    rcases hns with ⟨p, hp, hd⟩
    exact ⟨p, hp, hd⟩
  rcases hex with ⟨p, hp, hp2⟩
  set k := q.factorization p
  have hk2 : 2 ≤ k := by
    have h1 : (p * p).factorization p ≤ q.factorization p :=
      (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero hp.ne_zero) hq0).mpr hp2 p
    have h2 : (p * p).factorization p = 2 := by
      rw [← sq, hp.factorization_pow]; simp
    omega
  set m := q / p ^ k
  have hpk_dvd : p ^ k ∣ q := Nat.ordProj_dvd q p
  have hq_eq : q = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hq_eq
    exact hq0 hq_eq
  have hcop : Nat.Coprime (p ^ k) m := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd]
    intro hpm
    have hsucc : p ^ (k + 1) ∣ q := by
      rw [hq_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ k) hpm
    have hle : k + 1 ≤ q.factorization p := by
      have := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hq0).mpr hsucc p
      rwa [hp.factorization_pow, Finsupp.single_eq_same] at this
    omega
  rw [hq_eq, singularTerm_mul hcop (Nat.one_le_pow _ _ hp.pos) hm_pos z,
    singularTerm_prime_pow_eq_zero hp hk2 z, zero_mul]

end ZS3Mitsui
