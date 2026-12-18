import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.NumberTheory.Ostrowski
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Topology.Algebra.Valued.NormedValued
import Conjectures.QuantumProblems.SicAllDimensions.P015
import Conjectures.QuantumProblems.SicAllDimensions.P032
import Conjectures.QuantumProblems.SicAllDimensions.P034
import Conjectures.QuantumProblems.SicAllDimensions.P043
import Conjectures.QuantumProblems.SicAllDimensions.P044
import Conjectures.QuantumProblems.SicAllDimensions.P046
import Conjectures.QuantumProblems.SicAllDimensions.P048

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
open scoped NNReal
namespace SIC
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {L : Type*} [Field L]
namespace FiniteQuantumDilog
variable {M : MetricGroup G L} (E : FiniteQuantumDilog M)
private theorem fourier_ratio_product {x : G} (hx : x ≠ 0) (y : G) :
    M.fourier (fun t => E (x + t) / E t) y + E x =
      M.gaussian (x + y) * E (-x - y) * E x * E y := by
  have hsum : (∑ t : G, E (x + t) / E t * M.bichar t (-y)) =
      (∑ t : G, E t * M.gaussian t * E (x - t) * M.bichar t y) -
        M.sqrtCard * E x := by
    calc
      _ = ∑ t : G, (E (x + t) * M.gaussian t * E (-t) * M.bichar t (-y) -
          M.sqrtCard * (if t = 0 then 1 else 0) * E (x + t) * M.bichar t (-y)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [div_eq_mul_inv, E.inv_eq t]
        ring
      _ = (∑ t : G, E (x + t) * M.gaussian t * E (-t) * M.bichar t (-y)) -
          M.sqrtCard * E x := by
        rw [Finset.sum_sub_distrib]
        congr 1
        simp
      _ = _ := by
        congr 1
        apply Fintype.sum_equiv (Equiv.neg G)
        intro t
        simp only [Equiv.neg_apply, M.gaussian_neg, sub_neg_eq_add,
          M.bichar_neg_left, M.bichar_neg_right]
        ring
  have hp := E.product x y
  simp only [ite_eq_right hx, zero_mul, mul_zero, sub_zero] at hp
  simp only [MetricGroup.fourier, hsum]
  calc
    M.sqrtCard⁻¹ * ((∑ t, E t * M.gaussian t * E (x - t) * M.bichar t y) -
        M.sqrtCard * E x) + E x =
      M.sqrtCard⁻¹ * (∑ t, E t * M.gaussian t * E (x - t) * M.bichar t y) := by
        field_simp [M.sqrtCard_ne_zero]
        ring
    _ = _ := hp
theorem fourier_translationRatio {x : G} (hx : x ≠ 0) (y : G) :
    M.fourier (fun t => E (x + t) / E t) y =
      E x * ((E (x + y) / E y)⁻¹ - 1) +
        M.sqrtCard * (M.gaussian x)⁻¹ * (if y + x = 0 then 1 else 0) := by
  have hprod := E.fourier_ratio_product hx y
  have hi := E.inv_eq (x + y)
  have hdelta : M.sqrtCard * (if x + y = 0 then 1 else 0) * E x * E y =
      M.sqrtCard * (M.gaussian x)⁻¹ * (if y + x = 0 then 1 else 0) := by
    by_cases hxy : x + y = 0
    · have hy : y = -x := eq_neg_of_add_eq_zero_right hxy
      subst y
      simp only [add_neg_cancel, neg_add_cancel, ite_true, mul_one]
      rw [show M.sqrtCard * E x * E (-x) = M.sqrtCard * (E x * E (-x)) by ring,
        E.mul_neg_of_ne_zero hx]
    · have hyx : y + x ≠ 0 := by simpa [add_comm] using hxy
      simp [hxy, hyx]
  calc
    _ = M.gaussian (x + y) * E (-x - y) * E x * E y - E x := by
      rw [← hprod]
      ring
    _ = E x * ((E (x + y) / E y)⁻¹ - 1) +
          M.sqrtCard * (M.gaussian x)⁻¹ * (if y + x = 0 then 1 else 0) := by
      rw [eq_sub_iff_add_eq] at hi
      rw [show -x - y = -(x + y) by abel, ← hi, ← hdelta]
      field_simp [E.ne_zero y, E.ne_zero (x + y)]
      ring
theorem fourier_div_translationRatio {x : G} (hx : x ≠ 0) (y : G) :
    M.fourier (fun t => E x / (E (x + t) / E t)) y =
      E (x + -y) / E (-y) + E x * M.sqrtCard * (if y = 0 then 1 else 0) -
        (M.gaussian x)⁻¹ * M.bichar x y := by
  let R : G → L := fun t => E (x + t) / E t
  have hpoint (t : G) : E x / R t = M.fourier R t + E x -
      M.sqrtCard * (M.gaussian x)⁻¹ * (if t + x = 0 then 1 else 0) := by
    have h := E.fourier_translationRatio hx t
    dsimp [R]
    rw [div_eq_mul_inv]
    linear_combination -h
  have heq : (fun t => E x / R t) =
      (fun t => (M.fourier R t + E x) -
        M.sqrtCard * (M.gaussian x)⁻¹ * (if t + x = 0 then 1 else 0)) := by
    funext t
    exact hpoint t
  change M.fourier (fun t => E x / R t) y = _
  rw [heq, M.fourier_sub, M.fourier_add, M.fourier_fourier,
    M.fourier_constant, M.fourier_const_mul, M.fourier_delta]
  dsimp [R]
  field_simp [M.sqrtCard_ne_zero]
variable (v : Valuation L ℝ≥0) {p : ℕ} [Fact p.Prime]
omit [Fintype G] [DecidableEq G] in
private theorem adjacent_of_majority (U S : Finset G) (h : G) (hSU : S ⊆ U)
    (hstable : ∀ u ∈ U, u + h ∈ U) (hcard : U.card < 2 * S.card) :
    ∃ u ∈ S, u + h ∈ S := by
  classical
  let T := S.image (· + h)
  have hTU : T ⊆ U := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    exact hstable a (hSU ha)
  have hTS : T.card = S.card :=
    Finset.card_image_of_injective S (fun _ _ hab => add_right_cancel hab)
  have hint : (S ∩ T).Nonempty :=
    Finset.inter_nonempty_of_card_lt_card_add_card hSU hTU (by omega)
  obtain ⟨u, hu⟩ := hint
  obtain ⟨huS, huT⟩ := Finset.mem_inter.mp hu
  obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp huT
  exact ⟨a, haS, huS⟩
private theorem scaled_ratio_integral {x : G} (hx : x ≠ 0) (z : L)
    (hA : ∀ t, v (z * (E (x + t) / E t)) ≤ 1)
    (hB : ∀ t, v (z * E x / (E (x + t) / E t)) ≤ 1)
    (hzE : v (z * E x) ≤ 1) (hz : v z ≤ 1) :
    M.IsFourierIntegral v (fun t => z * (E (x + t) / E t)) := by
  refine ⟨hA, fun y => ?_⟩
  have hδ : v (if y + x = 0 then (1 : L) else 0) ≤ 1 := by
    split_ifs <;> simp
  have herror : v (z * M.sqrtCard * (M.gaussian x)⁻¹ *
      (if y + x = 0 then (1 : L) else 0)) ≤ 1 := by
    calc
      _ = v z * v M.sqrtCard * 1 * v (if y + x = 0 then (1 : L) else 0) := by
        simp only [map_mul, map_inv₀, M.valuation_gaussian v x, inv_one]
      _ ≤ 1 * 1 * 1 * 1 := by
        gcongr
        · exact M.valuation_sqrtCard_le_one v
      _ = 1 := by norm_num
  rw [M.fourier_const_mul, E.fourier_translationRatio hx y]
  have hform : z * (E x * ((E (x + y) / E y)⁻¹ - 1) +
      M.sqrtCard * (M.gaussian x)⁻¹ * (if y + x = 0 then 1 else 0)) =
      z * E x / (E (x + y) / E y) - z * E x +
        z * M.sqrtCard * (M.gaussian x)⁻¹ * (if y + x = 0 then 1 else 0) := by
    rw [div_eq_mul_inv]
    ring
  rw [hform]
  exact v.map_add_le (v.map_sub_le (hB y) hzE) herror
private theorem scaled_div_ratio_integral {x : G} (hx : x ≠ 0) (z : L)
    (hA : ∀ t, v (z * (E (x + t) / E t)) ≤ 1)
    (hB : ∀ t, v (z * E x / (E (x + t) / E t)) ≤ 1)
    (hzE : v (z * E x) ≤ 1) (hz : v z ≤ 1) :
    M.IsFourierIntegral v (fun t => z * E x / (E (x + t) / E t)) := by
  refine ⟨hB, fun y => ?_⟩
  have hδ : v (if y = 0 then (1 : L) else 0) ≤ 1 := by
    split_ifs <;> simp
  have hmiddle : v (z * E x * M.sqrtCard * (if y = 0 then (1 : L) else 0)) ≤ 1 := by
    calc
      _ = v (z * E x) * v M.sqrtCard * v (if y = 0 then (1 : L) else 0) := by
        simp only [mul_assoc, map_mul]
      _ ≤ 1 * 1 * 1 := by
        gcongr
        · exact M.valuation_sqrtCard_le_one v
      _ = 1 := by norm_num
  have hlast : v (z * (M.gaussian x)⁻¹ * M.bichar x y) ≤ 1 := by
    calc
      _ = v z * 1 * 1 := by
        simp only [map_mul, map_inv₀, M.valuation_gaussian v x,
          M.valuation_bichar v x y, inv_one]
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  rw [show (fun t => z * E x / (E (x + t) / E t)) =
      (fun t => z * (E x / (E (x + t) / E t))) from by funext t; ring,
    M.fourier_const_mul, E.fourier_div_translationRatio hx y]
  have hform : z * (E (x + -y) / E (-y) + E x * M.sqrtCard *
      (if y = 0 then 1 else 0) - (M.gaussian x)⁻¹ * M.bichar x y) =
      (z * (E (x + -y) / E (-y)) +
        z * E x * M.sqrtCard * (if y = 0 then 1 else 0)) -
        z * (M.gaussian x)⁻¹ * M.bichar x y := by ring
  rw [hform]
  exact v.map_sub_le (v.map_add_le (hA (-y)) hmiddle) hlast
private theorem adjacent_units (hvp : v (p : L) < 1)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p)
    {f : G → L} (hf : M.IsFourierIntegral v f) {h : G} (hh : p • h = 0)
    {c : G} (hc : v (f c) = 1) :
    ∃ t : G, v (f t) = 1 ∧ v (f (t + h)) = 1 := by
  let U : Finset G := Finset.univ.filter fun u => p • u = 0
  let S : Finset G := Finset.univ.filter fun u => p • u = 0 ∧ v (f (c + u)) = 1
  have hSU : S ⊆ U := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
  have hstable : ∀ u ∈ U, u + h ∈ U := by
    intro u hu
    have huu : p • u = 0 := (Finset.mem_filter.mp hu).2
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [smul_add, huu, hh, add_zero]
  have hcard : U.card < 2 * S.card := by
    rcases hf.forall_lt_one_or_lt_two_mul_card hvp hG c with hall | hlarge
    · have h := hall 0 (by simp)
      simp only [add_zero, hc] at h
      exact (lt_irrefl 1 h).elim
    · simpa only [U, S, hG] using hlarge
  obtain ⟨u, huS, huSh⟩ := adjacent_of_majority U S h hSU hstable hcard
  refine ⟨c + u, (Finset.mem_filter.mp huS).2.2, ?_⟩
  simpa only [add_assoc] using (Finset.mem_filter.mp huSh).2.2
private theorem valuation_ratio_trans (a b c : G) :
    v (E c / E a) = v (E c / E b) * v (E b / E a) := by
  have h : E c / E a = (E c / E b) * (E b / E a) := by
    field_simp [E.ne_zero a, E.ne_zero b]
  rw [h, map_mul]
private theorem valuation_ratio_reverse (a b : G) :
    v (E a / E b) = (v (E b / E a))⁻¹ := by
  have h : E a / E b = (E b / E a)⁻¹ := by
    field_simp [E.ne_zero a, E.ne_zero b]
  rw [h, map_inv₀]
private theorem valuation_two_step (h t : G) :
    v (E (h + (t + h)) / E t) =
      v (E (h + (t + h)) / E (t + h)) * v (E (h + t) / E t) := by
  rw [E.valuation_ratio_trans v t (h + t) (h + (t + h))]
  rw [add_comm h t]
theorem valuation_zero : v (E 0) = 1 := by
  have he : E 0 * (E 0 - M.sqrtCard) = 1 := by
    calc
      _ = E 0 ^ 2 - M.sqrtCard * E 0 := by ring
      _ = 1 := by rw [E.zero_sq]; ring
  have hv : v (E 0) * v (E 0 - M.sqrtCard) = 1 := by
    rw [← v.map_mul, he, map_one]
  have hs := M.valuation_sqrtCard_le_one v
  by_cases hlt : v (E 0) < 1
  · have hsub : v (E 0 - M.sqrtCard) ≤ 1 :=
      (v.map_sub _ _).trans (max_le hlt.le hs)
    have hcontra : (1 : ℝ≥0) < 1 := calc
      1 = v (E 0) * v (E 0 - M.sqrtCard) := hv.symm
      _ ≤ v (E 0) * 1 := mul_le_mul_of_nonneg_left hsub zero_le
      _ = v (E 0) := mul_one _
      _ < 1 := hlt
    exact (lt_irrefl 1 hcontra).elim
  · by_cases hgt : 1 < v (E 0)
    · have hsub : v (E 0 - M.sqrtCard) = v (E 0) :=
        v.map_sub_eq_of_lt_left (lt_of_le_of_lt hs hgt)
      rw [hsub] at hv
      have hcontra : (1 : ℝ≥0) < 1 := calc
        1 < v (E 0) * v (E 0) := one_lt_mul_of_lt_of_le hgt hgt.le
        _ = 1 := hv
      exact (lt_irrefl 1 hcontra).elim
    · exact le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
omit [Fact p.Prime] in
private theorem exists_min_ratio_lt_one {u : G} (hu : p • u = 0) (t : G)
    (hnon : v (E (u + t)) ≠ v (E t)) :
    ∃ h t₀ : G, p • h = 0 ∧ h ≠ 0 ∧
      0 < v (E (h + t₀) / E t₀) ∧ v (E (h + t₀) / E t₀) < 1 ∧
      ∀ a : G, p • a = 0 → ∀ s : G,
        v (E (h + t₀) / E t₀) ≤ v (E (a + s) / E s) := by
  classical
  let U : Finset G := Finset.univ.filter fun a => p • a = 0
  let P : Finset (G × G) := U.product Finset.univ
  have hP : P.Nonempty := ⟨(0, 0), by simp [P, U]⟩
  obtain ⟨⟨h, t₀⟩, hmem, hmin⟩ := Finset.exists_min_image P
    (fun a : G × G => v (E (a.1 + a.2) / E a.2)) hP
  have hh : p • h = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
  let q : ℝ≥0 := v (E (h + t₀) / E t₀)
  have hq_le (a : G) (ha : p • a = 0) (s : G) :
      q ≤ v (E (a + s) / E s) :=
    hmin (a, s) (by simp [P, U, ha])
  have hq_pos : 0 < q :=
    v.pos_iff.mpr (div_ne_zero (E.ne_zero (h + t₀)) (E.ne_zero t₀))
  have hq_lt : q < 1 := by
    rcases lt_trichotomy (v (E (u + t))) (v (E t)) with hless | heq | hgreater
    · have hratio : v (E (u + t) / E t) < 1 := by
        rw [map_div₀]
        exact (div_lt_one₀ (v.pos_iff.mpr (E.ne_zero t))).2 hless
      exact (hq_le u hu t).trans_lt hratio
    · exact (hnon heq).elim
    · have hnu : p • (-u) = 0 := by simp [hu]
      have hratio : v (E t / E (u + t)) < 1 := by
        rw [map_div₀]
        exact (div_lt_one₀ (v.pos_iff.mpr (E.ne_zero (u + t)))).2 hgreater
      have hq := hq_le (-u) hnu (u + t)
      have heq : -u + (u + t) = t := by abel
      rw [heq] at hq
      exact hq.trans_lt hratio
  have hne : h ≠ 0 := by
    intro heq
    subst h
    have hqone : q = 1 := by simp [q, E.ne_zero t₀]
    exact (ne_of_lt hq_lt) hqone
  exact ⟨h, t₀, hh, hne, hq_pos, hq_lt, hq_le⟩
private theorem low_ratio_impossible (hvp : v (p : L) < 1)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p)
    {h : G} (hh : p • h = 0) (q : ℝ≥0) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hq_le : ∀ a : G, p • a = 0 → ∀ s : G,
      q ≤ v (E (a + s) / E s)) (z : L) (t₀ : G)
    (hfiB : M.IsFourierIntegral v
      (fun s => z * E h / (E (h + s) / E s)))
    (hzu : v (z * E h / (E (h + t₀) / E t₀)) = 1)
    (hzeq : v (z * E h) = q) : False := by
  let R : G → L := fun s => E (h + s) / E s
  obtain ⟨s, hs, hsh⟩ := adjacent_units v hvp hG hfiB hh hzu
  have hunit_eq (s : G) (hs : v (z * E h / R s) = 1) : v (R s) = q := by
    rw [map_div₀, hzeq] at hs
    exact ((div_eq_one_iff_eq (v.pos_iff.mpr
      (div_ne_zero (E.ne_zero (h + s)) (E.ne_zero s))).ne').mp hs).symm
  have htwo : p • (2 • h) = 0 := by rw [smul_comm p 2, hh, smul_zero]
  have hbound := hq_le (2 • h) htwo s
  have harg : (2 : ℕ) • h + s = h + (s + h) := by rw [two_nsmul]; abel
  rw [harg, E.valuation_two_step v h s, hunit_eq s hs,
    hunit_eq (s + h) hsh] at hbound
  have hsmall : q * q < q := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hq_lt hq_pos
  exact (not_lt_of_ge hbound hsmall).elim
private theorem high_ratio_impossible (hvp : v (p : L) < 1)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p)
    {h : G} (hh : p • h = 0) (q a : ℝ≥0) (ha_pos : 0 < a)
    (hza_sq_lt : a⁻¹ * a⁻¹ < q)
    (hq_le : ∀ b : G, p • b = 0 → ∀ s : G,
      q ≤ v (E (b + s) / E s)) (z : L) (tmax : G)
    (hfiA : M.IsFourierIntegral v (fun s => z * (E (h + s) / E s)))
    (hzu : v (z * (E (h + tmax) / E tmax)) = 1)
    (hzval : v z = a⁻¹) : False := by
  let R : G → L := fun s => E (h + s) / E s
  obtain ⟨s, hs, hsh⟩ := adjacent_units v hvp hG hfiA hh hzu
  have hunit_eq (s : G) (hs : v (z * R s) = 1) : v (R s) = a := by
    have hmul : a⁻¹ * v (R s) = a⁻¹ * a := by
      calc
        _ = 1 := by simpa only [map_mul, hzval] using hs
        _ = a⁻¹ * a := (inv_mul_cancel₀ ha_pos.ne').symm
    exact mul_left_cancel₀ (inv_ne_zero ha_pos.ne') hmul
  have htwo : p • (-(2 • h)) = 0 := by
    rw [smul_neg, smul_comm p 2, hh, smul_zero, neg_zero]
  have hbound := hq_le (-(2 • h)) htwo (h + (s + h))
  have harg : -(2 • h) + (h + (s + h)) = s := by rw [two_nsmul]; abel
  rw [harg, E.valuation_ratio_reverse v s (h + (s + h)),
    E.valuation_two_step v h s, hunit_eq s hs,
    hunit_eq (s + h) hsh] at hbound
  have hpow : (a * a)⁻¹ = a⁻¹ * a⁻¹ := by rw [mul_inv_rev]
  rw [hpow] at hbound
  exact (not_lt_of_ge hbound hza_sq_lt).elim
omit [Fact p.Prime] in
private theorem ratio_parameter_bounds {h : G} (hne : h ≠ 0) (hh : p • h = 0)
    (q : ℝ≥0) (hq_le : ∀ a : G, p • a = 0 → ∀ s : G,
      q ≤ v (E (a + s) / E s)) :
    0 < v (E h) ∧ q ≤ v (E h) ∧ q ≤ v (E h) * v (E h) := by
  let e : ℝ≥0 := v (E h)
  have he_pos : 0 < e := v.pos_iff.mpr (E.ne_zero h)
  have hrefl : e * v (E (-h)) = 1 := by
    dsimp [e]
    rw [← v.map_mul, E.mul_neg_of_ne_zero hne, map_inv₀,
      M.valuation_gaussian v h, inv_one]
  have hnegval : v (E (-h)) = e⁻¹ := eq_inv_of_mul_eq_one_right hrefl
  have hqe : q ≤ e := by
    have hbound := hq_le h hh (-h)
    simpa only [add_neg_cancel, map_div₀, E.valuation_zero v, hnegval,
      one_div, inv_inv] using hbound
  have hqe2 : q ≤ e * e := by
    have htwo : p • (2 • h) = 0 := by rw [smul_comm p 2, hh, smul_zero]
    have hbound := hq_le (2 • h) htwo (-h)
    have harg : (2 : ℕ) • h + -h = h := by rw [two_nsmul]; abel
    rw [harg, map_div₀, hnegval] at hbound
    simpa only [e, div_inv_eq_mul] using hbound
  exact ⟨he_pos, hqe, hqe2⟩
omit [Fact p.Prime] in
private theorem exists_scaled_ratios {h : G} (hne : h ≠ 0)
    (t₀ : G) (q e : ℝ≥0) (hq : q = v (E (h + t₀) / E t₀))
    (he : e = v (E h)) (he_pos : 0 < e)
    (hqe : q ≤ e) (hq_lt : q < 1)
    (hq_le : ∀ s : G, q ≤ v (E (h + s) / E s)) :
    ∃ (tmax : G) (a : ℝ≥0) (z : L),
      a = v (E (h + tmax) / E tmax) ∧ 0 < a ∧
      (∀ s : G, v (E (h + s) / E s) ≤ a) ∧
      z = (if q / e ≤ a⁻¹ then (E (h + t₀) / E t₀) / E h
        else (E (h + tmax) / E tmax)⁻¹) ∧
      v z = (if q / e ≤ a⁻¹ then q / e else a⁻¹) ∧
      M.IsFourierIntegral v (fun s => z * (E (h + s) / E s)) ∧
      M.IsFourierIntegral v (fun s => z * E h / (E (h + s) / E s)) := by
  classical
  let R : G → L := fun s => E (h + s) / E s
  obtain ⟨tmax, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun s : G => v (R s)) Finset.univ_nonempty
  let a : ℝ≥0 := v (R tmax)
  have ha_pos : 0 < a := v.pos_iff.mpr
    (div_ne_zero (E.ne_zero (h + tmax)) (E.ne_zero tmax))
  have ha_bound (s : G) : v (R s) ≤ a := hmax s (Finset.mem_univ s)
  let z : L := if q / e ≤ a⁻¹ then R t₀ / E h else (R tmax)⁻¹
  have hzval : v z = if q / e ≤ a⁻¹ then q / e else a⁻¹ := by
    dsimp [z]
    split_ifs with hc
    · rw [map_div₀, ← he, ← hq]
    · simp only [map_inv₀, a, R]
  have hz_bounds : v z ≤ q / e ∧ v z ≤ a⁻¹ := by
    by_cases hc : q / e ≤ a⁻¹
    · rw [hzval, ite_eq_left hc]
      exact ⟨le_rfl, hc⟩
    · rw [hzval, ite_eq_right hc]
      exact ⟨le_of_lt (lt_of_not_ge hc), le_rfl⟩
  have hz_le : v z ≤ 1 := hz_bounds.1.trans ((div_le_one₀ he_pos).2 hqe)
  have hzE_le_q : v (z * E h) ≤ q := by
    rw [map_mul, ← he]
    calc
      v z * e ≤ (q / e) * e :=
        mul_le_mul_of_nonneg_right hz_bounds.1 zero_le
      _ = q := div_mul_cancel₀ q he_pos.ne'
  have hA (s : G) : v (z * R s) ≤ 1 := by
    rw [map_mul]
    calc
      v z * v (R s) ≤ a⁻¹ * a := mul_le_mul' hz_bounds.2 (ha_bound s)
      _ = 1 := inv_mul_cancel₀ ha_pos.ne'
  have hB (s : G) : v (z * E h / R s) ≤ 1 := by
    rw [map_div₀]
    apply (div_le_one₀ (v.pos_iff.mpr
      (div_ne_zero (E.ne_zero (h + s)) (E.ne_zero s)))).2
    exact hzE_le_q.trans (hq_le s)
  have hfiA : M.IsFourierIntegral v (fun s => z * R s) :=
    E.scaled_ratio_integral v hne z hA hB (hzE_le_q.trans hq_lt.le) hz_le
  have hfiB : M.IsFourierIntegral v (fun s => z * E h / R s) :=
    E.scaled_div_ratio_integral v hne z hA hB (hzE_le_q.trans hq_lt.le) hz_le
  exact ⟨tmax, a, z, rfl, ha_pos, ha_bound, rfl, hzval, hfiA, hfiB⟩
theorem valuation_add_of_nsmul_eq_zero (hvp : v (p : L) < 1)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p)
    {u : G} (hu : p • u = 0) (t : G) : v (E (u + t)) = v (E t) := by
  classical
  by_contra hnon
  obtain ⟨h, t₀, hh, hne, hq_pos', hq_lt', hq_le'⟩ :=
    E.exists_min_ratio_lt_one v hu t hnon
  let q : ℝ≥0 := v (E (h + t₀) / E t₀)
  have hq_pos : 0 < q := hq_pos'
  have hq_lt : q < 1 := hq_lt'
  have hq_le (a : G) (ha : p • a = 0) (s : G) :
      q ≤ v (E (a + s) / E s) := hq_le' a ha s
  let e : ℝ≥0 := v (E h)
  obtain ⟨he_pos, hqe, hqe2⟩ := E.ratio_parameter_bounds v hne hh q hq_le
  let R : G → L := fun s => E (h + s) / E s
  obtain ⟨tmax, a, z, ha_def, ha_pos, ha_bound, hz_def, hzval, hfiA, hfiB⟩ :=
    E.exists_scaled_ratios v hne t₀ q e rfl rfl he_pos hqe hq_lt (hq_le h hh)
  by_cases hc : q / e ≤ a⁻¹
  · have hzu : v (z * E h / R t₀) = 1 := by
      have heq : z * E h / R t₀ = 1 := by
        simp only [hz_def, ite_eq_left hc, R]
        field_simp [E.ne_zero h, E.ne_zero (h + t₀), E.ne_zero t₀]
      rw [heq, map_one]
    have hzeq : v (z * E h) = q := by
      have heq : z * E h = R t₀ := by
        simp only [hz_def, ite_eq_left hc, R]
        field_simp [E.ne_zero h]
      rw [heq]
    exact E.low_ratio_impossible v hvp hG hh q hq_pos hq_lt hq_le z t₀ hfiB hzu hzeq
  · have hzu : v (z * R tmax) = 1 := by
      have heq : z * R tmax = 1 := by
        simp only [hz_def, ite_eq_right hc, R]
        exact inv_mul_cancel₀ (div_ne_zero (E.ne_zero (h + tmax)) (E.ne_zero tmax))
      rw [heq, map_one]
    have hzval' : v z = a⁻¹ := by rw [hzval, ite_eq_right hc]
    have hza_lt : a⁻¹ < q / e := lt_of_not_ge hc
    have hza_le_e : q / e ≤ e := (div_le_iff₀ he_pos).2 hqe2
    have hza_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
    have hza_sq_lt : a⁻¹ * a⁻¹ < q :=
      (mul_lt_mul_of_pos_left (hza_lt.trans_le hza_le_e) hza_pos).trans
        ((lt_div_iff₀ he_pos).mp hza_lt)
    exact E.high_ratio_impossible v hvp hG hh q a ha_pos hza_sq_lt hq_le
      z tmax hfiA hzu hzval'
omit [Fact p.Prime] in
theorem translationRatio_fourierIntegral
    {h : G} (hzero : h ≠ 0) (hunit : ∀ s, v (E (h + s) / E s) = 1) :
    M.IsFourierIntegral v (fun s => E (h + s) / E s) ∧
      M.IsFourierIntegral v (fun s => (E (h + s) / E s)⁻¹) := by
  let R : G → L := fun s => E (h + s) / E s
  have hEunit : v (E h) = 1 := by
    simpa only [add_zero, map_div₀, E.valuation_zero v, div_one] using hunit 0
  have hunit (s : G) : v (R s) = 1 := hunit s
  have hA (s : G) : v ((1 : L) * R s) ≤ 1 := by
    rw [one_mul, hunit s]
  have hB (s : G) : v ((1 : L) * E h / R s) ≤ 1 := by
    simp only [one_mul]
    rw [map_div₀, hEunit, hunit s]
    norm_num
  have hfiR : M.IsFourierIntegral v R := by
    simpa only [one_mul] using
      (E.scaled_ratio_integral v hzero (1 : L) hA hB (by simp [hEunit]) (by simp))
  have hA' (s : G) : v ((E h)⁻¹ * R s) ≤ 1 := by
    rw [map_mul, map_inv₀, hEunit, hunit s]
    norm_num
  have hB' (s : G) : v ((E h)⁻¹ * E h / R s) ≤ 1 := by
    rw [inv_mul_cancel₀ (E.ne_zero h), one_div, map_inv₀, hunit s]
    norm_num
  have hzE' : v ((E h)⁻¹ * E h) ≤ 1 := by simp [E.ne_zero h]
  have hz' : v ((E h)⁻¹) ≤ 1 := by rw [map_inv₀, hEunit]; norm_num
  have hfiInv : M.IsFourierIntegral v (fun s => (R s)⁻¹) := by
    have hf := E.scaled_div_ratio_integral v hzero (E h)⁻¹ hA' hB' hzE' hz'
    have heq : (fun s => (E h)⁻¹ * E h / R s) = (fun s => (R s)⁻¹) := by
      funext s
      rw [inv_mul_cancel₀ (E.ne_zero h), one_div]
    rw [heq] at hf
    exact hf
  exact ⟨hfiR, hfiInv⟩
private theorem translation_ratio_residue (hvp : v (p : L) < 1)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p)
    (hconst : ∀ (a : G), p • a = 0 → ∀ s, v (E (a + s)) = v (E s))
    {h : G} (hh : p • h = 0) (t : G) :
    v (E (h + t) / E t - 1) < 1 := by
  by_cases hzero : h = 0
  · subst h
    simp [E.ne_zero t]
  let R : G → L := fun s => E (h + s) / E s
  have hunit (s : G) : v (R s) = 1 := by
    dsimp [R]
    rw [map_div₀, hconst h hh s, div_self (v.pos_iff.mpr (E.ne_zero s)).ne']
  obtain ⟨hfiR, hfiInv⟩ :=
    E.translationRatio_fourierIntegral v hzero hunit
  have hcong (j : ℕ) : v (R (t + j • h) - R t) < 1 := by
    have hj : p • (j • h) = 0 := by rw [smul_comm p j, hh, smul_zero]
    exact hfiR.valuation_sub_lt_one hvp hG hunit hfiInv t hj
  let F : ℕ → L := fun j => E (t + j • h)
  have hFne (j : ℕ) : F j ≠ 0 := E.ne_zero _
  have hterm (j : ℕ) : R (t + j • h) = F (j + 1) / F j := by
    dsimp [R, F]
    congr 1
    rw [succ_nsmul]
    abel_nf
  have hprod : (∏ j ∈ Finset.range p, R (t + j • h)) = 1 := by
    calc
      _ = ∏ j ∈ Finset.range p, F (j + 1) / F j := by
        apply Finset.prod_congr rfl
        intro j _
        exact hterm j
      _ = F p / F 0 := by
        let U : ℕ → Lˣ := fun j => Units.mk0 (F j) (hFne j)
        have h := congrArg (Units.coeHom L) (Finset.prod_range_div U p)
        simpa only [map_prod, Units.coeHom_apply, Units.val_div_eq_div_val,
          Units.val_mk0, U] using h
      _ = 1 := by simp [F, hh, E.ne_zero t]
  have hxp : v ((R t) ^ p - 1) < 1 := by
    rw [← hprod]
    simpa only [Finset.prod_const, Finset.card_range] using
      (valuation_prod_sub_prod_lt_one v (Finset.range p) (fun _ => R t)
        (fun j => R (t + j • h))
        (by intro j hj; exact (hunit t).le)
        (by intro j hj; exact (hunit _).le)
        (by intro j hj; simpa only [v.map_sub_swap] using hcong j))
  exact valuation_sub_one_lt_one_of_pow v hvp (hunit t).le hxp
theorem translationRatio_unit (hvp : v (p : L) < 1)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p) {h : G} (hh : p • h = 0)
    (t : G) : v (E (h + t) / E t) = 1 ∧ v (E (h + t) / E t - 1) < 1 := by
  have hconst (u : G) (hu : p • u = 0) (s : G) : v (E (u + s)) = v (E s) :=
    E.valuation_add_of_nsmul_eq_zero v hvp hG hu s
  constructor
  · rw [map_div₀, hconst h hh t, div_self (v.pos_iff.mpr (E.ne_zero t)).ne']
  · exact E.translation_ratio_residue v hvp hG hconst hh t
end FiniteQuantumDilog
end SIC
end

section
noncomputable section
open scoped MatrixGroups NNReal
open Finset
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
namespace PseudolatticeBasis.IsPeriod
variable (v : Valuation ℂ ℝ≥0) (h : B.IsPeriod ε)
def logValuation (g : finiteDilogGroup h.matrix) : ℝ :=
  Real.log (v (finiteDilogE h.matrix B.beta g))
theorem logValuation_residueHom (x : B.torsionLattice ε) :
    h.logValuation v (h.residueHom x) = Real.log (v (pseudolatticeDilog h x)) := by
  rw [pseudolatticeDilog_eq_finiteDilogE h x.property]
  rfl
variable {v h}
theorem valuation_etaMultiplier (v : Valuation ℂ ℝ≥0) {M : SL(2, ℤ)}
    (htr : 0 < M 0 0 + M 1 1) : v (etaMultiplier M) = 1 := by
  apply valuation_eq_one_of_pow_eq_one v (n := 2 * (etaMultiplierExponent M).den)
    (Nat.mul_ne_zero (by decide) (Rat.den_nz (etaMultiplierExponent M)))
  rw [pow_mul, etaMultiplier_sq_of_trace_pos htr, etaMultiplierSq_pow_den]
private theorem sum_transversal_eq_sum_ker {B' : PseudolatticeBasis F} (h' : B'.IsPeriod ε)
    (hle : B.submodule ≤ B'.submodule) (hJ : ∀ y ∈ B'.submodule, (ε - 1) * y ∈ B.submodule)
    {T : Finset K} (hT : IsQuotientTransversal B.submodule B'.submodule T)
    [NeZero (finiteDilogOrder h.matrix)]
    (g : finiteDilogGroup h.matrix) (f : finiteDilogGroup h.matrix → ℝ) :
    (∑ t : T, f (g + h.residueHom
      ⟨t.1, hJ t.1 (hT.mem t.1 t.2)⟩)) =
      ∑ k ∈ univ.filter (fun k => h.inclusionHom h' hle k = 0), f (g + k) := by
  classical
  refine Finset.sum_bij (fun t _ => h.residueHom
    ⟨t.1, hJ t.1 (hT.mem t.1 t.2)⟩) ?_ ?_ ?_ ?_
  · intro t _
    simp only [mem_filter, mem_univ, true_and]
    rw [h.inclusionHom_residueHom]
    exact (h'.residueHom_eq_zero_iff _).2 (hT.mem t.1 t.2)
  · intro t₁ _ t₂ _ heq
    apply Subtype.ext
    apply hT.eq_of_sub_mem t₁.1 t₁.2 t₂.1 t₂.2
    apply (h.residue_eq_iff (hJ t₁.1 (hT.mem t₁.1 t₁.2))
      (hJ t₂.1 (hT.mem t₂.1 t₂.2))).1
    simpa only [h.coe_residueHom] using congrArg Subtype.val heq
  · intro k hk
    obtain ⟨y, rfl⟩ := h.residueHom_surjective k
    have hyJ : (y : K) ∈ B'.submodule := by
      have hy0 : h'.residueHom (Submodule.inclusion (torsionLattice_mono hle) y) = 0 := by
        simpa only [h.inclusionHom_residueHom] using (mem_filter.mp hk).2
      exact (h'.residueHom_eq_zero_iff _).1 hy0
    obtain ⟨t, ht, hyt⟩ := hT.exists_mem y hyJ
    refine ⟨⟨t, ht⟩, mem_univ _, ?_⟩
    apply Subtype.ext
    change h.residue t = h.residue y
    exact ((h.residue_eq_iff (hJ t (hT.mem t ht)) y.property).2
      (by simpa only [neg_sub] using B.submodule.neg_mem hyt))
  · intro t _
    rfl
theorem logValuation_inclusionHom {B' : PseudolatticeBasis F} (h' : B'.IsPeriod ε)
    (hle : B.submodule ≤ B'.submodule) (hJ : ∀ y ∈ B'.submodule, (ε - 1) * y ∈ B.submodule)
    [NeZero (finiteDilogOrder h.matrix)] (g : finiteDilogGroup h.matrix) :
    h'.logValuation v (h.inclusionHom h' hle g) =
      ∑ k ∈ univ.filter (fun k => h.inclusionHom h' hle k = 0), h.logValuation v (g + k) := by
  classical
  obtain ⟨x, rfl⟩ := h.residueHom_surjective g
  obtain ⟨T, hT⟩ := exists_isQuotientTransversal hle
  have hxT (t : K) (ht : t ∈ T) : (ε - 1) * ((x : K) + t) ∈ B.submodule := by
    have hx : (ε - 1) * (x : K) ∈ B.submodule := x.property
    simpa only [mul_add] using B.submodule.add_mem hx (hJ t (hT.mem t ht))
  have hv : v (pseudolatticeDilog h' x) =
      ∏ t ∈ T, v (pseudolatticeDilog h ((x : K) + t)) := by
    have hd := congrArg v (pseudolatticeDilog_distribution h hle hJ hT x.property)
    simpa only [map_mul, map_div₀, map_pow, map_prod,
      valuation_etaMultiplier v h.isAttractiveFixedPoint.trace_pos,
      valuation_etaMultiplier v h'.isAttractiveFixedPoint.trace_pos,
      one_pow, div_self, one_div, inv_one, one_mul] using hd
  have hlog : Real.log (v (pseudolatticeDilog h' x)) =
      ∑ t ∈ T, Real.log (v (pseudolatticeDilog h ((x : K) + t))) := by
    rw [hv, NNReal.coe_prod, Real.log_prod]
    intro t ht
    exact_mod_cast (v.pos_iff.mpr (pseudolatticeDilog_ne_zero h (hxT t ht))).ne'
  calc
    h'.logValuation v (h.inclusionHom h' hle (h.residueHom x)) =
        Real.log (v (pseudolatticeDilog h' x)) := by
      rw [h.inclusionHom_residueHom]
      exact h'.logValuation_residueHom v _
    _ = ∑ t ∈ T, Real.log (v (pseudolatticeDilog h ((x : K) + t))) := hlog
    _ = ∑ t : T, h.logValuation v
        (h.residueHom x + h.residueHom ⟨t.1, hJ t.1 (hT.mem t.1 t.2)⟩) := by
      rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro t _
      rw [← h.logValuation_residueHom v ⟨(x : K) + t.1, hxT t.1 t.2⟩]
      congr 1
      exact (h.residueHom.map_add x ⟨t.1, hJ t.1 (hT.mem t.1 t.2)⟩)
    _ = ∑ k ∈ univ.filter (fun k => h.inclusionHom h' hle k = 0),
        h.logValuation v (h.residueHom x + k) :=
      h.sum_transversal_eq_sum_ker h' hle hJ hT (h.residueHom x) (h.logValuation v)
open scoped Classical in
theorem sum_charCoeff_logValuation {B' : PseudolatticeBasis F} (h' : B'.IsPeriod ε)
    (hle : B.submodule ≤ B'.submodule) (hJ : ∀ y ∈ B'.submodule, (ε - 1) * y ∈ B.submodule)
    [NeZero (finiteDilogOrder h.matrix)] [NeZero (finiteDilogOrder h'.matrix)]
    {θ : AddChar (finiteDilogGroup h.matrix) ℂ}
    (hθ : ∀ k, h.inclusionHom h' hle k = 0 → θ k = 1) :
    ∑ χ ∈ univ.filter (fun χ : AddChar (finiteDilogGroup h'.matrix) ℂ =>
        χ.compAddMonoidHom (h.inclusionHom h' hle) = θ),
      charCoeff (fun g => (h'.logValuation v g : ℂ)) χ =
        (univ.filter fun k => h.inclusionHom h' hle k = 0).card *
          charCoeff (fun g => (h.logValuation v g : ℂ)) θ := by
  have hcard : Fintype.card (finiteDilogGroup h.matrix) =
      Fintype.card (finiteDilogGroup h'.matrix) := by
    rw [card_fixedCharacteristics h.matrix _
      (det_sub_one_eq_neg_finiteDilogOrder h.isAttractiveFixedPoint),
      card_fixedCharacteristics h'.matrix _
      (det_sub_one_eq_neg_finiteDilogOrder h'.isAttractiveFixedPoint)]
    exact h.finiteDilogOrder_eq h'
  apply sum_charCoeff_compAddMonoidHom hcard (h.inclusionHom h' hle) _ hθ
  intro g
  simpa only [Complex.ofReal_sum] using congrArg (fun r : ℝ => (r : ℂ))
    (h.logValuation_inclusionHom h' hle hJ g)
theorem logValuation_smulEquiv_of_pos {B₀ : PseudolatticeBasis F} (h₀ : B₀.IsPeriod ε) {α : K}
    (hα : α ≠ 0) (hα₁ : 0 < realEmbeddingAt K F.place α)
    (hα₂ : 0 < realEmbeddingAt K F.otherPlace α)
    (hI : ∀ y, y ∈ B.submodule ↔ ∃ z ∈ B₀.submodule, y = α * z)
    (g : finiteDilogGroup h₀.matrix) :
    h.logValuation v (h.smulEquiv h₀ hα hI g) = h₀.logValuation v g := by
  obtain ⟨x, rfl⟩ := h₀.residueHom_surjective g
  have hpos : F.IsTotallyPositive α := ⟨hα₁, hα₂⟩
  have heq : (B₀.smul α hpos).submodule = B.submodule := by
    ext y
    exact (B₀.mem_smul_submodule_iff hpos y).trans (hI y).symm
  calc
    h.logValuation v (h.smulEquiv h₀ hα hI (h₀.residueHom x)) =
        Real.log (v (pseudolatticeDilog h (α * (x : K)))) := by
      rw [h.smulEquiv_residueHom]
      exact h.logValuation_residueHom v _
    _ = Real.log (v (pseudolatticeDilog (h₀.smul α hpos) (α * (x : K)))) := by
      rw [pseudolatticeDilog_congr_basis heq (h₀.smul α hpos) h]
    _ = Real.log (v (pseudolatticeDilog h₀ x)) := by
      rw [pseudolatticeDilog_smul h₀ hpos]
    _ = h₀.logValuation v (h₀.residueHom x) :=
      (h₀.logValuation_residueHom v x).symm
private theorem logValuation_zero [NeZero (finiteDilogOrder h.matrix)] :
    h.logValuation v 0 = 0 := by
  have hv := h.finiteQuantumDilog.valuation_zero v
  rw [h.finiteQuantumDilog_apply] at hv
  simp only [logValuation, hv, NNReal.coe_one, Real.log_one]
theorem logValuation_smulEquiv_of_neg {B₀ : PseudolatticeBasis F} (h₀ : B₀.IsPeriod ε)
    {α : K} (hα : α ≠ 0) (hα₁ : 0 < realEmbeddingAt K F.place α)
    (hα₂ : realEmbeddingAt K F.otherPlace α < 0)
    (hI : ∀ y, y ∈ B.submodule ↔ ∃ z ∈ B₀.submodule, y = α * z)
    [NeZero (finiteDilogOrder h₀.matrix)] (g : finiteDilogGroup h₀.matrix) :
    h.logValuation v (h.smulEquiv h₀ hα hI g) = -h₀.logValuation v g := by
  have : NeZero (finiteDilogOrder h.matrix) := ⟨by
    rw [← h₀.finiteDilogOrder_eq h]
    exact NeZero.ne _⟩
  obtain ⟨x, rfl⟩ := h₀.residueHom_surjective g
  by_cases hx0 : (x : K) ∈ B₀.submodule
  · have hr : h₀.residueHom x = 0 := (h₀.residueHom_eq_zero_iff x).2 hx0
    simp only [hr, map_zero, h.logValuation_zero (v := v),
      h₀.logValuation_zero (v := v), neg_zero]
  · calc
      h.logValuation v (h.smulEquiv h₀ hα hI (h₀.residueHom x)) =
          Real.log (v (pseudolatticeDilog h (α * (x : K)))) := by
        rw [h.smulEquiv_residueHom]
        exact h.logValuation_residueHom v _
      _ = Real.log (v ((pseudolatticeDilog h₀ x)⁻¹)) := by
        rw [pseudolatticeDilog_smul_of_pos_of_neg_eq_inv h₀ hα₁ hα₂ hI h
          x.property hx0]
      _ = -Real.log (v (pseudolatticeDilog h₀ x)) := by
        rw [map_inv₀, NNReal.coe_inv, Real.log_inv]
      _ = -h₀.logValuation v (h₀.residueHom x) := by
        rw [h₀.logValuation_residueHom]
end PseudolatticeBasis.IsPeriod
end SIC
end
end

section
open scoped NNReal
namespace SIC
open IntermediateField
private def valuationAbsoluteValue {F : Type*} [Field F] (w : Valuation F ℝ≥0) :
    AbsoluteValue F ℝ :=
  { toFun x := w x, add_le' x y := by
      apply le_trans (b := max (w x : ℝ) (w y : ℝ))
      · exact_mod_cast w.map_add x y
      · exact max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    map_mul' x y := by simp
    nonneg' x := NNReal.coe_nonneg _
    eq_zero' x := by exact_mod_cast w.zero_iff }
private theorem valuationAbsoluteValue_nonarchimedean {F : Type*} [Field F]
    (w : Valuation F ℝ≥0) : IsNonarchimedean (valuationAbsoluteValue w) := by
  intro x y
  exact_mod_cast w.map_add x y
private def absoluteValuation {F : Type*} [Ring F] [Nontrivial F] (a : AbsoluteValue F ℝ)
    (ha : IsNonarchimedean a) : Valuation F ℝ≥0 where
  toFun x := Real.toNNReal (a x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp [Real.toNNReal_mul (a.nonneg x)]
  map_add_le_max' x y := by
    rw [← Real.toNNReal_monotone.map_max]
    exact Real.toNNReal_mono (ha x y)
private theorem absoluteValuation_apply {F : Type*} [Ring F] [Nontrivial F] (a : AbsoluteValue F ℝ)
    (ha : IsNonarchimedean a) (x : F) :
    (absoluteValuation a ha) x = Real.toNNReal (a x) := rfl
private theorem valuationAbsoluteValue_apply {F : Type*} [Field F] (w : Valuation F ℝ≥0)
    (x : F) : (valuationAbsoluteValue w) x = w x := rfl
private noncomputable def gaussPolynomialValuation {F : Type*} [Field F] (w : Valuation F ℝ≥0)
    (t : ℝ≥0) (ht : 0 < t) : Valuation (Polynomial F) ℝ≥0 := by
  let a := valuationAbsoluteValue w
  have hna : IsNonarchimedean a := valuationAbsoluteValue_nonarchimedean w
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  letI : IsAbsoluteValue (Polynomial.gaussNorm a (t : ℝ)) :=
    Polynomial.gaussNorm_isAbsoluteValue hna ht'
  let b : AbsoluteValue (Polynomial F) ℝ :=
    IsAbsoluteValue.toAbsoluteValue (Polynomial.gaussNorm a (t : ℝ))
  have hb : IsNonarchimedean b :=
    Polynomial.isNonarchimedean_gaussNorm a hna ht'.le
  exact absoluteValuation (F := Polynomial F) b hb
private theorem gaussPolynomialValuation_apply {F : Type*} [Field F]
    (w : Valuation F ℝ≥0) (t : ℝ≥0) (ht : 0 < t) (p : Polynomial F) :
    gaussPolynomialValuation w t ht p =
      Real.toNNReal (Polynomial.gaussNorm (valuationAbsoluteValue w) (t : ℝ) p) := rfl
private theorem gaussPolynomialValuation_C {F : Type*} [Field F]
    (w : Valuation F ℝ≥0) (t : ℝ≥0) (ht : 0 < t) (x : F) :
    gaussPolynomialValuation w t ht (Polynomial.C x) = w x := by
  simp [gaussPolynomialValuation_apply, Polynomial.gaussNorm_C,
    valuationAbsoluteValue_apply]
private theorem gaussPolynomialValuation_X {F : Type*} [Field F]
    (w : Valuation F ℝ≥0) (t : ℝ≥0) (ht : 0 < t) :
    gaussPolynomialValuation w t ht Polynomial.X = t := by
  rw [← Polynomial.monomial_one_one_eq_X]
  simp [gaussPolynomialValuation_apply, Polynomial.gaussNorm_monomial]
private theorem gaussPolynomialValuation_ne_zero {F : Type*} [Field F]
    (w : Valuation F ℝ≥0) (t : ℝ≥0) (ht : 0 < t) {p : Polynomial F} (hp : p ≠ 0) :
    gaussPolynomialValuation w t ht p ≠ 0 := by
  rw [gaussPolynomialValuation_apply, ne_eq, Real.toNNReal_eq_zero]
  intro h
  have hnonneg := Polynomial.gaussNorm_nonneg (valuationAbsoluteValue w) p
    (NNReal.coe_nonneg t)
  have hz : Polynomial.gaussNorm (valuationAbsoluteValue w) (t : ℝ) p = 0 :=
    le_antisymm h hnonneg
  exact hp ((Polynomial.gaussNorm_eq_zero_iff (valuationAbsoluteValue w) p
    (fun x hx => (valuationAbsoluteValue w).eq_zero.mp hx)
    (NNReal.coe_pos.mpr ht)).mp hz)
private noncomputable def gaussRatFuncValuation {F : Type*} [Field F]
    (w : Valuation F ℝ≥0) (t : ℝ≥0) (ht : 0 < t) : Valuation (RatFunc F) ℝ≥0 := by
  let vp := gaussPolynomialValuation w t ht
  have hs : nonZeroDivisors (Polynomial F) ≤ vp.supp.primeCompl := by
    intro p hp
    change p ∉ vp.supp
    rw [vp.mem_supp_iff]
    exact gaussPolynomialValuation_ne_zero w t ht (mem_nonZeroDivisors_iff_ne_zero.mp hp)
  exact vp.extendToLocalization hs (RatFunc F)
private theorem gaussRatFuncValuation_C {F : Type*} [Field F]
    (w : Valuation F ℝ≥0) (t : ℝ≥0) (ht : 0 < t) (x : F) :
    gaussRatFuncValuation w t ht (RatFunc.C x) = w x := by
  rw [← RatFunc.algebraMap_C]
  simp only [gaussRatFuncValuation, Valuation.extendToLocalization_apply_map_apply,
    gaussPolynomialValuation_C]
private theorem gaussRatFuncValuation_X {F : Type*} [Field F]
    (w : Valuation F ℝ≥0) (t : ℝ≥0) (ht : 0 < t) :
    gaussRatFuncValuation w t ht RatFunc.X = t := by
  rw [← RatFunc.algebraMap_X]
  simp only [gaussRatFuncValuation, Valuation.extendToLocalization_apply_map_apply,
    gaussPolynomialValuation_X]
theorem exists_valuation_adjoin_transcendental {F L : Type*}
    [Field F] [Field L] [Algebra F L] (w : Valuation F ℝ≥0)
    {a : L} (ha : Transcendental F a) (t : ℝ≥0) (ht : 0 < t) :
    ∃ v : Valuation F⟮a⟯ ℝ≥0,
      v.comap (algebraMap F F⟮a⟯) = w ∧ v (AdjoinSimple.gen F a) = t := by
  let e := RatFunc.algEquivOfTranscendental a ha
  let v := (gaussRatFuncValuation w t ht).comap e.symm.toRingHom
  refine ⟨v, ?_, ?_⟩
  · ext x
    simp only [v, Valuation.comap_apply]
    rw [← e.commutes x]
    simp only [AlgEquiv.symm_toRingEquiv, RingEquiv.symm_mk, AlgEquiv.toEquiv_eq_coe,
      AlgEquiv.symm_toEquiv_eq_symm, RingEquiv.toRingHom_eq_coe, RatFunc.algebraMap_eq_C,
      RingHom.coe_coe, RingEquiv.coe_mk, EquivLike.coe_coe, AlgEquiv.symm_apply_apply,
      NNReal.coe_inj]
    exact gaussRatFuncValuation_C w t ht x
  · change gaussRatFuncValuation w t ht (e.symm (AdjoinSimple.gen F a)) = t
    rw [RatFunc.algEquivOfTranscendental_symm_gen]
    exact gaussRatFuncValuation_X w t ht
private theorem valuationCompletion_witness {F : Type*} [Field F]
    (w : Valuation F ℝ≥0) (hex : ∃ x : F, x ≠ 0 ∧ w x ≠ 1) :
    ∃ y : UniformSpace.Completion (WithAbs (valuationAbsoluteValue w)),
      y ≠ 0 ∧ ‖y‖ ≠ 1 := by
  classical
  obtain ⟨x, hx, hx1⟩ := hex
  let a := valuationAbsoluteValue w
  let : NontriviallyNormedField (WithAbs a) :=
    NontriviallyNormedField.ofNormNeOne ⟨WithAbs.toAbs a x,
      by simpa using hx, by simpa [WithAbs.norm_toAbs_eq, a, valuationAbsoluteValue_apply]
        using hx1⟩
  let C := UniformSpace.Completion (WithAbs a)
  exact ⟨(↑(WithAbs.toAbs a x) : C),
    by
      intro h
      have hcoe : (↑(WithAbs.toAbs a x) : C) = (↑(0 : WithAbs a) : C) := by
        simpa only [UniformSpace.Completion.coe_zero] using h
      have hx' : WithAbs.toAbs a x = 0 :=
        (UniformSpace.Completion.coe_injective (WithAbs a)) hcoe
      exact hx (congrArg WithAbs.ofAbs hx'),
    by
      rw [UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq]
      change (w x : ℝ) ≠ 1
      exact_mod_cast hx1⟩
private theorem valuationCompletion_ultrametric {F : Type*} [Field F]
    (w : Valuation F ℝ≥0) :
    IsUltrametricDist (UniformSpace.Completion (WithAbs (valuationAbsoluteValue w))) := by
  let a := valuationAbsoluteValue w
  have hna : IsNonarchimedean a := valuationAbsoluteValue_nonarchimedean w
  let : IsUltrametricDist (WithAbs a) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (by
      intro y z
      change a (y.ofAbs + z.ofAbs) ≤ max (a y.ofAbs) (a z.ofAbs)
      exact hna _ _)
  let C := UniformSpace.Completion (WithAbs a)
  exact IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (by
    intro y z
    refine UniformSpace.Completion.induction_on₂ y z ?_ ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · intro y z
      rw [← UniformSpace.Completion.coe_add]
      rw [UniformSpace.Completion.norm_coe (y + z),
        UniformSpace.Completion.norm_coe y, UniformSpace.Completion.norm_coe z]
      exact IsUltrametricDist.isNonarchimedean_norm y z)
private theorem exists_algebraic_extension_nontrivial {F L : Type*} [Field F]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] (w : Valuation F ℝ≥0)
    (hex : ∃ x : F, x ≠ 0 ∧ w x ≠ 1) :
    ∃ v : Valuation L ℝ≥0, v.comap (algebraMap F L) = w := by
  classical
  let a := valuationAbsoluteValue w
  let : IsUltrametricDist (WithAbs a) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (by
      intro y z
      change a (y.ofAbs + z.ofAbs) ≤ max (a y.ofAbs) (a z.ofAbs)
      exact valuationAbsoluteValue_nonarchimedean w _ _)
  let : NontriviallyNormedField (WithAbs a) :=
    NontriviallyNormedField.ofNormNeOne (by
      obtain ⟨x, hx, hx1⟩ := hex
      exact ⟨WithAbs.toAbs a x, by simpa using hx,
        by simpa [WithAbs.norm_toAbs_eq, a, valuationAbsoluteValue_apply] using hx1⟩)
  let C := UniformSpace.Completion (WithAbs a)
  let : NontriviallyNormedField C :=
    NontriviallyNormedField.ofNormNeOne (valuationCompletion_witness w hex)
  let : IsUltrametricDist C := valuationCompletion_ultrametric w
  let Ω := AlgebraicClosure C
  let f : F →+* Ω := (algebraMap C Ω).comp (algebraMap F C)
  let : Algebra F Ω := f.toAlgebra
  let emb : L →ₐ[F] Ω := IsAlgClosed.lift
  let : NormedField Ω := spectralNorm.normedField C Ω
  let : IsUltrametricDist Ω :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K := C) (L := Ω))
  refine ⟨(NormedField.valuation (K := Ω)).comap emb.toRingHom, ?_⟩
  ext y
  simp only [Valuation.comap_apply, NormedField.valuation_apply]
  change (‖emb.toRingHom (algebraMap F L y)‖₊ : ℝ) = (w y : ℝ)
  have he : emb.toRingHom (algebraMap F L y) = algebraMap F Ω y := emb.commutes y
  rw [he]
  have hf : (algebraMap F Ω) y = f y := rfl
  rw [hf]
  change spectralNorm C Ω ((algebraMap C Ω) ((algebraMap F C) y)) = (w y : ℝ)
  rw [spectralNorm_extends]
  rw [UniformSpace.Completion.algebraMap_def]
  rw [UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq]
  rfl
theorem exists_valuation_comap_eq_of_isAlgebraic {F L : Type*} [Field F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] (w : Valuation F ℝ≥0) :
    ∃ v : Valuation L ℝ≥0, v.comap (algebraMap F L) = w := by
  classical
  by_cases h : ∃ x : F, x ≠ 0 ∧ w x ≠ 1
  · exact exists_algebraic_extension_nontrivial w h
  · refine ⟨1, ?_⟩
    ext x
    by_cases hx : x = 0
    · simp [hx]
    have hw : w x = 1 := by
      by_contra h'
      exact h ⟨x, hx, h'⟩
    have hm : algebraMap F L x ≠ 0 := by
      simpa using (RingHom.injective (algebraMap F L)).ne hx
    simp only [Valuation.comap_apply, Valuation.one_apply_of_ne_zero hm, hw]
private structure ValExtension (F L : Type*) [Field F] [Field L] [Algebra F L]
    (w : Valuation F ℝ≥0) where
  E : IntermediateField F L
  v : Valuation E ℝ≥0
  base : v.comap (algebraMap F E) = w
local instance valExtensionPreorder {F L : Type*} [Field F] [Field L] [Algebra F L]
    (w : Valuation F ℝ≥0) : Preorder (ValExtension F L w) where
  le u v := ∃ h : u.E ≤ v.E,
    ∀ x : u.E, u.v x = v.v (IntermediateField.inclusion h x)
  le_refl u := ⟨le_refl _, fun x => rfl⟩
  le_trans u v z huv hvz := by
    obtain ⟨h1, hv1⟩ := huv
    obtain ⟨h2, hv2⟩ := hvz
    refine ⟨le_trans h1 h2, ?_⟩
    intro x
    rw [hv1 x, hv2 (IntermediateField.inclusion h1 x),
      IntermediateField.inclusion_inclusion]
local instance valExtensionNonempty {F L : Type*} [Field F] [Field L] [Algebra F L]
    (w : Valuation F ℝ≥0) : Nonempty (ValExtension F L w) := by
  let e := IntermediateField.botEquiv F L
  let v := w.comap e.toRingHom
  have hb : v.comap (algebraMap F (⊥ : IntermediateField F L)) = w := by
    ext x
    simp [v, Valuation.comap_apply]
  exact ⟨⟨⊥, v, hb⟩⟩
private structure ChainUnionData {F L : Type*} [Field F] [Field L] [Algebra F L]
    (w : Valuation F ℝ≥0) (c : Set (ValExtension F L w)) where
  E : IntermediateField F L
  memE : ∀ x : E, ∃ u : c, (x : L) ∈ u.1.E
  value : E → ℝ≥0
  value_eq : ∀ (x : E) (u : c) (hu : (x : L) ∈ u.1.E),
    value x = u.1.v ⟨(x : L), hu⟩
  upper : ∀ x y : E, ∃ u : c, (x : L) ∈ u.1.E ∧ (y : L) ∈ u.1.E
  le : ∀ u : c, u.1.E ≤ E
private theorem exists_chainUnionData {F L : Type*} [Field F] [Field L]
    [Algebra F L] (w : Valuation F ℝ≥0)
    (c : Set (ValExtension F L w)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    Nonempty (ChainUnionData w c) := by
  classical
  let : Nonempty c := hne.to_subtype
  have hd : Directed (· ≤ ·) (fun u : c => u.1.E) := by
    intro u v
    rcases hc.total u.2 v.2 with h | h
    · exact ⟨v, h.1, le_rfl⟩
    · exact ⟨u, le_rfl, h.1⟩
  let E : IntermediateField F L := ⨆ u : c, u.1.E
  have memE (x : E) : ∃ u : c, (x : L) ∈ u.1.E := by
    have hx : (x : L) ∈ E := x.2
    change (x : L) ∈ ((⨆ u : c, u.1.E : IntermediateField F L) : Set L) at hx
    rw [IntermediateField.coe_iSup_of_directed hd] at hx
    simpa using hx
  have agree (x : E) (u v : c) (hu : (x : L) ∈ u.1.E)
      (hv : (x : L) ∈ v.1.E) :
      u.1.v ⟨(x : L), hu⟩ = v.1.v ⟨(x : L), hv⟩ := by
    rcases hc.total u.2 v.2 with h | h
    · convert h.2 ⟨(x : L), hu⟩ using 1
      exact Subtype.ext rfl
    · symm
      convert h.2 ⟨(x : L), hv⟩ using 1
      exact Subtype.ext rfl
  let witness (x : E) : c := Classical.choose (memE x)
  have witness_mem (x : E) : (x : L) ∈ (witness x).1.E :=
    Classical.choose_spec (memE x)
  let value (x : E) : ℝ≥0 :=
    (witness x).1.v ⟨(x : L), witness_mem x⟩
  have value_eq (x : E) (u : c) (hu : (x : L) ∈ u.1.E) :
      value x = u.1.v ⟨(x : L), hu⟩ :=
    agree x (witness x) u (witness_mem x) hu
  have upper (x y : E) :
      ∃ u : c, (x : L) ∈ u.1.E ∧ (y : L) ∈ u.1.E := by
    obtain ⟨u, hu⟩ := memE x
    obtain ⟨v, hv⟩ := memE y
    obtain ⟨z, huz, hvz⟩ := hd u v
    exact ⟨z, huz hu, hvz hv⟩
  exact ⟨⟨E, memE, value, value_eq, upper,
    fun u => le_iSup (fun v : c => v.1.E) u⟩⟩
private def chainUnionValuation {F L : Type*} [Field F] [Field L] [Algebra F L]
    {w : Valuation F ℝ≥0} {c : Set (ValExtension F L w)}
    (d : ChainUnionData w c) : Valuation d.E ℝ≥0 := by
  let E := d.E
  let memE := d.memE
  let value := d.value
  have value_eq (x : E) (u : c) (hu : (x : L) ∈ u.1.E) :
      value x = u.1.v ⟨(x : L), hu⟩ := d.value_eq x u hu
  let upper := d.upper
  exact {
    toFun := value
    map_zero' := by
      obtain ⟨u, hu⟩ := memE (0 : E)
      rw [value_eq (0 : E) u hu]
      have hz : (⟨((0 : E) : L), hu⟩ : u.1.E) = 0 := Subtype.ext (by simp)
      rw [hz]
      exact u.1.v.map_zero
    map_one' := by
      obtain ⟨u, hu⟩ := memE (1 : E)
      rw [value_eq (1 : E) u hu]
      have hz : (⟨((1 : E) : L), hu⟩ : u.1.E) = 1 := Subtype.ext (by simp)
      rw [hz]
      exact u.1.v.map_one
    map_mul' := by
      intro x y
      obtain ⟨u, hx, hy⟩ := upper x y
      have hxy : ((x * y : E) : L) ∈ u.1.E := by
        simpa using u.1.E.mul_mem hx hy
      rw [value_eq (x * y) u hxy, value_eq x u hx, value_eq y u hy]
      convert u.1.v.map_mul (⟨(x : L), hx⟩ : u.1.E) ⟨(y : L), hy⟩ using 1
    map_add_le_max' := by
      intro x y
      obtain ⟨u, hx, hy⟩ := upper x y
      have hxy : ((x + y : E) : L) ∈ u.1.E := by
        simpa using u.1.E.add_mem hx hy
      rw [value_eq (x + y) u hxy, value_eq x u hx, value_eq y u hy]
      convert u.1.v.map_add (⟨(x : L), hx⟩ : u.1.E) ⟨(y : L), hy⟩ using 1
  }
private theorem valExtension_chain_bound {F L : Type*} [Field F] [Field L]
    [Algebra F L] (w : Valuation F ℝ≥0)
    (c : Set (ValExtension F L w)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    BddAbove c := by
  classical
  let d := Classical.choice (exists_chainUnionData w c hc hne)
  let E := d.E
  let memE := d.memE
  let value := d.value
  have value_eq (x : E) (u : c) (hu : (x : L) ∈ u.1.E) :
      value x = u.1.v ⟨(x : L), hu⟩ := d.value_eq x u hu
  let upper := d.upper
  let V : Valuation E ℝ≥0 := chainUnionValuation d
  let u : c := ⟨Classical.choose hne, Classical.choose_spec hne⟩
  have hb : V.comap (algebraMap F E) = w := by
    ext x
    change (value ((algebraMap F E) x) : ℝ) = (w x : ℝ)
    have hu : (((algebraMap F E) x : E) : L) ∈ u.1.E := by
      change algebraMap F L x ∈ u.1.E
      exact u.1.E.algebraMap_mem x
    rw [value_eq ((algebraMap F E) x) u hu]
    have he : (⟨_, hu⟩ : u.1.E) = algebraMap F u.1.E x := Subtype.ext rfl
    rw [he]
    exact_mod_cast congrArg (fun v : Valuation F ℝ≥0 => v x) u.1.base
  refine ⟨⟨E, V, hb⟩, ?_⟩
  intro z hz
  let uz : c := ⟨z, hz⟩
  have hE : z.E ≤ E := d.le uz
  refine ⟨hE, ?_⟩
  intro x
  change z.v x = value (IntermediateField.inclusion hE x)
  have hx : ((IntermediateField.inclusion hE x : E) : L) ∈ z.E := x.2
  rw [value_eq (IntermediateField.inclusion hE x) uz hx]
  congr 1
private theorem valExtension_adjoin {F L : Type*} [Field F] [Field L]
    [Algebra F L] (w : Valuation F ℝ≥0) (u : ValExtension F L w)
    (a : L) : ∃ v : ValExtension F L w, u ≤ v ∧ a ∈ v.E := by
  classical
  let K := u.E
  have hv : ∃ v : Valuation K⟮a⟯ ℝ≥0,
      v.comap (algebraMap K K⟮a⟯) = u.v := by
    by_cases ha : IsAlgebraic K a
    · let : Algebra.IsAlgebraic K K⟮a⟯ :=
        IntermediateField.isAlgebraic_adjoin_simple ha.isIntegral
      exact exists_valuation_comap_eq_of_isAlgebraic u.v
    · obtain ⟨v, hv, _⟩ :=
        exists_valuation_adjoin_transcendental u.v ha 1 (by norm_num)
      exact ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hv
  let E : IntermediateField F L := (K⟮a⟯).restrictScalars F
  have hbase : v.comap (algebraMap F E) = w := by
    ext x
    have hvx := congrArg (fun t : Valuation K ℝ≥0 => t (algebraMap F K x)) hv
    have hux := congrArg (fun t : Valuation F ℝ≥0 => t x) u.base
    simp only [Valuation.comap_apply] at hvx hux ⊢
    exact_mod_cast hvx.trans hux
  let v' : ValExtension F L w := ⟨E, v, hbase⟩
  refine ⟨v', ?_, ?_⟩
  · have hE : u.E ≤ E := by
      intro x hx
      change x ∈ K⟮a⟯
      simpa using (K⟮a⟯).algebraMap_mem (⟨x, hx⟩ : K)
    refine ⟨hE, ?_⟩
    intro x
    have hvx := congrArg (fun t : Valuation K ℝ≥0 => t x) hv
    convert hvx.symm using 1
    congr 1
  · exact IntermediateField.mem_adjoin_simple_self K a
theorem exists_valuation_comap_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    (w : Valuation F ℝ≥0) : ∃ v : Valuation L ℝ≥0, v.comap (algebraMap F L) = w := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ValExtension F L w, IsMax m :=
    zorn_le_nonempty (valExtension_chain_bound w)
  have htop : m.E = ⊤ := by
    apply top_unique
    intro a _
    by_contra ha
    obtain ⟨n, hmn, han⟩ := valExtension_adjoin w m a
    exact ha ((hm hmn).1 han)
  let e : m.E ≃ₐ[F] L :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  let v : Valuation L ℝ≥0 := m.v.comap e.symm.toRingHom
  refine ⟨v, ?_⟩
  ext x
  have he : e.symm.toRingHom (algebraMap F L x) = algebraMap F m.E x := e.symm.commutes x
  have hb := congrArg (fun t : Valuation F ℝ≥0 => t x) m.base
  simp only [Valuation.comap_apply] at hb ⊢
  change (m.v (e.symm.toRingHom (algebraMap F L x)) : ℝ) = (w x : ℝ)
  rw [he]
  exact_mod_cast hb
theorem isAlgebraic_of_forall_valuation_eq_one {L : Type*} [Field L] [CharZero L] (p : ℕ)
    [Fact p.Prime] {z : L} (h : ∀ v : Valuation L ℝ≥0, v (p : L) < 1 → v z = 1) :
    IsAlgebraic ℚ z := by
  classical
  by_contra hz
  let a := Rat.AbsoluteValue.padic p
  have hna : IsNonarchimedean a := by
    intro x y
    change (((padicNorm p (x + y) : ℚ) : ℝ) ≤
      max ((padicNorm p x : ℚ) : ℝ) ((padicNorm p y : ℚ) : ℝ))
    exact_mod_cast (padicNorm.nonarchimedean (p := p) (q := x) (r := y))
  let w := absoluteValuation a hna
  let t := w (p : ℚ)
  have ht_formula : t = Real.toNNReal ((padicNorm p (p : ℚ) : ℚ) : ℝ) := by
    simp [t, w, absoluteValuation_apply, a, Rat.AbsoluteValue.padic_eq_padicNorm]
  have ht_pos : 0 < t := by
    rw [ht_formula, Real.toNNReal_pos]
    rw [padicNorm.padicNorm_p_of_prime]
    have hp : (0 : ℚ) < p := by
      exact_mod_cast (lt_trans zero_lt_one (Nat.Prime.one_lt Fact.out))
    positivity
  have ht_lt : t < 1 := by
    rw [ht_formula, Real.toNNReal_lt_one]
    exact_mod_cast (padicNorm.padicNorm_p_lt_one_of_prime (p := p))
  obtain ⟨va, hbase, hgen⟩ := exists_valuation_adjoin_transcendental
    w hz t ht_pos
  obtain ⟨v, hv⟩ := exists_valuation_comap_eq (F := ℚ⟮z⟯) (L := L) va
  have hvz : v z = t := by
    have hve := congrArg (fun q : Valuation ℚ⟮z⟯ ℝ≥0 =>
      q (AdjoinSimple.gen ℚ z)) hv
    simpa only [Valuation.comap_apply, AdjoinSimple.algebraMap_gen] using hve.trans hgen
  have hvp : v (p : L) = t := by
    have hve := congrArg (fun q : Valuation ℚ⟮z⟯ ℝ≥0 =>
      q ((p : ℚ) : ℚ⟮z⟯)) hv
    have hpa := congrArg (fun q : Valuation ℚ ℝ≥0 => q (p : ℚ)) hbase
    simpa [t] using hve.trans hpa
  have hpv : v (p : L) < 1 := by calc
    v (p : L) = t := hvp
    _ < 1 := ht_lt
  have ht_eq : t = 1 := hvz.symm.trans (h v hpv)
  exact (ne_of_lt ht_lt) ht_eq
end SIC
end

section
noncomputable section
open scoped MatrixGroups NNReal
open Finset
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
private def valuationCharCoeff (v : Valuation ℂ ℝ≥0) (h : B.IsPeriod ε)
    (χ : AddChar (finiteDilogGroup h.matrix) ℂ) : ℂ := by
  have hN : NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  exact charCoeff (fun g => (h.logValuation v g : ℂ)) χ
private theorem exists_charCoeff_norm_eq_homothety (v : Valuation ℂ ℝ≥0)
    {B₀ : PseudolatticeBasis F} (h : B.IsPeriod ε) (h₀ : B₀.IsPeriod ε)
    [NeZero (finiteDilogOrder h.matrix)] [NeZero (finiteDilogOrder h₀.matrix)]
    {α : K} (hα₁ : 0 < realEmbeddingAt K F.place α)
    (hI : ∀ y, y ∈ B.submodule ↔ ∃ z ∈ B₀.submodule, y = α * z)
    (χ : AddChar (finiteDilogGroup h.matrix) ℂ) :
    ∃ θ : AddChar (finiteDilogGroup h₀.matrix) ℂ,
      ‖charCoeff (fun g => (h.logValuation v g : ℂ)) χ‖ =
        ‖charCoeff (fun g => (h₀.logValuation v g : ℂ)) θ‖ := by
  have hα : α ≠ 0 := by
    intro heq
    simp [heq] at hα₁
  let e := h.smulEquiv h₀ hα hI
  let θ := χ.compAddMonoidHom e.toAddMonoidHom
  refine ⟨θ, ?_⟩
  have hcoeff := charCoeff_comp_addEquiv e
    (fun g => (h.logValuation v g : ℂ)) χ
  change charCoeff (fun g => (h.logValuation v (e g) : ℂ)) θ =
    charCoeff (fun g => (h.logValuation v g : ℂ)) χ at hcoeff
  have hα₂ : realEmbeddingAt K F.otherPlace α ≠ 0 :=
    (map_ne_zero (realEmbeddingAt K F.otherPlace)).mpr hα
  rcases lt_or_gt_of_ne hα₂ with hneg | hpos
  · have hw : (fun g => (h.logValuation v (e g) : ℂ)) =
        (fun g => -(h₀.logValuation v g : ℂ)) := by
      funext g
      simp only [e, h.logValuation_smulEquiv_of_neg h₀ hα hα₁ hneg hI g,
        Complex.ofReal_neg]
    rw [hw] at hcoeff
    have hminus : charCoeff (fun g => -(h₀.logValuation v g : ℂ)) θ =
        -charCoeff (fun g => (h₀.logValuation v g : ℂ)) θ := by
      simp [charCoeff, Finset.sum_neg_distrib, neg_mul]
    rw [hminus] at hcoeff
    rw [← hcoeff, norm_neg]
  · have hw : (fun g => (h.logValuation v (e g) : ℂ)) =
        (fun g => (h₀.logValuation v g : ℂ)) := by
      funext g
      simp only [e, h.logValuation_smulEquiv_of_pos h₀ hα hα₁ hpos hI g]
    rw [hw] at hcoeff
    exact congrArg norm hcoeff.symm
private theorem exists_max_charCoeff_norm (v : Valuation ℂ ℝ≥0) (h : B.IsPeriod ε) :
    ∃ (B₀ : PseudolatticeBasis F) (h₀ : B₀.IsPeriod ε)
      (θ : AddChar (finiteDilogGroup h₀.matrix) ℂ),
      ∀ (B' : PseudolatticeBasis F) (h' : B'.IsPeriod ε)
        (χ : AddChar (finiteDilogGroup h'.matrix) ℂ),
        ‖valuationCharCoeff v h' χ‖ ≤ ‖valuationCharCoeff v h₀ θ‖ := by
  classical
  obtain ⟨S, hS, hSperiod, hrep⟩ := PseudolatticeBasis.exists_finite_homothety F ε
  let T := {B₀ : PseudolatticeBasis F // B₀ ∈ S}
  let hp (b : T) : b.1.IsPeriod ε := hSperiod b.1 b.2
  let C (b : T) := AddChar (finiteDilogGroup (hp b).matrix) ℂ
  let f : (Σ b : T, C b) → ℝ := fun t =>
    ‖valuationCharCoeff v (hp t.1) t.2‖
  have hfinite : Finite (Σ b : T, C b) := by
    have hT : Finite T := hS.to_subtype
    have hC (b : T) : Finite (C b) := by
      have hN : NeZero (finiteDilogOrder (hp b).matrix) :=
        finiteDilogOrder_neZero (hp b).isAttractiveFixedPoint
      infer_instance
    infer_instance
  let U : Set ℝ := {a | ∃ (B' : PseudolatticeBasis F) (h' : B'.IsPeriod ε)
    (χ : AddChar (finiteDilogGroup h'.matrix) ℂ),
      a = ‖valuationCharCoeff v h' χ‖}
  have hsub : U ⊆ Set.range f := by
    intro a ha
    obtain ⟨B', h', χ, rfl⟩ := ha
    obtain ⟨B₀, hB₀, α, hα, hI⟩ := hrep B' h'
    have hN : NeZero (finiteDilogOrder h'.matrix) :=
      finiteDilogOrder_neZero h'.isAttractiveFixedPoint
    have hN₀ : NeZero (finiteDilogOrder (hp ⟨B₀, hB₀⟩).matrix) :=
      finiteDilogOrder_neZero (hp ⟨B₀, hB₀⟩).isAttractiveFixedPoint
    obtain ⟨θ, hθ⟩ := exists_charCoeff_norm_eq_homothety v h' (hp ⟨B₀, hB₀⟩)
      hα hI χ
    exact ⟨⟨⟨B₀, hB₀⟩, θ⟩, hθ.symm⟩
  have hU : U.Finite := (Set.finite_range f).subset hsub
  have hN : NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  have hUne : U.Nonempty := by
    refine ⟨‖valuationCharCoeff v h 1‖, ?_⟩
    exact ⟨B, h, 1, rfl⟩
  obtain ⟨a, ha⟩ := hU.exists_maximal hUne
  obtain ⟨B₀, h₀, θ, rfl⟩ := ha.1
  exact ⟨B₀, h₀, θ, fun B' h' χ => ha.le ⟨B', h', χ, rfl⟩⟩
private theorem valuationCharCoeff_eq_of_inclusion (v : Valuation ℂ ℝ≥0)
    {B' : PseudolatticeBasis F} (h : B.IsPeriod ε) (h' : B'.IsPeriod ε)
    (hle : B.submodule ≤ B'.submodule)
    (hJ : ∀ y ∈ B'.submodule, (ε - 1) * y ∈ B.submodule)
    (θ : AddChar (finiteDilogGroup h.matrix) ℂ)
    (χ : AddChar (finiteDilogGroup h'.matrix) ℂ)
    (hχ : χ.compAddMonoidHom (h.inclusionHom h' hle) = θ)
    (hmax : ∀ χ' : AddChar (finiteDilogGroup h'.matrix) ℂ,
      ‖valuationCharCoeff v h' χ'‖ ≤ ‖valuationCharCoeff v h θ‖) :
    valuationCharCoeff v h' χ = valuationCharCoeff v h θ := by
  classical
  have hN : NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  have hN' : NeZero (finiteDilogOrder h'.matrix) :=
    finiteDilogOrder_neZero h'.isAttractiveFixedPoint
  let φ := h.inclusionHom h' hle
  let s := univ.filter (fun ξ : AddChar (finiteDilogGroup h'.matrix) ℂ =>
    ξ.compAddMonoidHom φ = θ)
  have hθ : ∀ k, φ k = 0 → θ k = 1 := by
    intro k hk
    rw [← hχ]
    change χ (φ k) = 1
    simp [hk]
  have hcard : Fintype.card (finiteDilogGroup h.matrix) =
      Fintype.card (finiteDilogGroup h'.matrix) := by
    rw [card_fixedCharacteristics h.matrix (finiteDilogOrder h.matrix)
        (det_sub_one_eq_neg_finiteDilogOrder h.isAttractiveFixedPoint),
      card_fixedCharacteristics h'.matrix (finiteDilogOrder h'.matrix)
        (det_sub_one_eq_neg_finiteDilogOrder h'.isAttractiveFixedPoint),
      h.finiteDilogOrder_eq h']
  have hs : s.card = (univ.filter fun k => φ k = 0).card :=
    card_filter_compAddMonoidHom_eq hcard φ hθ
  have hsum : ∑ ξ ∈ s, valuationCharCoeff v h' ξ =
      (s.card : ℂ) * valuationCharCoeff v h θ := by
    have hdist := PseudolatticeBasis.IsPeriod.sum_charCoeff_logValuation
      (v := v) (h := h) h' hle hJ hθ
    simpa only [s, φ, valuationCharCoeff, hs] using hdist
  exact eq_of_sum_eq_card_mul (fun ξ _ => hmax ξ) hsum χ (by
    simp only [s, mem_filter, mem_univ, true_and]
    exact hχ)
private theorem exists_saturation_coeff_eq (v : Valuation ℂ ℝ≥0)
    (h : B.IsPeriod ε) (Ψ : AddChar K ℂ)
    (hΨ : ∀ x ∈ B.submodule, Ψ x = 1)
    (hmax : ∀ (B' : PseudolatticeBasis F) (h' : B'.IsPeriod ε)
      (χ : AddChar (finiteDilogGroup h'.matrix) ℂ),
      ‖valuationCharCoeff v h' χ‖ ≤ ‖valuationCharCoeff v h (h.inducedChar Ψ hΨ)‖)
    (i : ℕ) :
    ∃ (B' : PseudolatticeBasis F) (h' : B'.IsPeriod ε),
      ∃ (_heq : B'.submodule = B.saturation ε Ψ i)
        (hΨ' : ∀ x ∈ B'.submodule, Ψ x = 1),
        valuationCharCoeff v h' (h'.inducedChar Ψ hΨ') =
          valuationCharCoeff v h (h.inducedChar Ψ hΨ) := by
  induction i with
  | zero =>
      refine ⟨B, h, (h.saturation_zero hΨ).symm, hΨ, ?_⟩
      rfl
  | succ i ih =>
      obtain ⟨Bᵢ, hᵢ, heqᵢ, hΨᵢ, hcoeffᵢ⟩ := ih
      obtain ⟨B', heq', h'⟩ := h.exists_saturation_eq hΨ (i + 1)
      have hΨ' : ∀ x ∈ B'.submodule, Ψ x = 1 := by
        intro x hx
        have hx' : x ∈ B.saturation ε Ψ (i + 1) := by simpa [← heq'] using hx
        simpa using (B.mem_saturation.mp hx').2 0
      have hle : Bᵢ.submodule ≤ B'.submodule := by
        intro y hy
        rw [heqᵢ] at hy
        rw [heq']
        exact h.saturation_le_succ i hy
      have hJ : ∀ y ∈ B'.submodule, (ε - 1) * y ∈ Bᵢ.submodule := by
        intro y hy
        rw [heq'] at hy
        rw [heqᵢ]
        exact B.mul_mem_saturation hy
      have hcomp : (h'.inducedChar Ψ hΨ').compAddMonoidHom
          (hᵢ.inclusionHom h' hle) = hᵢ.inducedChar Ψ hΨᵢ := by
        exact hᵢ.inducedChar_compAddMonoidHom_inclusionHom h' hle Ψ hΨ'
      have hstep := valuationCharCoeff_eq_of_inclusion v hᵢ h' hle hJ
        (hᵢ.inducedChar Ψ hΨᵢ) (h'.inducedChar Ψ hΨ') hcomp (fun χ => by
          calc
            ‖valuationCharCoeff v h' χ‖ ≤
                ‖valuationCharCoeff v h (h.inducedChar Ψ hΨ)‖ := hmax B' h' χ
            _ = ‖valuationCharCoeff v hᵢ (hᵢ.inducedChar Ψ hΨᵢ)‖ := by
              exact congrArg norm hcoeffᵢ.symm)
      refine ⟨B', h', heq', hΨ', ?_⟩
      exact hstep.trans hcoeffᵢ
private theorem valuationCharCoeff_eq_zero_of_torsion (v : Valuation ℂ ℝ≥0)
    {p : ℕ} [Fact p.Prime] (hvp : v (p : ℂ) < 1)
    (h : B.IsPeriod ε) (Ψ : AddChar K ℂ)
    (hΨ : ∀ x ∈ B.submodule, Ψ x = 1)
    (hcard : Nat.card {g : finiteDilogGroup h.matrix // p • g = 0} = p)
    {x : K} (hx : (ε - 1) * x ∈ B.submodule)
    (hpx : (p : K) * x ∈ B.submodule) (hΨx : Ψ x ≠ 1) :
    valuationCharCoeff v h (h.inducedChar Ψ hΨ) = 0 := by
  classical
  have hN : NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  have hG : (univ.filter fun g : finiteDilogGroup h.matrix => p • g = 0).card = p := by
    simpa only [← Fintype.card_subtype, Nat.card_eq_fintype_card] using hcard
  let u := h.residueHom (⟨x, hx⟩ : B.torsionLattice ε)
  have hu : p • u = 0 := by
    change p • h.residueHom (⟨x, hx⟩ : B.torsionLattice ε) = 0
    exact (h.residueHom_nsmul_eq_zero_iff _ p).mpr hpx
  have hw (t : finiteDilogGroup h.matrix) :
      (fun g => (h.logValuation v g : ℂ)) (t + u) =
        (fun g => (h.logValuation v g : ℂ)) t := by
    have hv := h.finiteQuantumDilog.valuation_add_of_nsmul_eq_zero v hvp hG hu t
    have hl := congrArg (fun a : ℝ≥0 => (Real.log a : ℂ)) hv
    simpa only [u, add_comm t, h.finiteQuantumDilog_apply,
      PseudolatticeBasis.IsPeriod.logValuation] using hl
  have hθu : h.inducedChar Ψ hΨ u ≠ 1 := by
    change h.inducedChar Ψ hΨ (h.residueHom (⟨x, hx⟩ : B.torsionLattice ε)) ≠ 1
    rw [h.inducedChar_residueHom]
    exact hΨx
  exact charCoeff_eq_zero_of_add_eq hw hθu
theorem pseudolatticeDilog_valuation_eq_one_of_dvd (v : Valuation ℂ ℝ≥0) {p : ℕ}
    [Fact p.Prime] (hvp : v (p : ℂ) < 1) (h : B.IsPeriod ε)
    (hp : p ∣ finiteDilogOrder h.matrix) {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    v (pseudolatticeDilog h x) = 1 := by
  classical
  obtain ⟨B₀, h₀, θ, hmax⟩ := exists_max_charCoeff_norm v h
  have hN₀ : NeZero (finiteDilogOrder h₀.matrix) :=
    finiteDilogOrder_neZero h₀.isAttractiveFixedPoint
  obtain ⟨Ψ, hΨ, hθ, hdeg⟩ := h₀.exists_inducedChar_eq θ
  have hp₀ : p ∣ finiteDilogOrder h₀.matrix := by
    rw [← h.finiteDilogOrder_eq h₀]
    exact hp
  obtain ⟨i, hi⟩ := h₀.exists_card_torsion_eq hp₀ hdeg
  have hmax' : ∀ (B' : PseudolatticeBasis F) (h' : B'.IsPeriod ε)
      (χ : AddChar (finiteDilogGroup h'.matrix) ℂ),
      ‖valuationCharCoeff v h' χ‖ ≤
        ‖valuationCharCoeff v h₀ (h₀.inducedChar Ψ hΨ)‖ := by
    intro B' h' χ
    rw [hθ]
    exact hmax B' h' χ
  obtain ⟨B', h', heq', hΨ', hcoeff⟩ :=
    exists_saturation_coeff_eq v h₀ Ψ hΨ hmax' i
  obtain ⟨hcard, y, hy, hpy, hΨy⟩ := hi B' h' heq'
  have hzero := valuationCharCoeff_eq_zero_of_torsion v hvp h' Ψ hΨ' hcard hy hpy hΨy
  have hA : valuationCharCoeff v h₀ θ = 0 := by
    rw [← hθ, ← hcoeff]
    exact hzero
  have hN : NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  have hall (χ : AddChar (finiteDilogGroup h.matrix) ℂ) :
      valuationCharCoeff v h χ = 0 := by
    have hb := hmax B h χ
    rw [hA, norm_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  have hw : (fun g : finiteDilogGroup h.matrix => (h.logValuation v g : ℂ)) = 0 :=
    eq_zero_of_forall_charCoeff_eq_zero hall
  have hlog : Real.log (v (pseudolatticeDilog h x)) = 0 := by
    have hz := congrFun hw (h.residueHom (⟨x, hx⟩ : B.torsionLattice ε))
    have hz' : h.logValuation v (h.residueHom (⟨x, hx⟩ : B.torsionLattice ε)) = 0 := by
      exact_mod_cast (by simpa using hz :
        ((h.logValuation v (h.residueHom (⟨x, hx⟩ : B.torsionLattice ε)) : ℝ) : ℂ) = 0)
    simpa only [h.logValuation_residueHom] using hz'
  have hvpos : (0 : ℝ) < (v (pseudolatticeDilog h x) : ℝ) := by
    exact_mod_cast (v.pos_iff.mpr (pseudolatticeDilog_ne_zero h hx))
  exact_mod_cast Real.eq_one_of_pos_of_log_eq_zero hvpos hlog
theorem pseudolatticeDilog_valuation_eq_one (v : Valuation ℂ ℝ≥0) {p : ℕ} [Fact p.Prime]
    (hvp : v (p : ℂ) < 1) (h : B.IsPeriod ε) {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    v (pseudolatticeDilog h x) = 1 := by
  have hpne : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨r, hr, hΓ⟩ := exists_pow_mem_Gamma p h.matrix
  have hΓ' : ((h.pow hr).matrix 0 0 : ZMod p) = 1 ∧
      ((h.pow hr).matrix 0 1 : ZMod p) = 0 ∧
      ((h.pow hr).matrix 1 0 : ZMod p) = 0 ∧
      ((h.pow hr).matrix 1 1 : ZMod p) = 1 := by
    rw [h.matrix_pow hr]
    exact CongruenceSubgroup.Gamma_mem.mp hΓ
  have hmod : ((finiteDilogOrder (h.pow hr).matrix : ℕ) : ZMod p) = 0 := by
    have hcast := congrArg (fun z : ℤ => (z : ZMod p))
      (cast_finiteDilogOrder (h.pow hr).isAttractiveFixedPoint)
    push_cast at hcast
    rw [hΓ'.1, hΓ'.2.2.2] at hcast
    norm_num at hcast
    exact hcast
  have hpOrder : p ∣ finiteDilogOrder (h.pow hr).matrix :=
    (ZMod.natCast_eq_zero_iff _ _).mp hmod
  have hunit := pseudolatticeDilog_valuation_eq_one_of_dvd v hvp (h.pow hr) hpOrder
    (h.pow_sub_one_mul_mem hx r)
  rw [pseudolatticeDilog_pow_period h hr hx, map_pow] at hunit
  exact (pow_eq_one_iff_of_nonneg
    (zero_le : 0 ≤ v (pseudolatticeDilog h x)) hr.ne').mp hunit
theorem pseudolatticeDilog_isAlgebraic (h : B.IsPeriod ε) {x : K}
    (hx : (ε - 1) * x ∈ B.submodule) : IsAlgebraic ℚ (pseudolatticeDilog h x) := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isAlgebraic_of_forall_valuation_eq_one 3 fun v hvp =>
    pseudolatticeDilog_valuation_eq_one v hvp h hx
end SIC
end
end
