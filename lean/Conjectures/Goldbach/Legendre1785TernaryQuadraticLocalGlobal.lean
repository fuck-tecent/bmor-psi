import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Legendre1785

open MeasureTheory Finset

private lemma mem_zspan_pi_basisFun {n : ℕ} (v : Fin n → ℝ)
    (hv : v ∈ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup) :
    ∃ x : Fin n → ℤ, ∀ i : Fin n, v i = (x i : ℝ) := by
  have hv' : v ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) := hv
  rw [Submodule.mem_span_range_iff_exists_fun] at hv'
  rcases hv' with ⟨x, hx⟩
  refine ⟨x, fun i => ?_⟩
  have hi := congrFun hx.symm i
  simpa [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply] using hi

private lemma exists_inv_mod (m a : ℤ) (hcop : Nat.Coprime a.natAbs m.natAbs) :
    ∃ b : ℤ, m ∣ a * b - 1 := by
  have hgcd : Int.gcd a m = 1 := hcop
  have hbez := Int.gcd_eq_gcd_ab a m
  rw [hgcd, Nat.cast_one] at hbez
  refine ⟨Int.gcdA a m, ?_⟩
  refine ⟨-Int.gcdB a m, ?_⟩
  linarith

private lemma exists_crt (m₁ m₂ r₁ r₂ : ℤ) (hcop : Nat.Coprime m₁.natAbs m₂.natAbs) :
    ∃ x : ℤ, m₁ ∣ x - r₁ ∧ m₂ ∣ x - r₂ := by
  obtain ⟨inv₁, hinv₁⟩ := exists_inv_mod m₂ m₁ hcop
  rcases hinv₁ with ⟨k, hk⟩
  refine ⟨r₁ + m₁ * inv₁ * (r₂ - r₁), ?_, ?_⟩
  · refine ⟨inv₁ * (r₂ - r₁), ?_⟩
    ring
  · refine ⟨k * (r₂ - r₁), ?_⟩
    have h1 : m₁ * inv₁ = 1 + m₂ * k := by linarith
    calc
      r₁ + m₁ * inv₁ * (r₂ - r₁) - r₂ = (m₁ * inv₁ - 1) * (r₂ - r₁) := by ring
      _ = m₂ * (k * (r₂ - r₁)) := by rw [h1]; ring

private lemma forward_div {a b c x y z : ℤ}
    (_ha : a ≠ 0) (hsq : Squarefree a)
    (hab : Nat.Coprime a.natAbs b.natAbs)
    (hcop_xyz : Nat.Coprime (Int.gcd x y) z.natAbs)
    (heq : a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) :
    ∃ u : ℤ, a ∣ u ^ 2 + b * c := by
  have hcop_az : Nat.Coprime a.natAbs z.natAbs := by
    by_contra hnc
    have hg_ne : Nat.gcd a.natAbs z.natAbs ≠ 1 := hnc
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg_ne
    have hpa : p ∣ a.natAbs := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpz : p ∣ z.natAbs := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hpaZ : (p : ℤ) ∣ a := Int.natCast_dvd.mpr hpa
    have hpzZ : (p : ℤ) ∣ z := Int.natCast_dvd.mpr hpz
    have hp_by2 : p ∣ b.natAbs * y.natAbs ^ 2 := by
      have h1 : (p : ℤ) ∣ b * y ^ 2 := by
        have h2 : b * y ^ 2 = -(a * x ^ 2) - c * z ^ 2 := by linarith
        rw [h2]
        exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left hpaZ _))
          (dvd_mul_of_dvd_right (dvd_pow hpzZ (by decide)) _)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp h1
    have hpb_not : ¬ (p ∣ b.natAbs) := by
      intro hpbN
      have h1 : p ∣ Nat.gcd a.natAbs b.natAbs := Nat.dvd_gcd hpa hpbN
      rw [hab.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hpyN : p ∣ y.natAbs := by
      rcases hp.dvd_mul.mp hp_by2 with hpb | hpy2
      · exact absurd hpb hpb_not
      · exact hp.dvd_of_dvd_pow hpy2
    have hpyZ : (p : ℤ) ∣ y := Int.natCast_dvd.mpr hpyN
    have hp2_ax2 : ((p : ℤ) ^ 2) ∣ a * x ^ 2 := by
      have h1 : a * x ^ 2 = -(b * y ^ 2) - c * z ^ 2 := by linarith
      rw [h1]
      exact dvd_sub
        (dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpyZ 2) _))
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpzZ 2) _)
    have hpxN : p ∣ x.natAbs := by
      rcases hpaZ with ⟨q, hq⟩
      have hpq_not : ¬ (p ∣ q.natAbs) := by
        intro hpqN
        obtain ⟨r, hr⟩ := Int.natCast_dvd.mpr hpqN
        have hsqa : (p : ℤ) * (p : ℤ) ∣ a := ⟨r, by rw [hq, hr]; ring⟩
        have hu : IsUnit (p : ℤ) := hsq (p : ℤ) hsqa
        have hp1 : p = 1 := by
          have := Int.isUnit_iff_natAbs_eq.mp hu
          simpa using this
        exact hp.ne_one hp1
      have hp_qx2 : p ∣ q.natAbs * x.natAbs ^ 2 := by
        rcases hp2_ax2 with ⟨k, hk⟩
        have hdiv : (p : ℤ) ∣ q * x ^ 2 := by
          refine ⟨k, ?_⟩
          have hpne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have hmul : (p : ℤ) * (q * x ^ 2) = (p : ℤ) * ((p : ℤ) * k) := by
            calc
              (p : ℤ) * (q * x ^ 2) = a * x ^ 2 := by rw [hq]; ring
              _ = (p : ℤ) ^ 2 * k := hk
              _ = (p : ℤ) * ((p : ℤ) * k) := by ring
          exact mul_left_cancel₀ hpne hmul
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp hdiv
      rcases hp.dvd_mul.mp hp_qx2 with hpq | hpx2
      · exact absurd hpq hpq_not
      · exact hp.dvd_of_dvd_pow hpx2
    have hpxy : p ∣ Int.gcd x y := Nat.dvd_gcd hpxN hpyN
    have hpall : p ∣ Nat.gcd (Int.gcd x y) z.natAbs := Nat.dvd_gcd hpxy hpz
    rw [hcop_xyz.gcd_eq_one] at hpall
    exact hp.not_dvd_one hpall
  obtain ⟨z', hz'⟩ := exists_inv_mod a z hcop_az.symm
  refine ⟨b * y * z', ?_⟩
  have h1 : a ∣ b * y ^ 2 + c * z ^ 2 := ⟨-x ^ 2, by linarith⟩
  have h2 : a ∣ b * (z' ^ 2) * (b * y ^ 2 + c * z ^ 2) := dvd_mul_of_dvd_right h1 _
  have h3 : a ∣ b * c * (z * z' - 1) * (z * z' + 1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hz' _) _
  have hid : (b * y * z') ^ 2 + b * c =
      b * z' ^ 2 * (b * y ^ 2 + c * z ^ 2) - b * c * (z * z' - 1) * (z * z' + 1) := by ring
  rw [hid]
  exact dvd_sub h2 h3

private lemma forward_dir {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsqa : Squarefree a) (hsqb : Squarefree b) (hsqc : Squarefree c)
    (hab : Nat.Coprime a.natAbs b.natAbs)
    (hbc : Nat.Coprime b.natAbs c.natAbs)
    (hca : Nat.Coprime c.natAbs a.natAbs)
    (hex : ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) :
    ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0) ∧
    (∃ u : ℤ, a ∣ u ^ 2 + b * c) ∧
    (∃ v : ℤ, b ∣ v ^ 2 + c * a) ∧
    (∃ w : ℤ, c ∣ w ^ 2 + a * b) := by
  rcases hex with ⟨x₀, y₀, z₀, hne, heq₀⟩
  have hpos_not : ¬ (0 < a ∧ 0 < b ∧ 0 < c) := by
    rintro ⟨ha', hb', hc'⟩
    have hx : 0 ≤ x₀ ^ 2 := sq_nonneg x₀
    have hy : 0 ≤ y₀ ^ 2 := sq_nonneg y₀
    have hz : 0 ≤ z₀ ^ 2 := sq_nonneg z₀
    rcases hne with hx0 | hy0 | hz0
    · have : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith
    · have : 0 < y₀ ^ 2 := sq_pos_of_ne_zero hy0
      nlinarith
    · have : 0 < z₀ ^ 2 := sq_pos_of_ne_zero hz0
      nlinarith
  have hneg_not : ¬ (a < 0 ∧ b < 0 ∧ c < 0) := by
    rintro ⟨ha', hb', hc'⟩
    have hx : 0 ≤ x₀ ^ 2 := sq_nonneg x₀
    have hy : 0 ≤ y₀ ^ 2 := sq_nonneg y₀
    have hz : 0 ≤ z₀ ^ 2 := sq_nonneg z₀
    rcases hne with hx0 | hy0 | hz0
    · have : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith
    · have : 0 < y₀ ^ 2 := sq_pos_of_ne_zero hy0
      nlinarith
    · have : 0 < z₀ ^ 2 := sq_pos_of_ne_zero hz0
      nlinarith
  let g : ℕ := Nat.gcd (Int.gcd x₀ y₀) z₀.natAbs
  have hg_pos : 0 < g := by
    dsimp [g]
    by_contra hg0
    have h0 : Nat.gcd (Int.gcd x₀ y₀) z₀.natAbs = 0 := by omega
    rw [Nat.gcd_eq_zero_iff] at h0
    have hz0 : z₀ = 0 := Int.natAbs_eq_zero.mp h0.2
    have hxy0 : Int.gcd x₀ y₀ = 0 := h0.1
    rw [Int.gcd, Nat.gcd_eq_zero_iff] at hxy0
    have hx0 : x₀ = 0 := Int.natAbs_eq_zero.mp hxy0.1
    have hy0 : y₀ = 0 := Int.natAbs_eq_zero.mp hxy0.2
    rcases hne with h | h | h <;> exact h (by assumption)
  have hgxN : g ∣ x₀.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgyN : g ∣ y₀.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgzN : g ∣ z₀.natAbs := Nat.gcd_dvd_right _ _
  obtain ⟨x, hx⟩ := Int.natCast_dvd.mpr hgxN
  obtain ⟨y, hy⟩ := Int.natCast_dvd.mpr hgyN
  obtain ⟨z, hz⟩ := Int.natCast_dvd.mpr hgzN
  have hgZ_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have heq : a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 := by
    have hmul : (g : ℤ) ^ 2 * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2) = 0 := by
      calc
        (g : ℤ) ^ 2 * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2)
            = a * ((g : ℤ) * x) ^ 2 + b * ((g : ℤ) * y) ^ 2 + c * ((g : ℤ) * z) ^ 2 := by ring
        _ = a * x₀ ^ 2 + b * y₀ ^ 2 + c * z₀ ^ 2 := by rw [← hx, ← hy, ← hz]
        _ = 0 := heq₀
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hgZ_ne)
  have hcop_xyz : Nat.Coprime (Int.gcd x y) z.natAbs := by
    have h1 : g * Nat.gcd (Int.gcd x y) z.natAbs = g := by
      have hx' : x₀.natAbs = g * x.natAbs := by
        rw [hx, Int.natAbs_mul, Int.natAbs_natCast]
      have hy' : y₀.natAbs = g * y.natAbs := by
        rw [hy, Int.natAbs_mul, Int.natAbs_natCast]
      have hz' : z₀.natAbs = g * z.natAbs := by
        rw [hz, Int.natAbs_mul, Int.natAbs_natCast]
      change g * Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs =
        Nat.gcd (Nat.gcd x₀.natAbs y₀.natAbs) z₀.natAbs
      rw [hx', hy', hz', ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
    have h2 : Nat.gcd (Int.gcd x y) z.natAbs = 1 :=
      Nat.eq_of_mul_eq_mul_left hg_pos (by simpa [mul_one] using h1)
    exact h2
  have hcop_yzx : Nat.Coprime (Int.gcd y z) x.natAbs := by
    change Nat.gcd (Nat.gcd y.natAbs z.natAbs) x.natAbs = 1
    rw [Nat.gcd_comm _ x.natAbs, ← Nat.gcd_assoc, Nat.gcd_comm x.natAbs y.natAbs]
    simpa [Int.gcd, Nat.gcd_comm] using hcop_xyz.gcd_eq_one
  have hcop_zxy : Nat.Coprime (Int.gcd z x) y.natAbs := by
    change Nat.gcd (Nat.gcd z.natAbs x.natAbs) y.natAbs = 1
    rw [Nat.gcd_comm z.natAbs x.natAbs, Nat.gcd_assoc, Nat.gcd_comm z.natAbs y.natAbs, ← Nat.gcd_assoc]
    exact hcop_xyz.gcd_eq_one
  refine ⟨hpos_not, hneg_not, ?_, ?_, ?_⟩
  · exact forward_div ha hsqa hab hcop_xyz heq
  · exact forward_div hb hsqb hbc hcop_yzx (by linarith)
  · exact forward_div hc hsqc hca hcop_zxy (by linarith)

private def bodyS : Set (Fin 3 → ℝ) :=
  {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 < 2 ∧ |v 2| < 1}

private lemma bodyS_symm : ∀ v ∈ bodyS, -v ∈ bodyS := by
  intro v hv
  simp only [bodyS, Set.mem_ofPred_eq, Pi.neg_apply, neg_sq, abs_neg] at hv ⊢
  exact hv

private lemma bodyS_convex : Convex ℝ bodyS := by
  intro v hv w hw a b ha hb hab
  simp only [bodyS, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv hw ⊢
  constructor
  · have hident :
        (a * v 0 + b * w 0) ^ 2 + (a * v 1 + b * w 1) ^ 2 =
        a * (v 0 ^ 2 + v 1 ^ 2) + b * (w 0 ^ 2 + w 1 ^ 2) -
          a * b * ((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    have hnn : 0 ≤ a * b * ((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2) := by positivity
    have hstrict : a * (v 0 ^ 2 + v 1 ^ 2) + b * (w 0 ^ 2 + w 1 ^ 2) < 2 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith [hw.1]
      · nlinarith [hv.1, hw.1]
    linarith
  · calc
      |a * v 2 + b * w 2| ≤ |a * v 2| + |b * w 2| := abs_add_le _ _
      _ = a * |v 2| + b * |w 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1
          linarith [hw.2]
        · nlinarith [hv.2, hw.2]
      _ = 1 := by linarith

private lemma eight_lt_volume_bodyS :
    (8 : ENNReal) < MeasureTheory.volume bodyS := by
  let B0 : Set (Fin 3 → ℝ) :=
    Set.univ.pi ![Set.Ioo (-1 : ℝ) 1, Set.Ioo (-1 : ℝ) 1, Set.Ioo (-1 : ℝ) 1]
  let B1 : Set (Fin 3 → ℝ) :=
    Set.univ.pi ![Set.Ioo (1 : ℝ) (5 / 4 : ℝ), Set.Ioo (-(3 / 5 : ℝ)) (3 / 5 : ℝ), Set.Ioo (-1 : ℝ) 1]
  have hB0_sub : B0 ⊆ bodyS := by
    intro v hv
    have h0 : v 0 ∈ Set.Ioo (-1 : ℝ) 1 := hv 0 (Set.mem_univ 0)
    have h1 : v 1 ∈ Set.Ioo (-1 : ℝ) 1 := hv 1 (Set.mem_univ 1)
    have h2 : v 2 ∈ Set.Ioo (-1 : ℝ) 1 := hv 2 (Set.mem_univ 2)
    simp only [Set.mem_Ioo] at h0 h1 h2
    simp only [bodyS, Set.mem_ofPred_eq]
    constructor
    · nlinarith
    · exact abs_lt.mpr h2
  have hB1_sub : B1 ⊆ bodyS := by
    intro v hv
    have h0 : v 0 ∈ Set.Ioo (1 : ℝ) (5 / 4 : ℝ) := hv 0 (Set.mem_univ 0)
    have h1 : v 1 ∈ Set.Ioo (-(3 / 5 : ℝ)) (3 / 5 : ℝ) := hv 1 (Set.mem_univ 1)
    have h2 : v 2 ∈ Set.Ioo (-1 : ℝ) 1 := hv 2 (Set.mem_univ 2)
    simp only [Set.mem_Ioo] at h0 h1 h2
    simp only [bodyS, Set.mem_ofPred_eq]
    constructor
    · nlinarith
    · exact abs_lt.mpr h2
  have hdisj : Disjoint B0 B1 := by
    rw [Set.disjoint_left]
    intro v hv0 hv1
    have h0 : v 0 < 1 := (hv0 0 (Set.mem_univ 0)).2
    have h1 : 1 < v 0 := (hv1 0 (Set.mem_univ 0)).1
    linarith
  have hB1_meas : MeasurableSet B1 :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo
  have hvolB0 : MeasureTheory.volume B0 = ENNReal.ofReal 8 := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_three]
    simp [Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hvolB1 : MeasureTheory.volume B1 = ENNReal.ofReal (3 / 5) := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_three]
    simp [Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hlt : ENNReal.ofReal 8 < ENNReal.ofReal 8 + ENNReal.ofReal (3 / 5) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have h8 : (8 : ENNReal) = ENNReal.ofReal 8 := by norm_num
  rw [h8]
  calc
    ENNReal.ofReal 8 < ENNReal.ofReal 8 + ENNReal.ofReal (3 / 5) := hlt
    _ = MeasureTheory.volume B0 + MeasureTheory.volume B1 := by rw [hvolB0, hvolB1]
    _ = MeasureTheory.volume (B0 ∪ B1) := (MeasureTheory.measure_union hdisj hB1_meas).symm
    _ ≤ MeasureTheory.volume bodyS := MeasureTheory.measure_mono (Set.union_subset hB0_sub hB1_sub)

private lemma backward_pos_pos_neg {A B C : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hAB : Nat.Coprime A.natAbs B.natAbs)
    (hBC : Nat.Coprime B.natAbs C.natAbs)
    (hCA : Nat.Coprime C.natAbs A.natAbs)
    (hu : ∃ u : ℤ, A ∣ u ^ 2 - B * C)
    (hv : ∃ v : ℤ, B ∣ v ^ 2 - C * A)
    (hw : ∃ w : ℤ, C ∣ w ^ 2 + A * B) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ A * x ^ 2 + B * y ^ 2 - C * z ^ 2 = 0 := by
  rcases hu with ⟨u, hu⟩
  rcases hv with ⟨v, hv⟩
  rcases hw with ⟨w, hw⟩
  obtain ⟨invB_A, hinvB_A⟩ := exists_inv_mod A B hAB.symm
  obtain ⟨invA_B, hinvA_B⟩ := exists_inv_mod B A hAB
  obtain ⟨invA_C, hinvA_C⟩ := exists_inv_mod C A hCA.symm
  let rA : ℤ := invB_A * u
  let rB : ℤ := invA_B * v
  let rC : ℤ := invA_C * w
  obtain ⟨x₂, hx₂B, hx₂C⟩ := exists_crt B C 0 (rC * A) hBC
  obtain ⟨x₃, hx₃B, hx₃C⟩ := exists_crt B C rB (rC * rA) hBC
  -- Build the upper-triangular integer matrix M with columns v₁ = (BC, 0, 0), v₂ = (x₂, A, 0), v₃ = (x₃, rA, 1)
  let M : Matrix (Fin 3) (Fin 3) ℤ := ![![B * C, x₂, x₃], ![0, A, rA], ![0, 0, 1]]
  have hM_det : M.det = A * B * C := by
    rw [Matrix.det_fin_three]
    simp [M]
    ring
  have hAr : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  let d0 : ℝ := Real.sqrt ((B : ℝ) * (C : ℝ))
  let d1 : ℝ := Real.sqrt ((C : ℝ) * (A : ℝ))
  let d2 : ℝ := Real.sqrt ((A : ℝ) * (B : ℝ))
  have hd0 : 0 < d0 := Real.sqrt_pos.mpr (mul_pos hBr hCr)
  have hd1 : 0 < d1 := Real.sqrt_pos.mpr (mul_pos hCr hAr)
  have hd2 : 0 < d2 := Real.sqrt_pos.mpr (mul_pos hAr hBr)
  have hd_prod : d0 * d1 * d2 = (A : ℝ) * (B : ℝ) * (C : ℝ) := by
    have hsq : (d0 * d1 * d2) ^ 2 = ((A : ℝ) * (B : ℝ) * (C : ℝ)) ^ 2 := by
      have h0 : d0 ^ 2 = (B : ℝ) * (C : ℝ) := Real.sq_sqrt (by positivity)
      have h1 : d1 ^ 2 = (C : ℝ) * (A : ℝ) := Real.sq_sqrt (by positivity)
      have h2 : d2 ^ 2 = (A : ℝ) * (B : ℝ) := Real.sq_sqrt (by positivity)
      calc
        (d0 * d1 * d2) ^ 2 = d0 ^ 2 * d1 ^ 2 * d2 ^ 2 := by ring
        _ = ((B : ℝ) * (C : ℝ)) * ((C : ℝ) * (A : ℝ)) * ((A : ℝ) * (B : ℝ)) := by rw [h0, h1, h2]
        _ = ((A : ℝ) * (B : ℝ) * (C : ℝ)) ^ 2 := by ring
    nlinarith [mul_pos (mul_pos hd0 hd1) hd2, mul_pos (mul_pos hAr hBr) hCr]
  let MR : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![(B : ℝ) * (C : ℝ), (x₂ : ℝ), (x₃ : ℝ)], ![0, (A : ℝ), (rA : ℝ)], ![0, 0, 1]]
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![d0⁻¹, d1⁻¹, d2⁻¹]
  let Tmat : Matrix (Fin 3) (Fin 3) ℝ := D * MR
  have hMR_det : MR.det = (A : ℝ) * (B : ℝ) * (C : ℝ) := by
    rw [Matrix.det_fin_three]
    simp [MR]
    ring
  have hTmat_det : Tmat.det = 1 := by
    dsimp [Tmat, D]
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, hMR_det]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hne : (A : ℝ) * (B : ℝ) * (C : ℝ) ≠ 0 := by positivity
    calc
      d0⁻¹ * d1⁻¹ * d2⁻¹ * ((A : ℝ) * (B : ℝ) * (C : ℝ))
          = (d0 * d1 * d2)⁻¹ * ((A : ℝ) * (B : ℝ) * (C : ℝ)) := by ring
      _ = ((A : ℝ) * (B : ℝ) * (C : ℝ))⁻¹ * ((A : ℝ) * (B : ℝ) * (C : ℝ)) := by rw [hd_prod]
      _ = 1 := inv_mul_cancel₀ hne
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' Tmat
  have hT_det : LinearMap.det T = 1 := by
    dsimp [T]
    rw [LinearMap.det_toLin']
    exact hTmat_det
  let S : Set (Fin 3 → ℝ) := T ⁻¹' bodyS
  have hS_symm : ∀ v ∈ S, -v ∈ S := fun v hv => by
    change T (-v) ∈ bodyS
    rw [map_neg]
    exact bodyS_symm (T v) hv
  have hS_conv : Convex ℝ S := bodyS_convex.linear_preimage T
  have hvolS : MeasureTheory.volume S = MeasureTheory.volume bodyS := by
    have hpre := MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume
      (f := T) (by rw [hT_det]; norm_num) bodyS
    simp only [hT_det, abs_one, inv_one, ENNReal.ofReal_one, one_mul] at hpre
    exact hpre
  let b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := Pi.basisFun ℝ (Fin 3)
  let L : AddSubgroup (Fin 3 → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : Countable L := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  let F : Set (Fin 3 → ℝ) := ZSpan.fundamentalDomain b
  have hfund : MeasureTheory.IsAddFundamentalDomain L F MeasureTheory.volume :=
    ZSpan.isAddFundamentalDomain' b MeasureTheory.volume
  have hvolF : MeasureTheory.volume F = 1 := by
    change MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1
    rw [ZSpan.fundamentalDomain_pi_basisFun, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp
  have hfinrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  have hmink_cond : MeasureTheory.volume F * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) <
      MeasureTheory.volume S := by
    rw [hvolF, hfinrank, hvolS, one_mul]
    norm_num
    exact eight_lt_volume_bodyS
  obtain ⟨vL, hvL_ne, hvL_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hS_symm hS_conv hmink_cond
  obtain ⟨t, ht⟩ := mem_zspan_pi_basisFun (vL : Fin 3 → ℝ) vL.property
  let x : ℤ := B * C * t 0 + x₂ * t 1 + x₃ * t 2
  let y : ℤ := A * t 1 + rA * t 2
  let z : ℤ := t 2
  have hxyz_ne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hx0, hy0, hz0⟩
    have ht2 : t 2 = 0 := hz0
    have ht1 : t 1 = 0 := by
      have hy0' : A * t 1 + rA * t 2 = 0 := hy0
      rw [ht2] at hy0'
      have : A * t 1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by omega)
    have ht0 : t 0 = 0 := by
      have hx0' : B * C * t 0 + x₂ * t 1 + x₃ * t 2 = 0 := hx0
      rw [ht1, ht2] at hx0'
      have : B * C * t 0 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    apply hvL_ne
    apply Subtype.ext
    funext i
    rw [ht i]
    fin_cases i <;> simp [ht0, ht1, ht2]
  have hT_eval :
      T (vL : Fin 3 → ℝ) 0 = (x : ℝ) / d0 ∧
      T (vL : Fin 3 → ℝ) 1 = (y : ℝ) / d1 ∧
      T (vL : Fin 3 → ℝ) 2 = (z : ℝ) / d2 := by
    have hMRv (i : Fin 3) :
        (MR.mulVec (vL : Fin 3 → ℝ)) i =
          ![(x : ℝ), (y : ℝ), (z : ℝ)] i := by
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, MR, ht, x]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, MR, ht, y]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, MR, ht, z]
    have hTv (i : Fin 3) :
        T (vL : Fin 3 → ℝ) i = (D.mulVec (MR.mulVec (vL : Fin 3 → ℝ))) i := by
      dsimp [T, Tmat]
      exact (congrFun (Matrix.mulVec_mulVec (vL : Fin 3 → ℝ) D MR) i).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hTv 0, Matrix.mulVec_diagonal, hMRv 0]; simp [div_eq_inv_mul]
    · rw [hTv 1, Matrix.mulVec_diagonal, hMRv 1]; simp [div_eq_inv_mul]
    · rw [hTv 2, Matrix.mulVec_diagonal, hMRv 2]; simp [div_eq_inv_mul]
  have hmemS : T (vL : Fin 3 → ℝ) ∈ bodyS := hvL_mem
  have hbound_xy : A * x ^ 2 + B * y ^ 2 < 2 * A * B * C := by
    have h1 : ((x : ℝ) / d0) ^ 2 + ((y : ℝ) / d1) ^ 2 < 2 := by
      rw [← hT_eval.1, ← hT_eval.2.1]
      exact hmemS.1
    have hd0sq : d0 ^ 2 = (B : ℝ) * (C : ℝ) := Real.sq_sqrt (by positivity)
    have hd1sq : d1 ^ 2 = (C : ℝ) * (A : ℝ) := Real.sq_sqrt (by positivity)
    rw [div_pow, div_pow, hd0sq, hd1sq] at h1
    have hmul := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < (A : ℝ) * (B : ℝ) * (C : ℝ) by positivity)
    have hEq : (A : ℝ) * (B : ℝ) * (C : ℝ) *
        ((x : ℝ) ^ 2 / ((B : ℝ) * (C : ℝ)) + (y : ℝ) ^ 2 / ((C : ℝ) * (A : ℝ))) =
        (A : ℝ) * (x : ℝ) ^ 2 + (B : ℝ) * (y : ℝ) ^ 2 := by
      field_simp [hAr.ne', hBr.ne', hCr.ne']
    rw [hEq] at hmul
    have hcast : ((A * x ^ 2 + B * y ^ 2 : ℤ) : ℝ) < ((2 * A * B * C : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  have hbound_z : C * z ^ 2 < A * B * C := by
    have h1 : |(z : ℝ) / d2| < 1 := by
      rw [← hT_eval.2.2]
      exact hmemS.2
    have h2 : ((z : ℝ) / d2) ^ 2 < 1 := by
      have h1' : |(z : ℝ) / d2| < |(1 : ℝ)| := by simpa only [abs_one] using h1
      simpa only [one_pow] using sq_lt_sq.mpr h1'
    have hd2sq : d2 ^ 2 = (A : ℝ) * (B : ℝ) := Real.sq_sqrt (by positivity)
    rw [div_pow, hd2sq] at h2
    have hmul := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < (A : ℝ) * (B : ℝ) * (C : ℝ) by positivity)
    have hEq : (A : ℝ) * (B : ℝ) * (C : ℝ) * ((z : ℝ) ^ 2 / ((A : ℝ) * (B : ℝ))) =
        (C : ℝ) * (z : ℝ) ^ 2 := by
      field_simp [hAr.ne', hBr.ne']
    rw [hEq, mul_one] at hmul
    have hcast : ((C * z ^ 2 : ℤ) : ℝ) < ((A * B * C : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  -- Divisibility by A, B, C
  have hdvdA : A ∣ A * x ^ 2 + B * y ^ 2 - C * z ^ 2 := by
    have hyr : A ∣ y - rA * z := ⟨t 1, by dsimp [y, z]; ring⟩
    have hquad : A ∣ B * rA ^ 2 - C := by
      have h1 : A ∣ (B * invB_A - 1) * (B * invB_A + 1) * u ^ 2 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hinvB_A _) _
      have hid : B * (B * rA ^ 2 - C) =
          (B * invB_A - 1) * (B * invB_A + 1) * u ^ 2 + (u ^ 2 - B * C) := by
        dsimp [rA]; ring
      have hBmul : A ∣ B * (B * rA ^ 2 - C) := by
        rw [hid]
        exact dvd_add h1 hu
      exact (Int.natAbs_dvd_natAbs.mp
        (hAB.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hBmul)))
    have h1 : A ∣ A * x ^ 2 := dvd_mul_right A _
    have h2 : A ∣ B * (y - rA * z) * (y + rA * z) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hyr _) _
    have h3 : A ∣ (B * rA ^ 2 - C) * z ^ 2 := dvd_mul_of_dvd_left hquad _
    have hid : A * x ^ 2 + B * y ^ 2 - C * z ^ 2 =
        A * x ^ 2 + B * (y - rA * z) * (y + rA * z) + (B * rA ^ 2 - C) * z ^ 2 := by ring
    rw [hid]
    exact dvd_add (dvd_add h1 h2) h3
  have hdvdB : B ∣ A * x ^ 2 + B * y ^ 2 - C * z ^ 2 := by
    have hxr : B ∣ x - rB * z := by
      rcases hx₂B with ⟨k₂, hk₂⟩
      rcases hx₃B with ⟨k₃, hk₃⟩
      refine ⟨C * t 0 + k₂ * t 1 + k₃ * t 2, ?_⟩
      dsimp [x, z]
      have hx2' : x₂ = B * k₂ := by linarith
      have hx3' : x₃ = rB + B * k₃ := by linarith
      rw [hx2', hx3']; ring
    have hquad : B ∣ A * rB ^ 2 - C := by
      have h1 : B ∣ (A * invA_B - 1) * (A * invA_B + 1) * v ^ 2 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hinvA_B _) _
      have hid : A * (A * rB ^ 2 - C) =
          (A * invA_B - 1) * (A * invA_B + 1) * v ^ 2 + (v ^ 2 - C * A) := by
        dsimp [rB]; ring
      have hAmul : B ∣ A * (A * rB ^ 2 - C) := by
        rw [hid]
        exact dvd_add h1 hv
      exact (Int.natAbs_dvd_natAbs.mp
        (hAB.symm.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hAmul)))
    have h1 : B ∣ B * y ^ 2 := dvd_mul_right B _
    have h2 : B ∣ A * (x - rB * z) * (x + rB * z) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxr _) _
    have h3 : B ∣ (A * rB ^ 2 - C) * z ^ 2 := dvd_mul_of_dvd_left hquad _
    have hid : A * x ^ 2 + B * y ^ 2 - C * z ^ 2 =
        B * y ^ 2 + A * (x - rB * z) * (x + rB * z) + (A * rB ^ 2 - C) * z ^ 2 := by ring
    rw [hid]
    exact dvd_add (dvd_add h1 h2) h3
  have hdvdC : C ∣ A * x ^ 2 + B * y ^ 2 - C * z ^ 2 := by
    have hxr : C ∣ x - rC * y := by
      rcases hx₂C with ⟨k₂, hk₂⟩
      rcases hx₃C with ⟨k₃, hk₃⟩
      refine ⟨B * t 0 + k₂ * t 1 + k₃ * t 2, ?_⟩
      dsimp [x, y]
      have hx2' : x₂ = rC * A + C * k₂ := by linarith
      have hx3' : x₃ = rC * rA + C * k₃ := by linarith
      rw [hx2', hx3']; ring
    have hquad : C ∣ A * rC ^ 2 + B := by
      have h1 : C ∣ (A * invA_C - 1) * (A * invA_C + 1) * w ^ 2 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hinvA_C _) _
      have hid : A * (A * rC ^ 2 + B) =
          (A * invA_C - 1) * (A * invA_C + 1) * w ^ 2 + (w ^ 2 + A * B) := by
        dsimp [rC]; ring
      have hAmul : C ∣ A * (A * rC ^ 2 + B) := by
        rw [hid]
        exact dvd_add h1 hw
      exact (Int.natAbs_dvd_natAbs.mp
        (hCA.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hAmul)))
    have h1 : C ∣ C * z ^ 2 := dvd_mul_right C _
    have h2 : C ∣ A * (x - rC * y) * (x + rC * y) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxr _) _
    have h3 : C ∣ (A * rC ^ 2 + B) * y ^ 2 := dvd_mul_of_dvd_left hquad _
    have hid : A * x ^ 2 + B * y ^ 2 - C * z ^ 2 =
        A * (x - rC * y) * (x + rC * y) + (A * rC ^ 2 + B) * y ^ 2 - C * z ^ 2 := by ring
    rw [hid]
    exact dvd_sub (dvd_add h2 h3) h1
  have hdvdAB : A * B ∣ A * x ^ 2 + B * y ^ 2 - C * z ^ 2 := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_mul]
    exact hAB.mul_dvd_of_dvd_of_dvd
      (Int.natAbs_dvd_natAbs.mpr hdvdA) (Int.natAbs_dvd_natAbs.mpr hdvdB)
  have hdvdABC : A * B * C ∣ A * x ^ 2 + B * y ^ 2 - C * z ^ 2 := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_mul, Int.natAbs_mul]
    have hAB_C : Nat.Coprime (A.natAbs * B.natAbs) C.natAbs :=
      Nat.Coprime.mul_left hCA.symm hBC
    exact hAB_C.mul_dvd_of_dvd_of_dvd
      (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvdAB)
      (Int.natAbs_dvd_natAbs.mpr hdvdC)
  rcases hdvdABC with ⟨k, hk⟩
  have hlo : -(A * B * C) < A * x ^ 2 + B * y ^ 2 - C * z ^ 2 := by
    have : 0 ≤ A * x ^ 2 + B * y ^ 2 := by positivity
    linarith
  have hhi : A * x ^ 2 + B * y ^ 2 - C * z ^ 2 < 2 * (A * B * C) := by
    have : 0 ≤ C * z ^ 2 := by positivity
    linarith
  have hk_cases : k = 0 ∨ k = 1 := by
    have hABC_pos : 0 < A * B * C := by positivity
    have hk_gt : -1 < k := by nlinarith
    have hk_lt : k < 2 := by nlinarith
    omega
  rcases hk_cases with rfl | rfl
  · refine ⟨x, y, z, hxyz_ne, ?_⟩
    linarith
  · refine ⟨x * z + B * y, y * z - A * x, z ^ 2 + A * B, ?_, ?_⟩
    · right; right
      have : 0 < A * B := by positivity
      have : 0 ≤ z ^ 2 := sq_nonneg z
      linarith
    · have hval : A * x ^ 2 + B * y ^ 2 = C * (z ^ 2 + A * B) := by linarith
      calc
        A * (x * z + B * y) ^ 2 + B * (y * z - A * x) ^ 2 - C * (z ^ 2 + A * B) ^ 2
            = (A * x ^ 2 + B * y ^ 2) * (z ^ 2 + A * B) - C * (z ^ 2 + A * B) ^ 2 := by ring
        _ = C * (z ^ 2 + A * B) * (z ^ 2 + A * B) - C * (z ^ 2 + A * B) ^ 2 := by rw [hval]
        _ = 0 := by ring

private lemma backward_dir {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : Nat.Coprime a.natAbs b.natAbs)
    (hbc : Nat.Coprime b.natAbs c.natAbs)
    (hca : Nat.Coprime c.natAbs a.natAbs)
    (hnotpos : ¬ (0 < a ∧ 0 < b ∧ 0 < c))
    (hnotneg : ¬ (a < 0 ∧ b < 0 ∧ c < 0))
    (hu : ∃ u : ℤ, a ∣ u ^ 2 + b * c)
    (hv : ∃ v : ℤ, b ∣ v ^ 2 + c * a)
    (hw : ∃ w : ℤ, c ∣ w ^ 2 + a * b) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 := by
  have solve_two_pos : ∀ {a₁ b₁ c₁ : ℤ},
      0 < a₁ → 0 < b₁ → c₁ < 0 →
      Nat.Coprime a₁.natAbs b₁.natAbs →
      Nat.Coprime b₁.natAbs c₁.natAbs →
      Nat.Coprime c₁.natAbs a₁.natAbs →
      (∃ u : ℤ, a₁ ∣ u ^ 2 + b₁ * c₁) →
      (∃ v : ℤ, b₁ ∣ v ^ 2 + c₁ * a₁) →
      (∃ w : ℤ, c₁ ∣ w ^ 2 + a₁ * b₁) →
      ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a₁ * x ^ 2 + b₁ * y ^ 2 + c₁ * z ^ 2 = 0 := by
    intro a₁ b₁ c₁ ha₁ hb₁ hc₁ hab₁ hbc₁ hca₁ hu₁ hv₁ hw₁
    have hCpos : 0 < -c₁ := by omega
    have hbc' : Nat.Coprime b₁.natAbs (-c₁).natAbs := by simpa [Int.natAbs_neg] using hbc₁
    have hca' : Nat.Coprime (-c₁).natAbs a₁.natAbs := by simpa [Int.natAbs_neg] using hca₁
    obtain ⟨x, y, z, hne, heq⟩ := backward_pos_pos_neg ha₁ hb₁ hCpos hab₁ hbc' hca'
      (by rcases hu₁ with ⟨u, hu'⟩; exact ⟨u, by simpa [mul_neg, sub_eq_add_neg] using hu'⟩)
      (by rcases hv₁ with ⟨v, hv'⟩; exact ⟨v, by simpa [neg_mul, sub_eq_add_neg] using hv'⟩)
      (by rcases hw₁ with ⟨w, hw'⟩; exact ⟨w, neg_dvd.mpr hw'⟩)
    exact ⟨x, y, z, hne, by linarith⟩
  rcases lt_or_gt_of_ne ha with ha' | ha' <;>
  rcases lt_or_gt_of_ne hb with hb' | hb' <;>
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · exact absurd ⟨ha', hb', hc'⟩ hnotneg
  · -- a < 0, b < 0, c > 0 -> negate all: -a > 0, -b > 0, -c < 0
    obtain ⟨x, y, z, hne, heq⟩ := solve_two_pos (a₁ := -a) (b₁ := -b) (c₁ := -c)
      (by omega) (by omega) (by omega)
      (by simpa [Int.natAbs_neg] using hab)
      (by simpa [Int.natAbs_neg] using hbc)
      (by simpa [Int.natAbs_neg] using hca)
      (by rcases hu with ⟨u, h⟩; exact ⟨u, neg_dvd.mpr (by simpa [neg_mul, mul_neg] using h)⟩)
      (by rcases hv with ⟨v, h⟩; exact ⟨v, neg_dvd.mpr (by simpa [neg_mul, mul_neg] using h)⟩)
      (by rcases hw with ⟨w, h⟩; exact ⟨w, neg_dvd.mpr (by simpa [neg_mul, mul_neg] using h)⟩)
    exact ⟨x, y, z, hne, by linarith⟩
  · -- a < 0, b > 0, c < 0 -> negate: -a > 0, -c > 0, -b < 0
    obtain ⟨x, z, y, hne, heq⟩ := solve_two_pos (a₁ := -a) (b₁ := -c) (c₁ := -b)
      (by omega) (by omega) (by omega)
      (by simpa [Int.natAbs_neg] using hca.symm)
      (by simpa [Int.natAbs_neg] using hbc.symm)
      (by simpa [Int.natAbs_neg] using hab.symm)
      (by rcases hu with ⟨u, h⟩; exact ⟨u, neg_dvd.mpr (by simpa [neg_mul, mul_neg, mul_comm] using h)⟩)
      (by rcases hw with ⟨w, h⟩; exact ⟨w, neg_dvd.mpr (by simpa [neg_mul, mul_neg, mul_comm] using h)⟩)
      (by rcases hv with ⟨v, h⟩; exact ⟨v, neg_dvd.mpr (by simpa [neg_mul, mul_neg, mul_comm] using h)⟩)
    exact ⟨x, y, z, by tauto, by linarith⟩
  · -- a < 0, b > 0, c > 0 -> permute (b, c, a)
    obtain ⟨y, z, x, hne, heq⟩ := solve_two_pos (a₁ := b) (b₁ := c) (c₁ := a)
      hb' hc' ha' hbc hca hab hv hw hu
    exact ⟨x, y, z, by tauto, by linarith⟩
  · -- a > 0, b < 0, c < 0 -> negate & permute (-b, -c, -a)
    obtain ⟨y, z, x, hne, heq⟩ := solve_two_pos (a₁ := -b) (b₁ := -c) (c₁ := -a)
      (by omega) (by omega) (by omega)
      (by simpa [Int.natAbs_neg] using hbc)
      (by simpa [Int.natAbs_neg] using hca)
      (by simpa [Int.natAbs_neg] using hab)
      (by rcases hv with ⟨v, h⟩; exact ⟨v, neg_dvd.mpr (by simpa [neg_mul, mul_neg] using h)⟩)
      (by rcases hw with ⟨w, h⟩; exact ⟨w, neg_dvd.mpr (by simpa [neg_mul, mul_neg] using h)⟩)
      (by rcases hu with ⟨u, h⟩; exact ⟨u, neg_dvd.mpr (by simpa [neg_mul, mul_neg] using h)⟩)
    exact ⟨x, y, z, by tauto, by linarith⟩
  · -- a > 0, b < 0, c > 0 -> permute (a, c, b)
    obtain ⟨x, z, y, hne, heq⟩ := solve_two_pos (a₁ := a) (b₁ := c) (c₁ := b)
      ha' hc' hb' hca.symm hbc.symm hab.symm
      (by rcases hu with ⟨u, h⟩; exact ⟨u, by simpa [mul_comm] using h⟩)
      (by rcases hw with ⟨w, h⟩; exact ⟨w, by simpa [mul_comm] using h⟩)
      (by rcases hv with ⟨v, h⟩; exact ⟨v, by simpa [mul_comm] using h⟩)
    exact ⟨x, y, z, by tauto, by linarith⟩
  · -- a > 0, b > 0, c < 0
    exact solve_two_pos ha' hb' hc' hab hbc hca hu hv hw
  · exact absurd ⟨ha', hb', hc'⟩ hnotpos

private theorem main_thm :
    ∀ (a b c : ℤ),
      a ≠ 0 → b ≠ 0 → c ≠ 0 →
      Squarefree a → Squarefree b → Squarefree c →
      Nat.Coprime a.natAbs b.natAbs → Nat.Coprime b.natAbs c.natAbs → Nat.Coprime c.natAbs a.natAbs →
      ((∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) ↔
       (¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0) ∧
        (∃ u : ℤ, a ∣ u ^ 2 + b * c) ∧
        (∃ v : ℤ, b ∣ v ^ 2 + c * a) ∧
        (∃ w : ℤ, c ∣ w ^ 2 + a * b))) := by
  intro a b c ha hb hc hsqa hsqb hsqc hab hbc hca
  constructor
  · exact forward_dir ha hb hc hsqa hsqb hsqc hab hbc hca
  · rintro ⟨hnp, hnn, hu, hv, hw⟩
    exact backward_dir ha hb hc hab hbc hca hnp hnn hu hv hw

end Legendre1785

theorem Conjectures.Goldbach.Legendre1785TernaryQuadraticLocalGlobal : (letI := Classical.propDecidable;
∀ (a b c : ℤ),
  a ≠ 0 → b ≠ 0 → c ≠ 0 →
  Squarefree a → Squarefree b → Squarefree c →
  Nat.Coprime a.natAbs b.natAbs → Nat.Coprime b.natAbs c.natAbs → Nat.Coprime c.natAbs a.natAbs →
  ((∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) ↔
   (¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0) ∧
    (∃ u : ℤ, a ∣ u ^ 2 + b * c) ∧
    (∃ v : ℤ, b ∣ v ^ 2 + c * a) ∧
    (∃ w : ℤ, c ∣ w ^ 2 + a * b)))) :=
  Legendre1785.main_thm
