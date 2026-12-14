import Mathlib
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Arithmetic
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Torus
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Shared
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Lattice

namespace QGold5Mitsui

open scoped BigOperators Classical
open Complex Real Finset

noncomputable section

/-! ### Section 1: Quotient ring `QMod d`, finiteness, cardinality, and totient -/

/-- The quotient ring `QGold / (d)`. -/
abbrev QMod (d : QGold) := QGold ⧸ Ideal.span ({d} : Set QGold)

/-- Canonical ring homomorphism `QGold →+* QMod d`. -/
def qModMk (d : QGold) : QGold →+* QMod d :=
  Ideal.Quotient.mk (Ideal.span ({d} : Set QGold))

lemma qModMk_surjective (d : QGold) : Function.Surjective (qModMk d) :=
  Ideal.Quotient.mk_surjective

lemma qModMk_eq_iff {d x y : QGold} : qModMk d x = qModMk d y ↔ d ∣ x - y := by
  rw [qModMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma qModMk_eq_zero_iff {d x : QGold} : qModMk d x = 0 ↔ d ∣ x := by
  have h := qModMk_eq_iff (d := d) (x := x) (y := 0)
  simpa using h

lemma isUnit_qModMk_iff {d a : QGold} : IsUnit (qModMk d a) ↔ IsCoprime a d := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := qModMk_surjective d (u⁻¹ : (QMod d)ˣ).val
    have hmul : qModMk d (a * b) = qModMk d 1 := by
      rw [map_mul, map_one, hb, ← hu]
      exact u.mul_inv
    rw [qModMk_eq_iff] at hmul
    rcases hmul with ⟨k, hk⟩
    refine ⟨b, -k, ?_⟩
    calc b * a + -k * d = a * b - d * k := by ring
      _ = 1 := by rw [← hk]; ring
  · rintro ⟨b, c, hbc⟩
    refine isUnit_iff_exists_inv.mpr ⟨qModMk d b, ?_⟩
    rw [← map_mul, ← map_one (qModMk d), qModMk_eq_iff]
    refine ⟨-c, ?_⟩
    calc a * b - 1 = -(c * d) := by linear_combination hbc
      _ = d * (-c) := by ring

lemma qMod_subsingleton_of_isUnit {d : QGold} (hd : IsUnit d) : Subsingleton (QMod d) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := qModMk_surjective d x
  obtain ⟨b, rfl⟩ := qModMk_surjective d y
  rw [qModMk_eq_iff]
  exact hd.dvd

lemma dvd_natCast_qnorm (d : QGold) : d ∣ ((qnorm d : ℕ) : QGold) := by
  have hmul : d * star d = (d.norm : QGold) := qgold_mul_star d
  rcases Int.natAbs_eq d.norm with h | h
  · refine ⟨star d, ?_⟩
    have hc : ((qnorm d : ℕ) : QGold) = (d.norm : QGold) := by
      unfold qnorm
      rw [← Int.cast_natCast, ← h]
    rw [hc, hmul]
  · refine ⟨-star d, ?_⟩
    have hc : ((qnorm d : ℕ) : QGold) = -(d.norm : QGold) := by
      unfold qnorm
      have hi : (d.norm.natAbs : ℤ) = -d.norm := by omega
      rw [← Int.cast_natCast, hi, Int.cast_neg]
    rw [hc, mul_neg, hmul]

lemma natCast_dvd_iff {q : ℕ} {x : QGold} :
    (q : QGold) ∣ x ↔ (q : ℤ) ∣ x.re ∧ (q : ℤ) ∣ x.im := by
  constructor
  · rintro ⟨w, hw⟩
    have hre := congrArg QuadraticAlgebra.re hw
    have him := congrArg QuadraticAlgebra.im hw
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_natCast, zero_mul, add_zero, mul_zero] at hre him
    exact ⟨⟨w.re, hre⟩, ⟨w.im, him⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast, mul_zero, zero_mul, add_zero]
      exact ha
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast, mul_zero, zero_mul, add_zero]
      exact hb

lemma finite_qMod {d : QGold} (hd : d ≠ 0) : Finite (QMod d) := by
  set n : ℕ := qnorm d
  have hn : 0 < n := (qnorm_pos_iff d).mpr hd
  have hsurj : Function.Surjective (fun p : Fin n × Fin n => qModMk d ⟨(p.1 : ℤ), (p.2 : ℤ)⟩) := by
    intro x
    obtain ⟨z, rfl⟩ := qModMk_surjective d x
    have h1 : 0 ≤ z.re % (n : ℤ) := Int.emod_nonneg z.re (by exact_mod_cast hn.ne')
    have h2 : z.re % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z.re (by exact_mod_cast hn)
    have h3 : 0 ≤ z.im % (n : ℤ) := Int.emod_nonneg z.im (by exact_mod_cast hn.ne')
    have h4 : z.im % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z.im (by exact_mod_cast hn)
    refine ⟨(⟨(z.re % (n : ℤ)).toNat, by omega⟩,
             ⟨(z.im % (n : ℤ)).toNat, by omega⟩), ?_⟩
    rw [qModMk_eq_iff]
    refine dvd_trans (dvd_natCast_qnorm d) ?_
    rw [natCast_dvd_iff]
    constructor
    · refine ⟨-(z.re / (n : ℤ)), ?_⟩
      simp only [QuadraticAlgebra.re_sub]
      have hdiv := Int.mul_ediv_add_emod z.re (n : ℤ)
      have htn : (((z.re % (n : ℤ)).toNat : ℕ) : ℤ) = z.re % (n : ℤ) := by omega
      change (((z.re % (n : ℤ)).toNat : ℕ) : ℤ) - z.re = (n : ℤ) * -(z.re / (n : ℤ))
      rw [htn]; linear_combination hdiv
    · refine ⟨-(z.im / (n : ℤ)), ?_⟩
      simp only [QuadraticAlgebra.im_sub]
      have hdiv := Int.mul_ediv_add_emod z.im (n : ℤ)
      have htn : (((z.im % (n : ℤ)).toNat : ℕ) : ℤ) = z.im % (n : ℤ) := by omega
      change (((z.im % (n : ℤ)).toNat : ℕ) : ℤ) - z.im = (n : ℤ) * -(z.im / (n : ℤ))
      rw [htn]; linear_combination hdiv
  exact Finite.of_surjective _ hsurj

/-- Fintype instance on `QMod d` for nonzero `d`. -/
def fintypeQMod {d : QGold} (hd : d ≠ 0) : Fintype (QMod d) :=
  @Fintype.ofFinite _ (finite_qMod hd)

/-- Cardinality of `QMod d` equals `qnorm d`, via hyperbolic sector lattice counting. -/
lemma card_qMod {d : QGold} (hd : d ≠ 0) [Fintype (QMod d)] :
    Fintype.card (QMod d) = qnorm d := by
  let C : ℕ := Fintype.card (QMod d)
  let N : ℕ := qnorm d
  let R0 : ℝ := 2 * Real.log phi / Real.sqrt 5
  have hNpos : 0 < N := (qnorm_pos_iff d).mpr hd
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hR0_pos : 0 < R0 := by
    dsimp [R0]; exact div_pos (by linarith [log_phi_pos]) sqrt5_pos
  have hdiff_bound : ∀ X : ℕ,
      |R0 * (X : ℝ) - (C : ℝ) * (R0 * ((X : ℝ) / (N : ℝ)))| ≤
        (40 * Real.sqrt (X : ℝ) + 10) +
        (C : ℝ) * (40 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 10) := by
    intro X
    have hpart : ((qPrimaryBall X).card : ℝ) =
        ∑ a : QMod d, (((qPrimaryBall X).filter (fun z => qModMk d z = a)).card : ℝ) := by
      have hnat : (qPrimaryBall X).card =
          ∑ a : QMod d, ((qPrimaryBall X).filter (fun z => qModMk d z = a)).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise
          (f := qModMk d) (s := qPrimaryBall X) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
      exact_mod_cast hnat
    have hsum_err :
        |((qPrimaryBall X).card : ℝ) - (C : ℝ) * (R0 * ((X : ℝ) / (N : ℝ)))| ≤
        (C : ℝ) * (40 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 10) := by
      have hconst : (C : ℝ) * (R0 * ((X : ℝ) / (N : ℝ))) =
          ∑ _a : QMod d, (R0 * ((X : ℝ) / (N : ℝ))) := by simp [C]
      rw [hpart, hconst, ← Finset.sum_sub_distrib]
      calc |∑ a : QMod d, ((((qPrimaryBall X).filter (fun z => qModMk d z = a)).card : ℝ) -
              R0 * ((X : ℝ) / (N : ℝ)))|
          ≤ ∑ a : QMod d, |(((qPrimaryBall X).filter (fun z => qModMk d z = a)).card : ℝ) -
              R0 * ((X : ℝ) / (N : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : QMod d, (40 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 10) := by
            refine Finset.sum_le_sum fun a _ => ?_
            obtain ⟨r, rfl⟩ := qModMk_surjective d a
            have hfilt : (qPrimaryBall X).filter (fun z => qModMk d z = qModMk d r) =
                (qPrimaryBall X).filter (fun z => d ∣ z - r) := by
              ext z; simp [qModMk_eq_iff]
            rw [hfilt]
            exact card_qPrimaryBall_congruence_approx X hd r
        _ = (C : ℝ) * (40 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 10) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hball := card_qPrimaryBall_approx X
    have htri := abs_sub_le (R0 * (X : ℝ)) ((qPrimaryBall X).card : ℝ) ((C : ℝ) * (R0 * ((X : ℝ) / (N : ℝ))))
    rw [abs_sub_comm (R0 * (X : ℝ)) ((qPrimaryBall X).card : ℝ)] at htri
    linarith
  let M : ℕ := ⌈(1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1)) / R0⌉₊ + 100
  have hbound := hdiff_bound (M ^ 2)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqrt_M2 : Real.sqrt ((M ^ 2 : ℕ) : ℝ) = (M : ℝ) := by
    push_cast; exact Real.sqrt_sq hMpos.le
  have hsqrt_div : Real.sqrt (((M ^ 2 : ℕ) : ℝ) / (N : ℝ)) ≤ (M : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hle : ((M ^ 2 : ℕ) : ℝ) / (N : ℝ) ≤ ((M ^ 2 : ℕ) : ℝ) := div_le_self (Nat.cast_nonneg _) hN1
    exact (Real.sqrt_le_sqrt hle).trans hsqrt_M2.le
  have hlhs :
      |R0 * ((M ^ 2 : ℕ) : ℝ) - (C : ℝ) * (R0 * (((M ^ 2 : ℕ) : ℝ) / (N : ℝ)))| =
      (R0 * (M : ℝ) ^ 2 / (N : ℝ)) * |(N : ℝ) - (C : ℝ)| := by
    have hrew : R0 * ((M ^ 2 : ℕ) : ℝ) - (C : ℝ) * (R0 * (((M ^ 2 : ℕ) : ℝ) / (N : ℝ))) =
        (R0 * (M : ℝ) ^ 2 / (N : ℝ)) * ((N : ℝ) - (C : ℝ)) := by
      push_cast; field_simp [hNposR.ne']
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
  rw [hlhs, hsqrt_M2] at hbound
  have hlt1 : |(N : ℝ) - (C : ℝ)| < 1 := by
    by_contra hge
    push Not at hge
    have h1 : R0 * (M : ℝ) ^ 2 / (N : ℝ) ≤
        (40 * (M : ℝ) + 10) + (C : ℝ) * (40 * (M : ℝ) + 10) := by
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ R0 * (M : ℝ) ^ 2 / (N : ℝ))
      have hrhs : (40 * (M : ℝ) + 10) + (C : ℝ) * (40 * Real.sqrt (((M ^ 2 : ℕ) : ℝ) / (N : ℝ)) + 10) ≤
          (40 * (M : ℝ) + 10) + (C : ℝ) * (40 * (M : ℝ) + 10) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) C]
      linarith
    have h2 : R0 * (M : ℝ) ^ 2 ≤ (N : ℝ) * (((C : ℝ) + 1) * (40 * (M : ℝ) + 10)) := by
      have := (div_le_iff₀ hNposR).mp h1; linarith
    have hMge : 1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1) / R0 < (M : ℝ) := by
      have hceil := Nat.le_ceil ((1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1)) / R0)
      have hcast : (M : ℝ) = (⌈1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1) / R0⌉₊ : ℝ) + 100 := by
        dsimp [M]; push_cast; ring
      linarith
    have hRM : 1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1) < R0 * (M : ℝ) := by
      have := (div_lt_iff₀ hR0_pos).mp hMge; linarith
    have hM100 : (100 : ℝ) ≤ (M : ℝ) := by
      have : 100 ≤ M := by omega
      exact_mod_cast this
    have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hRM2 : 1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1) * (M : ℝ) < R0 * (M : ℝ) ^ 2 := by
      nlinarith [hRM, hMpos]
    have hRHS_lt : (N : ℝ) * (((C : ℝ) + 1) * (40 * (M : ℝ) + 10)) <
        1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1) * (M : ℝ) := by
      have h41 : 40 * (M : ℝ) + 10 ≤ 41 * (M : ℝ) := by linarith
      have hCN : 0 < ((C : ℝ) + 1) := by linarith
      have h1' : (N : ℝ) * (((C : ℝ) + 1) * (40 * (M : ℝ) + 10)) ≤
          (N : ℝ) * (((C : ℝ) + 1) * (41 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h41 hCN.le) hNnn
      have h2' : (N : ℝ) * (((C : ℝ) + 1) * (41 * (M : ℝ))) <
          ((N : ℝ) + 1) * (((C : ℝ) + 1) * (1000 * (M : ℝ))) := by
        have hlt_nm : (N : ℝ) * 41 < ((N : ℝ) + 1) * 1000 := by linarith
        have hpos_cm : 0 < ((C : ℝ) + 1) * (M : ℝ) := mul_pos hCN hMpos
        have := mul_lt_mul_of_pos_right hlt_nm hpos_cm
        linarith
      linarith
    linarith
  have hNC : (N : ℤ) = (C : ℤ) := by
    have h1 : |(N : ℝ) - (C : ℝ)| < 1 := hlt1
    have h2 : |((N : ℤ) - (C : ℤ) : ℤ)| < 1 := by
      have : (((N : ℤ) - (C : ℤ) : ℤ) : ℝ) = (N : ℝ) - (C : ℝ) := by push_cast; ring
      rw [← this] at h1
      exact_mod_cast h1
    rcases abs_lt.mp h2 with ⟨ha, hb⟩
    omega
  exact_mod_cast hNC.symm

/-- Euler totient in `QGold`: cardinality of `(QMod d)ˣ` for nonzero `d`, and `0` for `d = 0`. -/
def qTotient (d : QGold) : ℕ :=
  if hd : d = 0 then 0 else @Fintype.card (QMod d)ˣ (@Fintype.ofFinite _ (by
    have : Finite (QMod d) := finite_qMod hd
    exact Finite.of_injective Units.val Units.val_injective))

lemma card_qMod_units_eq_qTotient {d : QGold} (hd : d ≠ 0) [Fintype (QMod d)ˣ] :
    Fintype.card (QMod d)ˣ = qTotient d := by
  simp only [qTotient, dite_eq_right hd]
  convert Fintype.card_congr (Equiv.refl (QMod d)ˣ)

lemma qTotient_pos {d : QGold} (hd : d ≠ 0) : 0 < qTotient d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient hd]
  exact Fintype.card_pos_iff.mpr ⟨1⟩

lemma qTotient_le_qnorm {d : QGold} (hd : d ≠ 0) : qTotient d ≤ qnorm d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient hd, ← card_qMod hd]
  exact Fintype.card_le_of_injective Units.val Units.val_injective

/-- For rational integers `q ≥ 1`, `qTotient (q : QGold)` matches `qTotientNat q` from `QGold5Shared`. -/
lemma qTotient_natCast {q : ℕ} (hq : 1 ≤ q) : qTotient (q : QGold) = qTotientNat q := by
  have hq0 : (q : QGold) ≠ 0 := by
    intro h
    have := congrArg QuadraticAlgebra.re h
    simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero] at this
    omega
  let _ : Fintype (QMod (q : QGold)) := fintypeQMod hq0
  let _ : Fintype (QMod (q : QGold))ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient hq0]
  unfold qTotientNat
  have hcard_u : Fintype.card (QMod (q : QGold))ˣ =
      (Finset.univ.filter (fun x : QMod (q : QGold) => IsUnit x)).card := by
    refine Finset.card_bij (fun (u : (QMod (q : QGold))ˣ) _ => (u : QMod (q : QGold))) ?_ ?_ ?_
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
    · intro u1 _ u2 _ h; exact Units.ext h
    · intro x hx
      exact ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, (Finset.mem_filter.mp hx).2.unit_spec⟩
  rw [hcard_u]
  symm
  refine Finset.card_bij (fun (p : ℕ × ℕ) _ => qModMk (q : QGold) ⟨(p.1 : ℤ), (p.2 : ℤ)⟩) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hcop⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUnit_qModMk_iff.mpr hcop⟩
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp1).1 with ⟨hp1a, hp1b⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp2).1 with ⟨hp2a, hp2b⟩
    rw [Finset.mem_range] at hp1a hp1b hp2a hp2b
    rw [qModMk_eq_iff, natCast_dvd_iff] at heq
    rcases heq with ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub] at hk1 hk2
    have ha : p1.1 = p2.1 := by
      have h1 : -((q : ℤ)) < (q : ℤ) * k1 := by omega
      have h2 : (q : ℤ) * k1 < (q : ℤ) := by omega
      have hk0 : k1 = 0 := by nlinarith
      rw [hk0, mul_zero] at hk1
      omega
    have hb : p1.2 = p2.2 := by
      have h1 : -((q : ℤ)) < (q : ℤ) * k2 := by omega
      have h2 : (q : ℤ) * k2 < (q : ℤ) := by omega
      have hk0 : k2 = 0 := by nlinarith
      rw [hk0, mul_zero] at hk2
      omega
    exact Prod.ext ha hb
  · intro x hx
    obtain ⟨z, rfl⟩ := qModMk_surjective (q : QGold) x
    have hcop_z : IsCoprime z (q : QGold) := isUnit_qModMk_iff.mp (Finset.mem_filter.mp hx).2
    have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    set r1 : ℕ := (z.re % (q : ℤ)).toNat
    set r2 : ℕ := (z.im % (q : ℤ)).toNat
    have hr1_lt : r1 < q := by
      have := Int.emod_lt_of_pos z.re hq_pos
      have := Int.emod_nonneg z.re hq_pos.ne'
      omega
    have hr2_lt : r2 < q := by
      have := Int.emod_lt_of_pos z.im hq_pos
      have := Int.emod_nonneg z.im hq_pos.ne'
      omega
    have heq : qModMk (q : QGold) ⟨(r1 : ℤ), (r2 : ℤ)⟩ = qModMk (q : QGold) z := by
      rw [qModMk_eq_iff, natCast_dvd_iff]
      constructor
      · refine ⟨-(z.re / (q : ℤ)), ?_⟩
        simp only [QuadraticAlgebra.re_sub]
        have hdiv := Int.mul_ediv_add_emod z.re (q : ℤ)
        have hnn := Int.emod_nonneg z.re hq_pos.ne'
        have hr1_eq : (r1 : ℤ) = z.re % (q : ℤ) := by dsimp [r1]; omega
        change (r1 : ℤ) - z.re = (q : ℤ) * -(z.re / (q : ℤ))
        rw [hr1_eq]; linear_combination hdiv
      · refine ⟨-(z.im / (q : ℤ)), ?_⟩
        simp only [QuadraticAlgebra.im_sub]
        have hdiv := Int.mul_ediv_add_emod z.im (q : ℤ)
        have hnn := Int.emod_nonneg z.im hq_pos.ne'
        have hr2_eq : (r2 : ℤ) = z.im % (q : ℤ) := by dsimp [r2]; omega
        change (r2 : ℤ) - z.im = (q : ℤ) * -(z.im / (q : ℤ))
        rw [hr2_eq]; linear_combination hdiv
    refine ⟨(r1, r2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hr1_lt, Finset.mem_range.mpr hr2_lt⟩, ?_⟩, heq⟩
    rw [← isUnit_qModMk_iff, heq, isUnit_qModMk_iff]
    exact hcop_z

/-! ### Section 2: Reduction maps `qModMap` and surjectivity on units -/

/-- Canonical ring map `QMod d2 →+* QMod d1` whenever `d1 ∣ d2`. -/
def qModMap {d1 d2 : QGold} (h : d1 ∣ d2) : QMod d2 →+* QMod d1 :=
  Ideal.Quotient.lift (Ideal.span ({d2} : Set QGold)) (qModMk d1) (by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    exact qModMk_eq_zero_iff.mpr (dvd_trans h hx))

lemma qModMap_mk {d1 d2 : QGold} (h : d1 ∣ d2) (a : QGold) :
    qModMap h (qModMk d2 a) = qModMk d1 a := rfl

lemma qModMap_surjective {d1 d2 : QGold} (h : d1 ∣ d2) :
    Function.Surjective (qModMap h) := by
  intro y
  obtain ⟨a, rfl⟩ := qModMk_surjective d1 y
  exact ⟨qModMk d2 a, rfl⟩

private lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → QGold} {p : QGold}
    (hp : Prime p) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (isUnit_of_dvd_one hdvd) hp.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

lemma qModUnitsMap_surjective {d1 d2 : QGold} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Surjective (Units.map (qModMap h : QMod d2 →* QMod d1)) := by
  intro u
  obtain ⟨a, ha⟩ := qModMk_surjective d1 (u : QMod d1)
  have ha_cop : IsCoprime a d1 := by
    rw [← isUnit_qModMk_iff, ha]; exact u.isUnit
  let S : Finset QGold := (qPrimeDivisors d2).filter (fun p => ¬ p ∣ d1 ∧ ¬ p ∣ a)
  let k : QGold := ∏ p ∈ S, p
  let b : QGold := a + d1 * k
  have hb_cop : IsCoprime b d2 := by
    let g := EuclideanDomain.gcd b d2
    have hg0 : g ≠ 0 := fun h0 => hd2 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right b d2))
    have hgu : IsUnit g := by
      by_contra hnu
      -- Since QGold is a EuclideanDomain (UFD), nonunit nonzero g has a prime divisor
      have hne_one : ¬ IsUnit g := hnu
      obtain ⟨p0, hp0_irr, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hne_one hg0
      have hp0 : Prime p0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp0_irr
      set p : QGold := toPrimary p0
      have hp_prim : IsPrimary p := toPrimary_isPrimary hp0.ne_zero
      have hp_prime : Prime p := (toPrimary_associated p0).prime_iff.mpr hp0
      have hp_dvd_g : p ∣ g := (toPrimary_associated p0).dvd_iff_dvd_left.mpr hp0_dvd
      have hpb : p ∣ b := dvd_trans hp_dvd_g (EuclideanDomain.gcd_dvd_left b d2)
      have hpd2 : p ∣ d2 := dvd_trans hp_dvd_g (EuclideanDomain.gcd_dvd_right b d2)
      have hp_mem : p ∈ qPrimeDivisors d2 := (mem_qPrimeDivisors hd2).mpr ⟨hp_prim, hp_prime, hpd2⟩
      by_cases hpd1 : p ∣ d1
      · have hpa : p ∣ a := by
          rcases hpb with ⟨r1, hr1⟩
          rcases dvd_mul_of_dvd_left hpd1 k with ⟨r2, hr2⟩
          exact ⟨r1 - r2, by dsimp [b] at hr1; linear_combination hr1 - hr2⟩
        rcases ha_cop with ⟨x, y, hxy⟩
        have hp1 : p ∣ 1 := by
          rw [← hxy]
          exact dvd_add (dvd_mul_of_dvd_right hpa x) (dvd_mul_of_dvd_right hpd1 y)
        exact hp_prime.not_isUnit (isUnit_of_dvd_one hp1)
      · by_cases hpa : p ∣ a
        · have hpdk : p ∣ d1 * k := by
            rcases hpb with ⟨r1, hr1⟩
            rcases hpa with ⟨r2, hr2⟩
            exact ⟨r1 - r2, by dsimp [b] at hr1; linear_combination hr1 - hr2⟩
          rcases hp_prime.dvd_or_dvd hpdk with hd1' | hk'
          · exact hpd1 hd1'
          · obtain ⟨r, hrS, hpr⟩ := prime_dvd_finset_prod hp_prime hk'
            have hr_mem := Finset.mem_filter.mp hrS
            have hr_prime := ((mem_qPrimeDivisors hd2).mp hr_mem.1).2.1
            have hr_prim := ((mem_qPrimeDivisors hd2).mp hr_mem.1).1
            have hass : Associated p r := associated_of_prime_dvd_prime hp_prime hr_prime hpr
            have hpeq : p = r := by
              rw [← toPrimary_eq_of_isPrimary hp_prim, ← toPrimary_eq_of_isPrimary hr_prim,
                toPrimary_eq_iff_associated]
              exact hass
            exact hr_mem.2.2 (hpeq ▸ hpa)
        · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem, hpd1, hpa⟩
          have hpk : p ∣ k := Finset.dvd_prod_of_mem _ hpS
          have hpdk : p ∣ d1 * k := dvd_mul_of_dvd_right hpk d1
          have hpa' : p ∣ a := by
            rcases hpb with ⟨r1, hr1⟩
            rcases hpdk with ⟨r2, hr2⟩
            exact ⟨r1 - r2, by dsimp [b] at hr1; linear_combination hr1 - hr2⟩
          exact hpa hpa'
    rcases hgu with ⟨v, hv⟩
    refine ⟨((v⁻¹ : QGoldˣ) : QGold) * EuclideanDomain.gcdA b d2,
            ((v⁻¹ : QGoldˣ) : QGold) * EuclideanDomain.gcdB b d2, ?_⟩
    have hbez : g = b * EuclideanDomain.gcdA b d2 + d2 * EuclideanDomain.gcdB b d2 :=
      EuclideanDomain.gcd_eq_gcd_ab b d2
    calc ((v⁻¹ : QGoldˣ) : QGold) * EuclideanDomain.gcdA b d2 * b +
          ((v⁻¹ : QGoldˣ) : QGold) * EuclideanDomain.gcdB b d2 * d2
        = ((v⁻¹ : QGoldˣ) : QGold) * g := by rw [hbez]; ring
      _ = ((v⁻¹ : QGoldˣ) : QGold) * (v : QGold) := by rw [hv]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hbu : IsUnit (qModMk d2 b) := isUnit_qModMk_iff.mpr hb_cop
  refine ⟨hbu.unit, Units.ext ?_⟩
  change qModMap h (qModMk d2 b) = (u : QMod d1)
  rw [qModMap_mk, ← ha, qModMk_eq_iff]
  exact ⟨k, by simp [b]⟩

/-! ### Section 3: Multiplicative characters `QChar d`, orthogonality, and conductors -/

/-- Multiplicative characters on `QGold / (d)`. -/
abbrev QChar (d : QGold) := MulChar (QMod d) ℂ

/-- Evaluation of a character on `QGold`. -/
def qCharEval {d : QGold} (χ : QChar d) (z : QGold) : ℂ :=
  χ (qModMk d z)

lemma qCharEval_mul {d : QGold} (χ : QChar d) (x y : QGold) :
    qCharEval χ (x * y) = qCharEval χ x * qCharEval χ y := by
  simp [qCharEval, map_mul]

lemma qCharEval_one {d : QGold} (χ : QChar d) : qCharEval χ 1 = 1 := by
  simp [qCharEval]

lemma qCharEval_eq_zero_of_not_isCoprime {d : QGold} (χ : QChar d) {z : QGold}
    (h : ¬ IsCoprime z d) : qCharEval χ z = 0 :=
  MulChar.map_nonunit χ (fun hu => h (isUnit_qModMk_iff.mp hu))

lemma qCharEval_ne_zero_iff {d : QGold} (χ : QChar d) (z : QGold) :
    qCharEval χ z ≠ 0 ↔ IsCoprime z d := by
  rw [qCharEval, MulChar.apply_ne_zero_iff, isUnit_qModMk_iff]

lemma qCharEval_one_apply {d : QGold} (z : QGold) :
    qCharEval (1 : QChar d) z = if IsCoprime z d then 1 else 0 := by
  by_cases hc : IsCoprime z d
  · rw [if_pos hc]; exact MulChar.one_apply (isUnit_qModMk_iff.mpr hc)
  · rw [if_neg hc]; exact qCharEval_eq_zero_of_not_isCoprime 1 hc

lemma norm_qChar_apply {d : QGold} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    ‖χ x‖ = if IsUnit x then 1 else 0 := by
  have : Finite (QMod d) := finite_qMod hd
  by_cases hu : IsUnit x
  · simp only [hu, ↓reduceIte]
    rcases hu with ⟨u, rfl⟩
    have hpow : χ (u : QMod d) ^ orderOf u = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ (u : QMod d)‖ ^ orderOf u = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hne0 : orderOf u ≠ 0 := (orderOf_pos u).ne'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 : ‖χ (u : QMod d)‖ ^ orderOf u < 1 ^ orderOf u :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) hne0
      simp at hlt1; linarith
    · have hgt1 : 1 ^ orderOf u < ‖χ (u : QMod d)‖ ^ orderOf u :=
        pow_lt_pow_left₀ hgt (by norm_num) hne0
      simp at hgt1; linarith
  · simp [hu, MulChar.map_nonunit χ hu]

lemma norm_qChar_le_one {d : QGold} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    ‖χ x‖ ≤ 1 := by
  rw [norm_qChar_apply hd χ x]; split_ifs <;> norm_num

lemma norm_qCharEval_le_one {d : QGold} (hd : d ≠ 0) (χ : QChar d) (z : QGold) :
    ‖qCharEval χ z‖ ≤ 1 :=
  norm_qChar_le_one hd χ (qModMk d z)

lemma star_qChar_apply {d : QGold} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    starRingEnd ℂ (χ x) = χ⁻¹ x := by
  by_cases hu : IsUnit x
  · have hn : ‖χ x‖ = 1 := by rw [norm_qChar_apply hd χ x]; simp [hu]
    have hmul : starRingEnd ℂ (χ x) * χ x = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
    have hinv : χ⁻¹ x * χ x = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
    have hne : χ x ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    exact mul_right_cancel₀ hne (hmul.trans hinv.symm)
  · rw [MulChar.map_nonunit χ hu, MulChar.map_nonunit χ⁻¹ hu, map_zero]

/-- Fintype instance on `QChar d` for nonzero `d`. -/
def fintypeQChar {d : QGold} (hd : d ≠ 0) : Fintype (QChar d) := by
  haveI : Finite (QMod d) := finite_qMod hd
  exact Fintype.ofFinite _

lemma hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩,
    inferInstance⟩

lemma card_qChar_eq_qTotient {d : QGold} (hd : d ≠ 0) [Fintype (QChar d)] :
    Fintype.card (QChar d) = qTotient d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  have : NeZero (Monoid.exponent (QMod d)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (QMod d)ˣ) := hasEnoughRootsOfUnity_complex _
  rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card, card_qMod_units_eq_qTotient hd]

lemma sum_qChar_apply_eq_zero_of_ne_one {d : QGold} [Fintype (QMod d)]
    {χ : QChar d} (hχ : χ ≠ 1) : ∑ x : QMod d, χ x = 0 :=
  MulChar.sum_eq_zero_of_ne_one hχ

lemma sum_qChar_apply {d : QGold} (hd : d ≠ 0) [Fintype (QChar d)] (a : QMod d) :
    ∑ χ : QChar d, χ a = if a = 1 then (qTotient d : ℂ) else 0 := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  have : NeZero (Monoid.exponent (QMod d)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (QMod d)ˣ) := hasEnoughRootsOfUnity_complex _
  by_cases ha : a = 1
  · subst ha
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte,
      card_qChar_eq_qTotient hd]
  · simp only [ha, ↓reduceIte]
    obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (QMod d) ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl

/-- Second orthogonality relation for characters mod `d`. -/
lemma sum_qChar_eval_orthog {d : QGold} (hd : d ≠ 0) [Fintype (QChar d)]
    {b : QGold} (hb : IsCoprime b d) (x : QGold) :
    ∑ χ : QChar d, starRingEnd ℂ (qCharEval χ b) * qCharEval χ x =
      if qModMk d x = qModMk d b then (qTotient d : ℂ) else 0 := by
  have hbu : IsUnit (qModMk d b) := isUnit_qModMk_iff.mpr hb
  rcases hbu with ⟨u, hu⟩
  have hrew : ∀ χ : QChar d,
      starRingEnd ℂ (qCharEval χ b) * qCharEval χ x =
      χ (((u⁻¹ : (QMod d)ˣ) : QMod d) * qModMk d x) := by
    intro χ
    unfold qCharEval
    rw [star_qChar_apply hd χ _, map_mul, ← hu]
    congr 1
    have hmul : χ (u : QMod d) * χ ((u⁻¹ : (QMod d)ˣ) : QMod d) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hinv : χ (u : QMod d) * χ⁻¹ (u : QMod d) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    exact mul_left_cancel₀ ((MulChar.apply_ne_zero_iff).mpr u.isUnit) (hinv.trans hmul.symm)
  simp_rw [hrew, sum_qChar_apply hd]
  have hiff : ((u⁻¹ : (QMod d)ˣ) : QMod d) * qModMk d x = 1 ↔ qModMk d x = qModMk d b := by
    rw [← hu]
    constructor
    · intro h
      have := congrArg (fun t => (u : QMod d) * t) h
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at this
      exact this
    · intro h; rw [h, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp [hiff]

/-! ### Section 4: Level change, conductors, and primitivity -/

/-- Lift a character mod `d1` to a character mod `d2` when `d1 ∣ d2`. -/
def qChangeLevel {d1 d2 : QGold} (h : d1 ∣ d2) (χ : QChar d1) : QChar d2 :=
  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (qModMap h : QMod d2 →* QMod d1)))

lemma qChangeLevel_apply_of_isUnit {d1 d2 : QGold} (h : d1 ∣ d2) (χ : QChar d1)
    {x : QMod d2} (hx : IsUnit x) :
    qChangeLevel h χ x = χ (qModMap h x) := by
  rcases hx with ⟨u, rfl⟩
  unfold qChangeLevel
  rw [MulChar.ofUnitHom_coe]
  simp

lemma qChangeLevel_eval_of_isCoprime {d1 d2 : QGold} (h : d1 ∣ d2) (χ : QChar d1)
    {a : QGold} (ha : IsCoprime a d2) :
    qCharEval (qChangeLevel h χ) a = qCharEval χ a := by
  unfold qCharEval
  rw [qChangeLevel_apply_of_isUnit h χ (isUnit_qModMk_iff.mpr ha), qModMap_mk]

lemma qChangeLevel_one {d1 d2 : QGold} (h : d1 ∣ d2) :
    qChangeLevel h (1 : QChar d1) = (1 : QChar d2) := by
  ext u
  have hx1 : IsUnit (qModMap h (u : QMod d2)) := u.isUnit.map (qModMap h : QMod d2 →* QMod d1)
  rw [qChangeLevel_apply_of_isUnit h 1 u.isUnit, MulChar.one_apply hx1, MulChar.one_apply u.isUnit]

lemma qChangeLevel_mul {d1 d2 : QGold} (h : d1 ∣ d2) (χ1 χ2 : QChar d1) :
    qChangeLevel h (χ1 * χ2) = qChangeLevel h χ1 * qChangeLevel h χ2 := by
  ext u
  rw [MulChar.mul_apply, qChangeLevel_apply_of_isUnit h _ u.isUnit,
    qChangeLevel_apply_of_isUnit h _ u.isUnit, qChangeLevel_apply_of_isUnit h _ u.isUnit,
    MulChar.mul_apply]

lemma qChangeLevel_self {d : QGold} (χ : QChar d) :
    qChangeLevel (dvd_refl d) χ = χ := by
  ext u
  rw [qChangeLevel_apply_of_isUnit (dvd_refl d) χ u.isUnit]
  obtain ⟨a, ha⟩ := qModMk_surjective d (u : QMod d)
  rw [← ha, qModMap_mk]

lemma qChangeLevel_trans {d1 d2 d3 : QGold} (h12 : d1 ∣ d2) (h23 : d2 ∣ d3) (χ : QChar d1) :
    qChangeLevel h23 (qChangeLevel h12 χ) = qChangeLevel (dvd_trans h12 h23) χ := by
  ext u
  have hx2 : IsUnit (qModMap h23 (u : QMod d3)) := u.isUnit.map (qModMap h23 : QMod d3 →* QMod d2)
  rw [qChangeLevel_apply_of_isUnit h23 _ u.isUnit,
    qChangeLevel_apply_of_isUnit h12 _ hx2,
    qChangeLevel_apply_of_isUnit (dvd_trans h12 h23) _ u.isUnit]
  obtain ⟨a, ha⟩ := qModMk_surjective d3 (u : QMod d3)
  rw [← ha, qModMap_mk, qModMap_mk, qModMap_mk]

lemma qChangeLevel_injective {d1 d2 : QGold} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Injective (qChangeLevel h) := by
  intro χ1 χ2 heq
  ext v
  obtain ⟨u, hu⟩ := qModUnitsMap_surjective hd2 h v
  have h1 := congrArg (fun (η : QChar d2) => η (u : QMod d2)) heq
  rw [qChangeLevel_apply_of_isUnit h χ1 u.isUnit, qChangeLevel_apply_of_isUnit h χ2 u.isUnit] at h1
  have hv : qModMap h (u : QMod d2) = (v : QMod d1) := congrArg Units.val hu
  rwa [hv] at h1

/-- `χ mod d` factors through `e` if `e ∣ d` and `χ = qChangeLevel h ψ` for some `ψ mod e`. -/
def qFactorsThrough {d : QGold} (χ : QChar d) (e : QGold) : Prop :=
  ∃ h : e ∣ d, ∃ ψ : QChar e, χ = qChangeLevel h ψ

/-- A character `χ mod d` is primitive iff `d` is primary and `χ` factors through no proper divisor. -/
def qIsPrimitive {d : QGold} (χ : QChar d) : Prop :=
  IsPrimary d ∧ ∀ e ∈ qDivisors d, qFactorsThrough χ e → e = d

/-- Set of primary divisors of `d` through which `χ` factors. -/
def qConductorCandidates {d : QGold} (χ : QChar d) : Finset QGold :=
  (qDivisors d).filter (fun e => qFactorsThrough χ e)

lemma toPrimary_mem_qConductorCandidates {d : QGold} (hd : d ≠ 0) (χ : QChar d) :
    toPrimary d ∈ qConductorCandidates χ := by
  have h1 : toPrimary d ∣ d := (toPrimary_associated d).dvd_iff_dvd_left.mpr (dvd_refl d)
  have h2 : d ∣ toPrimary d := (toPrimary_associated d).dvd_iff_dvd_right.mpr (dvd_refl d)
  refine Finset.mem_filter.mpr ⟨(mem_qDivisors hd).mpr ⟨toPrimary_isPrimary hd, h1⟩, h1, qChangeLevel h2 χ, ?_⟩
  rw [qChangeLevel_trans h2 h1, qChangeLevel_self]

/-- Minimal-norm primary conductor of `χ mod d`. -/
def qConductor {d : QGold} (hd : d ≠ 0) (χ : QChar d) : QGold :=
  ((qConductorCandidates χ).exists_min_image qnorm
    ⟨toPrimary d, toPrimary_mem_qConductorCandidates hd χ⟩).choose

lemma qConductor_mem_qDivisors {d : QGold} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ∈ qDivisors d :=
  (Finset.mem_filter.mp ((qConductorCandidates χ).exists_min_image qnorm
    ⟨toPrimary d, toPrimary_mem_qConductorCandidates hd χ⟩).choose_spec.1).1

lemma qConductor_isPrimary {d : QGold} (hd : d ≠ 0) (χ : QChar d) :
    IsPrimary (qConductor hd χ) :=
  ((mem_qDivisors hd).mp (qConductor_mem_qDivisors hd χ)).1

lemma qConductor_ne_zero {d : QGold} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ≠ 0 :=
  (qConductor_isPrimary hd χ).ne_zero

lemma qConductor_dvd {d : QGold} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ∣ d :=
  ((mem_qDivisors hd).mp (qConductor_mem_qDivisors hd χ)).2

lemma qConductor_factorsThrough {d : QGold} (hd : d ≠ 0) (χ : QChar d) :
    qFactorsThrough χ (qConductor hd χ) :=
  (Finset.mem_filter.mp ((qConductorCandidates χ).exists_min_image qnorm
    ⟨toPrimary d, toPrimary_mem_qConductorCandidates hd χ⟩).choose_spec.1).2

lemma qConductor_qnorm_min {d : QGold} (hd : d ≠ 0) (χ : QChar d)
    {e : QGold} (he : e ∈ qDivisors d) (hfac : qFactorsThrough χ e) :
    qnorm (qConductor hd χ) ≤ qnorm e :=
  ((qConductorCandidates χ).exists_min_image qnorm
    ⟨toPrimary d, toPrimary_mem_qConductorCandidates hd χ⟩).choose_spec.2 e
    (Finset.mem_filter.mpr ⟨he, hfac⟩)

/-- The primitive character mod `qConductor hd χ` inducing `χ`. -/
def qPrimitiveChar {d : QGold} (hd : d ≠ 0) (χ : QChar d) : QChar (qConductor hd χ) :=
  (qConductor_factorsThrough hd χ).2.choose

lemma eq_qChangeLevel_qPrimitiveChar {d : QGold} (hd : d ≠ 0) (χ : QChar d) :
    χ = qChangeLevel (qConductor_dvd hd χ) (qPrimitiveChar hd χ) :=
  (qConductor_factorsThrough hd χ).2.choose_spec

lemma qPrimitiveChar_isPrimitive {d : QGold} (hd : d ≠ 0) (χ : QChar d) :
    qIsPrimitive (qPrimitiveChar hd χ) := by
  refine ⟨qConductor_isPrimary hd χ, fun e he hfac => ?_⟩
  rcases hfac with ⟨hef, ψ, hψ⟩
  have hfd : qConductor hd χ ∣ d := qConductor_dvd hd χ
  have hed : e ∣ d := dvd_trans hef hfd
  have he_prim : IsPrimary e := ((mem_qDivisors (qConductor_ne_zero hd χ)).mp he).1
  have he_div_d : e ∈ qDivisors d := (mem_qDivisors hd).mpr ⟨he_prim, hed⟩
  have hfac_d : qFactorsThrough χ e := by
    refine ⟨hed, ψ, ?_⟩
    rw [eq_qChangeLevel_qPrimitiveChar hd χ, hψ, qChangeLevel_trans hef hfd]
  have hmin : qnorm (qConductor hd χ) ≤ qnorm e := qConductor_qnorm_min hd χ he_div_d hfac_d
  have hle : qnorm e ≤ qnorm (qConductor hd χ) :=
    Nat.le_of_dvd ((qnorm_pos_iff _).mpr (qConductor_ne_zero hd χ)) (qnorm_dvd_of_dvd hef)
  have heq_qn : qnorm e = qnorm (qConductor hd χ) := le_antisymm hle hmin
  obtain ⟨k, hk⟩ := hef
  have hqnk : qnorm k = 1 := by
    have h1 := congrArg qnorm hk
    rw [qnorm_mul, heq_qn] at h1
    have hpos : 0 < qnorm (qConductor hd χ) := (qnorm_pos_iff _).mpr (qConductor_ne_zero hd χ)
    nlinarith
  rcases (qnorm_eq_one_iff k).mp hqnk with ⟨u, rfl⟩
  rw [← toPrimary_eq_of_isPrimary he_prim, ← toPrimary_eq_of_isPrimary (qConductor_isPrimary hd χ),
    toPrimary_eq_iff_associated]
  exact ⟨u, hk.symm⟩

lemma qPrimitiveChar_eval_of_isCoprime {d : QGold} (hd : d ≠ 0) (χ : QChar d)
    {a : QGold} (ha : IsCoprime a d) :
    qCharEval χ a = qCharEval (qPrimitiveChar hd χ) a := by
  conv_lhs => rw [eq_qChangeLevel_qPrimitiveChar hd χ]
  exact qChangeLevel_eval_of_isCoprime (qConductor_dvd hd χ) (qPrimitiveChar hd χ) ha

lemma qPrimitiveChar_ne_one {d : QGold} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1) :
    qPrimitiveChar hd χ ≠ 1 := by
  intro h1
  apply hχ
  rw [eq_qChangeLevel_qPrimitiveChar hd χ, h1, qChangeLevel_one]

/-! ### Section 5: Order of `epsUnit`, `charAngle`, and Hecke Grössencharaktere `psiChar` -/

/-- The unit `epsUnit` viewed in `(QMod d)ˣ`. -/
def epsModUnit (d : QGold) : (QMod d)ˣ :=
  (isUnit_epsUnit.map (qModMk d : QGold →* QMod d)).unit

lemma epsModUnit_val (d : QGold) : (epsModUnit d : QMod d) = qModMk d epsUnit :=
  (isUnit_epsUnit.map (qModMk d : QGold →* QMod d)).unit_spec

/-- Multiplicative order of `epsUnit` in `(QMod d)ˣ`. -/
def epsOrder (d : QGold) : ℕ := orderOf (epsModUnit d)

lemma epsOrder_pos {d : QGold} (hd : d ≠ 0) : 0 < epsOrder d := by
  have : Finite (QMod d) := finite_qMod hd
  have : Finite (QMod d)ˣ := Finite.of_injective Units.val Units.val_injective
  exact orderOf_pos (epsModUnit d)

lemma qCharEval_epsUnit_pow_epsOrder {d : QGold} (χ : QChar d) :
    qCharEval χ epsUnit ^ epsOrder d = 1 := by
  unfold qCharEval epsOrder
  rw [← epsModUnit_val d, ← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
    Units.val_one, map_one]

/-- Every `e`-th root of unity in `ℂ` (`e > 0`) equals `exp(2πi k / e)` for a unique `k < e`. -/
lemma exists_unique_root_angle {w : ℂ} {e : ℕ} (he : 0 < e) (hw : w ^ e = 1) :
    ∃! k : ℕ, k < e ∧ Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / (e : ℝ))) = w := by
  have hw_norm : ‖w‖ = 1 := by
    have hnp : ‖w‖ ^ e = 1 := by rw [← norm_pow, hw, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_left₀ hlt (norm_nonneg _) he.ne'; simp at this; linarith
    · have := pow_lt_pow_left₀ hgt (by norm_num) he.ne'; simp at this; linarith
  have hw_exp : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw_norm, Complex.ofReal_one, one_mul] at this
  have hexp1 : Complex.exp ((e : ℂ) * ((Complex.arg w : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, hw_exp, hw]
  rw [Complex.exp_eq_one_iff] at hexp1
  rcases hexp1 with ⟨j, hj⟩
  set k : ℕ := (j % (e : ℤ)).toNat
  have hk_lt : k < e := by
    have h1 := Int.emod_lt_of_pos j (by exact_mod_cast he : (0 : ℤ) < (e : ℤ))
    have h2 := Int.emod_nonneg j (by exact_mod_cast he.ne' : (e : ℤ) ≠ 0)
    omega
  have hk_eq : (k : ℤ) = j % (e : ℤ) := by
    have h2 := Int.emod_nonneg j (by exact_mod_cast he.ne' : (e : ℤ) ≠ 0)
    dsimp [k]; omega
  have he_ne : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hk_exp : Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / (e : ℝ))) = w := by
    rw [← hw_exp, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(j / (e : ℤ)), ?_⟩
    have hdiv := Int.mul_ediv_add_emod j (e : ℤ)
    have hdivZ : (e : ℤ) * (j / (e : ℤ)) + (k : ℤ) = j := by rw [hk_eq]; exact hdiv
    have hdivC : (e : ℂ) * ((j / (e : ℤ) : ℤ) : ℂ) + (k : ℂ) = (j : ℂ) := by exact_mod_cast hdivZ
    have harg : (Complex.arg w : ℂ) * Complex.I = (j : ℂ) * (2 * Real.pi * Complex.I) / (e : ℂ) := by
      rw [eq_div_iff he_ne]; linear_combination hj
    rw [harg]
    have hk_sub : (k : ℂ) = (j : ℂ) - (e : ℂ) * ((j / (e : ℤ) : ℤ) : ℂ) := by
      linear_combination hdivC
    push_cast
    rw [hk_sub]
    field_simp [he_ne]
    ring
  refine ⟨k, ⟨hk_lt, hk_exp⟩, ?_⟩
  rintro k' ⟨hk'_lt, hk'_exp⟩
  have hcmp : Complex.exp (2 * Real.pi * Complex.I * ((k' : ℝ) / (e : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / (e : ℝ))) := hk'_exp.trans hk_exp.symm
  rw [Complex.exp_eq_exp_iff_exists_int] at hcmp
  rcases hcmp with ⟨m, hm⟩
  have hmul : (2 * Real.pi * Complex.I : ℂ) * (((k' : ℝ) / (e : ℝ) : ℂ) - ((k : ℝ) / (e : ℝ) : ℂ)) =
      (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by
    push_cast at hm ⊢; linear_combination hm
  have hsubC : (((k' : ℝ) / (e : ℝ) : ℂ) - ((k : ℝ) / (e : ℝ) : ℂ)) = (m : ℂ) :=
    mul_left_cancel₀ hpi_ne hmul
  have hsubR : ((k' : ℝ) - (k : ℝ)) / (e : ℝ) = (m : ℝ) := by
    have : ((k' : ℝ) / (e : ℝ) - (k : ℝ) / (e : ℝ)) = (m : ℝ) := by exact_mod_cast hsubC
    linarith [sub_div (k' : ℝ) (k : ℝ) (e : ℝ)]
  have hsubZ : (k' : ℤ) - (k : ℤ) = (e : ℤ) * m := by
    have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    have : (k' : ℝ) - (k : ℝ) = (e : ℝ) * (m : ℝ) := by
      rw [div_eq_iff heR] at hsubR; linarith
    exact_mod_cast this
  have h1 : -((e : ℤ)) < (e : ℤ) * m := by omega
  have h2 : (e : ℤ) * m < (e : ℤ) := by omega
  have hm0 : m = 0 := by nlinarith
  rw [hm0, mul_zero] at hsubZ
  omega

/-- Canonical normalized angle `charAngle χ ∈ [0, 1)` such that `exp(2πi * charAngle χ) = χ(epsUnit)`. -/
def charAngle {d : QGold} (χ : QChar d) : ℝ :=
  if hd : d = 0 then 0
  else ((Classical.choose (exists_unique_root_angle (epsOrder_pos hd)
    (qCharEval_epsUnit_pow_epsOrder χ)) : ℕ) : ℝ) / (epsOrder d : ℝ)

lemma charAngle_nonneg {d : QGold} (χ : QChar d) : 0 ≤ charAngle χ := by
  unfold charAngle; split_ifs <;> positivity

lemma charAngle_lt_one {d : QGold} (χ : QChar d) : charAngle χ < 1 := by
  unfold charAngle
  split_ifs with hd
  · norm_num
  · have hspec := (Classical.choose_spec (exists_unique_root_angle (epsOrder_pos hd)
      (qCharEval_epsUnit_pow_epsOrder χ))).1
    exact (div_lt_one (by exact_mod_cast epsOrder_pos hd)).mpr (by exact_mod_cast hspec.1)

lemma exp_two_pi_I_charAngle {d : QGold} (hd : d ≠ 0) (χ : QChar d) :
    Complex.exp (2 * Real.pi * Complex.I * (charAngle χ : ℂ)) = qCharEval χ epsUnit := by
  unfold charAngle
  rw [dite_eq_right hd]
  have hspec := (Classical.choose_spec (exists_unique_root_angle (epsOrder_pos hd)
    (qCharEval_epsUnit_pow_epsOrder χ))).1
  simpa using hspec.2

/-- Uniqueness of an angle in `[0, 1)` with a given `exp(2πi α)`. -/
lemma angle_eq_of_exp_eq {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) =
         Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))) : α = β := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨m, hm⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hmul : (2 * Real.pi * Complex.I : ℂ) * ((α : ℂ) - (β : ℂ)) =
      (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by linear_combination hm
  have hsub : (α : ℝ) - (β : ℝ) = (m : ℝ) := by
    exact_mod_cast (mul_left_cancel₀ hpi hmul)
  have hm0 : m = 0 := by
    have h1 : (-1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have h2 : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    omega
  rw [hm0, Int.cast_zero] at hsub; linarith

lemma charAngle_eq_zero_iff {d : QGold} (hd : d ≠ 0) (χ : QChar d) :
    charAngle χ = 0 ↔ qCharEval χ epsUnit = 1 := by
  constructor
  · intro h0
    have h := exp_two_pi_I_charAngle hd χ
    rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    exact h.symm
  · intro h1
    apply angle_eq_of_exp_eq (charAngle_nonneg χ) (charAngle_lt_one χ) le_rfl zero_lt_one
    rw [exp_two_pi_I_charAngle hd χ, h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

lemma isCoprime_epsUnit (d : QGold) : IsCoprime epsUnit d := by
  rcases isUnit_epsUnit with ⟨u, hu⟩
  refine ⟨((u⁻¹ : QGoldˣ) : QGold), 0, ?_⟩
  rw [← hu, zero_mul, add_zero, ← Units.val_mul, inv_mul_cancel, Units.val_one]

lemma charAngle_one {d : QGold} (hd : d ≠ 0) : charAngle (1 : QChar d) = 0 := by
  rw [charAngle_eq_zero_iff hd, qCharEval_one_apply, ite_eq_left (isCoprime_epsUnit d)]

lemma charAngle_changeLevel {d1 d2 : QGold} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) (χ : QChar d1) :
    charAngle (qChangeLevel h χ) = charAngle χ := by
  have hd1 : d1 ≠ 0 := fun h0 => hd2 (zero_dvd_iff.mp (h0 ▸ h))
  apply angle_eq_of_exp_eq (charAngle_nonneg _) (charAngle_lt_one _)
    (charAngle_nonneg _) (charAngle_lt_one _)
  rw [exp_two_pi_I_charAngle hd2 _, exp_two_pi_I_charAngle hd1 _,
    qChangeLevel_eval_of_isCoprime h χ (isCoprime_epsUnit d2)]

lemma charAngle_sq {d : QGold} (hd : d ≠ 0) (χ : QChar d) :
    charAngle (χ ^ 2) = if 2 * charAngle χ < 1 then 2 * charAngle χ else 2 * charAngle χ - 1 := by
  have hα0 := charAngle_nonneg χ
  have hα1 := charAngle_lt_one χ
  have hexp_sq : Complex.exp (2 * Real.pi * Complex.I * (charAngle (χ ^ 2) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((2 * charAngle χ : ℝ) : ℂ)) := by
    rw [exp_two_pi_I_charAngle hd (χ ^ 2), sq, qCharEval, MulChar.mul_apply, ← qCharEval,
      ← exp_two_pi_I_charAngle hd χ, ← Complex.exp_add]
    congr 1; push_cast; ring
  split_ifs with hlt
  · exact angle_eq_of_exp_eq (charAngle_nonneg _) (charAngle_lt_one _) (by linarith) hlt hexp_sq
  · apply angle_eq_of_exp_eq (charAngle_nonneg _) (charAngle_lt_one _) (by linarith) (by linarith)
    rw [hexp_sq, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    push_cast; ring

/-- Frequency integer of the square of `psiChar χ m`. -/
def sqFreq {d : QGold} (χ : QChar d) (m : ℤ) : ℤ :=
  if 2 * charAngle χ < 1 then 2 * m else 2 * m + 1

lemma sqFreq_add_charAngle {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) :
    ((sqFreq χ m : ℤ) : ℝ) + charAngle (χ ^ 2) = 2 * ((m : ℝ) + charAngle χ) := by
  unfold sqFreq
  rw [charAngle_sq hd χ]
  split_ifs <;> push_cast <;> ring

lemma sqFreq_abs_le {d : QGold} (χ : QChar d) (m : ℤ) :
    |sqFreq χ m| ≤ 2 * |m| + 1 := by
  unfold sqFreq
  split_ifs
  · rw [abs_mul]; norm_num
  · calc |2 * m + 1| ≤ |2 * m| + |1| := abs_add_le _ _
      _ = 2 * |m| + 1 := by rw [abs_mul]; norm_num

lemma sq_trivial_iff {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) :
    (χ ^ 2 = 1 ∧ sqFreq χ m = 0) ↔ (χ ^ 2 = 1 ∧ qCharEval χ epsUnit = 1 ∧ m = 0) := by
  constructor
  · rintro ⟨hsq, hm⟩
    have hω := sqFreq_add_charAngle hd χ m
    rw [hsq, charAngle_one hd, hm, Int.cast_zero, zero_add] at hω
    have hα0 := charAngle_nonneg χ
    have hα1 := charAngle_lt_one χ
    have hm0 : m = 0 := by
      have : (-1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
    rw [hm0, Int.cast_zero, zero_add] at hω
    have hα_eq : charAngle χ = 0 := by linarith
    exact ⟨hsq, (charAngle_eq_zero_iff hd χ).mp hα_eq, hm0⟩
  · rintro ⟨hsq, heps, rfl⟩
    have hα0 : charAngle χ = 0 := (charAngle_eq_zero_iff hd χ).mpr heps
    refine ⟨hsq, ?_⟩
    unfold sqFreq; rw [hα0]
    simp only [mul_zero, zero_lt_one, ↓reduceIte, mul_zero]

/-- Hecke Grössencharakter `ψ_{χ, m}` on `QGold`, supported on `IsTP` and invariant under `epsUnit`. -/
def psiChar {d : QGold} (χ : QChar d) (m : ℤ) (z : QGold) : ℂ :=
  if IsTP z then
    qCharEval χ z * Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ) * Complex.I))
  else 0

lemma psiChar_of_isTP {d : QGold} (χ : QChar d) (m : ℤ) {z : QGold} (hz : IsTP z) :
    psiChar χ m z =
      qCharEval χ z * Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ) * Complex.I)) :=
  if_pos hz

lemma psiChar_one {d : QGold} (χ : QChar d) (m : ℤ) : psiChar χ m 1 = 1 := by
  rw [psiChar_of_isTP χ m isTP_one, qCharEval_one, theta_one]
  simp

lemma psiChar_mul {d : QGold} (χ : QChar d) (m : ℤ) {x y : QGold} (hx : IsTP x) (hy : IsTP y) :
    psiChar χ m (x * y) = psiChar χ m x * psiChar χ m y := by
  rw [psiChar_of_isTP χ m (hx.mul hy), psiChar_of_isTP χ m hx, psiChar_of_isTP χ m hy,
    qCharEval_mul, theta_mul hx hy]
  have hexp :
      Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * (theta x + theta y) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta x : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta y : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

lemma psiChar_epsUnit {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) :
    psiChar χ m epsUnit = 1 := by
  rw [psiChar_of_isTP χ m isTP_epsUnit, ← epsZpow_one, theta_epsZpow, Int.cast_one, mul_one,
    epsZpow_one, ← exp_two_pi_I_charAngle hd χ, ← Complex.exp_add]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (charAngle χ : ℂ) +
      -(((2 * Real.pi * ((m : ℝ) + charAngle χ) : ℝ) : ℂ) * Complex.I) =
      ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

lemma psiChar_epsZpow {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) (k : ℤ) :
    psiChar χ m (epsZpow k) = 1 := by
  have h1 : ∀ n : ℕ, psiChar χ m (epsZpow (n : ℤ)) = 1 := by
    intro n
    induction n with
    | zero => simpa [epsZpow_zero] using psiChar_one χ m
    | succ n ih =>
      rw [Nat.cast_succ, epsZpow_add, psiChar_mul χ m (isTP_epsZpow _) (isTP_epsZpow _),
        ih, epsZpow_one, psiChar_epsUnit hd χ m, mul_one]
  cases k with
  | ofNat n => exact h1 n
  | negSucc n =>
    have hmul : psiChar χ m (epsZpow (Int.negSucc n)) * psiChar χ m (epsZpow ((n + 1 : ℕ) : ℤ)) = 1 := by
      rw [← psiChar_mul χ m (isTP_epsZpow _) (isTP_epsZpow _), ← epsZpow_add,
        show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega, epsZpow_zero, psiChar_one]
    rw [h1 (n + 1), mul_one] at hmul
    exact hmul

lemma psiChar_epsZpow_mul {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) (k : ℤ)
    {x : QGold} (hx : IsTP x) :
    psiChar χ m (epsZpow k * x) = psiChar χ m x := by
  rw [psiChar_mul χ m (isTP_epsZpow k) hx, psiChar_epsZpow hd χ m k, one_mul]

lemma psiChar_toPrimary_of_isTP {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {x : QGold} (hx : IsTP x) :
    psiChar χ m (toPrimary x) = psiChar χ m x := by
  rcases exists_unique_epsZpow_isPrimary hx with ⟨k, hk, _⟩
  have htp_eq : toPrimary x = epsZpow k * x := by
    rw [← toPrimary_eq_of_isPrimary hk, toPrimary_eq_iff_associated]
    exact ⟨(isUnit_epsZpow k).unit, by rw [mul_comm]; rfl⟩
  rw [htp_eq, psiChar_epsZpow_mul hd χ m k hx]

lemma psiChar_toPrimary_mul {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {x y : QGold} (hx : IsPrimary x) (hy : IsPrimary y) :
    psiChar χ m (toPrimary (x * y)) = psiChar χ m x * psiChar χ m y := by
  rw [psiChar_toPrimary_of_isTP hd χ m (hx.isTP.mul hy.isTP), psiChar_mul χ m hx.isTP hy.isTP]

lemma norm_psiChar_apply {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ)
    {z : QGold} (hz : IsTP z) :
    ‖psiChar χ m z‖ = if IsCoprime z d then 1 else 0 := by
  rw [psiChar_of_isTP χ m hz, norm_mul]
  have hexp : ‖Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    have : -(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ) * Complex.I) =
        ((-(2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, mul_one, qCharEval, norm_qChar_apply hd χ _]
  by_cases hc : IsCoprime z d
  · simp [hc, isUnit_qModMk_iff.mpr hc]
  · simp [hc, mt isUnit_qModMk_iff.mp hc]

lemma norm_psiChar_le_one {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) (z : QGold) :
    ‖psiChar χ m z‖ ≤ 1 := by
  by_cases hz : IsTP z
  · rw [norm_psiChar_apply hd χ m hz]; split_ifs <;> norm_num
  · simp [psiChar, hz]

lemma psiChar_eq_zero_of_not_isCoprime {d : QGold} (χ : QChar d) (m : ℤ) {z : QGold}
    (h : ¬ IsCoprime z d) : psiChar χ m z = 0 := by
  unfold psiChar
  split_ifs
  · rw [qCharEval_eq_zero_of_not_isCoprime χ h, zero_mul]
  · rfl

lemma psiChar_sq {d : QGold} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) (z : QGold) :
    psiChar χ m z ^ 2 = psiChar (χ ^ 2) (sqFreq χ m) z := by
  by_cases hz : IsTP z
  · rw [psiChar_of_isTP χ m hz, psiChar_of_isTP (χ ^ 2) (sqFreq χ m) hz, mul_pow,
      show qCharEval χ z ^ 2 = qCharEval (χ ^ 2) z by
        unfold qCharEval; rw [sq, sq, MulChar.mul_apply],
      ← Complex.exp_nat_mul]
    congr 2
    have hω := sqFreq_add_charAngle hd χ m
    push_cast
    have hωC : ((sqFreq χ m : ℤ) : ℂ) + (charAngle (χ ^ 2) : ℂ) =
        2 * ((m : ℂ) + (charAngle χ : ℂ)) := by exact_mod_cast hω
    linear_combination (2 * (Real.pi : ℂ) * (theta z : ℂ) * Complex.I) * hωC
  · simp [psiChar, hz]

lemma psiChar_zero_of_eps_one {d : QGold} (hd : d ≠ 0) {χ : QChar d}
    (heps : qCharEval χ epsUnit = 1) {z : QGold} (hz : IsTP z) :
    psiChar χ 0 z = qCharEval χ z := by
  rw [psiChar_of_isTP χ 0 hz, (charAngle_eq_zero_iff hd χ).mpr heps]
  simp

lemma psiChar_one_zero {d : QGold} (hd : d ≠ 0) {z : QGold} (hz : IsTP z) :
    psiChar (1 : QChar d) 0 z = if IsCoprime z d then 1 else 0 := by
  rw [psiChar_zero_of_eps_one hd (by rw [qCharEval_one_apply, ite_eq_left (isCoprime_epsUnit d)]) hz,
    qCharEval_one_apply]

lemma psiChar_changeLevel {d1 d2 : QGold} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) (χ : QChar d1) (m : ℤ)
    {z : QGold} (hz : IsCoprime z d2) :
    psiChar (qChangeLevel h χ) m z = psiChar χ m z := by
  unfold psiChar
  split_ifs
  · rw [qChangeLevel_eval_of_isCoprime h χ hz, charAngle_changeLevel hd2 h χ]
  · rfl

/-! ### Section 6: Finite Grössencharakter sums on `qPrimaryBall X` -/

lemma qPrimaryBall_zero : qPrimaryBall 0 = ∅ := by
  ext z; simp only [mem_qPrimaryBall, Finset.notMem_empty, iff_false, not_and]
  intro hp hle; have := (qnorm_pos_iff z).mpr hp.ne_zero; omega

/-- Sharp `O(√(N(d) X))` character sum bound when `χ ≠ 1, χ(epsUnit) = 1, m = 0`. -/
theorem norm_sum_qPrimaryBall_psi_zero_le {d : QGold} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (heps : qCharEval χ epsUnit = 1) (X : ℕ) :
    ‖∑ z ∈ qPrimaryBall X, psiChar χ 0 z‖ ≤ 60 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
  by_cases hX0 : X = 0
  · subst hX0; simp [qPrimaryBall_zero]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  by_cases hsmall : X ≤ qnorm d
  · calc ‖∑ z ∈ qPrimaryBall X, psiChar χ 0 z‖
        ≤ ∑ z ∈ qPrimaryBall X, ‖psiChar χ 0 z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ qPrimaryBall X, (1 : ℝ) := Finset.sum_le_sum fun z _ => norm_psiChar_le_one hd χ 0 z
      _ = ((qPrimaryBall X).card : ℝ) := by simp
      _ ≤ 60 * (X : ℝ) := card_qPrimaryBall_le_linear hX1
      _ = 60 * Real.sqrt ((X : ℝ) * (X : ℝ)) := by rw [Real.sqrt_mul_self (Nat.cast_nonneg X)]
      _ ≤ 60 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) (Nat.cast_nonneg X)
  · push Not at hsmall
    letI : Fintype (QMod d) := fintypeQMod hd
    let R0 : ℝ := 2 * Real.log phi / Real.sqrt 5
    have hsum_eq : ∑ z ∈ qPrimaryBall X, psiChar χ 0 z =
        ∑ a : QMod d, χ a *
          ((((qPrimaryBall X).filter (fun z => qModMk d z = a)).card : ℝ) -
            R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℂ) := by
      have hcongr : ∑ z ∈ qPrimaryBall X, psiChar χ 0 z = ∑ z ∈ qPrimaryBall X, qCharEval χ z :=
        Finset.sum_congr rfl fun z hz => psiChar_zero_of_eps_one hd heps (mem_qPrimaryBall.mp hz).1.isTP
      rw [hcongr]
      have hfib : ∑ z ∈ qPrimaryBall X, qCharEval χ z =
          ∑ a : QMod d, ∑ z ∈ (qPrimaryBall X).filter (fun z => qModMk d z = a), qCharEval χ z := by
        symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      have hfib2 : ∑ z ∈ qPrimaryBall X, qCharEval χ z =
          ∑ a : QMod d, χ a * (((qPrimaryBall X).filter (fun z => qModMk d z = a)).card : ℂ) := by
        rw [hfib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hc : ∑ z ∈ (qPrimaryBall X).filter (fun z => qModMk d z = a), qCharEval χ z =
            ∑ _z ∈ (qPrimaryBall X).filter (fun z => qModMk d z = a), χ a :=
          Finset.sum_congr rfl fun z hz => by unfold qCharEval; rw [(Finset.mem_filter.mp hz).2]
        rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hzero : ∑ a : QMod d, χ a * ((R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) = 0 := by
        rw [← Finset.sum_mul, sum_qChar_apply_eq_zero_of_ne_one hχ, zero_mul]
      rw [hfib2, ← sub_zero (∑ a : QMod d, _), ← hzero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by push_cast; ring
    have hnorm : ‖∑ z ∈ qPrimaryBall X, psiChar χ 0 z‖ ≤
        (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
      rw [hsum_eq]
      calc ‖∑ a : QMod d, χ a *
              ((((qPrimaryBall X).filter (fun z => qModMk d z = a)).card : ℝ) -
                R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℂ)‖
          ≤ ∑ a : QMod d, ‖χ a *
              ((((qPrimaryBall X).filter (fun z => qModMk d z = a)).card : ℝ) -
                R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _a : QMod d, (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul]
            have h1 : ‖χ a‖ ≤ 1 := norm_qChar_le_one hd χ a
            obtain ⟨r, rfl⟩ := qModMk_surjective d a
            have hfilt : (qPrimaryBall X).filter (fun z => qModMk d z = qModMk d r) =
                (qPrimaryBall X).filter (fun z => d ∣ z - r) := by
              ext z; simp [qModMk_eq_iff]
            have h2 : ‖((((qPrimaryBall X).filter (fun z => qModMk d z = qModMk d r)).card : ℝ) -
                R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℂ)‖ ≤
                40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10 := by
              have hcast : ((((qPrimaryBall X).filter (fun z => qModMk d z = qModMk d r)).card : ℝ) -
                  R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℂ) =
                  (((((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
                    R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) := by
                rw [hfilt]; push_cast; rfl
              rw [hcast, Complex.norm_real, Real.norm_eq_abs]
              exact card_qPrimaryBall_congruence_approx X hd r
            nlinarith [norm_nonneg ((((qPrimaryBall X).filter (fun z => qModMk d z = qModMk d r)).card : ℝ) -
                R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℂ)]
        _ = (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
            rw [Finset.sum_const, Finset.card_univ, card_qMod hd, nsmul_eq_mul]
    have hqn_pos : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast (qnorm_pos_iff d).mpr hd
    have hmul_sqrt : (qnorm d : ℝ) * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) =
        Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
      calc (qnorm d : ℝ) * Real.sqrt ((X : ℝ) / (qnorm d : ℝ))
          = Real.sqrt ((qnorm d : ℝ) ^ 2) * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) := by
            rw [Real.sqrt_sq hqn_pos.le]
        _ = Real.sqrt ((qnorm d : ℝ) ^ 2 * ((X : ℝ) / (qnorm d : ℝ))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by congr 1; field_simp [hqn_pos.ne']
    have hqn_le : (qnorm d : ℝ) ≤ Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
      have hdX : (qnorm d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hsmall.le
      have hle : (qnorm d : ℝ) ^ 2 ≤ (qnorm d : ℝ) * (X : ℝ) := by nlinarith
      have := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq hqn_pos.le] at this
    linarith

/-- Principal character finite sum asymptotic on `qPrimaryBall X`. -/
theorem sum_qPrimaryBall_one_approx {d : QGold} (hd : d ≠ 0) (X : ℕ) :
    ‖(∑ z ∈ qPrimaryBall X, psiChar (1 : QChar d) 0 z) -
      (((2 * Real.log phi / Real.sqrt 5) * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) : ℝ) : ℂ)‖ ≤
    120 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
  let R0 : ℝ := 2 * Real.log phi / Real.sqrt 5
  have hR0_le : R0 ≤ 1 := by
    dsimp [R0]; rw [div_le_one sqrt5_pos]
    have hlog : Real.log phi < 1 := by
      have h1 : phi < Real.exp 1 := lt_trans phi_lt_two (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
      have := Real.log_lt_log phi_pos h1; rwa [Real.log_exp] at this
    linarith [sqrt5_gt_two]
  have hR0_pos : 0 < R0 := div_pos (by linarith [log_phi_pos]) sqrt5_pos
  by_cases hX0 : X = 0
  · subst hX0; simp [qPrimaryBall_zero]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  by_cases hsmall : X ≤ qnorm d
  · have h1 : ‖∑ z ∈ qPrimaryBall X, psiChar (1 : QChar d) 0 z‖ ≤ 60 * (X : ℝ) := by
      calc ‖∑ z ∈ qPrimaryBall X, psiChar (1 : QChar d) 0 z‖
          ≤ ∑ z ∈ qPrimaryBall X, ‖psiChar (1 : QChar d) 0 z‖ := norm_sum_le _ _
        _ ≤ ((qPrimaryBall X).card : ℝ) := by
            calc ∑ z ∈ qPrimaryBall X, ‖psiChar (1 : QChar d) 0 z‖
                ≤ ∑ _z ∈ qPrimaryBall X, (1 : ℝ) := Finset.sum_le_sum fun z _ => norm_psiChar_le_one hd 1 0 z
              _ = ((qPrimaryBall X).card : ℝ) := by simp
        _ ≤ 60 * (X : ℝ) := card_qPrimaryBall_le_linear hX1
    have h2 : ‖((R0 * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) : ℝ) : ℂ)‖ ≤ (X : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hfrac : (qTotient d : ℝ) / (qnorm d : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast (qnorm_pos_iff d).mpr hd)).mpr (by exact_mod_cast qTotient_le_qnorm hd)
      have hprod : R0 * ((qTotient d : ℝ) / (qnorm d : ℝ)) ≤ 1 := by
        calc R0 * ((qTotient d : ℝ) / (qnorm d : ℝ)) ≤ 1 * 1 :=
              mul_le_mul hR0_le hfrac (by positivity) zero_le_one
          _ = 1 := one_mul 1
      nlinarith [Nat.cast_nonneg (α := ℝ) X]
    have hX_le : (X : ℝ) ≤ Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
      have hsm : (X : ℝ) ≤ (qnorm d : ℝ) := by exact_mod_cast hsmall
      have h1 : (X : ℝ) * (X : ℝ) ≤ (qnorm d : ℝ) * (X : ℝ) :=
        mul_le_mul_of_nonneg_right hsm (Nat.cast_nonneg X)
      have h2' := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_mul_self (Nat.cast_nonneg X)] at h2'
    have htri := norm_sub_le (∑ z ∈ qPrimaryBall X, psiChar (1 : QChar d) 0 z)
      ((R0 * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) : ℝ) : ℂ)
    linarith
  · push Not at hsmall
    letI : Fintype (QMod d) := fintypeQMod hd
    letI : Fintype (QMod d)ˣ := Fintype.ofFinite _
    have hsum_eq : (∑ z ∈ qPrimaryBall X, psiChar (1 : QChar d) 0 z) -
        ((R0 * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) : ℝ) : ℂ) =
        ∑ u : (QMod d)ˣ,
          ((((qPrimaryBall X).filter (fun z => qModMk d z = (u : QMod d))).card : ℝ) -
            R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℂ) := by
      have hcongr : ∑ z ∈ qPrimaryBall X, psiChar (1 : QChar d) 0 z =
          (((qPrimaryBall X).filter (fun z => IsCoprime z d)).card : ℂ) := by
        have h1 : ∑ z ∈ qPrimaryBall X, psiChar (1 : QChar d) 0 z =
            ∑ z ∈ qPrimaryBall X, if IsCoprime z d then (1 : ℂ) else 0 :=
          Finset.sum_congr rfl fun z hz => psiChar_one_zero hd (mem_qPrimaryBall.mp hz).1.isTP
        rw [h1, Finset.sum_boole]
      have hfib : ((qPrimaryBall X).filter (fun z => IsCoprime z d)).card =
          ∑ u : (QMod d)ˣ, ((qPrimaryBall X).filter (fun z => qModMk d z = (u : QMod d))).card := by
        have hfib0 := Finset.card_eq_sum_card_fiberwise
          (f := fun z => qModMk d z)
          (s := (qPrimaryBall X).filter (fun z => IsCoprime z d))
          (t := Finset.univ.filter (fun x : QMod d => IsUnit x))
          (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUnit_qModMk_iff.mpr (Finset.mem_filter.mp hz).2⟩)
        rw [hfib0]
        symm
        refine Finset.sum_bij (fun (u : (QMod d)ˣ) _ => (u : QMod d))
          (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
          (fun _ _ _ _ h => Units.ext h)
          (fun x hx => ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, (Finset.mem_filter.mp hx).2.unit_spec⟩) ?_
        intro u _
        congr 1; ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hz, heq⟩; exact ⟨⟨hz, isUnit_qModMk_iff.mp (heq ▸ u.isUnit)⟩, heq⟩
        · rintro ⟨⟨hz, _⟩, heq⟩; exact ⟨hz, heq⟩
      have hmain : ((R0 * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) : ℝ) : ℂ) =
          ∑ _u : (QMod d)ˣ, ((R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, card_qMod_units_eq_qTotient hd, nsmul_eq_mul]
        push_cast; ring
      rw [hcongr, hfib, Nat.cast_sum, hmain, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by push_cast; ring
    rw [hsum_eq]
    calc ‖∑ u : (QMod d)ˣ, ((((qPrimaryBall X).filter (fun z => qModMk d z = (u : QMod d))).card : ℝ) -
            R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℂ)‖
        ≤ ∑ u : (QMod d)ˣ, ‖((((qPrimaryBall X).filter (fun z => qModMk d z = (u : QMod d))).card : ℝ) -
            R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _u : (QMod d)ˣ, (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
          refine Finset.sum_le_sum fun u _ => ?_
          obtain ⟨r, hr⟩ := qModMk_surjective d (u : QMod d)
          have hfilt : (qPrimaryBall X).filter (fun z => qModMk d z = (u : QMod d)) =
              (qPrimaryBall X).filter (fun z => d ∣ z - r) := by
            ext z; simp [← hr, qModMk_eq_iff]
          have hcast : ((((qPrimaryBall X).filter (fun z => qModMk d z = (u : QMod d))).card : ℝ) -
              R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℂ) =
              (((((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
                R0 * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) := by
            rw [hfilt]; push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_eq_abs]
          exact card_qPrimaryBall_congruence_approx X hd r
      _ = (qTotient d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
          rw [Finset.sum_const, Finset.card_univ, card_qMod_units_eq_qTotient hd, nsmul_eq_mul]
      _ ≤ (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast qTotient_le_qnorm hd) (by positivity)
      _ ≤ 120 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
          have hqn_pos : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast (qnorm_pos_iff d).mpr hd
          have hmul_sqrt : (qnorm d : ℝ) * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) =
              Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
            calc (qnorm d : ℝ) * Real.sqrt ((X : ℝ) / (qnorm d : ℝ))
                = Real.sqrt ((qnorm d : ℝ) ^ 2) * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) := by
                  rw [Real.sqrt_sq hqn_pos.le]
              _ = Real.sqrt ((qnorm d : ℝ) ^ 2 * ((X : ℝ) / (qnorm d : ℝ))) :=
                  (Real.sqrt_mul (sq_nonneg _) _).symm
              _ = Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by congr 1; field_simp [hqn_pos.ne']
          have hqn_le : (qnorm d : ℝ) ≤ Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
            have hdX : (qnorm d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hsmall.le
            have hle : (qnorm d : ℝ) ^ 2 ≤ (qnorm d : ℝ) * (X : ℝ) := by nlinarith
            have := Real.sqrt_le_sqrt hle
            rwa [Real.sqrt_sq hqn_pos.le] at this
          linarith

/-- Elementary Lipschitz bound `‖exp(i * a) - exp(i * b)‖ ≤ |a - b|` for real `a, b`. -/
lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- ‖exp(i t) - 1‖ = |2 sin(t/2)| ≤ |t|
  set t : ℝ := a - b
  have hnorm_sq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    have hre : (Complex.exp ((t : ℂ) * Complex.I) - 1).re = Real.cos t - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp ((t : ℂ) * Complex.I) - 1).im = Real.sin t := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcs : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t = 2 - 2 * Real.cos t := by
      have := Real.cos_sq_add_sin_sq t
      nlinarith
    rw [hcs]
    have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := by
      have h := Real.one_sub_sq_div_two_le_cos (x := t)
      exact h
    rw [sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

/-- Geometric sum of roots of unity vanishes: for `m : ℤ`, `m ≠ 0`, `K : ℕ`, `|m| < K`,
`∑ j ∈ range K, exp(-2πi m j / K) = 0`. -/
lemma sum_range_exp_neg_eq_zero {m : ℤ} (hm : m ≠ 0) {K : ℕ} (hK : Int.natAbs m < K) :
    ∑ j ∈ Finset.range K,
      Complex.exp (-(((2 * Real.pi * (m : ℝ) * ((j : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I)) = 0 := by
  set w : ℂ := Complex.exp (-(((2 * Real.pi * (m : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I))
  have hKpos : 0 < K := by omega
  have hgeom : ∑ j ∈ Finset.range K,
      Complex.exp (-(((2 * Real.pi * (m : ℝ) * ((j : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I)) =
      ∑ j ∈ Finset.range K, w ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hgeom]
  have hw_ne : w ≠ 1 := by
    intro h1
    dsimp [w] at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨r, hr⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hmul : (2 * Real.pi * Complex.I : ℂ) * (-((m : ℂ) / (K : ℂ))) =
        (2 * Real.pi * Complex.I : ℂ) * (r : ℂ) := by
      push_cast at hr; linear_combination hr
    have hdiv : -((m : ℝ) / (K : ℝ)) = (r : ℝ) := by exact_mod_cast (mul_left_cancel₀ hpi hmul)
    have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
    have hmZ : -m = (K : ℤ) * r := by
      have : -(m : ℝ) = (K : ℝ) * (r : ℝ) := by
        rw [← neg_div, div_eq_iff hKR] at hdiv; linarith
      exact_mod_cast this
    have h1 : -((K : ℤ)) < (K : ℤ) * r := by omega
    have h2 : (K : ℤ) * r < (K : ℤ) := by omega
    have hr0 : r = 0 := by nlinarith
    rw [hr0, mul_zero] at hmZ
    omega
  have hwK : w ^ K = 1 := by
    dsimp [w]; rw [← Complex.exp_nat_mul]
    have hK_ne : (K : ℂ) ≠ 0 := by exact_mod_cast hKpos.ne'
    have harg : (K : ℂ) * -(((2 * Real.pi * (m : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hK_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hmul := geom_sum_mul w K
  rw [hwK, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hw_ne)

/-- General `O((N(d) (|m|+1)^2)^{1/4} X^{3/4})` Grössencharakter finite sum bound for ALL `(χ, m) ≠ (1, 0)`. -/
theorem norm_sum_qPrimaryBall_psi_le {d : QGold} (hd : d ≠ 0)
    {χ : QChar d} {m : ℤ} (hne : χ ≠ 1 ∨ m ≠ 0) (X : ℕ) :
    ‖∑ z ∈ qPrimaryBall X, psiChar χ m z‖ ≤
      1000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
  by_cases hX0 : X = 0
  · subst hX0; simp [qPrimaryBall_zero]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hqn_pos : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  set M : ℝ := (|m| : ℝ) + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg (m : ℝ)]
  have hMpos : 0 < M := by linarith
  set Q : ℝ := (qnorm d : ℝ) * M ^ 2
  have hQpos : 0 < Q := by positivity
  by_cases hsmall : (X : ℝ) ≤ Q
  · -- Trivial bound: ≤ 60 * X = 60 * X^{1/4} * X^{3/4} ≤ 60 * Q^{1/4} * X^{3/4}
    have htriv : ‖∑ z ∈ qPrimaryBall X, psiChar χ m z‖ ≤ 60 * (X : ℝ) := by
      calc ‖∑ z ∈ qPrimaryBall X, psiChar χ m z‖
          ≤ ∑ z ∈ qPrimaryBall X, ‖psiChar χ m z‖ := norm_sum_le _ _
        _ ≤ ((qPrimaryBall X).card : ℝ) := by
            calc ∑ z ∈ qPrimaryBall X, ‖psiChar χ m z‖
                ≤ ∑ _z ∈ qPrimaryBall X, (1 : ℝ) := Finset.sum_le_sum fun z _ => norm_psiChar_le_one hd χ m z
              _ = ((qPrimaryBall X).card : ℝ) := by simp
        _ ≤ 60 * (X : ℝ) := card_qPrimaryBall_le_linear hX1
    have hsplit : (X : ℝ) = (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hXQ : (X : ℝ) ^ (1 / 4 : ℝ) ≤ Q ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hXpos.le hsmall (by norm_num)
    calc ‖∑ z ∈ qPrimaryBall X, psiChar χ m z‖
        ≤ 60 * ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ)) := by rwa [← hsplit]
      _ ≤ 60 * (Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXQ (by positivity)) (by norm_num)
      _ ≤ 1000 * Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
          have : 0 ≤ Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
          linarith
  · push Not at hsmall
    -- Partition [0, 1) into K equal angular subintervals
    set K0 : ℝ := (M ^ 2 * (X : ℝ) / (qnorm d : ℝ)) ^ (1 / 4 : ℝ)
    have hK0_ge : M < K0 := by
      dsimp [K0]
      have h1 : M ^ 4 < M ^ 2 * (X : ℝ) / (qnorm d : ℝ) := by
        rw [lt_div_iff₀ hqn_pos]
        dsimp [Q] at hsmall; nlinarith [pow_pos hMpos 2]
      have h2 := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 4)
      rwa [show (M ^ 4) ^ (1 / 4 : ℝ) = M by
        rw [← Real.rpow_natCast M 4, ← Real.rpow_mul hMpos.le]; norm_num] at h2
    set K : ℕ := ⌈K0⌉₊
    have hK_ge : K0 ≤ (K : ℝ) := Nat.le_ceil K0
    have hK_le : (K : ℝ) ≤ 2 * K0 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ K0)
      change (K : ℝ) < K0 + 1 at this
      linarith
    have hK_gt_m : Int.natAbs m < K := by
      have h1 : (Int.natAbs m : ℝ) < M := by
        dsimp [M]
        have : (Int.natAbs m : ℝ) = |(m : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        linarith
      have h2 : (Int.natAbs m : ℝ) < (K : ℝ) := lt_trans h1 (lt_of_lt_of_le hK0_ge hK_ge)
      exact_mod_cast h2
    have hKpos : 0 < K := by omega
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    set ω : ℝ := (m : ℝ) + charAngle χ
    have hω_abs : |ω| ≤ M := by
      dsimp [ω, M]
      calc |(m : ℝ) + charAngle χ| ≤ |(m : ℝ)| + |charAngle χ| := abs_add_le _ _
        _ ≤ |(m : ℝ)| + 1 := by
            rw [abs_of_nonneg (charAngle_nonneg χ)]; linarith [charAngle_lt_one χ]
    -- Partition qPrimaryBall X into angular sectors S_j = qSector X (j/K) ((j+1)/K)
    let S : ℕ → Finset QGold := fun j =>
      (qPrimaryBall X).filter (fun z => (j : ℝ) / (K : ℝ) ≤ theta z ∧ theta z < ((j + 1 : ℕ) : ℝ) / (K : ℝ))
    have hS_eq_qSector : ∀ j ∈ Finset.range K,
        S j = qSector (X : ℝ) ((j : ℝ) / (K : ℝ)) (((j + 1 : ℕ) : ℝ) / (K : ℝ)) := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      have hα : -2 ≤ (j : ℝ) / (K : ℝ) := by
        have : 0 ≤ (j : ℝ) / (K : ℝ) := by positivity
        linarith
      have hβ : ((j + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 2 := by
        have : ((j + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 :=
          (div_le_one hKposR).mpr (by exact_mod_cast (show j + 1 ≤ K by omega))
        linarith
      ext z
      rw [Finset.mem_filter, mem_qPrimaryBall, isPrimary_iff_theta,
        mem_qSector (Nat.cast_nonneg X) hα hβ]
      constructor
      · rintro ⟨⟨⟨htp, _, _⟩, hle⟩, h1, h2⟩
        exact ⟨htp, by exact_mod_cast hle, h1, h2⟩
      · rintro ⟨htp, hle, h1, h2⟩
        refine ⟨⟨⟨htp, ?_, ?_⟩, by exact_mod_cast hle⟩, h1, h2⟩
        · exact le_trans (by positivity) h1
        · exact lt_of_lt_of_le h2 ((div_le_one hKposR).mpr (by exact_mod_cast (show j + 1 ≤ K by omega)))
    have hpart_ball : ∑ z ∈ qPrimaryBall X, psiChar χ m z =
        ∑ j ∈ Finset.range K, ∑ z ∈ S j, psiChar χ m z := by
      have hmaps : ∀ z ∈ qPrimaryBall X, ⌊theta z * (K : ℝ)⌋₊ ∈ Finset.range K := by
        intro z hz
        obtain ⟨_, h0, h1⟩ := isPrimary_iff_theta.mp (mem_qPrimaryBall.mp hz).1
        rw [Finset.mem_range]
        exact (Nat.floor_lt (mul_nonneg h0 hKposR.le)).mpr (by nlinarith)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1; ext z
      simp only [S, Finset.mem_filter]
      constructor
      · rintro ⟨hz, hfl⟩
        obtain ⟨_, h0, _⟩ := isPrimary_iff_theta.mp (mem_qPrimaryBall.mp hz).1
        have h1 : (j : ℝ) ≤ theta z * (K : ℝ) := by rw [← hfl]; exact Nat.floor_le (by positivity)
        have h2 : theta z * (K : ℝ) < ((j + 1 : ℕ) : ℝ) := by
          rw [← hfl]; push_cast; exact Nat.lt_floor_add_one _
        exact ⟨hz, (div_le_iff₀ hKposR).mpr h1, (lt_div_iff₀ hKposR).mpr h2⟩
      · rintro ⟨hz, h1, h2⟩
        refine ⟨hz, ?_⟩
        rw [Nat.floor_eq_iff (by
          obtain ⟨_, h0, _⟩ := isPrimary_iff_theta.mp (mem_qPrimaryBall.mp hz).1; positivity)]
        exact ⟨(div_le_iff₀ hKposR).mp h1, by push_cast at h2; exact (lt_div_iff₀ hKposR).mp h2⟩
    -- Approximate e(-ω θ(z)) by e(-ω j / K) on each S j
    let phase : ℕ → ℂ := fun j =>
      Complex.exp (-(((2 * Real.pi * ω * ((j : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I))
    have hphase_norm : ∀ j, ‖phase j‖ = 1 := by
      intro j; dsimp [phase]
      rw [show -(((2 * Real.pi * ω * ((j : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I) =
          ((-(2 * Real.pi * ω * ((j : ℝ) / (K : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have happrox_err :
        ‖(∑ j ∈ Finset.range K, ∑ z ∈ S j, psiChar χ m z) -
         (∑ j ∈ Finset.range K, phase j * ∑ z ∈ S j, qCharEval χ z)‖ ≤
        400 * M * (X : ℝ) / (K : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ j ∈ Finset.range K, ((∑ z ∈ S j, psiChar χ m z) - phase j * ∑ z ∈ S j, qCharEval χ z)‖
          ≤ ∑ j ∈ Finset.range K, ‖(∑ z ∈ S j, psiChar χ m z) - phase j * ∑ z ∈ S j, qCharEval χ z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range K, ((S j).card : ℝ) * (2 * Real.pi * M / (K : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            calc ‖∑ z ∈ S j, (psiChar χ m z - phase j * qCharEval χ z)‖
                ≤ ∑ z ∈ S j, ‖psiChar χ m z - phase j * qCharEval χ z‖ := norm_sum_le _ _
              _ ≤ ∑ _z ∈ S j, (2 * Real.pi * M / (K : ℝ)) := by
                  refine Finset.sum_le_sum fun z hz => ?_
                  rcases Finset.mem_filter.mp hz with ⟨hzB, hlo, hhi⟩
                  have htp := (mem_qPrimaryBall.mp hzB).1.isTP
                  rw [psiChar_of_isTP χ m htp]
                  have hfac : qCharEval χ z * Complex.exp (-(((2 * Real.pi * ω * theta z : ℝ) : ℂ) * Complex.I)) -
                      phase j * qCharEval χ z =
                      qCharEval χ z * (Complex.exp (((-(2 * Real.pi * ω * theta z) : ℝ) : ℂ) * Complex.I) -
                        Complex.exp (((-(2 * Real.pi * ω * ((j : ℝ) / (K : ℝ))) : ℝ) : ℂ) * Complex.I)) := by
                    dsimp [phase, ω]; push_cast; ring
                  rw [show (m : ℝ) + charAngle χ = ω from rfl, hfac, norm_mul]
                  have h1 : ‖qCharEval χ z‖ ≤ 1 := norm_qCharEval_le_one hd χ z
                  have h2 := norm_exp_I_sub_le (-(2 * Real.pi * ω * theta z))
                    (-(2 * Real.pi * ω * ((j : ℝ) / (K : ℝ))))
                  have h3 : |-(2 * Real.pi * ω * theta z) - -(2 * Real.pi * ω * ((j : ℝ) / (K : ℝ)))| ≤
                      2 * Real.pi * M / (K : ℝ) := by
                    have heq : -(2 * Real.pi * ω * theta z) - -(2 * Real.pi * ω * ((j : ℝ) / (K : ℝ))) =
                        -(2 * Real.pi * ω * (theta z - (j : ℝ) / (K : ℝ))) := by ring
                    rw [heq, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
                    have hdiff : |theta z - (j : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
                      rw [abs_of_nonneg (by linarith)]
                      have : ((j + 1 : ℕ) : ℝ) / (K : ℝ) = (j : ℝ) / (K : ℝ) + 1 / (K : ℝ) := by
                        push_cast; rw [add_div]
                      linarith
                    calc 2 * Real.pi * |ω| * |theta z - (j : ℝ) / (K : ℝ)|
                        ≤ 2 * Real.pi * M * (1 / (K : ℝ)) := by
                          have h1' : 2 * Real.pi * |ω| ≤ 2 * Real.pi * M :=
                            mul_le_mul_of_nonneg_left hω_abs (by positivity)
                          exact mul_le_mul h1' hdiff (abs_nonneg _) (by positivity)
                      _ = 2 * Real.pi * M / (K : ℝ) := by ring
                  have h23 : ‖Complex.exp (((-(2 * Real.pi * ω * theta z) : ℝ) : ℂ) * Complex.I) -
                      Complex.exp (((-(2 * Real.pi * ω * ((j : ℝ) / (K : ℝ))) : ℝ) : ℂ) * Complex.I)‖ ≤
                      2 * Real.pi * M / (K : ℝ) := h2.trans h3
                  calc ‖qCharEval χ z‖ * _ ≤ 1 * (2 * Real.pi * M / (K : ℝ)) :=
                        mul_le_mul h1 h23 (norm_nonneg _) zero_le_one
                    _ = 2 * Real.pi * M / (K : ℝ) := one_mul _
              _ = ((S j).card : ℝ) * (2 * Real.pi * M / (K : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        _ = (∑ j ∈ Finset.range K, ((S j).card : ℝ)) * (2 * Real.pi * M / (K : ℝ)) := by
            rw [← Finset.sum_mul]
        _ = ((qPrimaryBall X).card : ℝ) * (2 * Real.pi * M / (K : ℝ)) := by
            congr 1
            have h1 : (qPrimaryBall X).card = ∑ j ∈ Finset.range K, (S j).card := by
              have hmaps : ∀ z ∈ qPrimaryBall X, ⌊theta z * (K : ℝ)⌋₊ ∈ Finset.range K := by
                intro z hz
                obtain ⟨_, h0, h1⟩ := isPrimary_iff_theta.mp (mem_qPrimaryBall.mp hz).1
                rw [Finset.mem_range]
                exact (Nat.floor_lt (mul_nonneg h0 hKposR.le)).mpr (by nlinarith)
              rw [Finset.card_eq_sum_card_fiberwise hmaps]
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1; ext z; simp only [S, Finset.mem_filter]
              constructor
              · rintro ⟨hz, hfl⟩
                obtain ⟨_, h0, _⟩ := isPrimary_iff_theta.mp (mem_qPrimaryBall.mp hz).1
                exact ⟨hz, (div_le_iff₀ hKposR).mpr (hfl ▸ Nat.floor_le (by positivity)),
                  (lt_div_iff₀ hKposR).mpr (by rw [← hfl]; push_cast; exact Nat.lt_floor_add_one _)⟩
              · rintro ⟨hz, h1, h2⟩
                refine ⟨hz, ?_⟩
                rw [Nat.floor_eq_iff (by obtain ⟨_, h0, _⟩ := isPrimary_iff_theta.mp (mem_qPrimaryBall.mp hz).1; positivity)]
                exact ⟨(div_le_iff₀ hKposR).mp h1, by push_cast at h2; exact (lt_div_iff₀ hKposR).mp h2⟩
            rw [h1, Nat.cast_sum]
        _ ≤ (60 * (X : ℝ)) * (2 * Real.pi * M / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right (card_qPrimaryBall_le_linear hX1) (by positivity)
        _ ≤ 400 * M * (X : ℝ) / (K : ℝ) := by
            have hpi : Real.pi < 4 := Real.pi_lt_four
            have hfrac : 0 ≤ M * (X : ℝ) / (K : ℝ) := by positivity
            have hL : (60 * (X : ℝ)) * (2 * Real.pi * M / (K : ℝ)) = (120 * Real.pi) * (M * (X : ℝ) / (K : ℝ)) := by ring
            have hR : 400 * M * (X : ℝ) / (K : ℝ) = 400 * (M * (X : ℝ) / (K : ℝ)) := by ring
            rw [hL, hR]
            have : 120 * Real.pi ≤ 400 := by
              have h32 : Real.pi < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num)
              linarith
            exact mul_le_mul_of_nonneg_right this hfrac
    -- Now bound ∑ j ∈ range K, phase j * ∑ z ∈ S j, qCharEval χ z via sector lattice counting
    letI : Fintype (QMod d) := fintypeQMod hd
    let R0 : ℝ := 2 * Real.log phi / Real.sqrt 5
    have hmain_zero : ∑ j ∈ Finset.range K, ∑ a : QMod d,
        phase j * χ a * ((R0 * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) = 0 := by
      rcases hne with hχ | hm
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hrew : ∑ a : QMod d, phase j * χ a * ((R0 * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) =
            phase j * ((R0 * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) * ∑ a : QMod d, χ a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hrew, sum_qChar_apply_eq_zero_of_ne_one hχ, mul_zero]
      · by_cases hχ1 : χ = 1
        · subst hχ1
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hrew : ∑ j ∈ Finset.range K, phase j * (1 : QChar d) a *
              ((R0 * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) =
              (1 : QChar d) a * ((R0 * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) *
                ∑ j ∈ Finset.range K, phase j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hrew]
          have hphase_eq : ∀ j ∈ Finset.range K,
              phase j = Complex.exp (-(((2 * Real.pi * (m : ℝ) * ((j : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
            intro j _; dsimp [phase, ω]; rw [charAngle_one hd, add_zero]
          rw [Finset.sum_congr rfl hphase_eq, sum_range_exp_neg_eq_zero hm hK_gt_m, mul_zero]
        · refine Finset.sum_eq_zero fun j _ => ?_
          have hrew : ∑ a : QMod d, phase j * χ a * ((R0 * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) =
              phase j * ((R0 * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) * ∑ a : QMod d, χ a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          rw [hrew, sum_qChar_apply_eq_zero_of_ne_one hχ1, mul_zero]
    have hlat_err :
        ‖∑ j ∈ Finset.range K, phase j * ∑ z ∈ S j, qCharEval χ z‖ ≤
        (K : ℝ) * (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
      have hfib_all : ∑ j ∈ Finset.range K, phase j * ∑ z ∈ S j, qCharEval χ z =
          ∑ j ∈ Finset.range K, ∑ a : QMod d,
            phase j * χ a *
              ((((S j).filter (fun z => qModMk d z = a)).card : ℝ) -
                R0 * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℂ) := by
        rw [← sub_zero (∑ j ∈ Finset.range K, _), ← hmain_zero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfib_j : ∑ z ∈ S j, qCharEval χ z =
            ∑ a : QMod d, χ a * (((S j).filter (fun z => qModMk d z = a)).card : ℂ) := by
          have h1 : ∑ z ∈ S j, qCharEval χ z =
              ∑ a : QMod d, ∑ z ∈ (S j).filter (fun z => qModMk d z = a), qCharEval χ z := by
            symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
          rw [h1]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hc : ∑ z ∈ (S j).filter (fun z => qModMk d z = a), qCharEval χ z =
              ∑ _z ∈ (S j).filter (fun z => qModMk d z = a), χ a :=
            Finset.sum_congr rfl fun z hz => by unfold qCharEval; rw [(Finset.mem_filter.mp hz).2]
          rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hfib_j, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      rw [hfib_all]
      calc ‖∑ j ∈ Finset.range K, ∑ a : QMod d, _‖
          ≤ ∑ j ∈ Finset.range K, ‖∑ a : QMod d, _‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range K, ∑ a : QMod d, ‖phase j * χ a *
              ((((S j).filter (fun z => qModMk d z = a)).card : ℝ) -
                R0 * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℂ)‖ :=
            Finset.sum_le_sum fun j _ => norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range K, ∑ _a : QMod d, (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul, norm_mul, hphase_norm j, one_mul]
            have h1 : ‖χ a‖ ≤ 1 := norm_qChar_le_one hd χ a
            obtain ⟨r, rfl⟩ := qModMk_surjective d a
            have hfilt : (S j).filter (fun z => qModMk d z = qModMk d r) =
                (qSector (X : ℝ) ((j : ℝ) / (K : ℝ)) (((j + 1 : ℕ) : ℝ) / (K : ℝ))).filter (fun z => d ∣ z - r) := by
              rw [hS_eq_qSector j hj]; ext z; simp [qModMk_eq_iff]
            have hcast : ((((S j).filter (fun z => qModMk d z = qModMk d r)).card : ℝ) -
                R0 * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℂ) =
                (((((qSector (X : ℝ) ((j : ℝ) / (K : ℝ)) (((j + 1 : ℕ) : ℝ) / (K : ℝ))).filter
                    (fun z => d ∣ z - r)).card : ℝ) -
                  R0 * (((j + 1 : ℕ) : ℝ) / (K : ℝ) - (j : ℝ) / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) := by
              rw [hfilt]; push_cast
              have hsub : ((j : ℂ) + 1) / (K : ℂ) - (j : ℂ) / (K : ℂ) = 1 / (K : ℂ) := by
                rw [← sub_div]; ring
              rw [hsub]
            have hjK : j < K := Finset.mem_range.mp hj
            have hsec := card_sector_congruence_approx (X := (X : ℝ)) (Nat.cast_nonneg X) hd r
              (α := (j : ℝ) / (K : ℝ)) (β := ((j + 1 : ℕ) : ℝ) / (K : ℝ))
              (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) j) hKposR.le])
              (div_le_div_of_nonneg_right (by push_cast; linarith) hKposR.le)
              (by have : ((j + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 :=
                    (div_le_one hKposR).mpr (by exact_mod_cast (show j + 1 ≤ K by omega))
                  linarith)
            rw [hcast, Complex.norm_real, Real.norm_eq_abs]
            have h2 : ‖χ (qModMk d r)‖ * _ ≤ 1 * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) :=
              mul_le_mul h1 hsec (abs_nonneg _) zero_le_one
            linarith
        _ = (K : ℝ) * (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
            simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, card_qMod hd, nsmul_eq_mul]
            ring
    -- Combine happrox_err and hlat_err!
    have hcomb : ‖∑ z ∈ qPrimaryBall X, psiChar χ m z‖ ≤
        400 * M * (X : ℝ) / (K : ℝ) +
        (K : ℝ) * (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
      rw [hpart_ball]
      have htri := norm_add_le
        ((∑ j ∈ Finset.range K, ∑ z ∈ S j, psiChar χ m z) -
          ∑ j ∈ Finset.range K, phase j * ∑ z ∈ S j, qCharEval χ z)
        (∑ j ∈ Finset.range K, phase j * ∑ z ∈ S j, qCharEval χ z)
      rw [sub_add_cancel] at htri
      linarith
    -- Simplify both terms in terms of Q^{1/4} * X^{3/4}
    have hterm1 : M * (X : ℝ) / (K : ℝ) ≤ Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
      have hle : M * (X : ℝ) / (K : ℝ) ≤ M * (X : ℝ) / K0 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hK_ge
      refine hle.trans_eq ?_
      dsimp [K0, Q]
      rw [Real.div_rpow (by positivity) hqn_pos.le, Real.mul_rpow (by positivity) hXpos.le,
        Real.mul_rpow hqn_pos.le (by positivity)]
      have hM_eq : M / (M ^ 2) ^ (1 / 4 : ℝ) = (M ^ 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hMpos.le]
        have hpos : (0 : ℝ) < M ^ (((2 : ℕ) : ℝ) * (1 / 4 : ℝ)) := Real.rpow_pos_of_pos hMpos _
        rw [div_eq_iff hpos.ne', ← Real.rpow_add hMpos]
        norm_num
      have hX_eq : (X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
        have hpos : (0 : ℝ) < (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hXpos _
        rw [div_eq_iff hpos.ne', ← Real.rpow_add hXpos]; norm_num
      have hqn_r : (qnorm d : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hqn_pos _).ne'
      have hM_r : (M ^ 2) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (pow_pos hMpos 2) _).ne'
      have hX_r : (X : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
      calc M * (X : ℝ) / ((M ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) / (qnorm d : ℝ) ^ (1 / 4 : ℝ))
          = (M / (M ^ 2) ^ (1 / 4 : ℝ)) * ((X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) * (qnorm d : ℝ) ^ (1 / 4 : ℝ) := by
            field_simp [hqn_r, hM_r, hX_r]
        _ = (M ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) * (qnorm d : ℝ) ^ (1 / 4 : ℝ) := by
            rw [hM_eq, hX_eq]
        _ = (qnorm d : ℝ) ^ (1 / 4 : ℝ) * (M ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by ring
    have hterm2 : K0 * (qnorm d : ℝ) * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) =
        Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp [K0, Q]
      rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hqn_pos.le,
        Real.div_rpow hXpos.le hqn_pos.le, Real.mul_rpow (by positivity) hXpos.le,
        Real.mul_rpow hqn_pos.le (by positivity)]
      have hqn_eq : (qnorm d : ℝ) / ((qnorm d : ℝ) ^ (1 / 4 : ℝ) * (qnorm d : ℝ) ^ (1 / 2 : ℝ)) =
          (qnorm d : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hqn_pos]
        have hpos : (0 : ℝ) < (qnorm d : ℝ) ^ (1 / 4 + 1 / 2 : ℝ) := Real.rpow_pos_of_pos hqn_pos _
        rw [div_eq_iff hpos.ne', ← Real.rpow_add hqn_pos]; norm_num
      have hX_eq : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have h1 : (qnorm d : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hqn_pos _).ne'
      have h2 : (qnorm d : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hqn_pos _).ne'
      calc (M ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) / (qnorm d : ℝ) ^ (1 / 4 : ℝ) *
            (qnorm d : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / (qnorm d : ℝ) ^ (1 / 2 : ℝ))
          = ((qnorm d : ℝ) / ((qnorm d : ℝ) ^ (1 / 4 : ℝ) * (qnorm d : ℝ) ^ (1 / 2 : ℝ))) *
            (M ^ 2) ^ (1 / 4 : ℝ) * ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by
            field_simp [h1, h2]
        _ = (qnorm d : ℝ) ^ (1 / 4 : ℝ) * (M ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
            rw [hqn_eq, hX_eq]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (X : ℝ) / (qnorm d : ℝ) := by
        rw [one_le_div hqn_pos]
        have hM2 : 1 ≤ M ^ 2 := by nlinarith [hM1]
        have : (qnorm d : ℝ) ≤ Q := by dsimp [Q]; nlinarith [hqn_pos]
        linarith
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h1
    have hlat2 : (K : ℝ) * (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) ≤
        100 * Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : 40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10 ≤
          50 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) := by linarith
      calc (K : ℝ) * (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10)
          ≤ (2 * K0) * (qnorm d : ℝ) * (50 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ))) := by
            have hKqn : (K : ℝ) * (qnorm d : ℝ) ≤ (2 * K0) * (qnorm d : ℝ) :=
              mul_le_mul_of_nonneg_right hK_le hqn_pos.le
            exact mul_le_mul hKqn h1 (by positivity) (by positivity)
        _ = 100 * (K0 * (qnorm d : ℝ) * Real.sqrt ((X : ℝ) / (qnorm d : ℝ))) := by ring
        _ = 100 * Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by rw [hterm2]; ring
    have hterm1' : 400 * M * (X : ℝ) / (K : ℝ) ≤ 400 * Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
      have hrew : 400 * M * (X : ℝ) / (K : ℝ) = 400 * (M * (X : ℝ) / (K : ℝ)) := by ring
      rw [hrew]; linarith
    have hQX_nn : 0 ≤ Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
    linarith

end

end QGold5Mitsui
