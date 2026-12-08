import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic

namespace GaussianChen

noncomputable section

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Quotient ring GMod d and its cardinalities -/

/-- The quotient ring Z[i] / (d). -/
abbrev GMod (d : GaussianInt) := GaussianInt ⧸ Ideal.span ({d} : Set GaussianInt)

/-- Canonical ring homomorphism Z[i] -> GMod d. -/
def gModMk (d : GaussianInt) : GaussianInt →+* GMod d :=
  Ideal.Quotient.mk (Ideal.span ({d} : Set GaussianInt))

lemma gModMk_surjective (d : GaussianInt) : Function.Surjective (gModMk d) :=
  Ideal.Quotient.mk_surjective

lemma gModMk_eq_iff {d x y : GaussianInt} : gModMk d x = gModMk d y ↔ d ∣ x - y := by
  rw [gModMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma gModMk_eq_zero_iff {d x : GaussianInt} : gModMk d x = 0 ↔ d ∣ x := by
  have h := gModMk_eq_iff (d := d) (x := x) (y := 0)
  simpa using h

lemma isUnit_gModMk_iff {d a : GaussianInt} : IsUnit (gModMk d a) ↔ IsCoprime a d := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := gModMk_surjective d (u⁻¹ : (GMod d)ˣ).val
    have hmul : gModMk d (a * b) = gModMk d 1 := by
      rw [map_mul, map_one, hb, ← hu]
      exact u.mul_inv
    rw [gModMk_eq_iff] at hmul
    rcases hmul with ⟨k, hk⟩
    refine ⟨b, -k, ?_⟩
    calc b * a + -k * d = a * b - d * k := by ring
      _ = 1 := by rw [← hk]; ring
  · rintro ⟨b, c, hbc⟩
    refine isUnit_iff_exists_inv.2 ⟨gModMk d b, ?_⟩
    rw [← map_mul, ← map_one (gModMk d), gModMk_eq_iff]
    refine ⟨-c, ?_⟩
    calc a * b - 1 = -(c * d) := by linear_combination hbc
      _ = d * (-c) := by ring

lemma gMod_subsingleton_of_isUnit {d : GaussianInt} (hd : IsUnit d) : Subsingleton (GMod d) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := gModMk_surjective d x
  obtain ⟨b, rfl⟩ := gModMk_surjective d y
  rw [gModMk_eq_iff]
  exact hd.dvd

lemma finite_gMod {d : GaussianInt} (hd : d ≠ 0) : Finite (GMod d) := by
  have hsurj : Function.Surjective (fun z : {z : GaussianInt // z ∈ gBall (gnorm d)} => gModMk d z.1) := by
    intro x
    obtain ⟨a, rfl⟩ := gModMk_surjective d x
    let q : GaussianInt := a / d
    let r : GaussianInt := a - d * q
    have hdc : (d : ℂ) ≠ 0 := by simpa using hd
    have hr_lt : gnorm r < gnorm d := by
      have hrc : (r : ℂ) = (d : ℂ) * ((a : ℂ) / (d : ℂ) - (q : ℂ)) := by
        simp only [r, GaussianInt.toComplex_sub, GaussianInt.toComplex_mul]
        field_simp [hdc]
      have hre : |((a : ℂ) / (d : ℂ) - (q : ℂ)).re| ≤ 1 / 2 := by
        rw [Complex.sub_re, GaussianInt.toComplex_re_div]
        exact abs_sub_round _
      have him : |((a : ℂ) / (d : ℂ) - (q : ℂ)).im| ≤ 1 / 2 := by
        rw [Complex.sub_im, GaussianInt.toComplex_im_div]
        exact abs_sub_round _
      have hnsq_lt : Complex.normSq ((a : ℂ) / (d : ℂ) - (q : ℂ)) < 1 := by
        rw [Complex.normSq_apply]
        have h1 : ((a : ℂ) / (d : ℂ) - (q : ℂ)).re ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((a : ℂ) / (d : ℂ) - (q : ℂ)).re]
        have h2 : ((a : ℂ) / (d : ℂ) - (q : ℂ)).im ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((a : ℂ) / (d : ℂ) - (q : ℂ)).im]
        nlinarith
      have hgn_r : (gnorm r : ℝ) = (gnorm d : ℝ) * Complex.normSq ((a : ℂ) / (d : ℂ) - (q : ℂ)) := by
        have h1 : (gnorm r : ℝ) = Complex.normSq (r : ℂ) := by
          rw [← GaussianInt.intCast_real_norm]; exact_mod_cast gnorm_coe_int r
        have h2 : (gnorm d : ℝ) = Complex.normSq (d : ℂ) := by
          rw [← GaussianInt.intCast_real_norm]; exact_mod_cast gnorm_coe_int d
        rw [h1, h2, hrc, map_mul]
      have hgn_d_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd
      have hlt_real : (gnorm r : ℝ) < (gnorm d : ℝ) := by nlinarith
      exact_mod_cast hlt_real
    have hr_mem : r ∈ gBall (gnorm d) := mem_gBall.2 hr_lt.le
    refine ⟨⟨r, hr_mem⟩, ?_⟩
    rw [gModMk_eq_iff]
    exact ⟨-q, by simp only [r]; ring⟩
  exact Finite.of_surjective _ hsurj

/-- Fintype instance on GMod d for nonzero d. -/
def fintypeGMod {d : GaussianInt} (hd : d ≠ 0) : Fintype (GMod d) :=
  @Fintype.ofFinite _ (finite_gMod hd)

/-- Cardinality of GMod d equals gnorm d, via disk lattice counting. -/
lemma card_gMod {d : GaussianInt} (hd : d ≠ 0) [Fintype (GMod d)] :
    Fintype.card (GMod d) = gnorm d := by
  let C : ℕ := Fintype.card (GMod d)
  let N : ℕ := gnorm d
  have hNpos : 0 < N := (gnorm_pos_iff d).2 hd
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  -- For every X, compare gBall_card_approx with the sum over residue classes a : GMod d
  have hdiff_bound : ∀ X : ℕ,
      |Real.pi * (X : ℝ) - (C : ℝ) * (Real.pi * (X : ℝ) / (N : ℝ))| ≤
        (10 * Real.sqrt (X : ℝ) + 29) +
        (C : ℝ) * (10 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 29) := by
    intro X
    have hpart : ((gBall X).card : ℝ) =
        ∑ a : GMod d, (((gBall X).filter (fun z => gModMk d z = a)).card : ℝ) := by
      have hnat : (gBall X).card =
          ∑ a : GMod d, ((gBall X).filter (fun z => gModMk d z = a)).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise
          (f := gModMk d) (s := gBall X) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
      exact_mod_cast hnat
    have hsum_err :
        |((gBall X).card : ℝ) - (C : ℝ) * (Real.pi * (X : ℝ) / (N : ℝ))| ≤
        (C : ℝ) * (10 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 29) := by
      have hconst : (C : ℝ) * (Real.pi * (X : ℝ) / (N : ℝ)) =
          ∑ _a : GMod d, (Real.pi * (X : ℝ) / (N : ℝ)) := by
        simp [C]
      rw [hpart, hconst, ← Finset.sum_sub_distrib]
      calc |∑ a : GMod d, ((((gBall X).filter (fun z => gModMk d z = a)).card : ℝ) -
              Real.pi * (X : ℝ) / (N : ℝ))|
          ≤ ∑ a : GMod d, |(((gBall X).filter (fun z => gModMk d z = a)).card : ℝ) -
              Real.pi * (X : ℝ) / (N : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : GMod d, (10 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 29) := by
            refine Finset.sum_le_sum fun a _ => ?_
            obtain ⟨r, rfl⟩ := gModMk_surjective d a
            have hfilt : (gBall X).filter (fun z => gModMk d z = gModMk d r) =
                (gBall X).filter (fun z => d ∣ z - r) := by
              ext z; simp [gModMk_eq_iff]
            rw [hfilt]
            exact congruence_disk_card X hd r
        _ = (C : ℝ) * (10 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 29) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hball := gBall_card_approx X
    have htri : |Real.pi * (X : ℝ) - (C : ℝ) * (Real.pi * (X : ℝ) / (N : ℝ))| ≤
        |Real.pi * (X : ℝ) - ((gBall X).card : ℝ)| +
        |((gBall X).card : ℝ) - (C : ℝ) * (Real.pi * (X : ℝ) / (N : ℝ))| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (Real.pi * (X : ℝ)) ((gBall X).card : ℝ)] at htri
    linarith
  -- Choose M huge so X = M^2 forces |N - C| < 1
  let M : ℕ := 100 * (C + 1) * (N + 1) + 100
  have hbound := hdiff_bound (M ^ 2)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqrt_M2 : Real.sqrt ((M ^ 2 : ℕ) : ℝ) = (M : ℝ) := by
    push_cast; exact Real.sqrt_sq hMpos.le
  have hsqrt_div : Real.sqrt (((M ^ 2 : ℕ) : ℝ) / (N : ℝ)) ≤ (M : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hle : ((M ^ 2 : ℕ) : ℝ) / (N : ℝ) ≤ ((M ^ 2 : ℕ) : ℝ) :=
      div_le_self (Nat.cast_nonneg _) hN1
    exact (Real.sqrt_le_sqrt hle).trans hsqrt_M2.le
  have hlhs :
      |Real.pi * ((M ^ 2 : ℕ) : ℝ) - (C : ℝ) * (Real.pi * ((M ^ 2 : ℕ) : ℝ) / (N : ℝ))| =
      (Real.pi * (M : ℝ) ^ 2 / (N : ℝ)) * |(N : ℝ) - (C : ℝ)| := by
    have hrew : Real.pi * ((M ^ 2 : ℕ) : ℝ) - (C : ℝ) * (Real.pi * ((M ^ 2 : ℕ) : ℝ) / (N : ℝ)) =
        (Real.pi * (M : ℝ) ^ 2 / (N : ℝ)) * ((N : ℝ) - (C : ℝ)) := by
      push_cast; field_simp [hNposR.ne']
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
  rw [hlhs, hsqrt_M2] at hbound
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlt1 : |(N : ℝ) - (C : ℝ)| < 1 := by
    by_contra hge
    push Not at hge
    have h1 : Real.pi * (M : ℝ) ^ 2 / (N : ℝ) ≤
        (10 * (M : ℝ) + 29) + (C : ℝ) * (10 * (M : ℝ) + 29) := by
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ Real.pi * (M : ℝ) ^ 2 / (N : ℝ))
      have hrhs : (10 * (M : ℝ) + 29) + (C : ℝ) * (10 * Real.sqrt (((M ^ 2 : ℕ) : ℝ) / (N : ℝ)) + 29) ≤
          (10 * (M : ℝ) + 29) + (C : ℝ) * (10 * (M : ℝ) + 29) := by
        have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
        nlinarith
      linarith
    have h2 : 3 * (M : ℝ) ^ 2 ≤ (N : ℝ) * (((C : ℝ) + 1) * (10 * (M : ℝ) + 29)) := by
      have h1' : Real.pi * (M : ℝ) ^ 2 ≤ (N : ℝ) * (((C : ℝ) + 1) * (10 * (M : ℝ) + 29)) := by
        have := (div_le_iff₀ hNposR).1 h1
        linarith
      nlinarith
    have hM_def : (M : ℝ) = 100 * ((C : ℝ) + 1) * ((N : ℝ) + 1) + 100 := by
      dsimp only [M]; push_cast; ring
    have hM_ge : 100 * ((C : ℝ) + 1) * (N : ℝ) ≤ (M : ℝ) := by
      have hCnn : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      nlinarith
    have h29 : (29 : ℝ) ≤ (M : ℝ) := by
      have hCnn : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      nlinarith
    nlinarith
  have hNC_int : |(N : ℤ) - (C : ℤ)| < 1 := by
    have : ((|(N : ℤ) - (C : ℤ)| : ℤ) : ℝ) < (1 : ℝ) := by
      simpa using hlt1
    exact_mod_cast this
  have hNC : N = C := by
    rcases abs_lt.1 hNC_int with ⟨h1, h2⟩
    omega
  exact hNC.symm

/-- For e | d, elements of GMod d divisible by e correspond bijectively to GMod (d / e). -/
lemma card_gMod_dvd_filter {d e : GaussianInt} (hd : d ≠ 0) (hed : e ∣ d) [Fintype (GMod d)] :
    (Finset.univ.filter (fun x : GMod d => ∃ y : GMod d, x = gModMk d e * y)).card =
      gnorm d / gnorm e := by
  obtain ⟨q, hq⟩ := hed
  have he0 : e ≠ 0 := fun h0 => hd (by rw [hq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 => hd (by rw [hq, h0, mul_zero])
  let : Fintype (GMod q) := fintypeGMod hq0
  have hdiv : gnorm d / gnorm e = gnorm q := by
    rw [hq, gnorm_mul, Nat.mul_div_cancel_left _ ((gnorm_pos_iff e).2 he0)]
  rw [hdiv, ← card_gMod hq0]
  -- Define well-defined injection GMod q -> GMod d sending [y]_q |-> [e * y]_d
  let f : GMod q → GMod d := Quotient.lift (fun y => gModMk d (e * y)) (by
    intro y1 y2 hrel
    have hqy : q ∣ y1 - y2 := by
      have h1 : gModMk q y1 = gModMk q y2 := Quotient.sound hrel
      exact gModMk_eq_iff.1 h1
    rw [gModMk_eq_iff, hq]
    rcases hqy with ⟨k, hk⟩
    exact ⟨k, by calc e * y1 - e * y2 = e * (y1 - y2) := by ring
      _ = e * (q * k) := by rw [hk]
      _ = e * q * k := by ring⟩)
  symm
  refine Finset.card_bij (fun y _ => f y) ?_ ?_ ?_
  · intro y _
    obtain ⟨a, rfl⟩ := gModMk_surjective q y
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, gModMk d a, ?_⟩
    change gModMk d (e * a) = gModMk d e * gModMk d a
    rw [map_mul]
  · intro y1 _ y2 _ heq
    obtain ⟨a1, rfl⟩ := gModMk_surjective q y1
    obtain ⟨a2, rfl⟩ := gModMk_surjective q y2
    have h1 : gModMk d (e * a1) = gModMk d (e * a2) := heq
    rw [gModMk_eq_iff, hq] at h1
    rcases h1 with ⟨k, hk⟩
    rw [gModMk_eq_iff]
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ he0
    calc e * (a1 - a2) = e * a1 - e * a2 := by ring
      _ = e * q * k := hk
      _ = e * (q * k) := by ring
  · intro x hx
    rcases Finset.mem_filter.1 hx with ⟨_, y, rfl⟩
    obtain ⟨a, rfl⟩ := gModMk_surjective d y
    refine ⟨gModMk q a, Finset.mem_univ _, ?_⟩
    change gModMk d (e * a) = gModMk d e * gModMk d a
    rw [map_mul]

/-- Cardinality of (GMod d)^* equals gPhi d, via Mobius inversion on GMod d. -/
lemma card_gMod_units {d : GaussianInt} (hd : d ≠ 0) [Fintype (GMod d)] [Fintype (GMod d)ˣ] :
    Fintype.card (GMod d)ˣ = gPhi d := by
  have hcard_units : (Fintype.card (GMod d)ˣ : ℝ) =
      ∑ x : GMod d, if IsUnit x then (1 : ℝ) else 0 := by
    have hnat : Fintype.card (GMod d)ˣ = (Finset.univ.filter (fun x : GMod d => IsUnit x)).card := by
      refine Finset.card_bij (fun (u : (GMod d)ˣ) _ => (u : GMod d)) ?_ ?_ ?_
      · intro u _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u.isUnit⟩
      · intro u1 _ u2 _ h; exact Units.ext h
      · intro x hx
        rcases Finset.mem_filter.1 hx with ⟨_, hu⟩
        exact ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
    rw [hnat, Finset.sum_boole]
  -- Express 1_{IsUnit x} via sum over e in gDivisors d of gMu e * 1_{e | x}
  have hind : ∀ x : GMod d, (if IsUnit x then (1 : ℝ) else 0) =
      ∑ e ∈ gDivisors d,
        if (∃ y : GMod d, x = gModMk d e * y) then (gMu e : ℝ) else 0 := by
    intro x
    obtain ⟨a, rfl⟩ := gModMk_surjective d x
    have hdiv_iff : ∀ e ∈ gDivisors d,
        (∃ y : GMod d, gModMk d a = gModMk d e * y) ↔ e ∣ a := by
      intro e he
      have hed : e ∣ d := (mem_gDivisors.1 he).2.2
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨b, rfl⟩ := gModMk_surjective d y
        rw [← map_mul, gModMk_eq_iff] at hy
        have h1 : e ∣ a - e * b := dvd_trans hed hy
        rcases h1 with ⟨k, hk⟩
        exact ⟨b + k, by linear_combination hk⟩
      · rintro ⟨b, rfl⟩
        exact ⟨gModMk d b, by rw [map_mul]⟩
    let g := EuclideanDomain.gcd a d
    have hg0 : g ≠ 0 := fun h0 => hd (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_right a d))
    have hg_div : gDivisors g = (gDivisors d).filter (fun e => e ∣ a) := by
      ext e
      simp only [mem_filter, mem_gDivisors]
      constructor
      · rintro ⟨_, hpe, heg⟩
        exact ⟨⟨hd, hpe, dvd_trans heg (EuclideanDomain.gcd_dvd_right a d)⟩,
          dvd_trans heg (EuclideanDomain.gcd_dvd_left a d)⟩
      · rintro ⟨⟨_, hpe, hed⟩, hea⟩
        exact ⟨hg0, hpe, EuclideanDomain.dvd_gcd hea hed⟩
    have hsum_eq : ∑ e ∈ gDivisors d,
        (if (∃ y : GMod d, gModMk d a = gModMk d e * y) then (gMu e : ℝ) else 0) =
        ((∑ e ∈ gDivisors g, gMu e : ℤ) : ℝ) := by
      rw [hg_div, Int.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => by simp [hdiv_iff e he]
    rw [hsum_eq, sum_gDivisors_gMu hg0]
    have hunit_iff : IsUnit (gModMk d a) ↔ IsUnit g := by
      rw [isUnit_gModMk_iff]
      constructor
      · rintro ⟨u, v, huv⟩
        have hd1 : g ∣ u * a + v * d :=
          dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left a d) u)
                  (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right a d) v)
        rw [huv] at hd1
        exact isUnit_of_dvd_one hd1
      · rintro ⟨u, hu⟩
        refine ⟨((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdA a d,
                ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdB a d, ?_⟩
        have hbez : g = a * EuclideanDomain.gcdA a d + d * EuclideanDomain.gcdB a d :=
          EuclideanDomain.gcd_eq_gcd_ab a d
        calc ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdA a d * a +
              ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdB a d * d
            = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * g := by rw [hbez]; ring
          _ = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt) := by rw [hu]
          _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    by_cases hu : IsUnit (gModMk d a)
    · have hug : IsUnit g := hunit_iff.1 hu
      simp [hu, hug]
    · have hug : ¬ IsUnit g := fun h => hu (hunit_iff.2 h)
      simp [hu, hug]
  suffices hreal : (Fintype.card (GMod d)ˣ : ℝ) = (gPhi d : ℝ) by exact_mod_cast hreal
  rw [hcard_units]
  calc ∑ x : GMod d, (if IsUnit x then (1 : ℝ) else 0)
      = ∑ x : GMod d, ∑ e ∈ gDivisors d,
          if (∃ y : GMod d, x = gModMk d e * y) then (gMu e : ℝ) else 0 :=
        Finset.sum_congr rfl fun x _ => hind x
    _ = ∑ e ∈ gDivisors d, ∑ x : GMod d,
          if (∃ y : GMod d, x = gModMk d e * y) then (gMu e : ℝ) else 0 := Finset.sum_comm
    _ = ∑ e ∈ gDivisors d, (gMu e : ℝ) * ((gnorm d : ℝ) / (gnorm e : ℝ)) := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
          card_gMod_dvd_filter hd (mem_gDivisors.1 he).2.2]
        congr 1
        have he0 : e ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 he).2.1
        have hgn_dvd : gnorm e ∣ gnorm d := gnorm_dvd_of_dvd (mem_gDivisors.1 he).2.2
        have hne : (gnorm e : ℝ) ≠ 0 := by exact_mod_cast ((gnorm_pos_iff e).2 he0).ne'
        rw [Nat.cast_div hgn_dvd hne]
    _ = (gnorm d : ℝ) * ∑ e ∈ gDivisors d, (gMu e : ℝ) / (gnorm e : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
    _ = (gnorm d : ℝ) * ((gPhi d : ℝ) / (gnorm d : ℝ)) := by rw [sum_gDivisors_gMu_div_gnorm hd]
    _ = (gPhi d : ℝ) := by
        have hgn0 : (gnorm d : ℝ) ≠ 0 := by exact_mod_cast ((gnorm_pos_iff d).2 hd).ne'
        field_simp [hgn0]

/-- Canonical ring map GMod d2 -> GMod d1 whenever d1 | d2. -/
def gModMap {d1 d2 : GaussianInt} (h : d1 ∣ d2) : GMod d2 →+* GMod d1 :=
  Ideal.Quotient.lift (Ideal.span ({d2} : Set GaussianInt)) (gModMk d1) (by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    exact gModMk_eq_zero_iff.2 (dvd_trans h hx))

lemma gModMap_mk {d1 d2 : GaussianInt} (h : d1 ∣ d2) (a : GaussianInt) :
    gModMap h (gModMk d2 a) = gModMk d1 a := rfl

lemma gModMap_surjective {d1 d2 : GaussianInt} (h : d1 ∣ d2) :
    Function.Surjective (gModMap h) := by
  intro x
  obtain ⟨a, rfl⟩ := gModMk_surjective d1 x
  exact ⟨gModMk d2 a, rfl⟩

/-- Surjectivity on units: (GMod d2)^* -> (GMod d1)^* for d1 | d2 (d2 != 0). -/
lemma gModUnitsMap_surjective {d1 d2 : GaussianInt} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Surjective (Units.map (gModMap h : GMod d2 →* GMod d1)) := by
  intro u
  obtain ⟨a, ha⟩ := gModMk_surjective d1 (u : GMod d1)
  have hd1 : d1 ≠ 0 := fun h0 => hd2 (zero_dvd_iff.1 (h0 ▸ h))
  have ha_cop : IsCoprime a d1 := isUnit_gModMk_iff.1 (ha ▸ u.isUnit)
  -- Pick k = prod of primary primes dividing d2 that divide neither d1 nor a
  let S := (gPrimeFactors d2).filter (fun p => ¬ p ∣ d1 ∧ ¬ p ∣ a)
  let k : GaussianInt := ∏ p ∈ S, p
  let b : GaussianInt := a + d1 * k
  have hb_cop : IsCoprime b d2 := by
    let g := EuclideanDomain.gcd b d2
    have hg0 : g ≠ 0 := fun h0 => hd2 (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_right b d2))
    have hgu : IsUnit g := by
      by_contra hnu
      obtain ⟨q, hq, hqg⟩ := exists_prime_and_dvd_of_not_isUnit hg0 hnu
      let p := primary q
      have hpp : IsPrimaryPrime p := isPrimaryPrime_primary hq
      have hpg : p ∣ g := (primary_associated q).dvd_iff_dvd_left.2 hqg
      have hpb : p ∣ b := dvd_trans hpg (EuclideanDomain.gcd_dvd_left b d2)
      have hpd2 : p ∣ d2 := dvd_trans hpg (EuclideanDomain.gcd_dvd_right b d2)
      have hp_mem : p ∈ gPrimeFactors d2 := mem_gPrimeFactors.2 ⟨hd2, hpp, hpd2⟩
      by_cases hpd1 : p ∣ d1
      · have hpa : p ∣ a := by
          have h1 : p ∣ d1 * k := dvd_mul_of_dvd_left hpd1 k
          rcases hpb with ⟨r1, hr1⟩
          rcases h1 with ⟨r2, hr2⟩
          exact ⟨r1 - r2, by linear_combination hr1 - hr2⟩
        rcases ha_cop with ⟨x, y, hxy⟩
        have h1 : p ∣ x * a + y * d1 :=
          dvd_add (dvd_mul_of_dvd_right hpa x) (dvd_mul_of_dvd_right hpd1 y)
        rw [hxy] at h1
        exact hpp.2.not_isUnit (isUnit_of_dvd_one h1)
      · by_cases hpa : p ∣ a
        · have hpk : p ∣ d1 * k := by
            rcases hpb with ⟨r1, hr1⟩
            rcases hpa with ⟨r2, hr2⟩
            exact ⟨r1 - r2, by linear_combination hr1 - hr2⟩
          rcases hpp.2.dvd_or_dvd hpk with hd1' | hk'
          · exact hpd1 hd1'
          · obtain ⟨r, hrS, hpr⟩ := prime_dvd_finset_prod hpp.2 hk'
            have hr_mem := mem_filter.1 hrS
            have hrpp := (mem_gPrimeFactors.1 hr_mem.1).2.1
            have hpeq : p = r := by
              by_contra hne
              exact primaryPrime_not_dvd_of_ne hpp hrpp hne hpr
            exact hr_mem.2.2 (hpeq ▸ hpa)
        · have hpS : p ∈ S := mem_filter.2 ⟨hp_mem, hpd1, hpa⟩
          have hpk : p ∣ k := Finset.dvd_prod_of_mem _ hpS
          have hpdk : p ∣ d1 * k := dvd_mul_of_dvd_right hpk d1
          have hpa' : p ∣ a := by
            rcases hpb with ⟨r1, hr1⟩
            rcases hpdk with ⟨r2, hr2⟩
            exact ⟨r1 - r2, by linear_combination hr1 - hr2⟩
          exact hpa hpa'
    rcases hgu with ⟨v, hv⟩
    refine ⟨((v⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdA b d2,
            ((v⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdB b d2, ?_⟩
    have hbez : g = b * EuclideanDomain.gcdA b d2 + d2 * EuclideanDomain.gcdB b d2 :=
      EuclideanDomain.gcd_eq_gcd_ab b d2
    calc ((v⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdA b d2 * b +
          ((v⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdB b d2 * d2
        = ((v⁻¹ : GaussianIntˣ) : GaussianInt) * g := by rw [hbez]; ring
      _ = ((v⁻¹ : GaussianIntˣ) : GaussianInt) * (v : GaussianInt) := by rw [hv]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hbu : IsUnit (gModMk d2 b) := isUnit_gModMk_iff.2 hb_cop
  refine ⟨hbu.unit, Units.ext ?_⟩
  change gModMap h (gModMk d2 b) = (u : GMod d1)
  rw [gModMap_mk, ← ha, gModMk_eq_iff]
  exact ⟨k, by simp [b]⟩

/-! ### Part 2: Multiplicative characters on GMod d, orthogonality, evenness, and character sums -/

/-- Multiplicative characters on Z[i] / (d). -/
abbrev GaussianChar (d : GaussianInt) := MulChar (GMod d) ℂ

/-- Evaluation of a Gaussian character on Z[i]. -/
def gCharEval {d : GaussianInt} (χ : GaussianChar d) (z : GaussianInt) : ℂ :=
  χ (gModMk d z)

lemma gCharEval_mul {d : GaussianInt} (χ : GaussianChar d) (x y : GaussianInt) :
    gCharEval χ (x * y) = gCharEval χ x * gCharEval χ y := by
  simp [gCharEval, map_mul]

lemma gCharEval_one {d : GaussianInt} (χ : GaussianChar d) : gCharEval χ 1 = 1 := by
  simp [gCharEval]

lemma gCharEval_eq_zero_of_not_isCoprime {d : GaussianInt} (χ : GaussianChar d) {z : GaussianInt}
    (h : ¬ IsCoprime z d) : gCharEval χ z = 0 := by
  unfold gCharEval
  exact MulChar.map_nonunit χ (fun hu => h (isUnit_gModMk_iff.1 hu))

lemma gCharEval_ne_zero_iff {d : GaussianInt} (χ : GaussianChar d) (z : GaussianInt) :
    gCharEval χ z ≠ 0 ↔ IsCoprime z d := by
  rw [gCharEval, MulChar.apply_ne_zero_iff, isUnit_gModMk_iff]

lemma norm_gChar_apply {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (x : GMod d) :
    ‖χ x‖ = if IsUnit x then 1 else 0 := by
  have : Finite (GMod d) := finite_gMod hd
  by_cases hu : IsUnit x
  · simp only [hu, ↓reduceIte]
    rcases hu with ⟨u, rfl⟩
    have hpow : χ (u : GMod d) ^ orderOf u = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
        Units.val_one, map_one]
    have hnorm_pow : ‖χ (u : GMod d)‖ ^ orderOf u = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < orderOf u := orderOf_pos u
    have hne0 : orderOf u ≠ 0 := hpos.ne'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 : ‖χ (u : GMod d)‖ ^ orderOf u < 1 ^ orderOf u :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) hne0
      simp at hlt1; linarith
    · have hgt1 : 1 ^ orderOf u < ‖χ (u : GMod d)‖ ^ orderOf u :=
        pow_lt_pow_left₀ hgt (by norm_num) hne0
      simp at hgt1; linarith
  · simp [hu, MulChar.map_nonunit χ hu]

lemma norm_gChar_le_one {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (x : GMod d) :
    ‖χ x‖ ≤ 1 := by
  rw [norm_gChar_apply hd χ x]
  split_ifs <;> norm_num

lemma norm_gCharEval_le_one {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (z : GaussianInt) :
    ‖gCharEval χ z‖ ≤ 1 :=
  norm_gChar_le_one hd χ (gModMk d z)

lemma star_gChar_apply {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (x : GMod d) :
    starRingEnd ℂ (χ x) = χ⁻¹ x := by
  by_cases hu : IsUnit x
  · have hn : ‖χ x‖ = 1 := by rw [norm_gChar_apply hd χ x]; simp [hu]
    have hmul : starRingEnd ℂ (χ x) * χ x = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      simp
    have hinv : χ⁻¹ x * χ x = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
    have hne : χ x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    exact mul_right_cancel₀ hne (hmul.trans hinv.symm)
  · simp [MulChar.map_nonunit χ hu, MulChar.map_nonunit χ⁻¹ hu]

/-- Fintype instance on GaussianChar d for nonzero d. -/
def fintypeGaussianChar {d : GaussianInt} (hd : d ≠ 0) : Fintype (GaussianChar d) := by
  haveI : Finite (GMod d) := finite_gMod hd
  exact Fintype.ofFinite _

lemma hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩,
    inferInstance⟩

lemma card_gaussianChar {d : GaussianInt} (hd : d ≠ 0) [Fintype (GaussianChar d)] :
    Fintype.card (GaussianChar d) = gPhi d := by
  let : Fintype (GMod d) := fintypeGMod hd
  let : Fintype (GMod d)ˣ := Fintype.ofFinite _
  have : NeZero (Monoid.exponent (GMod d)ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (GMod d)ˣ) :=
    hasEnoughRootsOfUnity_complex _
  rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card, card_gMod_units hd]

lemma sum_gChar_apply_eq_zero_of_ne_one {d : GaussianInt} (_hd : d ≠ 0) [Fintype (GMod d)]
    {χ : GaussianChar d} (hχ : χ ≠ 1) :
    ∑ x : GMod d, χ x = 0 :=
  MulChar.sum_eq_zero_of_ne_one hχ

lemma sum_gaussianChar_apply {d : GaussianInt} (hd : d ≠ 0) [Fintype (GaussianChar d)]
    (a : GMod d) :
    ∑ χ : GaussianChar d, χ a = if a = 1 then (gPhi d : ℂ) else 0 := by
  let : Fintype (GMod d) := fintypeGMod hd
  have : NeZero (Monoid.exponent (GMod d)ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (GMod d)ˣ) :=
    hasEnoughRootsOfUnity_complex _
  by_cases ha : a = 1
  · subst ha
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte,
      card_gaussianChar hd]
  · simp only [ha, ↓reduceIte]
    obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (GMod d) ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl

lemma sum_gaussianChar_inv_mul {d : GaussianInt} (hd : d ≠ 0) [Fintype (GaussianChar d)]
    {a : GMod d} (ha : IsUnit a) (b : GMod d) :
    ∑ χ : GaussianChar d, χ⁻¹ a * χ b = if a = b then (gPhi d : ℂ) else 0 := by
  rcases ha with ⟨u, rfl⟩
  have hrew : ∀ χ : GaussianChar d, χ⁻¹ (u : GMod d) * χ b = χ (((u⁻¹ : (GMod d)ˣ) : GMod d) * b) := by
    intro χ
    rw [map_mul]
    congr 1
    have hmul : χ (u : GMod d) * χ ((u⁻¹ : (GMod d)ˣ) : GMod d) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hinv : χ (u : GMod d) * χ⁻¹ (u : GMod d) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    have hne : χ (u : GMod d) ≠ 0 := (MulChar.apply_ne_zero_iff).2 u.isUnit
    exact mul_left_cancel₀ hne (hinv.trans hmul.symm)
  simp_rw [hrew, sum_gaussianChar_apply hd]
  have hiff : ((u⁻¹ : (GMod d)ˣ) : GMod d) * b = 1 ↔ (u : GMod d) = b := by
    constructor
    · intro h
      have := congrArg (fun t => (u : GMod d) * t) h
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at this
      exact this.symm
    · rintro rfl
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp [hiff]

/-- A Gaussian character is even (ideal character) iff chi(i) = 1. -/
def IsEvenChar {d : GaussianInt} (χ : GaussianChar d) : Prop :=
  gCharEval χ gi = 1

lemma isEvenChar_one {d : GaussianInt} : IsEvenChar (1 : GaussianChar d) := by
  unfold IsEvenChar gCharEval
  apply MulChar.one_apply
  rw [isUnit_gModMk_iff]
  exact ⟨-gi, 0, by rw [zero_mul, add_zero]; apply Zsqrtd.ext <;> simp [gi]⟩

lemma isEvenChar_unit {d : GaussianInt} {χ : GaussianChar d} (he : IsEvenChar χ)
    {u : GaussianInt} (hu : IsUnit u) : gCharEval χ u = 1 := by
  have hmem := (mem_gUnits_iff u).2 hu
  simp only [gUnits, mem_insert, mem_singleton] at hmem
  have hi : gCharEval χ gi = 1 := he
  have hneg1 : gCharEval χ (-1) = 1 := by
    rw [← gi_sq, gCharEval_mul, hi, mul_one]
  have hnegi : gCharEval χ (-gi) = 1 := by
    have : -gi = (-1) * gi := by ring
    rw [this, gCharEval_mul, hneg1, hi, mul_one]
  rcases hmem with rfl | rfl | rfl | rfl
  · exact gCharEval_one χ
  · exact hneg1
  · exact hi
  · exact hnegi

lemma isEvenChar_primary {d : GaussianInt} {χ : GaussianChar d} (he : IsEvenChar χ)
    (z : GaussianInt) : gCharEval χ (primary z) = gCharEval χ z := by
  rw [primary, gCharEval_mul, isEvenChar_unit he (primaryUnit_isUnit z), one_mul]

lemma isEvenChar_mul {d : GaussianInt} {χ1 χ2 : GaussianChar d}
    (h1 : IsEvenChar χ1) (h2 : IsEvenChar χ2) : IsEvenChar (χ1 * χ2) := by
  unfold IsEvenChar gCharEval at h1 h2 ⊢
  rw [MulChar.mul_apply, h1, h2, mul_one]

lemma isEvenChar_inv {d : GaussianInt} {χ : GaussianChar d} (h : IsEvenChar χ) :
    IsEvenChar χ⁻¹ := by
  have hi : IsUnit (gModMk d gi) := by
    rw [isUnit_gModMk_iff]
    exact ⟨-gi, 0, by rw [zero_mul, add_zero]; apply Zsqrtd.ext <;> simp [gi]⟩
  have hmul : gCharEval χ⁻¹ gi * gCharEval χ gi = 1 := by
    simp only [gCharEval, ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hi]
  rw [h, mul_one] at hmul
  exact hmul

/-- Vanishing of rotation-invariant sums twisted by any non-even character. -/
lemma sum_gBallPos_eq_zero_of_not_even {d : GaussianInt} {χ : GaussianChar d}
    (hne : ¬ IsEvenChar χ) (X : ℕ) (f : GaussianInt → ℂ)
    (hinv : ∀ z, f (gi * z) = f z) :
    ∑ z ∈ gBallPos X, f z * gCharEval χ z = 0 := by
  have hrot : gCharEval χ gi * ∑ z ∈ gBallPos X, f z * gCharEval χ z =
      ∑ z ∈ gBallPos X, f z * gCharEval χ z := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun z => gi * z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [mem_gBallPos] at hz ⊢
      exact ⟨mul_ne_zero (by intro h0; have := congrArg Zsqrtd.im h0; simp [gi] at this) hz.1,
        by rw [gnorm_mul, gnorm_gi, one_mul]; exact hz.2⟩
    · intro z1 _ z2 _ heq
      have hgi_ne : gi ≠ 0 := by intro h0; have := congrArg Zsqrtd.im h0; simp [gi] at this
      exact mul_left_cancel₀ hgi_ne heq
    · intro z hz
      rw [Finset.mem_coe, mem_gBallPos] at hz
      have hnegi : -gi ≠ 0 := by intro h0; have := congrArg Zsqrtd.im h0; simp [gi] at this
      refine ⟨(-gi) * z, Finset.mem_coe.2 (mem_gBallPos.2 ⟨mul_ne_zero hnegi hz.1, ?_⟩), ?_⟩
      · rw [gnorm_mul, gnorm_neg, gnorm_gi, one_mul]; exact hz.2
      · dsimp only
        rw [← mul_assoc, mul_neg, gi_sq, neg_neg, one_mul]
    · intro z _
      rw [hinv z, gCharEval_mul]
      ring
  exact eq_zero_of_mul_eq_self_left hne hrot

lemma sum_gPrimeBall_eq_zero_of_not_even {d : GaussianInt} {χ : GaussianChar d}
    (hne : ¬ IsEvenChar χ) (X : ℕ) (f : GaussianInt → ℂ)
    (hinv : ∀ z, f (gi * z) = f z) :
    ∑ p ∈ gPrimeBall X, f p * gCharEval χ p = 0 := by
  have hgi_unit : IsUnit gi := (mem_gUnits_iff gi).1 (by simp [gUnits])
  have hrot : gCharEval χ gi * ∑ p ∈ gPrimeBall X, f p * gCharEval χ p =
      ∑ p ∈ gPrimeBall X, f p * gCharEval χ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun p => gi * p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_gPrimeBall] at hp ⊢
      exact ⟨(associated_unit_mul_left p gi hgi_unit).prime_iff.2 hp.1,
        by rw [gnorm_mul, gnorm_gi, one_mul]; exact hp.2⟩
    · intro z1 _ z2 _ heq
      exact mul_left_cancel₀ hgi_unit.ne_zero heq
    · intro p hp
      rw [Finset.mem_coe, mem_gPrimeBall] at hp
      have hnegi_unit : IsUnit (-gi) := (mem_gUnits_iff (-gi)).1 (by simp [gUnits])
      refine ⟨(-gi) * p, Finset.mem_coe.2 (mem_gPrimeBall.2
        ⟨(associated_unit_mul_left p (-gi) hnegi_unit).prime_iff.2 hp.1, ?_⟩), ?_⟩
      · rw [gnorm_mul, gnorm_neg, gnorm_gi, one_mul]; exact hp.2
      · dsimp only
        rw [← mul_assoc, mul_neg, gi_sq, neg_neg, one_mul]
    · intro p _
      rw [hinv p, gCharEval_mul]
      ring
  exact eq_zero_of_mul_eq_self_left hne hrot

/-- Uniform Polya-Vinogradov-style lattice character sum bound for nonprincipal even characters:
    ‖∑_{a ∈ gPrimaryBall X} χ(a)‖ ≤ 20 * √(N(d) * X) for ALL X : ℕ! -/
lemma norm_sum_gPrimaryBall_nonprincipal_le {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (hχ : χ ≠ 1) (heven : IsEvenChar χ) (X : ℕ) :
    ‖∑ z ∈ gPrimaryBall X, gCharEval χ z‖ ≤ 20 * Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
  by_cases hX0 : X = 0
  · subst hX0
    have hemp : gPrimaryBall 0 = ∅ := by
      ext z; simp only [mem_gPrimaryBall, notMem_empty, iff_false, not_and]
      intro hp hle; have := (gnorm_pos_iff z).2 (isPrimary_ne_zero hp); omega
    simp [hemp]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  by_cases hsmall : X ≤ gnorm d
  · calc ‖∑ z ∈ gPrimaryBall X, gCharEval χ z‖
        ≤ ∑ z ∈ gPrimaryBall X, ‖gCharEval χ z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ gPrimaryBall X, (1 : ℝ) := Finset.sum_le_sum fun z _ => norm_gCharEval_le_one hd χ z
      _ = ((gPrimaryBall X).card : ℝ) := by simp
      _ ≤ 20 * (X : ℝ) := card_gPrimaryBall_le_twenty hX1
      _ = 20 * Real.sqrt ((X : ℝ) * (X : ℝ)) := by rw [Real.sqrt_mul_self (Nat.cast_nonneg X)]
      _ ≤ 20 * Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) (Nat.cast_nonneg X)
  · push Not at hsmall
    let : Fintype (GMod d) := fintypeGMod hd
    have hnot_unit_d : ¬ IsUnit d := by
      intro hdu
      have : Subsingleton (GMod d) := gMod_subsingleton_of_isUnit hdu
      apply hχ
      ext u
      have hu1 : (u : GMod d) = 1 := Subsingleton.elim (u : GMod d) 1
      rw [hu1, map_one, map_one]
    have hchi0 : gCharEval χ 0 = 0 := by
      apply gCharEval_eq_zero_of_not_isCoprime
      rintro ⟨a, b, hab⟩
      rw [mul_zero, zero_add] at hab
      exact hnot_unit_d (isUnit_iff_exists_inv.2 ⟨b, by rw [mul_comm, hab]⟩)
    have h4sum : (4 : ℂ) * ∑ z ∈ gPrimaryBall X, gCharEval χ z =
        ∑ z ∈ gBall X, gCharEval χ z := by
      have hpos : ∑ z ∈ gBallPos X, gCharEval χ z =
          (4 : ℂ) * ∑ z ∈ gPrimaryBall X, gCharEval χ z := by
        rw [sum_gBallPos_eq_sum_units_primary]
        have hinner : ∀ u ∈ gUnits,
            ∑ a ∈ gPrimaryBall X, gCharEval χ (u * a) =
            ∑ a ∈ gPrimaryBall X, gCharEval χ a := by
          intro u hu
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [gCharEval_mul, isEvenChar_unit heven ((mem_gUnits_iff u).1 hu), one_mul]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_gUnits]
        norm_num
      have h0mem : (0 : GaussianInt) ∈ gBall X := mem_gBall.2 (by simp [gnorm_zero])
      have hball_eq : gBallPos X = (gBall X).erase 0 := by
        ext z; simp [gBallPos, mem_erase, and_comm]
      rw [← hpos, hball_eq, ← Finset.add_sum_erase (gBall X) (fun z => gCharEval χ z) h0mem,
        hchi0, zero_add]
    have hball_sum : ∑ z ∈ gBall X, gCharEval χ z =
        ∑ a : GMod d, χ a *
          ((((gBall X).filter (fun z => gModMk d z = a)).card : ℝ) -
            Real.pi * (X : ℝ) / (gnorm d : ℝ) : ℂ) := by
      have hfib : ∑ z ∈ gBall X, gCharEval χ z =
          ∑ a : GMod d, ∑ z ∈ (gBall X).filter (fun z => gModMk d z = a), gCharEval χ z := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      have hfib2 : ∑ z ∈ gBall X, gCharEval χ z =
          ∑ a : GMod d, χ a * (((gBall X).filter (fun z => gModMk d z = a)).card : ℂ) := by
        rw [hfib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hc : ∑ z ∈ (gBall X).filter (fun z => gModMk d z = a), gCharEval χ z =
            ∑ _z ∈ (gBall X).filter (fun z => gModMk d z = a), χ a :=
          Finset.sum_congr rfl fun z hz => by
            unfold gCharEval; rw [(mem_filter.1 hz).2]
        rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hzero : ∑ a : GMod d, χ a * ((Real.pi * (X : ℝ) / (gnorm d : ℝ) : ℝ) : ℂ) = 0 := by
        rw [← Finset.sum_mul, sum_gChar_apply_eq_zero_of_ne_one hd hχ, zero_mul]
      rw [hfib2, ← sub_zero (∑ a : GMod d, _), ← hzero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by push_cast; ring
    have hnorm_ball : ‖∑ z ∈ gBall X, gCharEval χ z‖ ≤
        (gnorm d : ℝ) * (10 * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 29) := by
      rw [hball_sum]
      calc ‖∑ a : GMod d, χ a *
              ((((gBall X).filter (fun z => gModMk d z = a)).card : ℝ) -
                Real.pi * (X : ℝ) / (gnorm d : ℝ) : ℂ)‖
          ≤ ∑ a : GMod d, ‖χ a *
              ((((gBall X).filter (fun z => gModMk d z = a)).card : ℝ) -
                Real.pi * (X : ℝ) / (gnorm d : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _a : GMod d, (10 * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 29) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul]
            have h1 : ‖χ a‖ ≤ 1 := norm_gChar_le_one hd χ a
            obtain ⟨r, rfl⟩ := gModMk_surjective d a
            have hfilt : (gBall X).filter (fun z => gModMk d z = gModMk d r) =
                (gBall X).filter (fun z => d ∣ z - r) := by
              ext z; simp [gModMk_eq_iff]
            have h2 : ‖((((gBall X).filter (fun z => gModMk d z = gModMk d r)).card : ℝ) -
                Real.pi * (X : ℝ) / (gnorm d : ℝ) : ℂ)‖ ≤
                10 * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 29 := by
              have hcast : ((((gBall X).filter (fun z => gModMk d z = gModMk d r)).card : ℝ) -
                  Real.pi * (X : ℝ) / (gnorm d : ℝ) : ℂ) =
                  (((((gBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
                    Real.pi * (X : ℝ) / (gnorm d : ℝ) : ℝ) : ℂ) := by
                rw [hfilt]; push_cast; rfl
              rw [hcast, Complex.norm_real, Real.norm_eq_abs]
              exact congruence_disk_card X hd r
            have h2_nn : 0 ≤ ‖((((gBall X).filter (fun z => gModMk d z = gModMk d r)).card : ℝ) -
                Real.pi * (X : ℝ) / (gnorm d : ℝ) : ℂ)‖ := norm_nonneg _
            nlinarith
        _ = (gnorm d : ℝ) * (10 * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 29) := by
            rw [Finset.sum_const, Finset.card_univ, card_gMod hd, nsmul_eq_mul]
    have hgn_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd
    have hmul_sqrt : (gnorm d : ℝ) * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) =
        Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
      calc (gnorm d : ℝ) * Real.sqrt ((X : ℝ) / (gnorm d : ℝ))
          = Real.sqrt ((gnorm d : ℝ) ^ 2) * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) := by
            rw [Real.sqrt_sq hgn_pos.le]
        _ = Real.sqrt ((gnorm d : ℝ) ^ 2 * ((X : ℝ) / (gnorm d : ℝ))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
            congr 1; field_simp [hgn_pos.ne']
    have hgn_le_sqrt : (gnorm d : ℝ) ≤ Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
      have hle : (gnorm d : ℝ) ^ 2 ≤ (gnorm d : ℝ) * (X : ℝ) := by
        have hlt : (gnorm d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hsmall.le
        nlinarith
      calc (gnorm d : ℝ) = Real.sqrt ((gnorm d : ℝ) ^ 2) := (Real.sqrt_sq hgn_pos.le).symm
        _ ≤ Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := Real.sqrt_le_sqrt hle
    have h4norm : 4 * ‖∑ z ∈ gPrimaryBall X, gCharEval χ z‖ = ‖∑ z ∈ gBall X, gCharEval χ z‖ := by
      rw [← h4sum, norm_mul]
      norm_num
    have h10_29 : (gnorm d : ℝ) * (10 * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 29) ≤
        39 * Real.sqrt ((gnorm d : ℝ) * (X : ℝ)) := by
      have : (gnorm d : ℝ) * (10 * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 29) =
          10 * ((gnorm d : ℝ) * Real.sqrt ((X : ℝ) / (gnorm d : ℝ))) + 29 * (gnorm d : ℝ) := by ring
      rw [this, hmul_sqrt]
      linarith
    linarith

/-! ### Part 3: Level changing, conductors, and primitive characters -/

/-- Induce a Gaussian character from modulus d1 to a multiple d2 (d1 | d2). -/
def gChangeLevel {d1 d2 : GaussianInt} (h : d1 ∣ d2) (χ : GaussianChar d1) : GaussianChar d2 :=
  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (gModMap h : GMod d2 →* GMod d1)))

lemma gChangeLevel_apply_of_isUnit {d1 d2 : GaussianInt} (h : d1 ∣ d2) (χ : GaussianChar d1)
    {x : GMod d2} (hx : IsUnit x) :
    gChangeLevel h χ x = χ (gModMap h x) := by
  rcases hx with ⟨u, rfl⟩
  unfold gChangeLevel
  rw [MulChar.ofUnitHom_coe]
  simp

lemma gChangeLevel_eval_of_isCoprime {d1 d2 : GaussianInt} (h : d1 ∣ d2) (χ : GaussianChar d1)
    {a : GaussianInt} (ha : IsCoprime a d2) :
    gCharEval (gChangeLevel h χ) a = gCharEval χ a := by
  unfold gCharEval
  rw [gChangeLevel_apply_of_isUnit h χ (isUnit_gModMk_iff.2 ha), gModMap_mk]

lemma gChangeLevel_self {d : GaussianInt} (χ : GaussianChar d) :
    gChangeLevel (dvd_refl d) χ = χ := by
  ext u
  rw [gChangeLevel_apply_of_isUnit _ χ u.isUnit]
  obtain ⟨a, ha⟩ := gModMk_surjective d (u : GMod d)
  rw [← ha, gModMap_mk]

lemma gChangeLevel_trans {d1 d2 d3 : GaussianInt} (h12 : d1 ∣ d2) (h23 : d2 ∣ d3)
    (χ : GaussianChar d1) :
    gChangeLevel h23 (gChangeLevel h12 χ) = gChangeLevel (dvd_trans h12 h23) χ := by
  ext u
  have hx2 : IsUnit (gModMap h23 (u : GMod d3)) := u.isUnit.map (gModMap h23 : GMod d3 →* GMod d2)
  rw [gChangeLevel_apply_of_isUnit h23 _ u.isUnit, gChangeLevel_apply_of_isUnit h12 _ hx2,
    gChangeLevel_apply_of_isUnit (dvd_trans h12 h23) _ u.isUnit]
  obtain ⟨a, ha⟩ := gModMk_surjective d3 (u : GMod d3)
  rw [← ha, gModMap_mk, gModMap_mk, gModMap_mk]

lemma gChangeLevel_injective {d1 d2 : GaussianInt} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Injective (gChangeLevel h) := by
  intro χ1 χ2 heq
  ext u
  obtain ⟨v, hv⟩ := gModUnitsMap_surjective hd2 h u
  have h1 := congrArg (fun (ψ : GaussianChar d2) => ψ (v : GMod d2)) heq
  rw [gChangeLevel_apply_of_isUnit h χ1 v.isUnit, gChangeLevel_apply_of_isUnit h χ2 v.isUnit] at h1
  have hmap : gModMap h (v : GMod d2) = (u : GMod d1) := by
    have := congrArg Units.val hv
    simpa using this
  rwa [hmap] at h1

lemma gChangeLevel_one {d1 d2 : GaussianInt} (h : d1 ∣ d2) :
    gChangeLevel h (1 : GaussianChar d1) = 1 := by
  ext u
  have hx1 : IsUnit (gModMap h (u : GMod d2)) := u.isUnit.map (gModMap h : GMod d2 →* GMod d1)
  rw [gChangeLevel_apply_of_isUnit h _ u.isUnit, MulChar.one_apply hx1, MulChar.one_apply u.isUnit]

lemma gChangeLevel_isEven_iff {d1 d2 : GaussianInt} (h : d1 ∣ d2) (χ : GaussianChar d1) :
    IsEvenChar (gChangeLevel h χ) ↔ IsEvenChar χ := by
  unfold IsEvenChar
  have hi : IsCoprime gi d2 :=
    ⟨-gi, 0, by rw [zero_mul, add_zero]; apply Zsqrtd.ext <;> simp [gi]⟩
  rw [gChangeLevel_eval_of_isCoprime h χ hi]

/-- A character chi mod d factors through e iff e | d and chi is induced from some psi mod e. -/
def gFactorsThrough {d : GaussianInt} (χ : GaussianChar d) (e : GaussianInt) : Prop :=
  ∃ h : e ∣ d, ∃ ψ : GaussianChar e, χ = gChangeLevel h ψ

lemma gFactorsThrough_iff_ker {d e : GaussianInt} (hd : d ≠ 0) (h : e ∣ d) (χ : GaussianChar d) :
    gFactorsThrough χ e ↔
      ∀ u : (GMod d)ˣ, Units.map (gModMap h : GMod d →* GMod e) u = 1 → χ (u : GMod d) = 1 := by
  constructor
  · rintro ⟨h', ψ, rfl⟩ u hu
    rw [gChangeLevel_apply_of_isUnit h' ψ u.isUnit]
    have hmap : gModMap h' (u : GMod d) = 1 := by
      have := congrArg Units.val hu
      simpa using this
    rw [hmap, map_one]
  · intro hker
    have hsurj := gModUnitsMap_surjective hd h
    let f : (GMod d)ˣ →* (GMod e)ˣ := Units.map (gModMap h : GMod d →* GMod e)
    -- Construct the group hom (GMod e)^* -> C^* via choosing preimages under f
    have hwell : ∀ u1 u2 : (GMod d)ˣ, f u1 = f u2 → χ.toUnitHom u1 = χ.toUnitHom u2 := by
      intro u1 u2 heq
      have hker' : f (u1 * u2⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
      have hval : χ ((u1 * u2⁻¹ : (GMod d)ˣ) : GMod d) = 1 := hker _ hker'
      have hu : χ.toUnitHom (u1 * u2⁻¹) = 1 := by
        apply Units.ext
        rw [MulChar.coe_toUnitHom, hval, Units.val_one]
      rw [map_mul, map_inv, mul_inv_eq_one] at hu
      exact hu
    let φ : (GMod e)ˣ →* ℂˣ :=
      { toFun := fun v => χ.toUnitHom (Classical.choose (hsurj v))
        map_one' := by
          have h1 : f (Classical.choose (hsurj 1)) = f 1 := by
            rw [Classical.choose_spec (hsurj 1), map_one]
          rw [hwell _ _ h1, map_one]
        map_mul' := fun v1 v2 => by
          have hmul : f (Classical.choose (hsurj (v1 * v2))) =
              f (Classical.choose (hsurj v1) * Classical.choose (hsurj v2)) := by
            rw [Classical.choose_spec (hsurj (v1 * v2)), map_mul,
              Classical.choose_spec (hsurj v1), Classical.choose_spec (hsurj v2)]
          rw [hwell _ _ hmul, map_mul] }
    refine ⟨h, MulChar.ofUnitHom φ, ?_⟩
    ext u
    rw [gChangeLevel_apply_of_isUnit h _ u.isUnit]
    have hfu : (f u : GMod e) = gModMap h (u : GMod d) := rfl
    rw [← hfu, MulChar.ofUnitHom_coe]
    have heq : f (Classical.choose (hsurj (f u))) = f u := Classical.choose_spec (hsurj (f u))
    have hval := congrArg Units.val (hwell _ _ heq)
    simpa [φ, MulChar.coe_toUnitHom] using hval.symm

/-- A character chi mod d is primitive iff d is primary and chi factors through no proper divisor. -/
def gIsPrimitive {d : GaussianInt} (χ : GaussianChar d) : Prop :=
  IsPrimary d ∧ ∀ e ∈ gDivisors d, gFactorsThrough χ e → e = d

/-- Set of primary divisors of d through which chi factors. -/
def gConductorCandidates {d : GaussianInt} (χ : GaussianChar d) : Finset GaussianInt :=
  (gDivisors d).filter (fun e => gFactorsThrough χ e)

lemma primary_mem_gConductorCandidates {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) :
    primary d ∈ gConductorCandidates χ := by
  refine mem_filter.2 ⟨mem_gDivisors.2 ⟨hd, isPrimary_primary hd,
    (primary_associated d).dvd_iff_dvd_left.2 (dvd_refl d)⟩, ?_⟩
  have h1 : primary d ∣ d := (primary_associated d).dvd_iff_dvd_left.2 (dvd_refl d)
  have h2 : d ∣ primary d := (primary_associated d).dvd_iff_dvd_right.2 (dvd_refl d)
  refine ⟨h1, gChangeLevel h2 χ, ?_⟩
  rw [gChangeLevel_trans h2 h1, gChangeLevel_self]

/-- A minimal-norm primary conductor of chi mod d. -/
def gConductor {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) : GaussianInt :=
  ((gConductorCandidates χ).exists_min_image gnorm
    ⟨primary d, primary_mem_gConductorCandidates hd χ⟩).choose

lemma gConductor_mem_gDivisors {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) :
    gConductor hd χ ∈ gDivisors d := by
  have hspec := ((gConductorCandidates χ).exists_min_image gnorm
    ⟨primary d, primary_mem_gConductorCandidates hd χ⟩).choose_spec
  exact (mem_filter.1 hspec.1).1

lemma gConductor_isPrimary {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) :
    IsPrimary (gConductor hd χ) :=
  (mem_gDivisors.1 (gConductor_mem_gDivisors hd χ)).2.1

lemma gConductor_ne_zero {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) :
    gConductor hd χ ≠ 0 :=
  isPrimary_ne_zero (gConductor_isPrimary hd χ)

lemma gConductor_dvd {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) :
    gConductor hd χ ∣ d :=
  (mem_gDivisors.1 (gConductor_mem_gDivisors hd χ)).2.2

lemma gConductor_factorsThrough {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) :
    gFactorsThrough χ (gConductor hd χ) := by
  have hspec := ((gConductorCandidates χ).exists_min_image gnorm
    ⟨primary d, primary_mem_gConductorCandidates hd χ⟩).choose_spec
  exact (mem_filter.1 hspec.1).2

lemma gConductor_gnorm_min {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    {e : GaussianInt} (he : e ∈ gDivisors d) (hfac : gFactorsThrough χ e) :
    gnorm (gConductor hd χ) ≤ gnorm e := by
  have hspec := ((gConductorCandidates χ).exists_min_image gnorm
    ⟨primary d, primary_mem_gConductorCandidates hd χ⟩).choose_spec
  exact hspec.2 e (mem_filter.2 ⟨he, hfac⟩)

/-- The primitive character mod (gConductor hd χ) inducing chi. -/
def gPrimitiveChar {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) :
    GaussianChar (gConductor hd χ) :=
  (gConductor_factorsThrough hd χ).2.choose

lemma eq_gChangeLevel_gPrimitiveChar {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) :
    χ = gChangeLevel (gConductor_dvd hd χ) (gPrimitiveChar hd χ) :=
  (gConductor_factorsThrough hd χ).2.choose_spec

lemma gPrimitiveChar_isPrimitive {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) :
    gIsPrimitive (gPrimitiveChar hd χ) := by
  refine ⟨gConductor_isPrimary hd χ, fun e he hfac => ?_⟩
  rcases hfac with ⟨hef, ψ, hψ⟩
  have hfd : gConductor hd χ ∣ d := gConductor_dvd hd χ
  have hed : e ∣ d := dvd_trans hef hfd
  have he_div_d : e ∈ gDivisors d :=
    mem_gDivisors.2 ⟨hd, (mem_gDivisors.1 he).2.1, hed⟩
  have hfac_d : gFactorsThrough χ e := by
    refine ⟨hed, ψ, ?_⟩
    rw [eq_gChangeLevel_gPrimitiveChar hd χ, hψ, gChangeLevel_trans hef hfd]
  have hmin : gnorm (gConductor hd χ) ≤ gnorm e := gConductor_gnorm_min hd χ he_div_d hfac_d
  have hle : gnorm e ≤ gnorm (gConductor hd χ) := gnorm_le_of_dvd (gConductor_ne_zero hd χ) hef
  have heq_gn : gnorm e = gnorm (gConductor hd χ) := le_antisymm hle hmin
  obtain ⟨k, hk⟩ := hef
  have hgnk : gnorm k = 1 := by
    have h1 := congrArg gnorm hk
    rw [gnorm_mul, heq_gn] at h1
    have hpos : 0 < gnorm (gConductor hd χ) := (gnorm_pos_iff _).2 (gConductor_ne_zero hd χ)
    nlinarith
  rcases (isUnit_iff_gnorm_eq_one k).2 hgnk with ⟨u, rfl⟩
  exact primary_unique (mem_gDivisors.1 he).2.1 (gConductor_isPrimary hd χ) ⟨u, hk.symm⟩

lemma gPrimitiveChar_isEven {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) : IsEvenChar (gPrimitiveChar hd χ) := by
  rw [← gChangeLevel_isEven_iff (gConductor_dvd hd χ), ← eq_gChangeLevel_gPrimitiveChar hd χ]
  exact he

lemma gPrimitiveChar_eval_of_isCoprime {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    {a : GaussianInt} (ha : IsCoprime a d) :
    gCharEval χ a = gCharEval (gPrimitiveChar hd χ) a := by
  conv_lhs => rw [eq_gChangeLevel_gPrimitiveChar hd χ]
  exact gChangeLevel_eval_of_isCoprime (gConductor_dvd hd χ) (gPrimitiveChar hd χ) ha

/-! ### Part 4: Canonical 2D additive character, 2D Gauss sums, and Large Sieve conversion -/

/-- The 2D additive exponential e(Re(z)) = exp(2 pi i Re(z)). -/
def gE (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z.re : ℂ))

lemma gE_zero : gE 0 = 1 := by simp [gE]

lemma gE_add (z w : ℂ) : gE (z + w) = gE z * gE w := by
  unfold gE
  rw [Complex.add_re, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma gE_neg (z : ℂ) : gE (-z) = (gE z)⁻¹ := by
  unfold gE
  rw [Complex.neg_re, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma norm_gE (z : ℂ) : ‖gE z‖ = 1 := by
  unfold gE
  have h : 2 * (Real.pi : ℂ) * Complex.I * (z.re : ℂ) = ((2 * Real.pi * z.re : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

lemma star_gE (z : ℂ) : starRingEnd ℂ (gE z) = gE (-z) := by
  have hmul : starRingEnd ℂ (gE z) * gE z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_gE]
    simp
  have hinv : gE (-z) * gE z = 1 := by
    rw [← gE_add, neg_add_cancel, gE_zero]
  have hne : gE z ≠ 0 := by intro h0; have := norm_gE z; rw [h0, norm_zero] at this; norm_num at this
  exact mul_right_cancel₀ hne (hmul.trans hinv.symm)

lemma gE_eq_one_iff (z : ℂ) : gE z = 1 ↔ ∃ k : ℤ, z.re = (k : ℝ) := by
  unfold gE
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have hmul : (2 * Real.pi * Complex.I : ℂ) * (z.re : ℂ) = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
      linear_combination hk
    have hceq := mul_left_cancel₀ hne hmul
    exact_mod_cast hceq
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    ring

lemma gE_gaussianInt (m : GaussianInt) : gE (m : ℂ) = 1 := by
  rw [gE_eq_one_iff]
  refine ⟨m.re, ?_⟩
  rcases m with ⟨a, b⟩
  simp

/-- Canonical primitive additive character on GMod d sending [x] |-> exp(2 pi i Re(x / d)). -/
def gAddChar (d : GaussianInt) : AddChar (GMod d) ℂ where
  toFun := Quotient.lift (fun x : GaussianInt => gE ((x : ℂ) / (d : ℂ))) (by
    intro x y hrel
    have hxy : d ∣ x - y := gModMk_eq_iff.1 (Quotient.sound hrel)
    rcases hxy with ⟨m, hm⟩
    by_cases hd0 : d = 0
    · subst hd0; simp [gE]
    · have hdc : (d : ℂ) ≠ 0 := by simpa using hd0
      have hdiff : (x : ℂ) / (d : ℂ) = (y : ℂ) / (d : ℂ) + (m : ℂ) := by
        have h1 : (x : ℂ) - (y : ℂ) = (d : ℂ) * (m : ℂ) := by
          have := congrArg GaussianInt.toComplex hm
          simpa [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul] using this
        field_simp [hdc]
        linear_combination h1
      rw [hdiff, gE_add, gE_gaussianInt m, mul_one])
  map_zero_eq_one' := by
    change gE ((0 : GaussianInt) / (d : ℂ)) = 1
    simp [gE_zero]
  map_add_eq_mul' := by
    intro x y
    obtain ⟨a, rfl⟩ := gModMk_surjective d x
    obtain ⟨b, rfl⟩ := gModMk_surjective d y
    change gE (((a + b : GaussianInt) : ℂ) / (d : ℂ)) =
      gE ((a : ℂ) / (d : ℂ)) * gE ((b : ℂ) / (d : ℂ))
    rw [GaussianInt.toComplex_add, add_div, gE_add]

lemma gAddChar_mk (d a : GaussianInt) : gAddChar d (gModMk d a) = gE ((a : ℂ) / (d : ℂ)) := rfl

lemma gAddChar_mulShift_eq_one_iff {d : GaussianInt} (hd : d ≠ 0) (a : GaussianInt) :
    (gAddChar d).mulShift (gModMk d a) = 1 ↔ d ∣ a := by
  have hdc : (d : ℂ) ≠ 0 := by simpa using hd
  constructor
  · intro h1
    have hre_int : ∃ u : ℤ, ((a : ℂ) / (d : ℂ)).re = (u : ℝ) := by
      have h := DFunLike.congr_fun h1 (gModMk d 1)
      rw [AddChar.mulShift_apply, one_apply, ← map_mul, mul_one, gAddChar_mk] at h
      exact (gE_eq_one_iff _).1 h
    have him_int : ∃ v : ℤ, ((a : ℂ) / (d : ℂ)).im = (v : ℝ) := by
      have h := DFunLike.congr_fun h1 (gModMk d (-gi))
      rw [AddChar.mulShift_apply, one_apply, ← map_mul, gAddChar_mk] at h
      have hmul : ((a * (-gi) : GaussianInt) : ℂ) / (d : ℂ) = ((a : ℂ) / (d : ℂ)) * (-Complex.I) := by
        rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_neg]
        have hgi : (gi : ℂ) = Complex.I := by
          apply Complex.ext <;> simp [gi]
        rw [hgi]
        ring
      rw [hmul, gE_eq_one_iff] at h
      rcases h with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      simpa using hv
    rcases hre_int with ⟨u, hu⟩
    rcases him_int with ⟨v, hv⟩
    let q : GaussianInt := ⟨u, v⟩
    have hq : (q : ℂ) = (a : ℂ) / (d : ℂ) := by
      apply Complex.ext
      · simpa [q] using hu.symm
      · simpa [q] using hv.symm
    have hmul : (a : ℂ) = ((d * q : GaussianInt) : ℂ) := by
      rw [GaussianInt.toComplex_mul, hq]
      field_simp [hdc]
    exact ⟨q, GaussianInt.toComplex_injective hmul⟩
  · rintro ⟨m, rfl⟩
    ext x
    obtain ⟨b, rfl⟩ := gModMk_surjective d x
    rw [AddChar.mulShift_apply, one_apply, ← map_mul, gAddChar_mk]
    have hdiv : ((d * m * b : GaussianInt) : ℂ) / (d : ℂ) = ((m * b : GaussianInt) : ℂ) := by
      rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_mul, GaussianInt.toComplex_mul]
      field_simp [hdc]
    rw [hdiv, gE_gaussianInt]

lemma sum_gAddChar_mul {d : GaussianInt} (hd : d ≠ 0) [Fintype (GMod d)] (a : GMod d) :
    ∑ x : GMod d, gAddChar d (a * x) = if a = 0 then (gnorm d : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [card_gMod hd]
  · simp only [ha, ↓reduceIte]
    obtain ⟨α, rfl⟩ := gModMk_surjective d a
    have hnd : ¬ d ∣ α := fun hdvd => ha (gModMk_eq_zero_iff.2 hdvd)
    have hne1 : (gAddChar d).mulShift (gModMk d α) ≠ 1 :=
      (gAddChar_mulShift_eq_one_iff hd α).not.2 hnd
    have hsum := AddChar.sum_eq_zero_of_ne_one hne1
    simpa [AddChar.mulShift_apply, mul_comm] using hsum

/-- 2D Gauss sum associated to a Gaussian character chi mod d. -/
def gGaussSum {d : GaussianInt} [Fintype (GMod d)] (χ : GaussianChar d) : ℂ :=
  gaussSum χ (gAddChar d)

/-- Key vanishing helper: if gaussSum chi e != 0 and e.mulShift [c] = 1, then chi factors through c. -/
lemma gFactorsThrough_of_gaussSum_ne_zero {d c : GaussianInt} (hd : d ≠ 0) (hcd : c ∣ d)
    [Fintype (GMod d)] {χ : GaussianChar d} {e : AddChar (GMod d) ℂ}
    (he : e.mulShift (gModMk d c) = 1) (hne : gaussSum χ e ≠ 0) :
    gFactorsThrough χ c := by
  rw [gFactorsThrough_iff_ker hd hcd]
  intro u hu
  have hmul : χ (u : GMod d) * gaussSum χ e = gaussSum χ e := by
    suffices hshift : e.mulShift (u : GMod d) = e by
      conv_lhs => rw [← hshift, gaussSum_mulShift]
    obtain ⟨a, ha⟩ := gModMk_surjective d (u : GMod d)
    have hmap : gModMk c a = gModMk c 1 := by
      have h1 := congrArg Units.val hu
      have h2 : gModMap hcd (gModMk d a) = 1 := by simpa [ha] using h1
      simpa [gModMap_mk] using h2
    rcases gModMk_eq_iff.1 hmap with ⟨k, hk⟩
    have ha_eq : a = 1 + c * k := by linear_combination hk
    ext x
    have hux : (u : GMod d) * x = x + gModMk d c * (gModMk d k * x) := by
      rw [← ha, ha_eq, map_add, map_one, map_mul, add_mul, one_mul, mul_assoc]
    have hzero : e (gModMk d c * (gModMk d k * x)) = 1 := by
      have h := DFunLike.congr_fun he (gModMk d k * x)
      simpa [AddChar.mulShift_apply, mul_comm] using h
    rw [AddChar.mulShift_apply, hux, AddChar.map_add_eq_mul, hzero, mul_one]
  exact mul_right_cancel₀ hne (by simpa using hmul)

/-- Separability of Gauss sums for primitive Gaussian characters:
    gaussSum chi ((gAddChar d).mulShift a) = chi^{-1}(a) * gGaussSum chi. -/
lemma gGaussSum_mulShift_of_primitive {d : GaussianInt} (hd : d ≠ 0) [Fintype (GMod d)]
    {χ : GaussianChar d} (hprim : gIsPrimitive χ) (a : GMod d) :
    gaussSum χ ((gAddChar d).mulShift a) = χ⁻¹ a * gGaussSum χ := by
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec]
    simpa [gGaussSum] using gaussSum_mulShift_eq χ (gAddChar d) ha.unit
  · rw [MulChar.map_nonunit χ⁻¹ ha, zero_mul]
    by_contra hne
    obtain ⟨α, rfl⟩ := gModMk_surjective d a
    let g := EuclideanDomain.gcd α d
    have hg0 : g ≠ 0 := fun h0 => hd (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_right α d))
    have hgd : g ∣ d := EuclideanDomain.gcd_dvd_right α d
    have hg_not_unit : ¬ IsUnit g := by
      intro hgu
      apply ha
      rw [isUnit_gModMk_iff]
      rcases hgu with ⟨u, hu⟩
      refine ⟨((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdA α d,
              ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdB α d, ?_⟩
      have hbez : g = α * EuclideanDomain.gcdA α d + d * EuclideanDomain.gcdB α d :=
        EuclideanDomain.gcd_eq_gcd_ab α d
      calc ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdA α d * α +
            ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdB α d * d
          = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * g := by rw [hbez]; ring
        _ = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt) := by rw [hu]
        _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    let c := primary (d / g)
    have hdg_eq : g * (d / g) = d := EuclideanDomain.mul_div_cancel' hg0 hgd
    have hc_mem : c ∈ gDivisors d := by
      have hcd : c ∣ d := by
        rw [(primary_associated _).dvd_iff_dvd_left]
        exact ⟨g, by rw [mul_comm, hdg_eq]⟩
      have hq0 : d / g ≠ 0 := fun h0 => hd (by rw [← hdg_eq, h0, mul_zero])
      exact mem_gDivisors.2 ⟨hd, isPrimary_primary hq0, hcd⟩
    have hcd : c ∣ d := (mem_gDivisors.1 hc_mem).2.2
    have hshift1 : ((gAddChar d).mulShift (gModMk d α)).mulShift (gModMk d c) = 1 := by
      have hcomp : ((gAddChar d).mulShift (gModMk d α)).mulShift (gModMk d c) =
          (gAddChar d).mulShift (gModMk d (α * c)) := by
        ext x
        simp only [AddChar.mulShift_apply, map_mul]
        congr 1; ring
      rw [hcomp, gAddChar_mulShift_eq_one_iff hd]
      rcases EuclideanDomain.gcd_dvd_left α d with ⟨k, hk⟩
      rcases (primary_associated (d / g)).symm with ⟨u, hu⟩
      refine ⟨k * (u : GaussianInt), ?_⟩
      calc α * c = (g * k) * ((d / g) * (u : GaussianInt)) := by rw [hk, hu]
        _ = (g * (d / g)) * (k * (u : GaussianInt)) := by ring
        _ = d * (k * (u : GaussianInt)) := by rw [hdg_eq]
    have hfac : gFactorsThrough χ c := gFactorsThrough_of_gaussSum_ne_zero hd hcd hshift1 hne
    have hceq : c = d := hprim.2 c hc_mem hfac
    have hgn_eq : gnorm c = gnorm d := congrArg gnorm hceq
    have hgn_d : gnorm d = gnorm g * gnorm c := by
      rw [gnorm_primary, ← gnorm_mul, hdg_eq]
    have hgn_g_ge2 : 2 ≤ gnorm g := by
      have h0 : gnorm g ≠ 0 := (gnorm_eq_zero_iff g).not.2 hg0
      have h1 : gnorm g ≠ 1 := (isUnit_iff_gnorm_eq_one g).not.1 hg_not_unit
      omega
    have hgn_c_pos : 0 < gnorm c := by rw [hgn_eq]; exact (gnorm_pos_iff d).2 hd
    nlinarith

/-- Exact Parseval modulus of a primitive 2D Gauss sum: ‖gGaussSum χ‖^2 = gnorm d. -/
lemma norm_sq_gGaussSum_of_primitive {d : GaussianInt} (hd : d ≠ 0) [Fintype (GMod d)]
    {χ : GaussianChar d} (hprim : gIsPrimitive χ) :
    ‖gGaussSum χ‖ ^ 2 = (gnorm d : ℝ) := by
  -- Compute ∑_{a : GMod d} ‖gaussSum χ ((gAddChar d).mulShift a)‖^2 in two ways
  have hway1 : ∑ a : GMod d, ‖gaussSum χ ((gAddChar d).mulShift a)‖ ^ 2 =
      ‖gGaussSum χ‖ ^ 2 * (gPhi d : ℝ) := by
    have hterm : ∀ a : GMod d, ‖gaussSum χ ((gAddChar d).mulShift a)‖ ^ 2 =
        ‖gGaussSum χ‖ ^ 2 * ‖χ⁻¹ a‖ ^ 2 := by
      intro a
      rw [gGaussSum_mulShift_of_primitive hd hprim a, norm_mul, mul_pow, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hsum_units : ∑ a : GMod d, ‖χ⁻¹ a‖ ^ 2 = (gPhi d : ℝ) := by
      let : Fintype (GMod d)ˣ := Fintype.ofFinite _
      have h1 : ∀ a : GMod d, ‖χ⁻¹ a‖ ^ 2 = if IsUnit a then (1 : ℝ) else 0 := by
        intro a; rw [norm_gChar_apply hd χ⁻¹ a]; split_ifs <;> norm_num
      simp_rw [h1, Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun a : GMod d => IsUnit a)).card = Fintype.card (GMod d)ˣ := by
        symm
        refine Finset.card_bij (fun (u : (GMod d)ˣ) _ => (u : GMod d)) ?_ ?_ ?_
        · intro u _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u.isUnit⟩
        · intro u1 _ u2 _ h; exact Units.ext h
        · intro x hx; exact ⟨(Finset.mem_filter.1 hx).2.unit, Finset.mem_univ _, (Finset.mem_filter.1 hx).2.unit_spec⟩
      rw [hcard, card_gMod_units hd]
    exact hsum_units
  have hway2_c : ((∑ a : GMod d, ‖gaussSum χ ((gAddChar d).mulShift a)‖ ^ 2 : ℝ) : ℂ) =
      ((gnorm d : ℝ) * (gPhi d : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hnorm_sq : ∀ a : GMod d, ((‖gaussSum χ ((gAddChar d).mulShift a)‖ ^ 2 : ℝ) : ℂ) =
        gaussSum χ ((gAddChar d).mulShift a) *
          starRingEnd ℂ (gaussSum χ ((gAddChar d).mulShift a)) := by
      intro a; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm_sq, gaussSum, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    -- Expand and swap sum over a inside
    have hswap :
        ∑ a : GMod d, ∑ x : GMod d, ∑ y : GMod d,
          χ x * (gAddChar d).mulShift a x *
            (starRingEnd ℂ (χ y) * starRingEnd ℂ ((gAddChar d).mulShift a y)) =
        ∑ x : GMod d, ∑ y : GMod d,
          χ x * starRingEnd ℂ (χ y) *
            ∑ a : GMod d, gAddChar d ((x - y) * a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hconj_e : starRingEnd ℂ ((gAddChar d).mulShift a y) = gAddChar d (-(y * a)) := by
        obtain ⟨α, rfl⟩ := gModMk_surjective d a
        obtain ⟨β, rfl⟩ := gModMk_surjective d y
        simp only [AddChar.mulShift_apply, ← map_mul, ← map_neg, gAddChar_mk]
        rw [star_gE, GaussianInt.toComplex_neg, neg_div, mul_comm α β]
      have he_mul : (gAddChar d).mulShift a x * starRingEnd ℂ ((gAddChar d).mulShift a y) =
          gAddChar d ((x - y) * a) := by
        rw [hconj_e, AddChar.mulShift_apply, ← AddChar.map_add_eq_mul]
        congr 1; ring
      calc χ x * (gAddChar d).mulShift a x * (starRingEnd ℂ (χ y) * starRingEnd ℂ ((gAddChar d).mulShift a y))
          = χ x * starRingEnd ℂ (χ y) * ((gAddChar d).mulShift a x * starRingEnd ℂ ((gAddChar d).mulShift a y)) := by ring
        _ = χ x * starRingEnd ℂ (χ y) * gAddChar d ((x - y) * a) := by rw [he_mul]
    rw [hswap]
    have hdiag : ∀ x : GMod d,
        ∑ y : GMod d, χ x * starRingEnd ℂ (χ y) * ∑ a : GMod d, gAddChar d ((x - y) * a) =
        (gnorm d : ℂ) * ((‖χ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have hinner : ∀ y : GMod d,
          χ x * starRingEnd ℂ (χ y) * ∑ a : GMod d, gAddChar d ((x - y) * a) =
          if y = x then (gnorm d : ℂ) * (χ x * starRingEnd ℂ (χ x)) else 0 := by
        intro y
        rw [sum_gAddChar_mul hd (x - y)]
        by_cases hyx : y = x
        · subst hyx; simp [mul_comm]
        · have hne : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyx)
          simp [hyx, hne]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hdiag, ← Finset.mul_sum]
    have hsum_units : ∑ x : GMod d, ((‖χ x‖ ^ 2 : ℝ) : ℂ) = (gPhi d : ℂ) := by
      let : Fintype (GMod d)ˣ := Fintype.ofFinite _
      have h1 : ∀ x : GMod d, ((‖χ x‖ ^ 2 : ℝ) : ℂ) = if IsUnit x then (1 : ℂ) else 0 := by
        intro x; rw [norm_gChar_apply hd χ x]; split_ifs <;> simp
      simp_rw [h1, Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun a : GMod d => IsUnit a)).card = Fintype.card (GMod d)ˣ := by
        symm
        refine Finset.card_bij (fun (u : (GMod d)ˣ) _ => (u : GMod d)) ?_ ?_ ?_
        · intro u _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u.isUnit⟩
        · intro u1 _ u2 _ h; exact Units.ext h
        · intro x hx; exact ⟨(Finset.mem_filter.1 hx).2.unit, Finset.mem_univ _, (Finset.mem_filter.1 hx).2.unit_spec⟩
      rw [hcard, card_gMod_units hd]
    rw [hsum_units]
    push_cast; rfl
  have hway2 : ∑ a : GMod d, ‖gaussSum χ ((gAddChar d).mulShift a)‖ ^ 2 =
      (gnorm d : ℝ) * (gPhi d : ℝ) := by
    exact_mod_cast hway2_c
  have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
  have heq : ‖gGaussSum χ‖ ^ 2 * (gPhi d : ℝ) = (gnorm d : ℝ) * (gPhi d : ℝ) :=
    hway1.symm.trans hway2
  exact mul_right_cancel₀ hphi_pos.ne' heq

lemma gIsPrimitive_inv {d : GaussianInt} {χ : GaussianChar d} (hprim : gIsPrimitive χ) :
    gIsPrimitive χ⁻¹ := by
  refine ⟨hprim.1, fun e he hfac => ?_⟩
  rcases hfac with ⟨hed, ψ, hψ⟩
  have hfac_chi : gFactorsThrough χ e := by
    refine ⟨hed, ψ⁻¹, ?_⟩
    ext u
    have hx' := congrArg (fun (η : GaussianChar d) => η (u : GMod d)) hψ
    have hx_e : IsUnit (gModMap hed (u : GMod d)) := u.isUnit.map (gModMap hed : GMod d →* GMod e)
    rw [gChangeLevel_apply_of_isUnit hed ψ u.isUnit] at hx'
    rw [gChangeLevel_apply_of_isUnit hed ψ⁻¹ u.isUnit]
    have h1 : χ (u : GMod d) * χ⁻¹ (u : GMod d) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    have h2 : ψ⁻¹ (gModMap hed (u : GMod d)) * ψ (gModMap hed (u : GMod d)) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hx_e]
    rw [hx'] at h1
    have hne : ψ (gModMap hed (u : GMod d)) ≠ 0 := (MulChar.apply_ne_zero_iff).2 hx_e
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  exact hprim.2 e he hfac_chi

/-- Multiplicative-to-additive conversion inequality for primitive characters mod d
    (the bridge to Huxley's 2D Large Sieve!). -/
lemma sum_primitive_norm_sq_le_additive {d : GaussianInt} (hd : d ≠ 0)
    [Fintype (GMod d)] [Fintype (GaussianChar d)]
    (s : Finset GaussianInt) (b : GaussianInt → ℂ) :
    ((gnorm d : ℝ) / (gPhi d : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter gIsPrimitive,
        ‖∑ n ∈ s, b n * gCharEval χ n‖ ^ 2 ≤
      ∑ a ∈ (Finset.univ : Finset (GMod d)).filter IsUnit,
        ‖∑ n ∈ s, b n * gAddChar d (a * gModMk d n)‖ ^ 2 := by
  let S_add : GMod d → ℂ := fun a => ∑ n ∈ s, b n * gAddChar d (a * gModMk d n)
  -- For every primitive χ, gGaussSum χ⁻¹ * ∑_n b_n χ(n) = ∑_{a : GMod d} χ⁻¹(a) * S_add(a)
  have hconv : ∀ χ : GaussianChar d, gIsPrimitive χ →
      gGaussSum χ⁻¹ * ∑ n ∈ s, b n * gCharEval χ n =
      ∑ a : GMod d, χ⁻¹ a * S_add a := by
    intro χ hprim
    have hprim_inv : gIsPrimitive χ⁻¹ := gIsPrimitive_inv hprim
    rw [Finset.mul_sum]
    have hterm : ∀ n ∈ s, gGaussSum χ⁻¹ * (b n * gCharEval χ n) =
        b n * gaussSum χ⁻¹ ((gAddChar d).mulShift (gModMk d n)) := by
      intro n _
      rw [gGaussSum_mulShift_of_primitive hd hprim_inv (gModMk d n), inv_inv]
      unfold gCharEval; ring
    rw [Finset.sum_congr rfl hterm]
    simp_rw [gaussSum, Finset.mul_sum, AddChar.mulShift_apply, S_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
    rw [mul_comm (gModMk d n) a]
    ring
  -- Sum ‖∑_a χ⁻¹(a) S_add(a)‖^2 over ALL χ : GaussianChar d = gPhi d * ∑_{a unit} ‖S_add(a)‖^2
  have hparseval_c : ((∑ χ : GaussianChar d, ‖∑ a : GMod d, χ⁻¹ a * S_add a‖ ^ 2 : ℝ) : ℂ) =
      (gPhi d : ℂ) * ((∑ a ∈ (Finset.univ : Finset (GMod d)).filter IsUnit, ‖S_add a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum]
    have hnsq : ∀ χ : GaussianChar d, ((‖∑ a : GMod d, χ⁻¹ a * S_add a‖ ^ 2 : ℝ) : ℂ) =
        (∑ a : GMod d, χ⁻¹ a * S_add a) * starRingEnd ℂ (∑ b : GMod d, χ⁻¹ b * S_add b) := by
      intro χ; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnsq, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap1 :
        ∑ a : GMod d, ∑ χ : GaussianChar d, ∑ b : GMod d,
          χ⁻¹ a * S_add a * (starRingEnd ℂ (χ⁻¹ b) * starRingEnd ℂ (S_add b)) =
        ∑ a : GMod d, ∑ b : GMod d,
          S_add a * starRingEnd ℂ (S_add b) * ∑ χ : GaussianChar d, χ⁻¹ a * χ b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [star_gChar_apply hd χ⁻¹ b, inv_inv]
      ring
    rw [hswap1]
    have hinner : ∀ a : GMod d,
        ∑ b : GMod d, S_add a * starRingEnd ℂ (S_add b) * ∑ χ : GaussianChar d, χ⁻¹ a * χ b =
        if IsUnit a then (gPhi d : ℂ) * ((‖S_add a‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro a
      by_cases ha : IsUnit a
      · simp only [ha, ↓reduceIte]
        have hterm : ∀ b : GMod d,
            S_add a * starRingEnd ℂ (S_add b) * ∑ χ : GaussianChar d, χ⁻¹ a * χ b =
            if b = a then (gPhi d : ℂ) * (S_add a * starRingEnd ℂ (S_add a)) else 0 := by
          intro b
          rw [sum_gaussianChar_inv_mul hd ha b]
          by_cases hba : b = a
          · subst hba; simp [mul_comm]
          · have hab : a ≠ b := Ne.symm hba
            simp [hba, hab]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hzero : ∑ χ : GaussianChar d, χ⁻¹ a * χ b = 0 :=
          Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ⁻¹ ha, zero_mul]
        rw [hzero, mul_zero]
    simp only [hinner, ← Finset.sum_filter]
  have hparseval : ∑ χ : GaussianChar d, ‖∑ a : GMod d, χ⁻¹ a * S_add a‖ ^ 2 =
      (gPhi d : ℝ) * ∑ a ∈ (Finset.univ : Finset (GMod d)).filter IsUnit, ‖S_add a‖ ^ 2 := by
    exact_mod_cast hparseval_c
  -- Now restrict LHS from all χ to primitive χ and use ‖gGaussSum χ⁻¹‖^2 = gnorm d
  have hprim_le :
      (gnorm d : ℝ) *
        ∑ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter gIsPrimitive,
          ‖∑ n ∈ s, b n * gCharEval χ n‖ ^ 2 ≤
      ∑ χ : GaussianChar d, ‖∑ a : GMod d, χ⁻¹ a * S_add a‖ ^ 2 := by
    rw [Finset.mul_sum]
    have heq_prim :
        ∑ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter gIsPrimitive,
          (gnorm d : ℝ) * ‖∑ n ∈ s, b n * gCharEval χ n‖ ^ 2 =
        ∑ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter gIsPrimitive,
          ‖∑ a : GMod d, χ⁻¹ a * S_add a‖ ^ 2 := by
      refine Finset.sum_congr rfl fun χ hχ => ?_
      have hprim := (mem_filter.1 hχ).2
      rw [← hconv χ hprim, norm_mul, mul_pow, norm_sq_gGaussSum_of_primitive hd (gIsPrimitive_inv hprim)]
    rw [heq_prim]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => sq_nonneg _
  have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
  rw [div_mul_eq_mul_div, div_le_iff₀ hphi_pos, mul_comm _ (gPhi d : ℝ), ← hparseval]
  exact hprim_le

end
end GaussianChen

