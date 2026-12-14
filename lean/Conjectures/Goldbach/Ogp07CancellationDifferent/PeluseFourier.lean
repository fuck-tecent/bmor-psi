import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseBoxNorms

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse

/-!
# Finite Discrete Fourier Analysis and Local `U²` Inverse (`Peluse Lem 2.4`)

All Fourier analysis uses finite sums on `Finset.range R` (`R ≥ 1`), with zero `MeasureTheory`.
-/

/-! ## Section 1: Finite Discrete Fourier Transform on `Finset.range R` -/

/-- Discrete Fourier transform of `f : ℤ → ℂ` over a finite set `S ⊆ ℤ` at frequency `ξ / R`. -/
noncomputable def dftS (R : ℕ) (S : Finset ℤ) (f : ℤ → ℂ) (ξ : ℕ) : ℂ :=
  ∑ x ∈ S, f x * eC (-(((ξ : ℝ) * (x : ℝ)) / (R : ℝ)))

/-- Finite orthogonality of additive characters on `Finset.range R`. -/
lemma sum_eC_range_div (R : ℕ) (hR : 1 ≤ R) (n : ℤ) :
    ∑ ξ ∈ Finset.range R, eC (((ξ : ℝ) * (n : ℝ)) / (R : ℝ)) =
      if (R : ℤ) ∣ n then (R : ℂ) else 0 := by
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hdvd : (R : ℤ) ∣ n
  · simp only [eq_true hdvd, ↓reduceIte]
    rcases hdvd with ⟨k, rfl⟩
    have hterm : ∀ ξ ∈ Finset.range R, eC (((ξ : ℝ) * (((R : ℤ) * k : ℤ) : ℝ)) / (R : ℝ)) = 1 := by
      intro ξ _
      have heq : ((ξ : ℝ) * (((R : ℤ) * k : ℤ) : ℝ)) / (R : ℝ) = (((ξ : ℤ) * k : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [heq, eC_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [eq_false hdvd, ↓reduceIte]
    let z : ℂ := eC ((n : ℝ) / (R : ℝ))
    have hpow : ∀ ξ : ℕ, eC (((ξ : ℝ) * (n : ℝ)) / (R : ℝ)) = z ^ ξ := by
      intro ξ
      induction ξ with
      | zero => simp [eC_zero]
      | succ ξ ih =>
        have hadd : ((((ξ + 1 : ℕ) : ℝ) * (n : ℝ)) / (R : ℝ)) =
            (((ξ : ℝ) * (n : ℝ)) / (R : ℝ)) + ((n : ℝ) / (R : ℝ)) := by
          push_cast; ring
        rw [hadd, eC_add, ih, pow_succ]
    simp_rw [hpow]
    have hz_ne : z ≠ 1 := by
      intro hz1
      unfold z eC at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have hre : ((n : ℝ) / (R : ℝ) : ℂ) = (k : ℂ) := by
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
          exact_mod_cast Real.pi_ne_zero
        apply mul_left_cancel₀ hpi
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℝ) / (R : ℝ) : ℂ)
            = 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) / (R : ℝ) : ℝ) : ℂ) := by push_cast; ring
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
      have hreal : (n : ℝ) / (R : ℝ) = (k : ℝ) := by exact_mod_cast hre
      have hint_r : (n : ℝ) = ((R : ℤ) * k : ℤ) := by
        push_cast; rw [mul_comm (R : ℝ) (k : ℝ)]; exact (div_eq_iff hR0).mp hreal
      have hint : n = (R : ℤ) * k := by exact_mod_cast hint_r
      exact hdvd ⟨k, hint⟩
    have hzR : z ^ R = 1 := by
      rw [← hpow R]
      have heq : ((R : ℝ) * (n : ℝ)) / (R : ℝ) = (n : ℝ) := by field_simp
      rw [heq, eC_int]
    have hgeom := geom_sum_mul z R
    rw [hzR, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

/-- If `x, y ∈ Finset.Icc a (a + R - 1)`, then `(R : ℤ) ∣ (x - y) ↔ x = y`. -/
lemma dvd_sub_iff_eq_of_mem_Icc {R : ℕ} {a x y : ℤ}
    (hx : x ∈ Finset.Icc a (a + R - 1)) (hy : y ∈ Finset.Icc a (a + R - 1)) :
    (R : ℤ) ∣ (x - y) ↔ x = y := by
  rw [Finset.mem_Icc] at hx hy
  constructor
  · rintro ⟨k, hk⟩
    have hlt1 : -(R : ℤ) < x - y := by omega
    have hlt2 : x - y < (R : ℤ) := by omega
    rw [hk] at hlt1 hlt2
    have hk0 : k = 0 := by nlinarith
    subst hk0; omega
  · rintro rfl; simp

/-- Finite Fourier inversion on any interval subset `S ⊆ Icc a (a + R - 1)`. -/
lemma dftS_inversion {R : ℕ} (hR : 1 ≤ R) {a : ℤ} {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc a (a + R - 1)) (f : ℤ → ℂ) {x : ℤ} (hx : x ∈ S) :
    ((R : ℂ)⁻¹) * ∑ ξ ∈ Finset.range R, dftS R S f ξ * eC (((ξ : ℝ) * (x : ℝ)) / (R : ℝ)) = f x := by
  unfold dftS
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ y ∈ S,
      ∑ ξ ∈ Finset.range R, f y * eC (-(((ξ : ℝ) * (y : ℝ)) / (R : ℝ))) * eC (((ξ : ℝ) * (x : ℝ)) / (R : ℝ)) =
      if y = x then (R : ℂ) * f x else 0 := by
    intro y hy
    have hmul : ∀ ξ ∈ Finset.range R,
        f y * eC (-(((ξ : ℝ) * (y : ℝ)) / (R : ℝ))) * eC (((ξ : ℝ) * (x : ℝ)) / (R : ℝ)) =
        f y * eC (((ξ : ℝ) * ((x - y : ℤ) : ℝ)) / (R : ℝ)) := by
      intro ξ _
      rw [mul_assoc, ← eC_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, sum_eC_range_div R hR (x - y)]
    simp only [dvd_sub_iff_eq_of_mem_Icc (hS hx) (hS hy)]
    by_cases hyx : y = x
    · subst hyx; simp [mul_comm]
    · have hxy : ¬ (x = y) := Ne.symm hyx
      simp only [eq_false hxy, eq_false hyx, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S x]
  simp only [eq_true hx, ↓reduceIte]
  have hR0 : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, inv_mul_cancel₀ hR0, one_mul]

/-- Finite Parseval identity on `Finset.range R` for `S ⊆ Icc a (a + R - 1)`. -/
lemma dftS_parseval {R : ℕ} (hR : 1 ≤ R) {a : ℤ} {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc a (a + R - 1)) (f : ℤ → ℂ) :
    ∑ ξ ∈ Finset.range R, ‖dftS R S f ξ‖ ^ 2 = (R : ℝ) * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  have hC :
      ((∑ ξ ∈ Finset.range R, ‖dftS R S f ξ‖ ^ 2 : ℝ) : ℂ) =
      ((R : ℝ) * ∑ x ∈ S, ‖f x‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    have hsq : ∀ ξ ∈ Finset.range R,
        ((‖dftS R S f ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ S, ∑ y ∈ S, (f x * star (f y)) * eC (((ξ : ℝ) * ((y - x : ℤ) : ℝ)) / (R : ℝ)) := by
      intro ξ _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold dftS
      rw [map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp_rw [map_mul, ← Complex.star_def, star_eC, neg_neg]
      have hmul : (f x * eC (-(((ξ : ℝ) * (x : ℝ)) / (R : ℝ)))) *
          (star (f y) * eC (((ξ : ℝ) * (y : ℝ)) / (R : ℝ))) =
          (f x * star (f y)) * (eC (-(((ξ : ℝ) * (x : ℝ)) / (R : ℝ))) * eC (((ξ : ℝ) * (y : ℝ)) / (R : ℝ))) := by
        ring
      rw [hmul, ← eC_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hinner : ∀ y ∈ S,
        ∑ ξ ∈ Finset.range R, (f x * star (f y)) * eC (((ξ : ℝ) * ((y - x : ℤ) : ℝ)) / (R : ℝ)) =
        if y = x then (R : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro y hy
      rw [← Finset.mul_sum, sum_eC_range_div R hR (y - x)]
      simp only [dvd_sub_iff_eq_of_mem_Icc (hS hy) (hS hx)]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        ring
      · simp only [eq_false hyx, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' S x]
    simp only [eq_true hx, ↓reduceIte, Complex.ofReal_natCast]
  exact_mod_cast hC

/-- Finite Plancherel inner product identity on `Finset.range R`. -/
lemma dftS_plancherel {R : ℕ} (hR : 1 ≤ R) {a : ℤ} {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc a (a + R - 1)) (f g : ℤ → ℂ) :
    ∑ ξ ∈ Finset.range R, dftS R S f ξ * star (dftS R S g ξ) =
      (R : ℂ) * ∑ x ∈ S, f x * star (g x) := by
  have hsq : ∀ ξ ∈ Finset.range R,
      dftS R S f ξ * star (dftS R S g ξ) =
      ∑ x ∈ S, ∑ y ∈ S, (f x * star (g y)) * eC (((ξ : ℝ) * ((y - x : ℤ) : ℝ)) / (R : ℝ)) := by
    intro ξ _
    unfold dftS
    rw [Complex.star_def, map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp_rw [map_mul, ← Complex.star_def, star_eC, neg_neg]
    have hmul : (f x * eC (-(((ξ : ℝ) * (x : ℝ)) / (R : ℝ)))) *
        (star (g y) * eC (((ξ : ℝ) * (y : ℝ)) / (R : ℝ))) =
        (f x * star (g y)) * (eC (-(((ξ : ℝ) * (x : ℝ)) / (R : ℝ))) * eC (((ξ : ℝ) * (y : ℝ)) / (R : ℝ))) := by
      ring
    rw [hmul, ← eC_add]
    congr 2; push_cast; ring
  rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hinner : ∀ y ∈ S,
      ∑ ξ ∈ Finset.range R, (f x * star (g y)) * eC (((ξ : ℝ) * ((y - x : ℤ) : ℝ)) / (R : ℝ)) =
      if y = x then (R : ℂ) * (f x * star (g x)) else 0 := by
    intro y hy
    rw [← Finset.mul_sum, sum_eC_range_div R hR (y - x)]
    simp only [dvd_sub_iff_eq_of_mem_Icc (hS hy) (hS hx)]
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte]; ring
    · simp only [eq_false hyx, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' S x]
  simp only [eq_true hx, ↓reduceIte]

/-! ## Section 2: Local `U²` Inverse Lemma (`Peluse Lemma 2.4`) via Finite DFT -/

/-- Exact `L¹` Fourier norm of the Fejér weight `μ = (unifIcc 1 H).fejer`: equals `R / H`. -/
lemma dftS_fejer_unifIcc_l1 {H R : ℕ} (hH : 1 ≤ H) (hR : 2 * H + 1 ≤ R) :
    let μ := (DirWeight.unifIcc 1 (H : ℤ) (by omega)).fejer
    ∑ ξ ∈ Finset.range R, ‖dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ‖ = (R : ℝ) / (H : ℝ) := by
  intro μ
  have hμ_dft : ∀ ξ : ℕ,
      dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ =
      ((‖dftS R (Finset.Icc (1 : ℤ) H) (fun _ => ((H : ℂ)⁻¹)) ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    unfold dftS
    have hsub := DirWeight.sum_sub (DirWeight.unifIcc 1 (H : ℤ) (by omega))
      (DirWeight.unifIcc 1 (H : ℤ) (by omega))
      (fun h => eC (-(((ξ : ℝ) * (h : ℝ)) / (R : ℝ))))
    have hμeq : μ = (DirWeight.unifIcc 1 (H : ℤ) (by omega)).sub
        (DirWeight.unifIcc 1 (H : ℤ) (by omega)) := rfl
    rw [hμeq, hsub]
    have hcardH : (Finset.Icc (1 : ℤ) H).card = H := by rw [Int.card_Icc]; omega
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
    have hsupp : (DirWeight.unifIcc 1 (H : ℤ) (by omega)).supp = Finset.Icc (1 : ℤ) H := rfl
    rw [hsupp]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hwa : (DirWeight.unifIcc 1 (H : ℤ) (by omega)).w a = (1 : ℝ) / (H : ℝ) := by
      simp only [DirWeight.unifIcc, DirWeight.unif, eq_true ha, ↓reduceIte, hcardH]
    have hwb : (DirWeight.unifIcc 1 (H : ℤ) (by omega)).w b = (1 : ℝ) / (H : ℝ) := by
      simp only [DirWeight.unifIcc, DirWeight.unif, eq_true hb, ↓reduceIte, hcardH]
    rw [hwa, hwb]
    simp_rw [map_mul, ← Complex.star_def, star_eC, neg_neg]
    have hconj : star ((H : ℂ)⁻¹) = ((H : ℂ)⁻¹) := by simp
    rw [hconj]
    have hec : eC (-(((ξ : ℝ) * ((a - b : ℤ) : ℝ)) / (R : ℝ))) =
        eC (-(((ξ : ℝ) * (a : ℝ)) / (R : ℝ))) * eC (((ξ : ℝ) * (b : ℝ)) / (R : ℝ)) := by
      rw [← eC_add]; congr 1; push_cast; ring
    rw [hec]
    push_cast; ring
  have hnorm_eq : ∀ ξ ∈ Finset.range R,
      ‖dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ‖ =
      ‖dftS R (Finset.Icc (1 : ℤ) H) (fun _ => ((H : ℂ)⁻¹)) ξ‖ ^ 2 := by
    intro ξ _
    rw [hμ_dft ξ, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [Finset.sum_congr rfl hnorm_eq]
  have hsubI : Finset.Icc (1 : ℤ) H ⊆ Finset.Icc (1 : ℤ) (1 + R - 1) :=
    Finset.Icc_subset_Icc_right (by omega)
  rw [dftS_parseval (by omega) hsubI]
  have hcardH : (Finset.Icc (1 : ℤ) H).card = H := by rw [Int.card_Icc]; omega
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_sq : ∑ _x ∈ Finset.Icc (1 : ℤ) H, ‖((H : ℂ)⁻¹)‖ ^ 2 = (1 : ℝ) / (H : ℝ) := by
    have hnorm1 : ‖((H : ℂ)⁻¹)‖ = (H : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
    simp_rw [hnorm1]
    rw [Finset.sum_const, hcardH, nsmul_eq_mul]
    field_simp
  rw [hsum_sq]
  ring

/-- Four-fold convolution Fourier identity for `∑_{x, h₁, h₂} g₁(x) star(g₂(x+h₁)) star(g₃(x+h₂)) g₄(x+h₁+h₂)`. -/
lemma sum_u2_quad_eq_dft {L R : ℕ} (hL : 1 ≤ L) (hR : 5 * L ≤ R)
    (g₁ g₂ g₃ g₄ : ℤ → ℂ)
    (_h1 : SupportedOn (Finset.Icc (1 : ℤ) L) g₁)
    (h2 : SupportedOn (Finset.Icc (1 : ℤ) L) g₂)
    (h3 : SupportedOn (Finset.Icc (1 : ℤ) L) g₃)
    (h4 : SupportedOn (Finset.Icc (1 : ℤ) L) g₄) :
    ∑ x ∈ Finset.Icc (1 : ℤ) L,
    ∑ h₁ ∈ Finset.Icc (-(L : ℤ)) L,
    ∑ h₂ ∈ Finset.Icc (-(L : ℤ)) L,
      g₁ x * star (g₂ (x + h₁)) * star (g₃ (x + h₂)) * g₄ (x + h₁ + h₂) =
    ((R : ℂ)⁻¹) * ∑ ζ ∈ Finset.range R,
      dftS R (Finset.Icc (1 : ℤ) L) g₁ ζ *
      star (dftS R (Finset.Icc (1 : ℤ) L) g₂ ζ) *
      star (dftS R (Finset.Icc (1 : ℤ) L) g₃ ζ) *
      dftS R (Finset.Icc (1 : ℤ) L) g₄ ζ := by
  let I := Finset.Icc (1 : ℤ) L
  have hR0 : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrhs_exp :
      ∑ ζ ∈ Finset.range R,
        dftS R I g₁ ζ * star (dftS R I g₂ ζ) * star (dftS R I g₃ ζ) * dftS R I g₄ ζ =
      (R : ℂ) * ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I,
        if a + d = b + c then g₁ a * star (g₂ b) * star (g₃ c) * g₄ d else 0 := by
    have hpt : ∀ ζ ∈ Finset.range R,
        dftS R I g₁ ζ * star (dftS R I g₂ ζ) * star (dftS R I g₃ ζ) * dftS R I g₄ ζ =
        ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I,
          (g₁ a * star (g₂ b) * star (g₃ c) * g₄ d) *
            eC (((ζ : ℝ) * (((b + c - a - d : ℤ) : ℝ))) / (R : ℝ)) := by
      intro ζ _
      unfold dftS
      simp_rw [Complex.star_def, map_sum (starRingEnd ℂ), map_mul, ← Complex.star_def, star_eC, neg_neg]
      rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hec :
          eC (-(((ζ : ℝ) * (a : ℝ)) / (R : ℝ))) * eC (((ζ : ℝ) * (b : ℝ)) / (R : ℝ)) *
          eC (((ζ : ℝ) * (c : ℝ)) / (R : ℝ)) * eC (-(((ζ : ℝ) * (d : ℝ)) / (R : ℝ))) =
          eC (((ζ : ℝ) * (((b + c - a - d : ℤ) : ℝ))) / (R : ℝ)) := by
        rw [← eC_add, ← eC_add, ← eC_add]; congr 1; push_cast; ring
      calc g₁ a * eC (-(((ζ : ℝ) * (a : ℝ)) / (R : ℝ))) * (star (g₂ b) * eC (((ζ : ℝ) * (b : ℝ)) / (R : ℝ))) *
            ((star (g₃ c) * eC (((ζ : ℝ) * (c : ℝ)) / (R : ℝ))) * (g₄ d * eC (-(((ζ : ℝ) * (d : ℝ)) / (R : ℝ)))))
          = (g₁ a * star (g₂ b) * star (g₃ c) * g₄ d) *
            (eC (-(((ζ : ℝ) * (a : ℝ)) / (R : ℝ))) * eC (((ζ : ℝ) * (b : ℝ)) / (R : ℝ)) *
             eC (((ζ : ℝ) * (c : ℝ)) / (R : ℝ)) * eC (-(((ζ : ℝ) * (d : ℝ)) / (R : ℝ)))) := by ring
        _ = _ := by rw [hec]
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.mul_sum, sum_eC_range_div R (by omega) (b + c - a - d)]
    have hdvd_iff : (R : ℤ) ∣ (b + c - a - d) ↔ a + d = b + c := by
      rw [Finset.mem_Icc] at ha hb hc hd
      constructor
      · rintro ⟨k, hk⟩
        have h1 : -(R : ℤ) < b + c - a - d := by omega
        have h2 : b + c - a - d < (R : ℤ) := by omega
        rw [hk] at h1 h2
        have hk0 : k = 0 := by nlinarith
        subst hk0; omega
      · intro heq; use 0; omega
    simp only [hdvd_iff]
    split_ifs <;> ring
  rw [hrhs_exp, ← mul_assoc, inv_mul_cancel₀ hR0, one_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxI : 1 ≤ x ∧ x ≤ L := Finset.mem_Icc.mp hx
  have hinner_d : ∀ b ∈ I, ∀ c ∈ I,
      (∑ d ∈ I, if x + d = b + c then g₁ x * star (g₂ b) * star (g₃ c) * g₄ d else 0) =
      g₁ x * star (g₂ b) * star (g₃ c) * g₄ (b + c - x) := by
    intro b _ c _
    have hpred : ∀ d ∈ I, (if x + d = b + c then g₁ x * star (g₂ b) * star (g₃ c) * g₄ d else 0) =
        if d = b + c - x then g₁ x * star (g₂ b) * star (g₃ c) * g₄ (b + c - x) else 0 := by
      intro d _
      by_cases hd : d = b + c - x
      · have hxd : x + d = b + c := by omega
        simp only [eq_true hd, eq_true hxd, ↓reduceIte]
        rw [hd]
      · have hxd : ¬ (x + d = b + c) := by omega
        simp only [eq_false hd, eq_false hxd, ↓reduceIte]
    rw [Finset.sum_congr rfl hpred, Finset.sum_ite_eq' I (b + c - x)]
    by_cases hmem : b + c - x ∈ I
    · simp only [eq_true hmem, ↓reduceIte]
    · simp only [eq_false hmem, ↓reduceIte, h4 _ hmem, mul_zero]
  have hrhs_bc :
      (∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I, if x + d = b + c then g₁ x * star (g₂ b) * star (g₃ c) * g₄ d else 0) =
      ∑ b ∈ I, ∑ c ∈ I, g₁ x * star (g₂ b) * star (g₃ c) * g₄ (b + c - x) :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => hinner_d b hb c hc
  rw [hrhs_bc]
  have hlhs_filt :
      ∑ h₁ ∈ Finset.Icc (-(L : ℤ)) L, ∑ h₂ ∈ Finset.Icc (-(L : ℤ)) L,
        g₁ x * star (g₂ (x + h₁)) * star (g₃ (x + h₂)) * g₄ (x + h₁ + h₂) =
      ∑ h₁ ∈ (Finset.Icc (-(L : ℤ)) L).filter (fun h₁ => x + h₁ ∈ I),
      ∑ h₂ ∈ (Finset.Icc (-(L : ℤ)) L).filter (fun h₂ => x + h₂ ∈ I),
        g₁ x * star (g₂ (x + h₁)) * star (g₃ (x + h₂)) * g₄ (x + h₁ + h₂) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    by_cases h1m : x + h₁ ∈ I
    · simp only [eq_true h1m, ↓reduceIte, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      by_cases h2m : x + h₂ ∈ I
      · simp only [eq_true h2m, ↓reduceIte]
      · simp only [eq_false h2m, ↓reduceIte, h3 _ h2m, star_zero, mul_zero, zero_mul]
    · simp only [eq_false h1m, ↓reduceIte]
      refine Finset.sum_eq_zero fun h₂ _ => ?_
      rw [h2 _ h1m, star_zero, mul_zero, zero_mul, zero_mul]
  rw [hlhs_filt]
  refine Finset.sum_bij (fun h₁ _ => x + h₁) ?_ ?_ ?_ ?_
  · intro h₁ hh₁; exact (Finset.mem_filter.mp hh₁).2
  · intro a _ b _ heq; omega
  · intro b hb
    have hbI : 1 ≤ b ∧ b ≤ L := Finset.mem_Icc.mp hb
    refine ⟨b - x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by simpa using hb⟩, by ring⟩
  · intro h₁ _
    refine Finset.sum_bij (fun h₂ _ => x + h₂) ?_ ?_ ?_ ?_
    · intro h₂ hh₂; exact (Finset.mem_filter.mp hh₂).2
    · intro a _ b _ heq; omega
    · intro c hc
      have hcI : 1 ≤ c ∧ c ≤ L := Finset.mem_Icc.mp hc
      refine ⟨c - x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by simpa using hc⟩, by ring⟩
    · intro h₂ _
      have heq : x + h₁ + h₂ = x + h₁ + (x + h₂) - x := by ring
      rw [heq]

/-- Swap a 2-by-2 nested finite sum `(h₁, h₂)` with `(ξ₁, ξ₂)` in `ℂ`. -/
private lemma sum_comm_2_2_C (s : Finset ℤ) (t : Finset ℕ) (F : ℤ → ℤ → ℕ → ℕ → ℂ) :
    ∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ b₁ ∈ t, ∑ b₂ ∈ t, F a₁ a₂ b₁ b₂ =
    ∑ b₁ ∈ t, ∑ b₂ ∈ t, ∑ a₁ ∈ s, ∑ a₂ ∈ s, F a₁ a₂ b₁ b₂ := by
  calc ∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ b₁ ∈ t, ∑ b₂ ∈ t, F a₁ a₂ b₁ b₂
      = ∑ a₁ ∈ s, ∑ b₁ ∈ t, ∑ a₂ ∈ s, ∑ b₂ ∈ t, F a₁ a₂ b₁ b₂ :=
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
    _ = ∑ b₁ ∈ t, ∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ b₂ ∈ t, F a₁ a₂ b₁ b₂ := Finset.sum_comm
    _ = ∑ b₁ ∈ t, ∑ a₁ ∈ s, ∑ b₂ ∈ t, ∑ a₂ ∈ s, F a₁ a₂ b₁ b₂ :=
        Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
    _ = ∑ b₁ ∈ t, ∑ b₂ ∈ t, ∑ a₁ ∈ s, ∑ a₂ ∈ s, F a₁ a₂ b₁ b₂ :=
        Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm

/-- Pure algebraic 7-variable reassociation for `sum_dft_swap_u2` (keeps `ring` away from `eC`/`star`). -/
private lemma u2_mul7 (a0 a1 a2 a3 u0 u1 u2 : ℂ) :
    (u0 * u1 * u2) * (a0 * a1 * a2 * a3) = (a0 * u0) * (a1 * u1) * (a2 * u2) * a3 := by ring

/-- Twisted 4-point term for `u2_inverse_local`. -/
private noncomputable def u2TwistedTerm (R : ℕ) (f : ℤ → ℂ) (h₁ h₂ : ℤ) (ξ₁ ξ₂ : ℕ) (x : ℤ) : ℂ :=
  (f x * eC (-((((ξ₁ : ℝ) + (ξ₂ : ℝ)) * (x : ℝ)) / (R : ℝ)))) *
  star (f (x + h₁) * eC (-(((ξ₁ : ℝ) * ((x + h₁ : ℤ) : ℝ)) / (R : ℝ)))) *
  star (f (x + h₂) * eC (-(((ξ₂ : ℝ) * ((x + h₂ : ℤ) : ℝ)) / (R : ℝ)))) *
  f (x + h₁ + h₂)

/-- Pointwise phase identity for `u2TwistedTerm`. -/
private lemma u2TwistedTerm_eq (R : ℕ) (f : ℤ → ℂ) (h₁ h₂ : ℤ) (ξ₁ ξ₂ : ℕ) (x : ℤ) :
    (eC (((ξ₁ : ℝ) * (h₁ : ℝ)) / (R : ℝ)) * eC (((ξ₂ : ℝ) * (h₂ : ℝ)) / (R : ℝ))) *
      (f x * star (f (x + h₁)) * star (f (x + h₂)) * f (x + h₁ + h₂)) =
    u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x := by
  unfold u2TwistedTerm
  have hec :
      eC (((ξ₁ : ℝ) * (h₁ : ℝ)) / (R : ℝ)) * eC (((ξ₂ : ℝ) * (h₂ : ℝ)) / (R : ℝ)) =
      eC (-((((ξ₁ : ℝ) + (ξ₂ : ℝ)) * (x : ℝ)) / (R : ℝ))) *
      star (eC (-(((ξ₁ : ℝ) * ((x + h₁ : ℤ) : ℝ)) / (R : ℝ)))) *
      star (eC (-(((ξ₂ : ℝ) * ((x + h₂ : ℤ) : ℝ)) / (R : ℝ)))) := by
    rw [star_eC, star_eC, neg_neg, neg_neg, ← eC_add, ← eC_add, ← eC_add]
    congr 1; push_cast; ring
  rw [hec, star_mul', star_mul']
  exact u2_mul7 _ _ _ _ _ _ _

/-- Pointwise `(h₁, h₂)` DFT expansion for `sum_dft_swap_u2` (abstract `A`, `E1`, `E2`, `T`). -/
private lemma sum_dft_pt_u2 (R : ℕ) (I : Finset ℤ) (rInv w1 w2 : ℂ) (c : ℕ → ℂ)
    (E1 E2 : ℕ → ℂ) (A : ℤ → ℂ) (T : ℕ → ℕ → ℤ → ℂ)
    (hw1 : w1 = rInv * ∑ ξ ∈ Finset.range R, c ξ * E1 ξ)
    (hw2 : w2 = rInv * ∑ ξ ∈ Finset.range R, c ξ * E2 ξ)
    (hT : ∀ ξ₁ ξ₂ x, (E1 ξ₁ * E2 ξ₂) * A x = T ξ₁ ξ₂ x) :
    (w1 * w2) * ∑ x ∈ I, A x =
    rInv ^ 2 * ∑ ξ₁ ∈ Finset.range R, ∑ ξ₂ ∈ Finset.range R, c ξ₁ * c ξ₂ * ∑ x ∈ I, T ξ₁ ξ₂ x := by
  rw [hw1, hw2]
  have hmul :
      (rInv * ∑ ξ₁ ∈ Finset.range R, c ξ₁ * E1 ξ₁) * (rInv * ∑ ξ₂ ∈ Finset.range R, c ξ₂ * E2 ξ₂) =
      rInv ^ 2 * ∑ ξ₁ ∈ Finset.range R, ∑ ξ₂ ∈ Finset.range R, (c ξ₁ * c ξ₂) * (E1 ξ₁ * E2 ξ₂) := by
    rw [sq, mul_mul_mul_comm, Finset.sum_mul_sum]
    refine congrArg (rInv * rInv * ·) ?_
    exact Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => mul_mul_mul_comm _ _ _ _
  rw [hmul, mul_assoc]
  refine congrArg (rInv ^ 2 * ·) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ₂ _ => ?_
  rw [mul_assoc]
  refine congrArg (c ξ₁ * c ξ₂ * ·) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => hT ξ₁ ξ₂ x

/-- Algebraic DFT swap helper for `boxPow_u2_eq_dft_sum`. -/
private lemma sum_dft_swap_u2 (R : ℕ) (I J : Finset ℤ) (w : ℤ → ℂ) (c : ℕ → ℂ) (f : ℤ → ℂ)
    (hinv : ∀ h ∈ J, w h = ((R : ℂ)⁻¹) *
      ∑ ξ ∈ Finset.range R, c ξ * eC (((ξ : ℝ) * (h : ℝ)) / (R : ℝ))) :
    ∑ h₁ ∈ J, ∑ h₂ ∈ J,
      (w h₁ * w h₂) * ∑ x ∈ I, f x * star (f (x + h₁)) * star (f (x + h₂)) * f (x + h₁ + h₂) =
    ((R : ℂ)⁻¹) ^ 2 *
      ∑ ξ₁ ∈ Finset.range R, ∑ ξ₂ ∈ Finset.range R,
        c ξ₁ * c ξ₂ * ∑ x ∈ I, ∑ h₁ ∈ J, ∑ h₂ ∈ J, u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x := by
  have h1 :
      ∑ h₁ ∈ J, ∑ h₂ ∈ J,
        (w h₁ * w h₂) * ∑ x ∈ I, f x * star (f (x + h₁)) * star (f (x + h₂)) * f (x + h₁ + h₂) =
      ((R : ℂ)⁻¹) ^ 2 *
        ∑ h₁ ∈ J, ∑ h₂ ∈ J, ∑ ξ₁ ∈ Finset.range R, ∑ ξ₂ ∈ Finset.range R,
          c ξ₁ * c ξ₂ * ∑ x ∈ I, u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
    exact sum_dft_pt_u2 R I ((R : ℂ)⁻¹) (w h₁) (w h₂) c
      (fun ξ => eC (((ξ : ℝ) * (h₁ : ℝ)) / (R : ℝ)))
      (fun ξ => eC (((ξ : ℝ) * (h₂ : ℝ)) / (R : ℝ)))
      (fun x => f x * star (f (x + h₁)) * star (f (x + h₂)) * f (x + h₁ + h₂))
      (fun ξ₁ ξ₂ x => u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x)
      (hinv h₁ hh₁) (hinv h₂ hh₂) (fun ξ₁ ξ₂ x => u2TwistedTerm_eq R f h₁ h₂ ξ₁ ξ₂ x)
  rw [h1]
  refine congrArg (((R : ℂ)⁻¹) ^ 2 * ·) ?_
  rw [sum_comm_2_2_C J (Finset.range R)
    (fun h₁ h₂ ξ₁ ξ₂ => c ξ₁ * c ξ₂ * ∑ x ∈ I, u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x)]
  refine Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => ?_
  have hpull :
      ∑ h₁ ∈ J, ∑ h₂ ∈ J, c ξ₁ * c ξ₂ * ∑ x ∈ I, u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x =
      c ξ₁ * c ξ₂ * ∑ h₁ ∈ J, ∑ h₂ ∈ J, ∑ x ∈ I, u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h₁ _ => (Finset.mul_sum _ _ _).symm
  rw [hpull]
  refine congrArg (c ξ₁ * c ξ₂ * ·) ?_
  calc ∑ h₁ ∈ J, ∑ h₂ ∈ J, ∑ x ∈ I, u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x
      = ∑ h₁ ∈ J, ∑ x ∈ I, ∑ h₂ ∈ J, u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x :=
        Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
    _ = ∑ x ∈ I, ∑ h₁ ∈ J, ∑ h₂ ∈ J, u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x := Finset.sum_comm

/-- Helper 1 for `u2_inverse_local`: finite Fourier inversion of `boxPow` on `Icc 1 L`. -/
private lemma boxPow_u2_eq_dft_sum {L H R : ℕ} (hH : 1 ≤ H) (hHL : H ≤ L) (hR : 5 * L ≤ R)
    {f : ℤ → ℂ} (hsupp : SupportedOn (Finset.Icc (1 : ℤ) L) f) :
    let I := Finset.Icc (1 : ℤ) L
    let μ := (DirWeight.unifIcc 1 (H : ℤ) (by omega)).fejer
    boxPow (fun _ : Fin 2 => DirWeight.unifIcc 1 (H : ℤ) (by omega)) f =
    ((R : ℂ)⁻¹) ^ 2 *
      ∑ ξ₁ ∈ Finset.range R, ∑ ξ₂ ∈ Finset.range R,
        dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₁ *
        dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₂ *
          ∑ x ∈ I, ∑ h₁ ∈ Finset.Icc (-(L : ℤ)) L, ∑ h₂ ∈ Finset.Icc (-(L : ℤ)) L,
            u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x := by
  intro I μ
  have hfejer := boxPow_eq_fejer (fun _ : Fin 2 => DirWeight.unifIcc 1 (H : ℤ) (by omega)) f
  have hμ_sub : μ.supp ⊆ Finset.Icc (-(L : ℤ)) L := by
    intro h hh
    simp only [μ, DirWeight.fejer, DirWeight.sub, DirWeight.add, DirWeight.neg, DirWeight.map,
      DirWeight.unifIcc, DirWeight.unif, Finset.mem_image, Finset.mem_product] at hh
    rcases hh with ⟨⟨a, nb⟩, ⟨ha, ⟨b, hb, rfl⟩⟩, rfl⟩
    rw [Finset.mem_Icc] at ha hb ⊢
    omega
  have hIcc_subR : Finset.Icc (-(L : ℤ)) L ⊆ Finset.Icc (-(L : ℤ)) (-(L : ℤ) + R - 1) :=
    Finset.Icc_subset_Icc_right (by omega)
  have hdft_μ_ext : ∀ ξ : ℕ,
      dftS R (Finset.Icc (-(L : ℤ)) L) (fun h => (μ.w h : ℂ)) ξ =
      dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ := by
    intro ξ
    symm
    refine Finset.sum_subset hμ_sub fun h _ hh => ?_
    dsimp only
    rw [μ.zero_of_not_mem h hh, Complex.ofReal_zero, zero_mul]
  rw [hfejer]
  let E2 : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl }
  have hpi2 : Fintype.piFinset (fun _ : Fin 2 => μ.supp) =
      (μ.supp ×ˢ μ.supp).map E2.symm.toEmbedding := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
    constructor
    · intro hv; exact ⟨(v 0, v 1), ⟨hv 0, hv 1⟩, by ext i; fin_cases i <;> rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ i; fin_cases i <;> assumption
  rw [hpi2, Finset.sum_map, Finset.sum_product]
  have hdv : ∀ h₁ h₂ : ℤ,
      ∑' x : ℤ, deltaVec ![h₁, h₂] f x =
      ∑ x ∈ I, f x * star (f (x + h₁)) * star (f (x + h₂)) * f (x + h₁ + h₂) := by
    intro h₁ h₂
    have hdv_pt : ∀ x : ℤ,
        deltaVec ![h₁, h₂] f x = f x * star (f (x + h₁)) * star (f (x + h₂)) * f (x + h₁ + h₂) := by
      intro x
      simp only [deltaVec, delta1, Fin.tail, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_mul', star_star]
      have hadd : x + h₁ + h₂ = x + h₂ + h₁ := by ring
      rw [hadd]; ring
    simp_rw [hdv_pt]
    refine tsum_eq_sum fun x hx => ?_
    rw [hsupp x hx, zero_mul, zero_mul, zero_mul]
  have hlhs_Icc :
      ∑ h₁ ∈ μ.supp, ∑ h₂ ∈ μ.supp,
        ((∏ i : Fin 2, μ.w (E2.symm.toEmbedding (h₁, h₂) i) : ℝ) : ℂ) *
          ∑' x : ℤ, deltaVec (E2.symm.toEmbedding (h₁, h₂)) f x =
      ∑ h₁ ∈ Finset.Icc (-(L : ℤ)) L, ∑ h₂ ∈ Finset.Icc (-(L : ℤ)) L,
        ((μ.w h₁ : ℂ) * (μ.w h₂ : ℂ)) *
          ∑ x ∈ I, f x * star (f (x + h₁)) * star (f (x + h₂)) * f (x + h₁ + h₂) := by
    have hrew : ∀ h₁ h₂ : ℤ,
        ((∏ i : Fin 2, μ.w (E2.symm.toEmbedding (h₁, h₂) i) : ℝ) : ℂ) *
          ∑' x : ℤ, deltaVec (E2.symm.toEmbedding (h₁, h₂)) f x =
        ((μ.w h₁ : ℂ) * (μ.w h₂ : ℂ)) *
          ∑ x ∈ I, f x * star (f (x + h₁)) * star (f (x + h₂)) * f (x + h₁ + h₂) := by
      intro h₁ h₂
      dsimp only [Equiv.toEmbedding_apply, E2, Equiv.coe_fn_symm_mk]
      rw [Fin.prod_univ_two, Complex.ofReal_mul, hdv h₁ h₂]
      rfl
    simp_rw [hrew]
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_subset (Finset.product_subset_product hμ_sub hμ_sub) fun p _ hp => ?_
    rw [Finset.mem_product, not_and_or] at hp
    rcases hp with h1 | h2
    · rw [μ.zero_of_not_mem _ h1, Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [μ.zero_of_not_mem _ h2, Complex.ofReal_zero, mul_zero, zero_mul]
  rw [hlhs_Icc]
  refine sum_dft_swap_u2 R I (Finset.Icc (-(L : ℤ)) L) (fun h => (μ.w h : ℂ))
    (fun ξ => dftS R μ.supp (fun y => (μ.w y : ℂ)) ξ) f fun h hh => ?_
  have := dftS_inversion (by omega : 1 ≤ R) hIcc_subR (fun y => (μ.w y : ℂ)) hh
  simp_rw [hdft_μ_ext] at this
  exact this.symm

/-- Helper 2 for `u2_inverse_local`: each twisted 4-fold sum is bounded by `M_sup ^ 2 * L`. -/
private lemma u2_quad_shift_bound {L R : ℕ} (hL : 1 ≤ L) (hR : 5 * L ≤ R)
    {f : ℤ → ℂ} (hsupp : SupportedOn (Finset.Icc (1 : ℤ) L) f) (hbdd : ∀ x, ‖f x‖ ≤ 1)
    {M_sup : ℝ} (hM_ge : ∀ ζ : ℕ, ζ < R → ‖dftS R (Finset.Icc (1 : ℤ) L) f ζ‖ ≤ M_sup)
    (ξ₁ ξ₂ : ℕ) :
    ‖∑ x ∈ Finset.Icc (1 : ℤ) L, ∑ h₁ ∈ Finset.Icc (-(L : ℤ)) L, ∑ h₂ ∈ Finset.Icc (-(L : ℤ)) L,
      u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x‖ ≤ M_sup ^ 2 * (L : ℝ) := by
  unfold u2TwistedTerm
  let I := Finset.Icc (1 : ℤ) L
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_nn : 0 ≤ M_sup := (norm_nonneg _).trans (hM_ge 0 (by omega))
  have hdft_shift : ∀ (k ζ : ℕ),
      dftS R I (fun y => f y * eC (-(((k : ℝ) * (y : ℝ)) / (R : ℝ)))) ζ =
      dftS R I f ((ζ + k) % R) := by
    intro k ζ
    unfold dftS
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← eC_add]
    congr 1
    let q : ℕ := (ζ + k) / R
    let r : ℕ := (ζ + k) % R
    have hmod : (r : ℝ) = (ζ : ℝ) + (k : ℝ) - (q : ℝ) * (R : ℝ) := by
      have hdiv : R * q + r = ζ + k := Nat.div_add_mod (ζ + k) R
      have hdiv_r : (R : ℝ) * (q : ℝ) + (r : ℝ) = (ζ : ℝ) + (k : ℝ) := by exact_mod_cast hdiv
      linarith
    have hdiff :
        (-(((k : ℝ) * (y : ℝ)) / (R : ℝ)) + -(((ζ : ℝ) * (y : ℝ)) / (R : ℝ))) =
        (-(((r : ℝ) * (y : ℝ)) / (R : ℝ))) + (((-((q : ℤ) * y) : ℤ) : ℝ)) := by
      rw [hmod]
      have hRne : (R : ℝ) ≠ 0 := ne_of_gt hRpos
      push_cast; field_simp; ring
    rw [hdiff, eC_add_int]
  let g₁ : ℤ → ℂ := fun y => f y * eC (-((((ξ₁ + ξ₂ : ℕ) : ℝ) * (y : ℝ)) / (R : ℝ)))
  let g₂ : ℤ → ℂ := fun y => f y * eC (-(((ξ₁ : ℝ) * (y : ℝ)) / (R : ℝ)))
  let g₃ : ℤ → ℂ := fun y => f y * eC (-(((ξ₂ : ℝ) * (y : ℝ)) / (R : ℝ)))
  have hg1_pt : ∀ y : ℤ, f y * eC (-((((ξ₁ : ℝ) + (ξ₂ : ℝ)) * (y : ℝ)) / (R : ℝ))) = g₁ y := by
    intro y; dsimp only [g₁]; rw [Nat.cast_add]
  simp_rw [hg1_pt]
  have hsupp1 : SupportedOn I g₁ := fun y hy => by simp [g₁, hsupp y hy]
  have hsupp2 : SupportedOn I g₂ := fun y hy => by simp [g₂, hsupp y hy]
  have hsupp3 : SupportedOn I g₃ := fun y hy => by simp [g₃, hsupp y hy]
  rw [sum_u2_quad_eq_dft hL hR g₁ g₂ g₃ f hsupp1 hsupp2 hsupp3 hsupp]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have htri :
      ‖∑ ζ ∈ Finset.range R,
        dftS R I g₁ ζ * star (dftS R I g₂ ζ) * star (dftS R I g₃ ζ) * dftS R I f ζ‖ ≤
      M_sup ^ 2 * ∑ ζ ∈ Finset.range R, ‖dftS R I g₁ ζ‖ * ‖dftS R I g₂ ζ‖ := by
    calc ‖∑ ζ ∈ Finset.range R, _‖
        ≤ ∑ ζ ∈ Finset.range R, ‖dftS R I g₁ ζ * star (dftS R I g₂ ζ) * star (dftS R I g₃ ζ) * dftS R I f ζ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ζ ∈ Finset.range R, M_sup ^ 2 * (‖dftS R I g₁ ζ‖ * ‖dftS R I g₂ ζ‖) := by
          refine Finset.sum_le_sum fun ζ hζ => ?_
          rw [Finset.mem_range] at hζ
          simp only [norm_mul, norm_star]
          have h3le : ‖dftS R I g₃ ζ‖ ≤ M_sup := by
            rw [hdft_shift ξ₂ ζ]; exact hM_ge _ (Nat.mod_lt _ (by omega))
          have h4le : ‖dftS R I f ζ‖ ≤ M_sup := hM_ge ζ hζ
          have h34 : ‖dftS R I g₃ ζ‖ * ‖dftS R I f ζ‖ ≤ M_sup ^ 2 := by
            rw [sq]; exact mul_le_mul h3le h4le (norm_nonneg _) hM_nn
          calc ‖dftS R I g₁ ζ‖ * ‖dftS R I g₂ ζ‖ * ‖dftS R I g₃ ζ‖ * ‖dftS R I f ζ‖
              = (‖dftS R I g₃ ζ‖ * ‖dftS R I f ζ‖) * (‖dftS R I g₁ ζ‖ * ‖dftS R I g₂ ζ‖) := by ring
            _ ≤ M_sup ^ 2 * (‖dftS R I g₁ ζ‖ * ‖dftS R I g₂ ζ‖) :=
                mul_le_mul_of_nonneg_right h34 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M_sup ^ 2 * ∑ ζ ∈ Finset.range R, ‖dftS R I g₁ ζ‖ * ‖dftS R I g₂ ζ‖ :=
          (Finset.mul_sum _ _ _).symm
  have hcs_p : ∑ ζ ∈ Finset.range R, ‖dftS R I g₁ ζ‖ * ‖dftS R I g₂ ζ‖ ≤ (R : ℝ) * (L : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range R)
      (fun ζ => ‖dftS R I g₁ ζ‖) (fun ζ => ‖dftS R I g₂ ζ‖)
    have hIsub : I ⊆ Finset.Icc (1 : ℤ) (1 + R - 1) := Finset.Icc_subset_Icc_right (by omega)
    have hcardI : (I.card : ℝ) = (L : ℝ) := by
      have : I.card = L := by dsimp only [I]; rw [Int.card_Icc]; omega
      exact_mod_cast this
    have hp1 : ∑ ζ ∈ Finset.range R, ‖dftS R I g₁ ζ‖ ^ 2 ≤ (R : ℝ) * (L : ℝ) := by
      rw [dftS_parseval (by omega) hIsub g₁]
      refine mul_le_mul_of_nonneg_left ?_ hRpos.le
      calc ∑ x ∈ I, ‖g₁ x‖ ^ 2 ≤ ∑ _x ∈ I, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have : ‖g₁ x‖ ≤ 1 := by simp [g₁, norm_eC, hbdd x]
            nlinarith [norm_nonneg (g₁ x)]
        _ = (L : ℝ) := by simp [hcardI]
    have hp2 : ∑ ζ ∈ Finset.range R, ‖dftS R I g₂ ζ‖ ^ 2 ≤ (R : ℝ) * (L : ℝ) := by
      rw [dftS_parseval (by omega) hIsub g₂]
      refine mul_le_mul_of_nonneg_left ?_ hRpos.le
      calc ∑ x ∈ I, ‖g₂ x‖ ^ 2 ≤ ∑ _x ∈ I, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have : ‖g₂ x‖ ≤ 1 := by simp [g₂, norm_eC, hbdd x]
            nlinarith [norm_nonneg (g₂ x)]
        _ = (L : ℝ) := by simp [hcardI]
    have hsq : (∑ ζ ∈ Finset.range R, ‖dftS R I g₁ ζ‖ * ‖dftS R I g₂ ζ‖) ^ 2 ≤ ((R : ℝ) * (L : ℝ)) ^ 2 := by
      rw [sq ((R : ℝ) * (L : ℝ))]
      exact hcs.trans (mul_le_mul hp1 hp2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hnn1 : 0 ≤ ∑ ζ ∈ Finset.range R, ‖dftS R I g₁ ζ‖ * ‖dftS R I g₂ ζ‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hnn2 : 0 ≤ (R : ℝ) * (L : ℝ) := mul_nonneg hRpos.le (Nat.cast_nonneg L)
    nlinarith
  have hcomb : (R : ℝ)⁻¹ * ‖∑ ζ ∈ Finset.range R, _‖ ≤ (R : ℝ)⁻¹ * (M_sup ^ 2 * ((R : ℝ) * (L : ℝ))) :=
    mul_le_mul_of_nonneg_left (htri.trans (mul_le_mul_of_nonneg_left hcs_p (sq_nonneg _)))
      (inv_nonneg.mpr hRpos.le)
  refine hcomb.trans (le_of_eq ?_)
  have hRne : (R : ℝ) ≠ 0 := ne_of_gt hRpos
  field_simp

/-- **Peluse Lemma 2.4** (Local `U²` Inverse Theorem via finite DFT, zero `MeasureTheory`!):
    If `f` is 1-bounded supported on `Icc 1 L` (`1 ≤ H ≤ L`) and
    `boxPowR ![unifIcc 1 H, unifIcc 1 H] f ≥ δ * L` (`δ > 0`), then there exists `β : ℝ` such that
    `‖∑ x ∈ Icc 1 L, f x * eC (β * x)‖ ≥ Real.sqrt δ * H`. -/
lemma u2_inverse_local {L H : ℕ} (hL : 1 ≤ L) (hH : 1 ≤ H) (hHL : H ≤ L)
    {f : ℤ → ℂ} (hsupp : SupportedOn (Finset.Icc (1 : ℤ) L) f) (hbdd : ∀ x, ‖f x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hbox : δ * (L : ℝ) ≤ boxPowR (fun _ : Fin 2 => DirWeight.unifIcc 1 (H : ℤ) (by omega)) f) :
    ∃ β : ℝ, Real.sqrt δ * (H : ℝ) ≤ ‖∑ x ∈ Finset.Icc (1 : ℤ) L, f x * eC (β * (x : ℝ))‖ := by
  let R : ℕ := 5 * L
  have hR5 : 5 * L ≤ R := le_rfl
  have hR2H : 2 * H + 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  let I := Finset.Icc (1 : ℤ) L
  let μ := (DirWeight.unifIcc 1 (H : ℤ) (by omega)).fejer
  let M_sup : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun ζ : Fin R => ‖dftS R I f ζ.val‖)
  have hM_ge : ∀ ζ : ℕ, ζ < R → ‖dftS R I f ζ‖ ≤ M_sup := fun ζ hζ =>
    Finset.le_sup' (f := fun z : Fin R => ‖dftS R I f z.val‖) (Finset.mem_univ (⟨ζ, hζ⟩ : Fin R))
  have hM_nn : 0 ≤ M_sup := (norm_nonneg _).trans (hM_ge 0 (by omega))
  let Q : ℕ → ℕ → ℂ := fun ξ₁ ξ₂ =>
    ∑ x ∈ I, ∑ h₁ ∈ Finset.Icc (-(L : ℤ)) L, ∑ h₂ ∈ Finset.Icc (-(L : ℤ)) L,
      u2TwistedTerm R f h₁ h₂ ξ₁ ξ₂ x
  have hbox_inv : boxPow (fun _ : Fin 2 => DirWeight.unifIcc 1 (H : ℤ) (by omega)) f =
      ((R : ℂ)⁻¹) ^ 2 *
        ∑ ξ₁ ∈ Finset.range R, ∑ ξ₂ ∈ Finset.range R,
          dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₁ *
          dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₂ * Q ξ₁ ξ₂ :=
    boxPow_u2_eq_dft_sum hH hHL hR5 hsupp
  have hQ_bound : ∀ ξ₁ ξ₂ : ℕ, ‖Q ξ₁ ξ₂‖ ≤ M_sup ^ 2 * (L : ℝ) :=
    fun ξ₁ ξ₂ => u2_quad_shift_bound hL hR5 hsupp hbdd hM_ge ξ₁ ξ₂
  have hmain : δ * (L : ℝ) ≤ (M_sup ^ 2 * (L : ℝ)) / (H : ℝ) ^ 2 := by
    have ⟨hreal, hnn⟩ := boxPow_real_nonneg (by omega : 1 ≤ 2)
      (fun _ : Fin 2 => DirWeight.unifIcc 1 (H : ℤ) (by omega)) hsupp
    have hnorm_box : boxPowR (fun _ : Fin 2 => DirWeight.unifIcc 1 (H : ℤ) (by omega)) f =
        ‖boxPow (fun _ : Fin 2 => DirWeight.unifIcc 1 (H : ℤ) (by omega)) f‖ := by
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm_box, hbox_inv, norm_mul, norm_pow, norm_inv, Complex.norm_natCast] at hbox
    have htri :
        ‖∑ ξ₁ ∈ Finset.range R, ∑ ξ₂ ∈ Finset.range R,
          dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₁ *
          dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₂ * Q ξ₁ ξ₂‖ ≤
        ((R : ℝ) / (H : ℝ)) ^ 2 * (M_sup ^ 2 * (L : ℝ)) := by
      calc ‖∑ ξ₁ ∈ Finset.range R, ∑ ξ₂ ∈ Finset.range R,
              dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₁ *
              dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₂ * Q ξ₁ ξ₂‖
          ≤ ∑ ξ₁ ∈ Finset.range R, ∑ ξ₂ ∈ Finset.range R,
              ‖dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₁‖ *
              ‖dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₂‖ *
              (M_sup ^ 2 * (L : ℝ)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ₁ _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun ξ₂ _ => ?_))
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left (hQ_bound ξ₁ ξ₂)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (∑ ξ₁ ∈ Finset.range R, ‖dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₁‖) *
            (∑ ξ₂ ∈ Finset.range R, ‖dftS R μ.supp (fun h => (μ.w h : ℂ)) ξ₂‖) *
            (M_sup ^ 2 * (L : ℝ)) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [← Finset.sum_mul]
        _ = ((R : ℝ) / (H : ℝ)) ^ 2 * (M_sup ^ 2 * (L : ℝ)) := by
            rw [dftS_fejer_unifIcc_l1 hH hR2H]; ring
    refine hbox.trans ((mul_le_mul_of_nonneg_left htri (sq_nonneg _)).trans (le_of_eq ?_))
    have hRne : (R : ℝ) ≠ 0 := ne_of_gt hRpos
    have hHne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMsq : δ * (H : ℝ) ^ 2 ≤ M_sup ^ 2 := by
    have h1 : δ * (L : ℝ) * (H : ℝ) ^ 2 ≤ M_sup ^ 2 * (L : ℝ) :=
      (le_div_iff₀ (sq_pos_of_pos hHpos)).mp hmain
    nlinarith
  have hM_lb : Real.sqrt δ * (H : ℝ) ≤ M_sup := by
    have hsq : (Real.sqrt δ * (H : ℝ)) ^ 2 ≤ M_sup ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ.le]; exact hMsq
    nlinarith [Real.sqrt_nonneg δ, hM_nn]
  obtain ⟨ζ₀, _, hζ₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun ζ : Fin R => ‖dftS R I f ζ.val‖)
  refine ⟨-(((ζ₀.val : ℝ)) / (R : ℝ)), ?_⟩
  have heq : ∑ x ∈ I, f x * eC (-((ζ₀.val : ℝ) / (R : ℝ)) * (x : ℝ)) = dftS R I f ζ₀.val := by
    unfold dftS
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2; ring
  rw [heq, ← hζ₀]
  exact hM_lb

/-! ## Section 3: Elementary Geometric Sum Bound -/

/-- Elementary geometric sum bound: `‖∑ n ∈ Icc a b, eC (θ * n)‖ ≤ 1 / (2 * |θ - k|)` when `0 < |θ - k| ≤ 1/2`. -/
lemma norm_sum_eC_Icc_le_inv_dist (a b : ℤ) (hab : a ≤ b) (θ : ℝ) (k : ℤ)
    (hdist : 0 < |θ - k|) (hle_half : |θ - k| ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Icc a b, eC (θ * (n : ℝ))‖ ≤ 1 / (2 * |θ - k|) := by
  let z : ℂ := eC θ
  have hz_ne : z ≠ 1 := by
    intro hz1
    unfold z eC at hz1
    rw [Complex.exp_eq_one_iff] at hz1
    rcases hz1 with ⟨m, hm⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have hθm : (θ : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc (2 * (Real.pi : ℂ) * Complex.I) * (θ : ℂ)
          = 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) := rfl
        _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by ring
    have hθmr : θ = (m : ℝ) := by exact_mod_cast hθm
    have hne : m ≠ k := by
      intro hmk; subst hmk; rw [hθmr, sub_self, abs_zero] at hdist; exact lt_irrefl 0 hdist
    have hge1 : (1 : ℝ) ≤ |((m : ℝ) - (k : ℝ))| := by
      have : (1 : ℤ) ≤ |m - k| := Int.one_le_abs (sub_ne_zero.mpr hne)
      exact_mod_cast this
    rw [hθmr] at hle_half
    linarith
  let L : ℕ := (b - a + 1).toNat
  have hsum_geom : ∑ n ∈ Finset.Icc a b, eC (θ * (n : ℝ)) =
      eC (θ * (a : ℝ)) * ∑ j ∈ Finset.range L, z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => (n - a).toNat) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨a + j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have hpow_nat : ∀ m : ℕ, z ^ m = eC (θ * (m : ℝ)) := by
        intro m
        induction m with
        | zero => simp [eC_zero]
        | succ m ih =>
          have hadd : θ * ((m + 1 : ℕ) : ℝ) = θ * (m : ℝ) + θ := by push_cast; ring
          rw [pow_succ, ih, hadd, eC_add]
      have hpow : z ^ (n - a).toNat = eC (θ * ((n - a : ℤ) : ℝ)) := by
        rw [hpow_nat]
        have hnat : ((n - a).toNat : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
        have hnat_r : (((n - a).toNat : ℕ) : ℝ) = ((n - a : ℤ) : ℝ) := by exact_mod_cast hnat
        rw [hnat_r]
      rw [hpow, ← eC_add]
      congr 1; push_cast; ring
  rw [hsum_geom, norm_mul, norm_eC, one_mul]
  have hgeom : (∑ j ∈ Finset.range L, z ^ j) * (z - 1) = z ^ L - 1 := geom_sum_mul z L
  have hnum : ‖z ^ L - 1‖ ≤ 2 := by
    calc ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ L + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_eC, one_pow]; norm_num
  have hmul_norm : ‖∑ j ∈ Finset.range L, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]; exact hnum
  have hden : 4 * |θ - k| ≤ ‖z - 1‖ := by
    let t : ℝ := θ - k
    have hz_t : z = eC t := by
      unfold z; have : θ = t + k := by ring
      rw [this, eC_add_int]
    rw [hz_t]
    have hnorm_eq : ‖eC t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
      have hfac : eC t - 1 = eC (t / 2) * (eC (t / 2) - eC (-(t / 2))) := by
        rw [mul_sub, ← eC_add, ← eC_add]
        have h1 : t / 2 + t / 2 = t := by ring
        have h2 : t / 2 + -(t / 2) = 0 := by ring
        rw [h1, h2, eC_zero]
      have hsin : eC (t / 2) - eC (-(t / 2)) = 2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
        unfold eC
        have h1 : 2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have h2 : 2 * Real.pi * Complex.I * ((-(t / 2) : ℝ) : ℂ) = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
          Complex.sin_neg, Complex.ofReal_sin]
        ring
      rw [hfac, norm_mul, norm_eC, one_mul, hsin, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    have hpi_t : |Real.pi * t| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have : |t| ≤ 1 / 2 := hle_half
      nlinarith [Real.pi_pos]
    have hsin_lb : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
      have habs : |Real.sin (Real.pi * t)| = Real.sin |Real.pi * t| := by
        rcases le_or_gt 0 (Real.pi * t) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
            (by linarith [Real.pi_pos, hpi_t, abs_of_nonneg h]))]
        · rw [abs_of_neg h]
          have hnn : 0 ≤ -(Real.pi * t) := by linarith
          have hle : -(Real.pi * t) ≤ Real.pi := by linarith [Real.pi_pos, hpi_t, abs_of_neg h]
          have hsn : 0 ≤ Real.sin (-(Real.pi * t)) := Real.sin_nonneg_of_nonneg_of_le_pi hnn hle
          rw [Real.sin_neg] at hsn
          rw [abs_of_nonpos (by linarith), Real.sin_neg]
      rw [habs]
      have hmul := Real.mul_le_sin (abs_nonneg (Real.pi * t)) hpi_t
      rw [abs_mul, abs_of_pos Real.pi_pos] at hmul ⊢
      have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_ne_zero]
      linarith
    linarith
  have h1 : ‖∑ j ∈ Finset.range L, z ^ j‖ * (4 * |θ - k|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans hmul_norm
  rw [le_div_iff₀ (by linarith : 0 < 2 * |θ - k|)]
  linarith

end Conjectures.Goldbach.Ogp07.Peluse
