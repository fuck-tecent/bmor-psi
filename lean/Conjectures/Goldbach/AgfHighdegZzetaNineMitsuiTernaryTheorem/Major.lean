import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.MajorBounds
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.MajorCenters

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGoldNine.MajorMethod

variable {K : Type} [Field K] [NumberField K]

/-- The three prime sums on a finite grid, with the target phase included. -/
def primeTriple (c : ℤ) (X : ℕ) (z : 𝓞 K) (t : Fr K) : ℂ :=
  pSum c X t ^ 2 * pSum (-2*c) X t * wave t (-z)

def seriesPart (Q : ℕ) (z : 𝓞 K) : ℂ :=
  ∑ r ∈ centers K Q, ram r ^ 3 * wave r (-z)

def integralPart (c : ℤ) (X P Q : ℕ) (z : 𝓞 K) : ℂ :=
  ∑ t ∈ (tors K P).filter (near Q X), uSum c X t ^ 2 * uSum (-2*c) X t * wave t (-z)

def mainTerm (κ : ℝ) (c : ℤ) (X P Q : ℕ) (z : 𝓞 K) : ℂ :=
  (κ : ℂ) ^ 3 * seriesPart Q z * integralPart c X P Q z

/-- Only the squared prime factor needs a square mean bound. -/
def SquareBounds (K : Type) [Field K] [NumberField K] (c : ℤ) (κ : ℝ) (X P : ℕ) (D : ℝ) : Prop :=
  (∑ t ∈ tors K P, ‖pSum c X t‖ ^ 2) ≤ D ∧
  κ ^ 2 * (∑ t ∈ tors K P, ‖uSum c X t‖ ^ 2) ≤ D ∧
  κ ^ 2 * (∑ t ∈ tors K P, ‖uSum (-2*c) X t‖ ^ 2) ≤ D

def PrimeApprox (K : Type) [Field K] [NumberField K] (c : ℤ) (κ : ℝ) (X Q : ℕ) (E : ℝ) : Prop :=
  ∀ r ∈ centers K Q, ∀ h : Fr K, near Q X h →
    ‖pSum c X (r + h) - model κ c X r h‖ ≤ E

lemma eventual_prime_approx {c : ℤ} {κ : ℝ}
    (hmain : MajorEstimate K c κ) (hpow : PrimePowerBound K c) (A B : ℕ) :
    ∀ᶠ X : ℕ in atTop, PrimeApprox K c κ X (scale A X) (2 * skipBound K B X) := by
  filter_upwards [hmain A B, hpow B] with X hm hp
  intro r hr h hh
  obtain ⟨hr0, hrQ⟩ := mem_centers.mp hr
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (vSum c X (r + h)) _).trans
    (add_le_add (hp _) (hm r h hr0 hrQ hh))

lemma single_arc_error {c : ℤ} {κ E D : ℝ} {X P Q : ℕ}
    (hk : 0 < κ) (hE : 0 ≤ E)
    (hf : PrimeApprox K c κ X Q E) (hg : PrimeApprox K (-2*c) κ X Q E)
    (hsq : SquareBounds K c κ X P D) (z : 𝓞 K)
    {r : Fr K} (hr : r ∈ centers K Q) (hrP : r ∈ tors K P) :
    ‖(∑ h ∈ (tors K P).filter (near Q X), primeTriple c X z (r + h)) -
      ∑ h ∈ (tors K P).filter (near Q X),
        model κ c X r h ^ 2 * model κ (-2*c) X r h * wave (r + h) (-z)‖ ≤ 4 * E * D := by
  let H := (tors K P).filter (near Q X)
  have hsub : H ⊆ tors K P := Finset.filter_subset _ _
  have hram : ‖(κ : ℂ) * ram r‖ ≤ κ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    exact mul_le_of_le_one_right hk.le (norm_ram_le_one r (mem_centers.mp hr).1)
  refine sum_product_error H (fun h => pSum c X (r + h)) (fun h => pSum (-2*c) X (r + h))
    (model κ c X r) (model κ (-2*c) X r) (fun h => wave (r + h) (-z)) hE
    (fun h hh => hf r hr h (Finset.mem_filter.mp hh).2)
    (fun h hh => hg r hr h (Finset.mem_filter.mp hh).2)
    (fun h _ => norm_wave _ _)
    ((shifted_square_sum hrP (pSum c X) hsub).trans hsq.1) ?_ ?_
  · exact (scaled_square_sum (uSum c X) hsub hram le_rfl).trans hsq.2.1
  · exact (scaled_square_sum (uSum (-2*c) X) hsub hram le_rfl).trans hsq.2.2

lemma major_error {c : ℤ} {κ E D : ℝ} {X P Q : ℕ}
    (hk : 0 < κ) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hP : 0 < P) (hdiv : Q.factorial ∣ P) (hX : 0 < X)
    (hsep : 2 * (Q : ℝ) ^ 3 < (X : ℝ))
    (hf : PrimeApprox K c κ X Q E) (hg : PrimeApprox K (-2*c) κ X Q E)
    (hsq : SquareBounds K c κ X P D) (z : 𝓞 K) :
    ‖(∑ t ∈ (tors K P).filter (major Q X), primeTriple c X z t) - mainTerm κ c X P Q z‖ ≤
      (Q : ℝ) ^ (deg K + 1) * (4 * E * D) := by
  unfold mainTerm seriesPart integralPart
  rw [major_sum _ hP hdiv hX hsep, ← model_factor, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ centers K Q, 4 * E * D :=
      Finset.sum_le_sum fun r hr =>
        single_arc_error hk hE hf hg hsq z hr (center_mem_tors hP hdiv hr)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast centers_card_le K Q) (by positivity)

lemma minor_error {c : ℤ} {κ E D : ℝ} {X P Q : ℕ} (hE : 0 ≤ E)
    (hm : ∀ t : Fr K, ¬ major Q X t → ‖pSum (-2*c) X t‖ ≤ E)
    (hsq : SquareBounds K c κ X P D) (z : 𝓞 K) :
    ‖∑ t ∈ (tors K P).filter (fun t => ¬ major Q X t), primeTriple c X z t‖ ≤ E * D := by
  refine sum_minor_bound _ (pSum c X) (pSum (-2*c) X) (fun t => wave t (-z)) hE
    (fun t ht => hm t (Finset.mem_filter.mp ht).2) (fun t _ => norm_wave _ _) ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun t _ _ => sq_nonneg ‖pSum c X t‖)).trans hsq.1

/-- Choose the major estimate exponent to absorb all rational centers.
The minor estimate has the fixed exponent four. -/
theorem total_error {c : ℤ} {κ D : ℝ} {X P A : ℕ}
    (hk : 0 < κ) (hD : 0 ≤ D) (hP : 0 < P) (hdiv : (scale A X).factorial ∣ P)
    (hX : 0 < X) (hL : 1 ≤ Real.log (X : ℝ))
    (hsep : 2 * (scale A X : ℝ) ^ 3 < (X : ℝ))
    (hf : PrimeApprox K c κ X (scale A X) (2 * skipBound K (A * (deg K + 1) + 4) X))
    (hg : PrimeApprox K (-2*c) κ X (scale A X) (2 * skipBound K (A * (deg K + 1) + 4) X))
    (hm : ∀ t : Fr K, ¬ major (scale A X) X t → ‖pSum (-2*c) X t‖ ≤ 2 * skipBound K 4 X)
    (hsq : SquareBounds K c κ X P D) (z : 𝓞 K) :
    ‖(∑ t ∈ tors K P, primeTriple c X z t) - mainTerm κ c X P (scale A X) z‖ ≤
      10 * skipBound K 4 X * D := by
  have hb := major_error hk (mul_nonneg (by norm_num) (skip_nonneg K _ hL))
    hD hP hdiv hX hsep hf hg hsq z
  have hs := minor_error (mul_nonneg (by norm_num) (skip_nonneg K _ hL)) hm hsq z
  rw [← Finset.sum_filter_add_sum_filter_not (tors K P) (major (scale A X) X)
    (primeTriple c X z), add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add hb hs).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (scale_skip K A (deg K + 1) hL) hD]

lemma main_lower {κ δ : ℝ} {c : ℤ} {X P Q : ℕ} {z : 𝓞 K} (hk : 0 < κ) (hδ : 0 < δ)
    (hs : (1/20 : ℝ) ≤ (seriesPart Q z).re)
    (hi : δ * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 ≤ (integralPart c X P Q z).re)
    (him : (integralPart c X P Q z).im = 0) :
    (κ ^ 3 * (1/20) * δ) * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 ≤
      (mainTerm κ c X P Q z).re := by
  simp only [mainTerm, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, him, zero_mul, mul_zero, sub_zero]
  have h1 := mul_le_mul_of_nonneg_left hs (pow_nonneg hk.le 3)
  have h2 := mul_le_mul h1 hi (by positivity)
    ((show 0 ≤ κ ^ 3 * (1 / 20 : ℝ) by positivity).trans h1)
  linarith only [h2]

/-- Combine the three Parseval estimates, allowing the logarithmic loss only once. -/
lemma eventual_square_bounds (K : Type) [Field K] [NumberField K] (c : ℤ) (κ : ℝ)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (∑ t ∈ tors K P, ‖pSum c X t‖ ^ 2) ≤
        C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * Real.log (X : ℝ) ^ 2)
    (hu : ∀ b : ℤ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (∑ t ∈ tors K P, ‖uSum b X t‖ ^ 2) ≤
        C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      SquareBounds K c κ X P (C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * Real.log (X : ℝ) ^ 2) := by
  obtain ⟨Cp, hCp, hpep⟩ := hp
  obtain ⟨Cu, hCu, huep⟩ := hu c
  obtain ⟨Cv, hCv, hvep⟩ := hu (-2*c)
  let C := Cp + κ ^ 2 * Cu + κ ^ 2 * Cv
  have hC : 0 < C := by unfold C; positivity
  have hCp' : Cp ≤ C := by
    unfold C
    linarith only [mul_nonneg (sq_nonneg κ) hCu.le, mul_nonneg (sq_nonneg κ) hCv.le]
  have hCu' : κ ^ 2 * Cu ≤ C := by
    unfold C
    linarith only [hCp, mul_nonneg (sq_nonneg κ) hCv.le]
  have hCv' : κ ^ 2 * Cv ≤ C := by
    unfold C
    linarith only [hCp, mul_nonneg (sq_nonneg κ) hCu.le]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hpep, huep, hvep, eventually_log_ge 1] with X hpX huX hvX hL
  intro P hP
  have hupp (u : ℝ) (hle : κ ^ 2 * u ≤ C) :
      κ ^ 2 * (u * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K) ≤
        C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * Real.log (X : ℝ) ^ 2 := by
    rw [← mul_assoc, ← mul_assoc]
    exact le_trans (show κ ^ 2 * u * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K ≤
      C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K by gcongr)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  exact ⟨(hpX P hP).trans (by gcongr),
    (mul_le_mul_of_nonneg_left (huX P hP) (sq_nonneg κ)).trans (hupp Cu hCu'),
    (mul_le_mul_of_nonneg_left (hvX P hP) (sq_nonneg κ)).trans (hupp Cv hCv')⟩

/-- A uniform positive lower bound for the singular series and a positive
centered lattice count imply eventual positivity of the weighted prime count. -/
theorem positive_circle {c : ℤ} {κ : ℝ} (hk : 0 < κ)
    (hf : MajorEstimate K c κ) (hg : MajorEstimate K (-2*c) κ)
    (hm : MinorEstimate K (-2*c))
    (hpc : PrimePowerBound K c) (hpd : PrimePowerBound K (-2*c))
    (hsq : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      SquareBounds K c κ X P (C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * Real.log (X : ℝ) ^ 2))
    (z : 𝓞 K)
    (hseries : ∀ Q : ℕ, 0 < Q → (1/20 : ℝ) ≤ (seriesPart Q z).re)
    (hintegral : ∀ A : ℕ, 0 < A → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
        δ * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 ≤
          (integralPart c X P (scale A X) z).re ∧ (integralPart c X P (scale A X) z).im = 0) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (scale A X).factorial ∣ P → 0 < (∑ t ∈ tors K P, primeTriple c X z t).re := by
  obtain ⟨A, ha, hminor⟩ := minor_for_primes hm hpd
  obtain ⟨C, hC, hD⟩ := hsq
  obtain ⟨δ, hδ, hI⟩ := hintegral A ha
  let B := A * (deg K + 1) + 4
  have hcoeff : 0 < κ ^ 3 * (1/20 : ℝ) * δ := by positivity
  refine ⟨A, ha, ?_⟩
  filter_upwards [hminor, hD, hI, eventual_prime_approx hf hpc A B,
    eventual_prime_approx hg hpd A B, scale_separated A, eventually_log_ge 1,
    eventually_gt_atTop 0, eventual_small_error K C hcoeff] with X hmi hs hi hfc hgc hsep hL hX herr
  intro P hP hdiv
  have hP0 : 0 < P := by omega
  have hdiff := total_error hk (by positivity) hP0 hdiv hX hL hsep hfc hgc hmi (hs P hP) z
  have hmain := main_lower hk hδ (hseries _ (scale_pos hL)) (hi P hP).1 (hi P hP).2
  have hsmall := hdiff.trans_lt ((herr P hP0).trans_le hmain)
  have hreal := (Complex.abs_re_le_norm _).trans_lt hsmall
  rw [Complex.sub_re] at hreal
  linarith only [(abs_lt.mp hreal).1]

/-- Choose a grid containing all rational centers, with no aliasing of the target. -/
theorem triple_of_positive_circle {c : ℤ} {z : 𝓞 K}
    (hpos : ∃ A : ℕ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (scale A X).factorial ∣ P → 0 < (∑ t ∈ tors K P, primeTriple c X z t).re)
    (hrep : ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      0 < (∑ t ∈ tors K P, primeTriple c X z t).re →
      ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z) :
    ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  obtain ⟨A, _, ha⟩ := hpos
  obtain ⟨X, hX, hrepX⟩ := (ha.and hrep).exists
  have hP := Nat.le_mul_of_pos_left (10 * X) (Nat.factorial_pos (scale A X))
  exact hrepX _ hP (hX _ hP (dvd_mul_right _ _))

end CMGoldNine.MajorMethod
end
