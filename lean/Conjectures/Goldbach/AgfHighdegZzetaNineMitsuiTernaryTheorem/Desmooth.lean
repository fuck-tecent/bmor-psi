import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SmPartial

open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

lemma idealBall_mono {n m : ℕ} (h : n ≤ m) : idealBall K n ⊆ idealBall K m := by
  intro I hI
  obtain ⟨hne, hle⟩ := mem_idealBall.mp hI
  exact mem_idealBall.mpr ⟨hne, hle.trans h⟩

private def countAt (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  (idealBall K n).card

private def countMass (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, countAt K k

private def sumMass (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, qDirSum ξ k

private lemma countAt_mono (K : Type) [Field K] [NumberField K] :
    Monotone (countAt K) := by
  intro n m h
  exact Nat.cast_le.mpr (Finset.card_le_card (idealBall_mono h))

private lemma countMass_diff (K : Type) [Field K] [NumberField K] (n h : ℕ) :
    countMass K (n + h) - countMass K n = ∑ k ∈ Finset.range h, countAt K (n + k) := by
  rw [countMass, countMass, Finset.sum_range_add, add_sub_cancel_left]

private lemma countMass_front (K : Type) [Field K] [NumberField K] (n h : ℕ) :
    (h : ℝ) * countAt K n ≤ countMass K (n + h) - countMass K n := by
  rw [countMass_diff]
  calc
    _ = ∑ _ ∈ Finset.range h, countAt K n := by simp
    _ ≤ _ := Finset.sum_le_sum fun k _ => countAt_mono K (Nat.le_add_right n k)

private lemma countMass_back (K : Type) [Field K] [NumberField K] {n h : ℕ} (hh : h ≤ n) :
    countMass K n - countMass K (n - h) ≤ (h : ℝ) * countAt K n := by
  have e := countMass_diff K (n - h) h
  rw [Nat.sub_add_cancel hh] at e
  rw [e]
  calc
    _ ≤ ∑ _ ∈ Finset.range h, countAt K n := Finset.sum_le_sum fun k hk =>
      countAt_mono K (by have := Finset.mem_range.mp hk; omega)
    _ = _ := by simp

private lemma qDirSum_diff_le {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    {n m : ℕ} (hnm : n ≤ m) :
    ‖qDirSum ξ m - qDirSum ξ n‖ ≤ countAt K m - countAt K n := by
  have h := idealBall_mono (K := K) hnm
  rw [qDirSum, qDirSum, ← Finset.sum_sdiff_eq_sub h]
  calc
    _ ≤ ∑ I ∈ idealBall K m \ idealBall K n, ‖ξ I‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ idealBall K m \ idealBall K n, (1 : ℝ) := Finset.sum_le_sum fun I _ => hξ I
    _ = _ := by rw [Finset.sum_sdiff_eq_sub h]; simp [countAt]

private lemma sumMass_variation {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1) (n h : ℕ) :
    ‖sumMass ξ (n + h) - sumMass ξ n - (h : ℂ) * qDirSum ξ n‖ ≤
      countMass K (n + h) - countMass K n - (h : ℝ) * countAt K n := by
  calc
    _ = ‖∑ k ∈ Finset.range h, (qDirSum ξ (n + k) - qDirSum ξ n)‖ := by
      simp [sumMass, Finset.sum_range_add, Finset.sum_sub_distrib]
    _ ≤ ∑ k ∈ Finset.range h, ‖qDirSum ξ (n + k) - qDirSum ξ n‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range h, (countAt K (n + k) - countAt K n) :=
      Finset.sum_le_sum fun k _ => qDirSum_diff_le hξ (Nat.le_add_right n k)
    _ = _ := by simp [countMass_diff, Finset.sum_sub_distrib]

private lemma desmooth_step {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ h : ℕ, 0 < (h : ℝ) ∧ h ≤ n ∧ (n : ℝ)^(1-δ/2) ≤ h ∧
      (h : ℝ) ≤ 2 * (n : ℝ)^(1-δ/2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : (1 : ℝ) ≤ (n : ℝ)^(1-δ/2) := Real.one_le_rpow hn' (by linarith)
  have hu : (n : ℝ)^(1-δ/2) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show 1-δ/2 ≤ 1 by linarith)
  have hc := Nat.le_ceil ((n : ℝ)^(1-δ/2))
  refine ⟨_, lt_of_lt_of_le zero_lt_one (hl.trans hc), Nat.ceil_le.mpr hu, hc, ?_⟩
  linarith only [hl, Nat.ceil_lt_add_one (zero_le_one.trans hl)]

private lemma desmooth_power {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    {n h : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R = (n : ℝ)^(1-δ/2))
    (hh : R ≤ (h : ℝ)) {m : ℕ} (hm : m ≤ 2*n) :
    (m : ℝ)^(2-δ) ≤ 4 * (h : ℝ) * R := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hr : 0 ≤ R := by rw [hR]; positivity
  have ht : (2 : ℝ)^(2-δ) ≤ 4 := by
    have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show 2-δ ≤ 2 by linarith)
    norm_num [Real.rpow_two] at ht
    exact ht
  calc
    _ ≤ (2 * (n : ℝ))^(2-δ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by linarith)
    _ = (2 : ℝ)^(2-δ) * (R * R) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn'.le, hR, ← Real.rpow_add hn',
        show 1-δ/2+(1-δ/2) = 2-δ by ring]
    _ ≤ 4 * ((h : ℝ) * R) := mul_le_mul ht (mul_le_mul_of_nonneg_right hh hr)
      (by positivity) (by norm_num)
    _ = _ := by ring

private lemma sumMass_error {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ D : ℝ} {b : ℂ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hD : 1 ≤ D) (herr : SmError ξ δ D b)
    {n h : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R = (n : ℝ)^(1-δ/2))
    (hh : R ≤ (h : ℝ)) {m : ℕ} (hm : m ≤ 2*n) :
    ‖sumMass ξ m - (m : ℂ)^2 * b‖ ≤ 4 * D * (h : ℝ) * R := by
  have hr : 0 ≤ R := by rw [hR]; positivity
  rcases eq_or_ne m 0 with rfl|hm'
  · simp only [sumMass, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_self, norm_zero]
    positivity
  have hmpos : 0 < (m : ℝ) := by positivity
  rw [sumMass, ← sm_partial, show (m : ℂ)^2 * b = m * (m * b) by ring, ← mul_sub,
    norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (m : ℝ) * (D * (m : ℝ)^(1-δ)) :=
      mul_le_mul_of_nonneg_left (herr m (by omega)) hmpos.le
    _ = D * (m : ℝ)^(2-δ) := by
      rw [show 2-δ = 1+(1-δ) by ring, Real.rpow_add hmpos, Real.rpow_one]
      ring
    _ ≤ D * (4 * (h : ℝ) * R) := mul_le_mul_of_nonneg_left
      (desmooth_power hδ hδ' hn hR hh hm) (by linarith)
    _ = _ := by ring

private lemma countMass_error {δ C r : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 1 ≤ C)
    (hmn : SmError (idealOne K) δ C ((r : ℂ)/2))
    {n h : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R = (n : ℝ)^(1-δ/2))
    (hh : R ≤ (h : ℝ)) {m : ℕ} (hm : m ≤ 2*n) :
    |countMass K m - (m : ℝ)^2 * r / 2| ≤ 4 * C * (h : ℝ) * R := by
  have e : sumMass (idealOne K) m = (countMass K m : ℂ) := by
    simp [sumMass, qDirSum_idealOne, countMass, countAt]
  have h := sumMass_error hδ hδ' hC hmn hn hR hh hm
  rw [e, show (countMass K m : ℂ) - (m : ℂ)^2 * ((r : ℂ)/2) =
    ((countMass K m - (m : ℝ)^2 * r / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- The two differences bound the sharp count as well as its average
variation over the interval to the right. -/
private lemma count_and_variation {δ C r : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 1 ≤ C)
    (hr : 0 ≤ r) (hmn : SmError (idealOne K) δ C ((r : ℂ)/2))
    {n h : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R = (n : ℝ)^(1-δ/2))
    (hp : 0 < (h : ℝ)) (hle : h ≤ n) (hl : R ≤ (h : ℝ)) (hu : (h : ℝ) ≤ 2*R) :
    |countAt K n - (n : ℝ)*r| ≤ (8*C+r)*R ∧
    countMass K (n+h) - countMass K n - (h : ℝ) * countAt K n ≤
      2*(8*C+r)*(h : ℝ)*R := by
  have e₀ := abs_le.mp (countMass_error hδ hδ' hC hmn hn hR hl
    (show n ≤ 2*n by omega))
  have e₁ := (abs_le.mp (countMass_error hδ hδ' hC hmn hn hR hl
    (show n+h ≤ 2*n by omega))).2
  have e₂ := (abs_le.mp (countMass_error hδ hδ' hC hmn hn hR hl
    (show n-h ≤ 2*n by omega))).2
  rw [Nat.cast_add] at e₁
  rw [Nat.cast_sub hle] at e₂
  have eqd : (h : ℝ)^2 * r / 2 ≤ r * (h : ℝ) * R := by
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (h : ℝ) * r by positivity)]
  have ef : countMass K (n+h) - countMass K n ≤
      (h : ℝ)*n*r + (8*C+r)*(h : ℝ)*R := by
    linarith only [e₀.1, e₁, eqd]
  have eb : (h : ℝ)*n*r - (8*C+r)*(h : ℝ)*R ≤ (h : ℝ)*countAt K n := by
    linarith only [e₀.1, e₂, eqd, countMass_back K hle]
  constructor
  · rw [abs_le]
    constructor
    · apply (mul_le_mul_iff_right₀ hp).mp
      linarith only [eb]
    · apply (mul_le_mul_iff_right₀ hp).mp
      linarith only [ef, countMass_front K n h]
  · linarith only [ef, eb]

private lemma desmooth_of_zero {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ D L : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hD : 1 ≤ D) (hL : 0 ≤ L)
    (hξ : ∀ I, ‖ξ I‖ ≤ 1) (herr : SmError ξ δ D 0)
    {n h : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R = (n : ℝ)^(1-δ/2))
    (hp : 0 < (h : ℝ)) (hle : h ≤ n) (hl : R ≤ (h : ℝ))
    (hv : countMass K (n+h) - countMass K n - (h : ℝ) * countAt K n ≤
      2*L*(h : ℝ)*R) :
    ‖qDirSum ξ n‖ ≤ ((8+2*L)*D)*R := by
  have hr : 0 ≤ R := by rw [hR]; positivity
  have e₀ := sumMass_error hδ hδ' hD herr hn hR hl (show n ≤ 2*n by omega)
  have e₁ := sumMass_error hδ hδ' hD herr hn hR hl (show n+h ≤ 2*n by omega)
  simp only [mul_zero, sub_zero] at e₀ e₁
  have e₂ := (sumMass_variation hξ n h).trans hv
  have e₃ := norm_sub_le (sumMass ξ (n+h) - sumMass ξ n)
    (sumMass ξ (n+h) - sumMass ξ n - (h : ℂ) * qDirSum ξ n)
  rw [sub_sub_cancel, norm_mul, Complex.norm_natCast] at e₃
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [e₀, e₁, e₂, e₃, norm_sub_le (sumMass ξ (n+h)) (sumMass ξ n),
    mul_le_mul_of_nonneg_left hD (show 0 ≤ L * (h : ℝ) * R by positivity)]

/-- Recover sharp counts and character sum bounds from the triangular averages.
The constant is independent of the character and of its error constant. -/
theorem desmooth (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] {δ C : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 1 ≤ C)
    (hmain : SmError (idealOne K) δ C ((dedekindZeta_residue K : ℂ)/2)) :
    ∃ E : ℝ, 1 ≤ E ∧
    (∀ N : ℕ, 1 ≤ N → |((idealBall K N).card:ℝ) - (N:ℝ) * dedekindZeta_residue K| ≤
      E * (N:ℝ)^(1-δ/2)) ∧
    ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) → ∀ D : ℝ, 1 ≤ D →
      SmError ξ δ D 0 → DirBound ξ (δ/2) (E*D) := by
  have hr := (dedekindZeta_residue_pos K).le
  have hL : 0 ≤ 8*C + dedekindZeta_residue K := by positivity
  refine ⟨8 + 2*(8*C + dedekindZeta_residue K), by linarith only [hL], ?_, ?_⟩
  · intro n hn
    obtain ⟨h, hp, hle, hl, hu⟩ := desmooth_step hδ hδ' hn
    exact (count_and_variation hδ hδ' hC hr hmain hn rfl hp hle hl hu).1.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity))
  · intro ξ hξ D hD herr n hn
    obtain ⟨h, hp, hle, hl, hu⟩ := desmooth_step hδ hδ' hn
    exact desmooth_of_zero hδ hδ' hD hL hξ herr hn rfl hp hle hl
      (count_and_variation hδ hδ' hC hr hmain hn rfl hp hle hl hu).2

end CMGoldNine
end
