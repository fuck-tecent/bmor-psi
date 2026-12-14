import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23RClass

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.NP
open CMGold.Minor
variable {K : Type} [Field K] [NumberField K]

def leftClass (J : Ideal (𝓞 K)) (g : Ideal (𝓞 K) → 𝓞 K)
    (W : Finset (Ideal (𝓞 K))) (m : 𝓞 K) : ℂ :=
  if m ∈ W.image g then (vm (idealDiv (spanI m) J) : ℂ) else 0

theorem leftClass_bound {J : Ideal (𝓞 K)} {g : Ideal (𝓞 K) → 𝓞 K}
    (hJ : J ≠ 0) {C X P : ℕ} (hC : 7 ≤ C) (hP : 1 ≤ P)
    (hL : 1 ≤ Real.log (X : ℝ)) (hlarge : (3 : ℝ) ^ deg K ≤ Real.log (X : ℝ))
    (W : Finset (Ideal (𝓞 K)))
    (hg : ∀ I ∈ W, spanI (g I) = I * J)
    (hW : ∀ I ∈ W, Real.log (Ideal.absNorm I : ℝ) ≤ Real.log (X : ℝ) ^ 2) :
    (∑ m ∈ cube K P, ‖leftClass J g W m‖ ^ 2) ≤
      (P : ℝ) ^ deg K * Real.log (X : ℝ) ^ C := by
  have hm (m : 𝓞 K) : ‖leftClass J g W m‖ ≤ Real.log (X : ℝ) ^ 2 := by
    unfold leftClass
    split_ifs with h
    · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h
      rw [hg I hI, idealDiv_mul_left hJ, Complex.norm_real, Real.norm_of_nonneg (vm_nonneg _)]
      exact (vm_le_log_absNorm I).trans (hW I hI)
    · rw [norm_zero]
      exact sq_nonneg _
  have hc : ((cube K P).card : ℝ) ≤ (3 : ℝ) ^ deg K * (P : ℝ) ^ deg K := by
    rw [card_cube, ← mul_pow, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show 2 * P + 1 ≤ 3 * P by omega)) _
  calc
    _ ≤ ∑ _m ∈ cube K P, (Real.log (X : ℝ) ^ 2) ^ 2 :=
      Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hm m) _
    _ ≤ (Real.log (X : ℝ) * (P : ℝ) ^ deg K) * (Real.log (X : ℝ) ^ 2) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (hc.trans (mul_le_mul_of_nonneg_right hlarge (by positivity))) (sq_nonneg _)
    _ = (P : ℝ) ^ deg K * Real.log (X : ℝ) ^ 5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (by positivity)

theorem expandClass {c : ℤ} {X U P Y : ℕ} {H : ℝ} (t : Fr K) (hX : 0 < X)
    {J : Ideal (𝓞 K)} {g : Ideal (𝓞 K) → 𝓞 K} (hJ : J ≠ 0)
    (W : Finset (Ideal (𝓞 K))) (G : Ideal (𝓞 K) → Finset (𝓞 K))
    (b : Ideal (𝓞 K) → ℂ)
    (hg : ∀ I ∈ W, spanI (g I) = I * J)
    (hG : ∀ I ∈ W, ∀ y : 𝓞 K, y ∈ G I ↔ g I * y ∈ box K c X)
    (hP : ∀ I ∈ W, g I ∈ cube K P)
    (hY : ∀ I ∈ W, ∀ y ∈ G I, y ∈ cube K Y ∧ (Y : ℝ) ^ deg K ≤ H * nrm y) :
    (∑ I ∈ W, (vm I : ℂ) * ∑ y ∈ (G I).filter (fun y => U < nrm y),
      b (spanI y) * (bump c X (g I * y) : ℂ) * wave t (g I * y)) =
    ∑ m ∈ cube K P, ∑ y ∈ cube K Y, leftClass J g W m * rightWeight b U Y H y *
      (bump c X (m * y) : ℂ) * wave t (m * y) := by
  have hsub : W.image g ⊆ cube K P := by
    intro m hm
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hm
    exact hP I hI
  have hinj : Set.InjOn g ↑W := by
    intro I hI I' hI' e
    exact mul_right_cancel₀ hJ (by rw [← hg I hI, ← hg I' hI', e])
  rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun I hI => ?_
    have hleft : leftClass J g W (g I) = (vm I : ℂ) := by
      rw [leftClass, ite_eq_left (Finset.mem_image_of_mem g hI), hg I hI, idealDiv_mul_left hJ]
    have hsubY : (G I).filter (fun y => U < nrm y) ⊆ cube K Y := by
      intro y hy
      exact (hY I hI y (Finset.mem_filter.mp hy).1).1
    rw [Finset.mul_sum, ← Finset.sum_subset hsubY]
    · refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨hyG, hyU⟩ := Finset.mem_filter.mp hy
      have hco : cofactor U Y H y := ⟨hyU, (hY I hI y hyG).2⟩
      rw [hleft, rightWeight, ite_eq_left hco]
      ring
    · intro y _ hy
      by_cases hyG : y ∈ G I
      · have hco : ¬ cofactor U Y H y := fun h => hy (Finset.mem_filter.mpr ⟨hyG, h.1⟩)
        simp [rightWeight, hco]
      · have hn : g I * y ∉ box K c X := mt (hG I hI y).mpr hyG
        simp [bump_eq_zero_of_notMem_box hX hn]
  · intro m _ hm
    simp [leftClass, hm]

theorem fit_dilate {A : ℝ} (hA : 1 ≤ A) {d : ℕ} (hd : 0 < d)
    {c : ℤ} (hc : geoConst K + 1 ≤ |(c : ℝ)|) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (R S : ℝ) (X : ℕ), 0 < R → 0 < S → R * S = X →
      ∀ (I J : Ideal (𝓞 K)) (m : 𝓞 K), J ∣ spanI (d : 𝓞 K) → spanI m = I * J →
        ht m ≤ A * (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) →
        (∀ y : 𝓞 K, (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) * ht y ≤ A * ht (m * y)) →
        R ^ deg K ≤ Ideal.absNorm I → (Ideal.absNorm I : ℝ) ≤ 2 * R ^ deg K →
        ht m ≤ H * R ∧ ∀ y : 𝓞 K, m * y ∈ box K c (d * X) →
          ht y ≤ H * S ∧ S ^ deg K ≤ 2 * nrm y := by
  let E := 1 + |(c : ℝ)| * ht (1 : 𝓞 K)
  let H := max (2 * A) (A * E * d)
  have h1 : 1 ≤ H := le_trans (by linarith : 1 ≤ 2 * A) (le_max_left _ _)
  refine ⟨H, h1, ?_⟩
  intro R S X hR _ hRS I J m hJ hm ha hh hlo hhi
  let r := (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrpow : r ^ deg K = (Ideal.absNorm I : ℝ) := by
    unfold r
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K).ne']
  have hlow : R ≤ r := le_of_pow_le_pow_left₀ (deg_pos K).ne' hr (hrpow.symm ▸ hlo)
  have hhigh : r ≤ 2 * R := by
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by positivity)
    rw [hrpow, mul_pow]
    exact hhi.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (deg_pos K).ne') (by positivity))
  constructor
  · calc
      _ ≤ A * r := ha
      _ ≤ A * (2 * R) := mul_le_mul_of_nonneg_left hhigh (zero_le_one.trans hA)
      _ = 2 * A * R := by ring
      _ ≤ H * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le
  intro y hy
  constructor
  · apply le_of_mul_le_mul_left _ hR
    calc
      R * ht y ≤ r * ht y := mul_le_mul_of_nonneg_right hlow (ht_nonneg _)

      _ ≤ A * ht (m * y) := hh y
      _ ≤ A * (E * (↑(d * X : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (ht_le_of_mem_box hy) (zero_le_one.trans hA)
      _ = A * E * d * X := by rw [Nat.cast_mul]; ring
      _ ≤ H * X := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = R * (H * S) := by rw [← hRS]; ring
  · have hn := (nrm_box_bounds hc hy).1
    have hj : (Ideal.absNorm J : ℝ) ≤ (d : ℝ) ^ deg K := by
      have hn0 : spanI (d : 𝓞 K) ≠ 0 := spanI_eq_zero.not.mpr (Nat.cast_ne_zero.mpr hd.ne')
      have h := absNorm_le_of_dvd hn0 hJ
      rw [absNorm_spanI,nrm_natCast] at h
      exact_mod_cast h
    have hnm : nrm m = Ideal.absNorm I * Ideal.absNorm J := by
      rw [← absNorm_spanI, hm, map_mul]
    rw [nrm_mul, hnm, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← hRS, mul_pow, mul_pow] at hn
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    apply le_of_mul_le_mul_left _ (pow_pos hR (deg K))
    apply le_of_mul_le_mul_left _ (pow_pos hd' (deg K))
    calc
      _ ≤ (Ideal.absNorm I : ℝ) * Ideal.absNorm J * nrm y := hn
      _ ≤ 2 * R ^ deg K * ((d : ℝ) ^ deg K) * nrm y := by gcongr
      _ = (d : ℝ) ^ deg K * (R ^ deg K * (2 * nrm y)) := by ring

theorem block_dilate {B C X U L d k : ℕ} {c : ℤ} {H : ℝ}
    {J : Ideal (𝓞 K)} {g : Ideal (𝓞 K) → 𝓞 K} (hJ : J ≠ 0) (hd : 0 < d) (hH : 1 ≤ H)
    (hC : 7 ≤ C) (hHC : (H + 1) ^ 2 ≤ (C : ℝ))
    (hL : 1 ≤ L) (hX : 0 < X) (hlog : 1 ≤ Real.log (X : ℝ))
    (hlarge : (3 : ℝ) ^ deg K ≤ Real.log (X : ℝ))
    (t : Fr K) (W : Finset (Ideal (𝓞 K)))
    (G : Ideal (𝓞 K) → Finset (𝓞 K)) (b : Ideal (𝓞 K) → ℂ)
    (hg : ∀ I ∈ W, spanI (g I) = I * J)
    (hG : ∀ I ∈ W, ∀ y : 𝓞 K, y ∈ G I ↔ g I * y ∈ box K c (d * X))
    (hW : ∀ I ∈ W, Real.log (Ideal.absNorm I : ℝ) ≤ Real.log (X : ℝ) ^ 2)
    {R S : ℝ} (hLR : (L : ℝ) ≤ R) (hLS : (L : ℝ) ≤ S) (hRS : R * S = X)

    (hfit : ∀ I ∈ W, ht (g I) ≤ H * R ∧ ∀ y : 𝓞 K, g I * y ∈ box K c (d * X) →
       ht y ≤ H * S ∧ S ^ deg K ≤ 2 * nrm y)
    (hright : ∀ Y : ℕ, 1 ≤ Y → Y ≤ C * X →
      (∑ y ∈ cube K Y, ‖rightWeight b U Y (factor K H) y‖ ^ 2) ≤
        (Y : ℝ) ^ deg K * Real.log (X : ℝ) ^ C)
    (hbil : ∀ P Y : ℕ, L ≤ P → L ≤ Y → P * Y ≤ C * X →
      ∀ a b : 𝓞 K → ℂ,
      (∑ m ∈ cube K P, ‖a m‖ ^ 2) ≤ (P : ℝ) ^ deg K * Real.log (X : ℝ) ^ C →
      (∑ y ∈ cube K Y, ‖b y‖ ^ 2) ≤ (Y : ℝ) ^ deg K * Real.log (X : ℝ) ^ C →
      (k:ℝ) * ‖∑ m ∈ cube K P, ∑ y ∈ cube K Y, a m * b y *
        (bump c (d * X) (m * y) : ℂ) * wave t (m * y)‖ ≤ skipBound K B X) :
    (k:ℝ) * ‖∑ I ∈ W, (vm I : ℂ) * ∑ y ∈ (G I).filter (fun y => U < nrm y),
      b (spanI y) * (bump c (d * X) (g I * y) : ℂ) * wave t (g I * y)‖ ≤ skipBound K B X := by
  obtain ⟨P, Y, hP, hY, hPY, hPr, hYs, hYmax⟩ := block_radii hL hH hLR hLS hRS
  have hPY' : P * Y ≤ C * X := by
    exact_mod_cast hPY.trans (mul_le_mul_of_nonneg_right hHC (Nat.cast_nonneg X))
  have hY' : Y ≤ C * X := (Nat.le_mul_of_pos_left Y (hL.trans hP)).trans hPY'
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hgen : ∀ I ∈ W, g I ∈ cube K P := by
    intro I hI
    exact mem_cube.mpr ((hfit I hI).1.trans hPr)
  have hco : ∀ I ∈ W, ∀ y ∈ G I, y ∈ cube K Y ∧ (Y : ℝ) ^ deg K ≤ factor K H * nrm y := by
    intro I hI y hy
    obtain ⟨hht, hn⟩ := (hfit I hI).2 y ((hG I hI y).mp hy)
    refine ⟨mem_cube.mpr (hht.trans hYs), ?_⟩
    calc
      _ ≤ ((H + 1) * S) ^ deg K := pow_le_pow_left₀ (Nat.cast_nonneg _) hYmax _
      _ = (H + 1) ^ deg K * S ^ deg K := mul_pow _ _ _
      _ ≤ (H + 1) ^ deg K * (2 * nrm y) :=
        mul_le_mul_of_nonneg_left hn (pow_nonneg (by linarith) _)
      _ = factor K H * nrm y := by unfold factor; ring

  rw [expandClass (U := U) t (Nat.mul_pos hd hX) hJ W G b hg hG hgen hco]
  exact hbil P Y hP hY hPY' _ _ (leftClass_bound hJ hC (hL.trans hP) hlog hlarge W hg hW)
    (hright Y (hL.trans hY) hY')

end CMGold.NP
end
