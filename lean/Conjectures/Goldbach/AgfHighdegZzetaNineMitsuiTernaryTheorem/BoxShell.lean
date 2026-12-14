import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.BoxOrbit
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Generators
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ArchApprox

/- Cut the norm into shells of uniform scaled radial thickness.
The sum of the total variations of the discrepancy on these shells
costs a single logarithm, independently of their thickness. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine.BoxGrid

variable {K : Type} [Field K] [NumberField K]

def edge (P i : ℕ) : ℝ := 1 + (i : ℝ) / P

def cut (K : Type) [Field K] [NumberField K] (X P i : ℕ) : ℕ :=
  ⌊(edge P i * X) ^ deg K⌋₊

def shell (K : Type) [Field K] [NumberField K] (X P i : ℕ) : Finset (Ideal (𝓞 K)) :=
  idealBall K (cut K X P (i+1)) \ idealBall K (cut K X P i)

def shells (K : Type) [Field K] [NumberField K] (X P D : ℕ) : Finset (Ideal (𝓞 K)) :=
  idealBall K (cut K X P (D*P)) \ idealBall K (cut K X P 0)

lemma edge_ge (P i : ℕ) : 1 ≤ edge P i := by
  unfold edge
  exact le_add_of_nonneg_right (by positivity)

lemma edge_pos (P i : ℕ) : 0 < edge P i := zero_lt_one.trans_le (edge_ge P i)

lemma edge_mono (P : ℕ) : Monotone (edge P) := by
  intro i j hij
  unfold edge
  gcongr

lemma edge_last {P : ℕ} (hP : 1 ≤ P) (D : ℕ) : edge P (D*P) = D + (1:ℝ) := by
  have hn : (P:ℝ) ≠ 0 := by positivity
  simp [edge, hn, add_comm]

lemma edge_le {P i D : ℕ} (hP : 1 ≤ P) (hi : i ≤ D*P) : edge P i ≤ D + (1:ℝ) := by
  rw [← edge_last hP D]
  exact edge_mono P hi

lemma cut_mono (K : Type) [Field K] [NumberField K] (X P : ℕ) : Monotone (cut K X P) := by
  intro i j hij
  apply Nat.floor_mono
  have he := edge_pos P i
  have hm := edge_mono P hij
  gcongr

lemma cut_ge (K : Type) [Field K] [NumberField K] {X : ℕ} (hX : 1 ≤ X) (P i : ℕ) :
    X ≤ cut K X P i := by
  apply Nat.le_floor
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ = (X:ℝ)^1 := (pow_one _).symm
    _ ≤ (X:ℝ) ^ deg K := pow_le_pow_right₀ hx (deg_pos K)
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (edge_ge P i)) _

lemma cut_le (K : Type) [Field K] [NumberField K] {P i D : ℕ} (hP : 1 ≤ P)
    (X : ℕ) (hi : i ≤ D*P) :
    (cut K X P i : ℝ) ≤ (D+1 : ℝ)^deg K * (X:ℝ)^deg K := by
  have he := edge_pos P i
  have hm := edge_le hP hi
  refine (Nat.floor_le (by positivity : 0 ≤ (edge P i * X) ^ deg K)).trans ?_
  rw [mul_pow]
  gcongr

lemma ball_mono {X Y : ℕ} (hle : X ≤ Y) : idealBall K X ⊆ idealBall K Y := by
  intro I hi
  obtain ⟨hI, h⟩ := mem_idealBall.mp hi
  exact mem_idealBall.mpr ⟨hI, h.trans hle⟩

lemma shell_sum {G : Type} [AddCommGroup G] (X P D : ℕ) (f : Ideal (𝓞 K) → G) :
    (∑ I ∈ shells K X P D, f I) =
      ∑ i ∈ Finset.range (D*P), ∑ I ∈ shell K X P i, f I := by
  rw [shells, Finset.sum_sdiff_eq_sub (ball_mono (cut_mono K X P (Nat.zero_le _)))]
  refine (Finset.sum_range_sub (fun i => ∑ I ∈ idealBall K (cut K X P i), f I) (D*P)).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_sdiff_eq_sub (ball_mono (cut_mono K X P (Nat.le_succ i)))).symm

lemma shell_radius {X P i : ℕ} (hX : 0 < X) {I : Ideal (𝓞 K)} (hI : I ∈ shell K X P i) :
    I ≠ 0 ∧ edge P i ≤ boxRadius X I ∧ boxRadius X I ≤ edge P i + 1 / (P:ℝ) := by
  obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hI
  obtain ⟨hn, hb⟩ := mem_idealBall.mp hu
  have hl' : cut K X P i < Ideal.absNorm I :=
    lt_of_not_ge fun h => hl (mem_idealBall.mpr ⟨hn, h⟩)
  have he := edge_pos P i
  have hs := edge_pos P (i+1)
  have hx : (0:ℝ) < X := by positivity
  have heq : edge P i + 1 / (P:ℝ) = edge P (i+1) := by
    simp [edge, add_div, add_assoc]
  rw [heq, boxRadius, one_div, le_div_iff₀ hx, div_le_iff₀ hx]
  refine ⟨hn, ?_, ?_⟩
  · have hlt : (edge P i * X) ^ deg K < (Ideal.absNorm I : ℝ) := Nat.lt_of_floor_lt hl'
    have h := Real.rpow_le_rpow (by positivity) hlt.le (by positivity : 0 ≤ (deg K : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (deg_pos K).ne'] at h
  · have hle : (Ideal.absNorm I : ℝ) ≤ (edge P (i+1) * X) ^ deg K :=
      (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
    have h := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (deg K : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (deg_pos K).ne'] at h

lemma box_mem_shells {X P D : ℕ} (hX : 0 < X) (hP : 1 ≤ P) {c : ℤ}
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (hD : |(c:ℝ)| + geoConst K ≤ D) {x : 𝓞 K}
    (hx : x ∈ box K c X) : spanI x ∈ shells K X P D := by
  have hx' : (0:ℝ) < X := by positivity
  have hel : (X:ℝ) ^ deg K < (nrm x : ℝ) := by
    refine lt_of_lt_of_le (pow_lt_pow_left₀ (by linarith : (X:ℝ) < 2 * X)
      hx'.le (deg_pos K).ne') (nrm_lower_of_le_emb (by positivity) fun v => ?_)
    exact (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ |(c:ℝ)| - geoConst K)
      hx'.le).trans (norm_emb_box_bounds hx v).1
  have hn : spanI x ≠ 0 := by
    rw [Ne, spanI_eq_zero, ← nrm_eq_zero]
    exact Nat.ne_of_gt (by exact_mod_cast (lt_trans (by positivity) hel : (0:ℝ) < nrm x))
  have he := edge_pos P (D*P)
  refine Finset.mem_sdiff.mpr ⟨mem_idealBall.mpr ⟨hn, ?_⟩, ?_⟩
  · rw [absNorm_spanI]
    apply Nat.le_floor
    refine nrm_upper_of_emb_le (by positivity) fun v => (norm_emb_box_bounds hx v).2.trans ?_
    rw [edge_last hP]
    exact mul_le_mul_of_nonneg_right (hD.trans (le_add_of_nonneg_right zero_le_one)) hx'.le
  · intro h
    have h' := (mem_idealBall.mp h).2
    rw [absNorm_spanI, cut, show edge P 0 = 1 by simp [edge], one_mul] at h'
    exact hel.not_ge ((Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity)))

variable [IsPrincipalIdealRing (𝓞 K)]

lemma cross_bound {X P D : ℕ} (hX : 0 < X) (hl : 1 ≤ Real.log X) (hP : 1 ≤ P)
    (κ : ℝ) {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) {I : Ideal (𝓞 K)}
    (hI : I ∈ shells K X P D) :
    ‖boxCross κ χ I‖ ≤ (Real.log ((D+1:ℝ)^deg K) + |κ| + deg K) * Real.log X := by
  have hD : (1:ℝ) ≤ (D+1:ℝ)^deg K :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have hn := Real.log_nonneg hD
  obtain ⟨hI0, hN⟩ := mem_idealBall.mp (Finset.mem_sdiff.mp hI).1
  have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0)
  have hb := Real.log_le_log (by positivity : 0 < (Ideal.absNorm I : ℝ))
    ((Nat.cast_le.mpr hN).trans (cut_le K hP X (le_refl (D*P))))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (X:ℝ)] at hb
  have hv := vm_nonneg I
  have hif : ‖if χ = 1 then (κ:ℂ) else 0‖ ≤ |κ| := by
    split
    · simp
    · simp
  refine (norm_sub_le _ _).trans (le_trans (add_le_add
    (show ‖(vm I : ℂ) * qCharEval χ (gen I)‖ ≤ vm I from ?_) hif) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    exact mul_le_of_le_one_right hv (norm_qCharEval_le_one hd _ _)
  · have hlog := le_mul_of_one_le_right (add_nonneg hn (abs_nonneg κ)) hl
    linarith only [hlog, (vm_le_log_absNorm I).trans hb]

theorem total_cross_bound (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    (κ : ℝ) (D : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ {X P : ℕ}, 0 < X → 1 ≤ Real.log X → 1 ≤ P →
      ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d,
      (∑ i ∈ Finset.range (D*P), ∑ I ∈ shell K X P i, ‖boxCross κ χ I‖) ≤
        C * (X:ℝ)^deg K * Real.log X := by
  obtain ⟨G, hG, hg⟩ := card_idealBall_le K
  let S := (D+1:ℝ)^deg K
  let B := Real.log S + |κ| + (deg K : ℝ)
  have hS : 1 ≤ S := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have hB : 0 ≤ B := add_nonneg
    (add_nonneg (Real.log_nonneg hS) (abs_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨G * S * B + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro X P hX hl hP d hd χ
  have hcard : ((shells K X P D).card : ℝ) ≤ G * (S * (X:ℝ)^deg K) := by
    have h1 : shells K X P D ⊆ idealBall K (cut K X P (D*P)) := Finset.sdiff_subset
    exact (Nat.cast_le.mpr (Finset.card_le_card h1)).trans
      ((hg _).trans (mul_le_mul_of_nonneg_left (cut_le K hP X le_rfl) (by positivity)))
  rw [← shell_sum X P D (fun I => ‖boxCross κ χ I‖)]
  calc
    _ ≤ ∑ _I ∈ shells K X P D, B * Real.log X :=
      Finset.sum_le_sum fun _ hI => cross_bound hX hl hP κ hd χ hI
    _ = ((shells K X P D).card : ℝ) * (B * Real.log X) := by simp
    _ ≤ G * (S * (X:ℝ)^deg K) * (B * Real.log X) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = G * S * B * (X:ℝ)^deg K * Real.log X := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

variable [IsTotallyComplex K]

/-- One angular polynomial per shell. Its degree is the square of the
radial subdivision parameter, so both errors have the same size. -/
theorem shell_approx (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (c : ℤ) (D : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {X P Q : ℕ}, 0 < X → 1 ≤ P → ∀ {h : Fr K}, near Q X h →
      ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d, ∀ i : ℕ, i < D*P →
      ∃ a : (DIdx K → ℤ) → ℂ, (∀ m, ‖a m‖ ≤ A) ∧ (∀ m, ¬ModeCompat χ m → a m = 0) ∧
        ∀ I ∈ shell K X P i,
          ‖boxProfile c X h χ (boxRadius X I) (emb (gen I)) -
            ∑ m ∈ freqBox (DIdx K) (P^2), a m * mode χ m (emb (gen I))‖ ≤
          A * (Q+1:ℝ) / P := by
  obtain ⟨C, hC, hc⟩ := boxProfile_uniform K c
    (le_add_of_nonneg_left (Nat.cast_nonneg D) : 1 ≤ (D:ℝ) + 1)
  obtain ⟨B, hB, hb⟩ := exists_mode_approx K
  have ha : C ≤ C + 2 * B * C := le_add_of_nonneg_right (by positivity)
  refine ⟨C + 2 * B * C, hC.trans ha, ?_⟩
  intro X P Q hX hP h hh d hd χ i hi
  obtain ⟨hs, ht, hr⟩ := hc hX hh hd χ (edge P i) (edge_ge P i) (edge_le hP hi.le)
  obtain ⟨a, hac, ham, haf⟩ := hb hd χ (boxProfile c X h χ (edge P i))
    C (C * (Q+1:ℝ)) (by positivity) (by positivity) hs
    (fun z _ _ hu => boxProfile_smul _ _ _ _ _ z hu)
    (fun z _ u => boxProfile_unit _ _ _ _ _ z u) ht (P^2) (by exact Nat.one_le_pow _ _ hP)
  refine ⟨a, fun m => (hac m).trans ha, ham, ?_⟩
  intro I hI
  obtain ⟨hne, hl, hu⟩ := shell_radius hX hI
  have hp : |boxRadius X I - edge P i| ≤ 1 / (P:ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hu]
  have hf := haf (emb (gen I)) (emb_ne_zero (gen_ne_zero hne))
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg P)] at hf
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (boxProfile c X h χ (edge P i) (emb (gen I))) _).trans ?_
  refine (add_le_add ((hr I hne _ ((edge_ge P i).trans hl)).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))) hf).trans ?_
  have hq : C ≤ C * (Q+1:ℝ) := le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_left (Nat.cast_nonneg Q))
  calc
    _ ≤ C * (Q+1:ℝ) * (1 / P) + B * (C * (Q+1:ℝ) + C * (Q+1:ℝ)) / P := by gcongr
    _ = _ := by ring

private lemma poly_bound {ι μ : Type} (T : Finset ι) (U : Finset μ) (g f : ι → ℂ)
    (a : μ → ℂ) (w : μ → ι → ℂ) {E H : ℝ}
    (hf : ∀ I ∈ T, ‖f I - ∑ m ∈ U, a m * w m I‖ ≤ E)
    (hw : ∀ m ∈ U, ‖a m * ∑ I ∈ T, g I * w m I‖ ≤ H) :
    ‖∑ I ∈ T, g I * f I‖ ≤ (∑ I ∈ T, ‖g I‖) * E + (U.card : ℝ) * H := by
  refine (norm_le_norm_sub_add _ (∑ I ∈ T, g I * ∑ m ∈ U, a m * w m I)).trans ?_
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply norm_sum_le_of_le
    intro I hI
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hf I hI) (norm_nonneg _)
  · have he : (∑ I ∈ T, g I * ∑ m ∈ U, a m * w m I) =
        ∑ m ∈ U, a m * ∑ I ∈ T, g I * w m I := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he]
    exact (norm_sum_le_of_le U (n := fun _ => H) hw).trans (by simp)

private lemma freq_le {ι : Type} [Fintype ι] {M : ℕ} {m : ι → ℤ} (hm : m ∈ freqBox ι M) :
    ‖fun i => (m i : ℝ)‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have h : |m i| ≤ (M:ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm i))
  exact_mod_cast h

omit [IsTotallyComplex K] in
private lemma mode_shell {X P D B k : ℕ} (hX : 2 ≤ X) (hl : 1 ≤ Real.log X) (hP : 1 ≤ P)
    {C : ℝ} (hC : 0 < C) (κ : ℝ) {d : 𝓞 K} (hn : nrm d ≤ P) (χ : QChar d)
    {m : DIdx K → ℤ} (hm : m ∈ freqBox (DIdx K) (P^2))
    (he : ∀ N : ℕ, 2 ≤ N → ‖∑ I ∈ idealBall K N, boxCross κ χ I * mode χ m (emb (gen I))‖ ≤
      C * ((nrm d : ℝ) + ‖fun i => (m i : ℝ)‖ + 2) ^ k * N / Real.log N ^ B)
    {i : ℕ} (hi : i < D*P) :
    ‖∑ I ∈ shell K X P i, boxCross κ χ I * mode χ m (emb (gen I))‖ ≤
      2 * (C * (4 * (P:ℝ)^2)^k * ((D+1:ℝ)^deg K * (X:ℝ)^deg K) / Real.log X ^ B) := by
  have hc : (nrm d : ℝ) + ‖fun i => (m i : ℝ)‖ + 2 ≤ 4 * (P:ℝ)^2 := by
    have h₁ : (nrm d : ℝ) ≤ P := by exact_mod_cast hn
    have h₂ := freq_le hm
    rw [Nat.cast_pow] at h₂
    have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
    nlinarith only [h₁, h₂, hp, sq_nonneg ((P:ℝ)-1)]
  have hend (j : ℕ) (hj : j ≤ D*P) :
      ‖∑ I ∈ idealBall K (cut K X P j), boxCross κ χ I * mode χ m (emb (gen I))‖ ≤
      C * (4 * (P:ℝ)^2)^k * ((D+1:ℝ)^deg K * (X:ℝ)^deg K) / Real.log X ^ B := by
    have hge := cut_ge K (show 1 ≤ X by omega) P j
    have hu := cut_le K hP X hj
    have hlo := Real.log_le_log (by positivity : 0 < (X:ℝ)) (Nat.cast_le.mpr hge)
    refine (he _ (hX.trans hge)).trans ?_
    exact div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) hC.le)
        hu (by positivity) (by positivity)) (by positivity)
      (pow_le_pow_left₀ (by positivity) hlo _)
  rw [shell, Finset.sum_sdiff_eq_sub (ball_mono (cut_mono K X P (Nat.le_succ i))), two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hend _ hi) (hend _ hi.le))

private lemma combine {Y L Z P A G D C R : ℝ} (t k B : ℕ)
    (hY : 0 ≤ Y) (hL : 0 ≤ L) (hZ : 0 ≤ Z) (hP : 1 ≤ P)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    G * Y * L * (A * Z / P) +
      D * P * ((2*P^2+1)^t * (A * (2 * (C * (4 * P^2)^k * (R * Y) / L^B)))) ≤
    max (G*A) (D*3^t*A*2*C*4^k*R) * Y * (Z * L / P + P^(1 + 2*t + 2*k) / L^B) := by
  have h : 2 * P^2 + 1 ≤ 3 * P^2 := by nlinarith only [hP, sq_nonneg (P-1)]
  calc
    _ ≤ G * Y * L * (A * Z / P) +
        D * P * ((3*P^2)^t * (A * (2 * (C * (4 * P^2)^k * (R * Y) / L^B)))) := by
      gcongr
    _ = G * A * Y * (Z * L / P) +
        D*3^t*A*2*C*4^k*R * Y * (P^(1 + 2*t + 2*k) / L^B) := by
      rw [mul_pow 3, mul_pow 4, pow_add, pow_add, pow_mul, pow_mul]
      ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hY)
          (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hY)
          (by positivity))

/-- Transfer the estimates for angular modes to character sums in translated
boxes. The exponent of the polynomial cost does not depend on the saving. -/
theorem character_bound {κ : ℝ} (hm : ModeEstimate K κ) {c : ℤ}
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) :
    ∃ T : ℕ, ∀ B : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ {X P Q : ℕ}, 2 ≤ X → 1 ≤ Real.log X → 1 ≤ P → ∀ {h : Fr K}, near Q X h →
      ∀ {d : 𝓞 K}, d ≠ 0 → nrm d ≤ P → ∀ χ : QChar d, ‖boxCharError c X h κ χ‖ ≤
        C * (X:ℝ)^deg K *
          ((Q+1:ℝ) * Real.log X / P + (P:ℝ)^T / Real.log X ^ B) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (|(c:ℝ)| + geoConst K)
  obtain ⟨A, hA, ha⟩ := shell_approx K c D
  obtain ⟨G, hG, hg⟩ := total_cross_bound K κ D
  obtain ⟨k, hk⟩ := hm
  let t := Fintype.card (DIdx K)
  refine ⟨1 + 2*t + 2*k, ?_⟩
  intro B
  obtain ⟨C, hC, he⟩ := hk B
  let R := (D+1:ℝ)^deg K
  refine ⟨max (G*A) ((D:ℝ)*3^t*A*2*C*4^k*R),
    (one_le_mul_of_one_le_of_one_le hG hA).trans (le_max_left _ _), ?_⟩
  intro X P Q hX hl hP h hh d hd hn χ
  have hX' : 0 < X := by omega
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  let E := A * (Q+1:ℝ) / P
  let H := 2 * (C * (4 * (P:ℝ)^2)^k * (R * (X:ℝ)^deg K) / Real.log X ^ B)
  let U := freqBox (DIdx K) (P^2)
  have hR : 0 ≤ R := by unfold R; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  rw [boxCharError_ideal_sum hX' h κ χ
      (fun _ hx => box_mem_shells hX' hP hc hD.le hx)
      (fun _ hI => (mem_idealBall.mp (Finset.mem_sdiff.mp hI).1).1), shell_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (D*P),
        ((∑ I ∈ shell K X P i, ‖boxCross κ χ I‖) * E + (U.card:ℝ) * (A * H)) := by
      apply norm_sum_le_of_le
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨a, ha₁, ha₂, haf⟩ := ha hX' hP hh hd χ i hi'
      refine poly_bound _ U (boxCross κ χ)
        (fun I => boxProfile c X h χ (boxRadius X I) (emb (gen I))) a
        (fun m I => mode χ m (emb (gen I))) haf ?_
      intro m hmem
      by_cases hmc : ModeCompat χ m
      · rw [norm_mul]
        exact mul_le_mul (ha₁ _) (mode_shell hX hl hP hC κ hn χ hmem (he hd χ m hmc) hi')
          (norm_nonneg _) (by positivity)
      · rw [ha₂ m hmc, zero_mul, norm_zero]
        positivity
    _ = (∑ i ∈ Finset.range (D*P), ∑ I ∈ shell K X P i, ‖boxCross κ χ I‖) * E +
        (D:ℝ) * P * ((2 * (P:ℝ)^2 + 1)^t * (A * H)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      simp only [U, card_freqBox, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, t]
    _ ≤ G * (X:ℝ)^deg K * Real.log X * E +
        (D:ℝ) * P * ((2 * (P:ℝ)^2 + 1)^t * (A * H)) :=
      by exact add_le_add_left (mul_le_mul_of_nonneg_right (hg hX' hl hP hd χ) hE) _
    _ ≤ _ := combine t k B (by positivity) (by positivity) (by positivity) hp
      (by positivity) (by positivity) hC.le hR

end CMGoldNine.BoxGrid
end
