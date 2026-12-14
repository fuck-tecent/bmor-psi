import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23MainDefs
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Count

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField CMGold CMGold.BoxGrid
open scoped Classical
noncomputable section
namespace N23Main

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

private def radial (c : ℤ) (X : ℕ) (h : Fr K) (I : Ideal (𝓞 K)) (z : Arch K) : ℂ :=
  boxWeight c X h (boxRadius X I • z)

private def bTerm (c : ℤ) (X : ℕ) (h : Fr K) (κ : ℝ) {d : 𝓞 K}
    (χ : QChar d) (x : 𝓞 K) : ℂ :=
  ((wt x : ℂ) * qCharEval χ x - if χ = 1 then (κ : ℂ) else 0) * boxKernel c X h x

private lemma fiber [Finite (𝓞 K)ˣ] {X : ℕ} (hX : 0 < X) (c : ℤ) (h : Fr K) (κ : ℝ)
    {d : 𝓞 K} (χ : QChar d) {g : Ideal (𝓞 K) → 𝓞 K} {I : Ideal (𝓞 K)}
    (hI : I ≠ 0) (hgen : I = spanI (g I)) :
    mainSum κ χ g (radial c X h I) I =
      ∑ x ∈ (box K c X).filter (fun x => spanI x = I), bTerm c X h κ χ x := by
  let _ := Fintype.ofFinite (𝓞 K)ˣ
  have hn : g I ≠ 0 := fun he => hI (hgen.trans (spanI_eq_zero.mpr he))
  let f (x : 𝓞 K) := if spanI x = I then bTerm c X h κ χ x else 0
  let e (u : (𝓞 K)ˣ) := g I * (u : 𝓞 K)
  have he : Function.Injective e := fun u v hh => Units.ext (mul_left_cancel₀ hn hh)
  have hs : Function.support f ⊆ Set.range e := by
    intro x hx
    have hy : spanI x = I := by
      by_contra hne
      exact hx (ite_eq_right hne)
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hgen.symm.trans hy.symm)
    exact ⟨u,hu⟩
  have hzero (x : 𝓞 K) (hx : x ∉ box K c X) : f x = 0 := by
    simp [f, bTerm, boxKernel, bump_eq_zero_of_notMem_box hX hx]
  have hsum : ∑' x, f x = ∑ x ∈ box K c X, f x := tsum_eq_sum hzero
  have hn' : 0 < (nrm (g I) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hn)
  have hr : boxRadius X I • direction (g I) = (X:ℝ)⁻¹ • emb (g I) := by
    have hnrm : Ideal.absNorm I = nrm (g I) := (congrArg Ideal.absNorm hgen).trans (absNorm_spanI _)
    have hrp := Real.rpow_pos_of_pos hn' (1 / (deg K : ℝ))
    rw [direction, boxRadius, hnrm, smul_smul, div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ hrp.ne', mul_one]
  rw [Finset.sum_filter, ← hsum, ← he.tsum_eq hs, mainSum, finsum_eq_sum_of_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ => ?_
  have heq : spanI (e u) = I :=
    (Ideal.span_singleton_eq_span_singleton.mpr (show Associated (g I) (e u) from ⟨u,rfl⟩)).symm.trans hgen.symm
  change _ = f (e u)
  rw [show f (e u) = bTerm c X h κ χ (e u) from ite_eq_left heq, bTerm, wt, heq]
  unfold e
  rw [radial, ← mul_smul_comm, hr, ← boxWeight_emb hX, emb_mul, mul_comm (emb (g I)), mul_smul_comm]

private lemma reindex [Finite (𝓞 K)ˣ] {X P D : ℕ} (hX : 0 < X) (hP : 1 ≤ P)
    {c : ℤ} (hc : geoConst K + 2 ≤ |(c:ℝ)|) (hD : |(c:ℝ)| + geoConst K ≤ D)
    (h : Fr K) (κ : ℝ) {d : 𝓞 K} (χ : QChar d) {g : Ideal (𝓞 K) → 𝓞 K} (hg : MainGen g) :
    boxCharError c X h κ χ =
    ∑ i ∈ Finset.range (D*P), ∑ I ∈ (shell K X P i).filter (fun I => I.IsPrincipal),
      mainSum κ χ g (radial c X h I) I := by
  let S := (shells K X P D).filter (fun I => I.IsPrincipal)
  have hm (x) (hx : x ∈ box K c X) : spanI x ∈ S :=
    Finset.mem_filter.mpr ⟨box_mem_shells hX hP hc hD hx, ⟨x, rfl⟩⟩
  calc
    _ = ∑ x ∈ box K c X, bTerm c X h κ χ x := by
      rw [boxCharError, uSum_eq_boxKernel]
      by_cases hχ : χ = 1
      · simp only [bTerm, hχ, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      · simp only [bTerm, ite_eq_right hχ, sub_zero]
    _ = ∑ I ∈ S, mainSum κ χ g (radial c X h I) I := by
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      refine Finset.sum_congr rfl fun I hI => ?_
      obtain ⟨hs,hpr⟩ := Finset.mem_filter.mp hI
      have hn := (mem_idealBall.mp (Finset.mem_sdiff.mp hs).1).1
      exact (fiber hX c h κ χ hn (hg I hn hpr)).symm
    _ = _ := by
      unfold S
      simp only [Finset.sum_filter]
      rw [shell_sum X P D]

private def radiusBound (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (c : ℤ) : ℝ :=
  ‖(archFw K).toContinuousLinearMap‖ + ‖(c : Arch K)‖

private lemma radial_lip {X P Q i : ℕ} (hX : 0 < X) {h : Fr K}
    (hh : near Q X h) (c : ℤ) {I : Ideal (𝓞 K)} (hI : I ∈ shell K X P i)
    (z : Arch K) :
    ‖radial c X h I z - shellF c X P i h z‖ ≤
      boxLip K * ((Q:ℝ) + 1) * (1 / (P:ℝ) * radiusBound K c) := by
  obtain ⟨_, hl, hu⟩ := shell_radius hX hI
  have hp : |boxRadius X I - edge P i| ≤ 1 / (P:ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hu]
  have hlip := boxLip_nonneg K
  by_cases hz : ‖z‖ ≤ radiusBound K c
  · refine (boxWeight_lipschitz hX hh c _ _).trans ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp hz (norm_nonneg _) (by positivity)) (by positivity)
  · have hn (s : ℝ) (hs : 1 ≤ s) : boxWeight c X h (s • z) = 0 := by
      by_contra he
      have hw := boxWeight_support he
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hs)] at hw
      exact hz ((le_mul_of_one_le_left (norm_nonneg _) hs).trans hw)
    rw [radial, shellF, hn _ ((edge_ge P i).trans hl), hn _ (edge_ge P i), sub_self, norm_zero]
    unfold radiusBound
    positivity

omit [IsTotallyComplex K] in
private lemma coefficient_bound {X P D i : ℕ} (hX : 0 < X) (hl : 1 ≤ Real.log X) (hP : 1 ≤ P)
    (κ : ℝ) {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) {I : Ideal (𝓞 K)}
    (hi : i < D*P) (hI : I ∈ shell K X P i) (z : 𝓞 K) :
    ‖(vm I : ℂ) * qCharEval χ z - if χ = 1 then (κ : ℂ) else 0‖ ≤ (Real.log ((D+1:ℝ)^deg K) + |κ| + deg K) * Real.log X := by
  have hD : (1:ℝ) ≤ (D+1:ℝ)^deg K :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have hn := Real.log_nonneg hD
  obtain ⟨hI0, hN⟩ := mem_idealBall.mp (Finset.mem_sdiff.mp hI).1
  have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0)
  have hb := Real.log_le_log (by positivity : 0 < (Ideal.absNorm I : ℝ))
    ((Nat.cast_le.mpr hN).trans (cut_le K hP X (Nat.succ_le_of_lt hi)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (X:ℝ)] at hb
  have hv := vm_nonneg I
  have hif : ‖if χ = 1 then (κ:ℂ) else 0‖ ≤ |κ| := by
    split
    · simp
    · simp
  refine (norm_sub_le _ _).trans (le_trans (add_le_add
    (show ‖(vm I : ℂ) * qCharEval χ z‖ ≤ vm I from ?_) hif) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    exact mul_le_of_le_one_right hv (norm_qCharEval_le_one hd _ _)
  · have hlog := le_mul_of_one_le_right (add_nonneg hn (abs_nonneg κ)) hl
    linarith only [hlog, (vm_le_log_absNorm I).trans hb]

private def boundC (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (c : ℤ)
    (κ : ℝ) (D : ℕ) : ℝ :=
  (Nat.card (𝓞 K)ˣ : ℝ) * (Real.log ((D+1:ℝ)^deg K) + |κ| + deg K) *
    boxLip K * radiusBound K c

private lemma boundC_nonneg (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (c : ℤ) (κ : ℝ) (D : ℕ) : 0 ≤ boundC K c κ D := by
  have hD : (1:ℝ) ≤ (D+1:ℝ)^deg K :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have hl := Real.log_nonneg hD
  have hb := boxLip_nonneg K
  unfold boundC radiusBound
  positivity

private lemma fiber_error [Finite (𝓞 K)ˣ] {X P Q D i : ℕ} (hX : 0 < X)
    (hl : 1 ≤ Real.log X) (hP : 1 ≤ P) {h : Fr K} (hh : near Q X h)
    (c : ℤ) (κ : ℝ) {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d)
    (g : Ideal (𝓞 K) → 𝓞 K) {I : Ideal (𝓞 K)} (hi : i < D*P)
    (hI : I ∈ shell K X P i) :
    ‖mainSum κ χ g (radial c X h I) I - mainSum κ χ g (shellF c X P i h) I‖ ≤
      boundC K c κ D * (((Q:ℝ)+1)*Real.log X/P) := by
  let _ := Fintype.ofFinite (𝓞 K)ˣ
  let B := Real.log ((D+1:ℝ)^deg K) + |κ| + deg K
  let A := B * Real.log X * (boxLip K * ((Q:ℝ) + 1) * (1 / (P:ℝ) * radiusBound K c))
  simp only [mainSum, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _u : (𝓞 K)ˣ, A) ?_ ?_)
  · refine Finset.sum_le_sum fun u _ => ?_
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (coefficient_bound hX hl hP κ hd χ hi hI (g I * (u : 𝓞 K)))
      (radial_lip hX hh c hI _) (norm_nonneg _) ((norm_nonneg _).trans
        (coefficient_bound hX hl hP κ hd χ hi hI (g I * (u : 𝓞 K))))
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, boundC, Nat.card_eq_fintype_card]
    unfold A B
    exact le_of_eq (by ring)

theorem kernel (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Finite (𝓞 K)ˣ]
    {c : ℤ} (hc : geoConst K + 2 ≤ |(c:ℝ)|) (κ : ℝ) (D : ℕ)
    (hD : |(c:ℝ)| + geoConst K ≤ D) : KernelEstimate K c κ D := by
  obtain ⟨G, hG, hg⟩ := CMGold.NP.card_idealBall_le K
  let S := (D+1:ℝ)^deg K
  have hS : 1 ≤ S := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have hB := boundC_nonneg K c κ D
  refine ⟨G * S * boundC K c κ D + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro X P Q hX hl hP h hh d hd χ g hgen
  have hl0 := zero_lt_one.trans_le hl
  let Z := ((Q:ℝ)+1)*Real.log X/P
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hcard : ((shells K X P D).card : ℝ) ≤ G * (S * (X:ℝ)^deg K) := by
    have h1 : shells K X P D ⊆ idealBall K (cut K X P (D*P)) := Finset.sdiff_subset
    exact (Nat.cast_le.mpr (Finset.card_le_card h1)).trans
      ((hg _).trans (mul_le_mul_of_nonneg_left (cut_le K hP X le_rfl) (by positivity)))
  rw [reindex hX hP hc hD h κ χ hgen, discretized, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ i ∈ Finset.range (D*P),
      ∑ _I ∈ shell K X P i, boundC K c κ D * Z) ?_ ?_)
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans (b :=
        ∑ _I ∈ (shell K X P i).filter (fun I => I.IsPrincipal), boundC K c κ D * Z) ?_ ?_)
    · exact Finset.sum_le_sum fun I hI =>
        fiber_error hX hl hP hh c κ hd χ g (Finset.mem_range.mp hi) (Finset.mem_filter.mp hI).1
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        mul_nonneg hB hZ
  · rw [← shell_sum X P D (fun _ : Ideal (𝓞 K) => boundC K c κ D * Z),
        Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg hB hZ)).trans ?_
    calc
      _ = G * S * boundC K c κ D * (X:ℝ)^deg K * Z := by ring
      _ ≤ (G * S * boundC K c κ D + 1) * (X:ℝ)^deg K * Z := by
        gcongr
        exact le_add_of_nonneg_right zero_le_one

end N23Main
end
