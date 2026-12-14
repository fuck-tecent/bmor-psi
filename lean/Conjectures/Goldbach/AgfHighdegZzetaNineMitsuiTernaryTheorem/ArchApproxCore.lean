import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ArchLipschitz

/- A finite character twist turns the unit transformation law into
periodicity. The inverse transformation is followed by the average over
the torsion subgroup. This average is a contraction in the uniform norm. -/
open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGoldNine

private theorem dir_period_from_basis {ι : Type} [Fintype ι] [DecidableEq ι] {G : (ι → ℝ) → ℂ}
    (h : ∀ i, Function.Periodic G (Pi.single i 1)) (n : ι → ℤ) :
    Function.Periodic G (fun i => (n i : ℝ)) := by
  have hp (S : Finset ι) : Function.Periodic G (∑ i ∈ S, n i • Pi.single i (1 : ℝ)) := by
    induction S using Finset.induction_on with
    | empty => simp [Function.Periodic]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact ((h i).zsmul (n i)).add_period ih
  have he : (∑ i, n i • Pi.single i (1 : ℝ)) = fun i => (n i : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  exact he ▸ hp Finset.univ

variable {K : Type} [Field K] [NumberField K] {d : 𝓞 K}

/-- Twist a scale invariant function on the product of complex places. -/
def archLift (χ : QChar d) (F : Arch K → ℂ) (s : DIdx K → ℝ) : ℂ :=
  circleE (charLin χ (fun i => s (Sum.inl i))) * F (archPoint s)

theorem archLift_norm (χ : QChar d) (F : Arch K → ℂ) (s : DIdx K → ℝ) :
    ‖archLift χ F s‖ = ‖F (archPoint s)‖ := by
  rw [archLift, norm_mul, norm_circleE, one_mul]

theorem archLift_periodic (hd : d ≠ 0) (χ : QChar d) (F : Arch K → ℂ)
    (hu : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ u : (𝓞 K)ˣ,
      qCharEval χ (u : 𝓞 K) * F (emb (u : 𝓞 K) * x) = F x)
    (s : DIdx K → ℝ) (n : DIdx K → ℤ) :
    archLift χ F (s + fun i => (n i : ℝ)) = archLift χ F s := by
  refine dir_period_from_basis ?_ n s
  intro i t
  rw [archLift, archLift, archPoint_add]
  cases i with
  | inl j =>
    have ht : (fun i => (t + (Pi.single (Sum.inl j) 1 : DIdx K → ℝ)) (Sum.inl i)) =
        (fun i => t (Sum.inl i)) + Pi.single j 1 := by
      funext k
      simp [Pi.single_apply]
    rw [ht, charLin_add, circleE_add, charLin_basis hd, archPoint_basis_unit, mul_assoc,
      mul_comm (archPoint t), hu (archPoint t) (archPoint_ne_zero t)]
  | inr v =>
    have ht : (fun i => (t + (Pi.single (Sum.inr v) 1 : DIdx K → ℝ)) (Sum.inl i)) =
        (fun i => t (Sum.inl i)) := by
      funext k
      simp
    rw [ht, archPoint_basis_phase, mul_one]

theorem archLift_lipschitz (χ : QChar d) (F : Arch K → ℂ) {B L : ℝ}
    (hb : ∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖F (archPoint s)‖ ≤ B)
    (hl : ∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
      ‖F (archPoint s) - F (archPoint t)‖ ≤ L * ‖s-t‖)
    (s t : DIdx K → ℝ) (hs : ‖s‖ ≤ 2) (ht : ‖t‖ ≤ 2) :
    ‖archLift χ F s - archLift χ F t‖ ≤
      (L + 2 * Real.pi * (NumberField.Units.rank K : ℝ) * B) * ‖s-t‖ := by
  let u (w : DIdx K → ℝ) := fun i : Fin (NumberField.Units.rank K) => w (Sum.inl i)
  have haxis : ‖u s - u t‖ ≤ ‖s-t‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (s-t) (Sum.inl i)
  let P (w : DIdx K → ℝ) := circleE (charLin χ (u w))
  have hP : ‖P s - P t‖ ≤ 2 * Real.pi * (NumberField.Units.rank K : ℝ) * ‖s-t‖ := by
    rw [mul_assoc]
    exact (dirE_lipschitz _ _).trans (mul_le_mul_of_nonneg_left
      ((charLin_lipschitz χ _ _).trans (mul_le_mul_of_nonneg_left haxis (Nat.cast_nonneg _)))
      Real.two_pi_pos.le)
  have he : archLift χ F s - archLift χ F t =
      P s * (F (archPoint s) - F (archPoint t)) + (P s - P t) * F (archPoint t) := by
    change P s * F (archPoint s) - P t * F (archPoint t) = _
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, show ‖P s‖ = 1 from norm_circleE _, one_mul]
  exact (add_le_add (hl s t hs ht) (mul_le_mul hP (hb t ht) (norm_nonneg _)
    (by positivity))).trans_eq (by ring)

variable [IsTotallyComplex K]

theorem archLift_approx (χ : QChar d) (F : Arch K → ℂ)
    (hs : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → F (r • x) = F x)
    (S : Finset (DIdx K → ℤ)) (c : (DIdx K → ℤ) → ℂ) {E : ℝ}
    (ha : ∀ s, ‖archLift χ F s - ∑ m ∈ S, c m * fourierWave m s‖ ≤ E)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) :
    ‖F x - ∑ m ∈ S, c m * mode χ m x‖ ≤ E := by
  have h := ha (archDir x)
  have he : archLift χ F (archDir x) = circleE (charLin χ (logCoord x)) * F x := by
    rw [archLift, archPoint_archDir hx, hs x hx _ (Real.exp_pos _)]
    rfl
  rw [he] at h
  let p := circleE (charLin χ (logCoord x))
  have hp : ‖p‖ = 1 := norm_circleE _
  have hterm : ∀ m, p * (c m * mode χ m x) = c m * fourierWave m (archDir x) := by
    intro m
    rw [mode, dirE_neg]
    change p * (c m * (fourierWave m (archDir x) * p⁻¹)) = _
    have hn : p ≠ 0 := dirE_ne_zero _
    field_simp
  rw [← one_mul ‖F x - _‖, ← hp, ← norm_mul, mul_sub, Finset.mul_sum]
  simp only [hterm]
  exact h

/-- Project a finite sum to compatible frequencies by summing over roots of unity. -/
theorem arch_project_sum [Fintype (torsion K)] (hd : d ≠ 0) (χ : QChar d)
    (S : Finset (DIdx K → ℤ)) (c : (DIdx K → ℤ) → ℂ)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) :
    (∑ ζ : torsion K, qCharEval χ (ζ.val : 𝓞 K) *
        ∑ m ∈ S, c m * mode χ m (emb (ζ.val : 𝓞 K) * x)) =
      (Fintype.card (torsion K) : ℂ) *
        ∑ m ∈ S, (if ModeCompat χ m then c m else 0) * mode χ m x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have ht : ∀ ζ : torsion K, qCharEval χ (ζ.val : 𝓞 K) *
        (c m * mode χ m (emb (ζ.val : 𝓞 K) * x)) =
      modeUnit χ m ζ.val * (c m * mode χ m x) := by
    intro ζ
    rw [mode_mul χ m (arch_emb_unit_ne_zero ζ.val) hx, modeUnit_apply]
    ring
  simp only [ht, ← Finset.sum_mul, sum_modeUnit_torsion hd]
  split_ifs <;> simp

theorem arch_project_approx (hd : d ≠ 0) (χ : QChar d) (F : Arch K → ℂ)
    (hu : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ u : (𝓞 K)ˣ,
      qCharEval χ (u : 𝓞 K) * F (emb (u : 𝓞 K) * x) = F x)
    (S : Finset (DIdx K → ℤ)) (c : (DIdx K → ℤ) → ℂ) {E : ℝ}
    (ha : ∀ x : Arch K, (∀ v, x v ≠ 0) → ‖F x - ∑ m ∈ S, c m * mode χ m x‖ ≤ E)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) :
    ‖F x - ∑ m ∈ S, (if ModeCompat χ m then c m else 0) * mode χ m x‖ ≤ E := by
  let : Fintype (torsion K) := Fintype.ofFinite _
  have hc : 0 < (Fintype.card (torsion K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let R (y : Arch K) := F y - ∑ m ∈ S, c m * mode χ m y
  have he : (Fintype.card (torsion K) : ℂ) *
      (F x - ∑ m ∈ S, (if ModeCompat χ m then c m else 0) * mode χ m x) =
        ∑ ζ : torsion K, qCharEval χ (ζ.val : 𝓞 K) * R (emb (ζ.val : 𝓞 K) * x) := by
    simp only [R, mul_sub, Finset.sum_sub_distrib, hu x hx, arch_project_sum hd χ S c x hx,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← Complex.norm_natCast, ← norm_mul, he]
  refine (norm_sum_le _ _).trans ?_
  rw [Complex.norm_natCast]
  calc
    _ ≤ ∑ _ : torsion K, E := by
      refine Finset.sum_le_sum fun ζ _ => ?_
      rw [norm_mul, norm_qCharEval_unit hd, one_mul]
      exact ha _ (arch_mul_ne_zero (arch_emb_unit_ne_zero ζ.val) hx)
    _ = _ := by simp

end CMGoldNine
end
