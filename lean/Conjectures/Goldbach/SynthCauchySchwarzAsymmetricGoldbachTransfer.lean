import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

private noncomputable def csPrimeTheta (u : ℕ) : ℝ := by
  letI := Classical.propDecidable
  exact ∑ p ∈ (Finset.Icc 2 u).filter Nat.Prime, Real.log (p : ℝ)

private theorem csThetaDiff (a b : ℕ) (hab : a ≤ b) : (letI := Classical.propDecidable;
    csPrimeTheta b - csPrimeTheta a =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ)) := by
  let _ := Classical.propDecidable
  let U := (Finset.Icc 2 a).filter Nat.Prime
  let V := (Finset.Ioc a b).filter Nat.Prime
  have hd : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro n hU hV
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hU).1).2
    have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hV).1).1
    exact (not_lt_of_ge hle) hlt
  have hu : (Finset.Icc 2 b).filter Nat.Prime = U ∪ V := by
    ext n
    simp only [U, V, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h2, hnb⟩, hp⟩
      by_cases hna : n ≤ a
      · exact Or.inl ⟨⟨h2, hna⟩, hp⟩
      · exact Or.inr ⟨⟨lt_of_not_ge hna, hnb⟩, hp⟩
    · rintro (⟨⟨h2, hna⟩, hp⟩ | ⟨⟨_, hnb⟩, hp⟩)
      · exact ⟨⟨h2, hna.trans hab⟩, hp⟩
      · exact ⟨⟨hp.two_le, hnb⟩, hp⟩
  change (∑ p ∈ (Finset.Icc 2 b).filter Nat.Prime, Real.log (p : ℝ)) -
    (∑ p ∈ U, Real.log (p : ℝ)) = ∑ p ∈ V, Real.log (p : ℝ)
  rw [hu, Finset.sum_union hd]
  abel

private theorem csReflectBound (X Y : ℕ) (A : Finset ℕ) (g : ℕ → ℝ)
    (hY : 2 ≤ Y) (hXY : 2 * Y < X)
    (hA : A ⊆ Finset.Ioc (X - 2 * Y) (X - Y)) :
    |∑ p ∈ A, Real.log (p : ℝ) * g (X - p)| ≤
      Real.log (X : ℝ) * Real.sqrt (Y : ℝ) *
        Real.sqrt (∑ m ∈ Finset.Ico Y (2 * Y), (g m) ^ 2) := by
  classical
  let I := Finset.Ico Y (2 * Y)
  have hin (p : ℕ) (hp : p ∈ A) : X - p ∈ I := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (hA hp)
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hinj : ∀ p ∈ A, ∀ q ∈ A, X - p = X - q → p = q := by
    intro p hp q hq he
    have hp' := (Finset.mem_Ioc.mp (hA hp)).2
    have hq' := (Finset.mem_Ioc.mp (hA hq)).2
    omega
  have hsub : A.image (fun p => X - p) ⊆ I := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact hin p hp
  have hpush : (∑ p ∈ A, |g (X - p)|) ≤ ∑ m ∈ I, |g m| := calc
    _ = ∑ m ∈ A.image (fun p => X - p), |g m| :=
      (Finset.sum_image (fun p hp q hq he => hinj p hp q hq he)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => abs_nonneg _)
  have hcard : I.card = Y := by
    change (Finset.Ico Y (2 * Y)).card = Y
    rw [Nat.card_Ico]
    omega
  have hcs : (∑ m ∈ I, |g m|) ≤ Real.sqrt (Y : ℝ) *
      Real.sqrt (∑ m ∈ I, (g m) ^ 2) := by
    simpa [hcard, sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt I (fun _ => (1 : ℝ)) (fun m => |g m|)
  have hlX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  calc
    _ ≤ ∑ p ∈ A, |Real.log (p : ℝ) * g (X - p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ A, Real.log (X : ℝ) * |g (X - p)| := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (hA hp)
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      have hpX : (p : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show p ≤ X by omega)
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg hp1)]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le hp1) hpX) (abs_nonneg _)
    _ = Real.log (X : ℝ) * (∑ p ∈ A, |g (X - p)|) := (Finset.mul_sum ..).symm
    _ ≤ Real.log (X : ℝ) * (Real.sqrt (Y : ℝ) * Real.sqrt (∑ m ∈ I, (g m) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hpush.trans hcs) hlX
    _ = _ := (mul_assoc _ _ _).symm

theorem Conjectures.Goldbach.SynthCauchySchwarzAsymmetricGoldbachTransfer : (letI := Classical.propDecidable;
∀ (X Y H : ℕ), 2 ≤ Y → 2 * Y < X → 1 ≤ H →
  let theta : ℕ → ℝ := fun u =>
    ∑ p ∈ (Finset.Icc 2 u).filter Nat.Prime, Real.log (p : ℝ);
  let W : ℝ :=
    ∑ p₁ ∈ (Finset.Ioc (X - 2 * Y) (X - Y)).filter Nat.Prime,
      ∑ p₂ ∈ (Finset.Ioc (X - p₁) (X - p₁ + H)).filter Nat.Prime,
        Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ);
  |W - (H : ℝ) * (theta (X - Y) - theta (X - 2 * Y))| ≤
    Real.log (X : ℝ) * Real.sqrt (Y : ℝ) *
      Real.sqrt (∑ m ∈ Finset.Ico Y (2 * Y),
        ((theta (m + H) - theta m) - (H : ℝ)) ^ 2)) := by
  intro X Y H hY hXY _
  have hsub : X - 2 * Y ≤ X - Y := by omega
  let _ := Classical.propDecidable
  let A := (Finset.Ioc (X - 2 * Y) (X - Y)).filter Nat.Prime
  let g : ℕ → ℝ := fun m => (csPrimeTheta (m + H) - csPrimeTheta m) - (H : ℝ)
  change |(∑ p ∈ A, ∑ q ∈ (Finset.Ioc (X - p) (X - p + H)).filter Nat.Prime,
    Real.log (p : ℝ) * Real.log (q : ℝ)) - (H : ℝ) *
      (csPrimeTheta (X - Y) - csPrimeTheta (X - 2 * Y))| ≤
    Real.log (X : ℝ) * Real.sqrt (Y : ℝ) *
      Real.sqrt (∑ m ∈ Finset.Ico Y (2 * Y), (g m) ^ 2)
  rw [csThetaDiff (X - 2 * Y) (X - Y) hsub]
  change |(∑ p ∈ A, ∑ q ∈ (Finset.Ioc (X - p) (X - p + H)).filter Nat.Prime,
    Real.log (p : ℝ) * Real.log (q : ℝ)) -
    (H : ℝ) * (∑ p ∈ A, Real.log (p : ℝ))| ≤ _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have heq : (∑ p ∈ A,
      ((∑ q ∈ (Finset.Ioc (X - p) (X - p + H)).filter Nat.Prime,
        Real.log (p : ℝ) * Real.log (q : ℝ)) - (H : ℝ) * Real.log (p : ℝ))) =
      ∑ p ∈ A, Real.log (p : ℝ) * g (X - p) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.mul_sum, ← csThetaDiff (X - p) (X - p + H) (Nat.le_add_right _ _)]
    dsimp only [g]
    ring
  rw [heq]
  exact csReflectBound X Y A g hY hXY (Finset.filter_subset _ _)
