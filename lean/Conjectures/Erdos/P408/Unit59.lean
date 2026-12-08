import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit14
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit24
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit50
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit57
import Conjectures.Erdos.P408.Unit58

section
namespace Erdos408.TwoSided
open Filter MeasureTheory
namespace Separation
private theorem cpow_div_mul_mul {x: ℝ} (hx: 0 < x) {DA DB w: ℕ} (hA: 0 < DA) (hB: 0 < DB)
    (hw : 0 < w) (s : ℂ) :
    ((((w : ℝ) / (x * ((DA * DB : ℕ) : ℝ)) : ℝ)) : ℂ) ^ s =
      (x : ℂ) ^ (-s) * (DA : ℂ) ^ (-s) * (DB : ℂ) ^ (-s) * (w : ℂ) ^ s := by
  have hA' : (0 : ℝ) < DA := by exact_mod_cast hA
  have hB' : (0 : ℝ) < DB := by exact_mod_cast hB
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hz : (0 : ℝ) < (w : ℝ) / (x * ((DA * DB : ℕ) : ℝ)) := by push_cast; positivity
  rw [← Complex.ofReal_natCast DA, ← Complex.ofReal_natCast DB, ← Complex.ofReal_natCast w,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hz.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hA'.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hB'.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hw'.ne'),
    ← Complex.ofReal_log hz.le, ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hA'.le,
    ← Complex.ofReal_log hB'.le, ← Complex.ofReal_log hw'.le, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  rw [Real.log_div hw'.ne' (by positivity), Real.log_mul hx.ne' (by positivity),
    Real.log_mul hA'.ne' hB'.ne']
  push_cast
  ring
end Separation
theorem eventually_strippedComparison_eq (q q₀ c₀ C₀ vlo vhi κ: ℝ) (hκ: 1 < κ) (m₀: ℕ)
    {n : ℕ} {ψ₁ : Fin n → ℝ → ℂ} {y : Fin n → ℝ} (hψ₁ : ∀ m z, ψ₁ m z ≠ 0 → 1 ≤ z ∧ z ≤ 2)
    (hy : ∀ m, (4 * κ)⁻¹ ≤ y m ∧ y m ≤ 2 * κ * Real.exp 2)
    (hsum : ∀ z : ℝ, κ⁻¹ ≤ z → z ≤ κ * Real.exp 2 → ∑ m, ψ₁ m (z / y m) = ((z⁻¹ : ℝ) : ℂ)) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ {r d : ℕ} (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ)
          (G : ℕ → ℝ) (Ψ : ℝ → ℝ),
        ∀ (J : ℕ) (A B : ι → Finset (Fin J)) (φ φ' ψ ψ' : ℕ → ℂ) (U U' : ℝ),
          ComparisonPattern m₀ big A B φ φ' ψ ψ' U U' →
        ∀ α : ℝ → ℂ, Integrable α → (∀ z, Ψ z ≠ 0 → κ⁻¹ ≤ z ∧ z ≤ κ) →
          (∀ z : ℝ, 0 < z →
            (Ψ z : ℂ) = ∫ ξ, α ξ * (z : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) →
          strippedComparison x q₀ P A B φ φ' ψ ψ' (centeredCore x q a u v Bc) G Ψ =
            ∫ ξ, α ξ * ((x : ℂ) ^ (-(((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) *
              ∑ m, (y m : ℂ) * ((((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
                comparisonBilinear x q q₀ a u v Bc P A B φ φ' ψ ψ' G (ψ₁ m)
                  (y m * (x * U * U')) (2 * Real.pi * ξ))) := by
  have hκ0 : 0 < κ := by linarith
  filter_upwards [eventually_gt_atTop 0,
    Separation.eventually_mul_slotProduct_le c₀ C₀ vlo vhi κ hκ0 m₀] with x hx hU10
  intro ι _ _ P big hadm r d a u v Bc G Ψ J A B φ φ' ψ ψ' U U' hpat α hα hΨ hrep
  have hψ0 : ∀ m, ψ₁ m 0 = 0 := fun m => by
    by_contra h
    linarith [(hψ₁ m 0 h).1]
  have hy0 : ∀ m, 0 < y m := fun m => lt_of_lt_of_le (by positivity) (hy m).1
  have hDAB := slotProduct_union (fun g => (hpat.1 g).1)
  have hDle : ∀ l ∈ auxLabels P (fun g => A g ∪ B g),
      κ * slotProduct (fun g => A g ∪ B g) l ≤ x := fun l hl =>
    hU10 P big hadm J (fun g => A g ∪ B g) (fun g => (hpat.1 g).2)
      (fun g hg => by rw [(hpat.2.1 g hg).1, (hpat.2.1 g hg).2, Finset.empty_union]) l hl
  obtain ⟨z, hz⟩ : ∃ z : (ι → Fin J → ℕ) → ℕ → ℝ,
      z = fun l (w : ℕ) => (w : ℝ) / (x * slotProduct (fun g => A g ∪ B g) l) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : (ι → Fin J → ℕ) → ℕ → ℂ, R = fun l w =>
      ((∏ g, ∏ i ∈ A g ∪ B g, (harmonicMass (P g) * l g i)⁻¹ : ℝ) : ℂ) *
        φ (slotProduct A l) * φ' (slotProduct B l) * (centeredCore x q a u v Bc w : ℂ) *
        markedListWeight P q₀ (unsharedSlots fun g => A g ∪ B g)
          (fun p => ψ' (slotProduct B fun g i => p g i.castSucc)) w *
        ((G (w + slotProduct (fun g => A g ∪ B g) l) : ℂ) *
          markedListWeight P q₀ (unsharedSlots fun g => A g ∪ B g)
            (fun p => ψ (slotProduct A fun g i => p g i.castSucc))
            (w + slotProduct (fun g => A g ∪ B g) l)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Fin n → (ι → Fin J → ℕ) → ℕ → ℂ, K = fun m l (w : ℕ) =>
      (y m : ℂ) * ((((y m * (x * U * U')) : ℝ) : ℂ))⁻¹ * ψ₁ m (w / (y m * (x * U * U'))) *
        R l w := ⟨_, rfl⟩
  have hK0 : ∀ m l, K m l 0 = 0 := fun m l => by simp [hK, hψ0]
  have hexp : ∀ ξ : ℝ,
      α ξ * ((x : ℂ) ^ (-(((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) *
        ∑ m, (y m : ℂ) * ((((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
          comparisonBilinear x q q₀ a u v Bc P A B φ φ' ψ ψ' G (ψ₁ m)
            (y m * (x * U * U')) (2 * Real.pi * ξ))) =
      ∑ m, ∑ l ∈ auxLabels P (fun g => A g ∪ B g),
        ∑ w ∈ Finset.Icc ⌈y m * (x * U * U')⌉₊ ⌊2 * (y m * (x * U * U'))⌋₊,
          K m l w * (α ξ * ((z l w : ℝ) : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) := by
    intro ξ
    simp only [comparisonBilinear, endpointCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l hl =>
      Finset.sum_congr rfl fun w _ => ?_
    rcases Nat.eq_zero_or_pos w with hw | hw
    · subst hw
      rw [hK0]
      simp [hψ0]
    · rw [hz, hK, hR]
      dsimp only
      rw [hDAB l, Separation.cpow_div_mul_mul hx (slotProduct_pos hadm hl A)
        (slotProduct_pos hadm hl B) hw]
      ring
  have hzpos : ∀ l ∈ auxLabels P (fun g => A g ∪ B g), ∀ w : ℕ, 0 < w → 0 < z l w := by
    intro l hl w hw
    rw [hz]
    have := slotProduct_pos hadm hl (fun g => A g ∪ B g)
    positivity
  have hint : ∀ m, ∀ l ∈ auxLabels P (fun g => A g ∪ B g), ∀ w : ℕ,
      Integrable fun ξ : ℝ => K m l w *
        (α ξ * ((z l w : ℝ) : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) := by
    intro m l hl w
    rcases Nat.eq_zero_or_pos w with hw | hw
    · subst hw
      simp only [hK0, zero_mul]
      exact integrable_zero _ _ _
    · exact (integrable_mul_cpow hα (hzpos l hl w hw)).const_mul _
  have heval : ∫ ξ, (∑ m, ∑ l ∈ auxLabels P (fun g => A g ∪ B g),
        ∑ w ∈ Finset.Icc ⌈y m * (x * U * U')⌉₊ ⌊2 * (y m * (x * U * U'))⌋₊,
          K m l w * (α ξ * ((z l w : ℝ) : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))) =
      ∑ m, ∑ l ∈ auxLabels P (fun g => A g ∪ B g),
        ∑ w ∈ Finset.Icc ⌈y m * (x * U * U')⌉₊ ⌊2 * (y m * (x * U * U'))⌋₊,
          K m l w * (Ψ (z l w) : ℂ) := by
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun l hl =>
      integrable_finsetSum _ fun w _ => hint m l hl w]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun l hl => integrable_finsetSum _ fun w _ => hint m l hl w]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [integral_finsetSum _ fun w _ => hint m l hl w]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_const_mul]
    rcases Nat.eq_zero_or_pos w with hw | hw
    · subst hw
      simp [hK0]
    · rw [hrep _ (hzpos l hl w hw)]
  have hrange : ∀ m, ∀ l ∈ auxLabels P (fun g => A g ∪ B g),
      ∑ w ∈ Finset.Icc ⌈y m * (x * U * U')⌉₊ ⌊2 * (y m * (x * U * U'))⌋₊,
          K m l w * (Ψ (z l w) : ℂ) =
        ∑ w ∈ Finset.Icc 1 ⌊x ^ 2⌋₊, K m l w * (Ψ (z l w) : ℂ) := by
    intro m l hl
    have hsupp : ∀ w : ℕ, K m l w * (Ψ (z l w) : ℂ) ≠ 0 →
        w ∈ Finset.Icc ⌈y m * (x * U * U')⌉₊ ⌊2 * (y m * (x * U * U'))⌋₊ ∧
          w ∈ Finset.Icc 1 ⌊x ^ 2⌋₊ := by
      intro w hw
      have hψ : ψ₁ m (w / (y m * (x * U * U'))) ≠ 0 := by
        intro h
        apply hw
        rw [hK]
        simp [h]
      have hΨw : Ψ (z l w) ≠ 0 := by
        intro h
        apply hw
        simp [h]
      obtain ⟨h1, h2⟩ := hψ₁ m _ hψ
      have hY : 0 < y m * (x * U * U') := by
        by_contra hY
        have : (w : ℝ) / (y m * (x * U * U')) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hY)
        linarith
      rw [le_div_iff₀ hY, one_mul] at h1
      rw [div_le_iff₀ hY] at h2
      have hD' : (0 : ℝ) < slotProduct (fun g => A g ∪ B g) l := by
        exact_mod_cast slotProduct_pos hadm hl (fun g => A g ∪ B g)
      have hzκ := (hΨ _ hΨw).2
      rw [hz] at hzκ
      dsimp only at hzκ
      rw [div_le_iff₀ (by positivity)] at hzκ
      have hκD := hDle l hl
      have hκD' : κ * (slotProduct (fun g => A g ∪ B g) l : ℝ) ≤ x := by exact_mod_cast hκD
      refine ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h1, Nat.le_floor (by linarith)⟩,
        Finset.mem_Icc.2 ⟨?_, Nat.le_floor ?_⟩⟩
      · have : (0 : ℝ) < w := by linarith
        have : 0 < w := by exact_mod_cast this
        omega
      · calc (w : ℝ) ≤ κ * (x * slotProduct (fun g => A g ∪ B g) l) := hzκ
          _ = x * (κ * slotProduct (fun g => A g ∪ B g) l) := by ring
          _ ≤ x * x := by gcongr
          _ = x ^ 2 := by ring
    rw [← Finset.sum_subset Finset.inter_subset_left fun w _ hwn => by
      by_contra h
      exact hwn (Finset.mem_inter.2 (hsupp w h))]
    exact Finset.sum_subset Finset.inter_subset_right fun w _ hwn => by
      by_contra h
      exact hwn (Finset.mem_inter.2 (hsupp w h))
  have hpt : ∀ l ∈ auxLabels P (fun g => A g ∪ B g), ∀ w ∈ Finset.Icc 1 ⌊x ^ 2⌋₊,
      ∑ m, K m l w * (Ψ (z l w) : ℂ) =
        ((∏ g, ∏ i ∈ A g ∪ B g, (harmonicMass (P g) * l g i)⁻¹ : ℝ) : ℂ) *
          φ (slotProduct A l) * φ' (slotProduct B l) *
          (((Ψ (w / (x * slotProduct (fun g => A g ∪ B g) l)) / w *
              centeredCore x q a u v Bc w * G (w + slotProduct (fun g => A g ∪ B g) l) : ℝ) :
              ℂ) *
            markedListWeight P q₀ (unsharedSlots fun g => A g ∪ B g)
              (fun p => ψ' (slotProduct B fun g i => p g i.castSucc)) w *
            markedListWeight P q₀ (unsharedSlots fun g => A g ∪ B g)
              (fun p => ψ (slotProduct A fun g i => p g i.castSucc))
              (w + slotProduct (fun g => A g ∪ B g) l)) := by
    intro l hl w hw
    have hw1 : 1 ≤ w := (Finset.mem_Icc.1 hw).1
    have hfac : ∀ m, K m l w * (Ψ (z l w) : ℂ) =
        ((y m : ℂ) * (((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ * ψ₁ m (w / (y m * (x * U * U')))) *
          (R l w * Ψ (z l w)) := fun m => by
      rw [hK]
      ring
    rw [Finset.sum_congr rfl fun m _ => hfac m, ← Finset.sum_mul]
    by_cases hΨz : Ψ (z l w) = 0
    · rw [hz] at hΨz
      dsimp only at hΨz
      simp [hΨz, hz]
    by_cases hφ : φ (slotProduct A l) = 0
    · rw [hR]
      simp [hφ]
    by_cases hφ' : φ' (slotProduct B l) = 0
    · rw [hR]
      simp [hφ']
    obtain ⟨hA1, hA2⟩ := hpat.2.2.2.2.1 _ hφ
    obtain ⟨hB1, hB2⟩ := hpat.2.2.2.2.2 _ hφ'
    have hDA : (1 : ℝ) ≤ slotProduct A l := by
      exact_mod_cast slotProduct_pos hadm hl A
    have hDB : (1 : ℝ) ≤ slotProduct B l := by
      exact_mod_cast slotProduct_pos hadm hl B
    have he := Real.exp_pos 1
    have hU0 : 0 < U := by
      by_contra h
      nlinarith
    have hU0' : 0 < U' := by
      by_contra h
      nlinarith
    have hY₀ : 0 < x * U * U' := by positivity
    obtain ⟨hz1, hz2⟩ := hΨ _ hΨz
    rw [hz] at hz1 hz2
    dsimp only at hz1 hz2
    have hD : ((slotProduct (fun g => A g ∪ B g) l : ℕ) : ℝ) =
        (slotProduct A l : ℝ) * slotProduct B l := by
      rw [hDAB l]
      push_cast
      ring
    have hD0 : 0 < x * (slotProduct (fun g => A g ∪ B g) l : ℝ) := by
      rw [hD]
      positivity
    rw [le_div_iff₀ hD0] at hz1
    rw [div_le_iff₀ hD0] at hz2
    have hw1' : κ⁻¹ ≤ (w : ℝ) / (x * U * U') := by
      rw [le_div_iff₀ hY₀]
      calc κ⁻¹ * (x * U * U') = κ⁻¹ * x * (U * U') := by ring
        _ ≤ κ⁻¹ * x * ((slotProduct A l : ℝ) * slotProduct B l) := by
            gcongr
        _ = κ⁻¹ * (x * slotProduct (fun g => A g ∪ B g) l) := by rw [hD]; ring
        _ ≤ w := hz1
    have hw2' : (w : ℝ) / (x * U * U') ≤ κ * Real.exp 2 := by
      rw [div_le_iff₀ hY₀]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      calc (w : ℝ) ≤ κ * (x * slotProduct (fun g => A g ∪ B g) l) := hz2
        _ = κ * x * ((slotProduct A l : ℝ) * slotProduct B l) := by rw [hD]; ring
        _ ≤ κ * x * ((Real.exp 1 * U) * (Real.exp 1 * U')) := by
            gcongr
        _ = κ * Real.exp 2 * (x * U * U') := by rw [he2]; ring
    have hS : ∑ m, (y m : ℂ) * (((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
        ψ₁ m (w / (y m * (x * U * U'))) = (w : ℂ)⁻¹ := by
      have hm : ∀ m, (y m : ℂ) * (((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
          ψ₁ m (w / (y m * (x * U * U'))) =
            (((x * U * U') : ℝ) : ℂ)⁻¹ * ψ₁ m (w / (x * U * U') / y m) := by
        intro m
        rw [show (w : ℝ) / (y m * (x * U * U')) = w / (x * U * U') / y m by
          rw [div_div, mul_comm (x * U * U')]]
        have h1 : (y m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy0 m).ne'
        rw [Complex.ofReal_mul, mul_inv]
        field_simp
      rw [Finset.sum_congr rfl fun m _ => hm m, ← Finset.mul_sum, hsum _ hw1' hw2']
      have h1 : (((x * U * U') : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY₀.ne'
      have h2 : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp
    rw [hS, hR, hz]
    dsimp only
    push_cast
    ring
  symm
  calc _ = ∑ m, ∑ l ∈ auxLabels P (fun g => A g ∪ B g),
        ∑ w ∈ Finset.Icc ⌈y m * (x * U * U')⌉₊ ⌊2 * (y m * (x * U * U'))⌋₊,
          K m l w * (Ψ (z l w) : ℂ) := by
        simp only [hexp]
        exact heval
    _ = ∑ m, ∑ l ∈ auxLabels P (fun g => A g ∪ B g),
        ∑ w ∈ Finset.Icc 1 ⌊x ^ 2⌋₊, K m l w * (Ψ (z l w) : ℂ) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l hl => hrange m l hl
    _ = ∑ l ∈ auxLabels P (fun g => A g ∪ B g),
        ∑ w ∈ Finset.Icc 1 ⌊x ^ 2⌋₊, ∑ m, K m l w * (Ψ (z l w) : ℂ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := by
        unfold strippedComparison
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w hw => hpt l hl w hw
theorem exists_norm_comparisonBilinear_le (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ)
    (CN c : ℝ) (d : ℕ) (B₀ κ : ℝ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1)
    (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (hc : 0 < c) (hκ : 1 < κ) (m₀ : ℕ) (M₀ : ℝ) :
    ∃ C₅ : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ)
          (G : ℕ → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
          (∀ Q, |Bc Q| ≤ 1) → CoreAdmissible B₀ x P G →
        ∀ (J : ℕ) (A B : ι → Finset (Fin J)) (φ φ' ψ ψ' : ℕ → ℂ) (U U' : ℝ),
          ComparisonPattern m₀ big A B φ φ' ψ ψ' U U' →
        ∀ (ψ₁ : ℝ → ℂ) (y₀ σ : ℝ), (∀ z, ψ₁ z ≠ 0 → 1 ≤ z ∧ z ≤ 2) → (∀ z, ‖ψ₁ z‖ ≤ M₀) →
          (4 * κ)⁻¹ ≤ y₀ → y₀ ≤ 2 * κ * Real.exp 2 →
          ‖(((y₀ * (x * U * U')) : ℝ) : ℂ)⁻¹ *
              comparisonBilinear x q q₀ a u v Bc P A B φ φ' ψ ψ' G ψ₁ (y₀ * (x * U * U')) σ‖ ≤
            Real.log x ^ C₅ := by
  obtain ⟨CW, hW⟩ := exists_norm_markedListWeight_le_rpow q₀ c₀ C₀ vlo vhi hq₀ hq₀₁ hvlo m₀
  have hκ0 : 0 < κ := by linarith
  refine ⟨2 + 2 * |CW| + |B₀|, ?_⟩
  filter_upwards [hW,
    eventually_abs_centeredCore_le_log q alo ahi K₀ CN c d hq hq₁ halo hc,
    Separation.eventually_mul_slotProduct_le c₀ C₀ vlo vhi (4 * κ * Real.exp 2) (by positivity)
      m₀, eventually_ge_atTop (4 * κ * Real.exp 2),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * |M₀| + 1)] with x hWx hFx hU10 hx4 hL
  intro ι _ _ P big hadm r a u v Bc G hin hsl hBc hco J A B φ φ' ψ ψ' U U' hpat ψ₁ y₀ σ hψs hψb
    hy₁ hy₂
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by linarith [abs_nonneg M₀]
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx4
  have hDAB := slotProduct_union (fun g => (hpat.1 g).1)
  have hV : ∀ g, 0 < harmonicMass (P g) := fun g => lt_of_lt_of_le hvlo (hadm.2.2.2.2.2.1 g).1
  by_cases hex : ∃ l ∈ auxLabels P (fun g => A g ∪ B g),
    φ (slotProduct A l) ≠ 0 ∧ φ' (slotProduct B l) ≠ 0
  swap
  · push Not at hex
    have h0 : comparisonBilinear x q q₀ a u v Bc P A B φ φ' ψ ψ' G ψ₁ (y₀ * (x * U * U')) σ =
        0 := by
      unfold comparisonBilinear
      refine Finset.sum_eq_zero fun l hl => ?_
      by_cases h : φ (slotProduct A l) = 0
      · simp [h]
      · simp [hex l hl h]
    rw [h0, mul_zero, norm_zero]
    positivity
  obtain ⟨l₀, hl₀, hφ, hφ'⟩ := hex
  obtain ⟨hA1, hA2⟩ := hpat.2.2.2.2.1 _ hφ
  obtain ⟨hB1, hB2⟩ := hpat.2.2.2.2.2 _ hφ'
  have hDA : (1 : ℝ) ≤ slotProduct A l₀ := by
    exact_mod_cast slotProduct_pos hadm hl₀ A
  have hDB : (1 : ℝ) ≤ slotProduct B l₀ := by
    exact_mod_cast slotProduct_pos hadm hl₀ B
  have he := Real.exp_pos 1
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hU0 : 0 < U := by
    by_contra h
    nlinarith
  have hU0' : 0 < U' := by
    by_contra h
    nlinarith
  set Y := y₀ * (x * U * U') with hYdef
  have hY1 : 1 ≤ Y := by
    have h₁ : 1 ≤ x / (4 * κ * Real.exp 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h₂ : 1 ≤ (Real.exp 1 * U) * (Real.exp 1 * U') :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    calc (1 : ℝ) ≤ x / (4 * κ * Real.exp 2) * ((Real.exp 1 * U) * (Real.exp 1 * U')) :=
          one_le_mul_of_one_le_of_one_le h₁ h₂
      _ = (4 * κ)⁻¹ * (x * U * U') := by
          rw [he2]
          field_simp
      _ ≤ Y := by
          rw [hYdef]
          gcongr
  have hY0 : 0 < Y := by linarith
  have hY2 : 2 * Y ≤ x ^ 2 := by
    have hD := hU10 P big hadm J (fun g => A g ∪ B g) (fun g => (hpat.1 g).2)
      (fun g hg => by rw [(hpat.2.1 g hg).1, (hpat.2.1 g hg).2, Finset.empty_union]) l₀ hl₀
    have hD' : 4 * κ * Real.exp 2 * ((slotProduct A l₀ : ℝ) * slotProduct B l₀) ≤ x := by
      have : ((slotProduct (fun g => A g ∪ B g) l₀ : ℕ) : ℝ) =
          (slotProduct A l₀ : ℝ) * slotProduct B l₀ := by
        rw [hDAB l₀]
        push_cast
        ring
      rw [← this]
      exact_mod_cast hD
    calc 2 * Y = 2 * y₀ * x * (U * U') := by rw [hYdef]; ring
      _ ≤ 2 * (2 * κ * Real.exp 2) * x * ((slotProduct A l₀ : ℝ) * slotProduct B l₀) := by
          gcongr
      _ = x * (4 * κ * Real.exp 2 * ((slotProduct A l₀ : ℝ) * slotProduct B l₀)) := by ring
      _ ≤ x * x := by gcongr
      _ = x ^ 2 := by ring
  have hcard : ∀ g, (unsharedSlots (fun g => A g ∪ B g) g).card ≤ m₀ + 1 := by
    intro g
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_map]
    exact Nat.succ_le_succ (hpat.1 g).2
  have hb₁ : ∀ p : ι → Fin (J + 1) → ℕ, ‖ψ' (slotProduct B fun g i => p g i.castSucc)‖ ≤ 1 :=
    fun p => (hpat.2.2.2.1 _).2.2.2
  have hb₂ : ∀ p : ι → Fin (J + 1) → ℕ, ‖ψ (slotProduct A fun g i => p g i.castSucc)‖ ≤ 1 :=
    fun p => (hpat.2.2.2.1 _).2.2.1
  have hcpow : ∀ (n : ℕ) (t : ℝ), 0 < n → ‖(n : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
    intro n t hn
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
    simp
  have hcpow' : ∀ (n : ℕ) (t : ℝ), 0 < n → ‖(n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ = 1 := by
    intro n t hn
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
    simp
  set Bw : ℝ := |M₀| * L * L ^ CW * (L ^ B₀ * L ^ CW) with hBw
  have hBw0 : 0 ≤ Bw := by positivity
  have hterm : ∀ l ∈ auxLabels P (fun g => A g ∪ B g),
      ∀ w ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊,
        ‖endpointCoeff x q q₀ a u v Bc P (fun g => A g ∪ B g)
            (fun p => ψ' (slotProduct B fun g i => p g i.castSucc)) ψ₁ Y σ w *
          ((G (w + slotProduct (fun g => A g ∪ B g) l) : ℂ) *
            markedListWeight P q₀ (unsharedSlots fun g => A g ∪ B g)
              (fun p => ψ (slotProduct A fun g i => p g i.castSucc))
              (w + slotProduct (fun g => A g ∪ B g) l))‖ ≤ Bw := by
    intro l hl w hw
    obtain ⟨hw1, hw2⟩ := Finset.mem_Icc.1 hw
    have hYw : Y ≤ w := Nat.ceil_le.1 hw1
    have hw0 : 0 < w := by
      have : (0 : ℝ) < w := by linarith
      exact_mod_cast this
    have hwx : (w : ℝ) ≤ x ^ 2 := le_trans (Nat.le_floor_iff (by linarith) |>.1 hw2) hY2
    unfold endpointCoeff
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hcpow w σ hw0, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hco.2 _).1]
    have hx1 : 1 ≤ x :=
      (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by norm_num))).trans hx4
    have h₁ := hFx r a u v Bc hin hsl hBc w hw0 (hwx.trans (pow_le_pow_right₀ hx1 (by norm_num)))
    have h₂ := hWx P big hadm (J + 1) _ _ hcard hb₁ w
    have h₃ := hWx P big hadm (J + 1) _ _ hcard hb₂ (w + slotProduct (fun g => A g ∪ B g) l)
    have h₄ := (hco.2 (w + slotProduct (fun g => A g ∪ B g) l)).2
    have h₅ : ‖ψ₁ (w / Y)‖ ≤ |M₀| := (hψb _).trans (le_abs_self _)
    rw [mul_one, hBw]
    gcongr
    exact mul_nonneg (hco.2 _).1 (norm_nonneg _)
  have hlabel : ∀ l ∈ auxLabels P (fun g => A g ∪ B g),
      ‖((∏ g, ∏ i ∈ A g ∪ B g, (harmonicMass (P g) * l g i)⁻¹ : ℝ) : ℂ) *
        (φ (slotProduct A l) * (slotProduct A l : ℂ) ^ (-((σ : ℂ) * Complex.I))) *
        (φ' (slotProduct B l) * (slotProduct B l : ℂ) ^ (-((σ : ℂ) * Complex.I))) *
        ∑ w ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊,
          endpointCoeff x q q₀ a u v Bc P (fun g => A g ∪ B g)
              (fun p => ψ' (slotProduct B fun g i => p g i.castSucc)) ψ₁ Y σ w *
            ((G (w + slotProduct (fun g => A g ∪ B g) l) : ℂ) *
              markedListWeight P q₀ (unsharedSlots fun g => A g ∪ B g)
                (fun p => ψ (slotProduct A fun g i => p g i.castSucc))
                (w + slotProduct (fun g => A g ∪ B g) l))‖ ≤
        (∏ g, ∏ i ∈ A g ∪ B g, (harmonicMass (P g) * l g i)⁻¹) *
          ((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).card * Bw) := by
    intro l hl
    have hmass : 0 ≤ ∏ g, ∏ i ∈ A g ∪ B g, (harmonicMass (P g) * (l g i : ℝ))⁻¹ :=
      Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun i _ =>
        inv_nonneg.2 (mul_nonneg (hV g).le (Nat.cast_nonneg _))
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hmass, hcpow' _ σ (slotProduct_pos hadm hl A),
      hcpow' _ σ (slotProduct_pos hadm hl B), mul_one, mul_one]
    have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum (hterm l hl))
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have h₁ := (hpat.2.2.2.1 (slotProduct A l)).1
    have h₂ := (hpat.2.2.2.1 (slotProduct B l)).2.1
    calc _ ≤ (∏ g, ∏ i ∈ A g ∪ B g, (harmonicMass (P g) * (l g i : ℝ))⁻¹) * 1 * 1 *
          ((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).card * Bw) := by gcongr
      _ = _ := by ring
  have hB : ‖comparisonBilinear x q q₀ a u v Bc P A B φ φ' ψ ψ' G ψ₁ Y σ‖ ≤
      (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).card * Bw := by
    unfold comparisonBilinear
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hlabel)).trans_eq ?_
    have hμ : ∑ l ∈ auxLabels P (fun g => A g ∪ B g),
        ∏ g, ∏ i ∈ A g ∪ B g, (harmonicMass (P g) * l g i)⁻¹ = 1 :=
      sum_labelMass (fun g => (hV g).ne') _
    rw [← Finset.sum_mul, hμ, one_mul]
  have hcardI : ((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).card : ℝ) ≤ 2 * Y := by
    rw [Nat.card_Icc]
    have hf : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    have hc : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
    rcases le_total ⌈Y⌉₊ (⌊2 * Y⌋₊ + 1) with h | h
    · rw [Nat.cast_sub h]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le h]
      push_cast
      linarith
  have hBw : 2 * Bw ≤ L ^ (2 + 2 * |CW| + |B₀|) := by
    have e : L * (L * L ^ |CW| * (L ^ |B₀| * L ^ |CW|)) = L ^ (2 + 2 * |CW| + |B₀|) := by
      rw [show L * (L * L ^ |CW| * (L ^ |B₀| * L ^ |CW|)) =
          L ^ (1 : ℝ) * (L ^ (1 : ℝ) * L ^ |CW| * (L ^ |B₀| * L ^ |CW|)) by rw [Real.rpow_one]]
      simp only [← Real.rpow_add hL0]
      congr 1
      ring
    rw [← e, hBw]
    have hCW : L ^ CW ≤ L ^ |CW| := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _)
    have hB₀ : L ^ B₀ ≤ L ^ |B₀| := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _)
    calc 2 * (|M₀| * L * L ^ CW * (L ^ B₀ * L ^ CW))
        = (2 * |M₀|) * (L * L ^ CW * (L ^ B₀ * L ^ CW)) := by ring
      _ ≤ L * (L * L ^ |CW| * (L ^ |B₀| * L ^ |CW|)) := by
          gcongr
          linarith
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY0.le]
  calc Y⁻¹ * ‖comparisonBilinear x q q₀ a u v Bc P A B φ φ' ψ ψ' G ψ₁ Y σ‖
      ≤ Y⁻¹ * (2 * Y * Bw) := by
        gcongr
        exact hB.trans (mul_le_mul_of_nonneg_right hcardI hBw0)
    _ = 2 * Bw := by field_simp
    _ ≤ _ := hBw
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
open Filter MeasureTheory
theorem exists_norm_comparisonBilinear_le_arcs (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ)
    (CN c : ℝ) (d : ℕ) (B₀ κ : ℝ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1)
    (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (hc : 0 < c) (hκ : 1 < κ) (m₀ : ℕ) (M₁ : ℕ → ℝ)
    (Am : ℝ) :
    ∃ Carc Ccost : ℝ, ∀ Cm : ℝ, Carc ≤ Cm → ∀ A₀ : ℝ, ∃ K : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ)
          (G : ℕ → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
          (∀ Q, |Bc Q| ≤ 1) → CoreAdmissible B₀ x P G →
        ∀ (J : ℕ) (A B : ι → Finset (Fin J)) (φ φ' ψ ψ' : ℕ → ℂ) (U U' : ℝ),
          ComparisonPattern m₀ big A B φ φ' ψ ψ' U U' →
        ∀ ψ₁ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
          (∀ z, ψ₁ z ≠ 0 → 1 ≤ z ∧ z ≤ 2) →
          (∀ (j : ℕ) (z : ℝ), ‖iteratedDeriv j ψ₁ z‖ ≤ M₁ j) →
        ∀ (y₀ σ Ξ₀ : ℝ), (4 * κ)⁻¹ ≤ y₀ → y₀ ≤ 2 * κ * Real.exp 2 →
          (x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ y₀ * (x * U * U') →
            y₀ * (x * U * U') ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)) →
            ∀ (k : ℕ) (h : ℤ), 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
              ∫ t in -(x * Real.log x ^ (Cm + 2))..(x * Real.log x ^ (Cm + 2)),
                  ‖twistedPoly (y₀ * (x * U * U'))
                      (endpointCoeff x q q₀ a u v Bc P (fun g => A g ∪ B g)
                        (fun p => ψ' (slotProduct B fun g i => p g i.castSucc)) ψ₁
                        (y₀ * (x * U * U')) σ) h k t‖ ^ 2 ≤ Ξ₀) →
          ‖(((y₀ * (x * U * U')) : ℝ) : ℂ)⁻¹ *
              comparisonBilinear x q q₀ a u v Bc P A B φ φ' ψ ψ' G ψ₁ (y₀ * (x * U * U')) σ‖ ≤
            K * (Real.log x ^ (-Am) +
              Real.log x ^ Ccost * (Real.sqrt Ξ₀ + Real.log x ^ (-A₀))) := by
  obtain ⟨C₇, hC1⟩ := eventually_sum_auxLabels_eq_le c₀ C₀ vlo vhi hvlo m₀
  obtain ⟨CW, hU9⟩ := exists_norm_markedListWeight_le_rpow q₀ c₀ C₀ vlo vhi hq₀ hq₀₁ hvlo m₀
  set CA : ℝ := 2 * CW + 3 with hCA
  set CB : ℝ := 2 * B₀ + 2 * CW + 1 with hCB
  set Am' : ℝ := |Am| + |CA| + |CB| + 1 with hAm'
  obtain ⟨Carc, Kmin, hCarc, hKmin, hC2⟩ := exists_minorArc_bound (max C₇ 1) 0.38 Am'
    (by positivity) (by norm_num) (by positivity)
  refine ⟨Carc, 2 * Carc + CB / 2, fun Cm hCm A₀ => ?_⟩
  set j : ℕ := ⌈|CA| + 2 * |A₀| + 6⌉₊ + 4 with hj
  obtain ⟨K₃, hK₃, hshift⟩ := Arcs.exists_norm_sum_shift_le j (by omega)
  refine ⟨4 * Kmin + 8 * Real.sqrt K₃, ?_⟩
  set M0 := M₁ 0 with hM0
  have hlogκ := Real.tendsto_log_atTop
  filter_upwards [hC1, hU9,
    eventually_abs_centeredCore_le_log q alo ahi K₀ CN c d hq hq₁ halo hc, hC2,
    Arcs.eventually_slotProduct_le c₀ C₀ vlo vhi m₀,
    hlogκ.eventually (Arcs.eventually_add_le_rpow 1 1 (by norm_num : (0 : ℝ) ≤ 0.38)
      (by norm_num : (0.38 : ℝ) < 0.39)),
    hlogκ.eventually (Arcs.eventually_add_le_rpow (1 / 2) ((Real.log (4 * κ) + 2) / 2)
      (by norm_num : (0 : ℝ) ≤ 0.38) (by norm_num : (0.38 : ℝ) < 0.39)),
    hlogκ.eventually (Arcs.eventually_add_le_rpow (|Carc| / 2) 1
      (by norm_num : (0 : ℝ) ≤ 0.38) (by norm_num : (0.38 : ℝ) < 0.39)),
    hlogκ.eventually ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.38 by norm_num)).bound
      one_pos),
    hlogκ.eventually (Arcs.eventually_add_le_rpow 2 (Real.log (2 * κ * Real.exp 2))
      (by norm_num : (0 : ℝ) ≤ 0.465) (by norm_num : (0.465 : ℝ) < 0.47)),
    hlogκ.eventually (Arcs.eventually_add_le_rpow 2 (Real.log 4)
      (by norm_num : (0 : ℝ) ≤ 0.465) (by norm_num : (0.465 : ℝ) < 1)),
    hlogκ.eventually_ge_atTop (7 + 4 * κ * Real.exp 2 + 3 * M0 ^ 2),
    eventually_ge_atTop (40 * κ + 4 * κ * Real.exp 2 + 16 * κ ^ 2 + 10),
    eventually_log_rpow_le_self (CA + 2 * A₀)]
    with x hC1x hU9x hU7x hC2x hscale hF1 hF2 hF3 hF3' hF4 hF5 hF6 hF7 hF8
  intro ι _ _ P big hadm r a u v Bc G hin hsl hBc hco J A B φ φ' ψ ψ' U U' hpat ψ₁ hψ₁
    hψ₁s hψ₁M y₀ σ Ξ₀ hy₀ hy₀' hΞ
  clear hC1 hU9 hC2 hlogκ
  set L := Real.log x with hLdef
  set Y := y₀ * (x * U * U') with hYdef
  have hκ0 : 0 < κ := by linarith only [hκ]
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hM0sq : 0 ≤ M0 ^ 2 := sq_nonneg _
  have hκe : 0 ≤ 4 * κ * Real.exp 2 := by positivity
  have hκ2 : 0 ≤ 16 * κ ^ 2 := by positivity
  have hL7 : 7 ≤ L := by linarith only [hF6, hκe, hM0sq]
  have hL0 : 0 < L := by linarith only [hL7]
  have hL1 : 1 ≤ L := by linarith only [hL7]
  have hx10 : 10 ≤ x := by linarith only [hF7, hκ0, hκe, hκ2]
  have hx0 : 0 < x := by linarith only [hx10]
  have hy₀0 : 0 < y₀ := lt_of_lt_of_le (by positivity) hy₀
  have he1 : Real.exp 1 ≤ 4 := (Real.exp_one_lt_d9).le.trans (by norm_num)
  have he1' : 0 < Real.exp 1 := Real.exp_pos 1
  set 𝒰 : ℕ → ℂ := endpointCoeff x q q₀ a u v Bc P (fun g => A g ∪ B g)
    (fun p => ψ' (slotProduct B fun g i => p g i.castSucc)) ψ₁ Y σ with h𝒰
  set 𝒱 : ℕ → ℂ := fun w => (G w : ℂ) * markedListWeight P q₀ (unsharedSlots fun g => A g ∪ B g)
    (fun p => ψ (slotProduct A fun g i => p g i.castSucc)) w with h𝒱
  set b₁ : ℕ → ℂ := fun n => φ n * (n : ℂ) ^ (-((σ : ℂ) * Complex.I)) with hb₁
  set b₂ : ℕ → ℂ := fun n => φ' n * (n : ℂ) ^ (-((σ : ℂ) * Complex.I)) with hb₂
  set cl : (ι → Fin J → ℕ) → ℂ := fun l =>
    (labelMass P (fun g => A g ∪ B g) l : ℂ) * b₁ (slotProduct A l) *
      b₂ (slotProduct B l) with hcl
  set D : (ι → Fin J → ℕ) → ℕ := fun l => slotProduct (fun g => A g ∪ B g) l with hD
  have h𝔅 : comparisonBilinear x q q₀ a u v Bc P A B φ φ' ψ ψ' G ψ₁ Y σ =
      ∑ l ∈ auxLabels P (fun g => A g ∪ B g),
        cl l * ∑ w ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, 𝒰 w * 𝒱 (w + D l) := rfl
  have hK0 : 0 ≤ 4 * Kmin + 8 * Real.sqrt K₃ := by positivity
  have hRHS0 : 0 ≤ (4 * Kmin + 8 * Real.sqrt K₃) * (L ^ (-Am) +
      L ^ (2 * Carc + CB / 2) * (Real.sqrt Ξ₀ + L ^ (-A₀))) := by positivity
  by_cases hex : ∃ l ∈ auxLabels P (fun g => A g ∪ B g),
    φ (slotProduct A l) ≠ 0 ∧ φ' (slotProduct B l) ≠ 0
  swap
  · push Not at hex
    have h0 : comparisonBilinear x q q₀ a u v Bc P A B φ φ' ψ ψ' G ψ₁ Y σ = 0 := by
      rw [h𝔅]
      refine Finset.sum_eq_zero fun l hl => ?_
      by_cases hφ : φ (slotProduct A l) = 0
      · simp [hcl, hb₁, hφ]
      · simp [hcl, hb₂, hex l hl hφ]
    rw [h0, mul_zero, norm_zero]
    exact hRHS0
  obtain ⟨l₀, hl₀, hφ₀, hφ₀'⟩ := hex
  have hAB : ∀ g, Disjoint (A g) (B g) := fun g => (hpat.1 g).1
  have hAm : ∀ g, (A g).card ≤ m₀ := fun g =>
    (Finset.card_le_card Finset.subset_union_left).trans (hpat.1 g).2
  have hBm : ∀ g, (B g).card ≤ m₀ := fun g =>
    (Finset.card_le_card Finset.subset_union_right).trans (hpat.1 g).2
  have hCbig : ∀ g ∉ big, A g ∪ B g = ∅ := fun g hg => by
    rw [(hpat.2.1 g hg).1, (hpat.2.1 g hg).2, Finset.empty_union]
  obtain ⟨gA, iA, hiA⟩ : ∃ g, ∃ i, i ∈ A g := by
    obtain ⟨g, hg⟩ := hpat.2.2.1.1
    exact ⟨g, hg⟩
  obtain ⟨gB, iB, hiB⟩ : ∃ g, ∃ i, i ∈ B g := by
    obtain ⟨g, hg⟩ := hpat.2.2.1.2
    exact ⟨g, hg⟩
  have hDA_lo := Arcs.le_slotProduct hadm hCbig (fun g => Finset.subset_union_left) hl₀ hiA
  have hDB_lo := Arcs.le_slotProduct hadm hCbig (fun g => Finset.subset_union_right) hl₀ hiB
  have hDA_hi := hscale P big hadm J (fun g => A g ∪ B g) A (fun g hg => (hpat.2.1 g hg).1) hAm
    (fun g => Finset.subset_union_left) l₀ hl₀
  have hDB_hi := hscale P big hadm J (fun g => A g ∪ B g) B (fun g hg => (hpat.2.1 g hg).2) hBm
    (fun g => Finset.subset_union_right) l₀ hl₀
  have hUA := hpat.2.2.2.2.1 _ hφ₀
  have hUB := hpat.2.2.2.2.2 _ hφ₀'
  have hU_lo : Real.exp (L ^ (0.39 : ℝ) - 1) ≤ U := by
    rw [Real.exp_sub, div_le_iff₀ he1', mul_comm]
    exact hDA_lo.trans hUA.2
  have hU'_lo : Real.exp (L ^ (0.39 : ℝ) - 1) ≤ U' := by
    rw [Real.exp_sub, div_le_iff₀ he1', mul_comm]
    exact hDB_lo.trans hUB.2
  have hU_hi : U ≤ Real.exp (L ^ (0.465 : ℝ)) := hUA.1.trans hDA_hi
  have hU'_hi : U' ≤ Real.exp (L ^ (0.465 : ℝ)) := hUB.1.trans hDB_hi
  have hU0 : 0 < U := lt_of_lt_of_le (Real.exp_pos _) hU_lo
  have hU'0 : 0 < U' := lt_of_lt_of_le (Real.exp_pos _) hU'_lo
  have hUU_lo : Real.exp (2 * L ^ (0.39 : ℝ) - 2) ≤ U * U' := by
    rw [show 2 * L ^ (0.39 : ℝ) - 2 = (L ^ (0.39 : ℝ) - 1) + (L ^ (0.39 : ℝ) - 1) by ring,
      Real.exp_add]
    exact mul_le_mul hU_lo hU'_lo (Real.exp_pos _).le hU0.le
  have hUU_hi : U * U' ≤ Real.exp (2 * L ^ (0.465 : ℝ)) := by
    rw [two_mul, Real.exp_add]
    exact mul_le_mul hU_hi hU'_hi hU'0.le (Real.exp_pos _).le
  have hUU0 : 0 < U * U' := mul_pos hU0 hU'0
  have h38 : Real.exp (L ^ (0.38 : ℝ)) ≤ Real.exp (L ^ (0.39 : ℝ) - 1) :=
    Real.exp_le_exp.2 (by linarith only [hF1])
  have hY_lo : x * Real.exp (L ^ (0.38 : ℝ)) ≤ Y := by
    have h₁ : 4 * κ * Real.exp (L ^ (0.38 : ℝ)) ≤ U * U' := by
      refine le_trans ?_ hUU_lo
      rw [← Real.exp_log (show 0 < 4 * κ by positivity), ← Real.exp_add, Real.exp_le_exp]
      linarith only [hF2]
    have h₂ : Real.exp (L ^ (0.38 : ℝ)) ≤ y₀ * (U * U') := by
      calc Real.exp (L ^ (0.38 : ℝ)) = (4 * κ)⁻¹ * (4 * κ * Real.exp (L ^ (0.38 : ℝ))) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        _ ≤ y₀ * (U * U') := mul_le_mul hy₀ h₁ (by positivity) hy₀0.le
    calc x * Real.exp (L ^ (0.38 : ℝ)) ≤ x * (y₀ * (U * U')) :=
          mul_le_mul_of_nonneg_left h₂ hx0.le
      _ = Y := by rw [hYdef]; ring
  have hY_hi : Y ≤ x * Real.exp (L ^ (0.47 : ℝ)) := by
    have h₁ : y₀ * (U * U') ≤ Real.exp (L ^ (0.47 : ℝ)) := by
      calc y₀ * (U * U') ≤ 2 * κ * Real.exp 2 * Real.exp (2 * L ^ (0.465 : ℝ)) :=
            mul_le_mul hy₀' hUU_hi hUU0.le (by positivity)
        _ = Real.exp (Real.log (2 * κ * Real.exp 2) + 2 * L ^ (0.465 : ℝ)) := by
            rw [Real.exp_add, Real.exp_log (by positivity)]
        _ ≤ Real.exp (L ^ (0.47 : ℝ)) := Real.exp_le_exp.2 (by linarith only [hF4])
    calc Y = x * (y₀ * (U * U')) := by rw [hYdef]; ring
      _ ≤ x * Real.exp (L ^ (0.47 : ℝ)) := mul_le_mul_of_nonneg_left h₁ hx0.le
  have hΞall := hΞ hY_lo hY_hi
  have hLCarc1 : 1 ≤ L ^ Carc := Real.one_le_rpow hL1 hCarc.le
  have hLCarc : L ^ Carc ≤ U * U' := by
    refine le_trans ?_ hUU_lo
    rw [Real.rpow_def_of_pos hL0, Real.exp_le_exp]
    have h₁ : Real.log L ≤ L ^ (0.38 : ℝ) := by
      have := hF3'
      rwa [Real.norm_of_nonneg (Real.log_nonneg hL1), Real.norm_of_nonneg (by positivity),
        one_mul] at this
    have h₂ : Real.log L * Carc ≤ |Carc| * L ^ (0.38 : ℝ) := by
      calc Real.log L * Carc ≤ Real.log L * |Carc| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Real.log_nonneg hL1)
        _ ≤ L ^ (0.38 : ℝ) * |Carc| := mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
        _ = |Carc| * L ^ (0.38 : ℝ) := mul_comm _ _
    linarith only [h₂, hF3]
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = U * U' / L ^ Carc := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by rw [hHdef, le_div_iff₀ (by positivity), one_mul]; exact hLCarc
  have hHle : H ≤ U * U' := by rw [hHdef]; exact div_le_self hUU0.le hLCarc1
  have hxy : 10 ≤ y₀ * x := by
    have : (4 * κ)⁻¹ * (40 * κ) ≤ y₀ * x :=
      mul_le_mul hy₀ (by linarith only [hF7, hκe, hκ2]) (by positivity) hy₀0.le
    rwa [show (4 * κ)⁻¹ * (40 * κ) = 10 by
      rw [inv_mul_eq_div, div_eq_iff (by positivity)]; ring] at this
  have hY0 : 0 < Y := by rw [hYdef]; positivity
  have hY10 : 10 ≤ Y :=
    hx10.trans (le_trans (le_mul_of_one_le_right hx0.le (Real.one_le_exp (by positivity)))
      hY_lo)
  have hHY : H ≤ Y / 10 := by
    refine hHle.trans ?_
    rw [le_div_iff₀ (by norm_num), hYdef]
    calc U * U' * 10 ≤ U * U' * (y₀ * x) := mul_le_mul_of_nonneg_left hxy hUU0.le
      _ = y₀ * (x * U * U') := by ring
  obtain ⟨T₀, hT₀def⟩ : ∃ T₀ : ℝ, T₀ = x * L ^ (Cm + 2) := ⟨_, rfl⟩
  have hratio : L ^ 2 * L ^ Carc ≤ L ^ (Cm + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith only [hCm])
  have hT₀H : 2 * Y * L ≤ T₀ * H := by
    have h₁ : 2 * y₀ ≤ L := by linarith only [hy₀', hF6, hM0sq]
    calc 2 * Y * L = (2 * y₀) * L * (x * (U * U')) := by rw [hYdef]; ring
      _ ≤ L * L * (x * (U * U')) := by gcongr
      _ = x * (L ^ 2 * L ^ Carc) * (U * U') / L ^ Carc := by
          rw [eq_div_iff (by positivity)]; ring
      _ ≤ x * L ^ (Cm + 2) * (U * U') / L ^ Carc := by gcongr
      _ = T₀ * H := by rw [hT₀def, hHdef]; ring
  have hT₀H' : 2 * Y ≤ T₀ * H := le_trans (le_mul_of_one_le_right (by positivity) hL1) hT₀H
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌊L ^ Carc⌋₊ := ⟨_, rfl⟩
  have hRL : (R : ℝ) ≤ L ^ Carc := by rw [hRdef]; exact Nat.floor_le (by positivity)
  have hLCm : L ^ Carc ≤ L ^ Cm := Real.rpow_le_rpow_of_exponent_le hL1 hCm
  have hΞR : ∀ (r : ℕ) (u : ℤ), 1 ≤ r → r ≤ R →
      ∫ t in (-T₀)..T₀, ‖twistedPoly Y 𝒰 (-u) r t‖ ^ 2 ≤ Ξ₀ := by
    intro r u' hr₁ hr₂
    rw [hT₀def]
    refine hΞall r (-u') hr₁ ?_
    have : (r : ℝ) ≤ R := by exact_mod_cast hr₂
    linarith only [this, hRL, hLCm]
  have hΞ0 : 0 ≤ Ξ₀ := by
    refine le_trans ?_ (hΞall 1 0 le_rfl (by simpa using hLCarc1.trans hLCm))
    exact intervalIntegral.integral_nonneg (neg_le_self (by positivity)) fun t _ => by positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 4 * (Kmin * L ^ (-Am')) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have hxe : Real.exp 2 ≤ y₀ * x := by
    have : (4 * κ)⁻¹ * (4 * κ * Real.exp 2) ≤ y₀ * x :=
      mul_le_mul hy₀ (by linarith only [hF7, hκ2, hκ0]) (by positivity) hy₀0.le
    rwa [show (4 * κ)⁻¹ * (4 * κ * Real.exp 2) = Real.exp 2 by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]] at this
  have hsupp : ∀ l ∈ auxLabels P (fun g => A g ∪ B g), cl l ≠ 0 →
      ∀ n ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, n + D l ∈ Finset.Icc 0 ⌊3 * Y⌋₊ := by
    intro l _ hcl0 n hn
    have hφl : φ (slotProduct A l) ≠ 0 := fun h => hcl0 (by simp [hcl, hb₁, h])
    have hφl' : φ' (slotProduct B l) ≠ 0 := fun h => hcl0 (by simp [hcl, hb₂, h])
    have h₁ := (hpat.2.2.2.2.1 _ hφl).2
    have h₂ := (hpat.2.2.2.2.2 _ hφl').2
    have hDl : (D l : ℝ) ≤ Real.exp 2 * (U * U') := by
      have : (D l : ℝ) = (slotProduct A l : ℝ) * (slotProduct B l : ℝ) := by
        rw [hD]
        simp only
        rw [slotProduct_union hAB]
        push_cast
        rfl
      rw [this, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      calc (slotProduct A l : ℝ) * (slotProduct B l : ℝ)
          ≤ (Real.exp 1 * U) * (Real.exp 1 * U') :=
            mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
        _ = Real.exp 1 * Real.exp 1 * (U * U') := by ring
    have hDY : Real.exp 2 * (U * U') ≤ Y := by
      rw [hYdef]
      calc Real.exp 2 * (U * U') ≤ (y₀ * x) * (U * U') :=
            mul_le_mul_of_nonneg_right hxe hUU0.le
        _ = y₀ * (x * U * U') := by ring
    have hn2 : (n : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 hn).2
    refine Finset.mem_Icc.2 ⟨Nat.zero_le _, Nat.le_floor ?_⟩
    push_cast
    linarith only [hn2, hDl, hDY]
  have hexpx : Real.exp (L ^ (0.47 : ℝ)) ≤ x := by
    calc Real.exp (L ^ (0.47 : ℝ)) ≤ Real.exp L := by
          refine Real.exp_le_exp.2 ?_
          simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (0.47 : ℝ) ≤ 1 by norm_num)
      _ = x := Real.exp_log hx0
  have hYx : Y ≤ x * x := hY_hi.trans (mul_le_mul_of_nonneg_left hexpx hx0.le)
  have hYx3 : 2 * Y ≤ x ^ 3 :=
    calc 2 * Y ≤ 2 * (x * x) := by linarith only [hYx]
      _ ≤ x * (x * x) := mul_le_mul_of_nonneg_right (by linarith only [hx10]) (by positivity)
      _ = x ^ 3 := by ring
  have hcardS : ∀ g, (unsharedSlots (fun g => A g ∪ B g) g).card ≤ m₀ + 1 := by
    intro g
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_map]
    exact Nat.add_le_add_right (hpat.1 g).2 1
  have hAen := Arcs.sum_norm_endpointCoeff_sq_le a u v Bc P (fun g => A g ∪ B g)
    (fun p => ψ' (slotProduct B fun g i => p g i.castSucc)) ψ₁ (Y := Y) (σ := σ) (M0 := M0) hL0
    (by linarith only [hY10]) hYx3 (by linarith only [hF6, hκe]) (fun z => by simpa using hψ₁M 0 z)
    (hU7x r a u v Bc hin hsl hBc)
    (hU9x P big hadm (J + 1) _ _ hcardS fun p => (hpat.2.2.2.1 _).2.2.2)
  have hBen := Arcs.sum_norm_second_sq_le (L := L) (B₀ := B₀) (CW := CW) (Y := Y)
    (by linarith only [hL7]) (by linarith only [hY10]) G _ hco.2
    (hU9x P big hadm (J + 1) _ (fun p => ψ (slotProduct A fun g i => p g i.castSucc)) hcardS
      fun p => (hpat.2.2.2.1 _).2.2.1)
  have hV : ∀ g, harmonicMass (P g) ≠ 0 := fun g =>
    (lt_of_lt_of_le hvlo (hadm.2.2.2.2.2.1 g).1).ne'
  have hM1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖∑ l ∈ auxLabels P (fun g => A g ∪ B g),
      cl l * Erdos821.Blueprint.Analytic.e (-θ * D l)‖ ≤ 1 := by
    intro θ _
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_labelMass hV (fun g => A g ∪ B g)]
    refine Finset.sum_le_sum fun l _ => ?_
    have hμ : 0 ≤ labelMass P (fun g => A g ∪ B g) l := labelMass_nonneg P _ l
    have hb : ∀ (f : ℕ → ℂ) (n : ℕ), ‖f n‖ ≤ 1 →
        ‖f n * (n : ℂ) ^ (-((σ : ℂ) * Complex.I))‖ ≤ 1 := fun f n h => by
      rw [norm_mul]
      exact (mul_le_mul h (Arcs.norm_natCast_cpow_neg_le_one n σ) (norm_nonneg _)
        zero_le_one).trans (by norm_num)
    rw [norm_mul, Arcs.norm_e, mul_one, hcl]
    simp only
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ]
    calc labelMass P (fun g => A g ∪ B g) l * ‖b₁ (slotProduct A l)‖ *
          ‖b₂ (slotProduct B l)‖ ≤ labelMass P (fun g => A g ∪ B g) l * 1 * 1 := by
          gcongr
          · exact hb φ _ (hpat.2.2.2.1 _).1
          · exact hb φ' _ (hpat.2.2.2.1 _).2.1
      _ = labelMass P (fun g => A g ∪ B g) l := by ring
  have hUUx : 4 * (U * U') ≤ x ^ 2 := by
    have hx2 : x ^ 2 = Real.exp (2 * L) := by
      rw [show 2 * L = L + L by ring, Real.exp_add, Real.exp_log hx0]
      ring
    rw [hx2]
    calc 4 * (U * U') ≤ 4 * Real.exp (2 * L ^ (0.465 : ℝ)) := by gcongr
      _ = Real.exp (Real.log 4 + 2 * L ^ (0.465 : ℝ)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (2 * L) := by
          refine Real.exp_le_exp.2 ?_
          have h₁ : 2 * L ^ (0.465 : ℝ) + Real.log 4 ≤ L := by simpa using hF5
          calc Real.log 4 + 2 * L ^ (0.465 : ℝ) = 2 * L ^ (0.465 : ℝ) + Real.log 4 := add_comm _ _
            _ ≤ L := h₁
            _ ≤ 2 * L := by linarith only [hL0]
  have hMε : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∀ (r : ℕ) (u : ℤ), 1 ≤ r → r ≤ R → -(R : ℤ) ≤ u → u ≤ 2 * R → 1 / H < |θ - u / r|) →
      ‖∑ l ∈ auxLabels P (fun g => A g ∪ B g),
        cl l * Erdos821.Blueprint.Analytic.e (-θ * D l)‖ ≤ ε := by
    intro θ hθ harc
    rw [hεdef]
    have harc' : ∀ (r : ℕ) (u : ℤ), 1 ≤ r → r ≤ R → -(R : ℤ) ≤ u → u ≤ 2 * R →
        L ^ Carc / (U * U') < |θ - u / r| := fun r u hr₁ hr₂ hu₁ hu₂ => by
      have := harc r u hr₁ hr₂ hu₁ hu₂
      rwa [hHdef, one_div_div] at this
    exact Arcs.norm_multiplier_le hadm hvlo hAB φ φ' σ U U' θ C₇ (max C₇ 1) Carc Am' Kmin R
      (fun n => (hpat.2.2.2.1 n).1) (fun n => (hpat.2.2.2.1 n).2.1) hpat.2.2.2.2.1
      hpat.2.2.2.2.2 (hC1x P big hadm J A hAm) (hC1x P big hadm J B hBm) hC2x
      (h38.trans hU_lo) (h38.trans hU'_lo) hUUx hL1
      (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
      (Real.one_le_rpow hL1 (le_trans zero_le_one (le_max_right _ _)))
      (fun r hr => hRdef ▸ Nat.le_floor hr) hLCarc hθ harc'
  have hmain := hshift Y H T₀ ε (Y * L ^ CA) (Y * L ^ CB) Ξ₀ R
    (auxLabels P (fun g => A g ∪ B g)) cl D (Finset.Icc 0 ⌊3 * Y⌋₊) 𝒰 𝒱 hY10 hH1 hHY hT₀H'
    hε0 hΞ0 hsupp hAen hBen hM1 hMε hΞR
  rw [← h𝔅, hεdef] at hmain
  have hm : CA + 2 * A₀ + 2 ≤ ((j - 4 : ℕ) : ℝ) := by
    rw [hj, Nat.add_sub_cancel]
    have := Nat.le_ceil (|CA| + 2 * |A₀| + 6)
    linarith only [this, le_abs_self CA, le_abs_self A₀]
  have hHY4 : H / Y ≤ 4 * κ / x := by
    rw [div_le_div_iff₀ hY0 hx0, hYdef]
    have h₁ : 1 ≤ 4 * κ * y₀ := by
      have := mul_le_mul_of_nonneg_left hy₀ (show 0 ≤ 4 * κ by positivity)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    calc H * x ≤ U * U' * x := mul_le_mul_of_nonneg_right hHle hx0.le
      _ ≤ (4 * κ * y₀) * (U * U' * x) := le_mul_of_one_le_left (by positivity) h₁
      _ = 4 * κ * (y₀ * (x * U * U')) := by ring
  have hE := Arcs.energy_le (K₃ := K₃) (Ξ₀ := Ξ₀) hx0 hLdef.symm hL7
    (by linarith only [hY10]) hY_hi hH1 hT₀H hm hHY4 (by linarith only [hF7, hκ0, hκe]) hF8 hK₃.le
  have hAm : -Am' + (CA + CB) / 2 ≤ -Am := by
    rw [hAm']
    linarith only [le_abs_self Am, le_abs_self CA, le_abs_self CB, abs_nonneg CA, abs_nonneg CB]
  have hfin := Arcs.div_le_of_arcs hY0 hL1 hKmin.le hK₃.le hΞ0 hmain hE hRL hAm
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY0.le, inv_mul_eq_div]
  exact hfin
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided.ConstHigh
open Filter Finset
theorem eventually_abs_slotMean_div_le (c vlo: ℝ) (d: ℕ) (hc: 0 < c) (hvlo: 0 < vlo) :
    ∀ᶠ x : ℝ in atTop, ∀ (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
      AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) → ∀ V : ℝ, vlo ≤ V →
        |slotMean x u v Bc / V| ≤ Real.log x ^ ((d + 3 : ℕ) : ℝ) := by
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_pow_atTop (two_ne_zero)).comp Real.tendsto_log_atTop
      |>.eventually_ge_atTop (2 ^ (d + 1) / vlo)] with x hx hL1 hL2
  intro u v Bc hsl hB V hV
  simp only [Function.comp_apply] at hL2
  set L := Real.log x with hL
  have hu : ∀ i, 0 ≤ u i := fun i => le_trans (by positivity) (hsl.1 i)
  have hv : ∑ i, v i ≤ 1 := by
    have : 0 ≤ c / logLog x ^ 20 := by positivity
    linarith [hsl.2]
  have hC := Unsmooth.abs_slotMean_le hx hu hv hB
  have hsum : ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p ≤ 2 * L := by
    have hsub : primesIoc 1 x ⊆ Icc 1 ⌊x⌋₊ := by
      intro p hp
      obtain ⟨hpr, hpx⟩ := mem_primesIoc_one.1 hp
      exact mem_Icc.2 ⟨hpr.one_lt.le, Nat.le_floor hpx⟩
    calc ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p ≤ ∑ p ∈ Icc 1 ⌊x⌋₊, ((p : ℝ))⁻¹ := by
          simp_rw [one_div]
          exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 + Real.log ⌊x⌋₊ := OneSided.sum_Icc_inv_le _
      _ ≤ 1 + L := by
          have h0 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.2 hx.le
          linarith [Real.log_le_log h0 (Nat.floor_le (by linarith))]
      _ ≤ 2 * L := by linarith
  have hV0 : 0 < V := by linarith
  rw [abs_div, abs_of_pos hV0, div_le_iff₀ hV0, Real.rpow_natCast]
  have hs0 : 0 ≤ ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p := sum_nonneg fun _ _ => by positivity
  calc |slotMean x u v Bc| ≤ (2 * L) ^ (d + 1) :=
        hC.trans (pow_le_pow_left₀ hs0 hsum _)
    _ = 2 ^ (d + 1) / vlo * L ^ (d + 1) * vlo := by field_simp; ring
    _ ≤ L ^ 2 * L ^ (d + 1) * V := by gcongr
    _ = L ^ (d + 3) * V := by ring
theorem eventually_coprime (Cm: ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ d k : ℕ, d ≠ 0 → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
      (∀ p ∈ d.primeFactors, Real.exp (Real.log x ^ (1 / 10 : ℝ)) ≤ p) → Nat.Coprime d k := by
  filter_upwards [Real.tendsto_log_atTop.eventually
      (IntegerKernel.eventually_log_le_mul_rpow (b := 1 / 10) (by norm_num)
        (ε := 1 / (|Cm| + 1)) (by positivity)),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hlog hL1
  intro d k hd hk1 hk hp
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 < Real.log L := Real.log_pos hL1
  have hlt : L ^ Cm < Real.exp (L ^ (1 / 10 : ℝ)) := by
    rw [Real.rpow_def_of_pos hL0]
    refine Real.exp_lt_exp.2 ?_
    have h1 : Real.log L * Cm ≤ |Cm| * Real.log L := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hlog0.le
    have h2 : |Cm| * Real.log L ≤ |Cm| * (1 / (|Cm| + 1) * L ^ (1 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    have h3 : |Cm| * (1 / (|Cm| + 1) * L ^ (1 / 10 : ℝ)) < L ^ (1 / 10 : ℝ) := by
      have hp10 : 0 < L ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hL0 _
      rw [show |Cm| * (1 / (|Cm| + 1) * L ^ (1 / 10 : ℝ)) =
        |Cm| / (|Cm| + 1) * L ^ (1 / 10 : ℝ) by field_simp]
      have : |Cm| / (|Cm| + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      nlinarith
    linarith
  refine Nat.coprime_of_dvd fun p hpr hpd hpk => ?_
  have hk0 : k ≠ 0 := by omega
  have hpk' : (p : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hpk
  have := hp p (Nat.mem_primeFactors.2 ⟨hpr, hpd, hd⟩)
  linarith
theorem mem_smallGroup_bounds {c₀ C₀ vlo vhi x: ℝ} {ι: Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Finset ℕ} {big : Finset ι} (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big)
    {gs : ι} (hgs : gs ∉ big) :
    ∀ p ∈ P gs, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) := fun _ hp =>
  mem_primesIcc.1 (hadm.2.2.2.2.2.2.1 gs hgs hp)
theorem exp_le_of_mem_active_or_band {c₀ C₀ vlo vhi x: ℝ} {ι: Type} [Fintype ι]
    [DecidableEq ι] {P : ι → Finset ℕ} {big : Finset ι}
    (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big) {K₀ : ℕ} {CN alo ahi : ℝ} {r : ℕ}
    {a : Fin r → ℝ} (hin : InertAdmissible K₀ CN alo ahi x a) (halo : 1 / 10 ≤ alo)
    (hL : 1 ≤ Real.log x) {p : ℕ} (hp : p ∈ Finset.univ.biUnion P ∨ ∃ i, p ∈ band x (a i)) :
    Real.exp (Real.log x ^ (1 / 10 : ℝ)) ≤ p := by
  have hpow : ∀ e : ℝ, 1 / 10 ≤ e →
      Real.exp (Real.log x ^ (1 / 10 : ℝ)) ≤ Real.exp (Real.log x ^ e) := fun e he =>
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL he)
  rcases hp with hp | ⟨i, hp⟩
  · obtain ⟨g, -, hpg⟩ := mem_biUnion.1 hp
    by_cases hg : g ∈ big
    · have := (mem_primesIcc.1 (hadm.2.2.2.2.2.2.2.1 g hg hpg)).2.1
      exact (hpow 0.39 (by norm_num)).trans this
    · exact (hpow 0.27 (by norm_num)).trans (mem_smallGroup_bounds hadm hg p hpg).2.1
  · exact (hpow (a i) (halo.trans (hin.2.1 i).1)).trans (OneSided.exp_le_of_mem_band hp)
end Erdos408.TwoSided.ConstHigh
end

section
namespace Erdos408.TwoSided.ConstHigh
open Finset MeasureTheory
theorem sum_cpow_eq_sum_Icc_ite (N: ℕ) (S: Finset ℕ) (hS: S ⊆ Icc 1 N) (c: ℕ → ℂ)
    (t : ℝ) : ∑ n ∈ S, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I) =
      ∑ n ∈ Icc 1 N, (if n ∈ S then c n else 0) * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
  classical
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]
theorem sum_norm_ite_sq (N: ℕ) (S: Finset ℕ) (hS: S ⊆ Icc 1 N) (c: ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, ‖if n ∈ S then c n else 0‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
  classical
  have : ∀ n, ‖if n ∈ S then c n else 0‖ ^ 2 = if n ∈ S then ‖c n‖ ^ 2 else 0 := by
    intro n
    split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]
theorem integral_norm_sum_cpow_sq_le (N: ℕ) (S: Finset ℕ) (hS: S ⊆ Icc 1 N) (c: ℕ → ℂ)
    (a b : ℝ) :
    ∫ t in a..b, ‖∑ n ∈ S, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
      (b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  classical
  simp_rw [sum_cpow_eq_sum_Icc_ite N S hS c]
  rw [← sum_norm_ite_sq N S hS c]
  exact OneSided.integral_norm_dirichlet_sq_le N _ a b
theorem integral_norm_add_sq_le {f g: ℝ → ℂ} (hf: Continuous f) (hg: Continuous g)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖f t + g t‖ ^ 2 ≤
      2 * (∫ t in a..b, ‖f t‖ ^ 2) + 2 * ∫ t in a..b, ‖g t‖ ^ 2 := by
  have h := integral_norm_sum_sq_le (Finset.univ : Finset (Fin 2)) (fun _ => 1)
    (fun _ _ => norm_one.le) ![f, g] (fun i _ => by fin_cases i <;> simpa) hab
  simpa [Fin.sum_univ_two, mul_add] using h
theorem exp_twist_eq_mod (h: ℤ) {k: ℕ} (hk: k ≠ 0) (m: ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (h * m / k : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (h * (m % k : ℕ) / k : ℝ)) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  obtain ⟨q, hq⟩ : ∃ q, q = m / k := ⟨_, rfl⟩
  have hm : (m : ℝ) = (m % k : ℕ) + k * q := by
    rw [hq]
    exact_mod_cast (Nat.mod_add_div m k).symm
  have hsplit : (h * m / k : ℝ) = (h * (m % k : ℕ) / k : ℝ) + ((h * q : ℤ) : ℝ) := by
    rw [hm]
    push_cast
    field_simp
  rw [hsplit, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_intCast]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((h * q : ℤ) : ℂ)) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h1, mul_one]
theorem exp_twist_eq_of_modEq (h: ℤ) {k: ℕ} (hk: k ≠ 0) {m m' : ℕ} (hm: m ≡ m' [MOD k]) :
    Complex.exp (2 * Real.pi * Complex.I * (h * m / k : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (h * m' / k : ℝ)) := by
  rw [exp_twist_eq_mod h hk m, exp_twist_eq_mod h hk m', hm]
theorem sum_Ioc_eq_sum_range {M: Type*} [AddCommMonoid M] (E: ℕ → ℕ) (hE: Monotone E)
    (f : ℕ → M) (I : ℕ) :
    ∑ m ∈ Ioc (E 0) (E I), f m = ∑ i ∈ range I, ∑ m ∈ Ioc (E i) (E (i + 1)), f m := by
  induction I with
  | zero => simp [Finset.Ioc_self]
  | succ I ih =>
      rw [Finset.sum_range_succ, ← ih,
        Finset.sum_Ioc_consecutive f (hE (Nat.zero_le I)) (hE (Nat.le_succ I))]
theorem norm_sub_le_of_iteratedDeriv_one {ψ: ℝ → ℂ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) {M : ℝ}
    (hM : ∀ y, ‖iteratedDeriv 1 ψ y‖ ≤ M) (y z : ℝ) : ‖ψ y - ψ z‖ ≤ M * |y - z| := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun w _ => hd w)
    (fun w _ => by rw [← iteratedDeriv_one]; exact hM w) (Set.mem_univ z) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using h
theorem integral_inv_sq_le {a b c: ℝ} (hab: a ≤ b) (hc: 0 < c)
    (h : ∀ t ∈ Set.Icc a b, c ≤ |t|) : ∫ t in a..b, (t ^ 2)⁻¹ ≤ 2 / c := by
  have hne : ∀ t ∈ Set.uIcc a b, t ≠ 0 := by
    intro t ht h0
    rw [Set.uIcc_of_le hab] at ht
    have := h t ht
    rw [h0, abs_zero] at this
    linarith
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) ((t ^ 2)⁻¹) t := by
    intro t ht
    have h1 := (hasDerivAt_inv (hne t ht)).neg
    rw [neg_neg] at h1
    exact h1
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable fun t ht =>
      ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 (hne t ht))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha := h a ⟨le_rfl, hab⟩
  have hb := h b ⟨hab, le_rfl⟩
  have hia : |a⁻¹| ≤ 1 / c := by
    rw [abs_inv, ← one_div]
    exact one_div_le_one_div_of_le hc ha
  have hib : |b⁻¹| ≤ 1 / c := by
    rw [abs_inv, ← one_div]
    exact one_div_le_one_div_of_le hc hb
  calc -b⁻¹ - -a⁻¹ ≤ |b⁻¹| + |a⁻¹| := by linarith [neg_abs_le b⁻¹, le_abs_self a⁻¹]
    _ ≤ 2 / c := by rw [show 2 / c = 1 / c + 1 / c by ring]; linarith
end Erdos408.TwoSided.ConstHigh
end

section
namespace Erdos408.TwoSided.ConstHigh
open Filter Finset IntegerKernel
theorem eventually_kernelGrowth (Cm C K: ℝ): ∀ᶠ L: ℝ in atTop,
    1 ≤ L ∧ |Cm| * Real.log L + Real.log 2 ≤ L ∧ 128 * Real.log 3 ≤ L / 2 ∧
      Real.log (|K| + 1) + |C| * (2 * Real.sqrt L) +
          (2 * L ^ (0.47 : ℝ) + |Cm| * Real.log L) / 128 ≤ L / 1000 ∧
      2 * L ^ (0.47 : ℝ) + |Cm| * Real.log L ≤ L / 4 := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_log_le_mul_rpow (b := 1) one_pos (ε := 1 / (8000 * (|Cm| + 1))) (by positivity),
    eventually_const_le_mul_rpow (Real.log 2) (b := 1) one_pos (ε := 1 / 2) (by norm_num),
    eventually_const_le_mul_rpow (256 * Real.log 3) (b := 1) one_pos (ε := 1) one_pos,
    eventually_const_le_mul_rpow (Real.log (|K| + 1)) (b := 1) one_pos (ε := 1 / 4000)
      (by norm_num),
    eventually_rpow_le_mul_rpow (a := 1 / 2) (b := 1) (by norm_num)
      (ε := 1 / (8000 * (|C| + 1))) (by positivity),
    eventually_rpow_le_mul_rpow (a := 0.47) (b := 1) (by norm_num) (ε := 1 / 64000)
      (by norm_num)] with L hL1 hlog h2 h3 hK hsqrt h47
  rw [Real.rpow_one] at hlog h2 h3 hK hsqrt h47
  have hL0 : 0 < L := by linarith
  have ha := abs_nonneg Cm
  have hc := abs_nonneg C
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hsq : Real.sqrt L = L ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow L
  have hCm : |Cm| * Real.log L ≤ L / 8000 := by
    have h := mul_le_mul_of_nonneg_left hlog ha
    have h' : |Cm| * (1 / (8000 * (|Cm| + 1)) * L) ≤ L / 8000 := by
      rw [show |Cm| * (1 / (8000 * (|Cm| + 1)) * L) = |Cm| / (|Cm| + 1) * (L / 8000) by
        field_simp]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).2 (by linarith))
    linarith
  have hCs : |C| * Real.sqrt L ≤ L / 8000 := by
    rw [hsq]
    have h := mul_le_mul_of_nonneg_left hsqrt hc
    have h' : |C| * (1 / (8000 * (|C| + 1)) * L) ≤ L / 8000 := by
      rw [show |C| * (1 / (8000 * (|C| + 1)) * L) = |C| / (|C| + 1) * (L / 8000) by
        field_simp]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).2 (by linarith))
    linarith
  refine ⟨hL1, by linarith, by linarith, by linarith, by linarith⟩
theorem eventually_kernel_saving (Cm C K: ℝ) (hC: 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ (H : ℝ) (k : ℕ) (u : ℝ),
      x ^ (99 / 100 : ℝ) * Real.exp (-(2 * Real.log x ^ (0.47 : ℝ))) ≤ H → 1 ≤ k →
      (k : ℝ) ≤ Real.log x ^ Cm → |u| ≤ x ^ 3 →
      3 ^ 128 ≤ H / k ∧
        K * Real.exp (C * Real.sqrt (Real.log (k * (|u| + 3)))) * (H / k) ^ (-(1 / 128 : ℝ)) ≤
          x ^ (-(1 / 150 : ℝ)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_kernelGrowth Cm C K),
    eventually_ge_atTop 2] with x hx hx2
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := hx
  intro H k u hH hk hkl hux
  set l := Real.log x with hl
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < l := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hloglog : 0 ≤ Real.log l := Real.log_nonneg hl1
  have hlogk : Real.log k ≤ |Cm| * Real.log l := by
    have := Real.log_le_log (by linarith) hkl
    rw [Real.log_rpow hl0] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hloglog)
  have hlogk0 : 0 ≤ Real.log k := Real.log_nonneg hk'
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hlogH : 99 / 100 * l - 2 * l ^ (0.47 : ℝ) ≤ Real.log H := by
    have := Real.log_le_log (by positivity) hH
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0, Real.log_exp] at this
    linarith
  set ℓ := Real.log (H / k) with hℓdef
  have hℓ : 99 / 100 * l - (2 * l ^ (0.47 : ℝ) + |Cm| * Real.log l) ≤ ℓ := by
    rw [hℓdef, Real.log_div hH0.ne' (by linarith)]
    linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · have h3 : (3 : ℝ) ^ 128 = Real.exp (128 * Real.log 3) := by
      rw [show (128 : ℝ) * Real.log 3 = Real.log (3 ^ 128) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [h3, ← Real.exp_log (by positivity : 0 < H / k)]
    exact Real.exp_le_exp.2 (by linarith)
  ·
    have hlogku : Real.log (k * (|u| + 3)) ≤ 4 * l := by
      have hx3 : |u| + 3 ≤ 2 * x ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hx2 3]
      calc Real.log (k * (|u| + 3)) = Real.log k + Real.log (|u| + 3) :=
            Real.log_mul (by linarith) (by positivity)
        _ ≤ |Cm| * Real.log l + Real.log (2 * x ^ 3) := by
            gcongr
        _ = |Cm| * Real.log l + Real.log 2 + 3 * l := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            push_cast
            ring
        _ ≤ 4 * l := by linarith
    have hE : C * Real.sqrt (Real.log (k * (|u| + 3))) ≤ |C| * (2 * Real.sqrt l) := by
      have : Real.sqrt (Real.log (k * (|u| + 3))) ≤ 2 * Real.sqrt l := by
        calc Real.sqrt (Real.log (k * (|u| + 3))) ≤ Real.sqrt (4 * l) :=
              Real.sqrt_le_sqrt hlogku
          _ = 2 * Real.sqrt l := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      rw [abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_left this hC
    have hR : (H / k) ^ (-(1 / 128 : ℝ)) = Real.exp (-(ℓ / 128)) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      congr 1
      ring
    have hKexp : K ≤ Real.exp (Real.log (|K| + 1)) := by
      rw [Real.exp_log (by positivity)]
      linarith [le_abs_self K]
    have hx150 : x ^ (-(1 / 150 : ℝ)) = Real.exp (-(l / 150)) := by
      rw [Real.rpow_def_of_pos hx0]
      congr 1
      ring
    rw [hR, hx150]
    calc K * Real.exp (C * Real.sqrt (Real.log (k * (|u| + 3)))) * Real.exp (-(ℓ / 128))
        ≤ Real.exp (Real.log (|K| + 1)) * Real.exp (|C| * (2 * Real.sqrt l)) *
            Real.exp (-(ℓ / 128)) := by
          gcongr
      _ = Real.exp (Real.log (|K| + 1) + |C| * (2 * Real.sqrt l) - ℓ / 128) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-(l / 150)) := Real.exp_le_exp.2 (by nlinarith)
theorem sum_divisors_mul_eq (A: ℕ → ℂ) (D F: Finset ℕ) (f: ℕ → ℂ)
    (hA : ∀ d, A d ≠ 0 → d ∈ D) (hF : ∀ n ∈ F, n ≠ 0) :
    ∑ n ∈ F, (∑ d ∈ n.divisors, A d) * f n = ∑ d ∈ D, A d * ∑ n ∈ F.filter (d ∣ ·), f n := by
  have h1 : ∀ n ∈ F, (∑ d ∈ n.divisors, A d) = ∑ d ∈ D, if d ∣ n then A d else 0 := by
    intro n hn
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset (fun d hd => ?_) fun d hdn hdD => ?_).symm
    · exact Nat.mem_divisors.2 ⟨(Finset.mem_filter.1 hd).2, hF n hn⟩
    · by_contra hAd
      exact hdD (Finset.mem_filter.2 ⟨hA d hAd, Nat.dvd_of_mem_divisors hdn⟩)
  rw [Finset.sum_congr rfl fun n hn => by rw [h1 n hn]]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
theorem filter_dvd_eq_image {d k e β lo hi: ℕ} (hd: 0 < d) (hde: d * e ≡ 1 [MOD k]) :
    ((Finset.Ioc lo hi).filter (· ≡ β [MOD k])).filter (d ∣ ·) =
      ((Finset.Ioc (lo / d) (hi / d)).filter (· ≡ e * β [MOD k])).image (d * ·) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨hlo, hhi⟩, hβ⟩, v, rfl⟩
    refine ⟨v, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · rw [Nat.div_lt_iff_lt_mul hd, mul_comm]
      exact hlo
    · rw [Nat.le_div_iff_mul_le hd, mul_comm]
      exact hhi
    · have h1 : d * e * v ≡ 1 * v [MOD k] := hde.mul_right v
      have h2 : e * (d * v) ≡ e * β [MOD k] := hβ.mul_left e
      rw [one_mul] at h1
      exact h1.symm.trans (by rw [show d * e * v = e * (d * v) by ring]; exact h2)
  · rintro ⟨v, ⟨⟨hlo, hhi⟩, hv⟩, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, v, rfl⟩
    · rw [Nat.div_lt_iff_lt_mul hd, mul_comm] at hlo
      exact hlo
    · rw [Nat.le_div_iff_mul_le hd, mul_comm] at hhi
      exact hhi
    · have h1 : d * v ≡ d * (e * β) [MOD k] := hv.mul_left d
      have h2 : d * e * β ≡ 1 * β [MOD k] := hde.mul_right β
      rw [one_mul] at h2
      exact h1.trans (by rw [show d * (e * β) = d * e * β by ring]; exact h2)
theorem exists_mul_modEq_one {d k: ℕ} (h: Nat.Coprime d k): ∃ e, d * e ≡ 1 [MOD k] := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · obtain ⟨e, -, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime h hk
    exact ⟨e, by rw [Nat.ModEq, he, Nat.mod_eq_of_lt hk]⟩
  · interval_cases k
    · exact ⟨1, by
        rw [Nat.coprime_zero_right] at h
        subst h
        rfl⟩
    · exact ⟨0, Nat.modEq_one⟩
theorem eventually_norm_modelProgression_Ioc_le (Cm C₈: ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (A : ℕ → ℂ) (R : ℝ) (k β lo hi : ℕ) (t : ℝ),
      (∀ d, A d ≠ 0 →
        1 ≤ d ∧ (d : ℝ) ≤ Real.exp (2 * Real.log x ^ (0.47 : ℝ)) ∧ Nat.Coprime d k) →
      ∑ d ∈ Finset.Icc 1 ⌊Real.exp (2 * Real.log x ^ (0.47 : ℝ))⌋₊, ‖A d‖ / d ≤
        Real.log x ^ C₈ →
      x ^ (99 / 100 : ℝ) ≤ R → R ≤ lo + 1 → (hi : ℝ) ≤ 2 * R → 1 ≤ k →
      (k : ℝ) ≤ Real.log x ^ Cm → 1 ≤ |t| → |t| ≤ x ^ 3 →
      ‖(R : ℂ)⁻¹ * ∑ n ∈ (Finset.Ioc lo hi).filter (· ≡ β [MOD k]),
          (∑ d ∈ n.divisors, A d) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤
        Real.log x ^ C₈ * (12 / |t| + x ^ (-(1 / 150 : ℝ))) := by
  obtain ⟨C, K, hC, hK, hbound⟩ := norm_sum_filter_modEq_le
  filter_upwards [eventually_kernel_saving Cm C K hC, eventually_gt_atTop 0] with x hsave hx0
  intro A R k β lo hi t hA hmass hR hRlo hhi hk hkl ht1 htx
  set E := Real.exp (2 * Real.log x ^ (0.47 : ℝ)) with hEdef
  set D := Finset.Icc 1 ⌊E⌋₊ with hD
  set F := (Finset.Ioc lo hi).filter (· ≡ β [MOD k]) with hF
  set ε := x ^ (-(1 / 150 : ℝ)) with hε
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hε0 : 0 ≤ ε := by positivity
  have hAD : ∀ d, A d ≠ 0 → d ∈ D := fun d hd =>
    Finset.mem_Icc.2 ⟨(hA d hd).1, Nat.le_floor (hA d hd).2.1⟩
  have hF0 : ∀ n ∈ F, n ≠ 0 := fun n hn => by
    have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hn).1).1
    omega
  rw [sum_divisors_mul_eq A D F _ hAD hF0]
  have hterm : ∀ d ∈ D, ‖A d * ∑ n ∈ F.filter (d ∣ ·), (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤
      ‖A d‖ / d * (R * (12 / |t| + ε)) := by
    intro d hdD
    by_cases hAd : A d = 0
    · rw [hAd, zero_mul, norm_zero, zero_div, zero_mul]
    obtain ⟨hd1, hdE, hcop⟩ := hA d hAd
    have hd0 : 0 < d := hd1
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
    obtain ⟨e, he⟩ := exists_mul_modEq_one hcop
    rw [hF, filter_dvd_eq_image hd0 he, Finset.sum_image fun v _ w _ h =>
      Nat.eq_of_mul_eq_mul_left hd0 h]
    simp_rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    rw [← Finset.mul_sum, norm_mul, norm_mul]
    set H := R / d with hH
    have hH0 : 0 < H := by positivity
    have hHx : x ^ (99 / 100 : ℝ) * Real.exp (-(2 * Real.log x ^ (0.47 : ℝ))) ≤ H := by
      rw [hH, le_div_iff₀ hd', Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
        div_le_iff₀ (Real.exp_pos _)]
      calc x ^ (99 / 100 : ℝ) * d ≤ R * E := mul_le_mul hR hdE hd'.le hR0.le
        _ = R * Real.exp (2 * Real.log x ^ (0.47 : ℝ)) := rfl
    obtain ⟨hHk, hsv⟩ := hsave H k t hHx hk hkl htx
    have hHA : H ≤ ((lo / d : ℕ) : ℝ) + 1 := by
      rw [hH, div_le_iff₀ hd']
      have : lo + 1 ≤ d * (lo / d + 1) := by
        have := Nat.lt_mul_div_succ lo hd0
        omega
      have h' : ((lo : ℝ) + 1) ≤ d * ((lo / d : ℕ) + 1) := by exact_mod_cast this
      linarith
    have hBH : ((hi / d : ℕ) : ℝ) ≤ 2 * H := by
      rw [hH, mul_div_assoc']
      exact (Nat.cast_div_le).trans (div_le_div_of_nonneg_right hhi hd'.le)
    have hb := hbound H (lo / d) (hi / d) k (e * β) t hHk hHA hBH hk ht1
    rw [inv_mul_le_iff₀ hH0] at hb
    have hdI : ‖(d : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ 1 := norm_natCast_cpow_I_mul_le t d
    have h12 : 12 / (1 + |t|) ≤ 12 / |t| :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hnorm : ‖∑ v ∈ (Finset.Ioc (lo / d) (hi / d)).filter (· ≡ e * β [MOD k]),
        (v : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ H * (12 / |t| + ε) :=
      hb.trans (mul_le_mul_of_nonneg_left (by linarith) hH0.le)
    calc ‖A d‖ * (‖(d : ℂ) ^ ((t : ℂ) * Complex.I)‖ *
          ‖∑ v ∈ (Finset.Ioc (lo / d) (hi / d)).filter (· ≡ e * β [MOD k]),
            (v : ℂ) ^ ((t : ℂ) * Complex.I)‖)
        ≤ ‖A d‖ * (1 * (H * (12 / |t| + ε))) := by gcongr
      _ = ‖A d‖ / d * (R * (12 / |t| + ε)) := by
          rw [hH]
          field_simp
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have hsum := norm_sum_le_of_le D hterm
  rw [← Finset.sum_mul] at hsum
  calc R⁻¹ * ‖∑ d ∈ D, A d * ∑ n ∈ F.filter (d ∣ ·), (n : ℂ) ^ ((t : ℂ) * Complex.I)‖
      ≤ R⁻¹ * ((∑ d ∈ D, ‖A d‖ / d) * (R * (12 / |t| + ε))) := by gcongr
    _ = (∑ d ∈ D, ‖A d‖ / d) * (12 / |t| + ε) := by field_simp
    _ ≤ Real.log x ^ C₈ * (12 / |t| + ε) := by gcongr
end Erdos408.TwoSided.ConstHigh
end

section
namespace Erdos408.TwoSided.ConstHigh
open Finset
noncomputable def grid (δ : ℝ) (i : ℕ) : ℕ :=
  ⌊Real.exp (i * δ)⌋₊
noncomputable def gridPiece (δ : ℝ) (i : ℕ) : Finset ℕ :=
  Ioc (grid δ i) (grid δ (i + 1))
noncomputable def twist (h : ℤ) (k m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h * m / k : ℝ))
section Boxes
variable (Y σ δ: ℝ) (h: ℤ) (k: ℕ) (Ps: Finset ℕ) (κ: ℂ) (H: ℕ → ℂ) (ψ: ℝ → ℂ)
noncomputable def boxPrimes (j : ℕ) : Finset ℕ :=
  (gridPiece δ j).filter (· ∈ Ps)
noncomputable def boxSum (j i : ℕ) (t : ℝ) : ℂ :=
  κ * (Y : ℂ)⁻¹ * ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i,
    ψ (((p * n : ℕ) : ℝ) / Y) * twist h k (p * n) * ((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I) *
      H n * ((p * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)
noncomputable def boxErr (j i : ℕ) (t : ℝ) : ℂ :=
  κ * (Y : ℂ)⁻¹ * ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i,
    (ψ (((p * n : ℕ) : ℝ) / Y) - ψ (Real.exp (j * δ) * Real.exp (i * δ) / Y)) *
      twist h k (p * n) * ((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I) * H n *
      ((p * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)
noncomputable def boxWeight (j i : ℕ) : ℂ :=
  κ * (Y : ℂ)⁻¹ * ψ (Real.exp (j * δ) * Real.exp (i * δ) / Y) *
    ((Real.exp (j * δ) * Real.exp (i * δ) : ℝ) : ℂ)
noncomputable def boxSmall (j β : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ boxPrimes δ Ps j,
    (((Real.exp (j * δ))⁻¹ : ℝ) : ℂ) * twist h k (p * β) * (p : ℂ) ^ ((σ : ℂ) * Complex.I) *
      (p : ℂ) ^ ((t : ℂ) * Complex.I)
noncomputable def boxResidual (G : ℕ → ℂ) (i β : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ (gridPiece δ i).filter (· ≡ β [MOD k]),
    (((Real.exp (i * δ))⁻¹ : ℝ) : ℂ) * G n * (n : ℂ) ^ ((σ : ℂ) * Complex.I) *
      (n : ℂ) ^ ((t : ℂ) * Complex.I)
end Boxes
theorem grid_zero (δ: ℝ): grid δ 0 = 1 := by
  simp [grid]
theorem grid_mono {δ: ℝ} (hδ: 0 ≤ δ): Monotone (grid δ) := fun i j hij =>
  Nat.floor_mono (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hδ))
theorem one_le_grid {δ: ℝ} (hδ: 0 ≤ δ) (i: ℕ): 1 ≤ grid δ i := by
  rw [← grid_zero δ]
  exact grid_mono hδ (Nat.zero_le i)
theorem mem_gridPiece {δ: ℝ} {i m: ℕ} (hm: m ∈ gridPiece δ i) :
    Real.exp (i * δ) < m ∧ (m : ℝ) ≤ Real.exp ((i + 1 : ℕ) * δ) := by
  rw [gridPiece, mem_Ioc, grid, grid] at hm
  exact ⟨(Nat.floor_lt (Real.exp_pos _).le).1 hm.1,
    (Nat.le_floor_iff (Real.exp_pos _).le).1 hm.2⟩
theorem gridPiece_pos {δ: ℝ} {i m: ℕ} (hm: m ∈ gridPiece δ i): m ≠ 0 := by
  have := (mem_gridPiece hm).1
  intro h0
  rw [h0, Nat.cast_zero] at this
  linarith [Real.exp_pos (i * δ)]
theorem gridPiece_subset_Icc (δ: ℝ) (i: ℕ): gridPiece δ i ⊆ Icc 1 (grid δ (i + 1)) := by
  intro m hm
  have h0 := gridPiece_pos hm
  rw [gridPiece, mem_Ioc] at hm
  exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 h0, hm.2⟩
theorem exp_sub_one_le_two_mul {δ: ℝ} (hδ0: 0 ≤ δ) (hδ: δ ≤ 1) :
    Real.exp δ - 1 ≤ 2 * δ := by
  have := Real.abs_exp_sub_one_le (x := δ) (by rw [abs_of_nonneg hδ0]; exact hδ)
  rw [abs_of_nonneg hδ0, abs_of_nonneg (by linarith [Real.add_one_le_exp δ])] at this
  exact this
theorem exp_succ_mul (δ: ℝ) (i: ℕ) :
    Real.exp ((i + 1 : ℕ) * δ) = Real.exp δ * Real.exp (i * δ) := by
  rw [← Real.exp_add]
  push_cast
  ring_nf
theorem grid_le (δ: ℝ) (i: ℕ): (grid δ i: ℝ) ≤ Real.exp (i * δ) :=
  Nat.floor_le (Real.exp_pos _).le
theorem grid_succ_le {δ: ℝ} (hδ0: 0 ≤ δ) (hδ: δ ≤ 1 / 2) (i: ℕ) :
    (grid δ (i + 1) : ℝ) ≤ 2 * Real.exp (i * δ) := by
  refine (grid_le δ (i + 1)).trans ?_
  rw [exp_succ_mul]
  have := exp_sub_one_le_two_mul hδ0 (by linarith)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
theorem card_gridPiece_le {δ: ℝ} (hδ0: 0 ≤ δ) (hδ: δ ≤ 1 / 2) {i: ℕ}
    (h1 : 1 ≤ δ * Real.exp (i * δ)) : ((gridPiece δ i).card : ℝ) ≤ 3 * δ * Real.exp (i * δ) := by
  rw [gridPiece, Nat.card_Ioc, Nat.cast_sub (grid_mono hδ0 (Nat.le_succ i))]
  have hlo : Real.exp (i * δ) < grid δ i + 1 := Nat.lt_floor_add_one _
  have hhi := grid_le δ (i + 1)
  rw [exp_succ_mul] at hhi
  have := exp_sub_one_le_two_mul hδ0 (by linarith)
  have h2 : (Real.exp δ - 1) * Real.exp (i * δ) ≤ 2 * δ * Real.exp (i * δ) :=
    mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  nlinarith
section Decomposition
variable {Y σ δ: ℝ} {h: ℤ} {k: ℕ} {Ps: Finset ℕ} {κ: ℂ} {H: ℕ → ℂ} {ψ: ℝ → ℂ}
set_option maxHeartbeats 800000 in
theorem twistedPoly_eq_sum_boxSum (hδ: 0 ≤ δ) (hψ: ∀ y, ψ y ≠ 0 → 1 ≤ y ∧ y ≤ 2)
    (hPs : ∀ p ∈ Ps, 2 ≤ p ∧ 2 * (p : ℝ) ≤ Y) {I : ℕ} (hI : 2 * Y ≤ grid δ I) (t : ℝ) :
    twistedPoly Y (fun w => ψ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * κ *
        ∑ p ∈ Ps.filter (· ∣ w), H (w / p)) h k t =
      ∑ j ∈ range I, ∑ i ∈ range I, boxSum Y σ δ h k Ps κ H ψ j i t := by
  set F : ℕ → ℕ → ℂ := fun p n =>
    ψ (((p * n : ℕ) : ℝ) / Y) * twist h k (p * n) * ((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I) *
      H n * ((p * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) with hF
  set F' : ℕ → ℕ → ℂ := fun w p =>
    ψ ((w : ℝ) / Y) * twist h k w * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * H (w / p) *
      (w : ℂ) ^ ((t : ℂ) * Complex.I) with hF'
  set G := grid δ I with hG
  have hgrid : ∀ g : ℕ → ℂ, ∑ m ∈ Ioc 1 G, g m = ∑ i ∈ range I, ∑ m ∈ gridPiece δ i, g m := by
    intro g
    rw [hG, ← grid_zero δ]
    exact sum_Ioc_eq_sum_range (grid δ) (grid_mono hδ) g I
  have hPsI : Ps ⊆ Ioc 1 G := by
    intro p hp
    obtain ⟨hp2, hpY⟩ := hPs p hp
    refine mem_Ioc.2 ⟨by omega, ?_⟩
    have : (p : ℝ) ≤ G := by nlinarith [show (2 : ℝ) ≤ p by exact_mod_cast hp2]
    exact_mod_cast this
  have hR : ∑ j ∈ range I, ∑ i ∈ range I, boxSum Y σ δ h k Ps κ H ψ j i t =
      κ * (Y : ℂ)⁻¹ * ∑ p ∈ Ps, ∑ n ∈ Ioc 1 G, F p n := by
    simp only [boxSum, ← mul_sum]
    apply congrArg (fun z : ℂ => (κ * (Y : ℂ)⁻¹) * z)
    show ∑ j ∈ range I, ∑ i ∈ range I, ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i, F p n =
      ∑ p ∈ Ps, ∑ n ∈ Ioc 1 G, F p n
    have h1 : ∀ j, ∑ i ∈ range I, ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i, F p n =
        ∑ p ∈ gridPiece δ j, if p ∈ Ps then ∑ n ∈ Ioc 1 G, F p n else 0 := by
      intro j
      rw [sum_comm, boxPrimes, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      rw [hgrid]
    simp_rw [h1]
    rw [← hgrid fun p => if p ∈ Ps then ∑ n ∈ Ioc 1 G, F p n else 0, sum_ite_mem,
      inter_eq_right.2 hPsI]
  rw [hR, twistedPoly]
  have hL : ∑ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ψ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * κ *
        (∑ p ∈ Ps.filter (· ∣ w), H (w / p)) *
        Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) *
        (w : ℂ) ^ ((t : ℂ) * Complex.I) =
      κ * ∑ p ∈ Ps, ∑ w ∈ (Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (p ∣ ·), F' w p := by
    have e1 : ∀ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ψ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * κ *
          (∑ p ∈ Ps.filter (· ∣ w), H (w / p)) *
          Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) *
          (w : ℂ) ^ ((t : ℂ) * Complex.I) = ∑ p ∈ Ps.filter (· ∣ w), κ * F' w p := by
      intro w _
      rw [mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      simp only [hF', twist]
      ring
    rw [sum_congr rfl e1, mul_sum]
    simp_rw [mul_sum]
    refine sum_comm' fun w p => ?_
    simp only [mem_filter]
    tauto
  rw [hL, ← mul_assoc, mul_comm ((Y : ℂ)⁻¹) κ]
  apply congrArg (fun z : ℂ => (κ * (Y : ℂ)⁻¹) * z)
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp2, hpY⟩ := hPs p hp
  have hp0 : 0 < p := by omega
  symm
  have hY0 : 0 < Y := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  refine sum_bij_ne_zero (fun n _ _ => p * n) ?_ ?_ ?_ ?_
  · intro n hn hF0
    have h0 : ψ (((p * n : ℕ) : ℝ) / Y) ≠ 0 := fun h0 => hF0 (by
      show ψ (((p * n : ℕ) : ℝ) / Y) * _ * _ * _ * _ = 0
      rw [h0]
      simp)
    obtain ⟨h1, h2⟩ := hψ _ h0
    rw [le_div_iff₀ hY0, one_mul] at h1
    rw [div_le_iff₀ hY0] at h2
    exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.ceil_le.2 h1, Nat.le_floor (by linarith)⟩,
      dvd_mul_right p n⟩
  · intro n₁ _ _ n₂ _ _ h12
    exact Nat.eq_of_mul_eq_mul_left hp0 h12
  · intro w hw hF0
    obtain ⟨hwI, hpw⟩ := mem_filter.1 hw
    obtain ⟨hw1, hw2⟩ := mem_Icc.1 hwI
    have hFw : F p (w / p) = F' w p := by simp only [hF, hF', Nat.mul_div_cancel' hpw]
    refine ⟨w / p, mem_Ioc.2 ⟨?_, ?_⟩, by rwa [hFw], Nat.mul_div_cancel' hpw⟩
    · have h2p : 2 * p ≤ w := by
        have : ((2 * p : ℕ) : ℝ) ≤ w := by
          push_cast
          exact hpY.trans ((Nat.le_ceil Y).trans (by exact_mod_cast hw1))
        exact_mod_cast this
      have : 2 ≤ w / p := (Nat.le_div_iff_mul_le hp0).2 (by linarith)
      omega
    · have hwG : w ≤ G := by
        have : (w : ℝ) ≤ G :=
          (show (w : ℝ) ≤ ⌊2 * Y⌋₊ by exact_mod_cast hw2).trans
            ((Nat.floor_le (by linarith)).trans hI)
        exact_mod_cast this
      exact (Nat.div_le_self w p).trans hwG
  · intro n _ _
    simp only [hF, hF', Nat.mul_div_cancel_left n hp0]
theorem boxResidual_add (G₁ G₂: ℕ → ℂ) (i β: ℕ) (t: ℝ) :
    boxResidual σ δ k (fun n => G₁ n + G₂ n) i β t =
      boxResidual σ δ k G₁ i β t + boxResidual σ δ k G₂ i β t := by
  simp only [boxResidual, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  ring
theorem boxSum_eq (hk: k ≠ 0) (j i: ℕ) (t: ℝ) :
    boxSum Y σ δ h k Ps κ H ψ j i t =
      boxWeight Y δ κ ψ j i * ∑ β ∈ range k,
          boxSmall σ δ h k Ps j β t * boxResidual σ δ k H i β t +
        boxErr Y σ δ h k Ps κ H ψ j i t := by
  set r := Real.exp (j * δ) * Real.exp (i * δ) with hr
  set X : ℕ → ℕ → ℂ := fun p β => twist h k (p * β) * (p : ℂ) ^ ((σ : ℂ) * Complex.I) *
    (p : ℂ) ^ ((t : ℂ) * Complex.I) with hX
  set Z : ℕ → ℂ := fun β => ∑ n ∈ (gridPiece δ i).filter (· ≡ β [MOD k]),
    H n * (n : ℂ) ^ ((σ : ℂ) * Complex.I) * (n : ℂ) ^ ((t : ℂ) * Complex.I) with hZ
  have hmain : boxSum Y σ δ h k Ps κ H ψ j i t - boxErr Y σ δ h k Ps κ H ψ j i t =
      κ * (Y : ℂ)⁻¹ * ψ (r / Y) * ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i,
        twist h k (p * n) * ((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I) * H n *
          ((p * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
    simp only [boxSum, boxErr, ← mul_sub, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun n _ => ?_
    ring
  have hsplit : ∀ p, ∑ n ∈ gridPiece δ i, twist h k (p * n) *
      ((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I) * H n *
        ((p * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) = ∑ β ∈ range k, X p β * Z β := by
    intro p
    rw [← sum_fiberwise_of_maps_to (g := (· % k)) (t := range k)
      (fun n _ => mem_range.2 (Nat.mod_lt n (Nat.pos_of_ne_zero hk)))]
    refine sum_congr rfl fun β hβ => ?_
    have hfilt : (gridPiece δ i).filter (fun n => n % k = β) =
        (gridPiece δ i).filter (· ≡ β [MOD k]) := by
      refine filter_congr fun n _ => ?_
      rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 hβ)]
    rw [hfilt]
    simp only [hZ, hX, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hnβ : n ≡ β [MOD k] := (mem_filter.1 hn).2
    have htw : twist h k (p * n) = twist h k (p * β) :=
      exp_twist_eq_of_modEq h hk (hnβ.mul_left p)
    rw [htw, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.natCast_mul_natCast_cpow]
    ring
  have hcorner : ∑ p ∈ boxPrimes δ Ps j, ∑ n ∈ gridPiece δ i,
      twist h k (p * n) * ((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I) * H n *
        ((p * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) =
      ∑ β ∈ range k, (∑ p ∈ boxPrimes δ Ps j, X p β) * Z β := by
    simp_rw [hsplit, sum_mul]
    exact sum_comm
  have hsmall : ∀ β, boxSmall σ δ h k Ps j β t =
      (((Real.exp (j * δ))⁻¹ : ℝ) : ℂ) * ∑ p ∈ boxPrimes δ Ps j, X p β := by
    intro β
    simp only [boxSmall, hX, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    ring
  have hres : ∀ β, boxResidual σ δ k H i β t = (((Real.exp (i * δ))⁻¹ : ℝ) : ℂ) * Z β := by
    intro β
    simp only [boxResidual, hZ, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  have hone : ((r : ℝ) : ℂ) * (((Real.exp (j * δ))⁻¹ : ℝ) : ℂ) *
      (((Real.exp (i * δ))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [hr]
    push_cast
    have h1 : (Real.exp (j * δ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have h2 : (Real.exp (i * δ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    field_simp
  rw [← sub_eq_iff_eq_add, hmain, hcorner, boxWeight, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hsmall, hres, ← hr]
  linear_combination (κ * (Y : ℂ)⁻¹ * ψ (r / Y) * ((∑ p ∈ boxPrimes δ Ps j, X p β) * Z β)) *
    hone.symm
theorem norm_twist (h: ℤ) (k m: ℕ): ‖twist h k m‖ = 1 := by
  rw [twist, show 2 * (Real.pi : ℂ) * Complex.I * ((h * m / k : ℝ) : ℂ) =
    ((2 * Real.pi * (h * m / k) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
theorem continuous_natCast_cpow {m: ℕ} (hm: m ≠ 0) :
    Continuous fun t : ℝ => (m : ℂ) ^ ((t : ℂ) * Complex.I) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hm))
theorem continuous_boxSmall (j β: ℕ): Continuous (boxSmall σ δ h k Ps j β) :=
  continuous_finsetSum _ fun _ hp => continuous_const.mul
    (continuous_natCast_cpow (gridPiece_pos (mem_filter.1 hp).1))
theorem continuous_boxResidual (G: ℕ → ℂ) (i β: ℕ) :
    Continuous (boxResidual σ δ k G i β) :=
  continuous_finsetSum _ fun _ hn => continuous_const.mul
    (continuous_natCast_cpow (gridPiece_pos (mem_filter.1 hn).1))
theorem continuous_boxSum (j i: ℕ): Continuous (boxSum Y σ δ h k Ps κ H ψ j i) := by
  refine continuous_const.mul (continuous_finsetSum _ fun p hp =>
    continuous_finsetSum _ fun n hn => continuous_const.mul (continuous_natCast_cpow ?_))
  exact Nat.mul_ne_zero (gridPiece_pos (mem_filter.1 hp).1) (gridPiece_pos hn)
theorem continuous_boxErr (j i: ℕ): Continuous (boxErr Y σ δ h k Ps κ H ψ j i) := by
  refine continuous_const.mul (continuous_finsetSum _ fun p hp =>
    continuous_finsetSum _ fun n hn => continuous_const.mul (continuous_natCast_cpow ?_))
  exact Nat.mul_ne_zero (gridPiece_pos (mem_filter.1 hp).1) (gridPiece_pos hn)
theorem norm_boxSmall_le (j β: ℕ) (t: ℝ) :
    ‖boxSmall σ δ h k Ps j β t‖ ≤ (boxPrimes δ Ps j).card * (Real.exp (j * δ))⁻¹ := by
  rw [boxSmall]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ boxPrimes δ Ps j, ‖(((Real.exp (j * δ))⁻¹ : ℝ) : ℂ) * twist h k (p * β) *
        (p : ℂ) ^ ((σ : ℂ) * Complex.I) * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖
      ≤ ∑ p ∈ boxPrimes δ Ps j, (Real.exp (j * δ))⁻¹ := by
        refine sum_le_sum fun p _ => ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_twist, mul_one,
          Real.norm_of_nonneg (by positivity)]
        have h1 := IntegerKernel.norm_natCast_cpow_I_mul_le σ p
        have h2 := IntegerKernel.norm_natCast_cpow_I_mul_le t p
        have h3 : 0 ≤ (Real.exp (j * δ))⁻¹ := by positivity
        calc (Real.exp (j * δ))⁻¹ * ‖(p : ℂ) ^ ((σ : ℂ) * Complex.I)‖ *
              ‖(p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ (Real.exp (j * δ))⁻¹ * 1 * 1 := by gcongr
          _ = (Real.exp (j * δ))⁻¹ := by ring
    _ = (boxPrimes δ Ps j).card * (Real.exp (j * δ))⁻¹ := by rw [sum_const, nsmul_eq_mul]
theorem corner_lt_mul {p n j i: ℕ} (hp: p ∈ gridPiece δ j) (hn: n ∈ gridPiece δ i) :
    Real.exp (j * δ) * Real.exp (i * δ) < (p * n : ℕ) ∧
      ((p * n : ℕ) : ℝ) ≤ Real.exp (2 * δ) * (Real.exp (j * δ) * Real.exp (i * δ)) := by
  obtain ⟨hp1, hp2⟩ := mem_gridPiece hp
  obtain ⟨hn1, hn2⟩ := mem_gridPiece hn
  push_cast
  refine ⟨mul_lt_mul'' hp1 hn1 (Real.exp_pos _).le (Real.exp_pos _).le, ?_⟩
  calc (p : ℝ) * n ≤ Real.exp ((j + 1 : ℕ) * δ) * Real.exp ((i + 1 : ℕ) * δ) :=
        mul_le_mul hp2 hn2 (by positivity) (by positivity)
    _ = Real.exp (2 * δ) * (Real.exp (j * δ) * Real.exp (i * δ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        push_cast
        ring_nf
theorem boxSum_eq_zero (hY: 0 < Y) (hδ: δ ≤ 1 / 2) (hψ: ∀ y, ψ y ≠ 0 → 1 ≤ y ∧ y ≤ 2)
    {j i : ℕ} (hji : boxPrimes δ Ps j = ∅ ∨ Real.exp (j * δ) * Real.exp (i * δ) < Y / 4 ∨
      2 * Y < Real.exp (j * δ) * Real.exp (i * δ)) (t : ℝ) :
    boxSum Y σ δ h k Ps κ H ψ j i t = 0 := by
  rw [boxSum]
  rcases hji with h0 | hji
  · rw [h0, sum_empty, mul_zero]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun p hp => sum_eq_zero fun n hn => ?_)
  obtain ⟨h1, h2⟩ := corner_lt_mul (mem_filter.1 hp).1 hn
  have he : Real.exp (2 * δ) ≤ 3 := by
    have := Real.exp_one_lt_d9
    have : Real.exp (2 * δ) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith
  have hψ0 : ψ (((p * n : ℕ) : ℝ) / Y) = 0 := by
    by_contra h0
    obtain ⟨h3, h4⟩ := hψ _ h0
    rw [le_div_iff₀ hY, one_mul] at h3
    rw [div_le_iff₀ hY] at h4
    rcases hji with hji | hji
    · have : Real.exp (2 * δ) * (Real.exp (j * δ) * Real.exp (i * δ)) ≤
          3 * (Real.exp (j * δ) * Real.exp (i * δ)) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      linarith
    · linarith
  rw [hψ0]
  ring
theorem norm_corner_sub_le (hY: 0 < Y) (hδ0: 0 ≤ δ) (hδ: δ ≤ 1 / 2)
    (hψ : ∀ y, ψ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) {M : ℝ}
    (hM : ∀ y, ‖iteratedDeriv 1 ψ y‖ ≤ M) {j i p n : ℕ} (hp : p ∈ gridPiece δ j)
    (hn : n ∈ gridPiece δ i) :
    ‖ψ (((p * n : ℕ) : ℝ) / Y) - ψ (Real.exp (j * δ) * Real.exp (i * δ) / Y)‖ ≤ 12 * δ * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set r := Real.exp (j * δ) * Real.exp (i * δ) with hr
  obtain ⟨h1, h2⟩ := corner_lt_mul hp hn
  rw [← hr] at h1 h2
  have hr0 : 0 < r := by positivity
  by_cases hz : ψ (((p * n : ℕ) : ℝ) / Y) = 0 ∧ ψ (r / Y) = 0
  · rw [hz.1, hz.2, sub_zero, norm_zero]
    positivity
  have hr2 : r ≤ 2 * Y := by
    rcases not_and_or.1 hz with h0 | h0
    · have := (hψ _ h0).2
      rw [div_le_iff₀ hY] at this
      linarith
    · have := (hψ _ h0).2
      rwa [div_le_iff₀ hY] at this
  have hexp : Real.exp (2 * δ) - 1 ≤ 4 * δ := by
    have := Real.abs_exp_sub_one_le (x := 2 * δ) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (show 0 ≤ 2 * δ by linarith),
      abs_of_nonneg (show 0 ≤ Real.exp (2 * δ) - 1 by linarith [Real.add_one_le_exp (2 * δ)])]
      at this
    linarith
  refine (norm_sub_le_of_iteratedDeriv_one hψd hM _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hY, abs_of_pos (by linarith)]
  calc M * ((((p * n : ℕ) : ℝ) - r) / Y) ≤ M * ((Real.exp (2 * δ) - 1) * r / Y) := by
        gcongr
        linarith
    _ ≤ M * (4 * δ * (2 * Y) / Y) := by
        gcongr
    _ = 8 * δ * M := by field_simp; ring
    _ ≤ 12 * δ * M := by nlinarith
theorem integral_boxErr_le {a b: ℝ} (hab: a ≤ b) (hY: 0 < Y) (hδ0: 0 ≤ δ) (hδ: δ ≤ 1 / 2)
    (hψ : ∀ y, ψ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) {M : ℝ}
    (hM : ∀ y, ‖iteratedDeriv 1 ψ y‖ ≤ M) {Kc Hc : ℝ} (hκ : ‖κ‖ ≤ Kc) (hH : ∀ n, ‖H n‖ ≤ Hc)
    (j i : ℕ) :
    ∫ t in a..b, ‖boxErr Y σ δ h k Ps κ H ψ j i t‖ ^ 2 ≤
      ((boxPrimes δ Ps j).card : ℝ) ^ 2 * ((b - a + 8 * grid δ (i + 1) *
        (1 + Real.log (grid δ (i + 1)))) * ((gridPiece δ i).card *
          (Kc * Y⁻¹ * (12 * δ * M) * Hc) ^ 2)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hKc : 0 ≤ Kc := (norm_nonneg _).trans hκ
  have hHc : 0 ≤ Hc := (norm_nonneg _).trans (hH 0)
  set s := boxPrimes δ Ps j with hs
  set N := grid δ (i + 1) with hN
  set c : ℕ → ℕ → ℂ := fun p n => κ * (Y : ℂ)⁻¹ *
    (ψ (((p * n : ℕ) : ℝ) / Y) - ψ (Real.exp (j * δ) * Real.exp (i * δ) / Y)) *
      twist h k (p * n) * ((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I) * H n with hc
  set c₀ := Kc * Y⁻¹ * (12 * δ * M) * Hc with hc₀
  have hrepr : ∀ t, boxErr Y σ δ h k Ps κ H ψ j i t = ∑ p ∈ s, (p : ℂ) ^ ((t : ℂ) * Complex.I) *
      ∑ n ∈ gridPiece δ i, c p n * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
    intro t
    simp only [boxErr, hs, mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun n _ => ?_
    have hcp : ((p * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) =
        (p : ℂ) ^ ((t : ℂ) * Complex.I) * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
      rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    rw [hcp, hc]
    ring
  have hcn : ∀ p ∈ s, ∀ n ∈ gridPiece δ i, ‖c p n‖ ≤ c₀ := by
    intro p hp n hn
    have hD := norm_corner_sub_le hY hδ0 hδ hψ hψd hM (mem_filter.1 hp).1 hn
    simp only [hc, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le, norm_twist,
      mul_one]
    have hcp : ‖((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I)‖ ≤ 1 :=
      IntegerKernel.norm_natCast_cpow_I_mul_le σ (p * n)
    calc ‖κ‖ * Y⁻¹ * ‖ψ (((p * n : ℕ) : ℝ) / Y) - ψ (Real.exp (j * δ) * Real.exp (i * δ) / Y)‖ *
          ‖((p * n : ℕ) : ℂ) ^ ((σ : ℂ) * Complex.I)‖ * ‖H n‖
        ≤ Kc * Y⁻¹ * (12 * δ * M) * 1 * Hc := by
          gcongr
          · exact hH n
      _ = c₀ := by rw [hc₀, mul_one]
  have hS : gridPiece δ i ⊆ Icc 1 N := gridPiece_subset_Icc δ i
  have hN0 : 0 ≤ b - a + 8 * N * (1 + Real.log N) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast one_le_grid hδ0 (i + 1)
    have := Real.log_nonneg this
    nlinarith
  simp_rw [hrepr]
  have hcont : ∀ p ∈ s, Continuous fun t : ℝ => (p : ℂ) ^ ((t : ℂ) * Complex.I) *
      ∑ n ∈ gridPiece δ i, c p n * (n : ℂ) ^ ((t : ℂ) * Complex.I) := fun p hp =>
    (continuous_natCast_cpow (gridPiece_pos (mem_filter.1 hp).1)).mul
      (continuous_sum_cpow (fun n hn => gridPiece_pos hn) _)
  have hCS := integral_norm_sum_sq_le s (fun _ => 1) (fun _ _ => norm_one.le) _ hcont hab
  simp only [one_mul] at hCS
  refine hCS.trans ?_
  have hper : ∀ p ∈ s, ∫ t in a..b, ‖(p : ℂ) ^ ((t : ℂ) * Complex.I) *
      ∑ n ∈ gridPiece δ i, c p n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
      (b - a + 8 * N * (1 + Real.log N)) * ((gridPiece δ i).card * c₀ ^ 2) := by
    intro p hp
    have hQ := integral_norm_sum_cpow_sq_le N (gridPiece δ i) hS (c p) a b
    refine le_trans (intervalIntegral.integral_mono_on hab ((hcont p hp).norm.pow 2
      |>.intervalIntegrable a b) ((continuous_sum_cpow (fun n hn => gridPiece_pos hn) _).norm.pow
        2 |>.intervalIntegrable a b) fun t _ => ?_) (hQ.trans ?_)
    · simp only [Pi.pow_apply]
      rw [norm_mul, mul_pow]
      have := IntegerKernel.norm_natCast_cpow_I_mul_le t p
      have h1 : ‖(p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg ((p : ℂ) ^ ((t : ℂ) * Complex.I))]
      have h0 := sq_nonneg ‖∑ n ∈ gridPiece δ i, c p n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖
      nlinarith
    · gcongr
      calc ∑ n ∈ gridPiece δ i, ‖c p n‖ ^ 2 ≤ ∑ n ∈ gridPiece δ i, c₀ ^ 2 :=
            sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hcn p hp n hn) 2
        _ = (gridPiece δ i).card * c₀ ^ 2 := by rw [sum_const, nsmul_eq_mul]
  calc (s.card : ℝ) * ∑ p ∈ s, ∫ t in a..b, ‖(p : ℂ) ^ ((t : ℂ) * Complex.I) *
        ∑ n ∈ gridPiece δ i, c p n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2
      ≤ s.card * ∑ p ∈ s, (b - a + 8 * N * (1 + Real.log N)) *
          ((gridPiece δ i).card * c₀ ^ 2) := by
        gcongr with p hp
        exact hper p hp
    _ = (s.card : ℝ) ^ 2 * ((b - a + 8 * N * (1 + Real.log N)) *
          ((gridPiece δ i).card * c₀ ^ 2)) := by
        rw [sum_const, nsmul_eq_mul]
        ring
theorem integral_corner_le {a b: ℝ} (hab: a ≤ b) (W: ℂ) (A B: ℕ → ℝ → ℂ)
    (hA : ∀ β, Continuous (A β)) (hB : ∀ β, Continuous (B β)) :
    ∫ t in a..b, ‖W * ∑ β ∈ range k, A β t * B β t‖ ^ 2 ≤
      ‖W‖ ^ 2 * (k * ∑ β ∈ range k, ∫ t in a..b, ‖A β t * B β t‖ ^ 2) := by
  have hW : ∀ t, ‖W * ∑ β ∈ range k, A β t * B β t‖ ^ 2 =
      ‖W‖ ^ 2 * ‖∑ β ∈ range k, A β t * B β t‖ ^ 2 := fun t => by rw [norm_mul, mul_pow]
  simp_rw [hW]
  rw [intervalIntegral.integral_const_mul]
  gcongr
  have := integral_norm_sum_sq_le (range k) (fun _ => 1) (fun _ _ => norm_one.le)
    (fun β t => A β t * B β t) (fun β _ => (hA β).mul (hB β)) hab
  simpa only [one_mul, card_range] using this
end Decomposition
end Erdos408.TwoSided.ConstHigh
end

section
namespace Erdos408.TwoSided.ConstHigh
open MeasureTheory
theorem integral_piece_le {a b c θ X Λ ε Amax Ord ME: ℝ} (hab: a ≤ b) (hc: 0 < c)
    (hca : ∀ t ∈ Set.Icc a b, c ≤ |t|) (hX : 0 < X) (hΛ : 0 ≤ Λ)
    {A B₀ B₁ : ℝ → ℂ} (hA : Continuous A) (hB₀ : Continuous B₀) (hB₁ : Continuous B₁)
    (hAmax : ∀ t, ‖A t‖ ≤ Amax) (hB₀pt : ∀ t ∈ Set.Icc a b, ‖B₀ t‖ ≤ Λ * (24 / |t| + ε))
    (hord : ∫ t in {t ∈ Set.Ioc a b | ‖A t‖ ≤ θ}, ‖A t * (B₀ t + B₁ t)‖ ^ 2 ≤ Ord)
    (𝒥 : Finset ℤ)
    (hbad : ∀ t ∈ Set.Ioc a b, θ < ‖A t‖ → X < |t| → ∃ j ∈ 𝒥, (j : ℝ) ≤ t ∧ t ≤ j + 1)
    (hME : ∫ t in a..b, ‖B₁ t‖ ^ 2 ≤ ME) :
    ∫ t in a..b, ‖A t * (B₀ t + B₁ t)‖ ^ 2 ≤
      Ord + 2 * Amax ^ 2 * (Λ ^ 2 * (2304 / c + 4 * ε ^ 2 * X) +
        𝒥.card * (Λ * (24 / X + ε)) ^ 2 + ME) := by
  set f : ℝ → ℝ := fun t => ‖A t * (B₀ t + B₁ t)‖ ^ 2 with hfdef
  set O : Set ℝ := {t | ‖A t‖ ≤ θ} with hOdef
  set Ms : Set ℝ := {t | |t| ≤ X} with hMsdef
  set BH : Set ℝ := {t | θ < ‖A t‖} ∩ {t | X < |t|} with hBHdef
  set G : ℝ := (Λ * (24 / X + ε)) ^ 2 with hGdef
  have hfc : Continuous f := (hA.mul (hB₀.add hB₁)).norm.pow 2
  have hOm : MeasurableSet O := measurableSet_le hA.norm.measurable measurable_const
  have hMm : MeasurableSet Ms := measurableSet_le continuous_abs.measurable measurable_const
  have hBHm : MeasurableSet BH := (measurableSet_lt measurable_const hA.norm.measurable).inter
    (measurableSet_lt measurable_const continuous_abs.measurable)
  have hAm0 : 0 ≤ Amax := (norm_nonneg _).trans (hAmax 0)
  have hne : ∀ t ∈ Set.Icc a b, t ≠ 0 := fun t ht h0 => by
    have := hca t ht
    rw [h0, abs_zero] at this
    linarith
  have hpt : ∀ t ∈ Set.Ioc a b, f t ≤ O.indicator f t + 2 * Amax ^ 2 *
      (1152 * Λ ^ 2 * (t ^ 2)⁻¹ + Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t +
        BH.indicator (fun _ => G) t + ‖B₁ t‖ ^ 2) := by
    intro t ht
    have htI : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
    have ht0 := hne t htI
    have hct := hca t htI
    have hat : 0 < |t| := abs_pos.2 ht0
    have hsq : (t ^ 2)⁻¹ = (|t|⁻¹) ^ 2 := by rw [inv_pow, sq_abs]
    have hi1 : 0 ≤ Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t :=
      Set.indicator_nonneg (fun _ _ => by positivity) t
    have hi2 : 0 ≤ BH.indicator (fun _ => G) t := Set.indicator_nonneg (fun _ _ => by positivity) t
    have hB1 : 0 ≤ ‖B₁ t‖ ^ 2 := by positivity
    have ht2 : 0 ≤ (t ^ 2)⁻¹ := by positivity
    by_cases hO : t ∈ O
    · rw [Set.indicator_of_mem hO]
      have : 0 ≤ 2 * Amax ^ 2 * (1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
          Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t +
          ‖B₁ t‖ ^ 2) := by positivity
      linarith
    rw [Set.indicator_of_notMem hO, zero_add]
    have hAθ : θ < ‖A t‖ := lt_of_not_ge hO
    have hB0 : ‖B₀ t‖ ^ 2 ≤ 1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
        Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t := by
      have hb := hB₀pt t htI
      by_cases hM : t ∈ Ms
      · rw [Set.indicator_of_mem hM]
        have hsq' : ‖B₀ t‖ ^ 2 ≤ (Λ * (24 / |t| + ε)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
        have h24 : (Λ * (24 / |t| + ε)) ^ 2 ≤ 1152 * Λ ^ 2 * (t ^ 2)⁻¹ + 2 * Λ ^ 2 * ε ^ 2 := by
          rw [hsq, div_eq_mul_inv]
          nlinarith [sq_nonneg (24 * |t|⁻¹ - ε), sq_nonneg Λ]
        linarith
      · have hXt : X < |t| := lt_of_not_ge hM
        rw [Set.indicator_of_mem (show t ∈ BH from ⟨hAθ, hXt⟩)]
        have h1 : Λ * (24 / |t| + ε) ≤ Λ * (24 / X + ε) := by
          gcongr
        have hsq' : ‖B₀ t‖ ^ 2 ≤ G := pow_le_pow_left₀ (norm_nonneg _) (hb.trans h1) 2
        have : 0 ≤ 1152 * Λ ^ 2 * (t ^ 2)⁻¹ := by positivity
        linarith
    have hA2 : ‖A t‖ ^ 2 ≤ Amax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hAmax t) 2
    have hadd : ‖B₀ t + B₁ t‖ ^ 2 ≤ 2 * (‖B₀ t‖ ^ 2 + ‖B₁ t‖ ^ 2) := by
      have := norm_add_le (B₀ t) (B₁ t)
      nlinarith [sq_nonneg (‖B₀ t‖ - ‖B₁ t‖), norm_nonneg (B₀ t + B₁ t),
        pow_le_pow_left₀ (norm_nonneg _) this 2]
    calc f t = ‖A t‖ ^ 2 * ‖B₀ t + B₁ t‖ ^ 2 := by rw [hfdef]; simp only; rw [norm_mul, mul_pow]
      _ ≤ Amax ^ 2 * (2 * (‖B₀ t‖ ^ 2 + ‖B₁ t‖ ^ 2)) :=
          mul_le_mul hA2 hadd (by positivity) (by positivity)
      _ ≤ 2 * Amax ^ 2 * (1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
          Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t +
          ‖B₁ t‖ ^ 2) := by nlinarith [sq_nonneg Amax]
  have hIoc : MeasurableSet (Set.Ioc a b) := measurableSet_Ioc
  have hint : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g (Set.Ioc a b) :=
    fun g hg => (hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h1 : IntegrableOn (O.indicator f) (Set.Ioc a b) := (hint f hfc).indicator hOm
  have h2 : IntegrableOn (fun t : ℝ => 1152 * Λ ^ 2 * (t ^ 2)⁻¹) (Set.Ioc a b) := by
    refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).mono_set Set.Ioc_subset_Icc_self
    exact (continuousAt_const.mul ((continuous_pow 2).continuousAt.inv₀
      (pow_ne_zero 2 (hne t ht)))).continuousWithinAt
  have h3 : IntegrableOn (Ms.indicator fun _ => 2 * Λ ^ 2 * ε ^ 2) (Set.Ioc a b) :=
    (hint _ continuous_const).indicator hMm
  have h4 : IntegrableOn (BH.indicator fun _ => G) (Set.Ioc a b) :=
    (hint _ continuous_const).indicator hBHm
  have h5 : IntegrableOn (fun t => ‖B₁ t‖ ^ 2) (Set.Ioc a b) := hint _ (hB₁.norm.pow 2)
  have h23 : IntegrableOn (fun t : ℝ => 1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
      Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t) (Set.Ioc a b) := h2.add h3
  have h234 : IntegrableOn (fun t : ℝ => 1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
      Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t)
      (Set.Ioc a b) := h23.add h4
  have h2345 : IntegrableOn (fun t : ℝ => 1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
      Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t +
      ‖B₁ t‖ ^ 2) (Set.Ioc a b) := h234.add h5
  have hg : IntegrableOn (fun t : ℝ => 2 * Amax ^ 2 * (1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
      Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t +
      ‖B₁ t‖ ^ 2)) (Set.Ioc a b) := h2345.const_mul _
  have hmono : ∫ t in Set.Ioc a b, f t ≤ ∫ t in Set.Ioc a b, (O.indicator f t + 2 * Amax ^ 2 *
      (1152 * Λ ^ 2 * (t ^ 2)⁻¹ + Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t +
        BH.indicator (fun _ => G) t + ‖B₁ t‖ ^ 2)) :=
    setIntegral_mono_on (hint f hfc) (h1.add hg) hIoc hpt
  rw [integral_add h1 hg, integral_const_mul, integral_add h234 h5, integral_add h23 h4,
    integral_add h2 h3, setIntegral_indicator hOm, setIntegral_indicator hMm,
    setIntegral_indicator hBHm, setIntegral_const, setIntegral_const, integral_const_mul]
    at hmono
  rw [intervalIntegral.integral_of_le hab]
  have hO' : ∫ t in Set.Ioc a b ∩ O, f t ≤ Ord := hord
  have hinv : ∫ t in Set.Ioc a b, (t ^ 2)⁻¹ ≤ 2 / c := by
    rw [← intervalIntegral.integral_of_le hab]
    exact integral_inv_sq_le hab hc hca
  have hMvol : volume.real (Set.Ioc a b ∩ Ms) ≤ 2 * X := by
    calc volume.real (Set.Ioc a b ∩ Ms) ≤ volume.real (Set.Icc (-X) X) :=
          measureReal_mono (fun t ht => abs_le.1 ht.2)
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      _ = 2 * X := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hBHvol : volume.real (Set.Ioc a b ∩ BH) ≤ 𝒥.card := by
    have hsub : Set.Ioc a b ∩ BH ⊆ ⋃ j ∈ 𝒥, Set.Icc (j : ℝ) (j + 1) := by
      intro t ⟨ht, hθ, hXt⟩
      obtain ⟨j, hj, h1, h2⟩ := hbad t ht hθ hXt
      exact Set.mem_biUnion hj ⟨h1, h2⟩
    have hle : volume (Set.Ioc a b ∩ BH) ≤ 𝒥.card := by
      calc volume (Set.Ioc a b ∩ BH) ≤ volume (⋃ j ∈ 𝒥, Set.Icc (j : ℝ) (j + 1)) :=
            measure_mono hsub
        _ ≤ ∑ j ∈ 𝒥, volume (Set.Icc (j : ℝ) (j + 1)) := measure_biUnion_finset_le _ _
        _ = 𝒥.card := by simp [Real.volume_Icc]
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa using hle)
  have hB1' : ∫ t in Set.Ioc a b, ‖B₁ t‖ ^ 2 ≤ ME := by
    rw [← intervalIntegral.integral_of_le hab]
    exact hME
  have hG0 : 0 ≤ G := by positivity
  have hm1 : 0 ≤ 2 * Λ ^ 2 * ε ^ 2 := by positivity
  have hm2 : 0 ≤ 1152 * Λ ^ 2 := by positivity
  have hA2 : 0 ≤ 2 * Amax ^ 2 := by positivity
  simp only [smul_eq_mul] at hmono
  refine hmono.trans ?_
  have key : 1152 * Λ ^ 2 * (∫ t in Set.Ioc a b, (t ^ 2)⁻¹) +
      volume.real (Set.Ioc a b ∩ Ms) * (2 * Λ ^ 2 * ε ^ 2) +
      volume.real (Set.Ioc a b ∩ BH) * G + ∫ t in Set.Ioc a b, ‖B₁ t‖ ^ 2 ≤
      Λ ^ 2 * (2304 / c + 4 * ε ^ 2 * X) + 𝒥.card * G + ME := by
    have e1 : 1152 * Λ ^ 2 * (∫ t in Set.Ioc a b, (t ^ 2)⁻¹) ≤ 1152 * Λ ^ 2 * (2 / c) :=
      mul_le_mul_of_nonneg_left hinv hm2
    have e2 : volume.real (Set.Ioc a b ∩ Ms) * (2 * Λ ^ 2 * ε ^ 2) ≤
        2 * X * (2 * Λ ^ 2 * ε ^ 2) := mul_le_mul_of_nonneg_right hMvol hm1
    have e3 : volume.real (Set.Ioc a b ∩ BH) * G ≤ 𝒥.card * G :=
      mul_le_mul_of_nonneg_right hBHvol hG0
    have e4 : 1152 * Λ ^ 2 * (2 / c) + 2 * X * (2 * Λ ^ 2 * ε ^ 2) =
        Λ ^ 2 * (2304 / c + 4 * ε ^ 2 * X) := by ring
    linarith
  have := mul_le_mul_of_nonneg_left key hA2
  linarith
end Erdos408.TwoSided.ConstHigh
end

section
namespace Erdos408.TwoSided.ConstHigh
open Finset MeasureTheory
noncomputable def classBound (x δ θ c C₈ CNN Nexp JB Hc : ℝ) : ℝ :=
  θ ^ 2 * ((17 + 48 * Real.log x) * (3 * δ * Hc ^ 2)) + 2 * (3 * δ) ^ 2 *
    ((Real.log x ^ C₈) ^ 2 * (2304 / c + 4 * (x ^ (-(1 / 150 : ℝ))) ^ 2 * x ^ (1 / 300 : ℝ)) +
      JB * (Real.log x ^ C₈ * (24 / x ^ (1 / 300 : ℝ) + x ^ (-(1 / 150 : ℝ)))) ^ 2 +
      (17 + 48 * Real.log x) * (CNN * Real.log x ^ (-Nexp)))
noncomputable def errBound (x δ Kc M Hc : ℝ) : ℝ :=
  3888 * δ ^ 5 * Kc ^ 2 * M ^ 2 * Hc ^ 2 * (66 + 192 * Real.log x)
noncomputable def boxBound (x δ θ c C₈ CNN Nexp JB Hc Kc M₀ M₁ : ℝ) (k : ℕ) : ℝ :=
  2 * ((2 * Kc * M₀) ^ 2 * (k * (k * classBound x δ θ c C₈ CNN Nexp JB Hc))) +
    2 * errBound x δ Kc M₁ Hc
theorem classBound_nonneg {x δ θ c C₈ CNN Nexp JB Hc: ℝ} (hx: 1 ≤ x) (hδ: 0 ≤ δ)
    (hc : 0 < c) (hCNN : 0 ≤ CNN) (hJB : 0 ≤ JB) :
    0 ≤ classBound x δ θ c C₈ CNN Nexp JB Hc := by
  have hL := Real.log_nonneg hx
  have h1 : 0 ≤ 17 + 48 * Real.log x := by linarith
  have h2 : 0 ≤ CNN * Real.log x ^ (-Nexp) := mul_nonneg hCNN (Real.rpow_nonneg hL _)
  have h3 : 0 ≤ JB * (Real.log x ^ C₈ * (24 / x ^ (1 / 300 : ℝ) + x ^ (-(1 / 150 : ℝ)))) ^ 2 :=
    mul_nonneg hJB (sq_nonneg _)
  have h4 : 0 ≤ (Real.log x ^ C₈) ^ 2 * (2304 / c + 4 * (x ^ (-(1 / 150 : ℝ))) ^ 2 *
      x ^ (1 / 300 : ℝ)) := by
    have : 0 ≤ x ^ (1 / 300 : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  have h5 : 0 ≤ θ ^ 2 * ((17 + 48 * Real.log x) * (3 * δ * Hc ^ 2)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg h1 (by positivity))
  have h6 : 0 ≤ (17 + 48 * Real.log x) * (CNN * Real.log x ^ (-Nexp)) := mul_nonneg h1 h2
  rw [classBound]
  have : 0 ≤ 2 * (3 * δ) ^ 2 := by positivity
  have := mul_nonneg this (add_nonneg (add_nonneg h4 h3) h6)
  linarith
theorem errBound_nonneg {x δ Kc M Hc: ℝ} (hx: 1 ≤ x) (hδ: 0 ≤ δ) :
    0 ≤ errBound x δ Kc M Hc := by
  have hL := Real.log_nonneg hx
  rw [errBound]
  have h1 : 0 ≤ 66 + 192 * Real.log x := by linarith
  have h2 : 0 ≤ 3888 * δ ^ 5 * Kc ^ 2 * M ^ 2 * Hc ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hδ 5))
      (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  exact mul_nonneg h2 h1
section Fixed
variable {x Y σ δ θ T₀ c a b C₈ CNN Nexp JB Hc: ℝ} {h: ℤ} {k: ℕ} {Ps: Finset ℕ}
  {H A₀ : ℕ → ℂ}
theorem boxPrimes_scale (hδ0: 0 ≤ δ) (hδ: δ ≤ 1 / 2)
    (hPs : ∀ p ∈ Ps, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    {j : ℕ} (hs : (boxPrimes δ Ps j).Nonempty) :
    Real.exp (Real.log x ^ (0.27 : ℝ)) / 2 ≤ Real.exp (j * δ) ∧
      Real.exp (j * δ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) := by
  obtain ⟨p₀, hp₀⟩ := hs
  obtain ⟨hp₀j, hp₀P⟩ := mem_filter.1 hp₀
  obtain ⟨-, hp₀lo, hp₀hi⟩ := hPs p₀ hp₀P
  obtain ⟨hp₁, hp₂⟩ := mem_gridPiece hp₀j
  rw [exp_succ_mul] at hp₂
  have heδ : Real.exp δ ≤ 2 := by linarith [exp_sub_one_le_two_mul hδ0 (by linarith)]
  have : (p₀ : ℝ) ≤ 2 * Real.exp (j * δ) :=
    hp₂.trans (mul_le_mul_of_nonneg_right heδ (Real.exp_pos _).le)
  constructor <;> linarith
theorem card_boxPrimes_le (hδ0: 0 ≤ δ) (hδ: δ ≤ 1 / 2)
    (hPs : ∀ p ∈ Ps, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    (hδx : 1 ≤ δ * (Real.exp (Real.log x ^ (0.27 : ℝ)) / 2))
    {j : ℕ} (hs : (boxPrimes δ Ps j).Nonempty) :
    ((boxPrimes δ Ps j).card : ℝ) ≤ 3 * δ * Real.exp (j * δ) := by
  refine (show ((boxPrimes δ Ps j).card : ℝ) ≤ (gridPiece δ j).card by
    exact_mod_cast card_filter_le _ _).trans (card_gridPiece_le hδ0 hδ ?_)
  exact hδx.trans (mul_le_mul_of_nonneg_left (boxPrimes_scale hδ0 hδ hPs hs).1 hδ0)
theorem norm_boxSmall_le_three (hδ0: 0 ≤ δ) (hδ: δ ≤ 1 / 2)
    (hPs : ∀ p ∈ Ps, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    (hδx : 1 ≤ δ * (Real.exp (Real.log x ^ (0.27 : ℝ)) / 2))
    {j : ℕ} (hs : (boxPrimes δ Ps j).Nonempty) (β : ℕ) (t : ℝ) :
    ‖boxSmall σ δ h k Ps j β t‖ ≤ 3 * δ := by
  refine (norm_boxSmall_le j β t).trans ?_
  have h1 := card_boxPrimes_le hδ0 hδ hPs hδx hs
  have h2 : 0 < Real.exp (j * δ) := Real.exp_pos _
  calc ((boxPrimes δ Ps j).card : ℝ) * (Real.exp (j * δ))⁻¹
      ≤ 3 * δ * Real.exp (j * δ) * (Real.exp (j * δ))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 h2.le)
    _ = 3 * δ := by field_simp
theorem length_factor_le (hδ0: 0 ≤ δ) (hδ: δ ≤ 1 / 2) (hba: b - a ≤ T₀) {i: ℕ}
    (hT : T₀ ≤ Real.exp (i * δ))
    (hix : 2 * Real.exp (i * δ) ≤ x ^ 3) :
    b - a + 8 * grid δ (i + 1) * (1 + Real.log (grid δ (i + 1))) ≤
      Real.exp (i * δ) * (17 + 48 * Real.log x) := by
  have hN2 : (grid δ (i + 1) : ℝ) ≤ 2 * Real.exp (i * δ) := grid_succ_le hδ0 hδ i
  have hN1 : (1 : ℝ) ≤ grid δ (i + 1) := by exact_mod_cast one_le_grid hδ0 (i + 1)
  have hlogN : Real.log (grid δ (i + 1)) ≤ 3 * Real.log x := by
    calc Real.log (grid δ (i + 1)) ≤ Real.log (x ^ 3) :=
          Real.log_le_log (by linarith) (hN2.trans hix)
      _ = 3 * Real.log x := by rw [Real.log_pow]; push_cast; ring
  have hlog0 := Real.log_nonneg hN1
  have h1 : 8 * (grid δ (i + 1) : ℝ) * (1 + Real.log (grid δ (i + 1))) ≤
      8 * (2 * Real.exp (i * δ)) * (1 + 3 * Real.log x) := by
    gcongr
  have h2 : 8 * (2 * Real.exp (i * δ)) * (1 + 3 * Real.log x) + Real.exp (i * δ) =
      Real.exp (i * δ) * (17 + 48 * Real.log x) := by ring
  linarith
theorem norm_boxResidual_model_le
    (hE10 : ∀ (R : ℝ) (β lo hi : ℕ) (u : ℝ), x ^ (99 / 100 : ℝ) ≤ R → R ≤ lo + 1 →
      (hi : ℝ) ≤ 2 * R → 1 ≤ |u| → |u| ≤ x ^ 3 →
      ‖(R : ℂ)⁻¹ * ∑ n ∈ (Finset.Ioc lo hi).filter (· ≡ β [MOD k]),
          (∑ d ∈ n.divisors, A₀ d) * (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤
        Real.log x ^ C₈ * (12 / |u| + x ^ (-(1 / 150 : ℝ))))
    (hx : 1 ≤ x) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hc : 2 ≤ c) (hσ : |σ| ≤ c / 2)
    (hT₀ : 2 * T₀ ≤ x ^ 3) {i : ℕ} (hi : x ^ (99 / 100 : ℝ) ≤ Real.exp (i * δ)) (β : ℕ) {t : ℝ}
    (ht : c ≤ |t|)
    (ht' : |t| ≤ T₀) :
    ‖boxResidual σ δ k (fun n => ∑ d ∈ n.divisors, A₀ d) i β t‖ ≤
      Real.log x ^ C₈ * (24 / |t| + x ^ (-(1 / 150 : ℝ))) := by
  have hrepr : boxResidual σ δ k (fun n => ∑ d ∈ n.divisors, A₀ d) i β t =
      ((Real.exp (i * δ) : ℝ) : ℂ)⁻¹ * ∑ n ∈ (Finset.Ioc (grid δ i) (grid δ (i + 1))).filter
        (· ≡ β [MOD k]), (∑ d ∈ n.divisors, A₀ d) *
          (n : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I) := by
    rw [boxResidual, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast gridPiece_pos (mem_filter.1 hn).1
    rw [show ((t + σ : ℝ) : ℂ) * Complex.I = (σ : ℂ) * Complex.I + (t : ℂ) * Complex.I by
      push_cast; ring, Complex.cpow_add _ _ hn0, Complex.ofReal_inv]
    ring
  have hσt : |σ| ≤ |t| / 2 := by linarith
  have hts : |t| / 2 ≤ |t + σ| := by
    have := abs_add_le (t + σ) (-σ)
    rw [add_neg_cancel_right, abs_neg] at this
    linarith
  have hts1 : 1 ≤ |t + σ| := by linarith
  have hts2 : |t + σ| ≤ x ^ 3 := by
    have := abs_add_le t σ
    linarith [abs_nonneg t]
  rw [hrepr]
  refine (hE10 (Real.exp (i * δ)) β (grid δ i) (grid δ (i + 1)) (t + σ) hi
    (Nat.lt_floor_add_one _).le (grid_succ_le hδ0 hδ i) hts1 hts2).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Real.log_nonneg hx) _)
  gcongr ?_ + _
  have ht0 : 0 < |t| := by linarith
  rw [div_le_div_iff₀ (by linarith) ht0]
  linarith
open scoped Classical in
theorem exists_mem_exceptional {θ' : ℝ} (A: ℝ → ℂ) {P: ℝ} {s: Finset ℕ} {coeff: ℕ → ℂ}
    (hA : ∀ t, A t = (P : ℂ)⁻¹ * ∑ p ∈ s, coeff p * (p : ℂ) ^ ((t : ℂ) * Complex.I))
    (hint : ∀ t ∈ Set.Icc a b, |t| ≤ T₀) :
    ∀ t ∈ Set.Ioc a b, θ' < ‖A t‖ → ∃ j ∈ (Finset.Icc (-⌈T₀⌉ - 1) ⌈T₀⌉).filter fun j : ℤ =>
      ∃ t : ℝ, (j : ℝ) ≤ t ∧ t ≤ j + 1 ∧ |t| ≤ T₀ ∧
        θ' < ‖(P : ℂ)⁻¹ * ∑ p ∈ s, coeff p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖,
      (j : ℝ) ≤ t ∧ t ≤ j + 1 := by
  intro t ht hθ
  have htT := hint t (Set.Ioc_subset_Icc_self ht)
  have hfl := Int.floor_le t
  have hfl' := Int.lt_floor_add_one t
  refine ⟨⌊t⌋, mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, t, hfl, hfl'.le, htT, by rwa [← hA]⟩,
    hfl, hfl'.le⟩
  · have h1 : -(T₀ : ℝ) ≤ t := by linarith [neg_abs_le t]
    have h2 : (-⌈T₀⌉ - 1 : ℤ) ≤ ⌊t⌋ := by
      have : ((-⌈T₀⌉ - 1 : ℤ) : ℝ) < ⌊t⌋ + 1 := by
        push_cast
        linarith [Int.le_ceil T₀]
      exact_mod_cast (show ((-⌈T₀⌉ - 1 : ℤ) : ℝ) ≤ ⌊t⌋ by
        have h3 : (-⌈T₀⌉ - 1 : ℤ) < ⌊t⌋ + 1 := by exact_mod_cast this
        exact_mod_cast Int.lt_add_one_iff.1 h3)
    exact h2
  · have : (⌊t⌋ : ℝ) ≤ ⌈T₀⌉ := by linarith [le_abs_self t, Int.le_ceil T₀]
    exact_mod_cast this
theorem setIntegral_boxOrdinary_le
    (hOrd : ∀ (s : Finset ℕ) (cs : ℕ → ℂ) (N : ℕ) (cq : ℕ → ℂ) {a b θ : ℝ}, a ≤ b →
      ∫ t in {t ∈ Set.Ioc a b | ‖∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ θ},
          ‖(∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)) *
            ∑ n ∈ Finset.Icc 1 N, cq n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
        θ ^ 2 * ((b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ Finset.Icc 1 N, ‖cq n‖ ^ 2))
    (hab : a ≤ b) (hH : ∀ n, ‖H n‖ ≤ Hc) {j i β : ℕ}
    (hfac : b - a + 8 * grid δ (i + 1) * (1 + Real.log (grid δ (i + 1))) ≤
      Real.exp (i * δ) * (17 + 48 * Real.log x))
    (hfac0 : 0 ≤ b - a + 8 * grid δ (i + 1) * (1 + Real.log (grid δ (i + 1))))
    (hcS : (((gridPiece δ i).filter (· ≡ β [MOD k])).card : ℝ) ≤ 3 * δ * Real.exp (i * δ)) :
    ∫ t in {t ∈ Set.Ioc a b | ‖boxSmall σ δ h k Ps j β t‖ ≤ θ},
        ‖boxSmall σ δ h k Ps j β t * boxResidual σ δ k H i β t‖ ^ 2 ≤
      θ ^ 2 * ((17 + 48 * Real.log x) * (3 * δ * Hc ^ 2)) := by
  set S := (gridPiece δ i).filter (· ≡ β [MOD k]) with hS
  set N := grid δ (i + 1) with hN
  set ei := Real.exp (i * δ) with hei
  have hei0 : 0 < ei := Real.exp_pos _
  have hSN : S ⊆ Icc 1 N := (filter_subset _ _).trans (gridPiece_subset_Icc δ i)
  set c : ℕ → ℂ := fun n => ((ei⁻¹ : ℝ) : ℂ) * H n * (n : ℂ) ^ ((σ : ℂ) * Complex.I) with hc
  set cq : ℕ → ℂ := fun n => if n ∈ S then c n else 0 with hcq
  set cs : ℕ → ℂ := fun p => (((Real.exp (j * δ))⁻¹ : ℝ) : ℂ) * twist h k (p * β) *
    (p : ℂ) ^ ((σ : ℂ) * Complex.I) with hcs
  have hB : ∀ t, boxResidual σ δ k H i β t =
      ∑ n ∈ Icc 1 N, cq n * (n : ℂ) ^ ((t : ℂ) * Complex.I) := fun t => by
    rw [boxResidual]
    exact sum_cpow_eq_sum_Icc_ite N S hSN c t
  have hA : ∀ t, boxSmall σ δ h k Ps j β t =
      ∑ p ∈ boxPrimes δ Ps j, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I) := fun t => rfl
  simp_rw [hA, hB]
  refine (hOrd (boxPrimes δ Ps j) cs N cq hab).trans ?_
  have hcn : ∑ n ∈ Icc 1 N, ‖cq n‖ ^ 2 ≤ S.card * (ei⁻¹ * Hc) ^ 2 := by
    rw [hcq, sum_norm_ite_sq N S hSN c]
    calc ∑ n ∈ S, ‖c n‖ ^ 2 ≤ ∑ n ∈ S, (ei⁻¹ * Hc) ^ 2 := by
          refine sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [hc]
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hei0.le)]
          have h1 := IntegerKernel.norm_natCast_cpow_I_mul_le σ n
          have h2 : 0 ≤ ei⁻¹ := inv_nonneg.2 hei0.le
          calc ei⁻¹ * ‖H n‖ * ‖(n : ℂ) ^ ((σ : ℂ) * Complex.I)‖ ≤ ei⁻¹ * Hc * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hH n) h2) h1 (norm_nonneg _)
                  (mul_nonneg h2 ((norm_nonneg _).trans (hH n)))
            _ = ei⁻¹ * Hc := mul_one _
      _ = S.card * (ei⁻¹ * Hc) ^ 2 := by rw [sum_const, nsmul_eq_mul]
  have hθ : 0 ≤ θ ^ 2 := sq_nonneg θ
  refine mul_le_mul_of_nonneg_left ?_ hθ
  calc (b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ Icc 1 N, ‖cq n‖ ^ 2
      ≤ (ei * (17 + 48 * Real.log x)) * (3 * δ * ei * (ei⁻¹ * Hc) ^ 2) := by
        refine mul_le_mul hfac (hcn.trans ?_) (sum_nonneg fun _ _ => sq_nonneg _)
          (le_trans hfac0 hfac)
        exact mul_le_mul_of_nonneg_right hcS (sq_nonneg _)
    _ = (17 + 48 * Real.log x) * (3 * δ * Hc ^ 2) := by
        field_simp
end Fixed
end Erdos408.TwoSided.ConstHigh
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
