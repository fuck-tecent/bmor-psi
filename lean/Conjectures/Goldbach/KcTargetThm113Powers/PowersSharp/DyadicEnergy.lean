import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.Endpoint
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.EnergyInterpolation

noncomputable section
open Classical Finset KcThm26 KcThm26.MinRed
namespace GoldbachPowers113.Endpoint

def marked (N k m : ℕ) (lam : ℕ → ℝ) (c : ℕ) : Prop :=
  ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSet N k lam i).powersetCard m) ∧
    c = ∏ i, ∏ p ∈ S i, p

def window (j Y : ℕ) (tag : ℕ → Prop) : Finset ℕ :=
  (Icc 1 (8*2^j*Y)).filter (fun c => tag c ∧ 2^j*Y ≤ 2*c)

def shellMass (N k m : ℕ) (lam : ℕ → ℝ) (Y j : ℕ) : ℝ :=
  ((m.factorial:ℝ)^k/(Vmass N k lam)^m) *
    ∑ c ∈ window j Y (marked N k m lam), 1/(c:ℝ)

/-- All dyadic endpoint windows together have normalized reciprocal mass at most six. -/
theorem shellMass_sum_le {N k m Y : ℕ} {lam : ℕ → ℝ} (J : Finset ℕ)
    (hY : 0 < Y) (hV : 0 < Vmass N k lam)
    (hd : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j)) :
    ∑ j ∈ J, shellMass N k m lam Y j ≤ 6 := by
  let κ := (m.factorial:ℝ)^k/(Vmass N k lam)^m
  let Q := ∑ j ∈ J, 8*2^j*Y
  let C := (Icc 1 Q).filter (marked N k m lam)
  have hκ : 0 ≤ κ := div_nonneg (by positivity) (pow_nonneg hV.le _)
  have hnorm : κ * ∑ c ∈ C, 1/(c:ℝ) ≤ 1 := by
    dsimp only [κ,C]; rw [div_mul_eq_mul_div,div_le_one (pow_pos hV m)]
    exact prodCard_sum_inv_le (m := m) (M := Q) hd
  have htotal : (∑ j ∈ J, ∑ c ∈ window j Y (marked N k m lam), 1/(c:ℝ)) ≤
      6 * ∑ c ∈ C, 1/(c:ℝ) := by
    apply le_trans _ (sum_dyadic_mass_le J C Y hY (fun c => 1/(c:ℝ)) (fun c _ => by positivity))
    apply sum_le_sum
    intro j hj
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro c hc
    obtain ⟨hc',ht,hl⟩ := mem_filter.mp hc
    obtain ⟨h1,hu⟩ := mem_Icc.mp hc'
    have hQ : 8*2^j*Y ≤ Q := single_le_sum (f := fun j => 8*2^j*Y) (fun _ _ => Nat.zero_le _) hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,hu.trans hQ⟩,ht⟩,hl,by
      nlinarith only [hu]⟩
  change (∑ j ∈ J, κ * ∑ c ∈ window j Y (marked N k m lam), 1/(c:ℝ)) ≤ 6
  rw [← mul_sum]
  calc κ * _ ≤ κ * (6 * ∑ c ∈ C, 1/(c:ℝ)) := mul_le_mul_of_nonneg_left htotal hκ
    _ = 6 * (κ * ∑ c ∈ C, 1/(c:ℝ)) := by ring
    _ ≤ 6 := by linarith only [hnorm]

theorem holder_shellMass {N k m Y R : ℕ} {lam : ℕ → ℝ} (J : Finset ℕ)
    (hY : 0 < Y) (hV : 0 < Vmass N k lam) (hR : 1 ≤ R)
    (hd : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j)) :
    (∑ j ∈ J, (shellMass N k m lam Y j)^(1-1/(2*(R:ℝ)))) ≤ 6 * (J.card:ℝ)^(1/(2*(R:ℝ))) := by
  let s := shellMass N k m lam Y
  have hs : ∀ j ∈ J, 0 ≤ s j := by
    intro j _; dsimp [s,shellMass]; exact mul_nonneg (div_nonneg (by positivity) (pow_nonneg hV.le _))
      (sum_nonneg fun _ _ => by positivity)
  have h := holder_sum_rpow J s (fun _ => (1:ℝ)) hs (fun _ _ => zero_le_one) hR
  simp only [Real.one_rpow,mul_one,sum_const,nsmul_eq_mul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have ht : 0 ≤ 1-1/(2*(R:ℝ)) := by
    have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
    have ht : 1/(2*(R:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  refine (Real.rpow_le_rpow (sum_nonneg hs) (shellMass_sum_le J hY hV hd) ht).trans ?_
  calc (6:ℝ) ^ (1-1/(2*(R:ℝ))) ≤ 6^(1:ℝ) :=
         Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self 1 (by positivity))
    _ = 6 := Real.rpow_one _

end GoldbachPowers113.Endpoint
