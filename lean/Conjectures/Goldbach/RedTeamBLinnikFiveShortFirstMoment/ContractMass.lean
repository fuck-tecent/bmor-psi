import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractMeans

/-! Retention of the Hellinger mass after clipping small activities on either side. -/

noncomputable section
open Classical Finset
open scoped BigOperators
namespace Five.Contract

variable {X ι A B : Type} [Fintype ι] [Fintype A] [Fintype B]
  {Z : X → ℝ} {GA : Tri A → Prop} {GB : Tri B → Prop}

private theorem aux_mass (hZ : ∀ x, 0 ≤ Z x) (x y : X)
    (hA : 0.99999 ≤ prob GA) (hB : 0.99999 ≤ prob GB) :
    0.9999 * (Z x * Z y) - 0.00000001 * (Z x + Z y) ≤
      𝔼 s, 𝔼 r, if ok Z GB x r ∧ ok Z GA y s then Z x * Z y else 0 := by
  have hx := hZ x
  have hy := hZ y
  have hn : 0 ≤ 𝔼 s, 𝔼 r, if ok Z GB x r ∧ ok Z GA y s then Z x * Z y else 0 :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => by split <;> positivity
  by_cases ht : 0.00000001 ≤ Z x
  · by_cases hu : 0.00000001 ≤ Z y
    · have h : 0.9999 ≤ prob GA * prob GB :=
        le_trans (by norm_num : (0.9999:ℝ) ≤ 0.99999 * 0.99999)
          (mul_le_mul hA hB (by norm_num) (by linarith))
      calc
        _ ≤ prob GA * prob GB * (Z x * Z y) :=
          (sub_le_self _ (by positivity)).trans
            (mul_le_mul_of_nonneg_right h (by positivity))
        _ = _ := by
          unfold prob
          rw [Fintype.expect_mul_expect]
          simp_rw [expect_mul]
          apply expect_congr rfl
          intro s _
          apply expect_congr rfl
          intro r _
          by_cases hs : GA s <;> by_cases hr : GB r <;> simp [ok, ht, hu, hs, hr]
    · apply le_trans _ hn
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hu) hx]
  · apply le_trans _ hn
    nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge ht) hy]

private theorem remove_small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0.9999 * Real.sqrt (x * y) - 0.0001 * (x + y + 1) ≤
    (0.9999 * (x * y) - 0.00000001 * (x + y)) / Real.sqrt (x * y) ∨
    0.9999 * Real.sqrt (x * y) - 0.0001 * (x + y + 1) ≤ 0 := by
  by_cases h : 0.0001 ≤ Real.sqrt (x*y)
  · left
    refine (le_div_iff₀ (show 0 < Real.sqrt (x*y) by linarith)).mpr ?_
    nlinarith [Real.sq_sqrt (mul_nonneg hx hy),
      mul_le_mul_of_nonneg_right h (add_nonneg hx hy)]
  · right
    linarith

variable [AddCommGroup X] [Nonempty ι] {v : ι → X} {n : X}

private theorem base_mass (hZ : ∀ x, 0 ≤ Z x) (t : X)
    (hA : 0.99999 ≤ prob GA) (hB : 0.99999 ≤ prob GB) :
    0.9999 * Real.sqrt (d2 Z v t * d3 Z v (n-t)) -
      0.0001 * (d2 Z v t + d3 Z v (n-t) + 1) ≤
      𝔼 a, 𝔼 b, 𝔼 c, 𝔼 s, 𝔼 r, weight Z v n GA GB t a b c s r := by
  have hx : 0 ≤ d2 Z v t := expect_nonneg fun _ _ => hZ _
  have hy : 0 ≤ d3 Z v (n-t) :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => hZ _
  rcases remove_small hx hy with hu | hu
  · refine hu.trans ?_
    let q := Real.sqrt (d2 Z v t * d3 Z v (n-t))
    calc
      _ = 𝔼 a, 𝔼 b, 𝔼 c,
          (0.9999 * (Z (t-v a) * Z (n-t-v b-v c)) -
            0.00000001 * (Z (t-v a) + Z (n-t-v b-v c))) / q := by
          simp_rw [← expect_div, expect_sub_distrib, ← mul_expect, expect_add_distrib,
            Fintype.expect_const, ← expect_mul]
          rfl
      _ ≤ _ := by
        apply expect_le_expect
        intro a _
        apply expect_le_expect
        intro b _
        apply expect_le_expect
        intro c _
        have h := div_le_div_of_nonneg_right
          (aux_mass hZ (t-v a) (n-t-v b-v c) hA hB) (show 0 ≤ q from Real.sqrt_nonneg _)
        simp_rw [expect_div, ite_div, zero_div] at h
        exact h
  · exact hu.trans (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        weight_nonneg hZ _ _ _ _ _ _)

variable [Fintype X]
theorem mass (hZ : ∀ x, 0 ≤ Z x) (hm : (𝔼 x, Z x) = 1)
    (hhel : 0.9497 ≤ 𝔼 t, Real.sqrt (d2 Z v t * d3 Z v (n-t)))
    (hA : 0.99999 ≤ prob GA) (hB : 0.99999 ≤ prob GB) :
    0.949 ≤ 𝔼 t, 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 s, 𝔼 r, weight Z v n GA GB t a b c s r
    := by
  have h := expect_le_expect (s := univ)
    (fun t _ => base_mass (n := n) (v := v) hZ t hA hB)
  refine le_trans ?_ h
  rw [expect_sub_distrib, ← mul_expect, ← mul_expect, expect_add_distrib,
    expect_add_distrib, mean_d2, mean_d3, hm, Fintype.expect_const]
  linarith

end Five.Contract
