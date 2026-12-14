import Conjectures.Goldbach.Anon07Local.Orth333

noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform ComplexConjugate
namespace Sq333

theorem Utop : Tendsto U atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
theorem U2 (X : ℕ) (h : 1 < X) : U X ≤ U (2*X) := by
  have pos : (1:ℝ) < X := by exact_mod_cast h
  exact log_le_log (log_pos pos) (log_le_log (by positivity) (by push_cast; linarith))

theorem ctrl6 {t X Y a b w : ℝ} (ht : 2 ≤ t) (hx : 0 < X) (hy : 0 < Y)
    (hxy : X ≤ 4*Y^2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ X/t^20 ∨ b ≤ (2*X)/t^20) :
    t^4 * Y^3 * (a*w*b) ≤ (a^2+b^2)*Y^4 + X*w^6 := by
  have ht0 : 0 < t := by linarith
  have l : (a^2 * b^2) * t^40 ≤ (a^2+b^2)*(2*X)^2 := by
    rcases h with h|h
    · have r : a*t^20 ≤ 2*X := (le_div_iff₀ (by positivity)).mp h |>.trans (by linarith)
      calc
        _ = b^2 * (a*t^20)^2 := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (sq_nonneg _)
    · have r := (le_div_iff₀ (by positivity : 0 < t^20)).mp h
      calc
        _ = a^2 * (b*t^20)^2 := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
  let M := (a^2+b^2)*Y^4 + X*w^6
  have H : (a^2+b^2)*Y^4 ≤ M := le_add_of_nonneg_right (by positivity)
  have H' : X*w^6 ≤ M := le_add_of_nonneg_left (by positivity)
  have hm : 0 ≤ M := le_trans (by positivity) H
  have h16 : (16:ℝ) ≤ t^16 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ht 16)
    norm_num
  apply le_of_pow_le_pow_left₀ (n:=6) (by norm_num) hm
  apply le_of_mul_le_mul_right _ (show 0 < Y^2*t^16 by positivity)
  calc
    _ = ((a^2*b^2)*t^40) * (a^2)^2 * (b^2)^2 * Y^20 * w^6 := by ring
    _ ≤ ((a^2+b^2)*(2*X)^2) * (a^2+b^2)^2 * (a^2+b^2)^2 * Y^20 * w^6 := by
      gcongr
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    _ = ((a^2+b^2)*Y^4)^5 * (X*w^6) * (4*X) := by ring
    _ ≤ M^5 * M * (4*(4*Y^2)) := by gcongr
    _ ≤ M^6 * (Y^2*t^16) := by
      rw [show M^5 * M * (4*(4*Y^2)) = M^6 * (Y^2*16) by ring]
      gcongr

def Minor : Prop := ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ, 1 / R X ≤ |a| → |a| ≤ 1/2 →
      ‖F (P a) X b‖ ≤ (X : ℝ) / U X ^ (20 : ℕ)
def Sixth : Prop := ∃ K : ℝ, 0 < K ∧ ∀ Y : ℕ, 1 ≤ Y →
      (∫ u in (0:ℝ)..1, ‖W Y u‖ ^ 6) ≤ K * (Y : ℝ) ^ 4

theorem minor_pair (hm : Minor) (hs : Sixth) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ,
      (1/R X ≤ |a| ∨ 1/R X ≤ |b|) → |a| ≤ 1/2 → |b| ≤ 1/2 →
      ‖∑ z ∈ rect X, P a z.1 * P b (z.1 + z.2^2)‖ ≤
        C * X * X.sqrt / (U X)^4 := by
  obtain ⟨K,hK,hs⟩ := hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  refine ⟨3+K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (1:ℕ), Utop.eventually_ge_atTop 2]
    with X h1 hX ht
  intro a b h ha hb
  have ht0 : 0 < U X := by linarith
  have hX' : 0 < (X:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hX
  have hY : 1 ≤ X.sqrt := by rw [Nat.le_sqrt]; omega
  have hY' : (0:ℝ) < X.sqrt := by exact_mod_cast hY
  have xy : (X:ℝ) ≤ 4*(X.sqrt:ℝ)^2 := by
    have hlt := Nat.lt_succ_sqrt X
    exact_mod_cast (show X ≤ 4*X.sqrt^2 by nlinarith [Nat.pow_lt_pow_left (show 0 < X.sqrt by omega) (by decide : (2:ℕ) ≠ 0)])
  let A := F (P a) X
  let B := F (P (-b)) (2*X)
  let D := W X.sqrt
  have ca : Continuous A := cF _ _
  have cb : Continuous B := cF _ _
  have cd : Continuous D := cW _
  have low (u : ℝ) : ‖A u‖ ≤ X/(U X)^20 ∨ ‖B u‖ ≤ (2*X)/(U X)^20 := by
    rcases h with h|h
    · exact Or.inl (hN X h1 a u h ha)
    right
    have hu := U2 X hX
    have hr : 0 < R X := by unfold R; positivity
    have hr' : R X ≤ R (2*X) := Real.rpow_le_rpow ht0.le hu (by norm_num)
    have h₀ := hN (2*X) (by omega) (-b) u
      (by rw [abs_neg]; exact (one_div_le_one_div_of_le hr hr').trans h) (by rw [abs_neg]; exact hb)
    apply h₀.trans
    push_cast
    gcongr
  have leg : ∀ u : ℝ,
      (U X)^4 * (X.sqrt:ℝ)^3 * ‖A u * D u * conj (B u)‖ ≤
        (‖A u‖^2 + ‖B u‖^2) * (X.sqrt:ℝ)^4 + (X:ℝ) * ‖D u‖^6 := by
    intro u
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact ctrl6 ht hX' hY' xy (norm_nonneg _) (norm_nonneg _) (low u)
  have e1 : IntervalIntegrable (fun u => ‖A u‖^2) volume 0 1 :=
    (ca.norm.pow 2).intervalIntegrable _ _
  have e2 : IntervalIntegrable (fun u => ‖B u‖^2) volume 0 1 :=
    (cb.norm.pow 2).intervalIntegrable _ _
  have e3 : IntervalIntegrable (fun u => (X:ℝ)*‖D u‖^6) volume 0 1 :=
    (continuous_const.mul (cd.norm.pow 6)).intervalIntegrable _ _
  have e4 : IntervalIntegrable (fun u => (‖A u‖^2 + ‖B u‖^2) * (X.sqrt:ℝ)^4) volume 0 1 :=
    (e1.add e2).mul_const _
  rw [← shift333, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (X.sqrt:ℝ)^3 by positivity)
  rw [show ∀ k : ℝ, (X.sqrt:ℝ)^3 * (k * U X^4) = U X^4 * (X.sqrt:ℝ)^3 * k from by intro k;ring]
  calc
    _ ≤ (U X)^4 * (X.sqrt:ℝ)^3 * ∫ u in (0:ℝ)..1, ‖A u * D u * conj (B u)‖ :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by norm_num)) (by positivity)
    _ ≤ ∫ u in (0:ℝ)..1, ((‖A u‖^2 + ‖B u‖^2) * (X.sqrt:ℝ)^4 + (X:ℝ) * ‖D u‖^6) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _) (e4.add e3) (fun u _ => leg u)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add e4 e3, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_add e1 e2, intervalIntegral.integral_const_mul]
      dsimp only [A,B,D]
      rw [penergy, penergy]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left (hs _ hY) hX'.le]

end Sq333
end
