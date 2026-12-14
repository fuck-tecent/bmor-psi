import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.TDEstimates
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.TDIntervals

section
noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem chain {F G H : Bool → ℕ → ℕ → ℝ}
    (h : Tiny (fun b T m => F b T m - G b T m))
    (g : Tiny (fun b T m => G b T m - H b T m)) :
    Tiny (fun b T m => F b T m - H b T m) := by
  intro A hA
  obtain ⟨B,hB,hF⟩ := h A hA
  obtain ⟨D,hD,hG⟩ := g A hA
  refine ⟨B + D, by positivity, ?_⟩
  filter_upwards [hF,hG] with T hf hg
  intro b m hv
  rw [add_mul]
  exact (abs_sub_le _ (G b T m) _).trans (add_le_add (hf b m hv) (hg b m hv))

private theorem hyp_est : PBound (fun b T m => target b T m - allPart b T m) := by
  have h := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 0.45)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, h.bound (by norm_num : (0:ℝ) < 1/2)] with T ht hl
  intro b m hv
  have ht' : (2 : ℝ) ≤ T := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < T := by linarith
  have hsq : (T.sqrt : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (Nat.cast_nonneg T.sqrt)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_sqrt'.mp (le_refl T.sqrt)))
  simp only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hl
  have hh : Real.log (2 * T : ℝ) ≤ (T : ℝ) ^ (0.45 : ℝ) := by
    rw [Real.log_mul (by norm_num) ht0.ne']
    linarith [Real.log_le_log (by norm_num) ht', le_abs_self (Real.log (T:ℝ))]
  refine (hyp b T m hv).trans ?_
  exact (mul_le_mul hsq hh (Real.log_nonneg (by linarith)) (by positivity)).trans_eq
    (by rw [← Real.rpow_add ht0]; norm_num)

theorem integrated (C β : ℝ) (hc : Tendsto cf atTop (nhds C))
    (hb : Tendsto bf atTop (nhds β)) :
    Tiny (fun b T m => target b T m - mp C β m T) := by
  have h1 : Tiny (fun b T m => allPart b T m - exactPart b T m) := nonunit
  have h2 := delta_sum band_sum point_error rect_bound inv_sum pay
  have h3 := tiny_of_pbound (principal_est mass_est inv_sum)
  have h4 := tiny_of_pbound (main_est C β hc hb)
  exact chain (tiny_of_pbound hyp_est) (chain h1 (chain h2 (chain h3 h4)))

end TDiv
end
end

section
noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem compare_cost (A : ℝ) (hA : 0 < A) (T : ℕ) (X : ℝ)
    (ht : 2 ≤ T) (hX : (T : ℝ) ≤ X) (hx : X ≤ 3 * T) :
    cost T A ≤ (3:ℝ)^A * (X / Real.log X ^ A) := by
  have ht' : (2:ℝ) ≤ T := by exact_mod_cast ht
  have ht0 : (1:ℝ) < T := by linarith
  have hx0 : 1 < X := by linarith
  have h3 : X ≤ (T:ℝ)^3 := by
    calc
      X ≤ 3 * (T:ℝ) := hx
      _ ≤ (T:ℝ)^2 * T := by
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  have hl := Real.log_le_log (zero_lt_one.trans hx0) h3
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hTlog := Real.log_pos ht0
  have hXlog := Real.log_pos hx0
  have hm := Real.rpow_le_rpow hXlog.le hl hA.le
  rw [Real.mul_rpow (by norm_num) hTlog.le] at hm
  rw [cost, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ X * ((3:ℝ)^A * Real.log T ^ A) := mul_le_mul hX hm (by positivity) (by linarith)
    _ = _ := by ring

private theorem real_floor (X : ℝ) (a : ℕ) (hX : 4 ≤ X) (ha : 1 ≤ a)
    (haX : (a : ℝ) ≤ X / 2) :
    ∃ T : ℕ, 2 ≤ T ∧ a ≤ T ∧ ⌊X⌋₊ = a + T ∧ (T : ℝ) ≤ X - a ∧
      X - a ≤ T + (1 : ℝ) ∧ X ≤ 3 * T := by
  let T := ⌊X⌋₊ - a
  have hf : a + a ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hg : a + 2 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
  have haT : ⌊X⌋₊ = a + T := by omega
  have ht : a ≤ T := by omega
  have hl := Nat.floor_le (show 0 ≤ X by linarith)
  have hu := Nat.lt_floor_add_one X
  rw [haT, Nat.cast_add] at hl hu
  have ht' : (a:ℝ) ≤ T := by exact_mod_cast ht
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  exact ⟨T, by omega, ht, haT, by linarith, by linarith, by linarith⟩

theorem both (C β : ℝ) (hc : Tendsto cf atTop (nhds C))
    (hb : Tendsto bf atTop (nhds β)) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧
      (∀ (X : ℝ) (a : ℕ), 4 ≤ X → 1 ≤ a → (a : ℝ) ≤ X / 2 →
        |(∑ n ∈ Ioc a ⌊X⌋₊, ArithmeticFunction.vonMangoldt n *
          ((n - a).divisors.card : ℝ)) - mp C β a (X - a)| ≤
          K * X / (Real.log X) ^ A) ∧
      (∀ N : ℕ, 4 ≤ N →
        |(∑ n ∈ Icc 1 (N - 1), ArithmeticFunction.vonMangoldt n *
          ((N - n).divisors.card : ℝ)) - mp C β N N| ≤
          K * (N : ℝ) / (Real.log N) ^ A) := by
  obtain ⟨B,hB,h1⟩ := for_all (integrated C β hc hb) A hA
  obtain ⟨D,hD,h2⟩ := drift_all C β (drift C β)
  have pow : PBound (fun _ T _ => (T : ℝ)^(0.95:ℝ)) := by
    exact Eventually.of_forall fun T _ _ _ => (abs_of_nonneg (by positivity)).le
  obtain ⟨E,hE,h3⟩ := for_all (tiny_of_pbound pow) A hA
  let K := (B + D * E) * (3 : ℝ)^A + B
  refine ⟨K, by unfold K; positivity, ?_, ?_⟩
  · intro X a hX ha haX
    obtain ⟨T,ht,hTa,hf,hl,hu,hx⟩ := real_floor X a hX ha haX
    have hv : Valid false T a := ⟨ha,hTa,by simp⟩
    have hp := Real.log_pos (show 1 < X by linarith)
    rw [hf]
    change |target false T a - mp C β a (X - a)| ≤ _
    have h4 := (h2 T ht a ha hTa (X-a) hl hu).trans
      (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (h3 T ht false a hv)) hD.le)
    have h5 := h1 T ht false a hv
    calc
      _ ≤ |target false T a - mp C β a T| + |mp C β a T - mp C β a (X-a)| :=
        abs_sub_le _ _ _
      _ ≤ (B + D * E) * cost T A := by
        rw [abs_sub_comm (mp C β a T), add_mul, mul_assoc D]
        exact add_le_add h5 h4
      _ ≤ (B + D * E) * ((3:ℝ)^A * (X / (Real.log X)^A)) :=
        mul_le_mul_of_nonneg_left (compare_cost A hA T X ht (by linarith [Nat.cast_nonneg (α := ℝ) a]) hx)
          (by positivity)
      _ ≤ K * (X / (Real.log X)^A) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (by positivity)
      _ = _ := (mul_div_assoc _ _ _).symm
  · intro N hN
    have hv : Valid true N N := ⟨by omega,le_rfl,fun _ => rfl⟩
    have hm : B ≤ K := le_add_of_nonneg_left (by positivity)
    have hn := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
    refine (h1 N (by omega) true N hv).trans ?_
    rw [cost, ← mul_div_assoc]
    gcongr

end TDiv
end
end
