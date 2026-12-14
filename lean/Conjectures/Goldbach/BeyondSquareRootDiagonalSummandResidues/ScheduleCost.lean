import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleStep
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BesselMeans
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BadPrimes

/- Uniform bounds on the diagonal and a quadratic bound for rare exceptions.
No independence of the step sizes is needed. -/
namespace GBDiag.Schedule
open Finset Filter GreenTao
open scoped BigOperators Classical
noncomputable section

theorem bal_off (w b m : ℕ) : ∀ x ∉ seg (H w m), bal w b m x = 0 := by
  intro x hx
  simp [bal, hx]

theorem support_quad {H : ℕ} {f : ℤ → ℝ} (hf : ∀ x ∉ seg H, f x = 0) (u v : ℤ) :
    ∀ x ∉ seg H, quad f x u v = 0 := by
  intro x hx
  simp [quad, hf x hx]

private theorem bal_abs {w b m : ℕ} (hb : b ∈ unitsOf (gtW w))
    (hm : 3 ≤ m) (hw : gtW w ≤ m) (hl : 1 ≤ Real.log (m:ℝ)) (x : ℤ) :
    |bal w b m x| ≤ 8 * Real.log (m:ℝ) := by
  unfold bal
  split
  case isFalse => rw [abs_zero]; linarith
  case isTrue hx =>
    have hb' := mem_range.mp (mem_filter.mp hb).1
    have hx' : x.toNat ≤ H w m := by
      have := (mem_Icc.mp hx).2
      omega
    let n := gtW w * x.toNat + b
    have hn : n ≤ m^6 := by
      have h₁ : gtW w * x.toNat ≤ 2 * m^5 :=
        (Nat.mul_le_mul_left _ hx').trans (Nat.mul_div_le _ _)
      have h₂ : m ≤ m^5 := Nat.le_self_pow (by decide) m
      calc
        n ≤ 3 * m^5 := by unfold n; omega
        _ ≤ m * m^5 := Nat.mul_le_mul_right _ hm
        _ = m^6 := by ring
    have hθ : 0 ≤ truncTheta m n ∧ truncTheta m n ≤ 6 * Real.log (m:ℝ) := by
      unfold truncTheta theta
      split
      · split
        case isTrue hp =>
          have hn' : (1:ℝ) ≤ n := by exact_mod_cast hp.one_le
          refine ⟨Real.log_nonneg hn', ?_⟩
          have hlog := Real.log_le_log (by linarith : (0:ℝ) < n)
            (show (n:ℝ) ≤ (m:ℝ)^6 by exact_mod_cast hn)
          rw [Real.log_pow] at hlog
          norm_num at hlog
          exact hlog
        · exact ⟨le_rfl, by linarith⟩
      · exact ⟨le_rfl, by linarith⟩
    have hd : 0 ≤ delta (gtW w) ∧ delta (gtW w) ≤ 1 := by
      unfold delta
      exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le _) (by positivity)⟩
    change |delta (gtW w) * truncTheta m n - 1| ≤ _
    apply abs_le.mpr
    have hn₀ := mul_nonneg hd.1 hθ.1
    have hn₁ := mul_le_of_le_one_left hθ.1 hd.2
    constructor <;> linarith [hθ.2]

theorem row_le {f : ℤ → ℝ} {H N : ℕ} {y : ℝ}
    (hH : 0 < H) (hN : 0 < N) (hf : ∀ x, |f x| ≤ y) (k u v : ℤ) :
    Bessel.row H N k (fun x => quad f x u v) ≤ y^8 := by
  have hq (x : ℤ) : |quad f x u v| ≤ y^4 := by
    rw [quad, abs_mul, abs_mul, abs_mul, show y^4 = y*y*y*y by ring]
    have hy := (abs_nonneg _).trans (hf x)
    gcongr <;> apply hf
  refine expect_le (Bessel.seg_ne hN) fun _ _ => expect_le (Bessel.seg_ne hN) fun _ _ =>
    expect_le (Bessel.seg_ne hH) fun x _ => (le_abs_self _).trans ?_
  rw [abs_mul, show y^8 = y^4*y^4 by ring]
  exact mul_le_mul (hq x) (hq _) (abs_nonneg _) (by positivity)

theorem trivial_cost (w B : ℕ) (hB : 0 < B) :
    ∀ᶠ m : ℕ in atTop,
      (∀ b ∈ unitsOf (gtW w), ∀ x : ℤ, |bal w b m x| ≤ 8 * Real.log (m:ℝ)) ∧
      (8 * Real.log (m:ℝ))^8 * (((B:ℝ) + 6) / m) ≤ 1 / (B:ℝ) := by
  have h₁ := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 1)
  have h₂ := ((Real.isLittleO_pow_log_id_atTop (n := 8)).const_mul_left
    ((8:ℝ)^8 * ((B:ℝ) + 6) * B)).def (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (gtW w), h₁,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h₂] with m hm hw hl h
  refine ⟨fun b hb => bal_abs hb hm hw hl, ?_⟩
  have hmp : 0 < m := by omega
  simp only [Real.norm_eq_abs, id_eq, one_mul, Nat.abs_cast] at h
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (le_of_eq (by ring : (8 * Real.log (m:ℝ))^8 * ((B:ℝ) + 6) * B =
    (8:ℝ)^8 * ((B:ℝ) + 6) * B * Real.log (m:ℝ)^8)).trans ((le_abs_self _).trans h)

/-- Exceptional and degenerate events are charged separately. -/
def cost (B : ℕ) (C e T : ℝ) (r u : Prop) : ℝ :=
  7 * C / B * e^16 + 2 * C * B * (if r ∧ ¬u then 1 else 0) +
    T * (if r then 0 else 1)

theorem cost_bound {B : ℕ} {C₁ C₂ e T a b : ℝ} {r u : Prop}
    (hB : 0 < B) (h₁ : 1 ≤ C₁) (h₂ : 1 ≤ C₂) (he : 1 ≤ e)
    (hb : 0 ≤ b) (ht : a ≤ T)
    (hr : r → a ≤ C₂ * 2 * e^8)
    (hu : r → u → a ≤ 2*b + C₁ * (5 / B) * e^8) :
    a ≤ 2*b + cost B (C₁ + C₂) e T r u := by
  have hp : (0:ℝ) < B := by positivity
  have hc₁ : 0 ≤ C₁ := by linarith
  have hc₂ : 0 ≤ C₂ := by linarith
  unfold cost
  by_cases hr' : r
  · by_cases hu' : u
    · simp only [hr', hu', not_true_eq_false, and_false, ite_false, ite_true,
        mul_zero, add_zero]
      apply (hu hr' hu').trans
      apply add_le_add_right
      rw [← mul_div_assoc]
      apply mul_le_mul _ (pow_le_pow_right₀ he (by decide : 8 ≤ 16)) (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) hp.le
    · simp only [hr', hu', not_false_eq_true, and_self, ite_true, mul_one, mul_zero, add_zero]
      apply (hr hr').trans
      rw [div_mul_eq_mul_div]
      have hq : (B:ℝ)*e^8 ≤ e^16 + (B:ℝ)^2 := by
        nlinarith only [sq_nonneg ((B:ℝ)-e^8), sq_nonneg (e^8), sq_nonneg (B:ℝ)]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hq hc₂, mul_nonneg hp.le hb,
        mul_nonneg (pow_nonneg (by linarith : 0 ≤ e) 16) hc₁,
        mul_nonneg (pow_nonneg (by linarith : 0 ≤ e) 16) hc₂,
        mul_nonneg (sq_nonneg (B:ℝ)) hc₁]
  · simp only [hr', false_and, ite_false, mul_one, mul_zero, add_zero]
    exact ht.trans (le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity)))
theorem mean_cost {ι : Type} {B m : ℕ} {C T : ℝ} {S : Finset ι}
    {r u : ι → Prop} {e : ι → ℝ}
    (hB : 0 < B) (hC : 1 ≤ C) (hT : 0 ≤ T)
    (ht : T * (((B:ℝ) + 6) / m) ≤ 1 / (B:ℝ))
    (hr : (𝔼 s ∈ S, if r s then (0:ℝ) else 1) ≤ ((B:ℝ) + 6) / m)
    (hu : (𝔼 s ∈ S, if r s ∧ ¬u s then (1:ℝ) else 0) ≤ 3 / (B:ℝ)^2)
    (he : (𝔼 s ∈ S, e s ^ 16) ≤ 4) :
    (𝔼 s ∈ S, cost B C (e s) T (r s) (u s)) ≤ 35 * C / B := by
  have hp : (0:ℝ) < B := by positivity
  have hc : 0 ≤ C := by linarith
  simp only [cost, expect_add_distrib, ← mul_expect]
  calc
    _ ≤ 7 * C / B * 4 + 2 * C * B * (3 / (B:ℝ)^2) + 1 / B :=
      by exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        (mul_le_mul_of_nonneg_left hu (by positivity))) ((mul_le_mul_of_nonneg_left hr hT).trans ht)
    _ ≤ _ := by field_simp; linarith

end
end GBDiag.Schedule
