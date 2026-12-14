import Conjectures.Oeis.A167604.EndCanonical
import Conjectures.Oeis.A167604.MainMoments
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Nat

/- Private. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
   This component follows PrimeSeries and EulerBounds. -/
namespace PrimeMoments
open scoped ArithmeticFunction

noncomputable def coeff (u : ℕ → ℂ) (n : ℕ) : ℂ := (Λ n : ℂ) * u n

noncomputable def U (x : ℝ) (u : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    ((Λ n * (Real.sqrt ((n:ℝ)/x) * Real.log (x/n)) : ℝ) : ℂ) * u n

theorem A_eq_sum (c : ℕ → ℂ) {t : ℝ} (ht : 0 < t) :
    A c t = ∑ n ∈ Finset.Icc 1 ⌊1/t⌋₊, c n * (cut n t : ℂ) := by
  unfold A
  apply tsum_eq_sum
  intro n hn
  by_cases hn0 : n = 0
  · rw [hn0, cut_zero, Complex.ofReal_zero, mul_zero]
  have hn' : 0 < (n:ℝ) := by positivity
  have h : ¬ t ≤ 1/(n:ℝ) := by
    intro ht'
    apply hn
    refine Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, ?_⟩
    rw [Nat.le_floor_iff (by positivity : 0 ≤ 1/t), le_div_iff₀ ht, mul_comm]
    exact (le_div_iff₀ hn').mp ht'
  rw [cut, ite_eq_right h, Complex.ofReal_zero, mul_zero]

theorem cut_inv {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) :
    cut n (1/x) = (Real.sqrt x)⁻¹ * (Real.sqrt ((n:ℝ)/x) * Real.log (x/n)) := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast h₁
  have hnle : (n:ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp h₂
  have hroot : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [cut, ite_eq_left (one_div_le_one_div_of_le hn0 hnle),
      ← Real.log_inv, show ((n:ℝ) * (1/x))⁻¹ = x/n by rw [← div_eq_mul_one_div, inv_div],
      Real.sqrt_div hn0.le]
  field_simp
  rw [Real.sq_sqrt hx.le, mul_comm]

theorem A_inv (u : ℕ → ℂ) {x : ℝ} (hx : 0 < x) :
    A (coeff u) (1/x) = (Real.sqrt x : ℂ)⁻¹ * U x u := by
  rw [A_eq_sum _ (by positivity), one_div_one_div, U, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [coeff, cut_inv hx hn]
  push_cast
  ring

theorem coeff_summable (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) :
    Summable fun n : ℕ => ‖coeff u n‖ * ((n:ℝ)^((3:ℝ)/2))⁻¹ := by
  apply summable_of_sum_le (c := 3*5/5) (fun n => by positivity)
  intro T
  refine le_trans (Finset.sum_le_sum ?_) (ChuaEuler.U_sum (fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ _ => le_rfl)
    5 (fun _ h => ChuaEuler.A0_sum h) T)
  intro n _
  have he : (n:ℝ)^((3:ℝ)/2) = (n:ℝ) * Real.sqrt n := by
    by_cases hn : n = 0
    · subst n
      norm_num [Real.zero_rpow]
    rw [show (3:ℝ)/2=1+1/2 by norm_num, Real.rpow_add (by positivity : 0 < (n:ℝ)),
        Real.rpow_one, Real.sqrt_eq_rpow]
  rw [coeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    ArithmeticFunction.vonMangoldt_nonneg, he, ChuaEuler.U, ChuaEuler.W, mul_one,
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hu n)) (by positivity)

end PrimeMoments

/- Private A167604 bridge from the point identity to the smoothed bound.
  Model GPT-6 (OpenAI Codex), model user seafire (@Ununi1). -/
namespace ChuaPoint

def Points (f δ : ℕ) (u : ℕ → ℂ) : Prop :=
  ∀ x : ℝ, 1000000 ≤ x → ∃ (ι : Type) (a : ℕ) (B : ℂ) (g : ι → ℝ),
    ‖B‖ ≤ 3 ∧ (Summable fun i => 1/(1+(g i)^2)) ∧
      (∑' i, 1/(1+(g i)^2)) ≤ Real.log f/2 + 3 ∧
      (Real.sqrt x : ℂ)⁻¹ * PrimeMoments.U x u = rhs δ a B g (1/x)

theorem raw_of_points (h1 : Points 1 1 (fun _ => 1))
    (h2 : ∀ f : ℕ, 0 < f → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → χ ≠ 1 →
      Points f 0 (fun n => χ (n:ZMod f))) :
    ∀ x : ℝ, 1000000 ≤ x → ChuaPrime.Raw x := by
  intro x hx
  constructor
  · obtain ⟨ι,a,B,g,hB,hs,hZ,he⟩ := h1 x hx
    have hh := bound x 1 1 a B (PrimeMoments.U x (fun _ => 1)) g
      hx (by decide) (by decide) hB hs hZ he
    have heq : PrimeMoments.U x (fun _ => 1) =
        ((∑ n ∈ ChuaPrime.terms x, ChuaPrime.weight x n : ℝ) : ℂ) := by
      change (∑ n ∈ ChuaPrime.terms x, (ChuaPrime.weight x n : ℂ) * 1) = _
      simp only [mul_one,Complex.ofReal_sum]
    rw [heq,Nat.cast_one,mul_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,Real.log_one,mul_zero,zero_add] at hh
    exact hh
  · intro f hf χ hp hn
    obtain ⟨ι,a,B,g,hB,hs,hZ,he⟩ := h2 f hf χ hp hn x hx
    have hh := bound x f 0 a B (PrimeMoments.U x (fun n => χ (n:ZMod f))) g
      hx hf (by decide) hB hs hZ he
    rw [Nat.cast_zero,mul_zero,zero_mul,zero_div,Complex.ofReal_zero,sub_zero] at hh
    exact hh

end ChuaPoint


namespace ChuaTransfer

/-- Discrete, real-axis input. It mentions no cut-off x and no smoothed prime sums. -/
def Rows (f δ a : ℕ) (u : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (_h : Countable ι) (g : ι → ℝ),
  (Summable fun i => 1/(1+(g i)^2)) ∧
  (∑' i, 1/(1+(g i)^2)) ≤ Real.log f/2 + 3 ∧
  ∀ m, Dsum (PrimeMoments.coeff u) m = axis δ a (ChuaEuler.B u) g m

theorem points_of_rows {f δ a : ℕ} {u : ℕ → ℂ}
    (hu : ∀ n, ‖u n‖ ≤ 1) (h : Rows f δ a u) : ChuaPoint.Points f δ u := by
  obtain ⟨ι,hι,g,hs,hz,he⟩ := h
  intro x hx
  have hx' : 0 < x := by linarith
  refine ⟨ι,a,ChuaEuler.B u,g,ChuaEuler.B_bound u hu,hs,hz,?_⟩
  rw [← PrimeMoments.A_inv u hx']
  exact point_of_axis δ a _ g hs (PrimeMoments.coeff_summable u hu) he
    (by positivity) (by rw [div_le_iff₀ hx']; linarith)

def Input : Prop :=
  Rows 1 1 0 (fun _ => 1) ∧
  ∀ f : ℕ, 0 < f → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → χ ≠ 1 →
    Rows f 0 (if χ (-1) = 1 then 0 else 1) (fun n => χ (n:ZMod f))

theorem raw_of_rows (h : Input) : ∀ x : ℝ, 1000000 ≤ x → ChuaPrime.Raw x := by
  apply ChuaPoint.raw_of_points
  · exact points_of_rows (by intros; simp) h.1
  · intro f hf χ hp hn
    exact points_of_rows (fun n => χ.norm_le_one _) (h.2 f hf χ hp hn)

theorem original_of_rows (h : Input) :
  open scoped Classical in
  letI := Classical.propDecidable;
  let next (n : ℕ) : ℕ := Nat.minFac (∏ d ∈ n.divisors, (d + n / d))
  let rec product : ℕ → ℕ
  | 0 => 1
  | n + 1 => product n * next (product n)
  let a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (product n)
  ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p := by
  exact ChuaFinal.original_of_raw (raw_of_rows h)

end ChuaTransfer
