import Conjectures.Oeis.A167604.EndMoment
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
This private reduction accepts the statement of the public Goldbach module
Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.
The project modules are used at the final entry point.
Model GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
-/
namespace ChuaHad

open Finset
noncomputable section

def point (u y : ℝ) : ℂ := ((1/2+u : ℝ) : ℂ) + (y : ℂ)*Complex.I
def G (z : ℂ) := deriv Complex.Gamma z / Complex.Gamma z

variable {q : ℕ} [NeZero q]

def parity (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ (-1 : ZMod q) = 1 then 0 else 1

def M (χ : DirichletCharacter ℂ q) (g : ℝ) :=
  (analyticOrderAt χ.completedLFunction (point 0 g)).toNat

def D (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  deriv χ.LFunction s / χ.LFunction s

def K (χ : DirichletCharacter ℂ q) (u y g : ℝ) :=
  (M χ g : ℂ) * ((point u y - point 0 g)⁻¹ - (point (5/2) y - point 0 g)⁻¹)

def Row (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ u y : ℝ, 0 < u →
    let s := point u y
    let S := point (5/2) y
    let a := parity χ
    let Z := fun g : ℝ => (M χ g : ℝ)*u/(u^2+(y-g)^2)
    Summable (fun g => ‖K χ u y g‖) ∧
    D χ s - D χ S = (∑' g : ℝ, K χ u y g) + (G ((S+a)/2)-G ((s+a)/2))/2 ∧
    Summable Z ∧
    (∑' g : ℝ, Z g) = (D χ s).re + Real.log ((q : ℝ)/Real.pi)/2 + (G ((s+a)/2)).re/2

def CriticalLine : Prop :=
  ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f) (s : ℂ),
    0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1/2

def Official : Prop := CriticalLine → ∀ (f : ℕ) [NeZero f], 3 ≤ f →
  ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive → Row ψ

def z (m : ℕ) : ℂ := 1 + 2*(m : ℂ)

def lambda (χ : DirichletCharacter ℂ q) (j : ℕ) : ℂ :=
  1/2 + parity χ + 2*(j : ℂ)

def diffTerm (χ : DirichletCharacter ℂ q) (m : ℕ) (g : ℝ) : ℂ :=
  (M χ g : ℂ) *
    ((z m-(g : ℂ)*Complex.I)⁻¹ - (1-(g : ℂ)*Complex.I)⁻¹)

theorem point_zero (u : ℝ) : point u 0 = 1/2 + (u : ℂ) := by
  simp [point]

omit [NeZero q] in
theorem parity_cases (χ : DirichletCharacter ℂ q) : parity χ = 0 ∨ parity χ = 1 := by
  unfold parity
  split <;> simp

omit [NeZero q] in
theorem gamma_step (χ : DirichletCharacter ℂ q) (m : ℕ) :
    (G ((1/2+z m+parity χ)/2) - G ((3/2+parity χ)/2))/2 =
      ∑ j ∈ range m, (1 + lambda χ j)⁻¹ := by
  let v := (3/2+parity χ)/2
  have hp : 0 < v.re := by
    dsimp [v]
    rcases parity_cases χ with he | he <;> rw [he] <;> norm_num
  have hv (n : ℕ) : v ≠ -(n : ℂ) := by
    intro h
    rw [h, Complex.neg_re, Complex.natCast_re] at hp
    linarith only [hp, Nat.cast_nonneg (α := ℝ) n]
  have ha : (1/2+z m+parity χ)/2 = v + (m : ℂ) := by dsimp [v,z]; ring
  rw [ha]
  change (Complex.digamma (v + m) - Complex.digamma v) / 2 = _
  rw [Complex.digamma_apply_add_nat hv m, add_sub_cancel_left, sum_div]
  apply sum_congr rfl
  intro j _
  have hh : 1 + lambda χ j = (v+j) * 2 := by unfold lambda; dsimp [v]; ring
  rw [hh, mul_inv, div_eq_mul_inv]

theorem real_axis {χ : DirichletCharacter ℂ q} (h : Row χ) (m : ℕ) :
    Summable (diffTerm χ m) ∧
    D χ (1/2 + z m) - D χ (3/2) =
      (∑' g : ℝ, diffTerm χ m g) - ∑ j ∈ range m, (1 + lambda χ j)⁻¹ := by
  let u : ℝ := 1 + 2 * (m : ℝ)
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨ha,ea,_⟩ := h u 0 hu
  obtain ⟨hb,eb,_⟩ := h 1 0 one_pos
  have hu' : point u 0 = 1/2 + z m := by rw [point_zero]; simp [u,z]
  have h1 : point 1 0 = 3/2 := by rw [point_zero]; norm_num
  have he : diffTerm χ m = fun g => K χ u 0 g - K χ 1 0 g := by
    funext g
    unfold K diffTerm
    rw [hu',h1]
    have h0 : point 0 g = 1/2 + (g:ℂ)*Complex.I := by simp [point]
    rw [h0, add_sub_add_left_eq_sub,
        show (3/2:ℂ) - (1/2 + (g:ℂ)*Complex.I) = 1 - (g:ℂ)*Complex.I by ring]
    ring
  rw [he]
  refine ⟨ha.of_norm.sub hb.of_norm, ?_⟩
  rw [ha.of_norm.tsum_sub hb.of_norm, ← gamma_step χ m]
  rw [hu'] at ea
  rw [h1] at eb
  linear_combination ea - eb

theorem real_axis_of_official (h : Official) (hr : CriticalLine)
    (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (m : ℕ) :
    Summable (diffTerm χ m) ∧
    D χ (1/2 + z m) - D χ (3/2) =
      (∑' g : ℝ, diffTerm χ m g) - ∑ j ∈ range m, (1 + lambda χ j)⁻¹ :=
  real_axis (h hr q hq χ hp) m

/-- The digamma at 3/4 and 5/4 is bounded with only duplication,
reflection at 1/4 and one step of the recurrence. -/
theorem psi_le_pi (a : ℂ) (ha : a = 0 ∨ a = 1) :
    (G ((3/2 + a)/2)).re ≤ Real.log Real.pi := by
  have hz (k : ℕ) : (1 / 4 : ℂ) ≠ -(k : ℂ) := by
    intro h
    have e := congrArg Complex.re h
    norm_num at e
    linarith only [e,Nat.cast_nonneg (α := ℝ) k]
  have hz' (k : ℕ) : (2 : ℂ) * (1/4) ≠ -(k : ℂ) := by
    intro h
    have e := congrArg Complex.re h
    norm_num at e
    linarith only [e,Nat.cast_nonneg (α := ℝ) k]
  have hi (k : ℤ) : (1/4 : ℂ) ≠ (k : ℂ) := by
    intro h
    have e := congrArg Complex.re h
    norm_num at e
    have e1 : (0:ℝ) < k := by linarith only [e]
    have e2 : (k:ℝ) < 1 := by linarith only [e]
    have h1 : 0 < k := by exact_mod_cast e1
    have h2 : k < 1 := by exact_mod_cast e2
    omega
  have hc : Complex.cot ((Real.pi : ℂ) * (1/4)) = 1 := by
    rw [show (Real.pi : ℂ) * (1/4) = ((Real.pi/4 : ℝ) : ℂ) by push_cast; ring,
       ← Complex.ofReal_cot, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four,
       Real.sin_pi_div_four, div_self (by positivity), Complex.ofReal_one]
  have hf := Complex.digamma_one_sub hi
  rw [show (1:ℂ) - 1/4 = 3/4 by norm_num, hc, mul_one] at hf
  have hd := Complex.digamma_two_mul hz'
  rw [show (2:ℂ)*(1/4)=1/2 by norm_num, show (1/4:ℂ)+1/2=3/4 by norm_num,
     Complex.digamma_one_half, hf] at hd
  have hs := Complex.digamma_apply_add_one _ hz
  rw [show (1/4:ℂ)+1=5/4 by norm_num] at hs
  have h1 := congrArg Complex.re hf
  have h2 := congrArg Complex.re hd
  have h3 := congrArg Complex.re hs
  norm_num [Complex.mul_re,Complex.log_re] at h1 h2 h3
  have hp := Real.two_le_pi
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) hp
  change (Complex.digamma ((3/2+a)/2)).re ≤ Real.log Real.pi
  rcases ha with ha | ha
  · rw [ha,show ((3/2:ℂ)+0)/2 = 3/4 by norm_num]
    linarith only [h1,h2,Real.one_half_lt_eulerMascheroniConstant,
      Real.pi_le_four,hl,Real.log_two_gt_d9]
  · rw [ha,show ((3/2:ℂ)+1)/2 = 5/4 by norm_num]
    linarith only [h2,h3,Real.one_half_lt_eulerMascheroniConstant,
      hp,hl,Real.log_two_gt_d9]

open scoped ArithmeticFunction

theorem log_derivative_at_three_halves (χ : DirichletCharacter ℂ q) :
    D χ (3/2) = ChuaEuler.B (fun n : ℕ => χ (n : ZMod q)) := by
  have hs : 1 < (3/2 : ℂ).re := by norm_num
  let coeff : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (Λ n : ℂ))
  calc
    _ = -LSeries coeff (3/2) := by
      rw [D, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
        DirichletCharacter.LFunction_eq_LSeries χ hs, show
          LSeries coeff (3/2) = _ from DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
      ring
    _ = _ := by
      unfold LSeries ChuaEuler.B
      congr 1
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · simp [hn, LSeries.term_def]
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have he : (n : ℂ) ^ (3/2 : ℂ) = (n:ℂ) * (Real.sqrt n : ℂ) := by
        rw [show (3/2:ℂ) = 1 + 1/2 by norm_num, Complex.cpow_add _ _ hn', Complex.cpow_one,
          Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        push_cast
        rfl
      rw [LSeries.term_of_ne_zero hn,he]
      simp only [coeff,Pi.mul_apply,Complex.ofReal_div,Complex.ofReal_mul,
        Complex.ofReal_natCast]
      ring

theorem zero_row {χ : DirichletCharacter ℂ q} (h : Row χ) :
    Summable (fun g : ℝ => (M χ g : ℝ) / (1+g^2)) ∧
      (∑' g : ℝ, (M χ g : ℝ) / (1+g^2)) ≤ 1/2 * Real.log q + 3 := by
  obtain ⟨_,_,hs,he⟩ := h 1 0 one_pos
  have h1 : point 1 0 = 3/2 := by rw [point_zero]; norm_num
  simp only [mul_one,one_pow,zero_sub,neg_sq,h1] at hs he
  refine ⟨hs, ?_⟩
  rw [he,Real.log_div (Nat.cast_ne_zero.mpr (NeZero.ne q)) Real.pi_ne_zero]
  have hd : (D χ (3/2)).re ≤ 3 := by
    rw [log_derivative_at_three_halves]
    exact (Complex.re_le_norm _).trans
      (ChuaEuler.B_bound _ (fun _ => χ.norm_le_one _))
  have hg := psi_le_pi (parity χ) (parity_cases χ)
  linarith only [hd,hg]

theorem zero_row_of_official (h : Official) (hr : CriticalLine)
    (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    Summable (fun g : ℝ => (M χ g : ℝ) / (1+g^2)) ∧
      (∑' g : ℝ, (M χ g : ℝ) / (1+g^2)) ≤ 1/2 * Real.log q + 3 :=
  zero_row (h hr q hq χ hp)

end
end ChuaHad


/-!
Finite gamma recurrence and the summable logarithmic derivative expansion.
Append after EulerBounds.lean and HadamardBridge.lean.
Model GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
-/
namespace ChuaHad

open Finset Filter Topology
noncomputable section

theorem antitone_sum (u : ℕ → ℝ) (h : Antitone u)
    (hl : Tendsto u atTop (𝓝 0)) (m : ℕ) :
    HasSum (fun j : ℕ => u (m+j) - u j) (-(∑ j ∈ range m, u j)) := by
  have h0 (j : ℕ) : 0 ≤ u j - u (m+j) :=
    sub_nonneg.mpr (h (Nat.le_add_left j m))
  have he (N : ℕ) :
      (∑ j ∈ range N, (u j - u (m+j))) =
        (∑ j ∈ range m, u j) - ∑ j ∈ range m, u (N+j) := by
    have hh := sum_range_add u m N
    rw [Nat.add_comm m N, sum_range_add] at hh
    rw [sum_sub_distrib]
    linarith only [hh]
  have ht : Tendsto (fun N => ∑ j ∈ range m, u (N+j)) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum (f := fun j N => u (N+j)) (a := fun _ => (0:ℝ))
        (range m) (fun j _ => hl.comp (tendsto_add_atTop_nat j))
    simpa using hh
  have hp : HasSum (fun j => u j - u (m+j)) (∑ j ∈ range m, u j) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg h0]
    simp_rw [he]
    simpa using (tendsto_const_nhds (x := ∑ j ∈ range m, u j)).sub ht
  simpa only [neg_sub] using hp.neg

def moment (m : ℕ) (w : ℂ) := (z m + w)⁻¹ - (1+w)⁻¹
def shift (a : ℂ) (j : ℕ) := 1/2 + a + 2*(j : ℂ)

theorem gamma_sum_real (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    HasSum (fun j => moment m (shift a j)) (-(∑ j ∈ range m, (1+shift a j)⁻¹)) := by
  let u (j : ℕ) := ((3/2:ℝ) + a + 2*(j:ℝ))⁻¹
  have hu : Antitone u := by
    intro i j hij
    apply inv_anti₀ (by positivity)
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hij]
  have ht : Tendsto u atTop (𝓝 0) := by
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    change (n:ℝ) ≤ 3/2 + a + 2*(n:ℝ)
    linarith only [ha, Nat.cast_nonneg (α := ℝ) n]
  have he := Complex.hasSum_ofReal.mpr (antitone_sum u hu ht m)
  have hc (j : ℕ) : (u j : ℂ) = (1+shift a j)⁻¹ := by
    dsimp [u,shift]
    push_cast
    ring
  have hc' (j : ℕ) : (u (m+j) : ℂ) = (z m + shift a j)⁻¹ := by
    rw [hc]
    unfold z shift
    push_cast
    ring
  simpa only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_sum,
    hc', hc, moment] using he

theorem gamma_sum (a : ℂ) (ha : a = 0 ∨ a = 1) (m : ℕ) :
    HasSum (fun j => moment m (shift a j)) (-(∑ j ∈ range m, (1+shift a j)⁻¹)) := by
  rcases ha with rfl | rfl
  · simpa only [Complex.ofReal_zero] using gamma_sum_real 0 le_rfl m
  · simpa only [Complex.ofReal_one] using gamma_sum_real 1 zero_le_one m

variable {q : ℕ} [NeZero q]

theorem infinite_axis {χ : DirichletCharacter ℂ q} (h : Row χ) (m : ℕ) :
    Summable (fun j : ℕ => moment m (lambda χ j)) ∧
    Summable (diffTerm χ m) ∧
    D χ (1/2 + z m) - D χ (3/2) =
      (∑' g : ℝ, diffTerm χ m g) + ∑' j : ℕ, moment m (lambda χ j) := by
  have hg : HasSum (fun j : ℕ => moment m (lambda χ j))
      (-(∑ j ∈ range m, (1+lambda χ j)⁻¹)) :=
    gamma_sum (parity χ) (parity_cases χ) m
  obtain ⟨hs,he⟩ := real_axis h m
  refine ⟨hg.summable, hs, ?_⟩
  rw [hg.tsum_eq, he, sub_eq_add_neg]


def DZ (s : ℂ) := deriv riemannZeta s / riemannZeta s

theorem gamma_step_zeta (m : ℕ) :
    (G ((1/2+z m)/2 + 1) - G (3/2/2 + 1))/2 =
      ∑ j ∈ range m, (1 + shift 2 j)⁻¹ := by
  let v : ℂ := 3/2/2 + 1
  have hp : 0 < v.re := by norm_num [v]
  have hv (n : ℕ) : v ≠ -(n : ℂ) := by
    intro h
    rw [h, Complex.neg_re, Complex.natCast_re] at hp
    linarith only [hp, Nat.cast_nonneg (α := ℝ) n]
  have ha : (1/2+z m)/2 + 1 = v + (m : ℂ) := by dsimp [v,z]; ring
  rw [ha]
  change (Complex.digamma (v + m) - Complex.digamma v) / 2 = _
  rw [Complex.digamma_apply_add_nat hv m, add_sub_cancel_left, sum_div]
  apply sum_congr rfl
  intro j _
  have hh : 1 + shift 2 j = (v+j) * 2 := by unfold shift; dsimp [v]; ring
  rw [hh, mul_inv, div_eq_mul_inv]

def centerZ (ρ s : ℂ) := 1/(s-ρ) + 1/ρ

def ZetaFractions (ρ : ℕ → ℂ) (B : ℂ) : Prop :=
  ∀ s : ℂ, (∀ m : ℕ, s ≠ -2 * (m : ℂ)) → s ≠ 1 → riemannZeta s ≠ 0 →
    DZ s = B + (1/2 : ℂ) * (Real.log Real.pi : ℂ) - 1 / (s - 1) -
      (1/2 : ℂ) * G (s/2 + 1) + ∑' n : ℕ, centerZ (ρ n) s

theorem zeta_fractions {ρ : ℕ → ℂ} {B : ℂ} (h : ZetaFractions ρ B) (s : ℂ) (hs : 1 < s.re) :
    DZ s = B + (1/2 : ℂ) * (Real.log Real.pi : ℂ) - 1 / (s - 1) -
      (1/2 : ℂ) * G (s/2 + 1) + ∑' n : ℕ, centerZ (ρ n) s := by
  apply h s
  · intro m hm
    rw [hm] at hs
    norm_num at hs
    linarith only [hs, Nat.cast_nonneg (α := ℝ) m]
  · intro e
    rw [e] at hs
    simp at hs
  · exact riemannZeta_ne_zero_of_one_lt_re hs

def zterm (ρ : ℕ → ℂ) (m n : ℕ) :=
  moment m (-((ρ n).im : ℂ)*Complex.I)

theorem infinite_zeta_aux {ρ : ℕ → ℂ} {B : ℂ}
    (h : ZetaFractions ρ B) (hr : ∀ n, (ρ n).re = 1/2)
    (hc : ∀ s : ℂ, 1 < s.re → s.im = 0 → Summable (fun n => centerZ (ρ n) s)) (m : ℕ) :
    Summable (fun j : ℕ => moment m (shift 2 j)) ∧
    Summable (zterm ρ m) ∧
    DZ (1/2 + z m) - DZ (3/2) =
      (∑' n : ℕ, zterm ρ m n) + (∑' j : ℕ, moment m (shift 2 j))
        - moment m (-1/2) := by
  have ha : 1 < (1/2 + z m).re := by
    norm_num [z]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hb : 1 < (3/2:ℂ).re := by norm_num
  have hs := hc _ ha (by norm_num [z])
  have ht := hc _ hb (by norm_num)
  have he : zterm ρ m = fun n =>
      centerZ (ρ n) (1/2 + z m) - centerZ (ρ n) (3/2) := by
    funext n
    have hh : ρ n = 1/2 + ((ρ n).im:ℂ)*Complex.I := by
      have h0 := Complex.re_add_im (ρ n)
      rw [hr] at h0
      push_cast at h0
      exact h0.symm
    unfold zterm moment centerZ
    rw [add_sub_add_right_eq_sub,
        show 1/2 + z m - ρ n = z m + -((ρ n).im:ℂ)*Complex.I by linear_combination -hh,
        show 3/2 - ρ n = 1 + -((ρ n).im:ℂ)*Complex.I by linear_combination -hh,
        one_div,one_div]
  have hg : HasSum (fun j : ℕ => moment m (shift 2 j))
      (-(∑ j ∈ range m, (1+shift 2 j)⁻¹)) := by
    simpa using gamma_sum_real 2 (by norm_num) m
  rw [he]
  refine ⟨hg.summable, hs.sub ht, ?_⟩
  rw [hg.tsum_eq, ← gamma_step_zeta, hs.tsum_sub ht,
    zeta_fractions h _ ha,zeta_fractions h _ hb]
  unfold moment
  rw [show 1/2 + z m - 1 = z m + -1/2 by ring,
      show (3/2:ℂ) - 1 = 1 + -1/2 by ring, one_div,one_div]
  ring



open scoped ArithmeticFunction

theorem zeta_three_halves : DZ (3/2) = ChuaEuler.B (fun _ => 1) := by
  have hs : 1 < (3/2 : ℂ).re := by norm_num
  calc
    _ = -LSeries (fun n : ℕ => (Λ n : ℂ)) (3/2) := by
      rw [DZ, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
      ring
    _ = _ := by
      unfold LSeries ChuaEuler.B
      congr 1
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · simp [hn, LSeries.term_def]
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have he : (n : ℂ) ^ (3/2 : ℂ) = (n:ℂ) * (Real.sqrt n : ℂ) := by
        rw [show (3/2:ℂ) = 1 + 1/2 by norm_num, Complex.cpow_add _ _ hn', Complex.cpow_one,
          Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        push_cast
        rfl
      rw [LSeries.term_of_ne_zero hn,he]
      simp only [one_mul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]


theorem centerZ_summable {ρ : ℕ → ℂ} (hr : ∀ n, (ρ n).re = 1/2)
    (hρ : Summable (fun n => ‖ρ n‖ ^ (-2:ℝ))) (s : ℂ) (hs : 1 < s.re)
    (hi : s.im = 0) : Summable (fun n => centerZ (ρ n) s) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hρ.mul_left ‖s‖)
  intro n
  have hp : ρ n ≠ 0 := by
    intro h
    have hh := hr n
    rw [h] at hh
    norm_num at hh
  have hq : s - ρ n ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,hr] at hs
    norm_num at hs
  have he : centerZ (ρ n) s = s/((s-ρ n)*ρ n) := by
    unfold centerZ
    field_simp
    ring
  have hn : ‖ρ n‖ ≤ ‖s-ρ n‖ := by
    have h : ‖ρ n‖^2 ≤ ‖s-ρ n‖^2 := by
      rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,
        Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hr,hi]
      nlinarith
    nlinarith [norm_nonneg (s-ρ n)]
  rw [he,norm_div,norm_mul,Real.rpow_neg (norm_nonneg _)]
  norm_num
  rw [← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

theorem infinite_zeta {ρ : ℕ → ℂ} {B : ℂ}
    (h : ZetaFractions ρ B) (hr : ∀ n, (ρ n).re = 1/2)
    (hρ : Summable (fun n => ‖ρ n‖ ^ (-2:ℝ))) (m : ℕ) :
    Summable (fun j : ℕ => moment m (shift 2 j)) ∧
    Summable (zterm ρ m) ∧
    DZ (1/2 + z m) - DZ (3/2) =
      (∑' n : ℕ, zterm ρ m n) + (∑' j : ℕ, moment m (shift 2 j))
        - moment m (-1/2) :=
  infinite_zeta_aux h hr (centerZ_summable hr hρ) m

def ZetaAnchor (ρ : ℕ → ℂ) : Prop :=
    (∑' n : ℕ, 1 / (1 + (ρ n).im^2)) =
      8/3 + (DZ (3/2)).re + ((G (3/2/2)).re - Real.log Real.pi)/2

theorem zeta_zero_row {ρ : ℕ → ℂ} (hr : ∀ n, (ρ n).re = 1/2)
    (hρ : Summable (fun n => ‖ρ n‖ ^ (-2:ℝ))) (h : ZetaAnchor ρ) :
    Summable (fun n : ℕ => 1 / (1 + (ρ n).im^2)) ∧
      (∑' n : ℕ, 1 / (1 + (ρ n).im^2)) ≤ 8/3 := by
  constructor
  · refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hρ
    intro n
    rw [Real.rpow_neg (norm_nonneg _)]
    norm_num
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,hr]
    apply inv_anti₀ (by nlinarith [sq_nonneg (ρ n).im])
    nlinarith
  · rw [h,zeta_three_halves]
    have hg := psi_le_pi 0 (Or.inl rfl)
    rw [add_zero] at hg
    linarith only [hg,ChuaEuler.B_main]


theorem s_gt_one (m : ℕ) : 1 < (1/2+z m).re := by
  norm_num [z]
  linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem moment_term (f : ℕ → ℂ) (hf : f 0 = 0) (m : ℕ) :
    LSeries.term f (1/2+z m) =
      fun n : ℕ => f n * ((((n:ℝ)^((3:ℝ)/2+2*m))⁻¹ : ℝ) : ℂ) := by
  funext n
  by_cases hn : n = 0
  · simp [hn, hf, LSeries.term_def]
  rw [LSeries.term_of_ne_zero hn,Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  rw [show 1/2+z m = (3/2+2*m : ℂ) by unfold z; ring,div_eq_mul_inv]

theorem hasSum_dirichlet_moment (χ : DirichletCharacter ℂ q) (m : ℕ) :
    HasSum (fun n : ℕ => ((Λ n:ℂ)*χ (n:ZMod q)) *
      ((((n:ℝ)^((3:ℝ)/2+2*m))⁻¹ : ℝ) : ℂ)) (-D χ (1/2 + z m)) := by
  let coeff : ℕ → ℂ := (fun n : ℕ => χ (n:ZMod q)) * (fun n : ℕ => (Λ n:ℂ))
  have hs := s_gt_one m
  have ht : Summable (LSeries.term coeff (1/2+z m)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have he : LSeries coeff (1/2+z m) = -D χ (1/2 + z m) := by
    rw [D, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs, show
        LSeries coeff (1/2+z m) = _ from DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
    ring
  rw [←he]
  change HasSum _ (∑' n, LSeries.term coeff (1/2+z m) n)
  convert ht.hasSum using 1
  rw [moment_term coeff (by simp [coeff]) m]
  funext n
  dsimp [coeff]
  ring

theorem dirichlet_moment (χ : DirichletCharacter ℂ q) (m : ℕ) :
    D χ (1/2 + z m) = -∑' n : ℕ, ((Λ n:ℂ)*χ (n:ZMod q)) *
      ((((n:ℝ)^((3:ℝ)/2+2*m))⁻¹ : ℝ) : ℂ) := by
  rw [(hasSum_dirichlet_moment χ m).tsum_eq, neg_neg]

theorem hasSum_zeta_moment (m : ℕ) :
    HasSum (fun n : ℕ => (Λ n:ℂ) * ((((n:ℝ)^((3:ℝ)/2+2*m))⁻¹ : ℝ) : ℂ))
      (-DZ (1/2 + z m)) := by
  let coeff : ℕ → ℂ := fun n => Λ n
  have hs := s_gt_one m
  have ht : Summable (LSeries.term coeff (1/2+z m)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have he : LSeries coeff (1/2+z m) = -DZ (1/2 + z m) := by
    rw [DZ, show LSeries coeff (1/2+z m) = _ from
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    ring
  rw [← he, ← moment_term coeff (by simp [coeff]) m]
  exact ht.hasSum

theorem zeta_moment (m : ℕ) :
    DZ (1/2 + z m) = -∑' n : ℕ, (Λ n:ℂ) * ((((n:ℝ)^((3:ℝ)/2+2*m))⁻¹ : ℝ) : ℂ) := by
  rw [(hasSum_zeta_moment m).tsum_eq, neg_neg]



end
end ChuaHad



/- Private A167604. Multiplicities attached to real ordinates.
   GPT-6 (OpenAI Codex), model user seafire (@Ununi1). -/
namespace ChuaRows
open ChuaTransfer

abbrev Idx (M : ℝ → ℕ) := Σ g : ℝ, Fin (M g)
def ordinate (M : ℝ → ℕ) (i : Idx M) := i.1

theorem collapse
    (M : ℝ → ℕ) (F : ℝ → ℂ) (hs : Summable fun g => (M g : ℂ) * F g) :
    Summable (fun i : Idx M => F i.1) ∧
    (∑' i : Idx M, F i.1) = ∑' g : ℝ, (M g : ℂ) * F g := by
  have ha : Summable (fun i : Idx M => ‖F i.1‖) := by
    apply (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
    refine ⟨fun g => (hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype, norm_mul] using hs.norm
  have hb := ha.of_norm
  refine ⟨hb, ?_⟩
  rw [hb.tsum_sigma]
  apply tsum_congr
  intro g
  simp [tsum_fintype]

theorem mult {M : ℝ → ℕ} (hs : Summable fun g => (M g : ℝ)/(1+g^2)) :
    Countable (Idx M) ∧
    Summable (fun i : Idx M => 1/(1+(ordinate M i)^2)) ∧
    (∑' i : Idx M, 1/(1+(ordinate M i)^2)) = ∑' g : ℝ, (M g : ℝ)/(1+g^2) := by
  have ha : Summable (fun i : Idx M => 1/(1+(ordinate M i)^2)) := by
    apply (summable_sigma_of_nonneg fun _ => by positivity).mpr
    refine ⟨fun g => (hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype,ordinate,div_eq_mul_inv] using hs
  have hu := ha.countable_support
  have hs' : Function.support (fun i : Idx M => 1/(1+(ordinate M i)^2)) = Set.univ := by
    exact Set.eq_univ_of_forall fun i => show (1:ℝ)/(1+(ordinate M i)^2) ≠ 0 from by positivity
  rw [hs'] at hu
  refine ⟨Set.countable_univ_iff.mp hu,ha,?_⟩
  rw [ha.tsum_sigma]
  apply tsum_congr
  intro g
  simp [tsum_fintype,ordinate,div_eq_mul_inv]

end ChuaRows
