import Mathlib

/-!
Major arcs for the trace of X³ - 4X + 1. The polynomial, cutoff function
and exclusions in this section are the ones in the frozen statement.
-/
namespace CubicEnergy
open Set Finset MeasureTheory
noncomputable section

def rho (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
def mass : ℝ := ∫ u : ℝ, rho u ^ 2
def f (u : ℝ) : ℝ := rho (4 * u - 3 / 2) / Real.sqrt (mass / 4)
def theta (p : ℕ) : ℝ := if p.Prime then Real.log (p : ℝ) else 0
def roots (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card
def phase (u : ℝ) : ℂ := Complex.exp (Complex.ofReal (2 * Real.pi * u) * Complex.I)
def twisted (N : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Ico 1 N).filter (fun p => p.Prime ∧ p.Coprime N ∧ p ≠ 229),
    Complex.ofReal (((roots p : ℝ) - 1) * f ((p : ℝ) / N)^2 * theta p) *
      phase (α * p)
def major (N : ℕ) (α : ℝ) : Prop :=
  let cutoff := Real.log (N : ℝ) ^ 2
  ∃ r a : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ cutoff ∧ a ≤ r ∧ a.Coprime r ∧
    |α - (a : ℝ) / r| ≤ cutoff / ((r : ℝ) * N)
open scoped Classical in
def energy (N : ℕ) : ℝ :=
  ∫ α in (0 : ℝ)..1, if major N α then ‖twisted N α‖ ^ 2 else 0

def coeff (p : ℕ) : ℝ := ((roots p : ℝ) - 1) * Real.log p
def base (q a p : ℕ) : ℂ :=
  if p.Prime ∧ p ≠ 229 ∧ p.Coprime q then
    (coeff p : ℂ) * phase (((a : ℝ) / q) * p) else 0
def smooth (N : ℕ) (p : ℕ) : ℝ :=
  if 2*p = N then 0 else (f ((p : ℝ) / N))^2
def weight (N : ℕ) (β : ℝ) (p : ℕ) : ℂ := (smooth N p : ℂ) * phase (β * p)
def TwistBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    (X : ℕ), 2 ≤ X →
    ‖∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229),
        (coeff p : ℂ) * chi p‖ ≤ C * Real.rpow (X : ℝ) (3 / 4) *
          Real.log (2 * (q : ℝ) * X) ^ 4

end
end CubicEnergy

namespace CubicEnergy

open Finset

/- The use of Dirichlet orthogonality here follows twist_ap_bound in
lean/Conjectures/Goldbach/LiLiuMissErhSplitPairApAsymptotic.lean
in goldbach-proofs, Apache License 2.0. We use arbitrary finite supports
and keep the coefficients complex until after summing over characters. -/
private theorem residue_bound {q : ℕ} [NeZero q] (r : ℕ) (hr : r < q)
    (hcop : r.Coprime q) (P : Finset ℕ) {E : ℝ}
    (hchar : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ p ∈ P, (coeff p : ℂ) * χ p‖ ≤ E) :
    ‖∑ p ∈ P.filter (fun p => p % q = r), (coeff p : ℂ)‖ ≤ E := by
  have hu := (ZMod.isUnit_iff_coprime r q).mpr hcop
  have horth (p : ℕ) :
      (∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * χ p) =
        if p % q = r then (q.totient : ℂ) else 0 := by
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (p : ZMod q)]
    have he : ((r : ZMod q) = (p : ZMod q)) ↔ p % q = r := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
    simp only [he]
  have hsum :
      (q.totient : ℂ) * (∑ p ∈ P.filter (fun p => p % q = r), (coeff p : ℂ)) =
        ∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * ∑ p ∈ P, (coeff p : ℂ) * χ p := by
    simp only [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc
      _ = (coeff p : ℂ) * (∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * χ p) := by
        rw [horth]
        split <;> simp [mul_comm]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => mul_left_comm _ _ _
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply (mul_le_mul_iff_right₀ hφ).mp
  rw [← Complex.norm_natCast, ← norm_mul, hsum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, E := by
      refine Finset.sum_le_sum fun χ _ => ?_
      rw [norm_mul]
      exact (mul_le_mul (DirichletCharacter.norm_le_one χ _) (hchar χ)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul E)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard, Complex.norm_natCast]

private theorem phase_mod (q a p : ℕ) (hq : 1 ≤ q) :
    phase (((a : ℝ) / q) * p) = phase (((a : ℝ) / q) * (↑(p % q) : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hp : (↑(p % q) : ℝ) + (q : ℝ) * (↑(p / q) : ℝ) = p := by
    exact_mod_cast Nat.mod_add_div p q
  have hf : (a : ℝ) / q * p =
      (a : ℝ) / q * (↑(p % q) : ℝ) + (↑(a * (p / q)) : ℝ) := by
    calc
      _ = (a : ℝ) / q * ((↑(p % q) : ℝ) + (q : ℝ) * (↑(p / q) : ℝ)) := by rw [hp]
      _ = _ := by rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hq0, Nat.cast_mul]
  have he (k : ℕ) : phase k = 1 := by
    unfold phase
    push_cast
    rw [show (2 * (Real.pi : ℂ) * k) * Complex.I = k * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  unfold phase at *
  rw [hf, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, he, mul_one]

private theorem log_ap_le (N q Y : ℕ) (hN : 4 ≤ N) (hq : 1 ≤ q)
    (hq' : (q : ℝ) ≤ Real.log (N : ℝ) ^ 2) (hY : 2 ≤ Y) (hYN : Y ≤ N) :
    Real.log (2 * (q : ℝ) * Y) ^ 4 ≤ (4 * Real.log (N : ℝ)) ^ 4 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hpos : 1 ≤ 2 * (q : ℝ) * Y :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hq1) hY1
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ N by linarith)
  have hq2 := hq'.trans (pow_le_pow_left₀ hlog (Real.log_le_self (by positivity)) 2)
  have hbd : 2 * (q : ℝ) * Y ≤ (N : ℝ) ^ 4 := by
    calc
      _ ≤ (N : ℝ) * (N : ℝ) ^ 2 * N :=
        mul_le_mul (mul_le_mul hN2 hq2 (by positivity) (by positivity))
          (by exact_mod_cast hYN) (by positivity) (by positivity)
      _ = _ := by ring
  have hle := Real.log_le_log (zero_lt_one.trans_le hpos) hbd
  rw [Real.log_pow] at hle
  exact pow_le_pow_left₀ (Real.log_nonneg hpos) (by simpa using hle) _

/-- Split a rational additive twist into reduced residue classes.
There are at most log squared many classes on the chosen arcs. -/
theorem ap_bound (h : TwistBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q a X : ℕ), 4 ≤ N → 1 ≤ q →
      (q : ℝ) ≤ Real.log (N : ℝ)^2 → X ≤ N →
      ‖∑ p ∈ Finset.range X, base q a p‖ ≤
        C * (N : ℝ) ^ (3/4 : ℝ) * Real.log (N : ℝ)^6 := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C * 4 ^ 4, by positivity, ?_⟩
  intro N q a X hN hq hq' hX
  let : NeZero q := ⟨by omega⟩
  by_cases hsmall : X ≤ 2
  · have hz : (∑ p ∈ Finset.range X, base q a p) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnp : ¬p.Prime :=
        fun hpr => (not_lt_of_ge (hsmall.trans hpr.two_le)) (Finset.mem_range.mp hp)
      simp [base, hnp]
    rw [hz, norm_zero]
    positivity
  let Y := X - 1
  have hY : 2 ≤ Y := by unfold Y; omega
  have hYN : Y ≤ N := by unfold Y; omega
  let P := (Finset.Icc 2 Y).filter (fun p => p.Prime ∧ p ≠ 229)
  let R := (Finset.range q).filter (fun r => r.Coprime q)
  let g := fun p : ℕ => (coeff p : ℂ) * phase (((a : ℝ) / q) * p)
  have heq : (Finset.range X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p.Coprime q) =
      P.filter (fun p => p % q ∈ R) := by
    ext p
    simp only [P, R, Y, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
      ZMod.coprime_mod_iff_coprime, Nat.mod_lt _ (NeZero.pos q), true_and]
    constructor
    · rintro ⟨hlt, hpr, hne, hcop⟩
      exact ⟨⟨⟨hpr.two_le, by omega⟩, hpr, hne⟩, hcop⟩
    · rintro ⟨⟨⟨_, hlt⟩, hpr, hne⟩, hcop⟩
      exact ⟨by omega, hpr, hne, hcop⟩
  have hs : (∑ p ∈ Finset.range X, base q a p) =
      ∑ r ∈ R, ∑ p ∈ P.filter (fun p => p % q = r), g p := by
    rw [Finset.sum_fiberwise_eq_sum_filter P R (fun p => p % q) g, ← heq,
      Finset.sum_filter]
    rfl
  let E := C * (Y : ℝ) ^ (3/4 : ℝ) * Real.log (2 * (q : ℝ) * Y) ^ 4
  have hres (r : ℕ) (hr : r ∈ R) : ‖∑ p ∈ P.filter (fun p => p % q = r), g p‖ ≤ E := by
    obtain ⟨hrq, hcop⟩ := Finset.mem_filter.mp hr
    have he : (∑ p ∈ P.filter (fun p => p % q = r), g p) =
        (∑ p ∈ P.filter (fun p => p % q = r), (coeff p : ℂ)) *
          phase (((a : ℝ) / q) * r) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      unfold g
      rw [phase_mod q a p hq, (Finset.mem_filter.mp hp).2]
    rw [he, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact residue_bound r (Finset.mem_range.mp hrq) hcop P (fun χ => hc q χ Y hY)
  have hcard : (R.card : ℝ) ≤ Real.log (N : ℝ)^2 := by
    have hcq : R.card ≤ q := (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
    exact (show (R.card : ℝ) ≤ q by exact_mod_cast hcq).trans hq'
  rw [hs]
  calc
    _ ≤ ∑ _r ∈ R, E := (norm_sum_le _ _).trans (Finset.sum_le_sum hres)
    _ = (R.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.log (N : ℝ)^2 * (C * (N : ℝ) ^ (3/4 : ℝ) * (4 * Real.log (N : ℝ)) ^ 4) := by
      unfold E
      exact mul_le_mul hcard
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hYN) (by norm_num)) hC.le)
          (log_ap_le N q Y hN hq hq' hY hYN) (by positivity) (by positivity))
        (by positivity) (sq_nonneg _)
    _ = _ := by ring

end CubicEnergy

namespace CubicEnergy

open Finset Filter

/- On the support the only possible prime divisor of N is N/2. As the
denominator of the arc is much smaller, no prime on the support divides it. -/
private theorem support_mid {N p : ℕ} (hn : 0 < N) (h : f ((p : ℝ) / N) ≠ 0) :
    3 * N < 8 * p ∧ 8 * p < 5 * N := by
  have hu : 0 < 4 * ((p : ℝ) / N) - 3/2 ∧ 4 * ((p : ℝ) / N) - 3/2 < 1 := by
    by_contra he
    apply h
    simp only [f, rho, ite_eq_right he, zero_div]
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  obtain ⟨h₁, h₂⟩ := hu
  field_simp at h₁ h₂
  have h₃ : 3 * (N : ℝ) < 8 * p := by linarith
  have h₄ : 8 * (p : ℝ) < 5 * N := by linarith
  exact_mod_cast And.intro h₃ h₄

private theorem support_coprime {N p : ℕ} (hp : p.Prime)
    (h₁ : 3 * N < 8 * p) (h₂ : 8 * p < 5 * N) :
    p.Coprime N ↔ 2 * p ≠ N := by
  rw [hp.coprime_iff_not_dvd, not_iff_not]
  constructor
  · rintro ⟨k, rfl⟩
    have h₃ : 2 ≤ k := by
      by_contra! h
      have hl : p * k ≤ p := by simpa using Nat.mul_le_mul_left p (show k ≤ 1 by omega)
      omega
    have h₄ : k < 3 := by
      by_contra! h
      have hl := Nat.mul_le_mul_left p h
      omega
    rw [show k = 2 by omega, mul_comm]
  · rintro rfl
    exact dvd_mul_left p 2

private theorem phase_split (a b : ℝ) (p : ℕ) :
    phase (a * p) * phase ((b-a) * p) = phase (b * p) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Repackage the exact exclusions, including the deleted midpoint, in
a bounded-variation weight. -/
theorem twisted_eq (N q a : ℕ) (α : ℝ) (hn : 0 < N) (hq : 0 < q) (hsmall : 4*q ≤ N) :
    twisted N α =
      ∑ p ∈ range N, base q a p * weight N (α - (a:ℝ)/q) p := by
  have he : (Ico 1 N).filter (fun p => p.Prime ∧ p.Coprime N ∧ p ≠ 229) =
      (range N).filter (fun p => p.Prime ∧ p.Coprime N ∧ p ≠ 229) := by
    ext p
    simp only [mem_filter, mem_Ico, mem_range]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.one_lt.le, h.1⟩, h.2⟩⟩
  unfold twisted
  rw [he, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases hp : p.Prime
  · by_cases hx : p = 229
    · simp [hx, base]
    by_cases hf : f ((p : ℝ) / N) = 0
    · simp [weight, smooth, hf]
    obtain ⟨h₁, h₂⟩ := support_mid hn hf
    have hcp : p.Coprime q := hp.coprime_iff_not_dvd.mpr
      (fun hd => (show q < p by omega).not_ge (Nat.le_of_dvd hq hd))
    have hcen := support_coprime hp h₁ h₂
    by_cases hd : 2 * p = N
    · have hd' : ¬ p.Coprime N := fun h => hcen.mp h hd
      simp [hd', weight, smooth, hd]
    · have hd' := hcen.mpr hd
      have hv : p.Prime ∧ p.Coprime N ∧ p ≠ 229 := ⟨hp, hd', hx⟩
      have hqv : p.Prime ∧ p ≠ 229 ∧ p.Coprime q := ⟨hp, hx, hcp⟩
      rw [ite_eq_left hv, base, ite_eq_left hqv, theta, ite_eq_left hp, coeff,
        weight, smooth, ite_eq_right hd]
      rw [← phase_split ((a : ℝ) / q) α p]
      push_cast
      ring
  · simp [hp, base]

/-- Finite summation by parts with the convention that a sum up to X
runs through the first X nonnegative integers. -/
theorem weighted_bound (N : ℕ) (g w : ℕ → ℂ) (D : ℝ)
    (h : ∀ X ≤ N, ‖∑ p ∈ range X, g p‖ ≤ D) :
    ‖∑ p ∈ range N, g p * w p‖ ≤
      D * (‖w (N-1)‖ + (∑ p ∈ range (N-1), ‖w (p+1) - w p‖)) := by
  have he := Finset.sum_range_by_parts' g w N
  simp only [smul_eq_mul] at he
  rw [he, mul_add, mul_sum]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h N le_rfl) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro p hp
    have hlt := mem_range.mp hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h _ (by omega)) (norm_nonneg _)

end CubicEnergy

namespace CubicEnergy

open Finset

private theorem cv_rho_bounds (x : ℝ) : 0 ≤ rho x ∧ rho x ≤ 1 := by
  unfold rho
  split
  · next hx =>
      refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num)
        (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))
  · exact ⟨le_rfl, zero_le_one⟩

private theorem cv_rho_mono {x y : ℝ} (h : x*(1-x) ≤ y*(1-y)) : rho x ≤ rho y := by
  by_cases hx : 0 < x ∧ x < 1
  · have hxp := mul_pos hx.1 (sub_pos.mpr hx.2)
    have hyp := hxp.trans_le h
    have hy : 0 < y ∧ y < 1 := by
      constructor <;> nlinarith [sq_nonneg y, sq_nonneg (y-1)]
    rw [rho, rho, ite_eq_left hx, ite_eq_left hy, Real.exp_le_exp, div_le_div_iff₀ hxp hyp]
    linarith only [h]
  · simpa only [rho, ite_eq_right hx] using (cv_rho_bounds y).1

private theorem cv_f_sq_le {x y : ℝ} (h : 0 ≤ (y-x)*(1-x-y)) : f x ^ 2 ≤ f y ^ 2 := by
  have hρ : rho (4*x-3/2) ≤ rho (4*y-3/2) :=
    cv_rho_mono (by nlinarith only [h])
  exact pow_le_pow_left₀
    (div_nonneg (cv_rho_bounds _).1 (Real.sqrt_nonneg _))
    (div_le_div_of_nonneg_right hρ (Real.sqrt_nonneg _)) _

private theorem cv_smooth_bounds (N p : ℕ) :
    0 ≤ smooth N p ∧ smooth N p ≤ (1 / Real.sqrt (mass / 4))^2 + 1 := by
  unfold smooth
  split
  · exact ⟨le_rfl, by positivity⟩
  · refine ⟨sq_nonneg _, ?_⟩
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    unfold f
    exact pow_le_pow_left₀ (div_nonneg (cv_rho_bounds _).1 (Real.sqrt_nonneg _))
      (div_le_div_of_nonneg_right (cv_rho_bounds _).2 (Real.sqrt_nonneg _)) _

private theorem cv_left {N p : ℕ} (hN : 0 < (N:ℝ)) (hp : 2*(p+1) < N) :
    smooth N p ≤ smooth N (p+1) := by
  rw [smooth, ite_eq_right (show 2*p ≠ N by omega), smooth, ite_eq_right hp.ne]
  apply cv_f_sq_le
  apply mul_nonneg
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ p) hN.le)
  · rw [sub_sub, sub_nonneg, ← add_div, div_le_iff₀ hN, one_mul]
    exact_mod_cast (show p + (p+1) ≤ N by omega)

private theorem cv_right {N p : ℕ} (hN : 0 < (N:ℝ)) (hp : N < 2*p) :
    smooth N (p+1) ≤ smooth N p := by
  rw [smooth, ite_eq_right (show 2*(p+1) ≠ N by omega), smooth, ite_eq_right hp.ne']
  apply cv_f_sq_le
  apply mul_nonneg_of_nonpos_of_nonpos
  · exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ p) hN.le)
  · rw [sub_sub, sub_nonpos, ← add_div, le_div_iff₀ hN, one_mul]
    exact_mod_cast (show N ≤ (p+1)+p by omega)

/-- The extra jump in the middle absorbs the deleted central coefficient. -/
private theorem cv_abs_step (N p : ℕ) (x y B : ℝ)
    (hx : 0 ≤ x ∧ x ≤ B) (hy : 0 ≤ y ∧ y ≤ B)
    (hl : 2*(p+1) < N → x ≤ y) (hr : N < 2*p → y ≤ x) :
    |y-x| ≤ (if 2*(p+1) < N then y else if 2*(p+1) = N then 2*B else 4*B-y) -
      (if 2*p < N then x else if 2*p = N then 2*B else 4*B-x) := by
  by_cases h₁ : 2*(p+1) < N
  · rw [ite_eq_left h₁, ite_eq_left (show 2*p < N by omega), abs_of_nonneg (sub_nonneg.mpr (hl h₁))]
  by_cases h₂ : N < 2*p
  · rw [ite_eq_right h₁, ite_eq_right (show 2*(p+1) ≠ N by omega),
      ite_eq_right h₂.asymm, ite_eq_right h₂.ne', abs_of_nonpos (sub_nonpos.mpr (hr h₂))]
    linarith
  rw [ite_eq_right h₁, abs_le]
  split_ifs <;> first | omega | constructor <;> linarith

private theorem cv_smooth_variation (N m : ℕ) (hN : 0 < (N:ℝ)) :
    (∑ p ∈ range m, |smooth N (p+1) - smooth N p|) ≤
      4 * ((1 / Real.sqrt (mass / 4))^2 + 1) := by
  let B := (1 / Real.sqrt (mass / 4))^2 + 1
  let V := fun p : ℕ =>
    if 2*p < N then smooth N p else if 2*p = N then 2*B else 4*B - smooth N p
  have hV (p : ℕ) : 0 ≤ V p ∧ V p ≤ 4*B := by
    have hp : 0 ≤ smooth N p ∧ smooth N p ≤ B := cv_smooth_bounds N p
    unfold V
    split_ifs <;> constructor <;> linarith
  calc
    _ ≤ ∑ p ∈ range m, (V (p+1) - V p) := by
      apply Finset.sum_le_sum
      intro p _
      exact cv_abs_step N p _ _ B (cv_smooth_bounds N p) (cv_smooth_bounds N (p+1))
        (cv_left hN) (cv_right hN)
    _ = V m - V 0 := Finset.sum_range_sub V m
    _ ≤ 4 * B := (sub_le_self _ (hV 0).1).trans (hV m).2

private theorem cv_phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem cv_phase_step (β : ℝ) (p : ℕ) :
    ‖phase (β * (p+1 : ℕ)) - phase (β * p)‖ ≤ 2 * Real.pi * |β| := by
  have hadd : phase (β * (p+1 : ℕ)) = phase β * phase (β * p) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hadd, ← sub_one_mul, norm_mul, cv_phase_norm, mul_one]
  change ‖Complex.exp (((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) - 1‖ ≤ _
  rw [mul_comm _ Complex.I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]

private theorem cv_weight_step (N p : ℕ) (β : ℝ) :
    ‖weight N β (p+1) - weight N β p‖ ≤ |smooth N (p+1) - smooth N p| +
      ((1 / Real.sqrt (mass / 4))^2 + 1) * (2 * Real.pi * |β|) := by
  have he : weight N β (p+1) - weight N β p =
      (((smooth N (p+1) - smooth N p : ℝ) : ℂ) * phase (β * (p+1 : ℕ))) +
      (smooth N p : ℂ) * (phase (β * (p+1 : ℕ)) - phase (β * p)) := by
    unfold weight
    rw [Complex.ofReal_sub]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, cv_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cv_smooth_bounds N p).1]
  exact add_le_add le_rfl (mul_le_mul (cv_smooth_bounds N p).2 (cv_phase_step β p)
    (norm_nonneg _) (by positivity))

theorem variation : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (β : ℝ), 4 ≤ N →
    |β| ≤ Real.log (N:ℝ)^2 / N →
    ‖weight N β (N-1)‖ + (∑ p ∈ Finset.range (N-1),
      ‖weight N β (p+1) - weight N β p‖) ≤ C * Real.log (N:ℝ)^2 := by
  let B := (1 / Real.sqrt (mass / 4))^2 + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(5 + 2 * Real.pi) * B, by positivity, ?_⟩
  intro N β hn hβ
  have h4 : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hN : 0 < (N:ℝ) := by linarith
  have hl : 1 ≤ Real.log (N:ℝ) := by
    rw [Real.le_log_iff_exp_le hN]
    linarith [Real.exp_one_lt_d9]
  have hs : 1 ≤ Real.log (N:ℝ)^2 := by nlinarith
  have hend : ‖weight N β (N-1)‖ ≤ B := by
    rw [weight, norm_mul, cv_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cv_smooth_bounds N (N-1)).1]
    exact (cv_smooth_bounds N (N-1)).2
  have hp : ((N-1 : ℕ):ℝ) * (B * (2 * Real.pi * |β|)) ≤
      2 * Real.pi * B * Real.log (N:ℝ)^2 := by
    calc
      _ ≤ (N:ℝ) * (B * (2 * Real.pi * (Real.log (N:ℝ)^2 / N))) :=
        mul_le_mul (by exact_mod_cast Nat.sub_le N 1)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ (by positivity)) hB.le)
          (by positivity) hN.le
      _ = _ := by field_simp
  calc
    _ ≤ B + ∑ p ∈ range (N-1), (|smooth N (p+1) - smooth N p| +
          B * (2 * Real.pi * |β|)) := by
      exact add_le_add hend (Finset.sum_le_sum fun p _ => cv_weight_step N p β)
    _ ≤ B + (4 * B + 2 * Real.pi * B * Real.log (N:ℝ)^2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add le_rfl (add_le_add (cv_smooth_variation N (N-1) hN) hp)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hs hB.le]

end CubicEnergy

namespace CubicEnergy

open MeasureTheory
open scoped Classical

/-- Each rational center contributes a closed interval. The trace sum is
continuous in the frequency, so its squared norm is integrable on the arcs. -/
theorem arc_integrable (N : ℕ) :
    IntervalIntegrable (fun α => if major N α then ‖twisted N α‖ ^ 2 else (0 : ℝ))
      volume 0 1 := by
  have hmaj : MeasurableSet {α : ℝ | major N α} := by
    simp only [major, Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun a => ?_
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)))
    exact measurableSet_le (by fun_prop) measurable_const
  have hc : Continuous (twisted N) := by
    unfold twisted phase
    fun_prop
  have hi := (hc.norm.pow 2).intervalIntegrable (μ := volume) 0 1
  have heq : (fun α => if major N α then ‖twisted N α‖ ^ 2 else (0 : ℝ)) =
      {α : ℝ | major N α}.indicator (fun α => ‖twisted N α‖ ^ 2) := by
    funext α
    by_cases h : major N α <;> simp [Set.indicator, h]
  rw [heq]
  exact ⟨hi.1.indicator hmaj, hi.2.indicator hmaj⟩

end CubicEnergy

namespace CubicEnergy

open MeasureTheory

/-- Cover the major arcs by at most four times the square of the cutoff many
intervals, enlarging every radius to the common value cutoff divided by N. -/
theorem arc_integral (N : ℕ) (U : ℝ) (hN : 4 ≤ N)
    (hU : ∀ α : ℝ, major N α → ‖twisted N α‖ ≤ U) :
    energy N ≤ 8 * (Real.log (N:ℝ))^6 / (N:ℝ) * U^2 := by
  classical
  let Q := Real.log (N:ℝ) ^ 2
  let d := Q / (N:ℝ)
  let A := Finset.range (⌊Q⌋₊ + 1)
  let B := A ×ˢ A
  let ctr (v : ℕ × ℕ) := (v.2 : ℝ) / v.1
  let g (v : ℕ × ℕ) := (Set.Icc (ctr v - d) (ctr v + d)).indicator (fun _ => U^2)
  have hN4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  have hlog : (1:ℝ) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNp]
    linarith [Real.exp_one_lt_three]
  have hQ : 1 ≤ Q := one_le_pow₀ hlog
  have hd : 0 ≤ d := div_nonneg (by linarith) hNp.le
  have hca : (A.card : ℝ) ≤ 2 * Q := by
    rw [show A.card = ⌊Q⌋₊ + 1 from Finset.card_range _, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ Q by linarith)]
  have hcb : (B.card : ℝ) ≤ 4 * Q^2 := by
    rw [show B.card = A.card * A.card from Finset.card_product A A, Nat.cast_mul, ← pow_two]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hca 2).trans_eq (by ring)
  have hg (v : ℕ × ℕ) : Integrable (g v) := by
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp [Real.volume_Icc]))
  have hpos (α : ℝ) (v : ℕ × ℕ) : 0 ≤ g v α := by
    unfold g
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg U) α
  have hgint (v : ℕ × ℕ) : (∫ α : ℝ, g v α) = 2*d*U^2 := by
    unfold g
    rw [integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  let G (α : ℝ) := ∑ v ∈ B, g v α
  have hG : Integrable G := integrable_finsetSum B (fun v _ => hg v)
  have hGpos (α : ℝ) : 0 ≤ G α := Finset.sum_nonneg (fun v _ => hpos α v)
  have hdom (α : ℝ) : (if major N α then ‖twisted N α‖ ^ 2 else 0) ≤ G α := by
    split
    · next h =>
        have hpow := pow_le_pow_left₀ (norm_nonneg _) (hU α h) 2
        obtain ⟨r,a,hr,hrQ,ha,_,harc⟩ := h
        have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
        have hrN : (N : ℝ) ≤ (r : ℝ)*N := le_mul_of_one_le_left hNp.le hr'
        have rh : r ≤ ⌊Q⌋₊ := Nat.le_floor hrQ
        have hv : (r,a) ∈ B := Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le rh), Finset.mem_range.mpr
            (Nat.lt_succ_of_le (ha.trans rh))⟩
        have hdist : |α - ctr (r,a)| ≤ d :=
          harc.trans (div_le_div_of_nonneg_left (by positivity) hNp hrN)
        have hmem : α ∈ Set.Icc (ctr (r,a) - d) (ctr (r,a) + d) := by
          obtain ⟨h₁,h₂⟩ := abs_le.mp hdist
          exact ⟨by linarith, by linarith⟩
        refine hpow.trans (le_trans ?_ (Finset.single_le_sum (fun v _ => hpos α v) hv))
        exact (Set.indicator_of_mem hmem (fun _ => U^2)).symm.le
    · exact hGpos α
  unfold energy
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ ≤ ∫ α in Set.Ioc (0:ℝ) 1, G α :=
      integral_mono (arc_integrable N).1 hG.integrableOn hdom
    _ ≤ ∫ α : ℝ, G α := setIntegral_le_integral hG (ae_of_all _ hGpos)
    _ = (B.card:ℝ) * (2*d*U^2) := by
      unfold G
      rw [integral_finsetSum B (fun v _ => hg v)]
      simp only [hgint, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * Q^2 * (2*d*U^2) := mul_le_mul_of_nonneg_right hcb (by positivity)
    _ = _ := by unfold d Q; ring

end CubicEnergy

namespace CubicEnergy

open Finset Filter

/-- Fixed powers of the logarithm are absorbed by any positive power. -/
theorem log_growth (k : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ k ≤ c * (N : ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).def hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  change ‖Real.log (N : ℝ) ^ (k : ℝ)‖ ≤ c * ‖(N : ℝ) ^ s‖ at hN
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) s)] at hN
  exact (le_abs_self _).trans hN

theorem small_cutoff : ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ Real.log (N : ℝ)^2 ≤ (1/4 : ℝ) * N := by
  filter_upwards [eventually_ge_atTop 4,
    log_growth 2 (s := 1) (c := 1/4) (by norm_num) (by norm_num)] with N hN h
  exact ⟨hN, by simpa only [Real.rpow_one] using h⟩

/-- The power N^(3/4) is squared and multiplied by an arc length of order
(log N)^6 / N. -/
theorem square_rate (x D : ℝ) (hx : 0 < x) :
    8 * Real.log x ^ 6 / x * (D * x ^ (3/4 : ℝ) * Real.log x ^ 8)^2 =
    8 * D^2 * x ^ (1/2 : ℝ) * Real.log x ^ 22 := by
  have he : (x ^ (3/4 : ℝ)) ^ 2 = x ^ (1/2 : ℝ) * x := by
    rw [sq, ← Real.rpow_add hx, show (3/4:ℝ) + 3/4 = 1/2 + 1 by norm_num,
      Real.rpow_add hx, Real.rpow_one]
  rw [mul_pow, mul_pow, he]
  field_simp

/-- Extend an asymptotic bound over the finite initial segment, without
enumerating or approximating any of its terms. -/
theorem finite_extension (E : ℕ → ℝ) (s C : ℝ) (hc : 0 < C)
    (he : ∀ᶠ N : ℕ in atTop, E N ≤ C * (N : ℝ) ^ s) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 4 ≤ N → E N ≤ D * (N : ℝ) ^ s := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp he
  let a := fun k : ℕ => |E k| / (k : ℝ) ^ s
  have ha (k : ℕ) : 0 ≤ a k := by unfold a; positivity
  have hb := Finset.sum_nonneg (s := range n) (fun k _ => ha k)
  refine ⟨C + ∑ k ∈ range n, a k, by positivity, ?_⟩
  intro N hN
  rcases le_or_gt n N with h | h
  · exact (hn N h).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb)
      (Real.rpow_nonneg (by positivity) _))
  · have hp : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    apply (le_abs_self (E N)).trans
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hp s)).mp
    exact (single_le_sum (f := a) (fun k _ => ha k) (mem_range.mpr h)).trans
      (le_add_of_nonneg_left hc.le)

theorem strengthen (E : ℕ → ℝ) {D : ℝ} (hD : 0 < D)
    (h : ∀ᶠ N : ℕ in atTop, E N ≤ D * (N : ℝ) ^ (1/2 : ℝ) * Real.log (N:ℝ)^22)
    (s : ℝ) (hs : 1 / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N → E N ≤ C * (N : ℝ) ^ s := by
  apply finite_extension E s D hD
  filter_upwards [h, log_growth 22 (sub_pos.mpr hs) zero_lt_one, eventually_gt_atTop 0] with N
    hN hlog hpos
  have hp : 0 < (N : ℝ) := by exact_mod_cast hpos
  rw [one_mul] at hlog
  apply hN.trans
  calc
    _ ≤ D * (N:ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (s - 1 / 2) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hp, show (1/2 : ℝ) + (s-1/2) = s by ring]

end CubicEnergy

namespace CubicEnergy

open Filter Finset

/-- Every major arc has the same power bound, with a logarithmic loss.
We make no assertion about the complementary set of frequencies. -/
theorem arc_bound (ht : TwistBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ α : ℝ, major N α →
      ‖twisted N α‖ ≤ C * (N : ℝ) ^ (3/4 : ℝ) * Real.log (N : ℝ)^8 := by
  obtain ⟨A, ha, hA⟩ := ap_bound ht
  obtain ⟨B, hb, hB⟩ := variation
  refine ⟨A*B, mul_pos ha hb, ?_⟩
  filter_upwards [small_cutoff] with N h
  obtain ⟨hN, hsmall⟩ := h
  have hn : 0 < N := by omega
  intro α hm
  obtain ⟨q, a, hq, hq', _, _, hβ⟩ := hm
  have hqN : 4 * q ≤ N := by
    have h' : (4:ℝ) * q ≤ N := by linarith
    exact_mod_cast h'
  let β := α - (a : ℝ) / q
  have hβ' : |β| ≤ Real.log (N:ℝ)^2 / N := by
    apply hβ.trans
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq))
  rw [twisted_eq N q a α hn hq hqN]
  refine (weighted_bound N (base q a) (weight N β) _
    (fun X hX => hA N q a X hN hq hq' hX)).trans ?_
  apply (mul_le_mul_of_nonneg_left (hB N β hN hβ') (by positivity :
    0 ≤ A * (N : ℝ) ^ (3/4 : ℝ) * Real.log (N:ℝ)^6)).trans
  exact le_of_eq (by ring)

/-- The conditional estimate for twists suffices for a stronger exponent:
any power strictly greater than one half, for all N at least four. -/
theorem major_estimate (ht : TwistBound) (s : ℝ) (hs : 1/2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N → energy N ≤ C * (N:ℝ)^s := by
  obtain ⟨D, hd, hD⟩ := arc_bound ht
  apply strengthen energy (D := 8 * D^2) (by positivity) _ s hs
  filter_upwards [hD, eventually_ge_atTop 4] with N hN h4
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact (arc_integral N _ h4 hN).trans_eq (square_rate N D hn)

end CubicEnergy
