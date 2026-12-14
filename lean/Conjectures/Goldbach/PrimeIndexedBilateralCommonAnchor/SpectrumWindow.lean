import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.FixedWindow
import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveWeights
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumRank

open Finset Filter

namespace BilateralAnchor

noncomputable def specWindowA (t : ℕ) {M : ℕ} (x : ZMod M) : ℝ := w (t+x.val)
noncomputable def specWindowB (N t : ℕ) {M : ℕ} (x : ZMod M) : ℝ := w (N-(t+x.val))

private theorem spec_window_entry {N M p : ℕ} {v : ℝ} (hm : M < N / 3)
    (hr : atomRadius M ≤ M) (hl : Real.log N ≤ 32 * Real.log M)
    (hp : p ∈ rows N) (hv : 0 ≤ v ∧ v ≤ w p) :
    0 ≤ v ∧ v ≤ 32 * Real.log M ∧ (v ≠ 0 → p.Prime ∧ atomRadius M < (p : ℝ)) := by
  obtain ⟨hlow,hhigh⟩ := mem_Icc.mp hp
  have hlarge : atomRadius M < (p : ℝ) :=
    hr.trans_lt (Nat.cast_lt.mpr (hm.trans_le hlow))
  refine ⟨hv.1, hv.2.trans ?_, fun h => ⟨?_, hlarge⟩⟩
  · unfold w
    split
    next h =>
      exact (Real.log_le_log (by exact_mod_cast h.pos)
        (Nat.cast_le.mpr (by omega : p ≤ N))).trans hl
    next => exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  · by_contra hn
    exact h (le_antisymm (by simpa only [w, ite_eq_right hn] using hv.2) hv.1)

/-- Both orientations of every full window in the start band are supported
on large shifted primes, uniformly under arbitrary nonnegative restrictions. -/
theorem spec_window : ∀ᶠ N : ℕ in atTop, ∀ (M t : ℕ) [NeZero M],
    H N ≤ M → M ≤ 1100 * H N → t ∈ startBand N →
    (∀ f : ZMod M → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ specWindowA t x) →
      specSupported (t : ℤ) f) ∧
    (∀ f : ZMod M → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ specWindowB N t x) →
      specSupported ((t : ℤ)-N) f) := by
  filter_upwards [twin_size, atom_window_ready, log_height_lower, eventually_ge_atTop 100]
    with N htw hw hl hn
  intro M t hM hlo hhi ht
  have hm : 0 < M := NeZero.pos M
  have hend := hw.2.2 M t hhi ht
  have hrow := htw.2 M hhi t ht
  have hm' : M < N / 3 := by
    have ht' := (mem_Icc.mp ht).1
    have hu := (mem_Icc.mp (hrow (M-1) (mem_range.mpr (by omega))).1).2
    omega
  have hr : atomRadius M ≤ M :=
    Real.rpow_le_self_of_one_le (by exact_mod_cast hm) (by norm_num)
  have hlog : Real.log N ≤ 32 * Real.log M := by
    have h := Real.log_le_log hl.1 (Nat.cast_le.mpr hlo)
    linarith [hl.2.2, Real.log_natCast_nonneg M]
  constructor
  · intro f hf x
    have he : ((t : ℤ) + x.val).natAbs = t+x.val := by omega
    rw [he]
    exact spec_window_entry hm' hr hlog (hrow _ (mem_range.mpr x.val_lt)).1 (hf x)
  · intro f hf x
    have hx := x.val_lt
    have he : ((t : ℤ) - N + x.val).natAbs = N-(t+x.val) := by omega
    rw [he]
    exact spec_window_entry hm' hr hlog (hrow _ (mem_range.mpr hx)).2 (hf x)

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

noncomputable def specPattern (f g h k : ZMod M → ℝ) : ℝ :=
  (∑ x : ZMod M, ∑ v : ZMod M, f (x-6*v) * g (x+6*v) * h x * k v) / (M : ℝ)^2

theorem specHat_invDFT (f : ZMod M → ℝ) :
    specHat f = ZMod.dft.symm (fun x => (f x : ℂ)) := by
  funext r
  rw [ZMod.invDFT_apply, specHat, div_eq_inv_mul]
  simp only [smul_eq_mul, mul_comm]

theorem specHat_inversion (f : ZMod M → ℝ) (x : ZMod M) :
    (f x : ℂ) = ∑ a : ZMod M, specHat f a * ZMod.stdAddChar (-(x*a)) := by
  have h := congrFun (ZMod.dft.apply_symm_apply (fun y : ZMod M => (f y : ℂ))) x
  rw [← specHat_invDFT, ZMod.dft_apply] at h
  simpa only [smul_eq_mul, mul_comm] using h.symm

private theorem spec_swap_four (F : ZMod M → ZMod M → ZMod M → ZMod M → ℂ) :
    (∑ x, ∑ v, ∑ a, ∑ b, F x v a b) = ∑ a, ∑ b, ∑ x, ∑ v, F x v a b := by
  let G (p q : ZMod M × ZMod M) := F p.1 p.2 q.1 q.2
  simpa only [Fintype.sum_prod_type, G] using (sum_comm (s := univ) (t := univ) (f := G))

/-- Inverting only the two wing functions leaves the center and the
step at the indicated frequencies. No invertibility of six is required. -/
theorem spec_count (f g h k : ZMod M → ℝ) :
    (specPattern f g h k : ℂ) =
      ∑ a : ZMod M, ∑ b : ZMod M, specHat f a * specHat g b *
        specHat h (-(a+b)) * specHat k (6*(a-b)) := by
  let F (x v a b : ZMod M) :=
    (specHat f a * ZMod.stdAddChar (-((x-6*v)*a))) *
    (specHat g b * ZMod.stdAddChar (-((x+6*v)*b))) * (h x : ℂ) * (k v : ℂ)
  have he (x v : ZMod M) :
      (f (x-6*v) : ℂ) * (g (x+6*v) : ℂ) * (h x : ℂ) * (k v : ℂ) =
        ∑ a, ∑ b, F x v a b := by
    rw [specHat_inversion f, specHat_inversion g]
    simp only [F, sum_mul, mul_sum]
    rw [sum_comm]
  have hs (a b : ZMod M) :
      (∑ x, ∑ v, F x v a b) = specHat f a * specHat g b *
        specHat h (-(a+b)) * specHat k (6*(a-b)) * (M : ℂ)^2 := by
    calc
      _ = specHat f a * specHat g b *
          (∑ x : ZMod M, (h x : ℂ) * ZMod.stdAddChar (x * (-(a+b)))) *
          (∑ v : ZMod M, (k v : ℂ) * ZMod.stdAddChar (v * (6*(a-b)))) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        have hχ : ZMod.stdAddChar (-((x-6*v)*a)) * ZMod.stdAddChar (-((x+6*v)*b)) =
            ZMod.stdAddChar (x * (-(a+b))) * ZMod.stdAddChar (v * (6*(a-b))) := by
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          congr 1
          ring
        unfold F
        linear_combination (specHat f a * specHat g b * (h x : ℂ) * (k v : ℂ)) * hχ
      _ = _ := by rw [specHat_sum, specHat_sum]; ring
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp only [specPattern, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_mul, he]
  rw [div_eq_iff (pow_ne_zero _ hM), spec_swap_four F, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun b _ => hs a b

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

def specFibre (θ : ZMod M) : Finset (ZMod M × ZMod M) :=
  univ.filter fun x => 6 * (x.1 - x.2) = θ

/-- A residue x is determined by 12x and the quotient discarded in the
reduction of 12 times its least nonnegative representative modulo M. -/
private theorem spec_fibre_digit {x y : ZMod M} (h : 12 * x = 12 * y)
    (hq : 12 * x.val / M = 12 * y.val / M) : x = y := by
  have hr : 12 * x.val % M = 12 * y.val % M := by
    rw [← ZMod.val_natCast, ← ZMod.val_natCast]
    simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, h]
  have he : 12 * x.val = 12 * y.val := by
    calc
      _ = 12 * x.val % M + M * (12 * x.val / M) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hr, hq, Nat.mod_add_div]
  exact ZMod.val_injective M (by omega)

private theorem spec_fibre_projection (θ : ZMod M) (u : ZMod M → ℝ) (hu : ∀ x, 0 ≤ u x)
    (π τ : ZMod M × ZMod M → ZMod M)
    (hl : ∀ x y, π x = π y → 6 * (x.1 - x.2) = 6 * (y.1 - y.2) →
      12 * τ x = 12 * τ y)
    (hi : ∀ x y, π x = π y → τ x = τ y → x = y) :
    (∑ x ∈ specFibre θ, u (π x)) ≤ 12 * ∑ y, u y := by
  rw [← sum_fiberwise' (specFibre θ) π u, mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hc : ((specFibre θ).filter fun x => π x = a).card ≤ 12 := by
    refine le_trans ?_ (card_range 12).le
    refine card_le_card_of_injOn (fun x => 12 * (τ x).val / M) ?_ ?_
    · intro x _
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos M)]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by decide)
    · intro x hx y hy he
      obtain ⟨hx, hxa⟩ := mem_filter.mp hx
      obtain ⟨hy, hya⟩ := mem_filter.mp hy
      have hp := hxa.trans hya.symm
      have hq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      exact hi x y hp (spec_fibre_digit (hl x y hp hq) he)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hu _)

theorem spec_fibre_fst (θ : ZMod M) (u : ZMod M → ℝ) (hu : ∀ x, 0 ≤ u x) :
    (∑ x ∈ specFibre θ, u x.1) ≤ 12 * ∑ y, u y := by
  refine spec_fibre_projection θ u hu Prod.fst Prod.snd ?_ (fun _ _ => Prod.ext)
  intro x y hp hq
  linear_combination 12 * hp - 2 * hq

theorem spec_fibre_snd (θ : ZMod M) (u : ZMod M → ℝ) (hu : ∀ x, 0 ≤ u x) :
    (∑ x ∈ specFibre θ, u x.2) ≤ 12 * ∑ y, u y := by
  refine spec_fibre_projection θ u hu Prod.snd Prod.fst ?_ (fun _ _ h₂ h₁ => Prod.ext h₁ h₂)
  intro x y hp hq
  linear_combination 12 * hp + 2 * hq

theorem spec_fibre_neg_add (θ : ZMod M) (u : ZMod M → ℝ) (hu : ∀ x, 0 ≤ u x) :
    (∑ x ∈ specFibre θ, u (-(x.1+x.2))) ≤ 12 * ∑ y, u y := by
  refine spec_fibre_projection θ u hu (fun x => -(x.1+x.2)) Prod.fst ?_ ?_
  · intro x y hp hq
    linear_combination hq - 6 * hp
  · intro x y hp h₁
    refine Prod.ext h₁ ?_
    linear_combination -hp - h₁

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {α : Type*}

private theorem spec_weighted_cs (s : Finset α) (f g h : α → ℂ) :
    (∑ x ∈ s, ‖f x‖ * ‖g x‖ * ‖h x‖)^2 ≤
      (∑ x ∈ s, ‖f x‖^2 * ‖g x‖) * (∑ x ∈ s, ‖h x‖^2 * ‖g x‖) := by
  have he (x : α) : ‖f x‖ * Real.sqrt ‖g x‖ * (‖h x‖ * Real.sqrt ‖g x‖) =
      ‖f x‖ * ‖g x‖ * ‖h x‖ := by
    linear_combination ‖f x‖ * ‖h x‖ * Real.sq_sqrt (norm_nonneg (g x))
  have hc := sum_mul_sq_le_sq_mul_sq s (fun x => ‖f x‖ * Real.sqrt ‖g x‖)
    (fun x => ‖h x‖ * Real.sqrt ‖g x‖)
  simpa only [he, mul_pow, Real.sq_sqrt (norm_nonneg _)] using hc

private theorem spec_mixed_cube (s : Finset α) (f g : α → ℂ) :
    (∑ x ∈ s, ‖f x‖^2 * ‖g x‖)^3 ≤
      (∑ x ∈ s, ‖f x‖^3)^2 * (∑ x ∈ s, ‖g x‖^3) := by
  let X := ∑ x ∈ s, ‖f x‖^2 * ‖g x‖
  let Y := ∑ x ∈ s, ‖g x‖^2 * ‖f x‖
  let A := ∑ x ∈ s, ‖f x‖^3
  let B := ∑ x ∈ s, ‖g x‖^3
  have hx : X^2 ≤ A * Y := by
    simpa only [X, A, Y, pow_succ, pow_zero, one_mul] using spec_weighted_cs s f f g
  have hy : Y^2 ≤ B * X := by
    simpa only [Y, B, X, pow_succ, pow_zero, one_mul] using spec_weighted_cs s g g f
  have hx₀ : 0 ≤ X := by unfold X; positivity
  change X^3 ≤ A^2 * B
  rcases hx₀.eq_or_lt with hz | hp
  · rw [← hz, zero_pow (by decide : 3 ≠ 0)]
    unfold B
    positivity
  apply le_of_mul_le_mul_right _ hp
  calc
    X^3 * X = (X^2)^2 := by ring
    _ ≤ (A * Y)^2 := pow_le_pow_left₀ (sq_nonneg _) hx 2
    _ = A^2 * Y^2 := mul_pow _ _ _
    _ ≤ A^2 * (B * X) := mul_le_mul_of_nonneg_left hy (sq_nonneg _)
    _ = _ := by ring

/-- Cubic Hölder for complex sums, obtained from weighted Cauchy–Schwarz. -/
theorem spec_holder (s : Finset α) (f g h : α → ℂ) :
    ‖∑ x ∈ s, f x * g x * h x‖^3 ≤
      (∑ x ∈ s, ‖f x‖^3) * (∑ x ∈ s, ‖g x‖^3) * (∑ x ∈ s, ‖h x‖^3) := by
  have hn : ‖∑ x ∈ s, f x * g x * h x‖ ≤ ∑ x ∈ s, ‖f x‖ * ‖g x‖ * ‖h x‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun x => f x * g x * h x)
  have hc := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (spec_weighted_cs s f g h)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (‖∑ x ∈ s, f x * g x * h x‖^2)^3 := by ring
    _ ≤ ((∑ x ∈ s, ‖f x‖^2 * ‖g x‖) * (∑ x ∈ s, ‖h x‖^2 * ‖g x‖))^3 :=
      pow_le_pow_left₀ (sq_nonneg _) hc 3
    _ = (∑ x ∈ s, ‖f x‖^2 * ‖g x‖)^3 * (∑ x ∈ s, ‖h x‖^2 * ‖g x‖)^3 :=
      mul_pow _ _ _
    _ ≤ _ := (mul_le_mul (spec_mixed_cube s f g) (spec_mixed_cube s h g)
      (by positivity) (by positivity)).trans_eq (by ring)

variable {M : ℕ} [NeZero M]

noncomputable def specTriple (θ : ZMod M) (f g h : ZMod M → ℂ) : ℂ :=
  ∑ x ∈ specFibre θ, f x.1 * g x.2 * h (-(x.1+x.2))

theorem spec_triple_bound (θ : ZMod M) (f g h : ZMod M → ℂ) :
    ‖specTriple θ f g h‖^3 ≤
      12^3 * (∑ x, ‖f x‖^3) * (∑ x, ‖g x‖^3) * (∑ x, ‖h x‖^3) := by
  have hf := spec_fibre_fst θ (fun x => ‖f x‖^3) (fun _ => by positivity)
  have hg := spec_fibre_snd θ (fun x => ‖g x‖^3) (fun _ => by positivity)
  have hh := spec_fibre_neg_add θ (fun x => ‖h x‖^3) (fun _ => by positivity)
  refine (spec_holder (specFibre θ) (fun x => f x.1) (fun x => g x.2)
    (fun x => h (-(x.1+x.2)))).trans ?_
  refine (mul_le_mul (mul_le_mul hf hg (by positivity) (by positivity)) hh
    (by positivity) (by positivity)).trans_eq ?_
  ring

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

noncomputable def specNorm (u : ZMod M → ℝ) : ℝ := ∑ x, ‖specHat u x‖

theorem specNorm_nonneg (u : ZMod M → ℝ) : 0 ≤ specNorm u :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem specHat_mul (f g : ZMod M → ℝ) (r : ZMod M) :
    specHat (fun n => f n * g n) r = ∑ a, specHat f a * specHat g (r-a) := by
  apply mul_left_cancel₀ (show (M : ℂ) ≠ 0 by exact_mod_cast NeZero.ne M)
  rw [← specHat_sum, mul_sum]
  simp_rw [Complex.ofReal_mul, specHat_inversion f, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm (M : ℂ), ← specHat_sum, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

theorem specNorm_mul (f g : ZMod M → ℝ) :
    specNorm (fun x => f x * g x) ≤ specNorm f * specNorm g := by
  unfold specNorm
  calc
    _ ≤ ∑ r, ∑ a, ‖specHat f a‖ * ‖specHat g (r-a)‖ := by
      refine sum_le_sum fun r _ => ?_
      rw [specHat_mul]
      exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)
    _ = _ := by
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum]
      exact congrArg (‖specHat f a‖ * ·) (Equiv.sum_comp (Equiv.subRight a)
        (fun r => ‖specHat g r‖))

theorem specHat_period_zero (q : ℕ) (u : ZMod M → ℝ) (hu : ∀ x, u (x+q) = u x)
    (r : ZMod M) (hr : (q : ZMod M) * r ≠ 0) : specHat u r = 0 := by
  let F (x : ZMod M) := (u x : ℂ) * ZMod.stdAddChar (x*r)
  have hz : ZMod.stdAddChar ((q : ZMod M) * r) ≠ 1 := by
    intro he
    apply hr
    exact ZMod.injective_stdAddChar (he.trans (AddChar.map_zero_eq_one _).symm)
  have hs : (∑ x, F x) = (∑ x, F x) * ZMod.stdAddChar ((q : ZMod M)*r) := by
    calc
      _ = ∑ x, F (x+q) := (Equiv.sum_comp (Equiv.addRight (q : ZMod M)) F).symm
      _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun x _ => by
          simp only [F, hu, add_mul, AddChar.map_add_eq_mul, mul_assoc]
  have hzero : ∑ x, F x = 0 := by
    apply (mul_eq_zero.mp (show (∑ x, F x) * (1 - ZMod.stdAddChar ((q : ZMod M)*r)) = 0 by
      rw [mul_sub, mul_one, sub_eq_zero]; exact hs)).resolve_right
    exact sub_ne_zero.mpr hz.symm
  change (∑ x, F x) / (M : ℂ) = 0
  rw [hzero, zero_div]

theorem spec_period_card (M q : ℕ) [NeZero M] (hq : 0 < q) :
    ((univ : Finset (ZMod M)).filter (fun x => (q : ZMod M)*x = 0)).card ≤ q := by
  let S := (univ : Finset (ZMod M)).filter (fun x => (q : ZMod M)*x = 0)
  have hd (x : ZMod M) (hx : x ∈ S) : M ∣ q * x.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact (mem_filter.mp hx).2
  have h : S.card ≤ (range q).card := by
    apply card_le_card_of_injOn (fun x : ZMod M => q * x.val / M)
    · intro x _
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr
        (Nat.mul_lt_mul_of_pos_left x.val_lt hq))
    · intro x hx y hy he
      apply ZMod.val_injective M
      apply Nat.eq_of_mul_eq_mul_left hq
      exact (Nat.mul_div_cancel' (hd x hx)).symm.trans
        ((congrArg (M * ·) he).trans (Nat.mul_div_cancel' (hd y hy)))
  exact h.trans_eq (card_range q)

theorem specNorm_period (q : ℕ) (hq : 0 < q) (u : ZMod M → ℝ) (hu : ∀ x, u (x+q) = u x)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, |u x| ≤ C) :
    specNorm u ≤ (q : ℝ) * C := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hbound (r : ZMod M) : ‖specHat u r‖ ≤ C := by
    refine (norm_specHat_le u r).trans ((div_le_iff₀ hM).mpr ?_)
    refine (sum_le_sum fun n _ => hb n).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card, mul_comm]
  let S := (univ : Finset (ZMod M)).filter (fun x => (q : ZMod M)*x = 0)
  calc
    _ = ∑ r ∈ S, ‖specHat u r‖ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro r hr hn
      have hne : (q : ZMod M)*r ≠ 0 := fun h => hn (mem_filter.mpr ⟨hr, h⟩)
      rw [specHat_period_zero q u hu r hne, norm_zero]
    _ ≤ ∑ _r ∈ S, C := sum_le_sum fun r _ => hbound r
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (spec_period_card M q hq)) hC

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

/-- Normalized autocorrelation, centred at the chosen shift a. -/
noncomputable def specAuto (f : ZMod M → ℝ) (a v : ZMod M) : ℝ :=
  (∑ x : ZMod M, f x * f (x+v-a)) / (M : ℝ)

theorem specAuto_bounds (f : ZMod M → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (a v : ZMod M) : 0 ≤ specAuto f a v ∧ specAuto f a v ≤ 1 := by
  unfold specAuto
  constructor
  · exact div_nonneg (sum_nonneg fun x _ => mul_nonneg (hf x).1 (hf _).1) (Nat.cast_nonneg _)
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos M) : (0 : ℝ) < M), one_mul]
    calc
      _ ≤ ∑ _x : ZMod M, (1 : ℝ) := sum_le_sum fun x _ =>
        (mul_le_of_le_one_right (hf x).1 (hf _).2).trans (hf x).2
      _ = _ := by simp [ZMod.card]

/-- Translating an autocorrelation multiplies its nonnegative Fourier
coefficients by the corresponding phase. -/
theorem specHat_auto (f : ZMod M → ℝ) (a r : ZMod M) :
    specHat (specAuto f a) r =
      ((‖specHat f r‖^2 : ℝ) : ℂ) * ZMod.stdAddChar (a*r) := by
  have hs : (∑ v : ZMod M, ∑ x : ZMod M,
      (f x : ℂ) * (f (x+v-a) : ℂ) * ZMod.stdAddChar (v*r)) =
      (∑ y : ZMod M, (f y : ℂ) * ZMod.stdAddChar (y*r)) *
      (∑ x : ZMod M, (f x : ℂ) * ZMod.stdAddChar (x*(-r))) * ZMod.stdAddChar (a*r) := by
    rw [sum_comm, mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul, sum_mul]
    refine Fintype.sum_equiv ((Equiv.addLeft x).trans (Equiv.subRight a)) _ _ fun v => ?_
    have hχ : ZMod.stdAddChar (v*r) =
        ZMod.stdAddChar ((x+v-a)*r) * ZMod.stdAddChar (x*(-r)) * ZMod.stdAddChar (a*r) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [Equiv.trans_apply, Equiv.subRight_apply, Equiv.coe_addLeft]
    rw [hχ]
    ring
  rw [specHat_sum, specHat_sum, specHat_neg, mul_mul_mul_comm (M : ℂ), Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at hs
  rw [specHat]
  simp only [specAuto, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [hs]
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp

theorem norm_specHat_auto (f : ZMod M → ℝ) (a r : ZMod M) :
    ‖specHat (specAuto f a) r‖ = ‖specHat f r‖^2 := by
  rw [specHat_auto, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    show ‖ZMod.stdAddChar (a*r)‖ = 1 from Circle.norm_coe _, mul_one]

/-- Fourier inversion at zero computes the full absolute mass at every shift. -/
theorem specAuto_mass (f : ZMod M → ℝ) (a : ZMod M) :
    (∑ r, ‖specHat (specAuto f a) r‖) = specAuto f 0 0 := by
  apply Complex.ofReal_injective
  rw [specHat_inversion (specAuto f 0) 0, Complex.ofReal_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [norm_specHat_auto, specHat_auto]
  simp

theorem specAuto_l1 (f : ZMod M → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (a : ZMod M) :
    (∑ r, ‖specHat (specAuto f a) r‖) ≤ 1 := by
  rw [specAuto_mass]
  exact (specAuto_bounds f hf 0 0).2

end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable def specPeriod (P : ℕ) : ℕ := ∏ p ∈ atomPrimes P, p

noncomputable def specRough (P : ℕ) {M : ℕ} (x : ZMod M) : ℝ := roughWeight P x.val

theorem specPeriod_pos (P : ℕ) : 0 < specPeriod P :=
  prod_pos fun _ hp => (mem_atomPrimes.mp hp).1.pos

theorem specPeriod_dvd (P : ℕ) {p : ℕ} (hp : p ∈ primesTo P) : p ∣ specPeriod P := by
  unfold specPeriod
  rw [atomPrimes_eq_primesTo, Nat.floor_natCast]
  exact dvd_prod_of_mem (fun x => x) hp

variable {M : ℕ} [NeZero M]

private theorem specRough_project {p : ℕ} (h : p ∣ M) (x : ZMod M) :
    (x.val : ZMod p) = ZMod.castHom h (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.natCast_val]

theorem specRough_period (P : ℕ) (h : specPeriod P ∣ M) (x : ZMod M) :
    specRough P (x + (specPeriod P : ZMod M)) = specRough P x := by
  have he (p : ℕ) (hp : p ∈ primesTo P) :
      ((x + (specPeriod P : ZMod M)).val : ZMod p) = (x.val : ZMod p) := by
    have hd := specPeriod_dvd P hp
    rw [specRough_project (hd.trans h), map_add, map_natCast,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, add_zero, specRough_project (hd.trans h)]
  unfold specRough roughWeight
  exact if_congr (forall_congr' fun p => forall_congr' fun hp => by rw [he p hp]) rfl rfl

theorem specRough_intCast (P : ℕ) (h : specPeriod P ∣ M) (v : ℤ) :
    specRough P (v : ZMod M) = atomStepWeight P v := by
  rw [atomStepWeight_eq_rough, Nat.floor_natCast]
  unfold specRough roughWeight
  refine if_congr (forall_congr' fun p => forall_congr' fun hp => ?_) rfl rfl
  rw [specRough_project ((specPeriod_dvd P hp).trans h), map_intCast, Ne, Ne,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.natCast_eq_zero_iff, Int.natCast_dvd]

omit [NeZero M] in
theorem specRough_le (P : ℕ) (x : ZMod M) : |specRough P x| ≤ atomNorm (atomPrimes P) := by
  have hn : 0 ≤ atomNorm (atomPrimes P) :=
    zero_le_one.trans (atomNorm_one _ fun _ hp => (mem_atomPrimes.mp hp).1)
  have he : scaleM P = atomNorm (atomPrimes P) := by
    rw [atomPrimes_eq_primesTo, Nat.floor_natCast]
    rfl
  unfold specRough roughWeight
  split
  · rw [he, abs_of_nonneg hn]
  · rw [abs_zero]
    exact hn

theorem specNorm_rough (P : ℕ) (h : specPeriod P ∣ M) :
    specNorm (specRough (M := M) P) ≤ (specPeriod P : ℝ) * atomNorm (atomPrimes P) :=
  specNorm_period (specPeriod P) (specPeriod_pos P) _ (specRough_period P h) _
    (zero_le_one.trans (atomNorm_one _ fun _ hp => (mem_atomPrimes.mp hp).1))
    (specRough_le P)

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

def specWidth (M : ℕ) := 9*M / 20000
def specCentre (M : ℕ) := 3*M / 2000
def specInner (x : ZMod M) : Prop := M < 4*x.val ∧ 4*x.val < 3*M

theorem spec_range {H : ℕ} (h₁ : 990 * H ≤ M) (h₂ : M ≤ 1010 * H)
    (x v : ZMod M) (hx : x.val < specWidth M)
    (hy : (x+v-(specCentre M:ZMod M)).val < specWidth M) :
    v.val ∈ Ioc H (2*H) := by
  let y := x+v-(specCentre M:ZMod M)
  let d := y.val + specCentre M - x.val
  change y.val < specWidth M at hy
  have hd : d < M ∧ x.val ≤ y.val + specCentre M := by
    unfold d specCentre
    unfold specWidth at hx hy
    omega
  have he : (d:ZMod M) = v := by
    unfold d
    rw [Nat.cast_sub hd.2,Nat.cast_add,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    unfold y
    abel
  rw [← he,ZMod.val_natCast_of_lt hd.1,mem_Ioc]
  unfold d specCentre
  unfold specWidth at hx hy
  omega

theorem spec_no_wrap {H : ℕ} (h₁ : 990 * H ≤ M)
    {x v : ZMod M} (hx : specInner x) (hv : v.val ∈ Ioc H (2*H)) :
    (x-6*v).val = x.val - 6*v.val ∧ (x+6*v).val = x.val + 6*v.val ∧ 6*v.val ≤ x.val := by
  rw [mem_Ioc] at hv
  unfold specInner at hx
  have hl : 6*v.val ≤ x.val := by omega
  have hu : x.val + 6*v.val < M := by omega
  have he : ((x.val-6*v.val : ℕ):ZMod M) = x-6*v := by
    rw [Nat.cast_sub hl,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    norm_num
  have he' : ((x.val+6*v.val : ℕ):ZMod M) = x+6*v := by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    norm_num
  rw [← he,← he',ZMod.val_natCast_of_lt hu,ZMod.val_natCast_of_lt (by omega :
    x.val - 6*v.val < M)]
  exact ⟨rfl,rfl,hl⟩

end BilateralAnchor

open Finset Filter
open scoped Classical
namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

noncomputable def specIndicator (x : ZMod M) : ℝ :=
  if x.val < specWidth M then 1 else 0

noncomputable def specPulse : ZMod M → ℝ :=
  specAuto specIndicator (specCentre M)

omit [NeZero M] in
theorem specIndicator_bounds (x : ZMod M) : 0 ≤ specIndicator x ∧ specIndicator x ≤ 1 := by
  unfold specIndicator
  split <;> norm_num

theorem specPulse_bounds (x : ZMod M) : 0 ≤ specPulse x ∧ specPulse x ≤ 1 :=
  specAuto_bounds _ specIndicator_bounds _ _

theorem specPulse_norm (M : ℕ) [NeZero M] : specNorm (specPulse (M := M)) ≤ 1 :=
  specAuto_l1 _ specIndicator_bounds _

theorem specPulse_support {h : ℕ} (h₁ : 990*h ≤ M) (h₂ : M ≤ 1010*h)
    (v : ZMod M) (hv : v.val ∉ Ioc h (2*h)) : specPulse v = 0 := by
  unfold specPulse specAuto
  rw [sum_eq_zero,zero_div]
  intro x _
  by_cases hx : x.val < specWidth M
  · have hy : ¬(x+v-(specCentre M:ZMod M)).val < specWidth M :=
      fun h => hv (spec_range h₁ h₂ x v hx h)
    rw [show specIndicator (x+v-(specCentre M:ZMod M)) = 0 from ite_eq_right hy, mul_zero]
  · rw [show specIndicator x = 0 from ite_eq_right hx, zero_mul]

noncomputable def specCut (f : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  if specInner x then f x else 0

omit [NeZero M] in
theorem specCut_bounds {f : ZMod M → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ZMod M) :
    0 ≤ specCut f x ∧ specCut f x ≤ f x := by
  unfold specCut
  split <;> simp [hf]

omit [NeZero M] in
theorem specCut_out {f : ZMod M → ℝ} {x : ZMod M} (h : ¬specInner x) :
    specCut f x = 0 := ite_eq_right h

def specControl (f : ZMod M → ℝ) : Prop :=
  (∑ x, ‖specHat f x‖^(5/2:ℝ)) ≤ specRestriction ∧
  ∃ e : Fin (Fintype.card (ZMod M)) ≃ ZMod M, specRanked (specHat f) e

theorem spec_window_control : ∀ᶠ N : ℕ in atTop, ∀ (m t : ℕ) [NeZero m],
    H N ≤ m → m ≤ 1100*H N → t ∈ startBand N →
    (∀ f : ZMod m → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ specWindowA t x) → specControl f) ∧
    (∀ f : ZMod m → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ specWindowB N t x) → specControl f) := by
  obtain ⟨m₀,hm⟩ := eventually_atTop.mp spec_restriction
  filter_upwards [spec_window,height_tendsto.eventually_ge_atTop m₀] with N h hN
  intro m t h₀ h₁ h₂ ht
  obtain ⟨ha,hb⟩ := h m t h₁ h₂ ht
  exact ⟨fun f hf => hm m (hN.trans h₁) _ f (ha f hf),
    fun f hf => hm m (hN.trans h₁) _ f (hb f hf)⟩

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem specPattern_nonneg {M : ℕ} [NeZero M] (f g h k : ZMod M → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hk : ∀ v, 0 ≤ k v) : 0 ≤ specPattern f g h k :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun v _ => mul_nonneg
    (mul_nonneg (mul_nonneg (hf _) (hg _)) (hh x)) (hk v)) (sq_nonneg _)

private theorem spec_step_sum {M h : ℕ} [NeZero M] (hm : 990*h ≤ M) (A : ℕ → ℝ) :
    (∑ v : ZMod M, if v.val ∈ Ioc h (2*h) then A v.val else 0) =
      ∑ v ∈ Ioc h (2*h), A v := by
  have hs : Ioc h (2*h) ⊆ range M := by
    intro v hv
    rw [mem_Ioc] at hv
    rw [mem_range]
    omega
  rw [spec_sum_val M (fun v => if v ∈ Ioc h (2*h) then A v else 0),
    ← sum_filter, filter_mem_eq_of_subset hs]

private theorem spec_point_le {a b c d a' b' c' d' : ℝ}
    (ha : 0 ≤ a ∧ a ≤ a') (hb : 0 ≤ b ∧ b ≤ b')
    (hc : 0 ≤ c ∧ c ≤ c') (hd : 0 ≤ d ∧ d ≤ d') :
    a * b * c * d ≤ a' * b' * c' * d' := by
  have ha' := ha.1.trans ha.2
  have hb' := hb.1.trans hb.2
  have hc' := hc.1.trans hc.2
  exact mul_le_mul
    (mul_le_mul (mul_le_mul ha.2 hb.2 hb.1 ha') hc.2 hc.1 (mul_nonneg ha' hb'))
    hd.2 hd.1 (mul_nonneg (mul_nonneg ha' hb') hc')

/-- The reflection exchanges the two wings. The inner support ensures
that both shifts agree with their integer lifts throughout the step band. -/
theorem spec_compare (N M t P : ℕ) [NeZero M] (ht : t + M ≤ N)
    (hm : 990 * H N ≤ M) (hP : 3 ≤ P)
    (f g k : ZMod M → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ specWindowA t x)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ specWindowB N t x)
    (hinner : ∀ x, ¬specInner x → f x = 0 ∧ g x = 0)
    (hk : ∀ v, 0 ≤ k v ∧ k v ≤ roughWeight P v.val)
    (hband : ∀ v : ZMod M, v.val ∉ Ioc (H N) (2*H N) → k v = 0) :
    specPattern f f g k + specPattern g g f k ≤ atomTwin N M t P / (M : ℝ)^2 := by
  let W (u v : ℕ) := roughWeight P v * w u * w (N-u-6*v) * w (N-u+6*v)
  have hw (u v : ℕ) : 0 ≤ W u v :=
    mul_nonneg (mul_nonneg (mul_nonneg (roughWeight_nonneg hP v) (w_nonneg u))
      (w_nonneg _)) (w_nonneg _)
  let A (i : ℕ) := (∑ v ∈ Ioc (H N) (2*H N), W (t+i) v) +
    (∑ v ∈ Ioc (H N) (2*H N), W (N-(t+i)) v)
  have he : atomTwin N M t P = ∑ x : ZMod M, A x.val := (spec_sum_val M A).symm
  rw [specPattern, specPattern, ← add_div, he]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold A
  rw [← sum_add_distrib, ← sum_add_distrib,
    ← spec_step_sum hm (fun v => W (t+x.val) v + W (N-(t+x.val)) v)]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : v.val ∈ Ioc (H N) (2*H N)
  · rw [ite_eq_left hv]
    by_cases hx : specInner x
    · obtain ⟨hminus,hplus,hlo⟩ := spec_no_wrap hm hx hv
      have hx' := x.val_lt
      have e₁ : t + (x.val - 6*v.val) = N - (N-(t+x.val)) - 6*v.val := by omega
      have e₂ : t + (x.val + 6*v.val) = N - (N-(t+x.val)) + 6*v.val := by omega
      have e₃ : N - (t + (x.val - 6*v.val)) = N - (t+x.val) + 6*v.val := by omega
      have e₄ : N - (t + (x.val + 6*v.val)) = N - (t+x.val) - 6*v.val := by omega
      refine (add_le_add
        (spec_point_le (hf (x-6*v)) (hf (x+6*v)) (hg x) (hk v))
        (spec_point_le (hg (x-6*v)) (hg (x+6*v)) (hf x) (hk v))).trans_eq ?_
      simp only [specWindowA, specWindowB, W, hminus, hplus]
      rw [e₃, e₄, e₁, e₂]
      ring
    · obtain ⟨hf0,hg0⟩ := hinner x hx
      simp only [hf0,hg0,mul_zero,zero_mul,add_zero]
      exact add_nonneg (hw _ _) (hw _ _)
  · simp only [ite_eq_right hv, hband v hv, mul_zero, add_zero, le_refl]

end BilateralAnchor

open Finset Filter Topology
namespace BilateralAnchor

variable {α : Type*} [Fintype α]

noncomputable def specKeep (f : α → ℂ) (e : Fin (Fintype.card α) ≃ α) (J : ℕ) (x : α) : ℂ :=
  if (e.symm x).val < J then f x else 0

theorem specKeep_total {f : α → ℂ} {e : Fin (Fintype.card α) ≃ α}
    (hf : specRanked f e) (J : ℕ) :
    ∑ x, ‖specKeep f e J x‖^3 ≤ specTail 0 := by
  refine le_trans (sum_le_sum fun x _ => ?_) (specRanked_total hf)
  unfold specKeep
  split
  · exact le_rfl
  · simp only [norm_zero, zero_pow (by decide : 3 ≠ 0)]
    positivity

theorem specKeep_tail {f : α → ℂ} {e : Fin (Fintype.card α) ≃ α}
    (hf : specRanked f e) (J : ℕ) :
    ∑ x, ‖(f - specKeep f e J) x‖^3 ≤ specTail J := by
  refine le_trans (le_of_eq ?_) (hf.2 J)
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (e.symm x).val < J
  · simp [specKeep, h, not_le.mpr h]
  · simp [specKeep, h, le_of_not_gt h]

noncomputable def specTruncError (J : ℕ) : ℝ :=
  3 * (12^3 * specTail J * specTail 0 * specTail 0)^(1/3 : ℝ)

theorem specTruncError_nonneg (J : ℕ) : 0 ≤ specTruncError J := by
  have h₀ := specTail_nonneg 0
  have hj := specTail_nonneg J
  unfold specTruncError
  positivity

theorem specTruncError_top : Tendsto specTruncError atTop (𝓝 0) := by
  have h : Tendsto (fun J => 12^3 * specTail J * specTail 0 * specTail 0) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (((specTail_top.const_mul (12^3 : ℝ)).mul_const (specTail 0)).mul_const (specTail 0))
  unfold specTruncError
  simpa only [mul_zero] using
    (h.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1/3)).const_mul 3

variable {M : ℕ} [NeZero M]

theorem spec_triple_cap (θ : ZMod M) {f g h : ZMod M → ℂ} {i j k : ℕ}
    (hf : ∑ x, ‖f x‖^3 ≤ specTail i) (hg : ∑ x, ‖g x‖^3 ≤ specTail j)
    (hh : ∑ x, ‖h x‖^3 ≤ specTail k) :
    ‖specTriple θ f g h‖ ≤ (12^3 * specTail i * specTail j * specTail k)^(1/3 : ℝ) := by
  have hi := specTail_nonneg i
  have hj := specTail_nonneg j
  have hk := specTail_nonneg k
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), show 1 / 3 * (↑(3 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]
  refine (spec_triple_bound θ f g h).trans ?_
  gcongr

/-- A common cutoff in the three independently ordered lists gives an error
independent of the modulus and of the frequency of the step weight. -/
theorem spec_truncate (θ : ZMod M) (J : ℕ) {f g h : ZMod M → ℂ}
    {e d l : Fin (Fintype.card (ZMod M)) ≃ ZMod M}
    (hf : specRanked f e) (hg : specRanked g d) (hh : specRanked h l) :
    ‖specTriple θ f g h -
      specTriple θ (specKeep f e J) (specKeep g d J) (specKeep h l J)‖ ≤ specTruncError J := by
  let F := specKeep f e J
  let G := specKeep g d J
  let H := specKeep h l J
  have he : specTriple θ f g h - specTriple θ F G H =
      specTriple θ (f-F) g h + specTriple θ F (g-G) h + specTriple θ F G (h-H) := by
    unfold specTriple
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Pi.sub_apply]
    ring
  have h₁ := spec_triple_cap θ (specKeep_tail hf J) (specRanked_total hg) (specRanked_total hh)
  have h₂ := spec_triple_cap θ (specKeep_total hf J) (specKeep_tail hg J) (specRanked_total hh)
  have h₃ := spec_triple_cap θ (specKeep_total hf J) (specKeep_total hg J) (specKeep_tail hh J)
  rw [mul_right_comm (12^3 : ℝ) (specTail 0) (specTail J)] at h₂
  rw [mul_right_comm (12^3 * specTail 0) (specTail 0) (specTail J),
    mul_right_comm (12^3 : ℝ) (specTail 0) (specTail J)] at h₃
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃
    |>.trans_eq ?_)
  unfold specTruncError
  ring

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

noncomputable def specPairing (f g h k : ZMod M → ℂ) :=
  ∑ a, ∑ b, f a * g b * h (-(a+b)) * k (6*(a-b))

theorem spec_split (f g h k : ZMod M → ℂ) :
    specPairing f g h k = ∑ θ, specTriple θ f g h * k θ := by
  let F := fun p : ZMod M × ZMod M => f p.1 * g p.2 * h (-(p.1+p.2))
  let q := fun p : ZMod M × ZMod M => 6 * (p.1-p.2)
  have he (θ : ZMod M) : specTriple θ f g h * k θ =
      ∑ p ∈ univ.filter (fun p => q p = θ), F p * k (q p) := by
    rw [specTriple,sum_mul]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  simp_rw [he]
  rw [sum_fiberwise_of_maps_to (g := q)
    (fun p (_ : p ∈ (univ : Finset (ZMod M × ZMod M))) => mem_univ (q p))
    (fun p => F p * k (q p)),Fintype.sum_prod_type]
  rfl

theorem spec_pairing (f g h k : ZMod M → ℝ) :
    (specPattern f g h k:ℂ) = specPairing (specHat f) (specHat g) (specHat h) (specHat k) :=
  spec_count f g h k

theorem spec_pairing_error (f g h f' g' h' k : ZMod M → ℂ) (δ : ℝ)
    (he : ∀ θ, ‖specTriple θ f g h - specTriple θ f' g' h'‖ ≤ δ) :
    ‖specPairing f g h k - specPairing f' g' h' k‖ ≤ δ * ∑ θ, ‖k θ‖ := by
  rw [spec_split,spec_split,← sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun θ _ => ?_)
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (he θ) (norm_nonneg _)

end BilateralAnchor

open Filter Finset Topology
namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

noncomputable def specGate (P : ℕ) (v : ZMod M) : ℝ :=
  specPulse v * specRough P v

noncomputable def specGateCost (P : ℕ) := (specPeriod P : ℝ) * atomNorm (atomPrimes P)

theorem specGate_norm (P : ℕ) (h : specPeriod P ∣ M) :
    specNorm (specGate (M := M) P) ≤ specGateCost P := by
  exact (specNorm_mul _ _).trans ((mul_le_of_le_one_left (specNorm_nonneg _)
    (specPulse_norm M)).trans (specNorm_rough P h))

theorem specGate_bounds (P : ℕ) (hp : 3 ≤ P) (v : ZMod M) :
    0 ≤ specGate P v ∧ specGate P v ≤ roughWeight P v.val := by
  have hu := roughWeight_nonneg hp v.val
  exact ⟨mul_nonneg (specPulse_bounds v).1 hu, mul_le_of_le_one_left hu (specPulse_bounds v).2⟩

theorem specGate_support (P : ℕ) {h : ℕ} (h₁ : 990*h ≤ M) (h₂ : M ≤ 1010*h)
    (v : ZMod M) (hv : v.val ∉ Ioc h (2*h)) : specGate P v = 0 := by
  rw [specGate,specPulse_support h₁ h₂ v hv,zero_mul]

noncomputable def specA (t : ℕ) : ZMod M → ℝ := specCut (specWindowA t)
noncomputable def specB (N t : ℕ) : ZMod M → ℝ := specCut (specWindowB N t)

omit [NeZero M] in
theorem specA_bounds (t : ℕ) (x : ZMod M) : 0 ≤ specA t x ∧ specA t x ≤ specWindowA t x :=
  specCut_bounds (fun _ => w_nonneg _) x

omit [NeZero M] in
theorem specB_bounds (N t : ℕ) (x : ZMod M) :
    0 ≤ specB N t x ∧ specB N t x ≤ specWindowB N t x :=
  specCut_bounds (fun _ => w_nonneg _) x

theorem specGate_compare (N t P : ℕ) (ht : t + M ≤ N)
    (hm : 990 * H N ≤ M) (hm' : M ≤ 1010 * H N) (hp : 3 ≤ P) :
    specPattern (specA (M := M) t) (specA t) (specB N t) (specGate P) +
    specPattern (specB (M := M) N t) (specB N t) (specA t) (specGate P) ≤
      atomTwin N M t P / (M : ℝ)^2 :=
  spec_compare _ _ _ _ ht hm hp _ _ _ (specA_bounds _) (specB_bounds _ _)
    (fun _ h => ⟨specCut_out h,specCut_out h⟩) (specGate_bounds _ hp) (specGate_support _ hm hm')

/-- Truncation only involves the three prime positions. The step still
has its full Fourier expansion, uniformly summable for each fixed P. -/
theorem specGate_trunc (P J : ℕ) (hP : specPeriod P ∣ M)
    (f g h : ZMod M → ℝ) {e d l : Fin (Fintype.card (ZMod M)) ≃ ZMod M}
    (hf : specRanked (specHat f) e) (hg : specRanked (specHat g) d) (hh : specRanked (specHat h) l) :
    ‖(specPattern f g h (specGate P):ℂ) - specPairing
      (specKeep (specHat f) e J) (specKeep (specHat g) d J)
      (specKeep (specHat h) l J) (specHat (specGate P))‖ ≤ specTruncError J * specGateCost P := by
  rw [spec_pairing]
  exact (spec_pairing_error _ _ _ _ _ _ _ _ (fun θ => spec_truncate θ J hf hg hh)).trans
    (mul_le_mul_of_nonneg_left (specGate_norm _ hP) (specTruncError_nonneg _))

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {α : Type*} [Fintype α] [Zero α]

/-- Extend an enumeration to a common index type across varying moduli. -/
def specAt (e : Fin (Fintype.card α) ≃ α) (i : ℕ) : α :=
  if hi : i < Fintype.card α then e ⟨i, hi⟩ else 0

theorem specAt_of_lt (e : Fin (Fintype.card α) ≃ α) {i : ℕ} (hi : i < Fintype.card α) :
    specAt e i = e ⟨i, hi⟩ := dite_eq_left hi

theorem specAt_sum (e : Fin (Fintype.card α) ≃ α) (J : ℕ) (hJ : J ≤ Fintype.card α)
    (F : α → ℂ) :
    (∑ x ∈ univ.filter (fun x => (e.symm x).val < J), F x) =
      ∑ i ∈ range J, F (specAt e i) := by
  symm
  refine sum_bij' (fun i _ => specAt e i) (fun x _ => (e.symm x).val) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := mem_range.mp hi
    rw [mem_filter, specAt_of_lt e (hi'.trans_le hJ), e.symm_apply_apply]
    exact ⟨mem_univ _, hi'⟩
  · exact fun x hx => mem_range.mpr (mem_filter.mp hx).2
  · intro i hi
    rw [specAt_of_lt e ((mem_range.mp hi).trans_le hJ), e.symm_apply_apply]
  · intro x _
    rw [specAt_of_lt e (e.symm x).isLt]
    exact e.apply_symm_apply x
  · exact fun _ _ => rfl

noncomputable def specPrefix (J : ℕ) (F : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ i ∈ range J, ∑ j ∈ range J, ∑ m ∈ range J, F i j m

variable {M : ℕ} [NeZero M]

noncomputable def specRankTerm (f g h k : ZMod M → ℂ)
    (e d l : Fin (Fintype.card (ZMod M)) ≃ ZMod M) (i j m : ℕ) : ℂ :=
  if specAt e i + specAt d j + specAt l m = 0 then
    f (specAt e i) * g (specAt d j) * h (specAt l m) * k (6 * (specAt e i - specAt d j))
  else 0

/-- The three frequency cutoffs are independent. Expanding the third by
the exact relation on frequencies leaves a triple sum on a fixed index set. -/
theorem spec_rank_sum (f g h k : ZMod M → ℂ)
    (e d l : Fin (Fintype.card (ZMod M)) ≃ ZMod M) (J : ℕ)
    (hJ : J ≤ Fintype.card (ZMod M)) :
    specPairing (specKeep f e J) (specKeep g d J) (specKeep h l J) k =
      specPrefix J (specRankTerm f g h k e d l) := by
  let F (a b c : ZMod M) :=
    if a+b+c = 0 then f a * g b * h c * k (6*(a-b)) else 0
  have hc (a b : ZMod M) :
      (∑ m ∈ range J, F a b (specAt l m)) =
        f a * g b * specKeep h l J (-(a+b)) * k (6*(a-b)) := by
    rw [← specAt_sum l J hJ (F a b)]
    have he (c : ZMod M) : a+b+c = 0 ↔ c = -(a+b) := by
      rw [add_comm (a+b) c, add_eq_zero_iff_eq_neg]
    simp only [F, he, sum_ite_eq', mem_filter, mem_univ, true_and, specKeep]
    split <;> simp
  have hb (a : ZMod M) :
      (∑ j ∈ range J, ∑ m ∈ range J, F a (specAt d j) (specAt l m)) =
        ∑ b, f a * specKeep g d J b * specKeep h l J (-(a+b)) * k (6*(a-b)) := by
    simp_rw [hc]
    rw [← specAt_sum d J hJ (fun b => f a * g b * specKeep h l J (-(a+b)) * k (6*(a-b))),
      sum_filter]
    refine sum_congr rfl fun b _ => ?_
    unfold specKeep
    split <;> simp
  change _ = ∑ i ∈ range J, ∑ j ∈ range J, ∑ m ∈ range J, F (specAt e i) (specAt d j) (specAt l m)
  simp_rw [hb]
  rw [← specAt_sum e J hJ (fun a =>
    ∑ b, f a * specKeep g d J b * specKeep h l J (-(a+b)) * k (6*(a-b))), sum_filter]
  unfold specPairing
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : (e.symm a).val < J <;> simp [specKeep, ha]

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

private theorem spec_overlap (x v : ZMod M) :
    (x.val < specWidth M ∧ (x+v-(specCentre M : ZMod M)).val < specWidth M) ↔
      x.val ∈ Ico (specCentre M - v.val)
        (min (specWidth M) (specCentre M + specWidth M - v.val)) := by
  have hw : specWidth M ≤ specCentre M := by unfold specWidth specCentre; omega
  have hc : specCentre M + specWidth M ≤ M := by unfold specWidth specCentre; omega
  rw [mem_Ico]
  constructor
  · rintro ⟨hx,hy⟩
    let y := x+v-(specCentre M : ZMod M)
    let d := y.val + specCentre M - x.val
    change y.val < specWidth M at hy
    have hd : d < M ∧ x.val ≤ y.val + specCentre M := by unfold d; omega
    have he : (d : ZMod M) = v := by
      unfold d
      rw [Nat.cast_sub hd.2, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      unfold y
      abel
    rw [← he, ZMod.val_natCast_of_lt hd.1]
    unfold d
    omega
  · intro h
    have h₁ : specCentre M ≤ x.val + v.val := by omega
    have h₂ : x.val + v.val - specCentre M < M := by omega
    have he : ((x.val + v.val - specCentre M : ℕ) : ZMod M) =
        x+v-(specCentre M : ZMod M) := by
      rw [Nat.cast_sub h₁, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [← he, ZMod.val_natCast_of_lt h₂]
    omega

/-- The two indicator intervals overlap on an ordinary interval of integers. -/
theorem specPulse_eq (v : ZMod M) :
    specPulse v =
      ((specWidth M - (Int.natAbs ((v.val : ℤ) - specCentre M)) : ℕ) : ℝ) / M := by
  let I := Ico (specCentre M - v.val) (min (specWidth M) (specCentre M + specWidth M - v.val))
  have hs : I ⊆ range M := by
    intro x hx
    have h := mem_Ico.mp hx
    rw [mem_range]
    unfold specWidth at h
    omega
  have hc : I.card = specWidth M - (Int.natAbs ((v.val : ℤ) - specCentre M)) := by
    unfold I
    rw [Nat.card_Ico]
    omega
  unfold specPulse specAuto
  congr 1
  calc
    _ = ∑ x : ZMod M, if x.val ∈ I then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      unfold I
      simp only [← spec_overlap, specIndicator, ite_mul, one_mul, zero_mul, ite_and]
    _ = _ := by
      rw [spec_sum_val M (fun n => if n ∈ I then (1 : ℝ) else 0), ← sum_filter,
        filter_mem_eq_of_subset hs, sum_const, nsmul_eq_mul, mul_one, hc]

private theorem spec_round_error (a b m : ℕ) (hb : 0 < b) (hm : 0 < m) :
    |((a*m/b : ℕ) : ℝ)/m - (a : ℝ)/b| ≤ 1/(m : ℝ) := by
  have h₁ : ((a*m/b : ℕ) : ℝ) * b ≤ (a : ℝ) * m := by
    exact_mod_cast Nat.div_mul_le_self (a*m) b
  have h₂ : (a : ℝ) * m < ((a*m/b : ℕ) : ℝ) * b + b := by
    exact_mod_cast (Nat.lt_div_mul_add hb : a*m < a*m/b*b + b)
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private theorem specPulse_scaled (v : ZMod M) :
    specPulse v = max 0 ((specWidth M : ℝ)/M - |(v.val : ℝ)/M - (specCentre M : ℝ)/M|) := by
  let d := Int.natAbs ((v.val : ℤ) - specCentre M)
  have hd : (d : ℝ) = |(v.val : ℝ) - specCentre M| := by
    unfold d
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
      Int.cast_natCast, Int.cast_natCast]
  have he : ((specWidth M - d : ℕ) : ℝ) = max 0 ((specWidth M : ℝ) - d) := by
    rcases le_total d (specWidth M) with h|h
    · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
        max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  rw [specPulse_eq, he, hd, ← max_div_div_right (Nat.cast_nonneg M : (0 : ℝ) ≤ M),
    zero_div, sub_div, ← sub_div (v.val : ℝ), abs_div, abs_of_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

/-- Rounding the two defining parameters changes the normalized triangular
profile by at most two lattice units. -/
theorem specPulse_approx (v : ZMod M) :
    ‖specPulse v - max 0 (9/20000 - |(v.val : ℝ)/M - 3/2000|)‖ ≤ 2 / (M : ℝ) := by
  have hw : |(specWidth M : ℝ)/M - 9/20000| ≤ 1 / (M : ℝ) := by
    simpa only [specWidth, Nat.cast_ofNat] using
      spec_round_error 9 20000 M (by decide) (NeZero.pos M)
  have hc : |(specCentre M : ℝ)/M - 3/2000| ≤ 1 / (M : ℝ) := by
    simpa only [specCentre, Nat.cast_ofNat] using
      spec_round_error 3 2000 M (by decide) (NeZero.pos M)
  have hsub : abs (|(v.val : ℝ)/M - (specCentre M : ℝ)/M| - |(v.val : ℝ)/M - 3/2000|) ≤
      1 / (M : ℝ) := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hc
  rw [Real.norm_eq_abs, specPulse_scaled, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hw hsub).trans_eq (by rw [← add_div]; norm_num))

end BilateralAnchor

open Filter Topology Finset
namespace BilateralAnchor

def specReady (N M t : ℕ) : Prop :=
  0 < M ∧ 990*H N ≤ M ∧ M ≤ 1010*H N ∧ t+M ≤ N ∧
    ∀ [NeZero M], specControl (specA (M := M) t) ∧ specControl (specB (M := M) N t)

theorem spec_ready {b t m : ℕ → ℕ}
    (hb : Tendsto b atTop atTop) (ht : ∀ k, t k ∈ startBand (b k))
    (hr : Tendsto (fun k => (m k : ℝ) / H (b k)) atTop (𝓝 1000)) :
    ∀ᶠ k in atTop, specReady (b k) (m k) (t k) := by
  filter_upwards [hb.eventually atom_window_ready,hb.eventually spec_window_control,
    (height_tendsto.comp hb).eventually_gt_atTop 0,
    hr.eventually (lt_mem_nhds (by norm_num : (990:ℝ)<1000)),
    hr.eventually (gt_mem_nhds (by norm_num : (1000:ℝ)<1010))] with k hN hs hH h₁ h₂
  have hh : 0 < H (b k) := hH
  have hp : 0 < (H (b k):ℝ) := Nat.cast_pos.mpr hh
  have hm : 990 * H (b k) ≤ m k := by exact_mod_cast ((lt_div_iff₀ hp).mp h₁).le
  have hu : m k ≤ 1010 * H (b k) := by exact_mod_cast ((div_lt_iff₀ hp).mp h₂).le
  have hl : m k ≤ 1100 * H (b k) := by omega
  refine ⟨by omega,hm,hu,hN.2.2 _ _ hl (ht k),?_⟩
  intro _
  obtain ⟨ha,hb'⟩ := hs _ _ (by omega : H (b k) ≤ m k) hl (ht k)
  exact ⟨ha _ (specA_bounds _),hb' _ (specB_bounds _ _)⟩

noncomputable def specTwin (N M t P : ℕ) [NeZero M] : ℝ :=
  specPattern (specA (M := M) t) (specA t) (specB N t) (specGate P) +
    specPattern (specB (M := M) N t) (specB N t) (specA t) (specGate P)

theorem specTwin_bounds (N M t P : ℕ) [NeZero M] (h : specReady N M t)
    (hP : 3 ≤ P) (η : ℝ) (hη : 0 < η) (he : atomTwin N M t P ≤ η * (H N:ℝ)^2) :
    0 ≤ specTwin N M t P ∧ specTwin N M t P ≤ η := by
  obtain ⟨hp,hm,hu,ht,_⟩ := h
  have ha := fun x : ZMod M => (specA_bounds t x).1
  have hb := fun x : ZMod M => (specB_bounds N t x).1
  have hk := fun x : ZMod M => (specGate_bounds P hP x).1
  refine ⟨add_nonneg (specPattern_nonneg _ _ _ _ ha ha hb hk)
    (specPattern_nonneg _ _ _ _ hb hb ha hk), ?_⟩
  refine (specGate_compare N t P ht hm hu hP).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (by omega : H N ≤ M)) 2) hη.le)

end BilateralAnchor

open Filter Finset Topology
namespace BilateralAnchor

/-- One actual integer window with both orientations. -/
structure specFrame where
  N : ℕ
  M : ℕ
  t : ℕ
  ready : specReady N M t

namespace specFrame
instance (d : specFrame) : NeZero d.M := ⟨d.ready.1.ne'⟩

noncomputable def weight (d : specFrame) (j : Bool) : ZMod d.M → ℝ :=
  if j then specB d.N d.t else specA d.t

theorem control (d : specFrame) (j : Bool) : specControl (d.weight j) := by
  have hc : specControl (specA (M := d.M) d.t) ∧ specControl (specB (M := d.M) d.N d.t) :=
    d.ready.2.2.2.2
  cases j
  · exact hc.1
  · exact hc.2

noncomputable def order (d : specFrame) (j : Bool) :
    Fin (Fintype.card (ZMod d.M)) ≃ ZMod d.M :=
  Classical.choose (d.control j).2

theorem ranked (d : specFrame) (j : Bool) :
    specRanked (specHat (d.weight j)) (d.order j) :=
  Classical.choose_spec (d.control j).2

noncomputable def count (d : specFrame) (P : ℕ) (j : Bool) : ℝ :=
  specPattern (d.weight j) (d.weight j) (d.weight (!j)) (specGate P)

theorem count_nonneg (d : specFrame) (P : ℕ) (hp : 3 ≤ P) (j : Bool) :
    0 ≤ d.count P j := by
  have hf (i : Bool) (x : ZMod d.M) : 0 ≤ d.weight i x := by
    cases i
    · exact (specA_bounds _ _).1
    · exact (specB_bounds _ _ _).1
  exact specPattern_nonneg _ _ _ _ (hf _) (hf _) (hf _) (fun v => (specGate_bounds P hp v).1)

theorem count_bounds (d : specFrame) (P : ℕ) (hp : 3 ≤ P) (η : ℝ) (hη : 0 < η)
    (he : atomTwin d.N d.M d.t P ≤ η * (H d.N:ℝ)^2) (j : Bool) :
    0 ≤ d.count P j ∧ d.count P j ≤ η := by
  have hs : d.count P false + d.count P true ≤ η :=
    (specTwin_bounds _ _ _ _ d.ready hp η hη he).2
  refine ⟨d.count_nonneg P hp j, le_trans ?_ hs⟩
  cases j
  · exact le_add_of_nonneg_right (d.count_nonneg P hp _)
  · exact le_add_of_nonneg_left (d.count_nonneg P hp _)

noncomputable def term (d : specFrame) (P : ℕ) (j : Bool) : ℕ → ℕ → ℕ → ℂ :=
  specRankTerm (specHat (d.weight j)) (specHat (d.weight j))
    (specHat (d.weight (!j))) (specHat (specGate P)) (d.order j) (d.order j) (d.order (!j))

theorem approx (d : specFrame) (P J : ℕ) (j : Bool) (hq : specPeriod P ∣ d.M) (hJ : J ≤ d.M) :
    ‖(d.count P j:ℂ) - specPrefix J (d.term P j)‖ ≤ specTruncError J * specGateCost P := by
  unfold term
  rw [← spec_rank_sum _ _ _ _ _ _ _ J (by rwa [ZMod.card])]
  exact specGate_trunc P J hq _ _ _ (d.ranked j) (d.ranked j) (d.ranked (!j))

end specFrame
end BilateralAnchor

open Filter Topology
namespace BilateralAnchor

/-- A common subsequence for all complex coefficients and all relations.
Each coefficient is clipped only at the finitely many indices where its own
bound fails. The truth values are coordinates in a discrete two-point space. -/
theorem spec_diagonal {ι κ : Type*} [Countable ι] [Countable κ]
    (F : ι → ℕ → ℂ) (R : ι → ℝ) (h : ∀ i, ∀ᶠ n in atTop, ‖F i n‖ ≤ R i)
    (P : κ → ℕ → Prop) :
    ∃ (σ : ℕ → ℕ) (f : ι → ℂ) (Q : κ → Prop), StrictMono σ ∧
      (∀ i, Tendsto (fun n => F i (σ n)) atTop (𝓝 (f i))) ∧
      (∀ j, ∀ᶠ n in atTop, P j (σ n) ↔ Q j) := by
  classical
  let x (n : ℕ) : (ι → ℂ) × (κ → Bool) :=
    (fun i => if ‖F i n‖ ≤ R i then F i n else 0, fun j => decide (P j n))
  let S := Set.pi Set.univ (fun i => Metric.closedBall (0 : ℂ) |R i|)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hx (n) : x n ∈ S ×ˢ (Set.univ : Set (κ → Bool)) := by
    refine ⟨fun i _ => ?_, Set.mem_univ _⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [x]
    split
    · exact le_trans ‹_› (le_abs_self _)
    · rw [norm_zero]
      exact abs_nonneg _
  obtain ⟨⟨f, q⟩, _, σ, hσ, ht⟩ := (hS.prod isCompact_univ).tendsto_subseq hx
  rw [nhds_prod_eq] at ht
  refine ⟨σ, f, fun j => q j = true, hσ, ?_, ?_⟩
  · intro i
    refine (tendsto_pi_nhds.mp ht.fst i).congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually (h i)] with n hn
    exact ite_eq_left hn
  · intro j
    have hj : Tendsto (fun n => decide (P j (σ n))) atTop (𝓝 (q j)) :=
      tendsto_pi_nhds.mp ht.snd j
    rw [nhds_discrete, tendsto_pure] at hj
    filter_upwards [hj] with n hn
    rw [← hn, decide_eq_true_eq]

/-- The approximation is required only eventually for each fixed cutoff.
There is no uniform starting index in the cutoff. -/
theorem spec_iterated (g : ℕ → ℂ) (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ)
    (ha : ∀ J, Tendsto (a J) atTop (𝓝 (b J))) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ J, ∀ᶠ n in atTop, ‖g n - a J n‖ ≤ e J) :
    ∃ z : ℂ, Tendsto g atTop (𝓝 z) ∧ Tendsto b atTop (𝓝 z) := by
  have hdist (i j : ℕ) : dist (b i) (b j) ≤ e i + e j := by
    apply le_of_tendsto ((ha i).dist (ha j))
    filter_upwards [h i, h j] with n hi hj
    refine (dist_triangle (a i n) (g n) (a j n)).trans (add_le_add ?_ ?_)
    · rw [dist_comm, dist_eq_norm]
      exact hi
    · rw [dist_eq_norm]
      exact hj
  have hc : CauchySeq b := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨J, fun i hi j hj => ?_⟩
    exact (hdist i j).trans_lt ((add_lt_add (hJ i hi) (hJ j hj)).trans_eq (add_halves ε))
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, Metric.tendsto_nhds.mpr ?_, hz⟩
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨J, hJ, hb⟩ := ((he.eventually (gt_mem_nhds hε')).and
    (Metric.tendsto_nhds.mp hz _ hε')).exists
  filter_upwards [h J, Metric.tendsto_nhds.mp (ha J) _ hε'] with n hn hn'
  rw [← dist_eq_norm] at hn
  refine (dist_triangle (g n) (a J n) z).trans_lt ?_
  have ht := dist_triangle (a J n) (b J) z
  linarith

end BilateralAnchor
