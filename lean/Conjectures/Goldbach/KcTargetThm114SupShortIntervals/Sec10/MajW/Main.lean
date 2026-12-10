import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Sep
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.PsiSep
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Cross
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Point

/-! KTM: proof of `MajWStmt`, (10.16).

`ψ(t/(NY)) = Σ_k c_k ee(k t/(40NY))` (`psi_sep`) turns `QmajY2` into `Σ_k c_k X_k`, where `X_k`
is the bilinear major-arc sum of `major_cross_bound` with the functions
`η(b/Y) h₂(b) α_m β_n ee(k bmn/(40NY))` and `η(a/Y) conj(h₁(a)) α'_r β'_s ee(k ars/(40NY))`;
each energy is bounded by `energy_point`, uniformly in the weights. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace KcSec10.MajW

theorem hasSum_sum6 {A I J : Finset ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℂ}
    {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ}
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ m ∈ I, ∀ r ∈ I, ∀ n ∈ J, ∀ s ∈ J,
      HasSum (f a b m r n s) (g a b m r n s)) :
    HasSum (fun k => ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, f a b m r n s k)
      (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, g a b m r n s) :=
  hasSum_sum fun a ha => hasSum_sum fun b hb => hasSum_sum fun m hm => hasSum_sum fun r hr =>
    hasSum_sum fun n hn => hasSum_sum fun s hs => h a ha b hb m hm r hr n hn s hs

theorem conj_ee (x : ℝ) : conj (KcMaj.ee x) = KcMaj.ee (-x) := by
  simp [KcMaj.ee, ← Complex.exp_conj, Complex.conj_I, map_ofNat]

theorem prod_eq (η : ℝ → ℝ) (h₁ h₂ α β α' β' : ℕ → ℂ) (N Y a b m r n s : ℕ) (k : ℤ) :
    (((η ((b : ℝ) / Y) : ℝ) : ℂ) * h₂ b * α m * β n *
        KcMaj.ee ((k : ℝ) * ((↑(b * m * n) : ℝ) / ((N : ℝ) * Y)) / 40)) *
      conj (((η ((a : ℝ) / Y) : ℝ) : ℂ) * conj (h₁ a) * α' r * β' s *
        KcMaj.ee ((k : ℝ) * ((↑(a * r * s) : ℝ) / ((N : ℝ) * Y)) / 40)) =
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h₁ a * h₂ b *
      α m * star (α' r) * β n * star (β' s) *
      KcMaj.ee ((k : ℝ) * ((((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ) / ((N : ℝ) * Y)) / 40) := by
  rw [show KcMaj.ee ((k : ℝ) * ((((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ) /
      ((N : ℝ) * Y)) / 40) = KcMaj.ee ((k : ℝ) * ((↑(b * m * n) : ℝ) / ((N : ℝ) * Y)) / 40) *
      KcMaj.ee (-((k : ℝ) * ((↑(a * r * s) : ℝ) / ((N : ℝ) * Y)) / 40)) by
    rw [← KcMaj.ee_plus]; congr 1; push_cast; ring]
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, conj_ee, Complex.star_def,
    Complex.ofReal_mul]
  ring

/-- `Σ_{k ∈ ℤ} 1/(1+k²) ≤ 5`. -/
theorem summable_inv_sq : Summable (fun k : ℤ => 1 / (1 + (k : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => (1 / (n : ℝ) ^ 2))
    (Real.summable_one_div_int_pow.mpr (by norm_num)) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem tsum_inv_sq_le : (∑' k : ℤ, 1 / (1 + (k : ℝ) ^ 2)) ≤ 5 :=
  Real.tsum_le_of_sum_le (fun _ => by positivity) (fun F => int_sum_le F)

theorem mode_le (W : ℝ) (hW : 1 ≤ W) (k : ℤ) :
    1 / (1 + (k : ℝ) ^ 2) ^ 3 * (1 + (2 * W + |(k : ℝ)| / 40)) ^ 4 ≤
      4 * (3 * W) ^ 4 * (1 / (1 + (k : ℝ) ^ 2)) := by
  have hk0 : 0 ≤ |(k : ℝ)| := abs_nonneg _
  have hsq : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs _
  have h1 : 1 + (2 * W + |(k : ℝ)| / 40) ≤ 3 * W * (1 + |(k : ℝ)|) := by nlinarith
  have h2 : (1 + |(k : ℝ)|) ^ 2 ≤ 2 * (1 + (k : ℝ) ^ 2) := by nlinarith [sq_nonneg (|(k : ℝ)| - 1)]
  have hp : 0 < 1 + (k : ℝ) ^ 2 := by positivity
  have h3 : (1 + (2 * W + |(k : ℝ)| / 40)) ^ 4 ≤ (3 * W) ^ 4 * (4 * (1 + (k : ℝ) ^ 2) ^ 2) := by
    calc (1 + (2 * W + |(k : ℝ)| / 40)) ^ 4 ≤ (3 * W * (1 + |(k : ℝ)|)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
      _ = (3 * W) ^ 4 * ((1 + |(k : ℝ)|) ^ 2) ^ 2 := by ring
      _ ≤ (3 * W) ^ 4 * (2 * (1 + (k : ℝ) ^ 2)) ^ 2 := by gcongr
      _ = _ := by ring
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc (1 + (2 * W + |(k : ℝ)| / 40)) ^ 4 ≤ (3 * W) ^ 4 * (4 * (1 + (k : ℝ) ^ 2) ^ 2) := h3
    _ ≤ 4 * (3 * W) ^ 4 * (1 / (1 + (k : ℝ) ^ 2)) * (1 + (k : ℝ) ^ 2) ^ 3 := by
        rw [show 4 * (3 * W) ^ 4 * (1 / (1 + (k : ℝ) ^ 2)) * (1 + (k : ℝ) ^ 2) ^ 3 =
          (3 * W) ^ 4 * (4 * (1 + (k : ℝ) ^ 2) ^ 2) by field_simp]

set_option maxHeartbeats 4000000 in
/-- The reduction of `QmajY2` to the energies at the points of the arcs, mode by mode. -/
theorem qmaj_reduce {N k Y : ℕ} [NeZero N] (hY : 0 < Y) {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {I₁ I₂ I : Finset ℕ} {h₁ h₂ α β α' β' : ℕ → ℂ} {W CP Zb : ℝ} {c : ℤ → ℂ}
    (hW : W = Real.log N ^ A₀) (hW1 : 1 ≤ W) (hZb : 0 ≤ Zb) (hCP : 0 ≤ CP)
    (hc : ∀ n : ℤ, ‖c n‖ ≤ CP / (1 + (n : ℝ) ^ 2) ^ 3)
    (hψs : ∀ x : ℝ, -16 ≤ x → x ≤ 16 →
        HasSum (fun n : ℤ => c n * KcMaj.ee ((n : ℝ) * x / 40)) ((ψ x : ℝ) : ℂ))
    (hII : I ⊆ I₁) (hα0 : ∀ m ∈ I₁, m ∉ I → α m = 0) (hα'0 : ∀ m ∈ I₁, m ∉ I → α' m = 0)
    (hsize : ∀ a ∈ KcThm26.AY N k lam Y, ∀ m ∈ I, ∀ n ∈ I₂,
      ((a * m * n : ℕ) : ℝ) ≤ 16 * N * Y)
    (hE₁ : ∀ j : ℤ, ∀ θ ∈ KcMaj.arcs W Y,
      KcMaj.eng N (KcThm26.AY N k lam Y) I I₂ (tw N (fun b m n =>
        ((η ((b : ℝ) / Y) : ℝ) : ℂ) * h₂ b * α m * β n *
          KcMaj.ee ((j : ℝ) * ((↑(b * m * n) : ℝ) / ((N : ℝ) * Y)) / 40)) θ) ≤
        W * (1 + (2 * W + |(j : ℝ)| / 40)) ^ 4 * Zb)
    (hE₂ : ∀ j : ℤ, ∀ θ ∈ KcMaj.arcs W Y,
      KcMaj.eng N (KcThm26.AY N k lam Y) I I₂ (tw N (fun b m n =>
        ((η ((b : ℝ) / Y) : ℝ) : ℂ) * conj (h₁ b) * α' m * β' n *
          KcMaj.ee ((j : ℝ) * ((↑(b * m * n) : ℝ) / ((N : ℝ) * Y)) / 40)) θ) ≤
        W * (1 + (2 * W + |(j : ℝ)| / 40)) ^ 4 * Zb) :
    ‖QmajY2 N k lam η ψ A₀ I₁ I₂ h₁ h₂ α β α' β' Y‖ ≤
      5 * (CP * (W * Zb * (16 * W ^ 3 / Y)) * (4 * (3 * W) ^ 4)) := by
  subst hW
  set A := KcThm26.AY N k lam Y with hA
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  set W := Real.log N ^ A₀ with hWdef
  set S := KcMaj.arcs W Y with hS
  -- restrict the m- and r-sums to I
  have hQ : QmajY2 N k lam η ψ A₀ I₁ I₂ h₁ h₂ α β α' β' Y =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h₁ a * h₂ b *
          α m * star (α' r) * β n * star (β' s) *
          KcThm26.Hmaj N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b := by
    unfold QmajY2
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_subset hII (fun m hm hmI => by
      refine sum_eq_zero fun r _ => sum_eq_zero fun n _ => sum_eq_zero fun s _ => ?_
      rw [hα0 m hm hmI]; ring)]
    refine sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_subset hII (fun r hr hrI => by
      refine sum_eq_zero fun n _ => sum_eq_zero fun s _ => ?_
      rw [hα'0 r hr hrI]; simp)]
  set c₁ : ℤ → ℕ → ℕ → ℕ → ℂ := fun j b m n =>
    ((η ((b : ℝ) / Y) : ℝ) : ℂ) * h₂ b * α m * β n *
      KcMaj.ee ((j : ℝ) * ((↑(b * m * n) : ℝ) / ((N : ℝ) * Y)) / 40) with hc₁
  set c₂ : ℤ → ℕ → ℕ → ℕ → ℂ := fun j b m n =>
    ((η ((b : ℝ) / Y) : ℝ) : ℂ) * conj (h₁ b) * α' m * β' n *
      KcMaj.ee ((j : ℝ) * ((↑(b * m * n) : ℝ) / ((N : ℝ) * Y)) / 40) with hc₂
  set X : ℤ → ℂ := fun j => ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ I₂, ∑ s ∈ I₂,
    c₁ j b m n * conj (c₂ j a r s) *
      ker1 S N ((b : ℤ) * m * n - (a : ℤ) * r * s) a b with hX
  have hsum : HasSum (fun j => c j * X j) (QmajY2 N k lam η ψ A₀ I₁ I₂ h₁ h₂ α β α' β' Y) := by
    rw [hQ]
    have hfun : (fun j => c j * X j) = fun j => ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I,
        ∑ n ∈ I₂, ∑ s ∈ I₂, c j * (c₁ j b m n * conj (c₂ j a r s) *
          ker1 S N ((b : ℤ) * m * n - (a : ℤ) * r * s) a b) := by
      funext j; simp only [hX, Finset.mul_sum]
    rw [hfun]
    refine hasSum_sum6 fun a ha b hb m hm r hr n hn s hs => ?_
    set x : ℝ := ((((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ)) / ((N : ℝ) * Y) with hx
    have hb16 := hsize b hb m hm n hn
    have ha16 := hsize a ha r hr s hs
    have hNY : (0 : ℝ) < (N : ℝ) * Y := by positivity
    have hx1 : -16 ≤ x ∧ x ≤ 16 := by
      rw [hx, le_div_iff₀ hNY, div_le_iff₀ hNY]
      push_cast at hb16 ha16 ⊢
      have h0 : (0 : ℝ) ≤ (b : ℝ) * m * n := by positivity
      have h0' : (0 : ℝ) ≤ (a : ℝ) * r * s := by positivity
      constructor <;> nlinarith
    have h := ((hψs x hx1.1 hx1.2).mul_left
      (((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h₁ a * h₂ b *
          α m * star (α' r) * β n * star (β' s))).mul_right
      (ker1 S N ((b : ℤ) * m * n - (a : ℤ) * r * s) a b)
    rw [hmaj_eq]
    convert h using 1
    · funext j
      simp only [hc₁, hc₂]
      rw [prod_eq]
      ring
    · simp only [hx, mul_assoc]
      rfl
  -- the bound mode by mode
  have hmode : ∀ j : ℤ, ‖c j * X j‖ ≤
      CP * (W * Zb * (16 * W ^ 3 / Y)) * (4 * (3 * W) ^ 4) * (1 / (1 + (j : ℝ) ^ 2)) := by
    intro j
    have hXj : ‖X j‖ ≤ W * (1 + (2 * W + |(j : ℝ)| / 40)) ^ 4 * Zb * (16 * W ^ 3 / Y) :=
      major_cross_bound N Y A I I₂ (c₁ j) (c₂ j) W _ hW1 hN0 hY (by positivity)
        (fun θ hθ => by
          have h1 := hE₁ j θ hθ
          have h2 := hE₂ j θ hθ
          linarith)
    rw [norm_mul]
    have hm := mode_le W hW1 j
    calc ‖c j‖ * ‖X j‖ ≤ CP / (1 + (j : ℝ) ^ 2) ^ 3 *
          (W * (1 + (2 * W + |(j : ℝ)| / 40)) ^ 4 * Zb * (16 * W ^ 3 / Y)) :=
          mul_le_mul (hc j) hXj (norm_nonneg _) (by positivity)
      _ = CP * (W * Zb * (16 * W ^ 3 / Y)) *
          (1 / (1 + (j : ℝ) ^ 2) ^ 3 * (1 + (2 * W + |(j : ℝ)| / 40)) ^ 4) := by ring
      _ ≤ CP * (W * Zb * (16 * W ^ 3 / Y)) * (4 * (3 * W) ^ 4 * (1 / (1 + (j : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  have hG : HasSum (fun j : ℤ => CP * (W * Zb * (16 * W ^ 3 / Y)) * (4 * (3 * W) ^ 4) *
      (1 / (1 + (j : ℝ) ^ 2)))
      (CP * (W * Zb * (16 * W ^ 3 / Y)) * (4 * (3 * W) ^ 4) *
        ∑' j : ℤ, 1 / (1 + (j : ℝ) ^ 2)) :=
    summable_inv_sq.hasSum.mul_left _
  refine (hsum.norm_le_of_bounded hG hmode).trans ?_
  have h0 : 0 ≤ CP * (W * Zb * (16 * W ^ 3 / Y)) * (4 * (3 * W) ^ 4) := by positivity
  calc CP * (W * Zb * (16 * W ^ 3 / Y)) * (4 * (3 * W) ^ 4) * ∑' j : ℤ, 1 / (1 + (j : ℝ) ^ 2)
      ≤ CP * (W * Zb * (16 * W ^ 3 / Y)) * (4 * (3 * W) ^ 4) * 5 :=
        mul_le_mul_of_nonneg_left tsum_inv_sq_le h0
    _ = _ := by ring

end KcSec10.MajW
