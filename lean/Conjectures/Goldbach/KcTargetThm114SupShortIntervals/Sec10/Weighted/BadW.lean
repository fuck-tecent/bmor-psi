import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Bad.L14
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.One

/-! Lemma 5.4 with the transition factor and an extra test (owner KTw), algebraic part.

`pairTw_sub_pairAw_le`: for any weight `W` and any test `good` of the states, the difference
`⟨f, T^♮ f⟩ - ⟨f, G T^♮ G f⟩` is bounded by the sums of `|K_T|` (the kernel without the factor)
over the rows of the states that fail `good`, split along any cover `wG + wE` of the failing
states.  This is `KcThm26.BadB.L1_reduction` (Minor/Bad/L14.lean, origin/main) applied to the
weighted kernel, followed by `|w K_T| ≤ |K_T|`.  With `wG` the failure of the tests (G1), (G2)
the row sum is bounded by `bad_rows1` (BadRows.lean); `wE` carries the third test. -/

namespace KcSec10.W

open Finset KcThm26

/-- The weight factor of the kernel `KTw`. -/
noncomputable def wfac (W : TW) (u u' : (ℕ × ℕ) × ℕ) : ℝ :=
  W.w (u'.2 / Nat.gcd u.2 u'.2) (u.2 / Nat.gcd u.2 u'.2) ((u.1.1 / u.2) * u'.1.2)
    ((u'.1.1 / u'.2) * u.1.2)

lemma wfac_symm (W : TW) (u u' : (ℕ × ℕ) × ℕ) : wfac W u' u = wfac W u u' := by
  unfold wfac
  rw [Nat.gcd_comm u'.2 u.2, W.symm]

lemma KTw_eq_wfac_mul (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (J Y D : ℕ) (W : TW)
    (u u' : (ℕ × ℕ) × ℕ) :
    KTw N k lam η ψ A₀ J Y D W u u' =
      ((wfac W u u' : ℝ) : ℂ) * KTw N k lam η ψ A₀ J Y D TW.one u u' := by
  unfold KTw wfac
  dsimp only
  split_ifs
  · simp only [TW.one_w, Complex.ofReal_one, one_mul]; ring
  · simp

lemma norm_KTw_le (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (J Y D : ℕ) (W : TW)
    (u u' : (ℕ × ℕ) × ℕ) :
    ‖KTw N k lam η ψ A₀ J Y D W u u'‖ ≤ ‖KTw N k lam η ψ A₀ J Y D TW.one u u'‖ := by
  rw [KTw_eq_wfac_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ wfac W u u' := W.nonneg _ _ _ _
  have h1 : wfac W u u' ≤ 1 := W.le_one _ _ _ _
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

lemma KTw_one_symm (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (J Y D : ℕ) (hD : 1 ≤ D)
    (hψ_even : ∀ u, ψ (-u) = ψ u) (u u' : (ℕ × ℕ) × ℕ) :
    KTw N k lam η ψ A₀ J Y D TW.one u' u = star (KTw N k lam η ψ A₀ J Y D TW.one u u') := by
  have hHsym : ∀ t a b, Hmin N ψ A₀ Y (-t) b a = star (Hmin N ψ A₀ Y t a b) := fun t a b =>
    KcThm26.BadB.H_min_conj_symm (H := N) (Y := Y) (ψ := ψ)
      (m_arc := Set.Icc (0 : ℝ) 1 \ majorArcs (Real.log (N : ℝ)) A₀ Y) hψ_even t a b
  have h := KcThm26.BadB.L1c_KT_symm (J := J) (k := k) (D := D) (Y := Y) (V := Vmass N k lam)
    (η := η) (A_Y := AY N k lam Y) hD hHsym u u'
  rw [KTw_one, KTw_one]
  exact h

lemma KTw_symm (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (J Y D : ℕ) (hD : 1 ≤ D)
    (hψ_even : ∀ u, ψ (-u) = ψ u) (W : TW) (u u' : (ℕ × ℕ) × ℕ) :
    ‖KTw N k lam η ψ A₀ J Y D W u' u‖ = ‖KTw N k lam η ψ A₀ J Y D W u u'‖ := by
  rw [KTw_eq_wfac_mul N k lam η ψ A₀ J Y D W u' u, KTw_eq_wfac_mul N k lam η ψ A₀ J Y D W u u',
    wfac_symm, KTw_one_symm N k lam η ψ A₀ J Y D hD hψ_even, norm_mul, norm_mul, norm_star]

open Classical in
/-- **Lemma 5.4, algebraic part.**  `wG + wE` must be at least `1` at every state with
`f_D ≠ 0` that fails `good`. -/
theorem pairTw_sub_pairAw_le (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (J M N₀ Y D : ℕ)
    (hD : 1 ≤ D) (hψ_even : ∀ u, ψ (-u) = ψ u)
    (I_M I_N : Finset ℕ) (α β : ℕ → ℂ) (W : TW) (good : ℕ → (ℕ × ℕ) × ℕ → Prop)
    (F : ℝ) (hF : 0 ≤ F) (hαβ : ∀ m n, ‖α m * β n‖ ≤ F)
    (wG wE : ℕ → (ℕ × ℕ) × ℕ → ℝ) (hwG : ∀ g u, 0 ≤ wG g u) (hwE : ∀ g u, 0 ≤ wE g u)
    (hcover : ∀ g u, fD I_M I_N α β u ≠ 0 → ¬ good g u → 1 ≤ wG g u + wE g u) :
    ‖pairTw N k lam η ψ A₀ J M N₀ Y D I_M I_N α β W -
        pairAw N k lam η ψ A₀ J M N₀ Y D I_M I_N α β W good‖ ≤
      2 * F ^ 2 * (kappaJ N k lam J * ∑ g ∈ Finset.range N,
          ∑ u ∈ SFiber N k lam J M N₀ Y D g,
            wG g u * ∑ u' ∈ SFiber N k lam J M N₀ Y D g,
              ‖KTw N k lam η ψ A₀ J Y D TW.one u u'‖) +
      2 * F ^ 2 * (kappaJ N k lam J * ∑ g ∈ Finset.range N,
          ∑ u ∈ SFiber N k lam J M N₀ Y D g,
            wE g u * ∑ u' ∈ SFiber N k lam J M N₀ Y D g,
              ‖KTw N k lam η ψ A₀ J Y D TW.one u u'‖) := by
  set S := SFiber N k lam J M N₀ Y D with hS
  set K := KTw N k lam η ψ A₀ J Y D W with hK
  set K1 := KTw N k lam η ψ A₀ J Y D TW.one with hK1
  have hκ : 0 ≤ kappaJ N k lam J := by
    unfold kappaJ
    exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun p _ => by positivity) _)
  have hf : ∀ u, ‖fD I_M I_N α β u‖ ≤ F := fun u => by
    unfold fD
    exact KcThm26.BadB.L1b_fD_norm hF hαβ u
  have h1 := KcThm26.BadB.L1_reduction (Finset.range N) S (kappaJ N k lam J) F hκ hF
    (fD I_M I_N α β) K (fun g u u' => if good g u ∧ good g u' then K u u' else 0)
    good (fun g u => wG g u + wE g u) hf
    (fun u u' => KTw_symm N k lam η ψ A₀ J Y D hD hψ_even W u u')
    (fun g u u' h₁ h₂ => ite_eq_left_iff.mpr (fun h => absurd ⟨h₁, h₂⟩ h)) (fun g u u' h => ite_eq_right_iff.mpr (fun h' => absurd h' h))
    (fun g u => add_nonneg (hwG g u) (hwE g u)) hcover
  have hpT : pairTw N k lam η ψ A₀ J M N₀ Y D I_M I_N α β W =
      ∑ g ∈ Finset.range N, (kappaJ N k lam J : ℂ) * ∑ u ∈ S g, ∑ u' ∈ S g,
        star (fD I_M I_N α β u) * K u u' * fD I_M I_N α β u' := rfl
  have hpA : pairAw N k lam η ψ A₀ J M N₀ Y D I_M I_N α β W good =
      ∑ g ∈ Finset.range N, (kappaJ N k lam J : ℂ) * ∑ u ∈ S g, ∑ u' ∈ S g,
        star (fD I_M I_N α β u) * (if good g u ∧ good g u' then K u u' else 0) *
          fD I_M I_N α β u' := by
    unfold pairAw; rfl
  rw [hpT, hpA]
  refine h1.trans ?_
  have hrow : ∀ g u, ∑ u' ∈ S g, ‖K u u'‖ ≤ ∑ u' ∈ S g, ‖K1 u u'‖ := fun g u =>
    Finset.sum_le_sum fun u' _ => norm_KTw_le N k lam η ψ A₀ J Y D W u u'
  have hmain : ∑ g ∈ Finset.range N, ∑ u ∈ S g, (wG g u + wE g u) * ∑ u' ∈ S g, ‖K u u'‖ ≤
      ∑ g ∈ Finset.range N, ∑ u ∈ S g, wG g u * ∑ u' ∈ S g, ‖K1 u u'‖ +
      ∑ g ∈ Finset.range N, ∑ u ∈ S g, wE g u * ∑ u' ∈ S g, ‖K1 u u'‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left (hrow g u) (add_nonneg (hwG g u) (hwE g u))
  have h2 := mul_le_mul_of_nonneg_left hmain hκ
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * F ^ 2)
  refine h3.trans (le_of_eq ?_)
  ring

end KcSec10.W
