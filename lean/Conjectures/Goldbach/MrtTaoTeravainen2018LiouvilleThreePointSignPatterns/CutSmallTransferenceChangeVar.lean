import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceBase

/-!
# Tao-Teravainen (1710.02112) Section 5 Change of Variables: CutSmall3 implies Comparison3Prop

Pure Mathlib module (zero `Main`, zero `P792`):
- `wTrickedLamOnZMod`, `intervalIndReal`, `wTrickedDiffOnZMod`,
- `ap3_corr_le_of_cutSmall3`: exact `ZMod P` change of variables `d = x_0 + x_1 + x_2`,
  `m = -x_1 - 2 * x_2`,
- `comparison_of_cutSmall3`: choosing prime `P ∈ (M * H, 2 * M * H]` via Bertrand's postulate,
  averaging logarithmic shifts `n -> n + W * m`, and applying `ap3_corr_le_of_cutSmall3` to
  deduce `Comparison3Prop`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real Tao2016Chowla

noncomputable section

/-- W-tricked von Mangoldt function supported on `[1, H]` inside `ZMod P`. -/
def wTrickedLamOnZMod (w b H P : ℕ) (x : ZMod P) : ℝ :=
  if 1 ≤ x.val ∧ x.val ≤ H then
    ((Nat.totient (primorialW w) : ℝ) / (primorialW w : ℝ)) *
      ArithmeticFunction.vonMangoldt (primorialW w * x.val + b)
  else 0

/-- Real indicator of `[1, H]` inside `ZMod P`. -/
def intervalIndReal (H P : ℕ) (x : ZMod P) : ℝ :=
  if 1 ≤ x.val ∧ x.val ≤ H then 1 else 0

/-- W-tricked discrepancy `(Λ_{b, W} - 1) * 1_{[1, H]}` on `ZMod P`. -/
def wTrickedDiffOnZMod (w b H P : ℕ) (x : ZMod P) : ℝ :=
  wTrickedLamOnZMod w b H P x - intervalIndReal H P x

lemma wTrickedLamOnZMod_nonneg (w b H P : ℕ) (x : ZMod P) : 0 ≤ wTrickedLamOnZMod w b H P x := by
  unfold wTrickedLamOnZMod
  split_ifs
  · exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

/-- Exact bijection `(ZMod P × ZMod P) × ZMod P ≃ (Fin 3 → ZMod P)` realizing
`d = x 0 + x 1 + x 2`, `m = -x 1 - 2 * x 2`, `m + d = x 0 - x 2`, `m + 2 * d = 2 * x 0 + x 1`. -/
def ap3ChangeVarEquiv (P : ℕ) : (ZMod P × ZMod P) × ZMod P ≃ (Fin 3 → ZMod P) where
  toFun q := ![q.1.2 + q.1.1 + q.2, -q.1.1 - 2 * q.2, q.2]
  invFun x := ((-x 1 - 2 * x 2, x 0 + x 1 + x 2), x 2)
  left_inv q := by
    rcases q with ⟨⟨m, d⟩, t⟩
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · simp
    · simp; ring
  right_inv x := by
    funext i
    fin_cases i
    · simp; ring
    · simp
    · simp

/-- 3-AP correlation on `ZMod P` controlled by `CutSmall3`: if `CutSmall3 P f η` and
`|g₀|, |g₁|, |g₂| <= 1`, then `|E_{m, d} f(d) g₀(m) g₁(m + d) g₂(m + 2d)| <= 8 * η`. -/
theorem ap3_corr_le_of_cutSmall3 {P : ℕ} [NeZero P] {f : ZMod P → ℝ} {η : ℝ}
    (hf : CutSmall3 P f η) (g0 g1 g2 : ZMod P → ℝ)
    (hg0 : ∀ z, |g0 z| ≤ 1) (hg1 : ∀ z, |g1 z| ≤ 1) (hg2 : ∀ z, |g2 z| ≤ 1) :
    |(∑ m : ZMod P, ∑ d : ZMod P, f d * g0 m * g1 (m + d) * g2 (m + 2 * d)) / (P : ℝ) ^ 2| ≤
      8 * η := by
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  let v : Fin 3 → (Fin 3 → ZMod P) → ℝ := fun i x =>
    match i with
    | ⟨0, _⟩ => g0 (-x 1 - 2 * x 2)
    | ⟨1, _⟩ => g1 (x 0 - x 2)
    | ⟨2, _⟩ => g2 (2 * x 0 + x 1)
  have hv_b : ∀ i x, |v i x| ≤ 1 := fun i x => by
    fin_cases i
    · exact hg0 _
    · exact hg1 _
    · exact hg2 _
  have hv_ind : ∀ i, IndepOf3 i (v i) := fun i x y hxy => by
    fin_cases i
    · dsimp only [v]
      rw [hxy 1 (by decide), hxy 2 (by decide)]
    · dsimp only [v]
      rw [hxy 0 (by decide), hxy 2 (by decide)]
    · dsimp only [v]
      rw [hxy 0 (by decide), hxy 1 (by decide)]
  have hcut := abs_cutCorr3_signed_le hf v hv_b hv_ind
  have heq : cutCorr3 P f v =
      (∑ m : ZMod P, ∑ d : ZMod P, f d * g0 m * g1 (m + d) * g2 (m + 2 * d)) / (P : ℝ) ^ 2 := by
    unfold cutCorr3
    have hsum :
        ∑ x : Fin 3 → ZMod P, f (∑ i : Fin 3, x i) * ∏ i : Fin 3, v i x =
        (P : ℝ) * ∑ m : ZMod P, ∑ d : ZMod P, f d * g0 m * g1 (m + d) * g2 (m + 2 * d) := by
      rw [← Equiv.sum_comp (ap3ChangeVarEquiv P), Fintype.sum_prod_type]
      have harg : ∀ md : ZMod P × ZMod P, ∀ t : ZMod P,
          f (∑ i : Fin 3, ap3ChangeVarEquiv P (md, t) i) *
            ∏ i : Fin 3, v i (ap3ChangeVarEquiv P (md, t)) =
          f md.2 * g0 md.1 * g1 (md.1 + md.2) * g2 (md.1 + 2 * md.2) := fun ⟨m, d⟩ t => by
        rw [Fin.sum_univ_three, Fin.prod_univ_three]
        dsimp only [ap3ChangeVarEquiv, Equiv.coe_fn_mk, v]
        change f ((d + m + t) + (-m - 2 * t) + t) *
            (g0 (-(-m - 2 * t) - 2 * t) * g1 ((d + m + t) - t) * g2 (2 * (d + m + t) + (-m - 2 * t))) = _
        rw [show (d + m + t) + (-m - 2 * t) + t = d by ring,
          show -(-m - 2 * t) - 2 * t = m by ring,
          show (d + m + t) - t = m + d by ring,
          show 2 * (d + m + t) + (-m - 2 * t) = m + 2 * d by ring]
        ring
      simp_rw [harg, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        ← Finset.mul_sum, Fintype.sum_prod_type]
    rw [hsum]
    field_simp [hPne]
  rwa [heq] at hcut

private lemma sum_zmod_Icc_eq {H P : ℕ} [NeZero P] (hHP : H < P) (g : ℕ → ℝ) :
    ∑ d : ZMod P, (if 1 ≤ d.val ∧ d.val ≤ H then g d.val else 0) = ∑ h ∈ Finset.Icc 1 H, g h := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun d : ZMod P => d.val)
    (fun d hd => Finset.mem_Icc.mpr (Finset.mem_filter.mp hd).2)
    (fun _ _ _ _ h => ZMod.val_injective P h)
    (fun h hh => by
      have hI := Finset.mem_Icc.mp hh
      have hlt : h < P := lt_of_le_of_lt hI.2 hHP
      exact ⟨(h : ZMod P), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [ZMod.val_natCast_of_lt hlt]; exact hI⟩, ZMod.val_natCast_of_lt hlt⟩)
    (fun _ _ => rfl)

/-- Tao-Teravainen (1710.02112) Section 5: `CutSmall3` for the W-tricked von Mangoldt discrepancy
on `ZMod P` (with prime `P ∈ (M * H, 2 * M * H]`) implies `Comparison3Prop`. -/
theorem comparison_of_cutSmall3
    (hCut : ∀ η : ℝ, 0 < η → ∀ M : ℕ, 5 ≤ M →
      ∃ w : ℕ, 2 ≤ w ∧
        ∃ H₀ : ℕ, 1 ≤ H₀ ∧
          ∀ H : ℕ, H₀ ≤ H →
            ∀ (P : ℕ) [NeZero P], P.Prime → M * H < P → P ≤ 2 * M * H →
              ∀ b : ℕ, b < primorialW w → Nat.Coprime b (primorialW w) →
                CutSmall3 P (wTrickedDiffOnZMod w b H P) η) :
    Comparison3Prop := by
  intro ε hε
  set M : ℕ := Nat.ceil (24 / ε) + 6
  have hM5 : 5 ≤ M := by dsimp only [M]; omega
  have hM_ge : 24 / ε ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [M]; omega : Nat.ceil (24 / ε) ≤ M))
  set η : ℝ := min (1 / (2 * (M : ℝ))) (ε / (64 * (M : ℝ)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨w, hw, H₀, hH₀, hCutW⟩ := hCut η hη M hM5
  refine ⟨w, hw, H₀, hH₀, fun H hH b hb hbcop => ?_⟩
  set W : ℕ := primorialW w
  have hMH_pos : M * H ≠ 0 := by
    have : 1 ≤ H := le_trans hH₀ hH
    exact Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨P, hPp, hP_lo, hP_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (M * H) hMH_pos
  have : NeZero P := ⟨hPp.ne_zero⟩
  have hCutP : CutSmall3 P (wTrickedDiffOnZMod w b H P) η :=
    hCutW H hH P hPp hP_lo (by simpa [mul_assoc] using hP_hi) b hb hbcop
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPp.pos
  have hHP : H < P := lt_of_le_of_lt (Nat.le_mul_of_pos_left H (by omega)) hP_lo
  have h2HP : 2 * H < P := by
    have : 2 * H ≤ M * H := Nat.mul_le_mul_right H (by dsimp only [M]; omega)
    omega
  have hP_div_H : (P : ℝ) / (H : ℝ) ≤ 2 * (M : ℝ) := by
    rw [div_le_iff₀ hH_pos]
    have : P ≤ 2 * M * H := by simpa [mul_assoc] using hP_hi
    have hcast : (P : ℝ) ≤ (2 : ℝ) * (M : ℝ) * (H : ℝ) := by exact_mod_cast this
    linarith
  let ψ : ℕ → ℝ := fun h =>
    ((Nat.totient W : ℝ) / (W : ℝ)) * ArithmeticFunction.vonMangoldt (W * h + b) - 1
  -- Positivity trick: `avg |ψ| <= 3` directly from `CutSmall3` tested against `1`
  have hψ_l1 : (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, |ψ h| ≤ 3 := by
    have havg := abs_avg_le_of_cutSmall3 hCutP
    have hsum_eq : ∑ d : ZMod P, wTrickedDiffOnZMod w b H P d = ∑ h ∈ Finset.Icc 1 H, ψ h := by
      have hrew : ∀ d : ZMod P, wTrickedDiffOnZMod w b H P d =
          if 1 ≤ d.val ∧ d.val ≤ H then ψ d.val else 0 := fun d => by
        unfold wTrickedDiffOnZMod wTrickedLamOnZMod intervalIndReal
        dsimp only [ψ]; split_ifs <;> ring
      simp_rw [hrew]; exact sum_zmod_Icc_eq hHP ψ
    rw [hsum_eq] at havg
    have hPHη : (P : ℝ) / (H : ℝ) * η ≤ 1 := by
      calc (P : ℝ) / (H : ℝ) * η ≤ (2 * (M : ℝ)) * (1 / (2 * (M : ℝ))) :=
            mul_le_mul hP_div_H (min_le_left _ _) hη.le (by positivity)
        _ = 1 := by field_simp [(by positivity : (M : ℝ) ≠ 0)]
    have hsum_ψ : (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, ψ h ≤ 1 := by
      have h1 : (∑ h ∈ Finset.Icc 1 H, ψ h) / (P : ℝ) ≤ η := (abs_le.mp havg).2
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (P : ℝ) / (H : ℝ) by positivity)
      have hlhs : (P : ℝ) / (H : ℝ) * ((∑ h ∈ Finset.Icc 1 H, ψ h) / (P : ℝ)) =
          (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, ψ h := by field_simp [hP_pos.ne', hH_pos.ne']
      linarith
    have hpt : ∀ h ∈ Finset.Icc 1 H, |ψ h| ≤ ψ h + 2 := fun h _ => by
      have hnn : 0 ≤ ψ h + 1 := by
        dsimp only [ψ]
        have := mul_nonneg (show 0 ≤ (Nat.totient W : ℝ) / (W : ℝ) by positivity)
          (ArithmeticFunction.vonMangoldt_nonneg (n := W * h + b))
        linarith
      rw [abs_le]; constructor <;> linarith
    calc (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, |ψ h|
        ≤ (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, (ψ h + 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, ψ h + 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, mul_add]
          field_simp [hH_pos.ne']
      _ ≤ 3 := by linarith
  -- Pointwise inner `(m, h)` bound for every fixed `n : ℕ`
  have hinner_bound : ∀ n : ℕ,
      |(1 / (P : ℝ)) * (1 / (H : ℝ)) *
        ∑ m ∈ Finset.range P, ∑ h ∈ Finset.Icc 1 H, ψ h * liouville3 (W * h + b) (n + W * m)| ≤
      (3 / 4 : ℝ) * ε := by
    intro n
    let g0 : ZMod P → ℝ := fun z => lam (n + W * z.val)
    let g1 : ZMod P → ℝ := fun z => lam (n + W * z.val + b)
    let g2 : ZMod P → ℝ := fun z => lam (n + W * z.val + 2 * b)
    have hmain_zmod := ap3_corr_le_of_cutSmall3 hCutP g0 g1 g2
      (fun z => (abs_lam _).le) (fun z => (abs_lam _).le) (fun z => (abs_lam _).le)
    have hmain_eq :
        ∑ m : ZMod P, ∑ d : ZMod P,
          wTrickedDiffOnZMod w b H P d * g0 m * g1 (m + d) * g2 (m + 2 * d) =
        ∑ m ∈ Finset.range P, ∑ h ∈ Finset.Icc 1 H,
          ψ h * g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
            g2 ((m : ZMod P) + 2 * (h : ZMod P)) := by
      have hm_bij : ∀ F : ZMod P → ℝ, ∑ m : ZMod P, F m = ∑ m ∈ Finset.range P, F (m : ZMod P) :=
        fun F => Finset.sum_nbij (fun m : ZMod P => m.val)
          (fun m _ => Finset.mem_range.mpr (ZMod.val_lt m))
          (fun _ _ _ _ h => ZMod.val_injective P h)
          (fun k hk => ⟨(k : ZMod P), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
          (fun m _ => by simp)
      rw [hm_bij]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hd_rew : ∀ d : ZMod P,
          wTrickedDiffOnZMod w b H P d * g0 (m : ZMod P) * g1 ((m : ZMod P) + d) *
            g2 ((m : ZMod P) + 2 * d) =
          if 1 ≤ d.val ∧ d.val ≤ H then
            ψ d.val * g0 (m : ZMod P) * g1 ((m : ZMod P) + (d.val : ZMod P)) *
              g2 ((m : ZMod P) + 2 * (d.val : ZMod P))
          else 0 := fun d => by
        unfold wTrickedDiffOnZMod wTrickedLamOnZMod intervalIndReal
        dsimp only [ψ, W]
        by_cases hc : 1 ≤ d.val ∧ d.val ≤ H
        · simp only [hc.1, hc.2, and_self, ↓reduceIte, ZMod.natCast_zmod_val]
        · simp only [hc, ↓reduceIte, sub_self, zero_mul]
      simp_rw [hd_rew]
      exact sum_zmod_Icc_eq hHP fun h =>
        ψ h * g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
          g2 ((m : ZMod P) + 2 * (h : ZMod P))
    have hmain_le :
        |(1 / (P : ℝ)) * (1 / (H : ℝ)) *
          ∑ m ∈ Finset.range P, ∑ h ∈ Finset.Icc 1 H,
            ψ h * g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
              g2 ((m : ZMod P) + 2 * (h : ZMod P))| ≤ ε / 4 := by
      rw [← hmain_eq]
      have hscale :
          (1 / (P : ℝ)) * (1 / (H : ℝ)) *
            ∑ m : ZMod P, ∑ d : ZMod P,
              wTrickedDiffOnZMod w b H P d * g0 m * g1 (m + d) * g2 (m + 2 * d) =
          ((P : ℝ) / (H : ℝ)) *
            ((∑ m : ZMod P, ∑ d : ZMod P,
              wTrickedDiffOnZMod w b H P d * g0 m * g1 (m + d) * g2 (m + 2 * d)) / (P : ℝ) ^ 2) := by
        field_simp [hP_pos.ne', hH_pos.ne']
      rw [hscale, abs_mul, abs_of_pos (div_pos hP_pos hH_pos)]
      calc ((P : ℝ) / (H : ℝ)) * _ ≤ (2 * (M : ℝ)) * (8 * η) :=
            mul_le_mul hP_div_H hmain_zmod (abs_nonneg _) (by positivity)
        _ ≤ (2 * (M : ℝ)) * (8 * (ε / (64 * (M : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
              (by positivity)
        _ = ε / 4 := by field_simp [(by positivity : (M : ℝ) ≠ 0)]; ring
    have hmatch : ∀ m ∈ Finset.range P, m < P - 2 * H → ∀ h ∈ Finset.Icc 1 H,
        g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
          g2 ((m : ZMod P) + 2 * (h : ZMod P)) = liouville3 (W * h + b) (n + W * m) := by
      intro m hm hmlo h hh
      have hI := Finset.mem_Icc.mp hh
      have hmP : m < P := Finset.mem_range.mp hm
      have hmhP : m + h < P := by omega
      have hm2hP : m + 2 * h < P := by omega
      have hv0 : ((m : ZMod P)).val = m := ZMod.val_natCast_of_lt hmP
      have hv1 : ((m : ZMod P) + (h : ZMod P)).val = m + h := by
        rw [← Nat.cast_add, ZMod.val_natCast_of_lt hmhP]
      have hv2 : ((m : ZMod P) + 2 * (h : ZMod P)).val = m + 2 * h := by
        rw [show (m : ZMod P) + 2 * (h : ZMod P) = ((m + 2 * h : ℕ) : ZMod P) by push_cast; ring,
          ZMod.val_natCast_of_lt hm2hP]
      dsimp only [g0, g1, g2]
      rw [hv0, hv1, hv2]
      unfold liouville3 lam
      have e1 : n + W * (m + h) + b = n + W * m + (W * h + b) := by ring
      have e2 : n + W * (m + 2 * h) + 2 * b = n + W * m + 2 * (W * h + b) := by ring
      rw [e1, e2]
    have hwrap_le :
        |(1 / (P : ℝ)) * (1 / (H : ℝ)) *
          ∑ m ∈ Finset.range P, ∑ h ∈ Finset.Icc 1 H,
            ψ h * (liouville3 (W * h + b) (n + W * m) -
              g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
                g2 ((m : ZMod P) + 2 * (h : ZMod P)))| ≤ ε / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / (P : ℝ)) * (1 / (H : ℝ)))]
      have hsplit_m :
          ∑ m ∈ Finset.range P, ∑ h ∈ Finset.Icc 1 H,
            ψ h * (liouville3 (W * h + b) (n + W * m) -
              g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
                g2 ((m : ZMod P) + 2 * (h : ZMod P))) =
          ∑ m ∈ (Finset.range P).filter (fun m => P - 2 * H ≤ m), ∑ h ∈ Finset.Icc 1 H,
            ψ h * (liouville3 (W * h + b) (n + W * m) -
              g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
                g2 ((m : ZMod P) + 2 * (h : ZMod P))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
        have hlt : m < P - 2 * H := by
          simp only [Finset.mem_filter, hm, true_and, not_le] at hnot; exact hnot
        exact Finset.sum_eq_zero fun h hh => by rw [hmatch m hm hlt h hh, sub_self, mul_zero]
      rw [hsplit_m]
      have hcard_bad : ((Finset.range P).filter (fun m => P - 2 * H ≤ m)).card ≤ 2 * H := by
        have hsub : (Finset.range P).filter (fun m => P - 2 * H ≤ m) ⊆ Finset.Ico (P - 2 * H) P :=
          fun m hm => by
            rcases Finset.mem_filter.mp hm with ⟨hmr, hge⟩
            exact Finset.mem_Ico.mpr ⟨hge, Finset.mem_range.mp hmr⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      have hbd_each : ∀ m ∈ (Finset.range P).filter (fun m => P - 2 * H ≤ m),
          |∑ h ∈ Finset.Icc 1 H, ψ h * (liouville3 (W * h + b) (n + W * m) -
              g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
                g2 ((m : ZMod P) + 2 * (h : ZMod P)))| ≤
            2 * ∑ h ∈ Finset.Icc 1 H, |ψ h| := fun m _ => by
        calc _ ≤ ∑ h ∈ Finset.Icc 1 H, |ψ h * (liouville3 (W * h + b) (n + W * m) -
                g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
                  g2 ((m : ZMod P) + 2 * (h : ZMod P)))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ h ∈ Finset.Icc 1 H, |ψ h| * 2 := Finset.sum_le_sum fun h _ => by
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h1 := abs_liouville3_le_one (W * h + b) (n + W * m)
              have h2 : |g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
                  g2 ((m : ZMod P) + 2 * (h : ZMod P))| = 1 := by
                dsimp only [g0, g1, g2]; rw [abs_mul, abs_mul, abs_lam, abs_lam, abs_lam]; norm_num
              linarith [abs_sub (liouville3 (W * h + b) (n + W * m))
                (g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
                  g2 ((m : ZMod P) + 2 * (h : ZMod P)))]
          _ = 2 * ∑ h ∈ Finset.Icc 1 H, |ψ h| := by rw [← Finset.sum_mul, mul_comm]
      have hsum_bad :
          |∑ m ∈ (Finset.range P).filter (fun m => P - 2 * H ≤ m), ∑ h ∈ Finset.Icc 1 H,
            ψ h * (liouville3 (W * h + b) (n + W * m) -
              g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
                g2 ((m : ZMod P) + 2 * (h : ZMod P)))| ≤
          (2 * (H : ℝ)) * (2 * ∑ h ∈ Finset.Icc 1 H, |ψ h|) := by
        calc _ ≤ ∑ m ∈ (Finset.range P).filter (fun m => P - 2 * H ≤ m),
                |∑ h ∈ Finset.Icc 1 H, ψ h * (liouville3 (W * h + b) (n + W * m) -
                  g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
                    g2 ((m : ZMod P) + 2 * (h : ZMod P)))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ (Finset.range P).filter (fun m => P - 2 * H ≤ m),
                (2 * ∑ h ∈ Finset.Icc 1 H, |ψ h|) := Finset.sum_le_sum hbd_each
          _ ≤ (2 * (H : ℝ)) * (2 * ∑ h ∈ Finset.Icc 1 H, |ψ h|) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_bad)
                (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      have hMP : (M : ℝ) * (H : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_lo.le
      have h12M : 12 * (H : ℝ) / (P : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ hP_pos]
        have h1 : 24 ≤ (M : ℝ) * ε := by
          have := mul_le_mul_of_nonneg_right hM_ge hε.le
          rwa [div_mul_cancel₀ _ hε.ne'] at this
        nlinarith [hMP, hH_pos, hε]
      calc (1 / (P : ℝ)) * (1 / (H : ℝ)) * _
          ≤ (1 / (P : ℝ)) * (1 / (H : ℝ)) * ((2 * (H : ℝ)) * (2 * ∑ h ∈ Finset.Icc 1 H, |ψ h|)) :=
            mul_le_mul_of_nonneg_left hsum_bad (by positivity)
        _ = (4 * (H : ℝ) / (P : ℝ)) * ((1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, |ψ h|) := by
            field_simp [hP_pos.ne', hH_pos.ne']; ring
        _ ≤ (4 * (H : ℝ) / (P : ℝ)) * 3 := mul_le_mul_of_nonneg_left hψ_l1 (by positivity)
        _ = 12 * (H : ℝ) / (P : ℝ) := by ring
        _ ≤ ε / 2 := h12M
    have hdecomp :
        (1 / (P : ℝ)) * (1 / (H : ℝ)) *
          ∑ m ∈ Finset.range P, ∑ h ∈ Finset.Icc 1 H, ψ h * liouville3 (W * h + b) (n + W * m) =
        ((1 / (P : ℝ)) * (1 / (H : ℝ)) *
          ∑ m ∈ Finset.range P, ∑ h ∈ Finset.Icc 1 H,
            ψ h * g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
              g2 ((m : ZMod P) + 2 * (h : ZMod P))) +
        ((1 / (P : ℝ)) * (1 / (H : ℝ)) *
          ∑ m ∈ Finset.range P, ∑ h ∈ Finset.Icc 1 H,
            ψ h * (liouville3 (W * h + b) (n + W * m) -
              g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) *
                g2 ((m : ZMod P) + 2 * (h : ZMod P)))) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => by ring
    rw [hdecomp]
    linarith [abs_add_le
      ((1 / (P : ℝ)) * (1 / (H : ℝ)) * ∑ m ∈ Finset.range P, ∑ h ∈ Finset.Icc 1 H,
        ψ h * g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) * g2 ((m : ZMod P) + 2 * (h : ZMod P)))
      ((1 / (P : ℝ)) * (1 / (H : ℝ)) * ∑ m ∈ Finset.range P, ∑ h ∈ Finset.Icc 1 H,
        ψ h * (liouville3 (W * h + b) (n + W * m) -
          g0 (m : ZMod P) * g1 ((m : ZMod P) + (h : ZMod P)) * g2 ((m : ZMod P) + 2 * (h : ZMod P))))]
  -- Choose `X₀` large enough that shift error + `logH / log x` overhead <= `ε / 4`
  let L0 : ℝ := max 100 (72 * (W : ℝ) * (P : ℝ) / ε)
  refine ⟨max 3 (Real.exp L0), le_max_left _ _, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hxE : Real.exp L0 ≤ x := le_trans (le_max_right _ _) hx
  have hlogx_ge : L0 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr hxE
  have hlogx_100 : 100 ≤ Real.log x := le_trans (le_max_left _ _) hlogx_ge
  have hlogx_pos : 0 < Real.log x := by linarith
  set N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogH_le : logH N ≤ Real.log x + 1 :=
    (logH_le_log_add_one hN1).trans (by linarith [Real.log_le_log (by exact_mod_cast hN1) hN_le_x])
  -- Shift average equals `∑_{n=1}^N (1 / (n * log x)) * inner(n)`
  let S_orig : ℝ := (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, ψ h * fLog3 x (W * h + b)
  let S_avg : ℝ := (1 / (P : ℝ)) * ∑ m ∈ Finset.range P,
    (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, ψ h *
      ((1 / Real.log x) * ∑ n ∈ Finset.Icc 1 N, liouville3 (W * h + b) (n + W * m) / (n : ℝ))
  have hshift_err : |S_orig - S_avg| ≤ ε / 8 := by
    have hconst : S_orig = (1 / (P : ℝ)) * ∑ _m ∈ Finset.range P, S_orig := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hP_pos.ne']
    have hdiff_eq : S_orig - S_avg =
        (1 / (P : ℝ)) * ∑ m ∈ Finset.range P, (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, ψ h *
          (fLog3 x (W * h + b) -
            (1 / Real.log x) * ∑ n ∈ Finset.Icc 1 N, liouville3 (W * h + b) (n + W * m) / (n : ℝ)) := by
      conv_lhs => rw [hconst]
      dsimp only [S_orig, S_avg]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun h _ => by ring
    have h1shift : ∀ m ∈ Finset.range P, ∀ h ∈ Finset.Icc 1 H,
        |fLog3 x (W * h + b) -
          (1 / Real.log x) * ∑ n ∈ Finset.Icc 1 N, liouville3 (W * h + b) (n + W * m) / (n : ℝ)| ≤
        3 * (W : ℝ) * (P : ℝ) / Real.log x := by
      intro m hm h _
      have hlsd := log_shift_diff (N := N) (r := W * m) hN1 (fun n => liouville3 (W * h + b) n)
        (fun n => abs_liouville3_le_one _ _)
      have hHpos : 0 < logH N := logH_pos hN1
      have hrew :
          (1 / Real.log x) * ∑ n ∈ Finset.Icc 1 N, liouville3 (W * h + b) (n + W * m) / (n : ℝ) -
            fLog3 x (W * h + b) =
          (logH N / Real.log x) *
            (∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 (W * h + b) (n + W * m) -
              ∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 (W * h + b) n) := by
        unfold fLog3 logW
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun n _ => by
          field_simp [hHpos.ne', hlogx_pos.ne']
      rw [abs_sub_comm, hrew, abs_mul, abs_of_pos (div_pos hHpos hlogx_pos)]
      calc (logH N / Real.log x) * _
          ≤ (logH N / Real.log x) * ((3 * ((W * m : ℕ) : ℝ)) / logH N) :=
            mul_le_mul_of_nonneg_left hlsd (by positivity)
        _ = 3 * (W : ℝ) * (m : ℝ) / Real.log x := by
            rw [Nat.cast_mul]; field_simp [hHpos.ne', hlogx_pos.ne']
        _ ≤ 3 * (W : ℝ) * (P : ℝ) / Real.log x := by
            have hmP : (m : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_range.mp hm).le
            gcongr
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (P : ℝ))]
    have hbd : |∑ m ∈ Finset.range P, (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, ψ h *
          (fLog3 x (W * h + b) -
            (1 / Real.log x) * ∑ n ∈ Finset.Icc 1 N, liouville3 (W * h + b) (n + W * m) / (n : ℝ))| ≤
        (P : ℝ) * (9 * (W : ℝ) * (P : ℝ) / Real.log x) := by
      calc _ ≤ ∑ m ∈ Finset.range P, |(1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, ψ h *
              (fLog3 x (W * h + b) -
                (1 / Real.log x) * ∑ n ∈ Finset.Icc 1 N, liouville3 (W * h + b) (n + W * m) / (n : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.range P, (9 * (W : ℝ) * (P : ℝ) / Real.log x) := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (H : ℝ))]
            calc (1 / (H : ℝ)) * |∑ h ∈ Finset.Icc 1 H, _|
                ≤ (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, |ψ h| * (3 * (W : ℝ) * (P : ℝ) / Real.log x) := by
                  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun h hh => ?_)) (by positivity)
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left (h1shift m hm h hh) (abs_nonneg _)
              _ = ((1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, |ψ h|) * (3 * (W : ℝ) * (P : ℝ) / Real.log x) := by
                  rw [← Finset.sum_mul]; ring
              _ ≤ 3 * (3 * (W : ℝ) * (P : ℝ) / Real.log x) :=
                  mul_le_mul_of_nonneg_right hψ_l1 (by positivity)
              _ = 9 * (W : ℝ) * (P : ℝ) / Real.log x := by ring
        _ = (P : ℝ) * (9 * (W : ℝ) * (P : ℝ) / Real.log x) := by simp
    have h9 : 9 * (W : ℝ) * (P : ℝ) / Real.log x ≤ ε / 8 := by
      rw [div_le_iff₀ hlogx_pos]
      have h72 : 72 * (W : ℝ) * (P : ℝ) / ε ≤ Real.log x := le_trans (le_max_right _ _) hlogx_ge
      have := mul_le_mul_of_nonneg_right h72 hε.le
      rw [div_mul_cancel₀ _ hε.ne'] at this
      linarith
    calc (1 / (P : ℝ)) * _ ≤ (1 / (P : ℝ)) * ((P : ℝ) * (9 * (W : ℝ) * (P : ℝ) / Real.log x)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 9 * (W : ℝ) * (P : ℝ) / Real.log x := by field_simp [hP_pos.ne']
      _ ≤ ε / 8 := h9
  have hSavg_le : |S_avg| ≤ (1 + 1 / 100 : ℝ) * ((3 / 4 : ℝ) * ε) := by
    have hswap : S_avg = (1 / Real.log x) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ *
        ((1 / (P : ℝ)) * (1 / (H : ℝ)) *
          ∑ m ∈ Finset.range P, ∑ h ∈ Finset.Icc 1 H, ψ h * liouville3 (W * h + b) (n + W * m)) := by
      dsimp only [S_avg]
      have h1 : ∀ m ∈ Finset.range P,
          (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, ψ h *
            ((1 / Real.log x) * ∑ n ∈ Finset.Icc 1 N, liouville3 (W * h + b) (n + W * m) / (n : ℝ)) =
          ∑ n ∈ Finset.Icc 1 N, (1 / Real.log x) * (n : ℝ)⁻¹ * (1 / (H : ℝ)) *
            ∑ h ∈ Finset.Icc 1 H, ψ h * liouville3 (W * h + b) (n + W * m) := fun m _ => by
        have hstep : ∀ h ∈ Finset.Icc 1 H,
            ψ h * ((1 / Real.log x) * ∑ n ∈ Finset.Icc 1 N, liouville3 (W * h + b) (n + W * m) / (n : ℝ)) =
            ∑ n ∈ Finset.Icc 1 N, (1 / Real.log x) * (n : ℝ)⁻¹ * (ψ h * liouville3 (W * h + b) (n + W * m)) :=
          fun h _ => by
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by rw [div_eq_mul_inv]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hswap, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.log x)]
    calc (1 / Real.log x) * |∑ n ∈ Finset.Icc 1 N, _|
        ≤ (1 / Real.log x) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * ((3 / 4 : ℝ) * ε) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun n _ => ?_)) (by positivity)
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          exact mul_le_mul_of_nonneg_left (hinner_bound n) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = (logH N / Real.log x) * ((3 / 4 : ℝ) * ε) := by
          rw [← Finset.sum_mul]; unfold logH; ring
      _ ≤ (1 + 1 / 100 : ℝ) * ((3 / 4 : ℝ) * ε) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ hlogx_pos]
          linarith [hlogH_le, hlogx_100]
  change |S_orig| ≤ ε
  have htri := abs_sub_abs_le_abs_sub S_orig S_avg
  linarith [htri, hshift_err, hSavg_le, hε]

end

end MrtTt2018
