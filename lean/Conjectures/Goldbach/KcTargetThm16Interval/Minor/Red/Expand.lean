import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Excision

/-! Signed-cofactor expansion of `QpmY` and excision of non-primitive terms for
Proposition 10.3(i), upgraded to `M * N₀ ≤ H`, signed `q ∈ [-4H, H]`, and rough `I_N`.

Adapted from Conjectures.Goldbach.KcTargetThm26BilinearV2 (Minor/Red/Expand.lean). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcThm16.MinRed

open Classical in
lemma SY_expand_eq_sum6 (H Y : ℕ) (η : ℝ → ℝ) (α β : ℕ → ℂ)
    (A_Y I_M I_N : Finset ℕ) (hAY_pos : ∀ a ∈ A_Y, 0 < a) :
    ((∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
        ‖∑ a ∈ A_Y, ∑ m ∈ I_M,
          ∑ n ∈ I_N.filter (fun n : ℕ => (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q),
            ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * α m * β n‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          α m * star (α r) * β n * star (β s) *
          (if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
              (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
              (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
            then (1 : ℂ) else 0) := by
  have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [Complex.ofReal_sum]
  have hq_exp : ∀ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
      ((‖∑ a ∈ A_Y, ∑ m ∈ I_M,
          ∑ n ∈ I_N.filter (fun n : ℕ => (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q),
            ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * α m * β n‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          α m * star (α r) * β n * star (β s) *
          (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
              (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
            then (1 : ℂ) else 0) := by
    intro q _
    rw [hnormSq]
    have hrewrite :
        (∑ a ∈ A_Y, ∑ m ∈ I_M,
          ∑ n ∈ I_N.filter (fun n : ℕ => (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q),
            ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * α m * β n) =
        ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N,
          (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q then
            ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * α m * β n else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
    rw [hrewrite, star_sum]
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hswap1 : ∀ m ∈ I_M,
        (∑ n ∈ I_N, ∑ b ∈ A_Y, ∑ r ∈ I_M, ∑ s ∈ I_N,
          (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q then
              ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * α m * β n else 0) *
            star (if (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q then
              ((η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * α r * β s else 0)) =
        ∑ b ∈ A_Y, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            α m * star (α r) * β n * star (β s) *
            (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
                (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
              then (1 : ℂ) else 0) := by
      intro m _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
        Finset.sum_congr rfl fun s _ => ?_
      by_cases h1 : (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q <;>
        by_cases h2 : (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q <;>
        simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, star_zero, mul_zero,
          zero_mul, mul_one, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
  rw [Finset.sum_congr rfl hq_exp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have ha0 : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (hAY_pos a ha).ne'
  by_cases hex : ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
      (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
      (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
  · rcases hex with ⟨q₀, hq₀, h1, h2⟩
    have hex' : ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
        (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
        (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q := ⟨q₀, hq₀, h1, h2⟩
    simp only [hex', ↓reduceIte]
    rw [Finset.sum_eq_single q₀]
    · simp only [h1, h2, and_self, ↓reduceIte]
    · intro q _ hqne
      split_ifs with hq
      · exact absurd (mul_left_cancel₀ ha0 (hq.1.symm.trans h1)) hqne
      · rfl
    · intro hnot; exact absurd hq₀ hnot
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun q hq => ?_
    split_ifs with hc
    · exact absurd ⟨q, hq, hc⟩ hex
    · rfl

open Classical in
lemma excision_and_abs_bound
    {H k M N₀ M₁ M₂ N₁ N₂ Y : ℕ} {C_β A₀ T z : ℝ}
    (hH : 4 ≤ H) (hA₀ : 0 < A₀) (hk : 1 ≤ k) (hCβ : 0 < C_β) (hT : 0 ≤ T)
    {η ψ : ℝ → ℝ}
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {A_Y : Finset ℕ} (hAY_sub : A_Y ⊆ Finset.Icc Y (4 * Y))
    (hAY_props : ∀ a ∈ A_Y,
      (Y ≤ a ∧ a ≤ 4 * Y) ∧ Nat.Coprime a H ∧ a.primeFactors.card = k ∧
      (∀ p : ℕ, p.Prime → p ∣ a → Real.exp T < (p : ℝ) ∧ (p : ℝ) < z))
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀)
    (hM1 : M ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M)
    (hN01 : N₀ ≤ N₁) (hN12 : N₁ ≤ N₂) (hN2 : N₂ ≤ 2 * N₀)
    (hMN : M * N₀ ≤ H)
    (hY2 : 2 ≤ Y)
    (hY_lo : Real.exp T / 4 ≤ (Y : ℝ))
    (h5Yz : 5 * (Y : ℝ) < z)
    (h4Y_sq : (4 * Y) * (4 * Y) ≤ M)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ (Real.log (H : ℝ)) ^ (C_β / 2))
    (hβ : ∀ n, ‖β n‖ ≤ (Real.log (H : ℝ)) ^ (C_β / 2)) :
    let L := Real.log (H : ℝ)
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := (Finset.Ioc N₁ N₂).filter
      (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n H)
    let S_Y : ℝ :=
      ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
        ‖∑ a ∈ A_Y, ∑ m ∈ I_M,
          ∑ n ∈ I_N.filter (fun n : ℕ => (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q),
            ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * α m * β n‖ ^ 2
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_maj := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let S_Y_maj : ℂ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          α m * star (α r) * β n * star (β s) * H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
    let isPrim := fun (a b m r n s : ℕ) =>
      Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
    let S_Y_min_prim : ℂ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
        else 0
    let S_Y_abs_prim : ℝ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ‖((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
        else 0
    ‖(S_Y : ℂ) - S_Y_maj - S_Y_min_prim‖ ≤
        30000 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) ∧
      S_Y_abs_prim ≤
        4352 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
  intro L I_M I_N S_Y M_arc m_arc H_maj H_min S_Y_maj isPrim
    S_Y_min_prim S_Y_abs_prim
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hY1 : 1 ≤ Y := by omega
  have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hLβ_ge1 : (1 : ℝ) ≤ L ^ C_β := Real.one_le_rpow hL.le hCβ.le
  have hLA₀_ge1 : (1 : ℝ) ≤ L ^ A₀ := Real.one_le_rpow hL.le hA₀.le
  have hL3A₀_ge1 : (1 : ℝ) ≤ L ^ (3 * A₀) := Real.one_le_rpow hL.le (by linarith)
  have hL2β3A : L ^ (2 * C_β) * L ^ (3 * A₀) = L ^ (2 * C_β + 3 * A₀) := by
    rw [← Real.rpow_add hLpos]
  have hmax4H : max (4 * (H : ℝ)) 1 = 4 * (H : ℝ) :=
    max_eq_left (by exact_mod_cast (by omega : 1 ≤ 4 * H))
  have hlog2_le4 : Real.log (2 * (H : ℝ)) + 1 ≤ Real.log (4 * (H : ℝ)) + 1 := by
    have hlogH : Real.log (2 * (H : ℝ)) ≤ Real.log (4 * (H : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hlog4H_ge1 : (1 : ℝ) ≤ Real.log (4 * (H : ℝ)) + 1 := by
    have : (0 : ℝ) ≤ Real.log (4 * (H : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * H))
    linarith
  have hlog4H_sq_le4 : (Real.log (4 * (H : ℝ)) + 1) ^ 2 ≤ (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
    have hsq : (1 : ℝ) ≤ (Real.log (4 * (H : ℝ)) + 1) ^ 2 := one_le_pow₀ hlog4H_ge1
    nlinarith only [hsq, sq_nonneg (Real.log (4 * (H : ℝ)) + 1)]
  -- Volume of M_arc: ≤ 16 * L^(3 * A₀) / Y
  set Q : ℕ := ⌊L ^ A₀⌋₊
  set δ : ℝ := 2 * L ^ A₀ / (Y : ℝ)
  have hδ_nn : 0 ≤ δ := by positivity
  obtain ⟨hM_meas, hM_sub, hM_vol0⟩ := major_arc_measurable_and_vol Q δ hδ_nn
  set V_arc : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ)
  have hV_arc_nn : 0 ≤ V_arc := by positivity
  have hM_vol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal V_arc := by
    have hQ_le : (Q : ℝ) ≤ L ^ A₀ := Nat.floor_le (by positivity)
    have hvol_le : (Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ) ≤ V_arc := by
      have h3Q : 3 * (Q : ℝ) + 1 ≤ 4 * L ^ A₀ := by linarith
      have h1 : (Q : ℝ) * (3 * (Q : ℝ) + 1) ≤ L ^ A₀ * (4 * L ^ A₀) :=
        mul_le_mul hQ_le h3Q (by positivity) (by positivity)
      have h2 : (Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ) ≤ (L ^ A₀ * (4 * L ^ A₀)) * (2 * δ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (L ^ A₀ * (4 * L ^ A₀)) * (2 * δ) = V_arc := by
        dsimp only [δ, V_arc]
        have hpow : L ^ A₀ * L ^ A₀ * L ^ A₀ = L ^ (3 * A₀) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
          congr 1; ring
        calc (L ^ A₀ * (4 * L ^ A₀)) * (2 * (2 * L ^ A₀ / (Y : ℝ)))
            = 16 * (L ^ A₀ * L ^ A₀ * L ^ A₀) / (Y : ℝ) := by ring
          _ = 16 * L ^ (3 * A₀) / (Y : ℝ) := by rw [hpow]
      linarith
    exact hM_vol0.trans (ENNReal.ofReal_le_ofReal hvol_le)
  -- Basic properties of A_Y, I_M, I_N, coefficients
  have hAY_card : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ) := by
    have h1 : A_Y.card ≤ (Finset.Icc Y (4 * Y)).card := Finset.card_le_card hAY_sub
    have h2 : (Finset.Icc Y (4 * Y)).card ≤ 4 * Y := by rw [Nat.card_Icc]; omega
    exact_mod_cast h1.trans h2
  have hcop_a_m : ∀ a ∈ A_Y, ∀ m ∈ I_M, Nat.Coprime a m := fun a ha m hm =>
    coprime_of_lt_z_rough (fun p hp hpa => ((hAY_props a ha).2.2.2 p hp hpa).2)
      (Finset.mem_filter.mp hm).2.1
  have hmn_le_4H : ∀ m ∈ I_M, ∀ n ∈ I_N, m * n ≤ 4 * H := by
    intro m hm n hn
    have hm2 : m ≤ 2 * M := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2.trans hM2
    have hn2 : n ≤ 2 * N₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2.trans hN2
    calc m * n ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul hm2 hn2
      _ = 4 * (M * N₀) := by ring
      _ ≤ 4 * H := Nat.mul_le_mul_left 4 hMN
  let wt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a b m r n s =>
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      α m * star (α r) * β n * star (β s)
  have hwt_bd : ∀ a b m r n s, ‖wt a b m r n s‖ ≤ L ^ (2 * C_β) := by
    intro a b m r n s
    dsimp only [wt]
    have hηa := hη01 ((a : ℝ) / (Y : ℝ))
    have hηb := hη01 ((b : ℝ) / (Y : ℝ))
    have hreal_bd : ‖(((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hηa.1 hηb.1)]
      nlinarith only [hηa, hηb]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star]
    have h1 := mul_le_mul hreal_bd (hα m) (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul h1 (hα r) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul h2 (hβ n) (norm_nonneg _) (by positivity)
    have h4 := mul_le_mul h3 (hβ s) (norm_nonneg _) (by positivity)
    refine h4.trans (le_of_eq ?_)
    rw [one_mul, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    congr 1; ring
  let indQ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a b m r n s =>
    if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
        (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
        (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
      then (1 : ℂ) else 0
  have hSY_expand : (S_Y : ℂ) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        wt a b m r n s * indQ a b m r n s :=
    SY_expand_eq_sum6 H Y η α β A_Y I_M I_N fun a ha =>
      lt_of_lt_of_le (by omega : 0 < Y) (hAY_props a ha).1.1
  -- Count of b ∈ A_Y not coprime to a
  have hcount_div_AY : ∀ a ∈ A_Y,
      ((A_Y.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ) ≤
        4 * (k : ℝ) * (Y : ℝ) * Real.exp (-T) := by
    intro a ha
    have ha0 : a ≠ 0 := by have := (hAY_props a ha).1.1; omega
    have hsub : A_Y.filter (fun b => ¬ Nat.Coprime a b) ⊆
        a.primeFactors.biUnion (fun p => A_Y.filter (fun b => p ∣ b)) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbA, hnc⟩
      have hgcd_ne1 : Nat.gcd a b ≠ 1 := hnc
      set p := (Nat.gcd a b).minFac
      have hp_pr : p.Prime := Nat.minFac_prime hgcd_ne1
      have hp_dvd : p ∣ Nat.gcd a b := Nat.minFac_dvd _
      exact Finset.mem_biUnion.mpr ⟨p,
        Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_dvd (Nat.gcd_dvd_left a b), ha0⟩,
        Finset.mem_filter.mpr ⟨hbA, dvd_trans hp_dvd (Nat.gcd_dvd_right a b)⟩⟩
    have hper_p : ∀ p ∈ a.primeFactors,
        ((A_Y.filter (fun b => p ∣ b)).card : ℝ) ≤ 4 * (Y : ℝ) * Real.exp (-T) := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
      have hp_gt : Real.exp T < (p : ℝ) := ((hAY_props a ha).2.2.2 p hp_pr hp_dvd).1
      have hsub_p : A_Y.filter (fun b => p ∣ b) ⊆
          (Finset.Icc 1 (4 * Y / p)).image (fun q => p * q) := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbA, hpb⟩
        rcases hpb with ⟨q, hq⟩
        have hbY := (hAY_props b hbA).1
        have hq1 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · simp at hq; omega
          · exact hpos
        have hqle : q ≤ 4 * Y / p :=
          (Nat.le_div_iff_mul_le hp_pr.pos).mpr (by rw [mul_comm, ← hq]; exact hbY.2)
        exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqle⟩, hq.symm⟩
      have hcard_p : (A_Y.filter (fun b => p ∣ b)).card ≤ 4 * Y / p := by
        calc (A_Y.filter (fun b => p ∣ b)).card
            ≤ ((Finset.Icc 1 (4 * Y / p)).image (fun q => p * q)).card := Finset.card_le_card hsub_p
          _ ≤ (Finset.Icc 1 (4 * Y / p)).card := Finset.card_image_le
          _ = 4 * Y / p := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc ((A_Y.filter (fun b => p ∣ b)).card : ℝ)
          ≤ ((4 * Y / p : ℕ) : ℝ) := by exact_mod_cast hcard_p
        _ ≤ ((4 * Y : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
        _ = 4 * (Y : ℝ) * ((p : ℝ)⁻¹) := by push_cast; ring
        _ ≤ 4 * (Y : ℝ) * Real.exp (-T) := by
              rw [Real.exp_neg]
              exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hp_gt.le) (by positivity)
    calc ((A_Y.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ)
        ≤ ((a.primeFactors.biUnion (fun p => A_Y.filter (fun b => p ∣ b))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ (∑ p ∈ a.primeFactors, (A_Y.filter (fun b => p ∣ b)).card : ℕ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ = ∑ p ∈ a.primeFactors, ((A_Y.filter (fun b => p ∣ b)).card : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _p ∈ a.primeFactors, (4 * (Y : ℝ) * Real.exp (-T)) := Finset.sum_le_sum hper_p
      _ = (a.primeFactors.card : ℝ) * (4 * (Y : ℝ) * Real.exp (-T)) := by simp
      _ = 4 * (k : ℝ) * (Y : ℝ) * Real.exp (-T) := by rw [(hAY_props a ha).2.2.1]; ring
  -- Signed-cofactor mean square bound
  let N_q : ℕ → ℤ → ℝ := fun a q =>
    (((I_M ×ˢ I_N).filter (fun p => (H : ℤ) - (p.1 : ℤ) * (p.2 : ℤ) = (a : ℤ) * q)).card : ℝ)
  have hNq_sq_le : ∀ a ∈ A_Y,
      ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 ≤
        16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ) := by
    intro a ha
    have haY := (hAY_props a ha).1
    have ha_copH := (hAY_props a ha).2.1
    have ha_sq : a * a ≤ M := (Nat.mul_le_mul haY.2 haY.2).trans h4Y_sq
    have hsub_IM : I_M ⊆ Finset.Ioc M₁ M₂ := Finset.filter_subset _ _
    have hsub_IN : I_N ⊆ Finset.Ioc N₁ N₂ := Finset.filter_subset _ _
    have hstep1 : ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 ≤
        ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
          ((((Finset.Ioc M₁ M₂ ×ˢ Finset.Ioc N₁ N₂).filter
            (fun p => (H : ℤ) - (p.1 : ℤ) * (p.2 : ℤ) = (a : ℤ) * q)).card : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun q _ => ?_
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
      dsimp only [N_q]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.product_subset_product hsub_IM hsub_IN))
    have hcof := cofactor_sq_sum_le hH hM hN₀ hM1 hM12 hM2 hN01 hN12 hN2 hMN
      (by omega : 1 ≤ a) ha_copH ha_sq
    have hlog2_sq : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ (Real.log (4 * (H : ℝ)) + 1) ^ 2 := by
      have hnn : 0 ≤ Real.log (2 * (H : ℝ)) + 1 := by
        have : (0 : ℝ) ≤ Real.log (2 * (H : ℝ)) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * H))
        linarith
      exact pow_le_pow_left₀ hnn hlog2_le4 2
    have hdiv_le : 16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) ≤
        16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ) := by
      calc 16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ)
          ≤ 16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog2_sq (by positivity)) (by positivity)
        _ ≤ 16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hYpos (by exact_mod_cast haY.1)
    exact (hstep1.trans hcof).trans hdiv_le
  -- Real indicator for signed cofactor q
  let indQR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a b m r n s =>
    if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
        (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
        (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
      then 1 else 0
  have hindQ_sum : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s =
        ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q := by
    intro a ha b _
    have ha0 : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (lt_of_lt_of_le (by omega : 0 < Y) (hAY_props a ha).1.1).ne'
    have hpt : ∀ m ∈ I_M, ∀ r ∈ I_M, ∀ n ∈ I_N, ∀ s ∈ I_N,
        indQR a b m r n s =
          ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
            (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
                (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
              then (1 : ℝ) else 0) := by
      intro m _ r _ n _ s _
      dsimp only [indQR]
      by_cases hex : ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
          (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
          (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
      · rcases hex with ⟨q₀, hq₀, h1, h2⟩
        simp only [show ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
            (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
            (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q from ⟨q₀, hq₀, h1, h2⟩, ↓reduceIte]
        rw [Finset.sum_eq_single q₀]
        · simp only [h1, h2, and_self, ↓reduceIte]
        · intro q _ hqne
          split_ifs with hq
          · exact absurd (mul_left_cancel₀ ha0 (hq.1.symm.trans h1)) hqne
          · rfl
        · intro hnot; exact absurd hq₀ hnot
      · simp only [hex, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun q hq => ?_
        split_ifs with hc
        · exact absurd ⟨q, hq, hc⟩ hex
        · rfl
    have hrew : ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s =
        ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
              (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
            then (1 : ℝ) else 0) := by
      calc
        ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s
            = ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
                ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
                  (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
                      (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
                    then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r hr =>
                Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun s hs => hpt m hm r hr n hn s hs
        _ = ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
              ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
                (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
                    (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
                  then (1 : ℝ) else 0) := by
              trans (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N,
                ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), ∑ s ∈ I_N,
                  (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
                      (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
                    then (1 : ℝ) else 0))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              trans (∑ m ∈ I_M, ∑ r ∈ I_M,
                ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), ∑ n ∈ I_N, ∑ s ∈ I_N,
                  (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
                      (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
                    then (1 : ℝ) else 0))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              trans (∑ m ∈ I_M,
                ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
                  (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
                      (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q
                    then (1 : ℝ) else 0))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              exact Finset.sum_comm
    rw [hrew]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hfactor : ∀ (c : ℕ), N_q c q =
        ∑ m ∈ I_M, ∑ n ∈ I_N,
          (if (H : ℤ) - (m : ℤ) * (n : ℤ) = (c : ℤ) * q then (1 : ℝ) else 0) := fun c => by
      dsimp only [N_q]
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hfactor a, hfactor b]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : (H : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q <;>
      by_cases h2 : (H : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
  -- Major congruence count bound over I_M × I_M × I_N × I_N (factor 16)
  have hcongr_le : ∀ a ∈ A_Y, ∀ b ∈ A_Y, ∀ p : ℕ, 1 ≤ p →
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0)) ≤
        16 * ((M : ℝ) * (N₀ : ℝ)) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
    intro a ha b hb p hp
    have hsub_IM : I_M ⊆ Finset.Ioc M₁ M₂ := Finset.filter_subset _ _
    have hsub_IN : I_N ⊆ Finset.Ioc N₁ N₂ := Finset.filter_subset _ _
    have hrew :
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0)) ≤
        ((((Finset.Ioc M₁ M₂ ×ˢ Finset.Ioc N₁ N₂) ×ˢ
          (Finset.Ioc M₁ M₂ ×ˢ Finset.Ioc N₁ N₂)).filter (fun x =>
          (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
          p ∣ x.2.1 * x.2.2)).card : ℝ) := by
      have hcard_eq :
          ((((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
            (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
            p ∣ x.2.1 * x.2.2)).card : ℝ) =
          ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product, Finset.sum_product]
        simp_rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
          Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
      rw [← hcard_eq]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.product_subset_product (Finset.product_subset_product hsub_IM hsub_IN)
          (Finset.product_subset_product hsub_IM hsub_IN)))
    have hm := major_congr_count_le (M₁ := M₁) (N₁ := N₁) hH hM2 hN2 hMN
      (hAY_props a ha).2.1 (hAY_props b hb).2.1 hp
    rw [hmax4H] at hm
    exact hrew.trans hm
  -- Bound 1: non-coprime a, b in indQR
  have hB1 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b then indQR a b m r n s else 0)) ≤
        256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) :=
    excision_B1_bound hYpos A_Y I_M I_N N_q hAY_card hcount_div_AY hNq_sq_le hindQ_sum
  -- Bound 2: non-coprime a, b in major-arc congruence
  have hB2 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
        4096 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T) := by
    have hper_ab : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
          if ¬ Nat.Coprime a b then
            V_arc * (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4) else 0 := by
      intro a ha b hb
      by_cases hcop : Nat.Coprime a b
      · simp only [eq_true hcop, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
      · simp only [eq_false hcop, not_false_eq_true, true_and, ↓reduceIte]
        have hrew : (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) =
            V_arc * ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
              (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ 1 ∣ r * s then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
            Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
          simp only [one_dvd, and_true]; split_ifs <;> ring
        rw [hrew]
        have hc1 := hcongr_le a ha b hb 1 le_rfl
        simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, mul_one, Real.sqrt_one,
          div_one] at hc1
        exact mul_le_mul_of_nonneg_left hc1 hV_arc_nn
    calc
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0))
          ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y,
              (if ¬ Nat.Coprime a b then
                V_arc * (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4) else 0) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hper_ab a ha b hb
      _ = ∑ a ∈ A_Y, ((A_Y.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ) *
            (V_arc * (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _a ∈ A_Y, (4 * (k : ℝ) * (Y : ℝ) * Real.exp (-T)) *
            (V_arc * (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4)) :=
            Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hcount_div_AY a ha) (by positivity)
      _ = (A_Y.card : ℝ) * ((4 * (k : ℝ) * (Y : ℝ) * Real.exp (-T)) *
            (V_arc * (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4))) := by simp
      _ ≤ (4 * (Y : ℝ)) * ((4 * (k : ℝ) * (Y : ℝ) * Real.exp (-T)) *
            (V_arc * (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4))) :=
            mul_le_mul_of_nonneg_right hAY_card (by positivity)
      _ = 4096 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T) := by
            dsimp only [V_arc]; field_simp [hYpos.ne']; ring
  -- Bound 3: non-coprime b, s
  have hB3 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
        8192 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
    have hper_ab : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
          V_arc * (32 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 *
            Real.exp (-T / 2)) := by
      intro a ha b hb
      have hpull :
          (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) =
          V_arc * ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hpull]
      have hb0 : b ≠ 0 := by have := (hAY_props b hb).1.1; omega
      exact mul_le_mul_of_nonneg_left
        (excision_B3_per_ab I_M I_N hb0 (hAY_props b hb).2.2.1
          (fun p hp hpb => ((hAY_props b hb).2.2.2 p hp hpb).1) (hcongr_le a ha b hb))
        hV_arc_nn
    calc
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0))
          ≤ ∑ _a ∈ A_Y, ∑ _b ∈ A_Y,
              V_arc * (32 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 *
                Real.exp (-T / 2)) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hper_ab a ha b hb
      _ = (A_Y.card : ℝ) * ((A_Y.card : ℝ) *
            (V_arc * (32 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 *
              Real.exp (-T / 2)))) := by simp
      _ ≤ (4 * (Y : ℝ)) * ((4 * (Y : ℝ)) *
            (V_arc * (32 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 *
              Real.exp (-T / 2)))) := by
            have h1 := mul_le_mul_of_nonneg_right hAY_card (by positivity : 0 ≤ V_arc *
              (32 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 *
                Real.exp (-T / 2)))
            exact mul_le_mul hAY_card h1 (by positivity) (by positivity)
      _ = 8192 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
            dsimp only [V_arc]; field_simp [hYpos.ne']; ring
  -- Bound 4: non-coprime a, n (by symmetry with hB3)
  have hB4 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
        8192 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
    have heq :
        (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) =
        (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      have hdvd_iff : ((H : ℤ) ∣ (a : ℤ) * r * s - (b : ℤ) * m * n) ↔
          ((H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s) := by
        rw [show (a : ℤ) * r * s - (b : ℤ) * m * n = -((b : ℤ) * m * n - (a : ℤ) * r * s) by ring,
          dvd_neg]
      simp only [hdvd_iff]
    rw [heq]; exact hB3
  -- Bound 5: diagonal b*m*n = a*r*s
  have hB5 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0)) ≤
        4096 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T) := by
    have hper_ab : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if Nat.Coprime a b ∧ b * m * n = a * r * s then (1 : ℝ) else 0)) ≤
          4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
      intro a ha b hb
      by_cases hcop : Nat.Coprime a b
      · simp_rw [eq_true hcop, true_and]
        exact diag_bmn_eq_ars_count_le I_M I_N (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          hM1 hM12 hM2 hN01 hN12 hN2 (by omega : 1 ≤ H) hMN hY2
          (hAY_props a ha).1.1 (hAY_props b hb).1.1 hcop
          (fun m hm => hcop_a_m a ha m hm) (fun r hr => hcop_a_m b hb r hr)
      · simp only [eq_false hcop, false_and, ↓reduceIte, Finset.sum_const_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) hN₀pos.le) hYpos.le)
          (pow_nonneg (by linarith only [hlog4H_ge1]) 4)
    have hY_inv_le : (1 : ℝ) / (Y : ℝ) ≤ 4 * Real.exp (-T) := by
      have h1 : Real.exp T ≤ 4 * (Y : ℝ) := by linarith only [hY_lo]
      rw [Real.exp_neg, one_div]
      calc (Y : ℝ)⁻¹ = 4 * (4 * (Y : ℝ))⁻¹ := by field_simp [hYpos.ne']
        _ ≤ 4 * (Real.exp T)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) h1) (by norm_num)
    have hB5_fac_nn : 0 ≤ V_arc * (4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 4) :=
      mul_nonneg hV_arc_nn (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) hN₀pos.le) hYpos.le)
        (pow_nonneg (by linarith only [hlog4H_ge1]) 4))
    calc
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0))
          = ∑ a ∈ A_Y, ∑ b ∈ A_Y, V_arc * ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
              (if Nat.Coprime a b ∧ b * m * n = a * r * s then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ ≤ ∑ _a ∈ A_Y, ∑ _b ∈ A_Y,
            V_arc * (4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 4) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
              mul_le_mul_of_nonneg_left (hper_ab a ha b hb) hV_arc_nn
      _ = (A_Y.card : ℝ) * ((A_Y.card : ℝ) *
            (V_arc * (4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 4))) := by simp
      _ ≤ (4 * (Y : ℝ)) * ((4 * (Y : ℝ)) *
            (V_arc * (4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 4))) := by
            have h1 := mul_le_mul_of_nonneg_right hAY_card hB5_fac_nn
            exact mul_le_mul hAY_card h1 (mul_nonneg (Nat.cast_nonneg _) hB5_fac_nn) (mul_nonneg (by norm_num) hYpos.le)
      _ = (1024 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 4) * (1 / (Y : ℝ)) := by
            dsimp only [V_arc]; field_simp [hYpos.ne']; ring
      _ ≤ (1024 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 4) * (4 * Real.exp (-T)) :=
            mul_le_mul_of_nonneg_left hY_inv_le
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) hN₀pos.le) hYpos.le)
                (Real.rpow_nonneg hLpos.le _)) (pow_nonneg (by linarith only [hlog4H_ge1]) 4))
      _ = 4096 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T) := by ring
  -- Pointwise domination for (S_Y : ℂ) - S_Y_maj - S_Y_min_prim
  have hdiff_eq : (S_Y : ℂ) - S_Y_maj - S_Y_min_prim =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        wt a b m r n s * (indQ a b m r n s - H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b -
          (if isPrim a b m r n s then H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b else 0)) := by
    rw [hSY_expand]
    dsimp only [S_Y_maj, S_Y_min_prim]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    dsimp only [wt]
    split_ifs <;> ring
  have hdiff_pt : ∀ a ∈ A_Y, ∀ b ∈ A_Y, ∀ m ∈ I_M, ∀ r ∈ I_M, ∀ n ∈ I_N, ∀ s ∈ I_N,
      ‖wt a b m r n s * (indQ a b m r n s - H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b -
          (if isPrim a b m r n s then H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b else 0))‖ ≤
        L ^ (2 * C_β) * (
          (if ¬ Nat.Coprime a b then indQR a b m r n s else 0) +
          (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0) +
          (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0) +
          (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0) +
          (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0)) := by
    intro a ha b hb m hm r hr n hn s hs
    rw [norm_mul]
    have hcore := excision_core_pt hψ1 hψ0 hψ01 hM_meas hM_sub hV_arc_nn hM_vol
      (by omega : 1 ≤ H) hY2 (hAY_props a ha).1 (hAY_props b hb).1
      (hAY_props a ha).2.1 (hAY_props b hb).2.1
      (Finset.mem_filter.mp hm).2.1 (Finset.mem_filter.mp hm).2.2
      (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2
      (hmn_le_4H m hm n hn) (hmn_le_4H r hr s hs) h5Yz
    exact mul_le_mul (hwt_bd a b m r n s) hcore (norm_nonneg _) (by positivity)
  -- Assemble Part 1
  have hpart1 : ‖(S_Y : ℂ) - S_Y_maj - S_Y_min_prim‖ ≤
      30000 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
        (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
    rw [hdiff_eq]
    have hnorm_sum :
        ‖∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          wt a b m r n s * (indQ a b m r n s - H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b -
            (if isPrim a b m r n s then H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b else 0))‖ ≤
        L ^ (2 * C_β) * (
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime a b then indQR a b m r n s else 0)) +
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) +
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) +
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) +
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0))) := by
      have htri6 :
          ‖∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            wt a b m r n s * (indQ a b m r n s - H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b -
              (if isPrim a b m r n s then H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b else 0))‖ ≤
          ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            ‖wt a b m r n s * (indQ a b m r n s - H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b -
              (if isPrim a b m r n s then H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b else 0))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      refine htri6.trans ?_
      have hdom := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs =>
            hdiff_pt a ha b hb m hm r hr n hn s hs
      refine hdom.trans (le_of_eq ?_)
      exact sum6_mul_add5 A_Y A_Y I_M I_M I_N I_N (L ^ (2 * C_β))
        (fun a b m r n s => if ¬ Nat.Coprime a b then indQR a b m r n s else 0)
        (fun a b m r n s => if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)
        (fun a b m r n s => if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)
        (fun a b m r n s => if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)
        (fun a b m r n s => if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0)
    have hexp_le : Real.exp (-T) ≤ Real.exp (-T / 2) := by
      apply Real.exp_le_exp.mpr; linarith
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog4_nn : 0 ≤ (Real.log (4 * (H : ℝ)) + 1) ^ 4 := pow_nonneg (by linarith only [hlog4H_ge1]) 4
    have hL2β_nn : 0 ≤ L ^ (2 * C_β) := Real.rpow_nonneg hLpos.le _
    have hL3A₀_nn : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hLpos.le _
    set U : ℝ := (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
      (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2)
    have hU_nn : 0 ≤ U :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg k) hMpos.le) hN₀pos.le) hYpos.le) hL3A₀_nn) hlog4_nn) (Real.exp_pos _).le
    have hB1' : (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b then indQR a b m r n s else 0)) ≤ 256 * U := by
      refine hB1.trans ?_
      have hbase_nn : 0 ≤ 256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hMpos.le) hN₀pos.le) hYpos.le
      have h1 : (Real.log (4 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) ≤
          L ^ (3 * A₀) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
        have ha1 : (Real.log (4 * (H : ℝ)) + 1) ^ 2 ≤ L ^ (3 * A₀) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
          calc (Real.log (4 * (H : ℝ)) + 1) ^ 2
              ≤ 1 * (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by linarith only [hlog4H_sq_le4]
            _ ≤ L ^ (3 * A₀) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 :=
                  mul_le_mul_of_nonneg_right hL3A₀_ge1 hlog4_nn
        exact mul_le_mul ha1 hexp_le (Real.exp_pos _).le (mul_nonneg hL3A₀_nn hlog4_nn)
      have h2 := mul_le_mul_of_nonneg_left h1 hbase_nn
      dsimp only [U]; linarith only [h2]
    have hB2' : (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤ 4096 * U := by
      refine hB2.trans ?_
      have hbase_nn : 0 ≤ 4096 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (by norm_num) (Nat.cast_nonneg k)) hMpos.le) hN₀pos.le) hYpos.le) hL3A₀_nn) hlog4_nn
      have h2 := mul_le_mul_of_nonneg_left hexp_le hbase_nn
      dsimp only [U]; linarith only [h2]
    have hB5' : (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0)) ≤ 4096 * U := by
      refine hB5.trans ?_
      have hbase_nn : 0 ≤ 4096 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (by norm_num) hMpos.le) hN₀pos.le) hYpos.le) hL3A₀_nn) hlog4_nn
      have h1 : Real.exp (-T) ≤ (k : ℝ) * Real.exp (-T / 2) := by
        calc Real.exp (-T) ≤ 1 * Real.exp (-T / 2) := by linarith only [hexp_le]
          _ ≤ (k : ℝ) * Real.exp (-T / 2) := mul_le_mul_of_nonneg_right hk_ge1 (Real.exp_pos _).le
      have h2 := mul_le_mul_of_nonneg_left h1 hbase_nn
      dsimp only [U]; linarith only [h2]
    calc
      ‖∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, _‖
          ≤ L ^ (2 * C_β) * (256 * U + 4096 * U + 8192 * U + 8192 * U + 4096 * U) := by
            refine hnorm_sum.trans (mul_le_mul_of_nonneg_left ?_ hL2β_nn)
            linarith only [hB1', hB2', hB3, hB4, hB5']
      _ ≤ L ^ (2 * C_β) * (30000 * U) :=
            mul_le_mul_of_nonneg_left (by linarith only [hU_nn]) hL2β_nn
      _ = 30000 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
            dsimp only [U]
            calc L ^ (2 * C_β) * (30000 * ((k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
                    (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2)))
                = 30000 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (L ^ (2 * C_β) * L ^ (3 * A₀)) *
                    (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by ring
              _ = _ := by rw [hL2β3A]
  -- Assemble Part 2
  have hpart2 : S_Y_abs_prim ≤
      4352 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
        (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
    have hcongr_1 : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ 1 ∣ r * s then (1 : ℝ) else 0)) ≤
        16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
      intro a ha b hb
      have hc1 := hcongr_le a ha b hb 1 le_rfl
      simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, mul_one, Real.sqrt_one,
        div_one] at hc1
      exact hc1
    have hbound := excision_abs_part (H := H) (M := M) (N₀ := N₀) (Y := Y) (L := L) (C_β := C_β)
      (A₀ := A₀) (V_arc := V_arc) hψ1 hψ01 hM_meas hM_sub hV_arc_nn hM_vol rfl
      (by omega : 1 ≤ H) hY1 hLpos hL3A₀_ge1 hlog4H_sq_le4
      A_Y I_M I_N hAY_card (fun a ha => (hAY_props a ha).1) hmn_le_4H
      wt hwt_bd N_q hNq_sq_le hindQ_sum hcongr_1
      isPrim (fun _ _ _ _ _ _ h => h.1)
    refine le_trans (le_of_eq ?_) hbound
    dsimp only [S_Y_abs_prim]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : isPrim a b m r n s
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]
  exact ⟨hpart1, hpart2⟩

end KcThm16.MinRed
