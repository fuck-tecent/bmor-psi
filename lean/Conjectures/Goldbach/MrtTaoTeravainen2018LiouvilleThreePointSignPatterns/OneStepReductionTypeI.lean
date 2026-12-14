import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionLattice

/-!
# Shifted Type I Major-Arc Extraction for Locally Quadratic Bohr Phases (Leng Prop 5.1)

Pure Mathlib module proving:
- `shifted_typeI_ap_locQuad_major_arc`: shifted and `2*ρ`-supported version of Leng Prop 5.1,
- `typeI_divisible_diag_bound`: yields `∃ q ≤ Q_I, torusDist (q * quadBracket φ x x) ≤ C_I * ‖x‖^2`
  for every `x ∈ BohrSet S' ρ` with `(d : ℤ) ∣ signedVal P x`.
-/

namespace MrtTt2018

open Finset

noncomputable section

set_option maxHeartbeats 600000 in
/-- Shifted and `2*ρ`-supported Type I AP major-arc extraction (Leng Prop 5.1):
if `ψ` vanishes outside `h + BohrSet S (2 * ρ)` with `fourierL1 P ψ ≤ M₁` and correlates
with `eR (φ (· - h))` along `c₀ + d * m` (`m ∈ [1, L]`), then for any step `q_step` and
length `H` with `d * q_step ∈ BohrSet S (14 * ρ / H)` and `M₁ * q_step * H ≤ (δ / 2) * L`,
`quadBracket φ (d * q_step) (d * q_step)` satisfies a quadratic major-arc relation. -/
theorem shifted_typeI_ap_locQuad_major_arc {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ) (h c₀ : ZMod P)
    (ψ : ZMod P → ℂ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hψ_supp : ∀ x, x - h ∉ BohrSet S (2 * ρ) → ψ x = 0)
    (hψ_L1 : fourierL1 P ψ ≤ M₁)
    {d L H q_step : ℕ} (hL : 1 ≤ L) (hH : 1 ≤ H) (hq_step : 1 ≤ q_step)
    (hstep_bohr : ((q_step : ZMod P) * (d : ZMod P)) ∈ BohrSet S (14 * ρ / (H : ℝ)))
    {δ : ℝ} (hδ : 0 < δ)
    (hshort : M₁ * ((q_step * H : ℕ) : ℝ) ≤ (δ / 2) * (L : ℝ))
    (hsum : δ * (L : ℝ) ≤
      ‖∑ m ∈ Icc 1 L, ψ (c₀ + ((d * m : ℕ) : ZMod P)) *
        eR (φ (c₀ + ((d * m : ℕ) : ZMod P) - h))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1280 * (2 * M₁ / δ) ^ 4 ∧
      torusDist ((q : ℝ) *
        quadBracket φ ((d * q_step : ℕ) : ZMod P) ((d * q_step : ℕ) : ZMod P)) ≤
        2560 * (2 * M₁ / δ) ^ 4 / (H : ℝ) ^ 2 := by
  set B : ℕ := q_step * H
  have hB_pos : 1 ≤ B := by dsimp [B]; nlinarith
  set Q : ℕ := L / B
  have hQB_le : Q * B ≤ L := Nat.div_mul_le_self L B
  have hrem_lt : L - Q * B < B := by
    have hdm := Nat.div_add_mod L B
    have hlt := Nat.mod_lt L (by omega : 0 < B)
    dsimp only [Q]; rw [mul_comm] at hdm; omega
  have hδ_le_M₁ : δ ≤ M₁ := by
    have htriv : ‖∑ m ∈ Icc 1 L, ψ (c₀ + ((d * m : ℕ) : ZMod P)) *
        eR (φ (c₀ + ((d * m : ℕ) : ZMod P) - h))‖ ≤ M₁ * (L : ℝ) := by
      calc _ ≤ ∑ m ∈ Icc 1 L, ‖ψ (c₀ + ((d * m : ℕ) : ZMod P)) *
              eR (φ (c₀ + ((d * m : ℕ) : ZMod P) - h))‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Icc 1 L, M₁ := Finset.sum_le_sum fun m _ => by
            rw [norm_mul, norm_eR, mul_one]; exact (norm_le_fourierL1 P ψ _).trans hψ_L1
        _ = M₁ * (L : ℝ) := by simp [mul_comm]
    have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    nlinarith
  have hQ_pos : 1 ≤ Q := by
    by_contra hQ0; push Not at hQ0
    have hLlt : L < B := (Nat.div_eq_zero_iff.mp (Nat.lt_one_iff.mp hQ0)).resolve_left (by omega)
    have hBL : (B : ℝ) ≤ (L : ℝ) / 2 := by nlinarith
    have hLltR : (L : ℝ) < (B : ℝ) := by exact_mod_cast hLlt
    linarith [Nat.cast_nonneg (α := ℝ) L]
  let f : ℕ → ℂ := fun m =>
    ψ (c₀ + ((d * m : ℕ) : ZMod P)) * eR (φ (c₀ + ((d * m : ℕ) : ZMod P) - h))
  have hsplit : ∑ m ∈ Icc 1 L, f m =
      (∑ m ∈ Icc 1 (Q * B), f m) + (∑ m ∈ Icc (Q * B + 1) L, f m) := by
    rw [← Finset.sum_union]
    · congr 1; ext m; simp only [mem_Icc, Finset.mem_union]; omega
    · exact Finset.disjoint_left.mpr fun m h1 h2 => by
        have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega
  have htail : ‖∑ m ∈ Icc (Q * B + 1) L, f m‖ ≤ M₁ * (B : ℝ) := by
    calc _ ≤ ∑ m ∈ Icc (Q * B + 1) L, ‖f m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc (Q * B + 1) L, M₁ := Finset.sum_le_sum fun m _ => by
          dsimp [f]; rw [norm_mul, norm_eR, mul_one]; exact (norm_le_fourierL1 P ψ _).trans hψ_L1
      _ = ((Icc (Q * B + 1) L).card : ℝ) * M₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B : ℝ) * M₁ := mul_le_mul_of_nonneg_right
          (by rw [Nat.card_Icc]; exact_mod_cast (by omega : L + 1 - (Q * B + 1) ≤ B)) hM₁.le
      _ = M₁ * (B : ℝ) := mul_comm _ _
  have hmain_lb : (δ / 2) * (L : ℝ) ≤ ‖∑ m ∈ Icc 1 (Q * B), f m‖ := by
    have htri := norm_add_le (∑ m ∈ Icc 1 (Q * B), f m) (∑ m ∈ Icc (Q * B + 1) L, f m)
    rw [← hsplit] at htri; linarith
  set Pidx := Finset.range Q ×ˢ Icc 1 q_step
  let progSum : ℕ × ℕ → ℂ := fun p => ∑ j ∈ Icc 0 (H - 1), f ((p.1 * H + j) * q_step + p.2)
  have hpart : ∑ m ∈ Icc 1 (Q * B), f m = ∑ p ∈ Pidx, progSum p := by
    dsimp only [progSum]; rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun m => (((m - 1) / q_step / H, (m - 1) % q_step + 1), (m - 1) / q_step % H))
      (fun m hm => by
        have hmI := mem_Icc.mp hm
        have hm_lt : m - 1 < (Q * H) * q_step := by
          have hQB_eq : Q * B = (Q * H) * q_step := by dsimp [B]; ring
          omega
        have hlt1 : (m - 1) / q_step < Q * H := (Nat.div_lt_iff_lt_mul (by omega)).mpr hm_lt
        have hltQ : (m - 1) / q_step / H < Q := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt1
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hltQ,
           mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.mod_lt (m - 1) (by omega))⟩⟩,
          mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))⟩⟩)
      (fun m₁ hm₁ m₂ hm₂ hEq => by
        have h1 := mem_Icc.mp hm₁; have h2 := mem_Icc.mp hm₂
        simp only [Prod.mk.injEq] at hEq
        have hd : (m₁ - 1) / q_step = (m₂ - 1) / q_step := by
          have e1 := Nat.div_add_mod ((m₁ - 1) / q_step) H
          have e2 := Nat.div_add_mod ((m₂ - 1) / q_step) H
          rw [hEq.1.1, hEq.2] at e1; omega
        have hr : (m₁ - 1) % q_step = (m₂ - 1) % q_step := by omega
        have e1 := Nat.div_add_mod (m₁ - 1) q_step; have e2 := Nat.div_add_mod (m₂ - 1) q_step
        rw [hd, hr] at e1; omega)
      (fun t ht => by
        rcases Finset.mem_product.mp ht with ⟨hp, hj⟩
        rcases Finset.mem_product.mp hp with ⟨hb, hr⟩
        have hb' := Finset.mem_range.mp hb; have hr' := mem_Icc.mp hr; have hj' := mem_Icc.mp hj
        set m := (t.1.1 * H + t.2) * q_step + t.1.2
        have hm_sub : m - 1 = (t.1.1 * H + t.2) * q_step + (t.1.2 - 1) := by omega
        have hm_le : m ≤ Q * B := by
          have h1 : t.1.1 * H + t.2 + 1 ≤ (t.1.1 + 1) * H := by
            have : t.2 + 1 ≤ H := by omega
            rw [Nat.add_mul, one_mul]; omega
          have h2 : (t.1.1 + 1) * H ≤ Q * H := Nat.mul_le_mul_right H (Nat.succ_le_of_lt hb')
          have h3 : (t.1.1 * H + t.2) * q_step + t.1.2 ≤ (t.1.1 * H + t.2 + 1) * q_step := by nlinarith
          have h4 : (t.1.1 * H + t.2 + 1) * q_step ≤ (Q * H) * q_step :=
            Nat.mul_le_mul_right q_step (h1.trans h2)
          have hQB_eq : Q * B = (Q * H) * q_step := by dsimp [B]; ring
          omega
        refine ⟨m, mem_Icc.mpr ⟨by omega, hm_le⟩, ?_⟩
        have hdiv1 : (m - 1) / q_step = t.1.1 * H + t.2 := by
          rw [hm_sub, mul_comm (t.1.1 * H + t.2) q_step, Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (by omega), add_zero]
        have hmod1 : (m - 1) % q_step = t.1.2 - 1 := by
          rw [hm_sub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdiv2 : (t.1.1 * H + t.2) / H = t.1.1 := by
          rw [mul_comm t.1.1 H, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hmod2 : (t.1.1 * H + t.2) % H = t.2 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · dsimp only; rw [hdiv1, hdiv2]
        · dsimp only; rw [hmod1]; omega
        · dsimp only; rw [hdiv1, hmod2])
      (fun m hm => by
        have hmI := mem_Icc.mp hm
        have h1 : ((m - 1) / q_step / H * H + (m - 1) / q_step % H) = (m - 1) / q_step := by
          rw [mul_comm]; exact Nat.div_add_mod _ H
        have h2 : (m - 1) / q_step * q_step + ((m - 1) % q_step + 1) = m := by
          have := Nat.div_add_mod (m - 1) q_step; rw [mul_comm] at this; omega
        rw [h1, h2])
  have hPidx_card : (Pidx.card : ℝ) = (Q : ℝ) * (q_step : ℝ) := by simp [Pidx, Nat.cast_mul]
  have hPidx_pos : (0 : ℝ) < (Pidx.card : ℝ) := by rw [hPidx_card]; positivity
  have hQBH : (Q : ℝ) * (q_step : ℝ) * (H : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (show Q * q_step * H ≤ L by dsimp [B] at hQB_le; linarith)
  have hex_p : ∃ p ∈ Pidx, (δ / 2) * (H : ℝ) ≤ ‖progSum p‖ := by
    by_contra hno; push Not at hno
    have hlt : ‖∑ p ∈ Pidx, progSum p‖ < (δ / 2) * (L : ℝ) := by
      have hne : Pidx.Nonempty := Finset.card_pos.mp (by exact_mod_cast hPidx_pos)
      calc ‖∑ p ∈ Pidx, progSum p‖ ≤ ∑ p ∈ Pidx, ‖progSum p‖ := norm_sum_le _ _
        _ < ∑ _p ∈ Pidx, ((δ / 2) * (H : ℝ)) := Finset.sum_lt_sum_of_nonempty hne hno
        _ = (Pidx.card : ℝ) * ((δ / 2) * (H : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (δ / 2) * ((Q : ℝ) * (q_step : ℝ) * (H : ℝ)) := by rw [hPidx_card]; ring
        _ ≤ (δ / 2) * (L : ℝ) := mul_le_mul_of_nonneg_left hQBH (by positivity)
    rw [hpart] at hmain_lb; linarith
  obtain ⟨p, _, hp_lb⟩ := hex_p
  set x₀ : ZMod P := c₀ + ((d * (p.1 * H * q_step + p.2) : ℕ) : ZMod P)
  set x₀' : ZMod P := x₀ - h
  set step : ZMod P := ((d * q_step : ℕ) : ZMod P)
  have hstep_r : step ∈ BohrSet S (14 * ρ / (H : ℝ)) := by
    have heq : step = (q_step : ZMod P) * (d : ZMod P) := by dsimp [step]; push_cast; ring
    rwa [heq]
  have hHR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hex_j₀ : ∃ j₀ ∈ Icc 0 (H - 1), x₀' + (j₀ : ZMod P) * step ∈ BohrSet S (2 * ρ) := by
    by_contra hno; push Not at hno
    have h0 : progSum p = 0 := Finset.sum_eq_zero fun j hj => by
      dsimp only [f]
      have hcast : c₀ + ((d * ((p.1 * H + j) * q_step + p.2) : ℕ) : ZMod P) - h =
          x₀' + (j : ZMod P) * step := by dsimp [x₀', x₀, step]; push_cast; ring
      rw [hψ_supp _ (by rw [hcast]; exact hno j hj), zero_mul]
    rw [h0, norm_zero] at hp_lb
    linarith [mul_pos (half_pos hδ) hHR]
  obtain ⟨j₀, hj₀_mem, hj₀_bohr⟩ := hex_j₀
  have hstay16 : ∀ j : ℕ, j ≤ H - 1 → x₀' + (j : ZMod P) * step ∈ BohrSet S (16 * ρ) := by
    intro j hj
    have hdiff : x₀' + (j : ZMod P) * step =
        (x₀' + (j₀ : ZMod P) * step) + (((j : ℤ) - (j₀ : ℤ) : ℤ) : ZMod P) * step := by
      push_cast; ring
    have habs : ((|(j : ℤ) - (j₀ : ℤ)| : ℤ) : ℝ) ≤ (H : ℝ) := by
      have h1 := mem_Icc.mp hj₀_mem
      exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |(j : ℤ) - (j₀ : ℤ)| ≤ (H : ℤ))
    have hmul := int_mul_mem_bohrSet (by positivity : 0 ≤ 14 * ρ / (H : ℝ)) hstep_r ((j : ℤ) - (j₀ : ℤ))
    have hmul' : (((j : ℤ) - (j₀ : ℤ) : ℤ) : ZMod P) * step ∈ BohrSet S (14 * ρ) :=
      bohrSet_mono S (by
        calc ((|(j : ℤ) - (j₀ : ℤ)| : ℤ) : ℝ) * (14 * ρ / (H : ℝ))
            ≤ (H : ℝ) * (14 * ρ / (H : ℝ)) := mul_le_mul_of_nonneg_right habs (by positivity)
          _ = 14 * ρ := by field_simp [hHR.ne']) hmul
    rw [hdiff]
    have ha := add_mem_bohrSet hj₀_bohr hmul'
    rwa [show 2 * ρ + 14 * ρ = 16 * ρ by ring] at ha
  have hx₀'16 : x₀' ∈ BohrSet S (16 * ρ) := by simpa using hstay16 0 (Nat.zero_le _)
  have hstep16 : step ∈ BohrSet S (16 * ρ) :=
    bohrSet_mono S (by
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      rw [div_le_iff₀ hHR]; nlinarith) hstep_r
  have hstay64 : ∀ j : ℕ, j ≤ H - 1 → x₀' + (j : ZMod P) * step ∈ BohrSet S (64 * ρ) :=
    fun j hj => bohrSet_mono S (by linarith) (hstay16 j hj)
  have hprog_eq : progSum p = eR (φ x₀') *
      ∑ j ∈ Icc 0 (H - 1), ψ (x₀ + step * (j : ZMod P)) *
        eR ((quadBracket φ step step / 2) * (j : ℝ) ^ 2 +
            (φ (x₀' + step) - φ x₀' - quadBracket φ step step / 2) * (j : ℝ)) := by
    dsimp only [progSum, f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hc1 : c₀ + ((d * ((p.1 * H + j) * q_step + p.2) : ℕ) : ZMod P) = x₀ + step * (j : ZMod P) := by
      dsimp [x₀, step]; push_cast; ring
    have hc2 : c₀ + ((d * ((p.1 * H + j) * q_step + p.2) : ℕ) : ZMod P) - h =
        x₀' + (j : ZMod P) * step := by dsimp [x₀', x₀, step]; push_cast; ring
    rw [hc2, hc1, eR_locQuad_ap hρ hφ hx₀'16 hstep16 hstay64 j (mem_Icc.mp hj).2, eR_add]
    ring
  rw [hprog_eq, norm_mul, norm_eR, one_mul] at hp_lb
  have hcardH : ((Icc 0 (H - 1)).card : ℝ) = (H : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : H - 1 + 1 - 0 = H)
  rw [← hcardH] at hp_lb
  obtain ⟨q, hq1, hq_le, htd_le⟩ :=
    weyl_quad_fourierL1_ap_major_arc ψ hM₁ hψ_L1 x₀ step (Nat.zero_le _) (half_pos hδ) hp_lb
  rw [hcardH] at htd_le
  have h2M : 1280 * M₁ ^ 4 / (δ / 2) ^ 4 = 1280 * (2 * M₁ / δ) ^ 4 := by field_simp [hδ.ne']
  have h2M2 : 1280 * M₁ ^ 4 / ((δ / 2) ^ 4 * (H : ℝ) ^ 2) =
      1280 * (2 * M₁ / δ) ^ 4 / (H : ℝ) ^ 2 := by field_simp [hδ.ne', hHR.ne']
  rw [h2M] at hq_le; rw [h2M2] at htd_le
  refine ⟨q, hq1, hq_le, ?_⟩
  have hdouble : torusDist ((q : ℝ) * quadBracket φ step step) ≤
      2 * torusDist ((q : ℝ) * (quadBracket φ step step / 2)) := by
    have heq : (q : ℝ) * quadBracket φ step step =
        ((2 : ℕ) : ℝ) * ((q : ℝ) * (quadBracket φ step step / 2)) := by push_cast; ring
    rw [heq]; exact_mod_cast torusDist_nat_mul_le 2 ((q : ℝ) * (quadBracket φ step step / 2))
  calc torusDist ((q : ℝ) * quadBracket φ step step)
      ≤ 2 * torusDist ((q : ℝ) * (quadBracket φ step step / 2)) := hdouble
    _ ≤ 2 * (1280 * (2 * M₁ / δ) ^ 4 / (H : ℝ) ^ 2) := by linarith
    _ = 2560 * (2 * M₁ / δ) ^ 4 / (H : ℝ) ^ 2 := by ring

/-- Pointwise diagonal bound for all `d`-divisible elements of `BohrSet S' ρ` from a single
large Type I progression sum `c₀ + d * m` (`m ∈ [1, L]`, `d * L ≤ P`). -/
theorem typeI_divisible_diag_bound {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ) (h c₀ : ZMod P)
    (ψ : ZMod P → ℂ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hψ_supp : ∀ x, x - h ∉ BohrSet S (2 * ρ) → ψ x = 0)
    (hψ_L1 : fourierL1 P ψ ≤ M₁)
    {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hdLP : d * L ≤ P)
    {δ : ℝ} (hδ : 0 < δ)
    (hsum : δ * (L : ℝ) ≤
      ‖∑ m ∈ Icc 1 L, ψ (c₀ + ((d * m : ℕ) : ZMod P)) *
        eR (φ (c₀ + ((d * m : ℕ) : ZMod P) - h))‖) :
    let S' := insert (1 : ZMod P) S
    let c_I := min (δ / (2 * M₁)) (14 * ρ)
    ∀ x ∈ BohrSet S' ρ, (d : ℤ) ∣ signedVal P x →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1280 * (2 * M₁ / δ) ^ 4 ∧
        torusDist ((q : ℝ) * quadBracket φ x x) ≤
          (10240 * (2 * M₁ / δ) ^ 4 * ((P : ℝ) / (c_I * (d : ℝ) * (L : ℝ))) ^ 2) *
            (bohrNorm S' x) ^ 2 := by
  intro S' c_I x hx hdvd
  have h1S : (1 : ZMod P) ∈ S' := Finset.mem_insert_self 1 S
  have hsub_S : ∀ t : ℝ, BohrSet S' t ⊆ BohrSet S t := fun t y hy =>
    mem_bohrSet.mpr fun ξ hξ => mem_bohrSet.mp hy ξ (Finset.mem_insert_of_mem hξ)
  have hcI_pos : 0 < c_I := lt_min (by positivity) (by positivity)
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hδ_le_M₁ : δ ≤ M₁ := by
    have htriv : ‖∑ m ∈ Icc 1 L, ψ (c₀ + ((d * m : ℕ) : ZMod P)) *
        eR (φ (c₀ + ((d * m : ℕ) : ZMod P) - h))‖ ≤ M₁ * (L : ℝ) := by
      calc _ ≤ ∑ m ∈ Icc 1 L, ‖ψ (c₀ + ((d * m : ℕ) : ZMod P)) *
              eR (φ (c₀ + ((d * m : ℕ) : ZMod P) - h))‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Icc 1 L, M₁ := Finset.sum_le_sum fun m _ => by
            rw [norm_mul, norm_eR, mul_one]; exact (norm_le_fourierL1 P ψ _).trans hψ_L1
        _ = M₁ * (L : ℝ) := by simp [mul_comm]
    nlinarith
  have h2Mδ : (2 : ℝ) ≤ 2 * M₁ / δ := by rw [le_div_iff₀ hδ]; linarith
  have h2Mδ4 : (1 : ℝ) ≤ (2 * M₁ / δ) ^ 4 := one_le_pow₀ (by linarith)
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨1, le_rfl, by rw [Nat.cast_one]; nlinarith, by simp [quadBracket_zero_left, torusDist_zero, bohrNorm_zero]⟩
  · have hnx_pos : 0 < bohrNorm S' x :=
      lt_of_lt_of_le (div_pos zero_lt_one hPpos) (bohrNorm_pos_of_ne_zero h1S hx0)
    obtain ⟨a, ha_eq⟩ := hdvd
    have ha_ne0 : a ≠ 0 := fun h0 => hx0 (by
      rw [← signedVal_cast_zmod P x, ha_eq, h0, mul_zero, Int.cast_zero])
    set q_step : ℕ := a.natAbs
    have hqs1 : 1 ≤ q_step := Int.natAbs_pos.mpr ha_ne0
    have hdqs_eq : ((d * q_step : ℕ) : ℝ) = |(signedVal P x : ℝ)| := by
      have h1 : d * q_step = (signedVal P x).natAbs := by
        rw [ha_eq, Int.natAbs_mul, Int.natAbs_natCast]
      rw [h1, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    have hdqs_zmod : ((d * q_step : ℕ) : ZMod P) = x ∨ ((d * q_step : ℕ) : ZMod P) = -x := by
      rcases Int.natAbs_eq a with h1 | h1
      · left; rw [← signedVal_cast_zmod P x, ha_eq]; dsimp only [q_step]
        have haZ : (a : ZMod P) = (a.natAbs : ZMod P) := by
          have := congrArg (fun z : ℤ => (z : ZMod P)) h1; simpa using this
        push_cast; rw [haZ]
      · right; rw [← signedVal_cast_zmod P x, ha_eq]; dsimp only [q_step]
        have haZ : (a : ZMod P) = -(a.natAbs : ZMod P) := by
          have := congrArg (fun z : ℤ => (z : ZMod P)) h1; simpa using this
        push_cast; rw [haZ]; ring
    have hstep_bn : bohrNorm S' ((d * q_step : ℕ) : ZMod P) = bohrNorm S' x := by
      rcases hdqs_zmod with h1 | h1
      · rw [h1]
      · rw [h1, bohrNorm_neg]
    set ratio : ℝ := c_I * (d : ℝ) * (L : ℝ) / ((P : ℝ) * bohrNorm S' x)
    set H : ℕ := ⌊ratio⌋₊
    by_cases hH0 : H = 0
    · have hlt1 : ratio < 1 := by
        have hlt := Nat.lt_floor_add_one ratio
        rw [show ⌊ratio⌋₊ = 0 from hH0, Nat.cast_zero, zero_add] at hlt; exact hlt
      have hge1 : 1 ≤ ((P : ℝ) / (c_I * (d : ℝ) * (L : ℝ))) * bohrNorm S' x := by
        have h1 := (div_lt_one (by positivity)).mp hlt1
        have h2 : c_I * (d : ℝ) * (L : ℝ) ≤ (P : ℝ) * bohrNorm S' x := h1.le
        rw [← mul_div_right_comm, one_le_div (by positivity)]; exact h2
      have hsq1 : 1 ≤ ((P : ℝ) / (c_I * (d : ℝ) * (L : ℝ))) ^ 2 * (bohrNorm S' x) ^ 2 := by
        rw [← mul_pow]; exact one_le_pow₀ hge1
      refine ⟨1, le_rfl, by rw [Nat.cast_one]; nlinarith, ?_⟩
      calc torusDist ((1 : ℕ) * quadBracket φ x x) ≤ 1 / 2 := torusDist_le_half _
        _ ≤ 10240 * (2 * M₁ / δ) ^ 4 * 1 := by nlinarith
        _ ≤ 10240 * (2 * M₁ / δ) ^ 4 *
              (((P : ℝ) / (c_I * (d : ℝ) * (L : ℝ))) ^ 2 * (bohrNorm S' x) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq1 (by positivity)
        _ = _ := by ring
    · have hH1 : 1 ≤ H := Nat.pos_of_ne_zero hH0
      have hHR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
      have hH_le : (H : ℝ) ≤ ratio := Nat.floor_le (by positivity)
      have hH_ge : ratio / 2 ≤ (H : ℝ) := by
        have hlt := Nat.lt_floor_add_one ratio
        have hH1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
        linarith
      have hstep_bohr : ((q_step : ZMod P) * (d : ZMod P)) ∈ BohrSet S (14 * ρ / (H : ℝ)) := by
        have hrew : (q_step : ZMod P) * (d : ZMod P) = ((d * q_step : ℕ) : ZMod P) := by push_cast; ring
        rw [hrew]
        refine hsub_S _ ((bohrNorm_le_iff_mem_bohrSet S' (by positivity) _).mp ?_)
        rw [hstep_bn, le_div_iff₀ hHR]
        have hdLP_R : (d : ℝ) * (L : ℝ) ≤ (P : ℝ) := by exact_mod_cast hdLP
        have hcI_14 : c_I ≤ 14 * ρ := min_le_right _ _
        calc bohrNorm S' x * (H : ℝ) ≤ bohrNorm S' x * ratio := mul_le_mul_of_nonneg_left hH_le hnx_pos.le
          _ = c_I * ((d : ℝ) * (L : ℝ) / (P : ℝ)) := by dsimp only [ratio]; field_simp [hPpos.ne', hnx_pos.ne']
          _ ≤ (14 * ρ) * 1 := mul_le_mul hcI_14 ((div_le_one hPpos).mpr hdLP_R) (by positivity) (by positivity)
          _ = 14 * ρ := mul_one _
      have hshort : M₁ * ((q_step * H : ℕ) : ℝ) ≤ (δ / 2) * (L : ℝ) := by
        have hcI_δ : c_I ≤ δ / (2 * M₁) := min_le_left _ _
        have hqs_le : (q_step : ℝ) ≤ (P : ℝ) * bohrNorm S' x / (d : ℝ) := by
          rw [le_div_iff₀ hdpos, mul_comm]
          have h1 : (d : ℝ) * (q_step : ℝ) = ((d * q_step : ℕ) : ℝ) := by push_cast; ring
          rw [h1, hdqs_eq]; exact abs_signedVal_le_mul_bohrNorm h1S x
        push_cast
        calc M₁ * ((q_step : ℝ) * (H : ℝ))
            ≤ M₁ * (((P : ℝ) * bohrNorm S' x / (d : ℝ)) * ratio) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hqs_le hH_le hHR.le (by positivity)) hM₁.le
          _ = M₁ * c_I * (L : ℝ) := by dsimp only [ratio]; field_simp [hdpos.ne', hPpos.ne', hnx_pos.ne']
          _ ≤ M₁ * (δ / (2 * M₁)) * (L : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcI_δ hM₁.le) hLpos.le
          _ = (δ / 2) * (L : ℝ) := by field_simp [hM₁.ne']
      obtain ⟨q, hq1, hq_le, htd⟩ := shifted_typeI_ap_locQuad_major_arc S hρ hφ h c₀ ψ hM₁
        hψ_supp hψ_L1 hL hH1 hqs1 hstep_bohr hδ hshort hsum
      have htd_eq : torusDist ((q : ℝ) * quadBracket φ ((d * q_step : ℕ) : ZMod P) ((d * q_step : ℕ) : ZMod P)) =
          torusDist ((q : ℝ) * quadBracket φ x x) := by
        rcases hdqs_zmod with h1 | h1
        · rw [h1]
        · rw [h1]
          have hx20 : x ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) (hsub_S _ hx)
          have heR : eR (quadBracket φ (-x) (-x)) = eR (quadBracket φ x x) := by
            rw [eR_quadBracket_neg_left hρ hφ hx20 (neg_mem_bohrSet hx20), eR_neg,
              quadBracket_comm, eR_quadBracket_neg_left hρ hφ hx20 hx20, eR_neg, inv_inv]
          have h1' : eR (quadBracket φ (-x) (-x) - quadBracket φ x x) = 1 := by
            rw [sub_eq_add_neg, eR_add, eR_neg, heR, mul_inv_cancel₀ (by unfold eR; exact Complex.exp_ne_zero _)]
          obtain ⟨k, hk⟩ := (eR_eq_one_iff _).mp h1'
          rw [show (q : ℝ) * quadBracket φ (-x) (-x) = (q : ℝ) * quadBracket φ x x + (((q : ℤ) * k : ℤ) : ℝ) by
            push_cast; linear_combination (q : ℝ) * hk, torusDist_add_int]
      rw [htd_eq] at htd
      refine ⟨q, hq1, hq_le, htd.trans ?_⟩
      have hHsq : (ratio / 2) ^ 2 ≤ (H : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hH_ge 2
      calc 2560 * (2 * M₁ / δ) ^ 4 / (H : ℝ) ^ 2
          ≤ 2560 * (2 * M₁ / δ) ^ 4 / (ratio / 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hHsq
        _ = (10240 * (2 * M₁ / δ) ^ 4 * ((P : ℝ) / (c_I * (d : ℝ) * (L : ℝ))) ^ 2) *
              (bohrNorm S' x) ^ 2 := by
            dsimp only [ratio]; field_simp [hcI_pos.ne', hdpos.ne', hLpos.ne', hPpos.ne', hnx_pos.ne']; ring

end

end MrtTt2018
