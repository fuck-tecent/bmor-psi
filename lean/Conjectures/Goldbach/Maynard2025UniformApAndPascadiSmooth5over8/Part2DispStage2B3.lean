import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage2B2
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.SparseBilinearCore

/-!
`Part2DispStage2B`: Second half of Stage-2B dispersion: reduces `stage2Off2Main` via exact
`(g_vv, s_m, j_M, s_n, j_N)` dyadic decomposition and 2D Mellin–Fourier separation (`mellinSepS128`
+ `dispPhiExpS` + `kuzPhiLog`) into `BilateralLocal.geom` Kuznetsov bilinear forms (`stage2GeomBlock`),
exporting `norm_stage2Off2Main_le_of_geom_bound`.
-/

noncomputable section

namespace MaynardPascadi.Part2DispStage2B

open Finset Filter MeasureTheory Set ArithmeticFunction
open scoped BigOperators FourierTransform SchwartzMap Real Classical
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open PascadiTwf.Bilinear
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Factor
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage1C
open MaynardPascadi.Part2Stage2Smooth
open MaynardPascadi.Part2DispStage2A

/-! ### 1. Generic Finset-sum integrability helper, Kloosterman sign swap, and `stage2Pairs` -/

private theorem integrable_finsetSum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

theorem kloostermanSumSafe_sign_left {q : ℕ} {s_m a b : ℤ} (hs_m : s_m = 1 ∨ s_m = -1) :
    kloostermanSumSafe q (s_m * a) b = kloostermanSumSafe q a (s_m * b) := by
  rcases hs_m with rfl | rfl
  · simp only [one_mul]
  · unfold kloostermanSumSafe
    by_cases hq : q ≠ 0
    · rw [dite_eq_left hq, dite_eq_left hq]
      let : NeZero q := ⟨hq⟩
      unfold kloostermanSum
      let negU : (ZMod q)ˣ → (ZMod q)ˣ := fun u => (-1 : (ZMod q)ˣ) * u
      refine Finset.sum_bij (fun u _ => negU u) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro u₁ _ u₂ _ hEq
        have := congrArg (fun u => (-1 : (ZMod q)ˣ) * u) hEq
        simpa [negU, ← mul_assoc] using this
      · intro u _
        exact ⟨negU u, Finset.mem_univ _, by simp [negU]⟩
      · intro u _
        congr 1
        have h1 : (negU u : ZMod q) = -(u : ZMod q) := by simp [negU]
        have h2 : (↑(negU u)⁻¹ : ZMod q) = -(↑u⁻¹ : ZMod q) := by
          have hinv : (negU u)⁻¹ = (-1 : (ZMod q)ˣ) * u⁻¹ := by
            dsimp only [negU]; rw [mul_inv, inv_neg, inv_one, mul_comm]
          rw [hinv]; simp
        rw [h1, h2]; push_cast; ring
    · rw [dite_eq_right hq, dite_eq_right hq]

/-- Stage-2B pair set `Pairs(g_vv)`: coprime pairs `(p.1, p.2)` with `g_vv * p.1, g_vv * p.2 ∈ V₁set`. -/
def stage2Pairs (V₁set : Finset ℕ) (V_eff : ℝ) (g_vv : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 ⌊2 * V_eff⌋₊) ×ˢ (Finset.Icc 1 ⌊2 * V_eff⌋₊)).filter fun p =>
    p.1.Coprime p.2 ∧ g_vv * p.1 ∈ V₁set ∧ g_vv * p.2 ∈ V₁set

theorem stage2Pairs_swap_mem {V₁set : Finset ℕ} {V_eff : ℝ} {g_vv : ℕ} {p : ℕ × ℕ} :
    p.swap ∈ stage2Pairs V₁set V_eff g_vv ↔ p ∈ stage2Pairs V₁set V_eff g_vv := by
  unfold stage2Pairs
  simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun ⟨⟨h1, h2⟩, hc, ha, hb⟩ => ⟨⟨h2, h1⟩, hc.symm, hb, ha⟩,
         fun ⟨⟨h1, h2⟩, hc, ha, hb⟩ => ⟨⟨h2, h1⟩, hc.symm, hb, ha⟩⟩

theorem stage2Pairs_props {V₁set : Finset ℕ} {V_eff : ℝ} {g_vv : ℕ}
    (hg_vv : 1 ≤ g_vv) (_hV : 1 ≤ V_eff)
    (hV₁ : ∀ v ∈ V₁set, V_eff ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V_eff) :
    let U₀ : ℕ := max 1 ⌊V_eff / (g_vv : ℝ)⌋₊
    let V_g : ℝ := V_eff / (g_vv : ℝ)
    ∀ p ∈ stage2Pairs V₁set V_eff g_vv,
      U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
      V_g ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * V_g ∧ V_g ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * V_g := by
  intro U₀ V_g p hp
  have hf := Finset.mem_filter.mp hp
  have hmem := Finset.mem_product.mp hf.1
  have hp1_pos : 1 ≤ p.1 := (Finset.mem_Icc.mp hmem.1).1
  have hp2_pos : 1 ≤ p.2 := (Finset.mem_Icc.mp hmem.2).1
  have hv1 := hV₁ _ hf.2.2.1
  have hv2 := hV₁ _ hf.2.2.2
  have hg_pos : (0 : ℝ) < (g_vv : ℝ) := Nat.cast_pos.mpr hg_vv
  have h1_lo : V_g ≤ (p.1 : ℝ) := by
    dsimp only [V_g]; rw [div_le_iff₀ hg_pos]; have := hv1.1; push_cast at this; linarith
  have h1_hi : (p.1 : ℝ) ≤ 2 * V_g := by
    dsimp only [V_g]; rw [mul_div_assoc', le_div_iff₀ hg_pos]; have := hv1.2; push_cast at this; linarith
  have h2_lo : V_g ≤ (p.2 : ℝ) := by
    dsimp only [V_g]; rw [div_le_iff₀ hg_pos]; have := hv2.1; push_cast at this; linarith
  have h2_hi : (p.2 : ℝ) ≤ 2 * V_g := by
    dsimp only [V_g]; rw [mul_div_assoc', le_div_iff₀ hg_pos]; have := hv2.2; push_cast at this; linarith
  have hU₀_bounds : ∀ x : ℕ, 1 ≤ x → V_g ≤ (x : ℝ) → (x : ℝ) ≤ 2 * V_g → U₀ ≤ x ∧ x ≤ 4 * U₀ := by
    intro x hx1 hxlo hxhi
    constructor
    · dsimp only [U₀]
      exact max_le hx1 (Nat.floor_le_of_le hxlo)
    · have hVg_le : V_g ≤ (U₀ : ℝ) + 1 := by
        have hlt : V_g < (⌊V_g⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one V_g
        have hle : (⌊V_g⌋₊ : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast le_max_right 1 ⌊V_g⌋₊
        linarith
      have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast le_max_left 1 ⌊V_g⌋₊
      have hxR : (x : ℝ) ≤ 4 * (U₀ : ℝ) := by linarith
      exact_mod_cast hxR
  have hb1 := hU₀_bounds p.1 hp1_pos h1_lo h1_hi
  have hb2 := hU₀_bounds p.2 hp2_pos h2_lo h2_hi
  exact ⟨hb1.1, hb1.2, hb2.1, hb2.2, hf.2.1, h1_lo, h1_hi, h2_lo, h2_hi⟩

/-- The `BilateralLocal.geom` Kuznetsov bilinear form for fixed `(g_vv, s_m, j_M, s_n, j_N, η, ζ)`. -/
def stage2GeomBlock
    (g_tot r_eff scale : ℕ) (b_eff ε_kuz : ℤ)
    (B M_dy N_dy X_geom η ζ : ℝ)
    (W₁ W₂ : ℝ → ℂ)
    (Pairs : Finset (ℕ × ℕ)) (α_p : (ℕ × ℕ) → ℂ) : ℂ :=
  crossCuspExp ((ζ - η) * Real.log 2) *
  ∑ p ∈ Pairs, α_p p *
    ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
      ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
        (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
          crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
        bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
        geom 1 (g_tot * p.1 * p.2) ε_kuz
          (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R

/-! ### 2. Finite support of `BilateralLocal.geom` for `kuzPhiLog` and 2D Mellin–Fourier separation -/

theorem geom_kuzPhiLog_eq_finset_sum
    {g_tot p₁ p₂ m_L n_R : ℕ} {ε_kuz : ℤ} {U_eff V_g M_dy N_dy ζ : ℝ}
    (hg : 1 ≤ g_tot) (hU : 1 ≤ U_eff) (hVg : 0 < V_g) (hM : 1 ≤ M_dy) (hN : 1 ≤ N_dy)
    (hp₁ : V_g ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ 2 * V_g)
    (hp₂ : V_g ≤ (p₂ : ℝ) ∧ (p₂ : ℝ) ≤ 2 * V_g)
    (hmL : M_dy / 2 ≤ (m_L : ℝ) ∧ (m_L : ℝ) ≤ 2 * M_dy)
    (hnR : N_dy / 2 ≤ (n_R : ℝ) ∧ (n_R : ℝ) ≤ 2 * N_dy) :
    let s := g_tot * p₁ * p₂
    let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / ((g_tot : ℝ) * V_g ^ 2 * U_eff)
    geom 1 s ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R =
      ∑ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊,
        kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)) / X_geom)) *
          kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ) := by
  intro s X_geom
  have hp1_pos : 1 ≤ p₁ := by exact_mod_cast (show (0 : ℝ) < (p₁ : ℝ) by linarith)
  have hp2_pos : 1 ≤ p₂ := by exact_mod_cast (show (0 : ℝ) < (p₂ : ℝ) by linarith)
  have hs_pos : 1 ≤ s := Nat.mul_pos (Nat.mul_pos hg hp1_pos) hp2_pos
  have hX_pos : 0 < X_geom := by dsimp only [X_geom]; positivity
  have hterm_eq : ∀ c : ℕ, 1 ≤ c →
      geomTerm 1 s c ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R =
      kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)) / X_geom)) *
        kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ) := by
    intro c hc
    have hsc_ne : s * c ≠ 0 := (Nat.mul_pos hs_pos hc).ne'
    have hcond : (1 : ℕ).Coprime (s * c) ∧ s * c ≠ 0 := ⟨Nat.coprime_one_left _, hsc_ne⟩
    unfold geomTerm
    rw [dite_eq_left hcond]
    let : NeZero (s * c) := ⟨hsc_ne⟩
    have hu1 : (ZMod.unitOfCoprime 1 hcond.1) = 1 := by ext; simp [ZMod.unitOfCoprime]
    rw [hu1, inv_one, Units.val_one, one_mul, Nat.cast_one, Real.sqrt_one, mul_one,
      kloostermanSumSafe_eq, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]
  unfold geom
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌈2000 * U_eff⌉₊)]
  · exact Finset.sum_congr rfl fun c hc => hterm_eq c (Finset.mem_Icc.mp hc).1
  · intro c hc
    by_cases hc0 : c = 0
    · subst hc0; unfold geomTerm; simp
    · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
      rw [hterm_eq c hc1]
      have hc_gt : ⌈2000 * U_eff⌉₊ < c := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hc
        rcases hc with h1 | h2
        · omega
        · exact h2
      have hc_real : 2000 * U_eff < (c : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hc_gt)
      have hsc_pos : (0 : ℝ) < ((s * c : ℕ) : ℝ) := by positivity
      set w : ℝ := 4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)
      have hw_pos : 0 < w := by
        dsimp only [w]
        have hm_pos : (0 : ℝ) < (m_L : ℝ) := by linarith
        have hn_pos : (0 : ℝ) < (n_R : ℝ) := by linarith
        positivity
      have hw_ratio : w / X_geom =
          (Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy))) /
            (((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((c : ℝ) / U_eff)) := by
        dsimp only [w, X_geom, s]
        have hsqrt : Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy) =
            Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) := by
          rw [← Real.sqrt_div (by positivity), mul_div_mul_comm]
        have hgR : (0 : ℝ) < (g_tot : ℝ) := by positivity
        have hp1R : (0 : ℝ) < (p₁ : ℝ) := by positivity
        have hp2R : (0 : ℝ) < (p₂ : ℝ) := by positivity
        have hcR : (0 : ℝ) < (c : ℝ) := by positivity
        have hUpos : 0 < U_eff := by linarith
        have hMpos : 0 < M_dy := by linarith
        have hNpos : 0 < N_dy := by linarith
        have hsr : 0 < Real.sqrt (M_dy * N_dy) := by positivity
        push_cast
        calc (4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((g_tot : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) * (c : ℝ))) /
              (4 * Real.pi * Real.sqrt (M_dy * N_dy) / ((g_tot : ℝ) * V_g ^ 2 * U_eff))
            = (Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy)) /
                (((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((c : ℝ) / U_eff)) := by
              field_simp [Real.pi_pos.ne', hgR.ne', hp1R.ne', hp2R.ne', hcR.ne', hVg.ne', hUpos.ne', hsr.ne']
          _ = _ := by rw [hsqrt]
      have hnum_le : Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) ≤ 2 := by
        have h1 : (m_L : ℝ) / M_dy ≤ 2 := (div_le_iff₀ (by linarith)).mpr hmL.2
        have h2 : (n_R : ℝ) / N_dy ≤ 2 := (div_le_iff₀ (by linarith)).mpr hnR.2
        have hprod : ((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy) ≤ 4 := by
          have := mul_le_mul h1 h2 (by positivity) (by norm_num); linarith
        calc Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hprod
          _ = 2 := by norm_num
      have hden_gt : (2000 : ℝ) < ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((c : ℝ) / U_eff) := by
        have h1 : (1 : ℝ) ≤ (p₁ : ℝ) / V_g := (one_le_div hVg).mpr hp₁.1
        have h2 : (1 : ℝ) ≤ (p₂ : ℝ) / V_g := (one_le_div hVg).mpr hp₂.1
        have h3 : (2000 : ℝ) < (c : ℝ) / U_eff := (lt_div_iff₀ (by linarith)).mpr hc_real
        have h12 : (1 : ℝ) ≤ ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) := one_le_mul_of_one_le_of_one_le h1 h2
        nlinarith
      have hratio_lt : w / X_geom < Real.exp (-6) := by
        rw [hw_ratio]
        have hlt1 : Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) /
            (((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((c : ℝ) / U_eff)) < 1 / 1000 := by
          rw [div_lt_iff₀ (by linarith)]
          linarith
        have hexp6 : (1 / 1000 : ℝ) < Real.exp (-6) := by
          rw [Real.exp_neg]
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
          have he6 : Real.exp 6 < 1000 := by
            have h6 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
            rw [h6]
            have : (Real.exp 1) ^ (6 : ℕ) < 3 ^ (6 : ℕ) := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by decide)
            linarith [show (3 : ℝ) ^ (6 : ℕ) = 729 by norm_num]
          rw [one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 6)]
          exact he6
        exact hlt1.trans hexp6
      have hlog_lt : Real.log (w / X_geom) < -6 := by
        rw [← Real.log_exp (-6)]
        exact Real.log_lt_log (div_pos hw_pos hX_pos) hratio_lt
      have hk0 : kuzPhiLog ζ (Real.log (w / X_geom)) = 0 :=
        kuzPhiLog_eq_zero_of_not_mem ζ (fun hm => not_lt_of_ge hm.1 hlog_lt)
      rw [hk0, zero_mul, zero_div]

theorem stage2B_2d_sep_pointwise
    {g_tot p₁ p₂ m_L n_R : ℕ} {ε_kuz : ℤ} {U_eff V_g M_dy N_dy y₀ : ℝ}
    (hg : 1 ≤ g_tot) (hU : 1 ≤ U_eff) (hVg : 0 < V_g) (hM : 1 ≤ M_dy) (hN : 1 ≤ N_dy)
    (hp₁ : V_g ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ 2 * V_g)
    (hp₂ : V_g ≤ (p₂ : ℝ) ∧ (p₂ : ℝ) ≤ 2 * V_g)
    (hmL : M_dy / 2 ≤ (m_L : ℝ) ∧ (m_L : ℝ) ≤ 2 * M_dy)
    (hnR : N_dy / 2 ≤ (n_R : ℝ) ∧ (n_R : ℝ) ≤ 2 * N_dy) :
    let s := g_tot * p₁ * p₂
    let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / ((g_tot : ℝ) * V_g ^ 2 * U_eff)
    (∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
      (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
        𝓕 (dispPhiS : ℝ → ℂ)
          (y₀ / (4 * (((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((u₁ : ℝ) / U_eff) / ((m_L : ℝ) / M_dy)))) *
        kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ))) =
    ∫ η : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
      ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
        crossCuspExp ((η - ζ) * Real.log ((p₁ : ℝ) / V_g)) *
        crossCuspExp ((η - ζ) * Real.log ((p₂ : ℝ) / V_g)) *
        crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
        crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) *
        geom 1 s ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R := by
  intro s X_geom
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by linarith
  have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by linarith
  have hmL_pos : (0 : ℝ) < (m_L : ℝ) := by linarith
  have hnR_pos : (0 : ℝ) < (n_R : ℝ) := by linarith
  have hU_pos : 0 < U_eff := by linarith
  have hM_pos : 0 < M_dy := by linarith
  have hN_pos : 0 < N_dy := by linarith
  have hX_pos : 0 < X_geom := by dsimp only [X_geom]; positivity
  set C_max : ℕ := ⌈2000 * U_eff⌉₊
  -- Step 1: evaluate the inner `ζ`-integral for every fixed `η : ℝ`.
  have hinner_ζ : ∀ η : ℝ,
      (∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
        crossCuspExp ((η - ζ) * Real.log ((p₁ : ℝ) / V_g)) *
        crossCuspExp ((η - ζ) * Real.log ((p₂ : ℝ) / V_g)) *
        crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
        crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) *
        geom 1 s ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R) =
      ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
        (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
          crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
          crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
          crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
          crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
          kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) := by
    intro η
    have hrew_g : ∀ ζ : ℝ,
        𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
          crossCuspExp ((η - ζ) * Real.log ((p₁ : ℝ) / V_g)) *
          crossCuspExp ((η - ζ) * Real.log ((p₂ : ℝ) / V_g)) *
          crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
          crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) *
          geom 1 s ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R =
        ∑ c ∈ Finset.Icc 1 C_max,
          (crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
            crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            (kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)) / X_geom)) : ℂ) *
            kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ)) *
          (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ * crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff))) := by
      intro ζ
      rw [geom_kuzPhiLog_eq_finset_sum hg hU hVg hM hN hp₁ hp₂ hmL hnR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hc).1
      set w_c : ℝ := 4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)
      have hw_ratio : w_c / X_geom =
          (Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy))) /
            (((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((c : ℝ) / U_eff)) := by
        dsimp only [w_c, X_geom, s]
        have hsqrt : Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy) =
            Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) := by
          rw [← Real.sqrt_div (by positivity), mul_div_mul_comm]
        have hgR : (0 : ℝ) < (g_tot : ℝ) := by positivity
        have hsr : 0 < Real.sqrt (M_dy * N_dy) := by positivity
        push_cast
        calc (4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((g_tot : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) * (c : ℝ))) /
              (4 * Real.pi * Real.sqrt (M_dy * N_dy) / ((g_tot : ℝ) * V_g ^ 2 * U_eff))
            = (Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy)) /
                (((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((c : ℝ) / U_eff)) := by
              field_simp [Real.pi_pos.ne', hgR.ne', hp1_pos.ne', hp2_pos.ne', hc_pos.ne', hVg.ne', hU_pos.ne', hsr.ne']
          _ = _ := by rw [hsqrt]
      have hlog_w : Real.log (w_c / X_geom) =
          (1 / 2 : ℝ) * Real.log ((m_L : ℝ) / M_dy) + (1 / 2 : ℝ) * Real.log ((n_R : ℝ) / N_dy) -
            Real.log ((p₁ : ℝ) / V_g) - Real.log ((p₂ : ℝ) / V_g) - Real.log ((c : ℝ) / U_eff) := by
        rw [hw_ratio,
          Real.log_div (by positivity) (by positivity),
          Real.log_sqrt (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity)]
        ring
      have hphase :
          crossCuspExp ((η - ζ) * Real.log ((p₁ : ℝ) / V_g)) *
            crossCuspExp ((η - ζ) * Real.log ((p₂ : ℝ) / V_g)) *
            crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
            crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) *
            crossCuspExp (-ζ * Real.log (w_c / X_geom)) =
          crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
            crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff)) := by
        simp only [← crossCuspExp_add_eq]
        congr 1; rw [hlog_w]; ring
      unfold kuzPhiLog
      calc _ = (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
                ((kuzLogBox (Real.log (w_c / X_geom)) : ℂ) *
                  kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ))) *
                (crossCuspExp ((η - ζ) * Real.log ((p₁ : ℝ) / V_g)) *
                  crossCuspExp ((η - ζ) * Real.log ((p₂ : ℝ) / V_g)) *
                  crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
                  crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) *
                  crossCuspExp (-ζ * Real.log (w_c / X_geom))) := by ring
        _ = (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
              ((kuzLogBox (Real.log (w_c / X_geom)) : ℂ) *
                kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ))) *
              (crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
                crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
                crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
                crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff))) := by rw [hphase]
        _ = _ := by ring
    simp_rw [hrew_g]
    have hint_c : ∀ c ∈ Finset.Icc 1 C_max,
        Integrable (fun ζ : ℝ =>
          (crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
            crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            (kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)) / X_geom)) : ℂ) *
            kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ)) *
          (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ * crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff)))) := fun c _ => by
      refine Integrable.const_mul ?_ _
      have hf_cont : Continuous (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ) := by
        have : (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ) = ⇑(𝓕 (dispPhiExpS η) : 𝓢(ℝ, ℂ)) :=
          funext fun ζ => (congrFun (SchwartzMap.fourier_coe (dispPhiExpS η)) ζ).symm
        rw [this]; exact (𝓕 (dispPhiExpS η) : 𝓢(ℝ, ℂ)).continuous
      have hce_cont : Continuous (fun ζ : ℝ => crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff))) := by
        unfold crossCuspExp
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
      refine (integrable_norm_fourier_schwartz (dispPhiExpS η)).mono'
        (hf_cont.mul hce_cont).aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => ?_)
      rw [norm_mul, crossCuspExp_norm, mul_one]
    rw [MeasureTheory.integral_finsetSum _ hint_c]
    have heval_c : ∀ c ∈ Finset.Icc 1 C_max,
        (∫ ζ : ℝ,
          (crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
            crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            (kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)) / X_geom)) : ℂ) *
            kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ)) *
          (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ * crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff)))) =
        (dispPhi ((c : ℝ) / U_eff) : ℂ) * (((s * c : ℕ) : ℝ) : ℂ)⁻¹ *
          crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
          crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
          crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
          crossCuspExp (η * Real.log ((c : ℝ) / U_eff)) *
          kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) := by
      intro c hc
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hc).1
      rw [integral_const_mul, ← dispPhiExpS_eq_fourier_inv η (div_pos hc_pos hU_pos)]
      by_cases hmem : (c : ℝ) / U_eff ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
      · -- On `[1/2, 5/2]`, `log (w_c / X_geom) ∈ [-5, 5]`, so `kuzLogBox = 1`!
        set w_c : ℝ := 4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)
        have hw_ratio : w_c / X_geom =
            (Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy))) /
              (((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((c : ℝ) / U_eff)) := by
          dsimp only [w_c, X_geom, s]
          have hsqrt : Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy) =
              Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) := by
            rw [← Real.sqrt_div (by positivity), mul_div_mul_comm]
          have hgR : (0 : ℝ) < (g_tot : ℝ) := by positivity
          have hsr : 0 < Real.sqrt (M_dy * N_dy) := by positivity
          push_cast
          calc (4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((g_tot : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) * (c : ℝ))) /
                (4 * Real.pi * Real.sqrt (M_dy * N_dy) / ((g_tot : ℝ) * V_g ^ 2 * U_eff))
              = (Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy)) /
                  (((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((c : ℝ) / U_eff)) := by
                field_simp [Real.pi_pos.ne', hgR.ne', hp1_pos.ne', hp2_pos.ne', hc_pos.ne', hVg.ne', hU_pos.ne', hsr.ne']
            _ = _ := by rw [hsqrt]
        have hbox1 : kuzLogBox (Real.log (w_c / X_geom)) = 1 := by
          refine kuzLogBox_eq_one_of_mem ⟨?_, ?_⟩
          · -- `Real.exp (-5) ≤ 1/20 ≤ w_c / X_geom`
            have h1 : (1 / 2 : ℝ) ≤ (m_L : ℝ) / M_dy := (le_div_iff₀ hM_pos).mpr (by linarith [hmL.1])
            have h2 : (1 / 2 : ℝ) ≤ (n_R : ℝ) / N_dy := (le_div_iff₀ hN_pos).mpr (by linarith [hnR.1])
            have hnum : (1 / 2 : ℝ) ≤ Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) := by
              have hprod : (1 / 4 : ℝ) ≤ ((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy) := by nlinarith
              calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
                _ ≤ Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) := Real.sqrt_le_sqrt hprod
            have hden : ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((c : ℝ) / U_eff) ≤ 10 := by
              have ha : (p₁ : ℝ) / V_g ≤ 2 := (div_le_iff₀ hVg).mpr hp₁.2
              have hb : (p₂ : ℝ) / V_g ≤ 2 := (div_le_iff₀ hVg).mpr hp₂.2
              have h12 : ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) ≤ 4 := by
                have := mul_le_mul ha hb (by positivity) (by norm_num); linarith
              have := mul_le_mul h12 hmem.2 (by positivity) (by norm_num); linarith
            have hr_ge : (1 / 20 : ℝ) ≤ w_c / X_geom := by
              rw [hw_ratio]
              exact (show (1 / 20 : ℝ) = (1 / 2) / 10 by norm_num).trans_le
                (div_le_div₀ (by norm_num) hnum (by positivity) hden)
            have he5 : Real.exp (-5) ≤ 1 / 20 := by
              rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 5) (by norm_num)]
              have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
              have h5 : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
              rw [h5]
              exact (show (20 : ℝ) ≤ 2 ^ (5 : ℕ) by norm_num).trans (pow_le_pow_left₀ (by norm_num) he2 5)
            rw [← Real.log_exp (-5)]
            exact Real.log_le_log (Real.exp_pos (-5)) (he5.trans hr_ge)
          · -- `w_c / X_geom ≤ 4 ≤ Real.exp 5`
            have h1 : (m_L : ℝ) / M_dy ≤ 2 := (div_le_iff₀ hM_pos).mpr hmL.2
            have h2 : (n_R : ℝ) / N_dy ≤ 2 := (div_le_iff₀ hN_pos).mpr hnR.2
            have hnum : Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) ≤ 2 := by
              have hprod : ((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy) ≤ 4 := by
                have := mul_le_mul h1 h2 (by positivity) (by norm_num); linarith
              exact (Real.sqrt_le_sqrt hprod).trans_eq (by norm_num)
            have hden : (1 / 2 : ℝ) ≤ ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((c : ℝ) / U_eff) := by
              have ha : (1 : ℝ) ≤ (p₁ : ℝ) / V_g := (one_le_div hVg).mpr hp₁.1
              have hb : (1 : ℝ) ≤ (p₂ : ℝ) / V_g := (one_le_div hVg).mpr hp₂.1
              have h12 : (1 : ℝ) ≤ ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) := one_le_mul_of_one_le_of_one_le ha hb
              nlinarith [hmem.1]
            have hr_le : w_c / X_geom ≤ 4 := by
              rw [hw_ratio]
              exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans_eq (by norm_num)
            have he5 : (4 : ℝ) ≤ Real.exp 5 := by
              have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
              have h5 : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
              rw [h5]
              exact (show (4 : ℝ) ≤ 2 ^ (5 : ℕ) by norm_num).trans (pow_le_pow_left₀ (by norm_num) he2 5)
            rw [← Real.log_exp 5]
            exact Real.log_le_log (by rw [hw_ratio]; positivity) (hr_le.trans he5)
        rw [hbox1, Complex.ofReal_one, div_eq_mul_inv]; ring
      · rw [dispPhi_eq_zero_of_not_mem hmem, Complex.ofReal_zero]
        simp
    rw [Finset.sum_congr rfl heval_c]
    have hfl_le : ⌊3 * U_eff⌋₊ ≤ C_max := by
      dsimp only [C_max]
      exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono (by linarith))
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le) fun c hc hnot => ?_
    have hc_gt : ⌊3 * U_eff⌋₊ < c := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have := (Finset.mem_Icc.mp hc).1; omega
    have hgt : (5 / 2 : ℝ) < (c : ℝ) / U_eff := by
      rw [lt_div_iff₀ hU_pos]
      have : 3 * U_eff < (c : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hc_gt)
      linarith
    rw [dispPhi_eq_zero_of_not_mem (fun hm => not_lt_of_ge hm.2 hgt), Complex.ofReal_zero]
    ring
  -- Step 2: substitute `hinner_ζ`, pull `∑ u₁` outside `∫ η`, and evaluate `∫ η` via `mellinSepS128_eq_fourier_inv`!
  simp_rw [hinner_ζ, Finset.mul_sum]
  have hint_u : ∀ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
      Integrable (fun η : ℝ =>
        𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
            crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
            crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
            kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ)))) := fun u₁ _ => by
    have hf_cont : Continuous (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η) := by
      have : (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η) = ⇑(𝓕 (mellinSepS128 y₀) : 𝓢(ℝ, ℂ)) :=
        funext fun η => (congrFun (SchwartzMap.fourier_coe (mellinSepS128 y₀)) η).symm
      rw [this]; exact (𝓕 (mellinSepS128 y₀) : 𝓢(ℝ, ℂ)).continuous
    have hce_c : ∀ a : ℝ, Continuous (fun η : ℝ => crossCuspExp (η * a)) := fun a => by
      unfold crossCuspExp
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
    have hce_n : Continuous (fun η : ℝ => crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy))) := by
      unfold crossCuspExp
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
    set K_c : ℝ := ‖(dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
        kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ))‖
    refine ((integrable_norm_fourier_schwartz (mellinSepS128 y₀)).const_mul K_c).mono' ?_
      (Filter.Eventually.of_forall fun η => ?_)
    · exact ((hf_cont.mul (hce_c _)).mul
        ((((((continuous_const.mul continuous_const).mul (hce_c _)).mul (hce_c _)).mul hce_n).mul (hce_c _)).mul
          continuous_const)).aestronglyMeasurable
    · have hrew :
          𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
            ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
              crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
              crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
              crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
              crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
              kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ))) =
          ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
            kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ))) *
          𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η *
          (crossCuspExp (η * Real.log 4) *
            crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
            crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff))) := by ring
      rw [hrew, norm_mul, norm_mul]
      have hcross1 :
          ‖crossCuspExp (η * Real.log 4) *
            crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
            crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff))‖ = 1 := by
        simp only [norm_mul, crossCuspExp_norm, mul_one]
      rw [hcross1, mul_one]
  rw [MeasureTheory.integral_finsetSum _ hint_u]
  refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
  have hu1_pos : (0 : ℝ) < (u₁ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hu₁).1
  by_cases hmem : (u₁ : ℝ) / U_eff ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
  · set r_arg : ℝ := 4 * (((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((u₁ : ℝ) / U_eff) / ((m_L : ℝ) / M_dy))
    have hr_mem : r_arg ∈ Set.Icc (1 : ℝ) 128 := by
      have hp1_1 : (1 : ℝ) ≤ (p₁ : ℝ) / V_g := (one_le_div hVg).mpr hp₁.1
      have hp1_2 : (p₁ : ℝ) / V_g ≤ 2 := (div_le_iff₀ hVg).mpr hp₁.2
      have hp2_1 : (1 : ℝ) ≤ (p₂ : ℝ) / V_g := (one_le_div hVg).mpr hp₂.1
      have hp2_2 : (p₂ : ℝ) / V_g ≤ 2 := (div_le_iff₀ hVg).mpr hp₂.2
      have hm_1 : (1 / 2 : ℝ) ≤ (m_L : ℝ) / M_dy := (le_div_iff₀ hM_pos).mpr (by linarith [hmL.1])
      have hm_2 : (m_L : ℝ) / M_dy ≤ 2 := (div_le_iff₀ hM_pos).mpr hmL.2
      dsimp only [r_arg]
      constructor
      · have hnum : (1 / 2 : ℝ) ≤ ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((u₁ : ℝ) / U_eff) := by
          have h12 : (1 : ℝ) ≤ ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) := one_le_mul_of_one_le_of_one_le hp1_1 hp2_1
          nlinarith [hmem.1]
        have hdiv : (1 / 4 : ℝ) ≤ ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((u₁ : ℝ) / U_eff) / ((m_L : ℝ) / M_dy) :=
          (show (1 / 4 : ℝ) = (1 / 2) / 2 by norm_num).trans_le (div_le_div₀ (by positivity) hnum (by positivity) hm_2)
        linarith
      · have hnum : ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((u₁ : ℝ) / U_eff) ≤ 10 := by
          have h12 : ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) ≤ 4 := by
            have := mul_le_mul hp1_2 hp2_2 (by positivity) (by norm_num); linarith
          have := mul_le_mul h12 hmem.2 (by positivity) (by norm_num); linarith
        have hdiv : ((p₁ : ℝ) / V_g) * ((p₂ : ℝ) / V_g) * ((u₁ : ℝ) / U_eff) / ((m_L : ℝ) / M_dy) ≤ 20 :=
          (div_le_div₀ (by norm_num) hnum (by norm_num) hm_1).trans_eq (by norm_num)
        linarith
    have hlog_r : Real.log r_arg =
        Real.log 4 + Real.log ((p₁ : ℝ) / V_g) + Real.log ((p₂ : ℝ) / V_g) +
          Real.log ((u₁ : ℝ) / U_eff) - Real.log ((m_L : ℝ) / M_dy) := by
      dsimp only [r_arg]
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    have hfun : (fun η : ℝ =>
        𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
            crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
            crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
            kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ)))) =
        fun η : ℝ =>
          ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
            kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ))) *
          (𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log r_arg)) := by
      funext η
      have hph : crossCuspExp (η * Real.log 4) *
          crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
          crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
          crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
          crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) =
          crossCuspExp (η * Real.log r_arg) := by
        simp only [← crossCuspExp_add_eq]; congr 1; rw [hlog_r]; ring
      calc _ = ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
                  kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ))) *
                𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η *
                (crossCuspExp (η * Real.log 4) *
                  crossCuspExp (η * Real.log ((p₁ : ℝ) / V_g)) *
                  crossCuspExp (η * Real.log ((p₂ : ℝ) / V_g)) *
                  crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
                  crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff))) := by ring
        _ = _ := by rw [hph]; ring
    rw [hfun, integral_const_mul, ← mellinSepS128_eq_fourier_inv y₀ hr_mem]
    ring
  · rw [dispPhi_eq_zero_of_not_mem hmem, Complex.ofReal_zero]
    simp

/-! ### 3. Joint `(y₀, η, ζ)` Schwartz decay for the 2D Mellin–Fourier separation kernel -/

theorem exists_mellinSepS128_fourier_decay_y (N : ℕ) :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ (y ξ : ℝ),
      ‖𝓕 (mellinSepS128 y : ℝ → ℂ) ξ‖ ≤ C_N / ((1 + |y|) ^ 4 * (1 + |ξ|) ^ N) := by
  obtain ⟨C0, hC0_pos, hdec0⟩ := exists_mellinSepS128_fourier_decay N
  let F : 𝓢(ℝ, ℂ) := 𝓕 dispPhiS
  have hx4 : Function.HasTemperateGrowth (fun x : ℝ => x ^ 4) := by fun_prop
  let F4 : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x ^ 4) F
  have hF4_apply : ∀ u : ℝ, (F4 : ℝ → ℂ) u = ((u ^ 4 : ℝ) : ℂ) * (F : ℝ → ℂ) u := fun u => by
    dsimp only [F4]
    rw [SchwartzMap.smulLeftCLM_apply_apply hx4, Complex.real_smul]
  have hbm4_comp : HasCompactSupport (fun v : ℝ => (bumpLog128 v : ℂ) * ((Real.exp (4 * v) : ℝ) : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog128_support fun h0 => hv (by simp [h0])
  have hbm4_sm : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (bumpLog128 v : ℂ) * ((Real.exp (4 * v) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp bumpLog128_contDiff).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  let bS4 : 𝓢(ℝ, ℂ) := hbm4_comp.toSchwartzMap hbm4_sm
  obtain ⟨B4, hB4_pos, hB4⟩ := exists_schwartz_Ck_bound bS4 N
  have hMg : ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ y v : ℝ,
      ‖iteratedDeriv k (fun t : ℝ => (F4 : ℝ → ℂ) (y * Real.exp (-t))) v‖ ≤ M :=
    fun k => exists_exp_neg_iteratedDeriv_bound F4 k
  choose Mf hMf_pos hMf using hMg
  let M0 : ℝ := B4 * Mf 0
  let MN : ℝ := ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * B4 * Mf (N - j)
  have hM0_pos : 0 < M0 := mul_pos hB4_pos (hMf_pos 0)
  have hMN_nn : 0 ≤ MN := Finset.sum_nonneg fun j _ => by
    have := (hMf_pos (N - j)).le; positivity
  let C4 : ℝ := 2 ^ N * 7 * (M0 + MN)
  have hC4_pos : 0 < C4 := by dsimp only [C4]; positivity
  refine ⟨8 * (C0 + C4), by positivity, fun y ξ => ?_⟩
  have hy4_bd : |y| ^ 4 * ‖𝓕 (mellinSepS128 y : ℝ → ℂ) ξ‖ ≤ C4 / (1 + |ξ|) ^ N := by
    let g_y : ℝ → ℂ := fun v => (bS4 : ℝ → ℂ) v * (F4 : ℝ → ℂ) (y * Real.exp (-v))
    have hg_eq : g_y = fun v => ((y ^ 4 : ℝ) : ℂ) * (mellinSepS128 y : ℝ → ℂ) v := by
      funext v
      dsimp only [g_y]
      change ((bumpLog128 v : ℂ) * ((Real.exp (4 * v) : ℝ) : ℂ)) * (F4 : ℝ → ℂ) (y * Real.exp (-v)) =
        ((y ^ 4 : ℝ) : ℂ) * (mellinSepS128 y : ℝ → ℂ) v
      rw [hF4_apply, mellinSepS128_apply]
      change ((bumpLog128 v : ℂ) * ((Real.exp (4 * v) : ℝ) : ℂ)) *
          ((((y * Real.exp (-v)) ^ 4 : ℝ) : ℂ) * (𝓕 dispPhiS : 𝓢(ℝ, ℂ)) (y * Real.exp (-v))) =
        ((y ^ 4 : ℝ) : ℂ) * ((bumpLog128 v : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (y * Real.exp (-v)))
      rw [SchwartzMap.fourier_coe]
      have hexp4 : Real.exp (4 * v) * (y * Real.exp (-v)) ^ 4 = y ^ 4 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        calc Real.exp (4 * v) * (y ^ 4 * Real.exp ((4 : ℕ) * -v))
            = y ^ 4 * (Real.exp (4 * v) * Real.exp (-(4 * v))) := by push_cast; ring
          _ = y ^ 4 * Real.exp (4 * v + -(4 * v)) := by rw [← Real.exp_add]
          _ = y ^ 4 := by rw [add_neg_cancel, Real.exp_zero, mul_one]
      have hexp4C : ((Real.exp (4 * v) : ℝ) : ℂ) * (((y * Real.exp (-v)) ^ 4 : ℝ) : ℂ) = ((y ^ 4 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hexp4]
      calc ((bumpLog128 v : ℂ) * ((Real.exp (4 * v) : ℝ) : ℂ)) *
            ((((y * Real.exp (-v)) ^ 4 : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (y * Real.exp (-v)))
          = (((Real.exp (4 * v) : ℝ) : ℂ) * (((y * Real.exp (-v)) ^ 4 : ℝ) : ℂ)) *
              ((bumpLog128 v : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (y * Real.exp (-v))) := by ring
        _ = _ := by rw [hexp4C]
    have hfour_y4 : 𝓕 g_y ξ = ((y ^ 4 : ℝ) : ℂ) * 𝓕 (mellinSepS128 y : ℝ → ℂ) ξ := by
      rw [hg_eq, Real.fourier_eq', Real.fourier_eq', ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only [smul_eq_mul]; ring
    have hsm : ContDiff ℝ (⊤ : ℕ∞) g_y :=
      (bS4.smooth (⊤ : ℕ∞)).mul ((F4.smooth (⊤ : ℕ∞)).comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)))
    have hsupp : ∀ v ∉ Set.Icc (-1 : ℝ) 6, g_y v = 0 := fun v hv => by
      rw [hg_eq]; dsimp only; rw [mellinSepS128_eq_zero_of_not_mem y hv, mul_zero]
    have h0 : ∀ v : ℝ, ‖g_y v‖ ≤ M0 := fun v => by
      dsimp only [g_y]; rw [norm_mul]
      have hb0 : ‖(bS4 : ℝ → ℂ) v‖ ≤ B4 := by simpa only [iteratedDeriv_zero] using hB4 0 (Nat.zero_le N) v
      have hf0 : ‖(F4 : ℝ → ℂ) (y * Real.exp (-v))‖ ≤ Mf 0 := by
        simpa only [iteratedDeriv_zero] using hMf 0 y v
      exact mul_le_mul hb0 hf0 (norm_nonneg _) hB4_pos.le
    have hN : ∀ v : ℝ, ‖iteratedDeriv N g_y v‖ ≤ MN := fun v => by
      have hg_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (F4 : ℝ → ℂ) (y * Real.exp (-t))) :=
        (F4.smooth (⊤ : ℕ∞)).comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))
      change ‖iteratedDeriv N ((bS4 : ℝ → ℂ) * fun t : ℝ => (F4 : ℝ → ℂ) (y * Real.exp (-t))) v‖ ≤ MN
      rw [iteratedDeriv_mul ((bS4.smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp))
        (hg_sm.contDiffAt.of_le (by simp))]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h1 := hB4 j hjN v
      have h2 := hMf (N - j) y v
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
    have hbd := norm_fourier_le_of_Icc (a := -1) (b := 6) (by norm_num) hM0_pos.le hMN_nn hsm hsupp h0 hN ξ
    rw [hfour_y4, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow] at hbd
    exact hbd.trans_eq (by dsimp only [C4]; ring)
  have h1y4 : (1 + |y|) ^ 4 ≤ 8 * (1 + |y| ^ 4) := by
    have h0 : 0 ≤ |y| := abs_nonneg y
    nlinarith [sq_nonneg (|y| - 1), sq_nonneg (|y| ^ 2 - 1)]
  have hden_pos : 0 < (1 + |y|) ^ 4 * (1 + |ξ|) ^ N := by positivity
  rw [le_div_iff₀ hden_pos]
  calc ‖𝓕 (mellinSepS128 y : ℝ → ℂ) ξ‖ * ((1 + |y|) ^ 4 * (1 + |ξ|) ^ N)
      ≤ ‖𝓕 (mellinSepS128 y : ℝ → ℂ) ξ‖ * (8 * (1 + |y| ^ 4) * (1 + |ξ|) ^ N) := by
        gcongr
    _ = 8 * (‖𝓕 (mellinSepS128 y : ℝ → ℂ) ξ‖ * (1 + |ξ|) ^ N +
          |y| ^ 4 * ‖𝓕 (mellinSepS128 y : ℝ → ℂ) ξ‖ * (1 + |ξ|) ^ N) := by ring
    _ ≤ 8 * (C0 + C4) := by
        have h1 : ‖𝓕 (mellinSepS128 y : ℝ → ℂ) ξ‖ * (1 + |ξ|) ^ N ≤ C0 :=
          (le_div_iff₀ (by positivity)).mp (hdec0 y ξ)
        have h2 : |y| ^ 4 * ‖𝓕 (mellinSepS128 y : ℝ → ℂ) ξ‖ * (1 + |ξ|) ^ N ≤ C4 :=
          (le_div_iff₀ (by positivity)).mp hy4_bd
        linarith

theorem exists_kuz_2d_kernel_L1_decay :
    ∃ C_sep : ℝ, 0 < C_sep ∧ ∀ y₀ : ℝ,
      Integrable (fun η : ℝ => ∫ ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
        ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖) ∧
      (∀ η : ℝ, Integrable (fun ζ : ℝ => (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
        ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖)) ∧
      (∫ η : ℝ, ∫ ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
        ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖) ≤
        C_sep * (1 + |y₀|)⁻¹ ^ 4 := by
  obtain ⟨C1, hC1, hdec1⟩ := exists_mellinSepS128_fourier_decay_y 22
  obtain ⟨C2, hC2, hdec2⟩ := exists_dispPhiExpS_fourier_decay 12
  have hI2 := integrable_inv_one_add_abs_sq
  set I2_val : ℝ := ∫ x : ℝ, (1 + |x|)⁻¹ ^ 2
  have hI2_nn : 0 ≤ I2_val := integral_nonneg fun _ => by positivity
  refine ⟨C1 * C2 * I2_val ^ 2 + 1, by positivity, fun y₀ => ?_⟩
  have hpt : ∀ η ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
      ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖ ≤
      (C1 * C2 * (1 + |y₀|)⁻¹ ^ 4) * ((1 + |η|)⁻¹ ^ 2 * (1 + |ζ|)⁻¹ ^ 2) := by
    intro η ζ
    rw [norm_mul]
    have h1 := hdec1 y₀ η
    have h2 := hdec2 η ζ
    have hη_pos : (0 : ℝ) < 1 + |η| := by linarith [abs_nonneg η]
    have hζ_pos : (0 : ℝ) < 1 + |ζ| := by linarith [abs_nonneg ζ]
    have hy_pos : (0 : ℝ) < 1 + |y₀| := by linarith [abs_nonneg y₀]
    calc (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η‖ * ‖𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖)
        ≤ (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
            ((C1 / ((1 + |y₀|) ^ 4 * (1 + |η|) ^ 22)) * (C2 * (1 + |η|) ^ 12 / (1 + |ζ|) ^ 12)) := by
          gcongr
      _ = (C1 * C2 * (1 + |y₀|)⁻¹ ^ 4) * ((1 + |η|)⁻¹ ^ 2 * (1 + |ζ|)⁻¹ ^ 2) := by
          rw [inv_pow, inv_pow, inv_pow]
          field_simp [hη_pos.ne', hζ_pos.ne', hy_pos.ne']
  obtain ⟨_, _, hbase⟩ := exists_kuz_2d_kernel_L1_bound
  have hby := hbase y₀
  refine ⟨hby.1, hby.2.1, ?_⟩
  have hstep1 : ∀ η : ℝ,
      (∫ ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
        ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖) ≤
      (C1 * C2 * (1 + |y₀|)⁻¹ ^ 4 * I2_val) * (1 + |η|)⁻¹ ^ 2 := fun η => by
    have hdom : Integrable (fun ζ : ℝ => (C1 * C2 * (1 + |y₀|)⁻¹ ^ 4 * (1 + |η|)⁻¹ ^ 2) * (1 + |ζ|)⁻¹ ^ 2) :=
      hI2.const_mul _
    refine (MeasureTheory.integral_mono (hby.2.1 η) hdom fun ζ => (hpt η ζ).trans_eq (by ring)).trans_eq ?_
    rw [MeasureTheory.integral_const_mul]; dsimp only [I2_val]; ring
  have hdomη : Integrable (fun η : ℝ => (C1 * C2 * (1 + |y₀|)⁻¹ ^ 4 * I2_val) * (1 + |η|)⁻¹ ^ 2) :=
    hI2.const_mul _
  refine (MeasureTheory.integral_mono hby.1 hdomη hstep1).trans ?_
  rw [MeasureTheory.integral_const_mul]
  have hy_inv_nn : 0 ≤ (1 + |y₀|)⁻¹ ^ 4 := by positivity
  calc C1 * C2 * (1 + |y₀|)⁻¹ ^ 4 * I2_val * I2_val
      = (C1 * C2 * I2_val ^ 2) * (1 + |y₀|)⁻¹ ^ 4 := by ring
    _ ≤ (C1 * C2 * I2_val ^ 2 + 1) * (1 + |y₀|)⁻¹ ^ 4 := by gcongr; linarith

/-! ### 4. Grouped dyadic-`g_vv` Kuznetsov block (`s / S_ref ∈ [1, 6]`) -/

/-- Dyadic-`g_vv` grouped Kuznetsov geometric block (summing `g_vv ∈ Gset` and `p ∈ PairsOf g_vv` inside). -/
def stage2GeomBlockGrouped
    (g_k g_kv r_eff scale : ℕ) (b_eff ε_kuz : ℤ)
    (B M_dy N_dy X_geom η ζ : ℝ)
    (W₁ W₂ : ℝ → ℂ)
    (Gset : Finset ℕ) (PairsOf : ℕ → Finset (ℕ × ℕ))
    (α_gp : ℕ → (ℕ × ℕ) → ℂ) : ℂ :=
  crossCuspExp ((ζ - η) * Real.log 2) *
  ∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, α_gp g_vv p *
    ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
      ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
        (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
          crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
        bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
        geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
          (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R

theorem geom_kuzPhiLog_eq_finset_sum_gen
    {s m_L n_R : ℕ} {ε_kuz : ℤ} {U_eff S_ref M_dy N_dy ζ : ℝ}
    (hs : 1 ≤ s) (hU : 1 ≤ U_eff) (hSref : 0 < S_ref) (hM : 1 ≤ M_dy) (hN : 1 ≤ N_dy)
    (hs_bd : S_ref ≤ (s : ℝ) ∧ (s : ℝ) ≤ 6 * S_ref)
    (hmL : M_dy / 2 ≤ (m_L : ℝ) ∧ (m_L : ℝ) ≤ 2 * M_dy)
    (hnR : N_dy / 2 ≤ (n_R : ℝ) ∧ (n_R : ℝ) ≤ 2 * N_dy) :
    let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff)
    geom 1 s ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R =
      ∑ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊,
        kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)) / X_geom)) *
          kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ) := by
  intro X_geom
  have hX_pos : 0 < X_geom := by dsimp only [X_geom]; positivity
  have hterm_eq : ∀ c : ℕ, 1 ≤ c →
      geomTerm 1 s c ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R =
      kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)) / X_geom)) *
        kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ) := by
    intro c hc
    have hsc_ne : s * c ≠ 0 := (Nat.mul_pos hs hc).ne'
    have hcond : (1 : ℕ).Coprime (s * c) ∧ s * c ≠ 0 := ⟨Nat.coprime_one_left _, hsc_ne⟩
    unfold geomTerm
    rw [dite_eq_left hcond]
    let : NeZero (s * c) := ⟨hsc_ne⟩
    have hu1 : (ZMod.unitOfCoprime 1 hcond.1) = 1 := by ext; simp [ZMod.unitOfCoprime]
    rw [hu1, inv_one, Units.val_one, one_mul, Nat.cast_one, Real.sqrt_one, mul_one,
      kloostermanSumSafe_eq, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]
  unfold geom
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌈2000 * U_eff⌉₊)]
  · exact Finset.sum_congr rfl fun c hc => hterm_eq c (Finset.mem_Icc.mp hc).1
  · intro c hc
    by_cases hc0 : c = 0
    · subst hc0; unfold geomTerm; simp
    · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
      rw [hterm_eq c hc1]
      have hc_gt : ⌈2000 * U_eff⌉₊ < c := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hc
        rcases hc with h1 | h2
        · omega
        · exact h2
      have hc_real : 2000 * U_eff < (c : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hc_gt)
      set w : ℝ := 4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)
      have hw_pos : 0 < w := by
        dsimp only [w]
        have hm_pos : (0 : ℝ) < (m_L : ℝ) := by linarith
        have hn_pos : (0 : ℝ) < (n_R : ℝ) := by linarith
        positivity
      have hw_ratio : w / X_geom =
          (Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy))) / (((s : ℝ) / S_ref) * ((c : ℝ) / U_eff)) := by
        dsimp only [w, X_geom]
        have hsqrt : Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy) =
            Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) := by
          rw [← Real.sqrt_div (by positivity), mul_div_mul_comm]
        have hsR : (0 : ℝ) < (s : ℝ) := by positivity
        have hcR : (0 : ℝ) < (c : ℝ) := by positivity
        have hUpos : 0 < U_eff := by linarith
        have hsr : 0 < Real.sqrt (M_dy * N_dy) := by positivity
        push_cast
        calc (4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s : ℝ) * (c : ℝ))) /
              (4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff))
            = (Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy)) /
                (((s : ℝ) / S_ref) * ((c : ℝ) / U_eff)) := by
              field_simp [Real.pi_pos.ne', hsR.ne', hcR.ne', hSref.ne', hUpos.ne', hsr.ne']
          _ = _ := by rw [hsqrt]
      have hnum_le : Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) ≤ 2 := by
        have h1 : (m_L : ℝ) / M_dy ≤ 2 := (div_le_iff₀ (by linarith)).mpr hmL.2
        have h2 : (n_R : ℝ) / N_dy ≤ 2 := (div_le_iff₀ (by linarith)).mpr hnR.2
        have hprod : ((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy) ≤ 4 := by
          have := mul_le_mul h1 h2 (by positivity) (by norm_num); linarith
        calc Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hprod
          _ = 2 := by norm_num
      have hden_gt : (2000 : ℝ) < ((s : ℝ) / S_ref) * ((c : ℝ) / U_eff) := by
        have h1 : (1 : ℝ) ≤ (s : ℝ) / S_ref := (one_le_div hSref).mpr hs_bd.1
        have h3 : (2000 : ℝ) < (c : ℝ) / U_eff := (lt_div_iff₀ (by linarith)).mpr hc_real
        nlinarith
      have hratio_lt : w / X_geom < Real.exp (-6) := by
        rw [hw_ratio]
        have hlt1 : Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) /
            (((s : ℝ) / S_ref) * ((c : ℝ) / U_eff)) < 1 / 1000 := by
          rw [div_lt_iff₀ (by linarith)]; linarith
        have hexp6 : (1 / 1000 : ℝ) < Real.exp (-6) := by
          rw [Real.exp_neg]
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
          have h6 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
          rw [h6, one_div, inv_lt_inv₀ (by norm_num) (pow_pos (Real.exp_pos 1) 6)]
          exact (pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by decide)).trans_le (by norm_num)
        exact hlt1.trans hexp6
      have hlog_lt : Real.log (w / X_geom) < -6 := by
        rw [← Real.log_exp (-6)]; exact Real.log_lt_log (div_pos hw_pos hX_pos) hratio_lt
      have hk0 : kuzPhiLog ζ (Real.log (w / X_geom)) = 0 :=
        kuzPhiLog_eq_zero_of_not_mem ζ fun hm => not_lt_of_ge hm.1 hlog_lt
      change kuzPhiLog ζ (Real.log (w / X_geom)) * _ / _ = 0
      rw [hk0, zero_mul, zero_div]

set_option maxHeartbeats 600000 in
theorem stage2B_2d_sep_pointwise_gen
    {s m_L n_R : ℕ} {ε_kuz : ℤ} {U_eff S_ref M_dy N_dy y₀ : ℝ}
    (hs : 1 ≤ s) (hU : 1 ≤ U_eff) (hSref : 0 < S_ref) (hM : 1 ≤ M_dy) (hN : 1 ≤ N_dy)
    (hs_bd : S_ref ≤ (s : ℝ) ∧ (s : ℝ) ≤ 6 * S_ref)
    (hmL : M_dy / 2 ≤ (m_L : ℝ) ∧ (m_L : ℝ) ≤ 2 * M_dy)
    (hnR : N_dy / 2 ≤ (n_R : ℝ) ∧ (n_R : ℝ) ≤ 2 * N_dy) :
    let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff)
    (∫ η : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
      ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
        crossCuspExp ((η - ζ) * Real.log ((s : ℝ) / S_ref)) *
        crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
        crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) *
        geom 1 s ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R) =
    ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
      (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
        𝓕 (dispPhiS : ℝ → ℂ) (y₀ / (4 * (((s : ℝ) / S_ref) * ((u₁ : ℝ) / U_eff) / ((m_L : ℝ) / M_dy)))) *
        kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) := by
  intro X_geom
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hmL_pos : (0 : ℝ) < (m_L : ℝ) := by linarith
  have hnR_pos : (0 : ℝ) < (n_R : ℝ) := by linarith
  have hU_pos : 0 < U_eff := by linarith
  have hM_pos : 0 < M_dy := by linarith
  have hN_pos : 0 < N_dy := by linarith
  have hX_pos : 0 < X_geom := by dsimp only [X_geom]; positivity
  set C_max : ℕ := ⌈2000 * U_eff⌉₊
  have hinner_ζ : ∀ η : ℝ,
      (∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
        crossCuspExp ((η - ζ) * Real.log ((s : ℝ) / S_ref)) *
        crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
        crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) *
        geom 1 s ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R) =
      ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
        (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
          crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
          crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
          crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
          kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) := by
    intro η
    have hrew_g : ∀ ζ : ℝ,
        𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
          crossCuspExp ((η - ζ) * Real.log ((s : ℝ) / S_ref)) *
          crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
          crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) *
          geom 1 s ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R =
        ∑ c ∈ Finset.Icc 1 C_max,
          (crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            (kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)) / X_geom)) : ℂ) *
            kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ)) *
          (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ * crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff))) := by
      intro ζ
      rw [geom_kuzPhiLog_eq_finset_sum_gen hs hU hSref hM hN hs_bd hmL hnR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hc).1
      set w_c : ℝ := 4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)
      have hw_ratio : w_c / X_geom =
          Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) / (((s : ℝ) / S_ref) * ((c : ℝ) / U_eff)) := by
        dsimp only [w_c, X_geom]
        have hsqrt : Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy) =
            Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) := by
          rw [← Real.sqrt_div (by positivity), mul_div_mul_comm]
        have hsr : 0 < Real.sqrt (M_dy * N_dy) := by positivity
        push_cast
        calc (4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s : ℝ) * (c : ℝ))) /
              (4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff))
            = (Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy)) /
                (((s : ℝ) / S_ref) * ((c : ℝ) / U_eff)) := by
              field_simp [Real.pi_pos.ne', hs_pos.ne', hc_pos.ne', hSref.ne', hU_pos.ne', hsr.ne']
          _ = _ := by rw [hsqrt]
      have hlog_w : Real.log (w_c / X_geom) =
          (1 / 2 : ℝ) * Real.log ((m_L : ℝ) / M_dy) + (1 / 2 : ℝ) * Real.log ((n_R : ℝ) / N_dy) -
            Real.log ((s : ℝ) / S_ref) - Real.log ((c : ℝ) / U_eff) := by
        rw [hw_ratio, Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
        ring
      have hphase :
          crossCuspExp ((η - ζ) * Real.log ((s : ℝ) / S_ref)) *
          crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
          crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) *
          crossCuspExp (-ζ * Real.log (w_c / X_geom)) =
          crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
          crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
          crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff)) := by
        simp only [← crossCuspExp_add_eq]; congr 1; rw [hlog_w]; ring
      unfold kuzPhiLog
      calc _ = 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
                (crossCuspExp ((η - ζ) * Real.log ((s : ℝ) / S_ref)) *
                 crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
                 crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) *
                 crossCuspExp (-ζ * Real.log (w_c / X_geom))) *
                ((kuzLogBox (Real.log (w_c / X_geom)) : ℂ) *
                  kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ)) := by ring
        _ = _ := by rw [hphase]; ring
    simp_rw [hrew_g]
    have hint_c : ∀ c ∈ Finset.Icc 1 C_max,
        Integrable (fun ζ : ℝ =>
          (crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            (kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)) / X_geom)) : ℂ) *
            kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ)) *
          (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ * crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff)))) := fun c _ => by
      refine Integrable.const_mul ?_ _
      have hf_cont : Continuous (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ) := by
        have : (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ) = ⇑(𝓕 (dispPhiExpS η) : 𝓢(ℝ, ℂ)) :=
          funext fun ζ => (congrFun (SchwartzMap.fourier_coe (dispPhiExpS η)) ζ).symm
        rw [this]; exact (𝓕 (dispPhiExpS η) : 𝓢(ℝ, ℂ)).continuous
      have hce_cont : Continuous (fun ζ : ℝ => crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff))) := by
        unfold crossCuspExp
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
      refine (integrable_norm_fourier_schwartz (dispPhiExpS η)).mono'
        (hf_cont.mul hce_cont).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ζ => by rw [norm_mul, crossCuspExp_norm, mul_one])
    rw [MeasureTheory.integral_finsetSum _ hint_c]
    have heval_c : ∀ c ∈ Finset.Icc 1 C_max,
        (∫ ζ : ℝ,
          (crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            (kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)) / X_geom)) : ℂ) *
            kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) / (((s * c : ℕ) : ℝ) : ℂ)) *
          (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ * crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff)))) =
        (dispPhi ((c : ℝ) / U_eff) : ℂ) * (((s * c : ℕ) : ℝ) : ℂ)⁻¹ *
          crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
          crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
          crossCuspExp (η * Real.log ((c : ℝ) / U_eff)) *
          kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) := by
      intro c hc
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hc).1
      rw [integral_const_mul, ← dispPhiExpS_eq_fourier_inv η (div_pos hc_pos hU_pos)]
      by_cases hmem : (c : ℝ) / U_eff ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
      · have hbox1 : kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)) / X_geom)) = 1 := by
          apply kuzLogBox_eq_one_of_mem
          set w_c : ℝ := 4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s * c : ℕ) : ℝ)
          have hw_ratio : w_c / X_geom =
              Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) / (((s : ℝ) / S_ref) * ((c : ℝ) / U_eff)) := by
            dsimp only [w_c, X_geom]
            have hsqrt : Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy) =
                Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) := by
              rw [← Real.sqrt_div (by positivity), mul_div_mul_comm]
            have hsr : 0 < Real.sqrt (M_dy * N_dy) := by positivity
            push_cast
            calc (4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / ((s : ℝ) * (c : ℝ))) /
                  (4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff))
                = (Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) / Real.sqrt (M_dy * N_dy)) /
                    (((s : ℝ) / S_ref) * ((c : ℝ) / U_eff)) := by
                  field_simp [Real.pi_pos.ne', hs_pos.ne', hc_pos.ne', hSref.ne', hU_pos.ne', hsr.ne']
              _ = _ := by rw [hsqrt]
          have hm1 : (1 / 2 : ℝ) ≤ (m_L : ℝ) / M_dy := (le_div_iff₀ hM_pos).mpr (by linarith [hmL.1])
          have hm2 : (m_L : ℝ) / M_dy ≤ 2 := (div_le_iff₀ hM_pos).mpr hmL.2
          have hn1 : (1 / 2 : ℝ) ≤ (n_R : ℝ) / N_dy := (le_div_iff₀ hN_pos).mpr (by linarith [hnR.1])
          have hn2 : (n_R : ℝ) / N_dy ≤ 2 := (div_le_iff₀ hN_pos).mpr hnR.2
          have hs1 : (1 : ℝ) ≤ (s : ℝ) / S_ref := (one_le_div hSref).mpr hs_bd.1
          have hs6 : (s : ℝ) / S_ref ≤ 6 := (div_le_iff₀ hSref).mpr hs_bd.2
          constructor
          · have hnum_ge : (1 / 2 : ℝ) ≤ Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) := by
              have hprod : (1 / 4 : ℝ) ≤ ((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy) := by nlinarith
              calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
                _ ≤ _ := Real.sqrt_le_sqrt hprod
            have hden_le : ((s : ℝ) / S_ref) * ((c : ℝ) / U_eff) ≤ 15 := by nlinarith [hmem.2]
            have hr_ge : (1 / 30 : ℝ) ≤ w_c / X_geom := by
              rw [hw_ratio]
              exact (show (1 / 30 : ℝ) = (1 / 2) / 15 by norm_num).trans_le
                (div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le)
            have hexp5 : Real.exp (-5) ≤ (1 / 30 : ℝ) := by
              rw [Real.exp_neg]
              have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
              have h5 : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
              rw [h5, one_div, inv_le_inv₀ (pow_pos (Real.exp_pos 1) 5) (by norm_num)]
              exact (show (30 : ℝ) ≤ 2 ^ (5 : ℕ) by norm_num).trans (pow_le_pow_left₀ (by norm_num) he2 5)
            rw [← Real.log_exp (-5)]
            exact Real.log_le_log (Real.exp_pos _) (hexp5.trans hr_ge)
          · have hnum_le : Real.sqrt (((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy)) ≤ 2 := by
              have hprod : ((m_L : ℝ) / M_dy) * ((n_R : ℝ) / N_dy) ≤ 4 := by nlinarith
              calc Real.sqrt _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hprod
                _ = 2 := by norm_num
            have hden_ge : (1 / 2 : ℝ) ≤ ((s : ℝ) / S_ref) * ((c : ℝ) / U_eff) := by nlinarith [hmem.1]
            have hr_le : w_c / X_geom ≤ 4 := by
              rw [hw_ratio]
              exact (div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge).trans_eq (by norm_num)
            have he5 : (4 : ℝ) ≤ Real.exp 5 := by
              have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
              have h5 : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
              rw [h5]
              exact (show (4 : ℝ) ≤ 2 ^ (5 : ℕ) by norm_num).trans (pow_le_pow_left₀ (by norm_num) he2 5)
            rw [← Real.log_exp 5]
            exact Real.log_le_log (by rw [hw_ratio]; positivity) (hr_le.trans he5)
        rw [hbox1, Complex.ofReal_one, div_eq_mul_inv]; ring
      · rw [dispPhi_eq_zero_of_not_mem hmem, Complex.ofReal_zero]; simp
    rw [Finset.sum_congr rfl heval_c]
    have hfl_le : ⌊3 * U_eff⌋₊ ≤ C_max := by
      dsimp only [C_max]; exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono (by linarith))
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le) fun c hc hnot => ?_
    have hc_gt : ⌊3 * U_eff⌋₊ < c := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have := (Finset.mem_Icc.mp hc).1; omega
    have hgt : (5 / 2 : ℝ) < (c : ℝ) / U_eff := by
      rw [lt_div_iff₀ hU_pos]
      have : 3 * U_eff < (c : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hc_gt)
      linarith
    rw [dispPhi_eq_zero_of_not_mem (fun hm => not_lt_of_ge hm.2 hgt), Complex.ofReal_zero]; ring
  simp_rw [hinner_ζ, Finset.mul_sum]
  have hint_u : ∀ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
      Integrable (fun η : ℝ =>
        𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
            crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
            kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ)))) := fun u₁ _ => by
    have hf_cont : Continuous (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η) := by
      have : (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η) = ⇑(𝓕 (mellinSepS128 y₀) : 𝓢(ℝ, ℂ)) :=
        funext fun η => (congrFun (SchwartzMap.fourier_coe (mellinSepS128 y₀)) η).symm
      rw [this]; exact (𝓕 (mellinSepS128 y₀) : 𝓢(ℝ, ℂ)).continuous
    have hce_c : ∀ a : ℝ, Continuous (fun η : ℝ => crossCuspExp (η * a)) := fun a => by
      unfold crossCuspExp
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
    have hce_n : Continuous (fun η : ℝ => crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy))) := by
      unfold crossCuspExp
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
    set K_c : ℝ := ‖(dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
        kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ))‖
    refine ((integrable_norm_fourier_schwartz (mellinSepS128 y₀)).const_mul K_c).mono' ?_
      (Filter.Eventually.of_forall fun η => ?_)
    · exact ((hf_cont.mul (hce_c _)).mul
        (((((continuous_const.mul continuous_const).mul (hce_c _)).mul hce_n).mul (hce_c _)).mul
          continuous_const)).aestronglyMeasurable
    · have hrew :
          𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
            ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
              crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
              crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
              crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
              kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ))) =
          ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
            kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ))) *
          𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η *
          (crossCuspExp (η * Real.log 4) *
            crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff))) := by ring
      rw [hrew, norm_mul, norm_mul]
      have hcross1 :
          ‖crossCuspExp (η * Real.log 4) *
            crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff))‖ = 1 := by
        simp only [norm_mul, crossCuspExp_norm, mul_one]
      rw [hcross1, mul_one]
  rw [MeasureTheory.integral_finsetSum _ hint_u]
  refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
  have hu1_pos : (0 : ℝ) < (u₁ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hu₁).1
  by_cases hmem : (u₁ : ℝ) / U_eff ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
  · set r_arg : ℝ := 4 * (((s : ℝ) / S_ref) * ((u₁ : ℝ) / U_eff) / ((m_L : ℝ) / M_dy))
    have hr_mem : r_arg ∈ Set.Icc (1 : ℝ) 128 := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) / S_ref := (one_le_div hSref).mpr hs_bd.1
      have hs6 : (s : ℝ) / S_ref ≤ 6 := (div_le_iff₀ hSref).mpr hs_bd.2
      have hm_1 : (1 / 2 : ℝ) ≤ (m_L : ℝ) / M_dy := (le_div_iff₀ hM_pos).mpr (by linarith [hmL.1])
      have hm_2 : (m_L : ℝ) / M_dy ≤ 2 := (div_le_iff₀ hM_pos).mpr hmL.2
      dsimp only [r_arg]
      constructor
      · have hnum : (1 / 2 : ℝ) ≤ ((s : ℝ) / S_ref) * ((u₁ : ℝ) / U_eff) := by nlinarith [hmem.1]
        have hdiv : (1 / 4 : ℝ) ≤ ((s : ℝ) / S_ref) * ((u₁ : ℝ) / U_eff) / ((m_L : ℝ) / M_dy) :=
          (show (1 / 4 : ℝ) = (1 / 2) / 2 by norm_num).trans_le (div_le_div₀ (by positivity) hnum (by positivity) hm_2)
        linarith
      · have hnum : ((s : ℝ) / S_ref) * ((u₁ : ℝ) / U_eff) ≤ 15 := by nlinarith [hmem.2]
        have hdiv : ((s : ℝ) / S_ref) * ((u₁ : ℝ) / U_eff) / ((m_L : ℝ) / M_dy) ≤ 30 :=
          (div_le_div₀ (by norm_num) hnum (by norm_num) hm_1).trans_eq (by norm_num)
        linarith
    have hlog_r : Real.log r_arg =
        Real.log 4 + Real.log ((s : ℝ) / S_ref) + Real.log ((u₁ : ℝ) / U_eff) - Real.log ((m_L : ℝ) / M_dy) := by
      dsimp only [r_arg]
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    have hfun : (fun η : ℝ =>
        𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
            crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
            crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
            crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
            kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ)))) =
        fun η : ℝ =>
          ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
            kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ))) *
          (𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log r_arg)) := by
      funext η
      have hph : crossCuspExp (η * Real.log 4) *
          crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
          crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
          crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) =
          crossCuspExp (η * Real.log r_arg) := by
        simp only [← crossCuspExp_add_eq]; congr 1; rw [hlog_r]; ring
      calc _ = ((dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((s * u₁ : ℕ) : ℝ) : ℂ)⁻¹ *
                  kloostermanSumSafe (s * u₁) (m_L : ℤ) (ε_kuz * (n_R : ℤ))) *
                𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η *
                (crossCuspExp (η * Real.log 4) *
                  crossCuspExp (η * Real.log ((s : ℝ) / S_ref)) *
                  crossCuspExp (-η * Real.log ((m_L : ℝ) / M_dy)) *
                  crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff))) := by ring
        _ = _ := by rw [hph]; ring
    rw [hfun, integral_const_mul, ← mellinSepS128_eq_fourier_inv y₀ hr_mem]; ring
  · rw [dispPhi_eq_zero_of_not_mem hmem, Complex.ofReal_zero]; simp

end MaynardPascadi.Part2DispStage2B
end
