import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage2B3

/-!
`Part2DispStage2B`: Master Stage-2B grouped reduction (`norm_stage2Off2Main_le_of_grouped_geom_bound`),
grouping `g_vv` into half-dyadic residue classes `stage2GSet r_eff V_eff j_G b_G g_0` so `g_vv` stays
INSIDE the Kuznetsov Cauchy–Schwarz block `stage2GeomBlockGrouped` with `(1 + |y₀|)^{-4}` decay.
-/

noncomputable section

namespace MaynardPascadi.Part2DispStage2B

open MeasureTheory Complex
open scoped FourierTransform SchwartzMap Real
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open PascadiTwf.Bilinear
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage1C
open MaynardPascadi.Part2Stage2Smooth
open MaynardPascadi.Part2DispStage2A

private theorem continuous_finset_sum {α ι : Type*} [TopologicalSpace α] {R : Type*}
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R]
    (s : Finset ι) {f : ι → α → R} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem integrable_finsetSum_complex' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-- Half-dyadic residue class of `g_vv ∈ [1, ⌊2 * V_eff⌋₊]` (`G_hi / G_lo ≤ 3 / 2`, `g_vv % r_eff = g_0`). -/
def stage2GSet (r_eff : ℕ) (V_eff : ℝ) (j_G b_G g_0 : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * V_eff⌋₊).filter fun g_vv =>
    2 ^ j_G ≤ g_vv ∧ g_vv < 2 ^ (j_G + 1) ∧
    (if b_G = 0 then 2 * g_vv < 3 * 2 ^ j_G else 3 * 2 ^ j_G ≤ 2 * g_vv) ∧
    g_vv % r_eff = g_0

theorem stage2GSet_props {r_eff j_G b_G g_0 g_vv : ℕ} {V_eff : ℝ}
    (hb : b_G = 0 ∨ b_G = 1) (hg : g_vv ∈ stage2GSet r_eff V_eff j_G b_G g_0) :
    let G_lo : ℝ := if b_G = 0 then (2 : ℝ) ^ j_G else (3 / 2 : ℝ) * (2 : ℝ) ^ j_G
    let G_hi : ℝ := if b_G = 0 then (3 / 2 : ℝ) * (2 : ℝ) ^ j_G else 2 * (2 : ℝ) ^ j_G
    1 ≤ g_vv ∧ g_vv ≤ ⌊2 * V_eff⌋₊ ∧ G_lo ≤ (g_vv : ℝ) ∧ (g_vv : ℝ) ≤ G_hi ∧
      G_hi ≤ (3 / 2 : ℝ) * G_lo ∧ g_vv % r_eff = g_0 := by
  intro G_lo G_hi
  have hf := Finset.mem_filter.mp hg
  have hI := Finset.mem_Icc.mp hf.1
  refine ⟨hI.1, hI.2, ?_, ?_, ?_, hf.2.2.2.2⟩
  · rcases hb with rfl | rfl
    · dsimp only [G_lo]; rw [ite_eq_left rfl]; exact_mod_cast hf.2.1
    · dsimp only [G_lo]; rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      have h3 : 3 * 2 ^ j_G ≤ 2 * g_vv := by simpa using hf.2.2.2.1
      have h3R : (3 : ℝ) * (2 : ℝ) ^ j_G ≤ 2 * (g_vv : ℝ) := by exact_mod_cast h3
      linarith
  · rcases hb with rfl | rfl
    · dsimp only [G_hi]; rw [ite_eq_left rfl]
      have h3 : 2 * g_vv < 3 * 2 ^ j_G := by simpa using hf.2.2.2.1
      have h3R : 2 * (g_vv : ℝ) < (3 : ℝ) * (2 : ℝ) ^ j_G := by exact_mod_cast h3
      linarith
    · dsimp only [G_hi]; rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      have hlt : (g_vv : ℝ) < (2 : ℝ) ^ (j_G + 1) := by exact_mod_cast hf.2.2.1
      rw [pow_succ'] at hlt; linarith
  · rcases hb with rfl | rfl
    · dsimp only [G_lo, G_hi]; simp
    · dsimp only [G_lo, G_hi]; simp only [ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ j_G := by positivity
      linarith

theorem stage2GSet_partition {r_eff : ℕ} (hr : 1 ≤ r_eff) {V_eff : ℝ} (_hV : 1 ≤ V_eff)
    (F : ℕ → ℂ) :
    (∑ g_vv ∈ Finset.Icc 1 ⌊2 * V_eff⌋₊, F g_vv) =
      ∑ j_G ∈ Finset.range (Nat.clog 2 (max 1 ⌊2 * V_eff⌋₊) + 1),
      ∑ b_G ∈ ({(0 : ℕ), 1} : Finset ℕ),
      ∑ g_0 ∈ Finset.range r_eff,
      ∑ g_vv ∈ stage2GSet r_eff V_eff j_G b_G g_0, F g_vv := by
  set J_G : ℕ := Nat.clog 2 (max 1 ⌊2 * V_eff⌋₊)
  set I := Finset.Icc 1 ⌊2 * V_eff⌋₊
  have hpart_g0 : ∀ j_G b_G : ℕ,
      (∑ g_0 ∈ Finset.range r_eff, ∑ g_vv ∈ stage2GSet r_eff V_eff j_G b_G g_0, F g_vv) =
      ∑ g_vv ∈ I.filter (fun g_vv => 2 ^ j_G ≤ g_vv ∧ g_vv < 2 ^ (j_G + 1) ∧
          (if b_G = 0 then 2 * g_vv < 3 * 2 ^ j_G else 3 * 2 ^ j_G ≤ 2 * g_vv)), F g_vv := by
    intro j_G b_G
    have hstep : ∀ g_0 ∈ Finset.range r_eff,
        stage2GSet r_eff V_eff j_G b_G g_0 =
        (I.filter (fun g_vv => 2 ^ j_G ≤ g_vv ∧ g_vv < 2 ^ (j_G + 1) ∧
          (if b_G = 0 then 2 * g_vv < 3 * 2 ^ j_G else 3 * 2 ^ j_G ≤ 2 * g_vv))).filter
          (fun g_vv => g_vv % r_eff = g_0) := fun g_0 _ => by
      ext g_vv; simp only [stage2GSet, I, Finset.mem_filter, and_assoc]
    rw [Finset.sum_congr rfl fun g_0 hg_0 => by rw [hstep g_0 hg_0]]
    exact Finset.sum_fiberwise_of_maps_to (fun g_vv _ => Finset.mem_range.mpr (Nat.mod_lt g_vv hr)) F
  simp_rw [hpart_g0]
  have hpart_b : ∀ j_G : ℕ,
      (∑ b_G ∈ ({(0 : ℕ), 1} : Finset ℕ),
        ∑ g_vv ∈ I.filter (fun g_vv => 2 ^ j_G ≤ g_vv ∧ g_vv < 2 ^ (j_G + 1) ∧
          (if b_G = 0 then 2 * g_vv < 3 * 2 ^ j_G else 3 * 2 ^ j_G ≤ 2 * g_vv)), F g_vv) =
      ∑ g_vv ∈ I.filter (fun g_vv => 2 ^ j_G ≤ g_vv ∧ g_vv < 2 ^ (j_G + 1)), F g_vv := by
    intro j_G
    have hpair : ({(0 : ℕ), 1} : Finset ℕ) = insert 0 {1} := rfl
    rw [hpair, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
    have h0 : I.filter (fun g_vv => 2 ^ j_G ≤ g_vv ∧ g_vv < 2 ^ (j_G + 1) ∧
          (if (0 : ℕ) = 0 then 2 * g_vv < 3 * 2 ^ j_G else 3 * 2 ^ j_G ≤ 2 * g_vv)) =
        (I.filter (fun g_vv => 2 ^ j_G ≤ g_vv ∧ g_vv < 2 ^ (j_G + 1))).filter
          (fun g_vv => 2 * g_vv < 3 * 2 ^ j_G) := by
      ext g_vv; simp [Finset.mem_filter, and_assoc]
    have h1 : I.filter (fun g_vv => 2 ^ j_G ≤ g_vv ∧ g_vv < 2 ^ (j_G + 1) ∧
          (if (1 : ℕ) = 0 then 2 * g_vv < 3 * 2 ^ j_G else 3 * 2 ^ j_G ≤ 2 * g_vv)) =
        (I.filter (fun g_vv => 2 ^ j_G ≤ g_vv ∧ g_vv < 2 ^ (j_G + 1))).filter
          (fun g_vv => ¬ (2 * g_vv < 3 * 2 ^ j_G)) := by
      ext g_vv; simp [Finset.mem_filter, and_assoc, not_lt]
    rw [h0, h1, Finset.sum_filter_add_sum_filter_not]
  simp_rw [hpart_b]
  have hpart_j :
      (∑ j_G ∈ Finset.range (J_G + 1),
        ∑ g_vv ∈ I.filter (fun g_vv => 2 ^ j_G ≤ g_vv ∧ g_vv < 2 ^ (j_G + 1)), F g_vv) =
      ∑ g_vv ∈ I, F g_vv := by
    have hfib : ∀ j_G ∈ Finset.range (J_G + 1),
        I.filter (fun g_vv => 2 ^ j_G ≤ g_vv ∧ g_vv < 2 ^ (j_G + 1)) =
        I.filter (fun g_vv => Nat.log 2 g_vv = j_G) := fun j_G _ => by
      ext g_vv
      simp only [Finset.mem_filter]
      refine and_congr_right fun hmem => ?_
      have hg1 : 1 ≤ g_vv := (Finset.mem_Icc.mp hmem).1
      constructor
      · rintro ⟨hlo, hhi⟩
        exact Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩) |>.mpr ⟨hlo, hhi⟩
      · intro hEq
        subst hEq
        exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) g_vv⟩
    rw [Finset.sum_congr rfl fun j_G hj => by rw [hfib j_G hj]]
    refine Finset.sum_fiberwise_of_maps_to (fun g_vv hg => ?_) F
    have hI' := Finset.mem_Icc.mp hg
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    have hle : g_vv ≤ max 1 ⌊2 * V_eff⌋₊ := hI'.2.trans (le_max_right _ _)
    calc Nat.log 2 g_vv ≤ Nat.log 2 (max 1 ⌊2 * V_eff⌋₊) := Nat.log_mono_right hle
      _ ≤ Nat.clog 2 (max 1 ⌊2 * V_eff⌋₊) := Nat.log_le_clog 2 _
  exact hpart_j.symm

set_option maxHeartbeats 1200000 in
private theorem stage2Off2Main_block_eval_gen
    {J_M J_N : ℕ} {s_r : ℤ} {r_eff g_k r' g_kv g_vv : ℕ} {b_0 : ℤ}
    {a' s_h s_a : ℤ} {B ξ U_eff V_eff K_j S_ref : ℝ}
    {V₁set : Finset ℕ} {c_V : ℕ → ℂ}
    (hg_k : 1 ≤ g_k) (hr' : 1 ≤ r') (hg_kv : 1 ≤ g_kv) (hg_vv : 1 ≤ g_vv)
    (hU1 : 1 ≤ U_eff) (hV1 : 1 ≤ V_eff) (hB1 : 1 ≤ B) (hSref : 0 < S_ref)
    (hV₁ : ∀ v ∈ V₁set, V_eff ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V_eff)
    (hs_bd : ∀ p ∈ stage2Pairs V₁set V_eff g_vv,
      S_ref ≤ ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) ∧
      ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) ≤ 6 * S_ref) :
    let Pairs := stage2Pairs V₁set V_eff g_vv
    let g_tot := g_k * g_kv * g_vv
    ∀ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ), ∀ j_M ∈ Finset.range (J_M + 1),
    ∀ s_n ∈ ({(1 : ℤ), -1} : Finset ℤ), ∀ j_N ∈ Finset.range (J_N + 1),
      let M_dy : ℝ := (2 : ℝ) ^ j_M
      let N_dy : ℝ := (2 : ℝ) ^ j_N
      let W₁ : ℝ → ℂ := if s_n = 1 then stage2WeightB B ξ else fun x => starRingEnd ℂ (stage2WeightB B ξ x)
      let W₂ : ℝ → ℂ := if s_n = 1 then (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) else stage2WeightB B ξ
      let ε_kuz : ℤ := -s_m * s_h * s_a * s_n
      let y₀ : ℝ := 4 * ((-s_r * s_m : ℤ) : ℝ) * M_dy * (K_j / (r' : ℝ)) / (S_ref * U_eff)
      let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff)
      (∫ η : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
        ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
          stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
            (fun p =>
              (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
               else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
              crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))) =
      (∑ p ∈ Pairs,
        (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
         else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
        ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
          ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
            (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
            crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
            (bilDiffCoeff (fun t => (dyadicBump t : ℂ)) W₁ W₂ B N_dy 0 0 a'.natAbs p.1 p.2 n_R) *
            ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
              let Q_mod := g_tot * p.1 * p.2 * u₁
              (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                kloostermanSumSafe Q_mod (m_L : ℤ) (ε_kuz * (n_R : ℤ))) ∧
      Integrable (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
        ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
          stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
            (fun p =>
              (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
               else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
              crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))) ∧
      (∀ η : ℝ, Integrable (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
        stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
          (fun p =>
            (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
             else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
            crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref))))) := by
  intro Pairs g_tot s_m _ j_M _ s_n _ j_N _ M_dy N_dy W₁ W₂ ε_kuz y₀ X_geom
  have hg_tot_pos : 1 ≤ g_tot := Nat.mul_pos (Nat.mul_pos hg_k hg_kv) hg_vv
  have hM1 : 1 ≤ M_dy := one_le_pow₀ (by norm_num)
  have hN1 : 1 ≤ N_dy := one_le_pow₀ (by norm_num)
  have hMpos : 0 < M_dy := by linarith
  have hNpos : 0 < N_dy := by linarith
  set S_trip := (Pairs ×ˢ (Finset.Icc 1 ⌊2 * M_dy⌋₊ ×ˢ Finset.Icc 1 ⌊2 * N_dy⌋₊)).filter fun x =>
    M_dy / 2 ≤ (x.2.1 : ℝ) ∧ N_dy / 2 ≤ (x.2.2 : ℝ)
  let α0 (p : ℕ × ℕ) : ℂ :=
    if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
    else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))
  let b0 (p : ℕ × ℕ) (n_R : ℕ) : ℂ :=
    bilDiffCoeff (fun t => (dyadicBump t : ℂ)) W₁ W₂ B N_dy 0 0 a'.natAbs p.1 p.2 n_R
  have hbil_factor : ∀ (p : ℕ × ℕ) (n_R : ℕ) (ζ : ℝ), N_dy / 2 ≤ (n_R : ℝ) →
      bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 a'.natAbs p.1 p.2 n_R =
      crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) *
        crossCuspExp (-(ζ / 2) * Real.log 2) * b0 p n_R := fun p n_R ζ hn_lo => by
    dsimp only [b0, bilDiffCoeff, stage2WeightUnit]
    have hu : uSafe ((n_R : ℝ) / N_dy) = (n_R : ℝ) / N_dy :=
      uSafe_eq_of_ge ((le_div_iff₀ hNpos).mpr (by linarith))
    have hpos : (0 : ℝ) < (n_R : ℝ) / N_dy := div_pos (by linarith) hNpos
    rw [hu, Real.log_div hpos.ne' (by norm_num)]
    have harg : -(-ζ / 2) * (Real.log ((n_R : ℝ) / N_dy) - Real.log 2) =
        (ζ / 2) * Real.log ((n_R : ℝ) / N_dy) + -(ζ / 2) * Real.log 2 := by ring
    rw [harg, crossCuspExp_add_eq]; ring
  have hwtM_factor : ∀ (m_L : ℕ) (η ζ : ℝ), M_dy / 2 ≤ (m_L : ℝ) →
      stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) =
      (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
        crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
        crossCuspExp ((η - ζ / 2) * Real.log 2) := fun m_L η ζ hm_lo => by
    unfold stage2WeightB stage2WeightUnit
    have hu : uSafe ((m_L : ℝ) / M_dy) = (m_L : ℝ) / M_dy :=
      uSafe_eq_of_ge ((le_div_iff₀ hMpos).mpr (by linarith))
    have hpos : (0 : ℝ) < (m_L : ℝ) / M_dy := div_pos (by linarith) hMpos
    rw [hu, Real.log_div hpos.ne' (by norm_num)]
    have harg : -(η - ζ / 2) * (Real.log ((m_L : ℝ) / M_dy) - Real.log 2) =
        (ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy) + (η - ζ / 2) * Real.log 2 := by ring
    rw [harg, crossCuspExp_add_eq]; ring
  have hblk_eq : ∀ η ζ : ℝ,
      𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
        stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
          (fun p => α0 p * crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref))) =
      ∑ x ∈ S_trip,
        (α0 x.1 * (dyadicBump ((x.2.1 : ℝ) / M_dy) : ℂ) *
          crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (x.2.1 : ℝ)) / (r_eff : ℝ)) * b0 x.1 x.2.2) *
        (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
          crossCuspExp ((η - ζ) * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
          crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy)) *
          crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy)) *
          geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz
            (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2) := by
    intro η ζ
    unfold stage2GeomBlock
    dsimp only [S_trip]
    rw [Finset.sum_filter, Finset.sum_product, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m_L _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n_R _ => ?_
    by_cases hlo : M_dy / 2 ≤ (m_L : ℝ) ∧ N_dy / 2 ≤ (n_R : ℝ)
    · rw [ite_eq_left hlo, hbil_factor p n_R ζ hlo.2, hwtM_factor m_L η ζ hlo.1]
      have hlog2_1 : crossCuspExp ((ζ - η) * Real.log 2) *
          crossCuspExp ((η - ζ / 2) * Real.log 2) *
          crossCuspExp (-(ζ / 2) * Real.log 2) = 1 := by
        rw [← crossCuspExp_add_eq, ← crossCuspExp_add_eq]
        have h0 : (ζ - η) * Real.log 2 + (η - ζ / 2) * Real.log 2 + -(ζ / 2) * Real.log 2 = 0 := by ring
        rw [h0, crossCuspExp_zero]
      linear_combination
        (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
          (α0 p * crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref))) *
          (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
          crossCuspExp ((ζ / 2 - η) * Real.log ((m_L : ℝ) / M_dy)) *
          crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
          crossCuspExp ((ζ / 2) * Real.log ((n_R : ℝ) / N_dy)) * b0 p n_R *
          geom 1 (g_tot * p.1 * p.2) ε_kuz
            (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R) * hlog2_1
    · rw [ite_eq_right hlo]
      have h0 : dyadicBump ((m_L : ℝ) / M_dy) = 0 ∨ dyadicBump ((n_R : ℝ) / N_dy) = 0 := by
        by_cases h1 : M_dy / 2 ≤ (m_L : ℝ)
        · right
          have h2 : (n_R : ℝ) < N_dy / 2 := by by_contra hge; exact hlo ⟨h1, not_lt.mp hge⟩
          exact dyadicBump_eq_zero_of_not_mem fun hm => not_lt_of_ge ((le_div_iff₀ hNpos).mp hm.1) (by linarith)
        · left
          have h2 : (m_L : ℝ) < M_dy / 2 := lt_of_not_ge h1
          exact dyadicBump_eq_zero_of_not_mem fun hm => not_lt_of_ge ((le_div_iff₀ hMpos).mp hm.1) (by linarith)
      rcases h0 with hm0 | hn0
      · unfold stage2WeightB stage2WeightUnit; rw [hm0, Complex.ofReal_zero]; ring
      · unfold bilDiffCoeff stage2WeightUnit; rw [hn0, Complex.ofReal_zero]; ring
  have hint_ζ_x : ∀ η : ℝ, ∀ x ∈ S_trip,
      Integrable (fun ζ : ℝ =>
        (α0 x.1 * (dyadicBump ((x.2.1 : ℝ) / M_dy) : ℂ) *
          crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (x.2.1 : ℝ)) / (r_eff : ℝ)) * b0 x.1 x.2.2) *
        (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
          crossCuspExp ((η - ζ) * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
          crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy)) *
          crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy)) *
          geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz
            (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2)) := by
    intro η x hx
    refine Integrable.const_mul ?_ _
    have hxf := Finset.mem_filter.mp hx
    have hxp := Finset.mem_product.mp hxf.1
    have hxm := Finset.mem_product.mp hxp.2
    have hpp := stage2Pairs_props hg_vv hV1 hV₁ x.1 hxp.1
    have hsx := hs_bd x.1 hxp.1
    have hs_pos : 1 ≤ g_tot * x.1.1 * x.1.2 :=
      Nat.mul_pos (Nat.mul_pos hg_tot_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 _) hpp.1)))
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 _) hpp.2.2.1))
    have hmL_p : M_dy / 2 ≤ (x.2.1 : ℝ) ∧ (x.2.1 : ℝ) ≤ 2 * M_dy :=
      ⟨hxf.2.1, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hxm.1).2⟩
    have hnR_p : N_dy / 2 ≤ (x.2.2 : ℝ) ∧ (x.2.2 : ℝ) ≤ 2 * N_dy :=
      ⟨hxf.2.2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hxm.2).2⟩
    have hrew_g : ∀ ζ : ℝ,
        geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2 =
        ∑ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊,
          kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
            ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ)) / X_geom)) *
          kloostermanSumSafe (g_tot * x.1.1 * x.1.2 * c) (x.2.1 : ℤ) (ε_kuz * (x.2.2 : ℤ)) /
          (((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) : ℂ) := fun ζ =>
      geom_kuzPhiLog_eq_finset_sum_gen hs_pos hU1 hSref hM1 hN1 hsx hmL_p hnR_p
    have hcont_f : Continuous (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ) := by
      have : (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ) = ⇑(𝓕 (dispPhiExpS η) : 𝓢(ℝ, ℂ)) :=
        funext fun ζ => (congrFun (SchwartzMap.fourier_coe (dispPhiExpS η)) ζ).symm
      rw [this]; exact (𝓕 (dispPhiExpS η) : 𝓢(ℝ, ℂ)).continuous
    have hcont_g : Continuous (fun ζ : ℝ =>
        geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2) := by
      simp_rw [hrew_g]
      refine continuous_finset_sum _ fun c _ => ?_
      unfold kuzPhiLog crossCuspExp
      exact ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (by fun_prop))))).mul continuous_const).div_const _
    have hbd_g : ∀ ζ : ℝ, ‖geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz
        (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2‖ ≤ (⌈2000 * U_eff⌉₊ : ℝ) := fun ζ => by
      rw [hrew_g ζ]
      refine (norm_sum_le _ _).trans ?_
      have hce : ∀ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊,
          ‖kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
            ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ)) / X_geom)) *
            kloostermanSumSafe (g_tot * x.1.1 * x.1.2 * c) (x.2.1 : ℤ) (ε_kuz * (x.2.2 : ℤ)) /
            (((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) : ℂ)‖ ≤ 1 := by
        intro c hc
        have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
        have hsc_pos : (0 : ℝ) < ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) := by positivity
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, div_le_one hsc_pos]
        have hk1 : ‖kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
            ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ)) / X_geom))‖ ≤ 1 := by
          unfold kuzPhiLog kuzLogBox
          rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
          exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_mul hk1 (norm_kloostermanSumSafe_le _ _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      refine (Finset.sum_le_sum hce).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    have hce_c : ∀ a : ℝ, Continuous (fun ζ : ℝ => crossCuspExp ((η - ζ) * a)) := fun a => by
      unfold crossCuspExp; exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
    have hce_m : Continuous (fun ζ : ℝ => crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy))) := by
      unfold crossCuspExp; exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
    have hce_n : Continuous (fun ζ : ℝ => crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy))) := by
      unfold crossCuspExp; exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
    refine ((integrable_norm_fourier_schwartz (dispPhiExpS η)).const_mul (⌈2000 * U_eff⌉₊ : ℝ)).mono'
      ((((hcont_f.mul (hce_c _)).mul hce_m).mul hce_n).mul hcont_g).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      crossCuspExp_norm, crossCuspExp_norm, crossCuspExp_norm,
      mul_one, mul_one, mul_one, mul_comm (⌈2000 * U_eff⌉₊ : ℝ)]
    exact mul_le_mul_of_nonneg_left (hbd_g ζ) (norm_nonneg _)
  have hint_ζ_full : ∀ η : ℝ, Integrable (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
      stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
        (fun p => α0 p * crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))) := fun η => by
    have heq : (fun ζ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
        stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
          (fun p => α0 p * crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))) =
        fun ζ => ∑ x ∈ S_trip,
          (α0 x.1 * (dyadicBump ((x.2.1 : ℝ) / M_dy) : ℂ) *
            crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (x.2.1 : ℝ)) / (r_eff : ℝ)) * b0 x.1 x.2.2) *
          (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            crossCuspExp ((η - ζ) * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
            crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy)) *
            crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy)) *
            geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz
              (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2) := funext fun ζ => hblk_eq η ζ
    rw [heq]; exact integrable_finsetSum_complex' S_trip _ (hint_ζ_x η)
  have hstep_ζ : ∀ η : ℝ,
      𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
        ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
          stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
            (fun p => α0 p * crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref))) =
      ∑ x ∈ S_trip,
        (α0 x.1 * (dyadicBump ((x.2.1 : ℝ) / M_dy) : ℂ) *
          crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (x.2.1 : ℝ)) / (r_eff : ℝ)) * b0 x.1 x.2.2) *
        (𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            crossCuspExp ((η - ζ) * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
            crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy)) *
            crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy)) *
            geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz
              (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2) := by
    intro η
    simp_rw [hblk_eq η]
    rw [MeasureTheory.integral_finsetSum _ (hint_ζ_x η), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul]; ring
  have hint_η_x : ∀ x ∈ S_trip,
      Integrable (fun η : ℝ =>
        (α0 x.1 * (dyadicBump ((x.2.1 : ℝ) / M_dy) : ℂ) *
          crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (x.2.1 : ℝ)) / (r_eff : ℝ)) * b0 x.1 x.2.2) *
        (𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            crossCuspExp ((η - ζ) * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
            crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy)) *
            crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy)) *
            geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz
              (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2)) := by
    intro x hx
    refine Integrable.const_mul ?_ _
    have hxf := Finset.mem_filter.mp hx
    have hxp := Finset.mem_product.mp hxf.1
    have hxm := Finset.mem_product.mp hxp.2
    have hpp := stage2Pairs_props hg_vv hV1 hV₁ x.1 hxp.1
    have hsx := hs_bd x.1 hxp.1
    have hs_pos : 1 ≤ g_tot * x.1.1 * x.1.2 :=
      Nat.mul_pos (Nat.mul_pos hg_tot_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 _) hpp.1)))
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 _) hpp.2.2.1))
    have hmL_p : M_dy / 2 ≤ (x.2.1 : ℝ) ∧ (x.2.1 : ℝ) ≤ 2 * M_dy :=
      ⟨hxf.2.1, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hxm.1).2⟩
    have hnR_p : N_dy / 2 ≤ (x.2.2 : ℝ) ∧ (x.2.2 : ℝ) ≤ 2 * N_dy :=
      ⟨hxf.2.2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hxm.2).2⟩
    have hinner_eq : ∀ η : ℝ,
        (∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
          crossCuspExp ((η - ζ) * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
          crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy)) *
          crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy)) *
          geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz
            (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2) =
        ∑ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊,
          (crossCuspExp (η * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
            crossCuspExp (-η * Real.log ((x.2.1 : ℝ) / M_dy)) *
            (kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
              ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ)) / X_geom)) : ℂ) *
            kloostermanSumSafe (g_tot * x.1.1 * x.1.2 * c) (x.2.1 : ℤ) (ε_kuz * (x.2.2 : ℤ)) /
            (((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) : ℂ)) *
          ((dispPhi ((c : ℝ) / U_eff) : ℂ) * crossCuspExp (η * Real.log ((c : ℝ) / U_eff))) := by
      intro η
      have hrew_g : ∀ ζ : ℝ,
          𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            crossCuspExp ((η - ζ) * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
            crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy)) *
            crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy)) *
            geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz
              (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2 =
          ∑ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊,
            (crossCuspExp (η * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
              crossCuspExp (-η * Real.log ((x.2.1 : ℝ) / M_dy)) *
              (kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
                ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ)) / X_geom)) : ℂ) *
              kloostermanSumSafe (g_tot * x.1.1 * x.1.2 * c) (x.2.1 : ℤ) (ε_kuz * (x.2.2 : ℤ)) /
              (((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) : ℂ)) *
            (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ * crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff))) := by
        intro ζ
        rw [geom_kuzPhiLog_eq_finset_sum_gen hs_pos hU1 hSref hM1 hN1 hsx hmL_p hnR_p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hc).1
        have hsR : (0 : ℝ) < ((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) := by positivity
        have hmLp : (0 : ℝ) < (x.2.1 : ℝ) := by linarith [hmL_p.1]
        have hnRp : (0 : ℝ) < (x.2.2 : ℝ) := by linarith [hnR_p.1]
        have hUpos : 0 < U_eff := by linarith
        have hsr : 0 < Real.sqrt (M_dy * N_dy) := by positivity
        set w_c : ℝ := 4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
          ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ)
        have hw_ratio : w_c / X_geom =
            (Real.sqrt (((x.2.1 : ℝ) / M_dy) * ((x.2.2 : ℝ) / N_dy))) /
              ((((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref) * ((c : ℝ) / U_eff)) := by
          dsimp only [w_c, X_geom]
          have hsqrt : Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) / Real.sqrt (M_dy * N_dy) =
              Real.sqrt (((x.2.1 : ℝ) / M_dy) * ((x.2.2 : ℝ) / N_dy)) := by
            rw [← Real.sqrt_div (by positivity), mul_div_mul_comm]
          have hsc_cast : ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) =
              ((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) * (c : ℝ) := by exact_mod_cast rfl
          rw [hsc_cast]
          calc (4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
                (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) * (c : ℝ))) /
                (4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff))
              = (Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) / Real.sqrt (M_dy * N_dy)) /
                  ((((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref) * ((c : ℝ) / U_eff)) := by
                field_simp [Real.pi_pos.ne', hsR.ne', hc_pos.ne', hSref.ne', hUpos.ne', hsr.ne']
            _ = _ := by rw [hsqrt]
        have hlog_w : Real.log (w_c / X_geom) =
            (1 / 2 : ℝ) * Real.log ((x.2.1 : ℝ) / M_dy) + (1 / 2 : ℝ) * Real.log ((x.2.2 : ℝ) / N_dy) -
              Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref) - Real.log ((c : ℝ) / U_eff) := by
          rw [hw_ratio, Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
          ring
        have hphase :
            crossCuspExp ((η - ζ) * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
              crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy)) *
              crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy)) *
              crossCuspExp (-ζ * Real.log (w_c / X_geom)) =
            crossCuspExp (η * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
              crossCuspExp (-η * Real.log ((x.2.1 : ℝ) / M_dy)) *
              crossCuspExp (ζ * Real.log ((c : ℝ) / U_eff)) := by
          simp only [← crossCuspExp_add_eq]; congr 1; rw [hlog_w]; ring
        unfold kuzPhiLog
        calc _ = (𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
                  ((kuzLogBox (Real.log (w_c / X_geom)) : ℂ) *
                    kloostermanSumSafe (g_tot * x.1.1 * x.1.2 * c) (x.2.1 : ℤ) (ε_kuz * (x.2.2 : ℤ)) /
                    (((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) : ℂ))) *
                  (crossCuspExp ((η - ζ) * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
                    crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy)) *
                    crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy)) *
                    crossCuspExp (-ζ * Real.log (w_c / X_geom))) := by ring
          _ = _ := by rw [hphase]; ring
      simp_rw [hrew_g]
      have hint_fc : ∀ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊,
          Integrable (fun ζ : ℝ =>
            (crossCuspExp (η * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
              crossCuspExp (-η * Real.log ((x.2.1 : ℝ) / M_dy)) *
              (kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
                ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ)) / X_geom)) : ℂ) *
              kloostermanSumSafe (g_tot * x.1.1 * x.1.2 * c) (x.2.1 : ℤ) (ε_kuz * (x.2.2 : ℤ)) /
              (((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) : ℂ)) *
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
      rw [MeasureTheory.integral_finsetSum _ hint_fc]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hc).1
      rw [integral_const_mul, ← dispPhiExpS_eq_fourier_inv η (div_pos hc_pos (by linarith))]
    simp_rw [hinner_eq]
    have hf_cont : Continuous (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η) := by
      have : (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η) = ⇑(𝓕 (mellinSepS128 y₀) : 𝓢(ℝ, ℂ)) :=
        funext fun η => (congrFun (SchwartzMap.fourier_coe (mellinSepS128 y₀)) η).symm
      rw [this]; exact (𝓕 (mellinSepS128 y₀) : 𝓢(ℝ, ℂ)).continuous
    have hce_c : ∀ a : ℝ, Continuous (fun η : ℝ => crossCuspExp (η * a)) := fun a => by
      unfold crossCuspExp
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
    have hce_n : Continuous (fun η : ℝ => crossCuspExp (-η * Real.log ((x.2.1 : ℝ) / M_dy))) := by
      unfold crossCuspExp
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
    have hcont_sum : Continuous (fun η : ℝ => ∑ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊,
        (crossCuspExp (η * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
          crossCuspExp (-η * Real.log ((x.2.1 : ℝ) / M_dy)) *
          (kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
            ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ)) / X_geom)) : ℂ) *
          kloostermanSumSafe (g_tot * x.1.1 * x.1.2 * c) (x.2.1 : ℤ) (ε_kuz * (x.2.2 : ℤ)) /
          (((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) : ℂ)) *
        ((dispPhi ((c : ℝ) / U_eff) : ℂ) * crossCuspExp (η * Real.log ((c : ℝ) / U_eff)))) :=
      continuous_finset_sum _ fun c _ =>
        (((((hce_c _).mul hce_n).mul continuous_const).mul continuous_const).div_const _).mul
          (continuous_const.mul (hce_c _))
    refine ((integrable_norm_fourier_schwartz (mellinSepS128 y₀)).const_mul (⌈2000 * U_eff⌉₊ : ℝ)).mono'
      ((hf_cont.mul (hce_c _)).mul hcont_sum).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => ?_)
    rw [norm_mul, norm_mul, crossCuspExp_norm, mul_one, mul_comm (⌈2000 * U_eff⌉₊ : ℝ)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    have hce : ∀ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊,
        ‖(crossCuspExp (η * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
          crossCuspExp (-η * Real.log ((x.2.1 : ℝ) / M_dy)) *
          (kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
            ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ)) / X_geom)) : ℂ) *
          kloostermanSumSafe (g_tot * x.1.1 * x.1.2 * c) (x.2.1 : ℤ) (ε_kuz * (x.2.2 : ℤ)) /
          (((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) : ℂ)) *
        ((dispPhi ((c : ℝ) / U_eff) : ℂ) * crossCuspExp (η * Real.log ((c : ℝ) / U_eff)))‖ ≤ 1 := by
      intro c hc
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      have hsc_pos : (0 : ℝ) < ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) := by positivity
      rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
        crossCuspExp_norm, crossCuspExp_norm, crossCuspExp_norm,
        Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsc_pos,
        one_mul, one_mul, mul_one]
      have hbox1 : |kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
          ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ)) / X_geom))| ≤ 1 := by
        unfold kuzLogBox
        rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
        exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hd1 : |dispPhi ((c : ℝ) / U_eff)| ≤ 1 := by
        rw [abs_of_nonneg (dispPhi_nonneg _)]; exact dispPhi_le_one _
      have hdiv1 : |kuzLogBox (Real.log ((4 * Real.pi * Real.sqrt ((x.2.1 : ℝ) * (x.2.2 : ℝ)) /
          ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ)) / X_geom))| *
          ‖kloostermanSumSafe (g_tot * x.1.1 * x.1.2 * c) (x.2.1 : ℤ) (ε_kuz * (x.2.2 : ℤ))‖ /
          ((g_tot * x.1.1 * x.1.2 * c : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hsc_pos]
        exact (mul_le_mul hbox1 (norm_kloostermanSumSafe_le _ _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul hdiv1 hd1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    refine (Finset.sum_le_sum hce).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
  have heq_η_full : (fun η => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
      ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
        stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
          (fun p => α0 p * crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))) =
      fun η => ∑ x ∈ S_trip,
        (α0 x.1 * (dyadicBump ((x.2.1 : ℝ) / M_dy) : ℂ) *
          crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (x.2.1 : ℝ)) / (r_eff : ℝ)) * b0 x.1 x.2.2) *
        (𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            crossCuspExp ((η - ζ) * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
            crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy)) *
            crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy)) *
            geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz
              (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2) := funext fun η => hstep_ζ η
  have hint_η_full : Integrable (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
      ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
        stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
          (fun p => α0 p * crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))) := by
    rw [heq_η_full]; exact integrable_finsetSum_complex' S_trip _ hint_η_x
  refine ⟨?_, hint_η_full, hint_ζ_full⟩
  rw [heq_η_full, MeasureTheory.integral_finsetSum _ hint_η_x]
  have heval_x : ∀ x ∈ S_trip,
      (∫ η : ℝ,
        (α0 x.1 * (dyadicBump ((x.2.1 : ℝ) / M_dy) : ℂ) *
          crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (x.2.1 : ℝ)) / (r_eff : ℝ)) * b0 x.1 x.2.2) *
        (𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            crossCuspExp ((η - ζ) * Real.log (((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref)) *
            crossCuspExp ((ζ / 2 - η) * Real.log ((x.2.1 : ℝ) / M_dy)) *
            crossCuspExp ((ζ / 2) * Real.log ((x.2.2 : ℝ) / N_dy)) *
            geom 1 (g_tot * x.1.1 * x.1.2) ε_kuz
              (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) x.2.1 x.2.2)) =
      (α0 x.1 * (dyadicBump ((x.2.1 : ℝ) / M_dy) : ℂ) *
        crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (x.2.1 : ℝ)) / (r_eff : ℝ)) * b0 x.1 x.2.2) *
      ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
        let Q_mod := g_tot * x.1.1 * x.1.2 * u₁
        (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
          𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (x.2.1 : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
          kloostermanSumSafe Q_mod (x.2.1 : ℤ) (ε_kuz * (x.2.2 : ℤ)) := by
    intro x hx
    have hxf := Finset.mem_filter.mp hx
    have hxp := Finset.mem_product.mp hxf.1
    have hxm := Finset.mem_product.mp hxp.2
    have hpp := stage2Pairs_props hg_vv hV1 hV₁ x.1 hxp.1
    have hsx := hs_bd x.1 hxp.1
    have hs_pos : 1 ≤ g_tot * x.1.1 * x.1.2 :=
      Nat.mul_pos (Nat.mul_pos hg_tot_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 _) hpp.1)))
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 _) hpp.2.2.1))
    have hmL_p : M_dy / 2 ≤ (x.2.1 : ℝ) ∧ (x.2.1 : ℝ) ≤ 2 * M_dy :=
      ⟨hxf.2.1, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hxm.1).2⟩
    have hnR_p : N_dy / 2 ≤ (x.2.2 : ℝ) ∧ (x.2.2 : ℝ) ≤ 2 * N_dy :=
      ⟨hxf.2.2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hxm.2).2⟩
    rw [integral_const_mul, stage2B_2d_sep_pointwise_gen hs_pos hU1 hSref hM1 hN1 hsx hmL_p hnR_p]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u₁ hu₁ => ?_)
    have hu1_pos : (0 : ℝ) < (u₁ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hu₁).1
    have hsR : (0 : ℝ) < ((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) := by positivity
    have hmLp : (0 : ℝ) < (x.2.1 : ℝ) := by linarith [hmL_p.1]
    have hr'R : (0 : ℝ) < (r' : ℝ) := by positivity
    have hUpos : 0 < U_eff := by linarith
    have harg :
        y₀ / (4 * ((((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) / S_ref) * ((u₁ : ℝ) / U_eff) / ((x.2.1 : ℝ) / M_dy))) =
        ((-s_r * (s_m * (x.2.1 : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / ((g_tot * x.1.1 * x.1.2 * u₁ : ℕ) : ℝ) := by
      dsimp only [y₀]
      have hsc_cast : ((g_tot * x.1.1 * x.1.2 * u₁ : ℕ) : ℝ) =
          ((g_tot * x.1.1 * x.1.2 : ℕ) : ℝ) * (u₁ : ℝ) := by exact_mod_cast rfl
      rw [hsc_cast]; push_cast
      field_simp [hsR.ne', hu1_pos.ne', hmLp.ne', hSref.ne', hUpos.ne', hMpos.ne', hr'R.ne']
    rw [harg]
  rw [Finset.sum_congr rfl heval_x]
  dsimp only [S_trip]
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m_L _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n_R _ => ?_
  by_cases hlo : M_dy / 2 ≤ (m_L : ℝ) ∧ N_dy / 2 ≤ (n_R : ℝ)
  · rw [ite_eq_left hlo]; dsimp only [α0, b0]; ring
  · rw [ite_eq_right hlo]
    have h0 : dyadicBump ((m_L : ℝ) / M_dy) = 0 ∨ dyadicBump ((n_R : ℝ) / N_dy) = 0 := by
      by_cases h1 : M_dy / 2 ≤ (m_L : ℝ)
      · right
        have h2 : (n_R : ℝ) < N_dy / 2 := by by_contra hge; exact hlo ⟨h1, not_lt.mp hge⟩
        exact dyadicBump_eq_zero_of_not_mem fun hm => not_lt_of_ge ((le_div_iff₀ hNpos).mp hm.1) (by linarith)
      · left
        have h2 : (m_L : ℝ) < M_dy / 2 := lt_of_not_ge h1
        exact dyadicBump_eq_zero_of_not_mem fun hm => not_lt_of_ge ((le_div_iff₀ hMpos).mp hm.1) (by linarith)
    rcases h0 with hm0 | hn0
    · rw [hm0, Complex.ofReal_zero]; ring
    · dsimp only [bilDiffCoeff]; rw [hn0, Complex.ofReal_zero]; ring

set_option maxHeartbeats 1200000 in
/-- Per-`g_vv` exact 2D Mellin–Fourier integral representation with shared reference scale `S_ref`,
shared `J_N`, and shared residue-class shift `b_0`. -/
theorem stage2Off2Main_gvv_eq_integral_gen
    {J_M J_N : ℕ} {s_r : ℤ} {r_eff g_k r' g_kv v_0 g_0 g_vv : ℕ}
    (hv0_cop : v_0.Coprime r_eff) (hr_eff : 1 ≤ r_eff)
    {a' s_h s_a : ℤ} {B ξ U_eff V_eff K_j S_ref : ℝ}
    {V₁set : Finset ℕ} {c_V : ℕ → ℂ}
    (hs_r : s_r = 1 ∨ s_r = -1) (hs_h : s_h = 1 ∨ s_h = -1) (hs_a : s_a = 1 ∨ s_a = -1)
    (ha'_sign : a' = s_a * (a'.natAbs : ℤ)) (ha'_pos : 1 ≤ a'.natAbs)
    (hg_k : 1 ≤ g_k) (hr' : 1 ≤ r') (hg_kv : 1 ≤ g_kv) (hg_vv : 1 ≤ g_vv)
    (hg_mod : g_vv % r_eff = g_0)
    (hU1 : 1 ≤ U_eff) (hV1 : 1 ≤ V_eff) (hB1 : 1 ≤ B) (hK : 0 < K_j) (hSref : 0 < S_ref)
    (hV₁ : ∀ v ∈ V₁set, V_eff ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V_eff)
    (hs_bd : ∀ p ∈ stage2Pairs V₁set V_eff g_vv,
      S_ref ≤ ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) ∧
      ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) ≤ 6 * S_ref)
    (hJN_bd : ∀ p ∈ stage2Pairs V₁set V_eff g_vv,
      (a'.natAbs : ℝ) * (2 * B) * (p.1 : ℝ) ≤ (2 : ℝ) ^ J_N ∧
      (a'.natAbs : ℝ) * (2 * B) * (p.2 : ℝ) ≤ (2 : ℝ) ^ J_N) :
    let : NeZero r_eff := ⟨by omega⟩
    let Pairs := stage2Pairs V₁set V_eff g_vv
    let g_tot := g_k * g_kv * g_vv
    let b_shift : ℤ :=
      -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
    let b_0 : ℤ :=
      -s_r * (g_0 : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
    (∑ p ∈ Pairs,
      (c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        if h₁ * p.2 ≠ h₂ * p.1 then
          (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
          ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
            let Q_mod := g_tot * p.1 * p.2 * u₁
            (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
            ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
              (smoothFreqCut J_M m₀ : ℂ) *
                𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                kloostermanSumSafe Q_mod m₀
                  (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ)))
        else 0) =
    (∑ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ),
     ∑ j_M ∈ Finset.range (J_M + 1),
     ∑ s_n ∈ ({(1 : ℤ), -1} : Finset ℤ),
     ∑ j_N ∈ Finset.range (J_N + 1),
       let M_dy : ℝ := (2 : ℝ) ^ j_M
       let N_dy : ℝ := (2 : ℝ) ^ j_N
       let W₁ : ℝ → ℂ := if s_n = 1 then stage2WeightB B ξ else fun x => starRingEnd ℂ (stage2WeightB B ξ x)
       let W₂ : ℝ → ℂ := if s_n = 1 then (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) else stage2WeightB B ξ
       let ε_kuz : ℤ := -s_m * s_h * s_a * s_n
       let y₀ : ℝ := 4 * ((-s_r * s_m : ℤ) : ℝ) * M_dy * (K_j / (r' : ℝ)) / (S_ref * U_eff)
       let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff)
       ∫ η : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
         ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
           stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
             (fun p =>
               (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
                else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
               crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))) ∧
    (∀ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ), ∀ j_M ∈ Finset.range (J_M + 1),
     ∀ s_n ∈ ({(1 : ℤ), -1} : Finset ℤ), ∀ j_N ∈ Finset.range (J_N + 1),
       let M_dy : ℝ := (2 : ℝ) ^ j_M
       let N_dy : ℝ := (2 : ℝ) ^ j_N
       let W₁ : ℝ → ℂ := if s_n = 1 then stage2WeightB B ξ else fun x => starRingEnd ℂ (stage2WeightB B ξ x)
       let W₂ : ℝ → ℂ := if s_n = 1 then (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) else stage2WeightB B ξ
       let ε_kuz : ℤ := -s_m * s_h * s_a * s_n
       let y₀ : ℝ := 4 * ((-s_r * s_m : ℤ) : ℝ) * M_dy * (K_j / (r' : ℝ)) / (S_ref * U_eff)
       let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff)
       Integrable (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
         ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
           stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
             (fun p =>
               (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
                else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
               crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))) ∧
       (∀ η : ℝ, Integrable (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
         stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
           (fun p =>
             (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
              else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
             crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))))) := by
  intro _ Pairs g_tot b_shift b_0
  have hg_tot_pos : 1 ≤ g_tot := Nat.mul_pos (Nat.mul_pos hg_k hg_kv) hg_vv
  -- Step 1: `b_shift ≡ b_0 [ZMOD r_eff]`, so `crossCuspExp ((m₀ * b_shift) / r_eff) = crossCuspExp ((m₀ * b_0) / r_eff)`.
  have hb_phase : ∀ m₀ : ℤ,
      crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) =
      crossCuspExp (((m₀ * b_0 : ℤ) : ℝ) / (r_eff : ℝ)) := by
    intro m₀
    have hg_div : (g_vv : ℤ) = (g_0 : ℤ) + (r_eff : ℤ) * ((g_vv / r_eff : ℕ) : ℤ) := by
      have := Nat.div_add_mod g_vv r_eff
      rw [hg_mod] at this
      have hZ : ((r_eff : ℤ) * ((g_vv / r_eff : ℕ) : ℤ) + (g_0 : ℤ)) = (g_vv : ℤ) := by exact_mod_cast this
      linarith
    set inv_v : ℤ := ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
    set k_int : ℤ := m₀ * (-s_r * ((g_vv / r_eff : ℕ) : ℤ) * inv_v)
    have hdiff : ((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ) =
        ((m₀ * b_0 : ℤ) : ℝ) / (r_eff : ℝ) + (k_int : ℝ) := by
      have hr_posR : (0 : ℝ) < (r_eff : ℝ) := Nat.cast_pos.mpr hr_eff
      have hZ : m₀ * b_shift = m₀ * b_0 + (r_eff : ℤ) * k_int := by
        dsimp only [b_shift, b_0, inv_v, k_int]; rw [hg_div]; ring
      rw [hZ]; push_cast; field_simp [hr_posR.ne']
    rw [hdiff, crossCuspExp_add_int]
  -- Step 2: expand `m₀` into `(s_m, j_M, m_L)` using `b_0`.
  have hsplit_m0 : ∀ (Q_mod : ℕ) (E : ℤ),
      (∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
        (smoothFreqCut J_M m₀ : ℂ) *
          𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
          crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
          kloostermanSumSafe Q_mod m₀ E) =
      ∑ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_M ∈ Finset.range (J_M + 1),
        let M_dy : ℝ := (2 : ℝ) ^ j_M
        ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
          (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
            𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
            crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
            kloostermanSumSafe Q_mod (m_L : ℤ) (s_m * E) := by
    intro Q_mod E
    simp_rw [hb_phase]
    set H₁ : ℕ := 2 ^ (J_M + 1)
    have hpair : ({(1 : ℤ), -1} : Finset ℤ) = insert (1 : ℤ) {(-1 : ℤ)} := rfl
    have h1ne : (1 : ℤ) ∉ ({(-1 : ℤ)} : Finset ℤ) := by decide
    have hdisj : Disjoint ((Finset.Icc 1 H₁).image (fun m : ℕ => (m : ℤ)))
        ((Finset.Icc 1 H₁).image (fun m : ℕ => -(m : ℤ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨m₂, hm₂, hEq⟩ := Finset.mem_image.mp hz2
      have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; omega
    have hunion : (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0) =
        (Finset.Icc 1 H₁).image (fun m : ℕ => (m : ℤ)) ∪
        (Finset.Icc 1 H₁).image (fun m : ℕ => -(m : ℤ)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · right; refine ⟨(-z).toNat, ⟨by omega, ?_⟩, by omega⟩
          have : (-z).toNat ≤ 2 ^ (J_M + 1) := by zify; omega
          exact this
        · left; refine ⟨z.toNat, ⟨by omega, ?_⟩, by omega⟩
          have : z.toNat ≤ 2 ^ (J_M + 1) := by zify; omega
          exact this
      · rintro (⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩)
        · have hm2Z : (m : ℤ) ≤ 2 ^ (J_M + 1) := by exact_mod_cast hm2
          exact ⟨⟨by omega, hm2Z⟩, by omega⟩
        · have hm2Z : (m : ℤ) ≤ 2 ^ (J_M + 1) := by exact_mod_cast hm2
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hsign :
        (∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
          (smoothFreqCut J_M m₀ : ℂ) *
            𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
            crossCuspExp (((m₀ * b_0 : ℤ) : ℝ) / (r_eff : ℝ)) *
            kloostermanSumSafe Q_mod m₀ E) =
        ∑ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ m_L ∈ Finset.Icc 1 H₁,
          (smoothFreqCut J_M (m_L : ℤ) : ℂ) *
            𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
            crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
            kloostermanSumSafe Q_mod (m_L : ℤ) (s_m * E) := by
      rw [hunion, Finset.sum_union hdisj,
        Finset.sum_image (g := fun m : ℕ => (m : ℤ)) (fun _ _ _ _ h => Int.ofNat_injective h),
        Finset.sum_image (g := fun m : ℕ => -(m : ℤ)) (fun _ _ _ _ h => Int.ofNat_injective (neg_inj.mp h)),
        hpair, Finset.sum_insert h1ne, Finset.sum_singleton]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun m_L _ => ?_
        have h2 : (((m_L : ℤ) * b_0 : ℤ) : ℝ) = (b_0 : ℝ) * (m_L : ℝ) := by push_cast; ring
        rw [one_mul, one_mul, one_mul, h2]
      · refine Finset.sum_congr rfl fun m_L _ => ?_
        have hcut_neg : smoothFreqCut J_M (-(m_L : ℤ)) = smoothFreqCut J_M (m_L : ℤ) := by
          unfold smoothFreqCut; simp only [Int.natAbs_neg]
        have h1 : (-s_r * -(m_L : ℤ)) = -s_r * (-1 * (m_L : ℤ)) := by ring
        have h2 : ((-(m_L : ℤ) * b_0 : ℤ) : ℝ) = ((-1 * b_0 : ℤ) : ℝ) * (m_L : ℝ) := by push_cast; ring
        have h3 : kloostermanSumSafe Q_mod (-(m_L : ℤ)) E = kloostermanSumSafe Q_mod (m_L : ℤ) (-1 * E) := by
          rw [show (-(m_L : ℤ)) = (-1 : ℤ) * (m_L : ℤ) by ring]
          exact kloostermanSumSafe_sign_left (Or.inr rfl)
        rw [hcut_neg, h1, h2, h3]
    rw [hsign]
    refine Finset.sum_congr rfl fun s_m _ => ?_
    have hexp : ∀ m_L : ℕ,
        (smoothFreqCut J_M (m_L : ℤ) : ℂ) *
          𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
          crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
          kloostermanSumSafe Q_mod (m_L : ℤ) (s_m * E) =
        ∑ j_M ∈ Finset.range (J_M + 1),
          (dyadicBump ((m_L : ℝ) / (2 : ℝ) ^ j_M) : ℂ) *
            𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
            crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
            kloostermanSumSafe Q_mod (m_L : ℤ) (s_m * E) := fun m_L => by
      unfold smoothFreqCut
      rw [Int.natAbs_natCast, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun m_L _ => hexp m_L), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j_M hj_M => ?_
    have hfl_le : ⌊2 * (2 : ℝ) ^ j_M⌋₊ ≤ H₁ := by
      have hj : j_M ≤ J_M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_M)
      have hpow : (2 : ℝ) * (2 : ℝ) ^ j_M ≤ (H₁ : ℝ) := by
        dsimp only [H₁]; rw [← pow_succ']; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hj)
      exact Nat.floor_le_of_le hpow
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le) fun m hm hnot => ?_
    have hgt : 2 < (m : ℝ) / (2 : ℝ) ^ j_M := by
      have hlt_fl : ⌊2 * (2 : ℝ) ^ j_M⌋₊ < m := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        have := (Finset.mem_Icc.mp hm).1; omega
      have h2 : 2 * (2 : ℝ) ^ j_M < (m : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hlt_fl)
      exact (lt_div_iff₀ (by positivity)).mpr h2
    rw [dyadicBump_eq_zero_of_not_mem fun hm' => not_lt_of_ge hm'.2 hgt,
      Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
  -- Step 3: expand each `(s_m, j_M, s_n, j_N)` block integral using `stage2Off2Main_block_eval_gen`!
  have hrhs_block_all := stage2Off2Main_block_eval_gen (J_M := J_M) (J_N := J_N) (s_r := s_r) (r_eff := r_eff)
    (b_0 := b_0) (a' := a') (s_h := s_h) (s_a := s_a) (B := B) (ξ := ξ) (K_j := K_j) (c_V := c_V)
    hg_k hr' hg_kv hg_vv hU1 hV1 hB1 hSref hV₁ hs_bd
  refine ⟨?_, fun s_m hs_m j_M hj_M s_n hs_n j_N hj_N => (hrhs_block_all s_m hs_m j_M hj_M s_n hs_n j_N hj_N).2⟩
  symm
  rw [Finset.sum_congr rfl fun s_m hs_m => Finset.sum_congr rfl fun j_M hj_M =>
      Finset.sum_congr rfl fun s_n hs_n => Finset.sum_congr rfl fun j_N hj_N =>
        (hrhs_block_all s_m hs_m j_M hj_M s_n hs_n j_N hj_N).1]
  -- Collapse `(s_n, j_N)` using `hJN_bd` and match `hsplit_m0`.
  have hcollapse_sn :
      ∀ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ), ∀ j_M ∈ Finset.range (J_M + 1),
      let M_dy : ℝ := (2 : ℝ) ^ j_M
      (∑ s_n ∈ ({(1 : ℤ), -1} : Finset ℤ),
       ∑ j_N ∈ Finset.range (J_N + 1),
         let N_dy : ℝ := (2 : ℝ) ^ j_N
         let W₁ : ℝ → ℂ := if s_n = 1 then stage2WeightB B ξ else fun x => starRingEnd ℂ (stage2WeightB B ξ x)
         let W₂ : ℝ → ℂ := if s_n = 1 then (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) else stage2WeightB B ξ
         let ε_kuz : ℤ := -s_m * s_h * s_a * s_n
         ∑ p ∈ Pairs,
           (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
            else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
           ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
             ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
               (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
               crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
               (bilDiffCoeff (fun t => (dyadicBump t : ℂ)) W₁ W₂ B N_dy 0 0 a'.natAbs p.1 p.2 n_R) *
               ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                 let Q_mod := g_tot * p.1 * p.2 * u₁
                 (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                   𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                   kloostermanSumSafe Q_mod (m_L : ℤ) (ε_kuz * (n_R : ℤ))) =
      ∑ p ∈ Pairs,
        (c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * p.2 ≠ h₂ * p.1 then
            (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
            ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
              let Q_mod := g_tot * p.1 * p.2 * u₁
              (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
              ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
                (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                  𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                  crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                  kloostermanSumSafe Q_mod (m_L : ℤ)
                    (s_m * (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ))))
          else 0 := by
    intro s_m _ j_M _ M_dy
    have hpair_sn : ({(1 : ℤ), -1} : Finset ℤ) = insert (1 : ℤ) {(-1 : ℤ)} := rfl
    have h1ne : (1 : ℤ) ∉ ({(-1 : ℤ)} : Finset ℤ) := by decide
    rw [hpair_sn, Finset.sum_insert h1ne, Finset.sum_singleton]
    have hbil_collapse : ∀ (p : ℕ × ℕ), p ∈ Pairs → ∀ (W₁ W₂ : ℝ → ℂ) (ε_k : ℤ),
        (∑ j_N ∈ Finset.range (J_N + 1),
          let N_dy : ℝ := (2 : ℝ) ^ j_N
          ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
            ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
              (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
              crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
              (bilDiffCoeff (fun t => (dyadicBump t : ℂ)) W₁ W₂ B N_dy 0 0 a'.natAbs p.1 p.2 n_R) *
              ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                let Q_mod := g_tot * p.1 * p.2 * u₁
                (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                  𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                  kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * (n_R : ℤ))) =
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if p.2 * h₂ < p.1 * h₁ then
            (W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ)) *
            ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
              let Q_mod := g_tot * p.1 * p.2 * u₁
              (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
              ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
                (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                  𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                  crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                  kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * ((a'.natAbs * (p.1 * h₁ - p.2 * h₂) : ℕ) : ℤ))
          else 0 := by
      intro p hp W₁ W₂ ε_k
      have hstep1 : ∀ j_N ∈ Finset.range (J_N + 1),
          let N_dy : ℝ := (2 : ℝ) ^ j_N
          (∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
            ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
              (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
              crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
              (bilDiffCoeff (fun t => (dyadicBump t : ℂ)) W₁ W₂ B N_dy 0 0 a'.natAbs p.1 p.2 n_R) *
              ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                let Q_mod := g_tot * p.1 * p.2 * u₁
                (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                  𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                  kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * (n_R : ℤ))) =
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if p.2 * h₂ < p.1 * h₁ then
              (dyadicBump (((a'.natAbs * (p.1 * h₁ - p.2 * h₂) : ℕ) : ℝ) / N_dy) : ℂ) *
              (W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ)) *
              ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                let Q_mod := g_tot * p.1 * p.2 * u₁
                (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
                  (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                    kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * ((a'.natAbs * (p.1 * h₁ - p.2 * h₂) : ℕ) : ℤ))
            else 0 := by
        intro j_N _ N_dy
        have hN_pos : 0 < N_dy := by dsimp only [N_dy]; positivity
        have hbil_0 : ∀ n_R : ℕ,
            bilDiffCoeff (fun t => (dyadicBump t : ℂ)) W₁ W₂ B N_dy 0 0 a'.natAbs p.1 p.2 n_R =
            (dyadicBump ((n_R : ℝ) / N_dy) : ℂ) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if a'.natAbs * p.1 * h₁ = n_R + a'.natAbs * p.2 * h₂ then W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) else 0 := fun n_R => by
          unfold bilDiffCoeff; congr 1
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
          split_ifs <;> simp
        simp_rw [hbil_0]
        have hexp_n : ∀ m_L : ℕ,
            (∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
              (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
              crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
              ((dyadicBump ((n_R : ℝ) / N_dy) : ℂ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a'.natAbs * p.1 * h₁ = n_R + a'.natAbs * p.2 * h₂ then W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) else 0) *
              ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                let Q_mod := g_tot * p.1 * p.2 * u₁
                (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                  𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                  kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * (n_R : ℤ))) =
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if p.2 * h₂ < p.1 * h₁ then
                (dyadicBump (((a'.natAbs * (p.1 * h₁ - p.2 * h₂) : ℕ) : ℝ) / N_dy) : ℂ) *
                (W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ)) *
                (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * ((a'.natAbs * (p.1 * h₁ - p.2 * h₂) : ℕ) : ℤ))
              else 0 := by
          intro m_L
          let G : ℕ → ℂ := fun n_R =>
            (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
            crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
            (dyadicBump ((n_R : ℝ) / N_dy) : ℂ) *
            ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
              let Q_mod := g_tot * p.1 * p.2 * u₁
              (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * (n_R : ℤ))
          have hpull_h :
              (∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
                (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                ((dyadicBump ((n_R : ℝ) / N_dy) : ℂ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a'.natAbs * p.1 * h₁ = n_R + a'.natAbs * p.2 * h₂ then W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) else 0) *
                ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * (n_R : ℤ))) =
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
                  if a'.natAbs * p.1 * h₁ = n_R + a'.natAbs * p.2 * h₂ then
                    (W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ)) * G n_R
                  else 0 := by
            have h1 : ∀ n_R : ℕ,
                ((dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                ((dyadicBump ((n_R : ℝ) / N_dy) : ℂ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a'.natAbs * p.1 * h₁ = n_R + a'.natAbs * p.2 * h₂ then W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) else 0) *
                (∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * (n_R : ℤ)))) =
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a'.natAbs * p.1 * h₁ = n_R + a'.natAbs * p.2 * h₂ then
                    (W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ)) * G n_R
                  else 0 := fun n_R => by
              have hrew :
                  ((dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                  crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                  ((dyadicBump ((n_R : ℝ) / N_dy) : ℂ) *
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      if a'.natAbs * p.1 * h₁ = n_R + a'.natAbs * p.2 * h₂ then W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) else 0) *
                  (∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                    let Q_mod := g_tot * p.1 * p.2 * u₁
                    (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                      𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                      kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * (n_R : ℤ)))) =
                  G n_R * ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a'.natAbs * p.1 * h₁ = n_R + a'.natAbs * p.2 * h₂ then W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) else 0 := by
                dsimp only [G]; ring
              rw [hrew, Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => ?_
              split_ifs <;> ring
            rw [Finset.sum_congr rfl (fun n_R _ => h1 n_R), Finset.sum_comm]
            exact Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
          rw [hpull_h]
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
          by_cases hlt : p.2 * h₂ < p.1 * h₁
          · rw [ite_eq_left hlt]
            set n₀ : ℕ := a'.natAbs * (p.1 * h₁ - p.2 * h₂)
            have hn₀_pos : 1 ≤ n₀ := Nat.mul_pos ha'_pos (by omega)
            have hn₀_eq : a'.natAbs * p.1 * h₁ = n₀ + a'.natAbs * p.2 * h₂ := by
              dsimp only [n₀]; rw [Nat.mul_sub, mul_assoc, mul_assoc]
              have hle : a'.natAbs * (p.2 * h₂) ≤ a'.natAbs * (p.1 * h₁) := Nat.mul_le_mul_left _ hlt.le
              omega
            by_cases hmem : n₀ ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊
            · rw [Finset.sum_eq_single n₀]
              · rw [ite_eq_left hn₀_eq]; dsimp only [G]; ring
              · intro n_R _ hne; rw [ite_eq_right (by omega)]
              · intro hnot; exact absurd hmem hnot
            · have hgt : 2 < (n₀ : ℝ) / N_dy := by
                have hlt_fl : ⌊2 * N_dy⌋₊ < n₀ := by
                  simp only [Finset.mem_Icc, not_and_or, not_le] at hmem; omega
                have : 2 * N_dy < (n₀ : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hlt_fl)
                exact (lt_div_iff₀ hN_pos).mpr this
              have hzero : dyadicBump ((n₀ : ℝ) / N_dy) = 0 :=
                dyadicBump_eq_zero_of_not_mem fun hm => not_lt_of_ge hm.2 hgt
              rw [hzero, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul, zero_mul]
              exact Finset.sum_eq_zero fun n_R hn_R => by
                rw [ite_eq_right]; intro hEq
                have : n_R = n₀ := by omega
                exact hmem (this ▸ hn_R)
          · rw [ite_eq_right hlt]
            refine Finset.sum_eq_zero fun n_R hn_R => ?_
            have hn1 : 1 ≤ n_R := (Finset.mem_Icc.mp hn_R).1
            rw [ite_eq_right]; intro hEq
            have hle : a'.natAbs * (p.1 * h₁) ≤ a'.natAbs * (p.2 * h₂) :=
              Nat.mul_le_mul_left _ (not_lt.mp hlt)
            have h1 : a'.natAbs * p.1 * h₁ ≤ a'.natAbs * p.2 * h₂ := by simpa only [mul_assoc] using hle
            omega
        rw [Finset.sum_congr rfl (fun m_L _ => hexp_n m_L), Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        by_cases hlt : p.2 * h₂ < p.1 * h₁
        · rw [ite_eq_left hlt]
          have h1 : ∀ m_L : ℕ,
              (if p.2 * h₂ < p.1 * h₁ then
                (dyadicBump (((a'.natAbs * (p.1 * h₁ - p.2 * h₂) : ℕ) : ℝ) / N_dy) : ℂ) *
                (W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ)) *
                (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * ((a'.natAbs * (p.1 * h₁ - p.2 * h₂) : ℕ) : ℤ))
              else 0) =
              (dyadicBump (((a'.natAbs * (p.1 * h₁ - p.2 * h₂) : ℕ) : ℝ) / N_dy) : ℂ) *
              (W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ)) *
              ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                let Q_mod := g_tot * p.1 * p.2 * u₁
                (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                  ((dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                    kloostermanSumSafe Q_mod (m_L : ℤ) (ε_k * ((a'.natAbs * (p.1 * h₁ - p.2 * h₂) : ℕ) : ℤ))) := fun m_L => by
            rw [ite_eq_left hlt]
            conv_lhs => rw [Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₁ _ => by ring
          rw [Finset.sum_congr rfl (fun m_L _ => h1 m_L), ← Finset.mul_sum, Finset.sum_comm]
          refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u₁ _ => ?_)
          rw [← Finset.mul_sum]
        · rw [ite_eq_right hlt]; exact Finset.sum_eq_zero fun _ _ => ite_eq_right hlt
      rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
      by_cases hlt : p.2 * h₂ < p.1 * h₁
      · rw [ite_eq_left hlt]
        simp_rw [ite_eq_left hlt, ← Finset.sum_mul, ← Complex.ofReal_sum]
        set n₀ : ℕ := a'.natAbs * (p.1 * h₁ - p.2 * h₂)
        have hn₀_ge1 : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast Nat.mul_pos ha'_pos (by omega)
        have hn₀_le : (n₀ : ℝ) ≤ (2 : ℝ) ^ J_N := by
          have hh1_le : (h₁ : ℝ) ≤ 2 * B := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hh₁).2
          have h1 : (n₀ : ℝ) ≤ (a'.natAbs : ℝ) * ((p.1 : ℝ) * (h₁ : ℝ)) := by
            have hnat : n₀ ≤ a'.natAbs * (p.1 * h₁) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            exact_mod_cast hnat
          calc (n₀ : ℝ) ≤ (a'.natAbs : ℝ) * ((p.1 : ℝ) * (h₁ : ℝ)) := h1
            _ ≤ (a'.natAbs : ℝ) * ((p.1 : ℝ) * (2 * B)) := by gcongr
            _ = (a'.natAbs : ℝ) * (2 * B) * (p.1 : ℝ) := by ring
            _ ≤ (2 : ℝ) ^ J_N := (hJN_bd p hp).1
        rw [sum_dyadicBump_eq_one J_N hn₀_ge1 hn₀_le, Complex.ofReal_one, one_mul]
      · rw [ite_eq_right hlt]; exact Finset.sum_eq_zero fun _ _ => ite_eq_right hlt
    have hsn1 :
        (∑ j_N ∈ Finset.range (J_N + 1),
          let N_dy : ℝ := (2 : ℝ) ^ j_N
          ∑ p ∈ Pairs,
            (c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))) *
            ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
              ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
                (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                (bilDiffCoeff (fun t => (dyadicBump t : ℂ)) (stage2WeightB B ξ)
                  (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) B N_dy 0 0 a'.natAbs p.1 p.2 n_R) *
                ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    kloostermanSumSafe Q_mod (m_L : ℤ) ((-s_m * s_h * s_a * 1) * (n_R : ℤ))) =
        ∑ p ∈ Pairs,
          (c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if h₂ * p.1 < h₁ * p.2 then
              (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
              ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                let Q_mod := g_tot * p.1 * p.2 * u₁
                (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
                  (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                    kloostermanSumSafe Q_mod (m_L : ℤ)
                      (s_m * (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ))))
            else 0 := by
      rw [Finset.sum_comm]
      have h1 : ∀ p ∈ Pairs,
          (∑ j_N ∈ Finset.range (J_N + 1),
            (c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))) *
            ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
              ∑ n_R ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j_N⌋₊,
                (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                (bilDiffCoeff (fun t => (dyadicBump t : ℂ)) (stage2WeightB B ξ)
                  (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) B ((2 : ℝ) ^ j_N) 0 0 a'.natAbs p.1 p.2 n_R) *
                ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    kloostermanSumSafe Q_mod (m_L : ℤ) ((-s_m * s_h * s_a * 1) * (n_R : ℤ))) =
          (c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if p.2 * h₂ < p.1 * h₁ then
                (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
                ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                  ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
                    (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                      𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                      crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                      kloostermanSumSafe Q_mod (m_L : ℤ)
                        ((-s_m * s_h * s_a * 1) * ((a'.natAbs * (p.1 * h₁ - p.2 * h₂) : ℕ) : ℤ))
              else 0 := fun p hp => by
        rw [← Finset.mul_sum, hbil_collapse p hp]
      rw [Finset.sum_congr rfl h1]
      refine Finset.sum_nbij' Prod.swap Prod.swap
        (fun p hp => stage2Pairs_swap_mem.mpr hp) (fun p hp => stage2Pairs_swap_mem.mpr hp)
        (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) ?_
      intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_)
      have hlt_iff : (p.2 * h₂ < p.1 * h₁) ↔ (h₂ * p.2 < h₁ * p.1) := by rw [mul_comm h₂, mul_comm h₁]
      by_cases hlt : p.2 * h₂ < p.1 * h₁
      · rw [ite_eq_left hlt, ite_eq_left (hlt_iff.mp hlt)]
        refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u₁ _ => ?_)
        have hQsw : g_tot * p.1 * p.2 * u₁ = g_tot * p.2 * p.1 * u₁ := by ring
        rw [hQsw]
        refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun m_L _ => ?_)
        have harg : (-s_m * s_h * s_a * 1) * ((a'.natAbs * (p.1 * h₁ - p.2 * h₂) : ℕ) : ℤ) =
            s_m * (-s_h * a' * ((h₁ : ℤ) * (p.1 : ℤ) - (h₂ : ℤ) * (p.2 : ℤ))) := by
          conv_rhs => rw [ha'_sign]
          rw [Nat.cast_mul, Nat.cast_sub hlt.le]; push_cast; ring
        rw [harg]
      · rw [ite_eq_right hlt, ite_eq_right (mt hlt_iff.mpr hlt)]
    have hsnm1 :
        (∑ j_N ∈ Finset.range (J_N + 1),
          let N_dy : ℝ := (2 : ℝ) ^ j_N
          ∑ p ∈ Pairs,
            (c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
            ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
              ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
                (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                (bilDiffCoeff (fun t => (dyadicBump t : ℂ)) (fun x => starRingEnd ℂ (stage2WeightB B ξ x))
                  (stage2WeightB B ξ) B N_dy 0 0 a'.natAbs p.1 p.2 n_R) *
                ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    kloostermanSumSafe Q_mod (m_L : ℤ) ((-s_m * s_h * s_a * -1) * (n_R : ℤ))) =
        ∑ p ∈ Pairs,
          (c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if h₁ * p.2 < h₂ * p.1 then
              (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
              ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                let Q_mod := g_tot * p.1 * p.2 * u₁
                (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
                  (dyadicBump ((m_L : ℝ) / M_dy) : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * (s_m * (m_L : ℤ)) : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    crossCuspExp ((((s_m * b_0 : ℤ) : ℝ) * (m_L : ℝ)) / (r_eff : ℝ)) *
                    kloostermanSumSafe Q_mod (m_L : ℤ)
                      (s_m * (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ))))
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.mul_sum, hbil_collapse p hp]
      refine congrArg (HMul.hMul _) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      have hlt_iff : (p.2 * h₁ < p.1 * h₂) ↔ (h₁ * p.2 < h₂ * p.1) := by rw [mul_comm h₁, mul_comm h₂]
      by_cases hlt : p.2 * h₁ < p.1 * h₂
      · rw [ite_eq_left hlt, ite_eq_left (hlt_iff.mp hlt)]
        rw [mul_comm (starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ)))]
        refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u₁ _ =>
          congrArg (HMul.hMul _) (Finset.sum_congr rfl fun m_L _ => ?_))
        have harg : (-s_m * s_h * s_a * -1) * ((a'.natAbs * (p.1 * h₂ - p.2 * h₁) : ℕ) : ℤ) =
            s_m * (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ))) := by
          conv_rhs => rw [ha'_sign]
          rw [Nat.cast_mul, Nat.cast_sub hlt.le]; push_cast; ring
        rw [harg]
      · rw [ite_eq_right hlt, ite_eq_right (mt hlt_iff.mpr hlt)]
    have hifm1 : ((-1 : ℤ) = 1) ↔ False := by decide
    simp only [hifm1, ite_true, ite_false]
    rw [hsn1, hsnm1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun h₁ _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    by_cases hne : h₁ * p.2 ≠ h₂ * p.1
    · rw [ite_eq_left hne]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt, zero_add]
      · rw [ite_eq_left hgt, ite_eq_right (not_lt_of_gt hgt), add_zero]
    · push Not at hne
      rw [ite_eq_right (not_not.mpr hne), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  rw [Finset.sum_congr rfl fun s_m hs_m => Finset.sum_congr rfl fun j_M hj_M => hcollapse_sn s_m hs_m j_M hj_M]
  have hpush_sm : ∀ (S₁ : Finset ℤ) (S₂ : Finset ℕ) (F : ℤ → ℕ → ℕ × ℕ → ℂ),
      (∑ s ∈ S₁, ∑ j ∈ S₂, ∑ p ∈ Pairs, F s j p) = ∑ p ∈ Pairs, ∑ s ∈ S₁, ∑ j ∈ S₂, F s j p := fun S₁ S₂ F => by
    rw [Finset.sum_congr rfl (fun s _ => Finset.sum_comm), Finset.sum_comm]
  rw [hpush_sm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [← Finset.mul_sum]; refine congrArg (HMul.hMul _) ?_
  have hpush_h : ∀ (F : ℤ → ℕ → ℕ → ℕ → ℂ),
      (∑ s ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j ∈ Finset.range (J_M + 1),
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, F s j h₁ h₂) =
      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        ∑ s ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j ∈ Finset.range (J_M + 1), F s j h₁ h₂ := fun F => by
    have h1 : ∀ s, (∑ j ∈ Finset.range (J_M + 1), ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, F s j h₁ h₂) =
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ j ∈ Finset.range (J_M + 1), F s j h₁ h₂ := fun s => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_comm]
    exact Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
  rw [hpush_h]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  by_cases hne : h₁ * p.2 ≠ h₂ * p.1
  · simp_rw [ite_eq_left hne, ← Finset.mul_sum]
    refine congrArg (HMul.hMul _) ?_
    rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    simp_rw [← Finset.mul_sum]
    exact congrArg (HMul.hMul _) (hsplit_m0 _ _).symm
  · simp_rw [ite_eq_right hne, Finset.sum_const_zero]


end MaynardPascadi.Part2DispStage2B
end
