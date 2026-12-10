import Conjectures.Goldbach.KcOmegaWindowPoisson.TypeIIMinusMajorA

namespace KcOmegaWindowPoisson.TypeIIMinusMajor
open scoped Real Classical BigOperators FourierTransform
open Complex MeasureTheory Filter Topology
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a
open GoldbachSubexp GoldbachSubexpMajor
open GoldbachQuasiRhComp GoldbachMod8aComp
noncomputable section

set_option maxHeartbeats 2500000 in
theorem qfx_comp_subexp
    (hGRH : q7f (1 / 2 : ℝ))
    {G2D : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℂ} {C_G : ℝ} (hCG_pos : 0 < C_G)
    (hG_cont : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω : ℝ),
      Continuous (Function.uncurry (fun t u : ℝ => G2D q5e r_xh ω t u)))
    (hG_dec : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω t u : ℝ),
      ‖G2D q5e r_xh ω t u‖ ≤ C_G * (1 / r_xh) * (1 + |ω|) ^ 4 *
        (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)))
    (hG_sep : ∀ {r_xh ω Y X u1 u2 : ℝ}, 1 ≤ r_xh → 0 < Y → 0 < X →
      Y * X ≤ u1 → u1 ≤ 16 * (Y * X) → Y * X ≤ u2 → u2 ≤ 16 * (Y * X) →
      (q5e ((u1 - u2) / (Y * X / r_xh)) : ℂ) * q2h (-(-ω) * ((u1 - u2) / (Y * X / r_xh))) =
        ∫ u : ℝ, ∫ t : ℝ, G2D q5e r_xh ω t u *
          (((Y * X : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
          ((u1 : ℂ) ^ ((t : ℂ) * Complex.I)) *
          ((u2 : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)))
    (h_hls : ∀ (Q : ℕ) [NeZero Q] (X : ℕ), 1 ≤ X → ∀ (T : ℝ), 1 ≤ T → ∀ (c : ℕ → ℂ),
      (∑ χ : DirichletCharacter ℂ Q,
        ∫ t in Set.Icc (-T) T,
          ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp 1 * Real.sqrt Real.pi * (Q.totient : ℝ) * (T + 16 * (X : ℝ) / (Q : ℝ)) *
        ∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2)
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh_rec : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
      (A B : ℕ), 16 ≤ A → A ≤ B → B ≤ 2 * A → ∀ (u : ℝ),
      ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)‖ ≤
        C_grh * ((if χ = 1 then 1 / (1 + |u|) else 0) +
          (A : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (2 * (Q : ℝ) * (2 + |u| + (B : ℝ))) ^ 2))
    (k : ℕ) (hk : 1 ≤ k)
    {A0 C_beta C_0 : ℝ} (vu : 0 ≤ A0) (k0 : 0 ≤ C_beta) (hC0 : 0 ≤ C_0) (A : ℝ) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ ∀ x h M N : ℕ, ∀ J : Finset ℕ, ∀ β : ℕ → ℂ, ∀ j : ℤ, ∀ v0 : ℝ,
      x0 ≤ x → 1 ≤ h → (h : ℝ) ≤ Real.exp (2 * Real.log (x : ℝ) ^ ((1 : ℝ) / 3)) →
      1 ≤ M → 1 ≤ N → x ≤ 4 * (M * N) → M * N ≤ 2 * x →
      ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (M : ℝ) →
      ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (N : ℝ) →
      J ∈ (Finset.range (q6j x)).powersetCard (3 * k) →
      |v0| ≤ ((M * N : ℕ) : ℝ) ^ C_0 →
      (∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ C_beta) →
      (∀ n ∈ Finset.Ioc N (2 * N), β n ≠ 0 → n.Coprime h ∧ ∀ p ∈ n.primeFactors, q1n x < p) →
      let α_pure : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
          q25 (q1n x) m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)
      ‖q71_comp x h k J M N α_pure β j A0‖ ≤
        ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * (Real.log ((M * N : ℕ) : ℝ)) ^ (-A) := by
  let A_pos : ℝ := max A 1
  let E_t : ℝ := A_pos + 6 * A0 + 2
  let K1 : ℝ := E_t + 5 * A0 + 2 * C_beta + 10
  let K2 : ℝ := E_t + K1 + 5 * A0 + 2 * C_beta + 10
  let δ0 : ℝ := q0z (1 / 2 : ℝ) / 2
  have hδ0_pos : 0 < δ0 := by
    have hq0z : 0 < q0z (1 / 2 : ℝ) := by unfold q0z; norm_num
    dsimp [δ0]; linarith
  let eps : ℝ := min (1 / 100 : ℝ) (δ0 / (100 * (C_0 + 2)))
  have heps_pos : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps_le1 : eps ≤ 1 / 100 := min_le_left _ _
  have heps_le2 : eps ≤ δ0 / (100 * (C_0 + 2)) := min_le_right _ _
  obtain ⟨C_M, hCM_ge1, hqfp⟩ := qfp (Θ := 1 / 2) (eps := eps) le_rfl (by norm_num) hGRH heps_pos
  obtain ⟨x0_rec, _, hrec⟩ := q56 (Θ := 1 / 2) le_rfl (by norm_num) hGRH
  have hev_L := qfx_comp_asymptotic_thresholds (C_G := C_G) (C_grh := C_grh) (C_M := C_M) (A0 := A0) (C_beta := C_beta) (C_0 := C_0) (A_pos := A_pos) (E_t := E_t) (K1 := K1) (K2 := K2) (δ0 := δ0) hCG_pos hC_grh hCM_ge1 vu k0 hC0 (le_max_right A 1) rfl rfl rfl hδ0_pos
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev_L
  let L_thr : ℝ := max L0 64
  let x0 : ℕ := max (max 16 x0_rec) (⌈Real.exp (2 * L_thr)⌉₊ + 1)
  refine ⟨x0, by dsimp [x0]; omega, ?_⟩
  intro x h M N J β j v0 hxx0 hh1 hh_subexp hM1 hN1 hx4MN hMN2x hMge hNge hJmem hv0 hβbd hβcop α_pure
  set X : ℕ := M * N
  set Y : ℝ := (2 : ℝ) ^ j
  set L : ℝ := Real.log (X : ℝ)
  have hx16 : 16 ≤ x := by dsimp [x0] at hxx0; omega
  have hx_rec : x0_rec ≤ x := by dsimp [x0] at hxx0; omega
  have hX1 : 1 ≤ X := Nat.mul_pos hM1 hN1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hLx_ge : 2 * L_thr ≤ Real.log (x : ℝ) := by
    have h1 : Real.exp (2 * L_thr) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [x0] at hxx0; omega : ⌈Real.exp (2 * L_thr)⌉₊ ≤ x))
    calc 2 * L_thr = Real.log (Real.exp (2 * L_thr)) := (Real.log_exp _).symm
      _ ≤ Real.log (x : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hL_lo : Real.log (x : ℝ) / 2 ≤ L := by
    have h1 : (x : ℝ) / 4 ≤ (X : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have hnat : x ≤ X * 4 := hx4MN.trans_eq (mul_comm 4 X)
      exact_mod_cast hnat
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div hx_pos.ne' (by norm_num)] at h2
    have hlog4 : Real.log 4 ≤ Real.log (x : ℝ) / 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he1 := Real.add_one_le_exp (1 : ℝ)
        have hsq : (2 : ℝ) * 2 ≤ Real.exp 1 * Real.exp 1 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          nlinarith only [h2e]
        rw [← Real.exp_add] at hsq; norm_num at hsq; exact hsq
      have : Real.log 4 ≤ 2 := by rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) h4
      have : 64 ≤ L_thr := le_max_right L0 64
      linarith
    dsimp [L]; linarith
  have hL_hi : L ≤ 2 * Real.log (x : ℝ) := by
    have h1 : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hMN2x
    have h2 := Real.log_le_log hX_pos h1
    rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2
    have hlog2 : Real.log 2 ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ x))
    dsimp [L]; linarith
  have hLx_le_2L : Real.log (x : ℝ) ≤ 2 * L := by linarith
  have hL_ge_L0 : L0 ≤ L := by
    have : L_thr ≤ L := by linarith
    exact (le_max_left L0 64).trans this
  obtain ⟨hL64, hExp_big, hP_lo_ev, hP_hi_ev, hZ_exp_le, hZ_ge_log9,
    hh_le_X14, hqh_le_X12, hPmin16, hq46_tail_ev, hgrh_err_ev, hTbad_ev, hlog10_ev,
    hTfp1, hTfp2, hTfp3, hv0_ev, hQH_ev, hqfp1_ev, hqfp2_ev,
    hT1_ev, hT2_ev, hT3_ev, hT4_ev⟩ := hL0 L hL_ge_L0
  have hL_pos : 0 < L := by linarith
  have hLA0_ge1 : 1 ≤ L ^ A0 := Real.one_le_rpow (by linarith) vu
  by_cases hne_jv : ∃ a ∈ jx x h k J, jv j a ≠ 0
  swap
  · push Not at hne_jv
    have h0 : q71_comp x h k J M N α_pure β j A0 = 0 := by
      unfold q71_comp; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ =>
        Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      rw [hne_jv a ha]; simp
    rw [h0, norm_zero]; positivity
  have hJsub : J ⊆ Finset.range (q6j x) := (Finset.mem_powersetCard.mp hJmem).1
  have hJcard : J.card = 3 * k := (Finset.mem_powersetCard.mp hJmem).2
  have hq0i_sub : q0i J k ⊆ Finset.range (q6j x) := (q5m hJcard).trans hJsub
  have hq0i_card : (q0i J k).card = k := qb3 hJcard
  have hsort_len : ((q0i J k).sort (· ≤ ·)).length = k := by rw [Finset.length_sort, hq0i_card]
  rcases hsort : (q0i J k).sort (· ≤ ·) with _ | ⟨j0, rest⟩
  · rw [hsort] at hsort_len; simp at hsort_len; omega
  have hj0_mem : j0 ∈ q0i J k := by rw [← Finset.mem_sort (· ≤ ·), hsort]; exact List.mem_cons_self
  have hj0_lt : j0 < q6j x := Finset.mem_range.mp (hq0i_sub hj0_mem)
  have hh_le_exp2 : (h : ℝ) ≤ Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ)) := by
    refine hh_subexp.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hLx_ge, le_max_right L0 64]) hLx_le_2L (by norm_num)) (by norm_num)
  have hh_le_X14' : (h : ℝ) ≤ Real.exp (L / 4) := hh_le_exp2.trans hh_le_X14
  have hX_eq_exp : (X : ℝ) = Real.exp L := (Real.exp_log hX_pos).symm
  have hh_le_X : (h : ℝ) ≤ (X : ℝ) := by
    rw [hX_eq_exp]; exact hh_le_X14'.trans (Real.exp_le_exp.mpr (by linarith))
  have hr_ge1 : 1 ≤ (X : ℝ) / (h : ℝ) := (one_le_div hh_pos).mpr hh_le_X
  have hh_le_x2 : h ≤ x ^ 2 := by
    have h1 : (h : ℝ) ≤ (X : ℝ) := hh_le_X
    have h2 : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hMN2x
    have h3 : 2 * (x : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith only [show (16 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx16]
    exact_mod_cast (h1.trans (h2.trans h3))
  have hrec_all : ∀ j' ∈ q0i J k, (1 / 8 : ℝ) ≤ ∑ p ∈ q02 x h j', (1 / (p : ℝ)) :=
    fun j' hj' => (hrec x h hx_rec hh1 hh_le_x2 j' (Finset.mem_range.mp (hq0i_sub hj'))).1
  have hV_pos : 0 < q27 x h k J := by
    rw [← q99 (by omega : 1 ≤ x) (h := h) (k := k) J]
    unfold jx; rw [qco (by omega : 1 ≤ x) (Finset.sort_nodup _ _)]
    refine List.prod_pos fun r hr => ?_
    rw [List.mem_map] at hr; obtain ⟨j', hj', rfl⟩ := hr
    exact lt_of_lt_of_le (by norm_num) (hrec_all j' ((Finset.mem_sort (· ≤ ·)).mp hj'))
  have hLA0_le_exp : 32 * (L ^ A0) ^ 3 + 32 < Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) := by
    have h1 : (L ^ A0) ^ 3 = L ^ (3 * A0) := by
      rw [← Real.rpow_natCast (L ^ A0) 3, ← Real.rpow_mul hL_pos.le]; push_cast; congr 1; ring
    have h2 : L ^ (3 * A0) ≤ (2 * L) ^ (3 * A0) := Real.rpow_le_rpow hL_pos.le (by linarith) (by positivity)
    have h3 : Real.exp ((L / 2) ^ (1 / 10 : ℝ)) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
    rw [h1]; linarith
  have hp_gt_exp : ∀ j' p, p ∈ q02 x h j' → Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) < (p : ℝ) := by
    intro j' p hp
    have h1 : ⌊Real.exp (q12 x j')⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have h2 : Real.exp (q12 x j') < (⌊Real.exp (q12 x j')⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (⌊Real.exp (q12 x j')⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
    have h4 : Real.log (x : ℝ) ^ (1 / 10 : ℝ) ≤ q12 x j' := by
      unfold q12; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    exact (Real.exp_le_exp.mpr h4).trans_lt (lt_of_lt_of_le h2 h3)
  have hY_gt : 8 * (L ^ A0) ^ 3 < Y := by
    obtain ⟨a, ha, hjva⟩ := hne_jv
    have h0v := q0v hjva
    have hprod : jx x h k J = ((q02 x h j0) ×ˢ (q15 x h rest)).image (fun p => p.1 * p.2) := by
      unfold jx; rw [hsort]; rfl
    rw [hprod, Finset.mem_image] at ha
    obtain ⟨⟨p0, b0⟩, hpb, rfl⟩ := ha
    rw [Finset.mem_product] at hpb
    have hnd := Finset.sort_nodup (q0i J k) (· ≤ ·)
    rw [hsort, List.nodup_cons] at hnd
    have hb1 : 1 ≤ b0 := (q1v (by omega) hnd.2 b0 hpb.2).1
    have hp_le : (p0 : ℝ) ≤ ((p0 * b0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right p0 hb1
    have hp_big := hp_gt_exp j0 p0 hpb.1
    dsimp [Y]; linarith [h0v.2.2]
  let P_lo : ℕ := ⌊Real.exp (q12 x j0)⌋₊
  let P_hi : ℕ := ⌊Real.exp (2 * q12 x j0)⌋₊
  have hPlo16 : 16 ≤ P_lo := Nat.le_floor (by
    have h4 : Real.log (x : ℝ) ^ (1 / 10 : ℝ) ≤ q12 x j0 := by
      unfold q12; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h16 : (16 : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) := by linarith [show (0 : ℝ) ≤ (L ^ A0) ^ 3 by positivity]
    exact h16.trans (Real.exp_le_exp.mpr h4))
  have hPhi16 : 16 ≤ P_hi := hPlo16.trans (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [qoe (by omega : 1 ≤ x) j0])))
  let dyadP : Finset ℕ := (Finset.Icc (Nat.log 2 P_lo) (Nat.log 2 P_hi)).image (fun r => 2 ^ r)
  have hdyad_cov : ∀ p ∈ q02 x h j0, ∃ P ∈ dyadP, P ≤ p ∧ p < 2 * P := by
    intro p hp
    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp0 : p ≠ 0 := (q1z hp).ne_zero
    refine ⟨2 ^ Nat.log 2 p, Finset.mem_image.mpr ⟨Nat.log 2 p, Finset.mem_Icc.mpr
      ⟨Nat.log_mono_right hI.1.le, Nat.log_mono_right hI.2⟩, rfl⟩, Nat.pow_log_le_self 2 hp0, ?_⟩
    simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
  have hdyad_disj : ∀ P1 ∈ dyadP, ∀ P2 ∈ dyadP, P1 ≠ P2 →
      Disjoint ((q02 x h j0).filter (fun p => P1 ≤ p ∧ p < 2 * P1))
               ((q02 x h j0).filter (fun p => P2 ≤ p ∧ p < 2 * P2)) := by
    intro P1 hP1 P2 hP2 hne
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hP1
    obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp hP2
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne (show r1 ≠ r2 from fun h => hne (congrArg (2 ^ ·) h)) with hlt | hgt
    · have : 2 * 2 ^ r1 ≤ 2 ^ r2 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 * 2 ^ r2 ≤ 2 ^ r1 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hdyad_bounds : ∀ P ∈ dyadP, Real.exp (L ^ (1 / 12 : ℝ)) ≤ (P : ℝ) ∧ (P : ℝ) ≤ Real.exp (2 * L ^ (1 / 4 : ℝ)) := by
    intro P hP
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hP
    rw [Finset.mem_Icc] at hr
    constructor
    · have h1 : P_lo < 2 * 2 ^ r := by
        calc P_lo < 2 ^ (Nat.log 2 P_lo + 1) := Nat.lt_pow_succ_log_self (by norm_num) P_lo
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 * 2 ^ r := by rw [pow_succ']
      have h4 : Real.log (x : ℝ) ^ (1 / 10 : ℝ) ≤ q12 x j0 := by
        unfold q12; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      have h2 : Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) / 2 ≤ (P_lo : ℝ) := by
        have hfl := Nat.lt_floor_add_one (Real.exp (q12 x j0))
        have h16 : (16 : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) := by
          linarith [show (0 : ℝ) ≤ (L ^ A0) ^ 3 by positivity]
        have hge := Real.exp_le_exp.mpr h4
        dsimp [P_lo]; linarith
      have h3 : L ^ (1 / 12 : ℝ) ≤ Real.log (x : ℝ) ^ (1 / 10 : ℝ) - Real.log 4 := by
        have ha : L ^ (1 / 12 : ℝ) ≤ (2 * L) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow hL_pos.le (by linarith) (by norm_num)
        have hb : (L / 2) ^ (1 / 10 : ℝ) ≤ Real.log (x : ℝ) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        linarith
      have h5 : (P_lo : ℝ) < 2 * ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast h1
      calc Real.exp (L ^ (1 / 12 : ℝ)) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ) - Real.log 4) := Real.exp_le_exp.mpr h3
        _ = Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) / 4 := by rw [Real.exp_sub, Real.exp_log (by norm_num)]
        _ ≤ ((2 ^ r : ℕ) : ℝ) := by linarith
    · have h1 : 2 ^ r ≤ P_hi := (Nat.pow_le_pow_right (by norm_num) hr.2).trans (Nat.pow_log_le_self 2 (by omega))
      have h2 : (P_hi : ℝ) ≤ Real.exp (2 * q12 x j0) := Nat.floor_le (Real.exp_pos _).le
      have h3 : 2 * q12 x j0 ≤ Real.log (x : ℝ) ^ (1 / 5 : ℝ) := q57 hx16 hj0_lt
      have h4 : Real.log (x : ℝ) ^ (1 / 5 : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) :=
        (Real.rpow_le_rpow (by linarith) hLx_le_2L (by norm_num)).trans hP_hi_ev
      exact ((by exact_mod_cast h1 : ((2 ^ r : ℕ) : ℝ) ≤ (P_hi : ℝ)).trans h2).trans (Real.exp_le_exp.mpr (h3.trans h4))
  have hdyad_card : (dyadP.card : ℝ) ≤ 2 * L := by
    have h1 : dyadP.card ≤ Nat.log 2 P_hi + 1 := by
      calc dyadP.card ≤ (Finset.Icc (Nat.log 2 P_lo) (Nat.log 2 P_hi)).card := Finset.card_image_le
        _ ≤ Nat.log 2 P_hi + 1 := by rw [Nat.card_Icc]; omega
    have h2 : ((2 ^ Nat.log 2 P_hi : ℕ) : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 5 : ℝ)) := by
      have ha : ((2 ^ Nat.log 2 P_hi : ℕ) : ℝ) ≤ (P_hi : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : P_hi ≠ 0)
      exact ha.trans ((Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (q57 hx16 hj0_lt)))
    have h3 := Real.log_le_log (by positivity) h2
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_exp] at h3
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 := by
        rw [← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]; linarith only [Real.exp_one_lt_d9]
      nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
    have h4 : (Nat.log 2 P_hi : ℝ) ≤ 2 * (2 * L ^ (1 / 4 : ℝ)) := by
      have hLx_nn : 0 ≤ Real.log (x : ℝ) := by linarith only [hLx_ge, le_max_right L0 64]
      have h5 := (Real.rpow_le_rpow hLx_nn hLx_le_2L (by norm_num)).trans hP_hi_ev
      nlinarith only [h3, hlog2, h5, Nat.cast_nonneg (α := ℝ) (Nat.log 2 P_hi)]
    have h5 : L ^ (1 / 4 : ℝ) ≤ L / 4 := by
      have h6 : (4 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
        have h64 : (4 : ℝ) ^ (4 / 3 : ℝ) ≤ (64 : ℝ) := by
          have ha : (4 : ℝ) ^ (4 / 3 : ℝ) ≤ (4 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          have h43 : (4 : ℝ) ^ (3 : ℝ) = 64 := by norm_num
          linarith only [ha, h43]
        calc (4 : ℝ) = ((4 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (64 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h64 (by norm_num)
          _ ≤ L ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hL64 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left h6 (Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)).le
      rw [← Real.rpow_add hL_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
      linarith only [hmul]
    have hcard_le : (dyadP.card : ℝ) ≤ (Nat.log 2 P_hi : ℝ) + 1 := by exact_mod_cast h1
    linarith only [hcard_le, h4, h5, hL64]
  let K_sep : ℝ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun ω a b m n r s =>
    (q5e ((((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) / ((h : ℝ) * Y)) : ℂ) *
      q2h (-(-ω) * (((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) / ((h : ℝ) * Y))
  have hqcr := qcr_comp (x := x) (h := h) (k := k) (M := M) (N := N) (J := J) (j := j) (A0 := A0) (v0 := v0) (β := β)
    hh1 hLA0_ge1 hY_gt hV_pos
  let A_set : Finset ℕ := (jx x h k J).filter (fun a => jv j a ≠ 0)
  have hq72_each : ∀ q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, ∀ j_arc ∈ (Finset.range q).filter (fun j_arc => j_arc.Coprime q),
      ∀ ω ∈ Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
      ‖q72_comp (jx x h k J) M N q h (q1n x) (q27 x h k J) Y v0 ω (j_arc : ℤ) (fun a => (jv j a : ℂ)) β K_sep‖ ≤
        (X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2) := by
    intro q hq j_arc _ ω hω
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_le : (q : ℝ) ≤ L ^ A0 :=
      (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ (⌊L ^ A0⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have : NeZero q := ⟨by omega⟩
    have : NeZero h := ⟨by omega⟩
    have : NeZero (q * h) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
    have hω_abs : |ω| ≤ 2 * L ^ A0 := abs_le.mpr ⟨by linarith only [hω.1], hω.2⟩
    have h1ω : 1 + |ω| ≤ 3 * L ^ A0 := by linarith only [hω_abs, hLA0_ge1]
    have hq72_filt : q72_comp (jx x h k J) M N q h (q1n x) (q27 x h k J) Y v0 ω (j_arc : ℤ) (fun a => (jv j a : ℂ)) β K_sep =
        q72_comp A_set M N q h (q1n x) (q27 x h k J) Y v0 ω (j_arc : ℤ) (fun a => (jv j a : ℂ)) β K_sep := by
      unfold q72_comp; congr 1
      have hfilt_sum : ∀ f : ℕ → ℂ, (∀ a ∈ jx x h k J, jv j a = 0 → f a = 0) →
          ∑ a ∈ jx x h k J, f a = ∑ a ∈ A_set, f a := fun f hf =>
        (Finset.sum_filter_of_ne (p := fun a => jv j a ≠ 0) fun a ha hne => fun h0 => hne (hf a ha h0)).symm
      rw [hfilt_sum _ fun a _ h0 => Finset.sum_eq_zero fun _ _ => by simp [h0]]
      refine Finset.sum_congr rfl fun a _ => hfilt_sum _ fun b _ h0 => by simp [h0]
    rw [hq72_filt]
    have hqZ : q ≤ q1n x := by
      unfold q1n
      refine Nat.le_floor ?_
      have h1 : (q : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (1 / 10 : ℝ)) := by
        have h3 : L ^ A0 ≤ (L ^ A0) ^ 3 := by
          calc L ^ A0 = L ^ A0 * 1 * 1 := by ring
            _ ≤ L ^ A0 * L ^ A0 * L ^ A0 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hLA0_ge1 (by positivity)) hLA0_ge1 zero_le_one (by positivity)
            _ = (L ^ A0) ^ 3 := by ring
        linarith
      exact h1.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
    have hp_cop_qh : ∀ j' p, p ∈ q02 x h j' → p.Coprime (q * h) := by
      intro j' p hp
      have hqp : q < p := by
        have h3 : L ^ A0 ≤ (L ^ A0) ^ 3 := by
          calc L ^ A0 = L ^ A0 * 1 * 1 := by ring
            _ ≤ L ^ A0 * L ^ A0 * L ^ A0 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hLA0_ge1 (by positivity)) hLA0_ge1 zero_le_one (by positivity)
            _ = (L ^ A0) ^ 3 := by ring
        exact_mod_cast (show (q : ℝ) < (p : ℝ) by linarith [hp_gt_exp j' p hp])
      exact ((q1z hp).coprime_iff_not_dvd.mpr fun hdvd => Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) hqp).mul_right (q5k hp)
    have hA_cop : ∀ a ∈ A_set, a.Coprime (q * h) := by
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).1
      have hsp := q1v (by omega : 1 ≤ x) (Finset.sort_nodup (q0i J k) (· ≤ ·)) a ha'
      refine Nat.coprime_of_dvd' fun p hp hpa hpqh => ?_
      obtain ⟨j', _, hp_mem⟩ := hsp.2.2.2.2 p hp hpa
      exact False.elim (hp.not_dvd_one ((hp_cop_qh j' p hp_mem) ▸ Nat.dvd_gcd (dvd_refl p) hpqh))
    have hA_rng : ∀ a ∈ A_set, Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y := by
      intro a ha
      have h0v := q0v (Finset.mem_filter.mp ha).2
      exact ⟨h0v.2.1.le, h0v.2.2.le⟩
    have hcm := q72_comp_char_mellin_bound hCG_pos hG_cont hG_dec hG_sep
      hM1 hN1 hq1 hh1 hqZ hV_pos hY_pos (v0 := v0) (ω := ω) hr_ge1 (j_arc : ℤ) (fun a => (jv j a : ℂ)) β hA_cop hA_rng hβcop
    let r_xh : ℝ := (X : ℝ) / (h : ℝ)
    let B_t0 : ℝ := r_xh * L ^ K1
    let Δ : ℝ := L ^ (-K2)
    let B_ξ : ℝ := L ^ (K2 + 2 * A0 + 10)
    let T_bad : ℝ := 2 * B_ξ + 32 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * C_grh / Δ
    let E_fp : ℝ := Real.exp (-(L ^ (1 / 2 : ℝ)))
    have hBt0_ge_r : r_xh ≤ B_t0 := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (by linarith) (by dsimp [K1, E_t, A_pos]; linarith [le_max_right A 1]))
    have hBt0_ge1 : 1 ≤ B_t0 := hr_ge1.trans hBt0_ge_r
    have hq34_eq : ∀ (ω' : ℝ) (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
        q34 A_set (q27 x h k J) Y ω' (fun a => (jv j a : ℂ)) (q * h) χ' s =
        q34 (jx x h k J) (q27 x h k J) Y ω' (fun a => (jv j a : ℂ)) (q * h) χ' s := by
      intro ω' χ' s; unfold q34; congr 1
      exact Finset.sum_filter_of_ne (p := fun a => jv j a ≠ 0) fun a _ hne h0 => hne (by simp [h0])
    have hq34_bd : ∀ (ω' : ℝ) (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
        ‖q34 A_set (q27 x h k J) Y ω' (fun a => (jv j a : ℂ)) (q * h) χ' s‖ ≤ 4 := by
      intro ω' χ' s; rw [hq34_eq]; exact qa5 (by omega) hV_pos hY_pos rfl χ' ω' s
    have hqh_le_exp : ((q * h : ℕ) : ℝ) ≤ Real.exp (L / 2) := by
      push_cast
      exact (mul_le_mul hq_le hh_le_exp2 hh_pos.le (by positivity)).trans hqh_le_X12
    have hTbad_le : T_bad ≤ L ^ (2 * K2 + 4 * A0 + 20) := by
      have h1 : 32 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) * C_grh / Δ ≤
          32 * (12020 * (3 * L ^ A0)) * (2 * L) * C_grh / L ^ (-K2) := by
        dsimp only [Δ]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hL_pos (-K2)).le
        refine mul_le_mul_of_nonneg_right ?_ hC_grh.le
        refine mul_le_mul ?_ hdyad_card (Nat.cast_nonneg _) (by positivity)
        have : 12020 * (1 + |ω|) ≤ 12020 * (3 * L ^ A0) := mul_le_mul_of_nonneg_left h1ω (by norm_num)
        linarith only [this]
      dsimp only [T_bad, B_ξ, Δ]; linarith only [h1, hTbad_ev]
    have hbad_loc : ∀ (ψ₁ : DirichletCharacter ℂ q) (χ : DirichletCharacter ℂ (q * h)) (t : ℝ),
        |t| ≤ B_t0 →
        Δ < ‖q34 A_set (q27 x h k J) Y ω (fun a => (jv j a : ℂ)) (q * h)
          (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) t‖ →
        χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁ = 1 ∧ |t| ≤ T_bad := by
      intro ψ₁ χ t ht hbad
      rw [hq34_eq] at hbad
      refine q34_bad_implies_principal_and_small_t hC_grh hgrh_rec hx16 hk hJcard hV_pos hY_pos rfl
        hsort (hrec_all j0 hj0_mem) hPlo16 hdyad_cov hdyad_disj hPmin16 hdyad_bounds
        (by dsimp [Δ]; positivity) (by dsimp [B_ξ]; positivity) (by positivity : (0 : ℝ) ≤ 10 * L)
        ?_ ?_ ?_ (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) hbad
      · intro ξ hξ
        have hξabs : |ξ| ≤ B_ξ := abs_le.mpr hξ
        have htri : |t + ξ| ≤ B_t0 + B_ξ := (abs_add_le t ξ).trans (add_le_add ht hξabs)
        have hBt0_le : B_t0 ≤ Real.exp L * L ^ K1 := by
          dsimp only [B_t0, r_xh]
          have h1 : (X : ℝ) / (h : ℝ) ≤ Real.exp L := by
            rw [← hX_eq_exp]; exact div_le_self hX_pos.le (by exact_mod_cast hh1)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        rw [← Real.log_exp (10 * L)]
        refine Real.log_le_log (by positivity) ?_
        have hsum : 2 + |t + ξ| + 2 * Real.exp (2 * L ^ (1 / 4 : ℝ)) ≤
            2 + Real.exp L * L ^ K1 + L ^ (K2 + 2 * A0 + 10) + 2 * Real.exp (2 * L ^ (1 / 4 : ℝ)) := by
          dsimp [B_ξ] at htri; linarith only [htri, hBt0_le]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hqh_le_exp (by norm_num)) hsum (by positivity) (by positivity)).trans hlog10_ev
      · dsimp only [B_ξ, Δ]
        have h1 : (1 + |ω|) ^ 2 ≤ (3 * L ^ A0) ^ 2 := pow_le_pow_left₀ (by positivity) h1ω 2
        have h2 : 12000 * (2 * Real.pi) * (1 + |ω|) ^ 2 / L ^ (K2 + 2 * A0 + 10) ≤
            12000 * (2 * Real.pi) * (3 * L ^ A0) ^ 2 / L ^ (K2 + 2 * A0 + 10) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hdyad_card (by norm_num)) h2 (by positivity) (by positivity)).trans hq46_tail_ev
      · dsimp only [Δ]
        have h1 : 8 * (12020 * (1 + |ω|)) * (dyadP.card : ℝ) ≤ 8 * (12020 * (3 * L ^ A0)) * (2 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1ω (by norm_num)) (by norm_num))
            hdyad_card (Nat.cast_nonneg _) (by positivity)
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hgrh_err_ev
    have hq2w_bad : ∀ (ψ₁ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T_bad →
        ‖q2w M h (q1n x) v0 (q * h) (DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁)⁻¹ t‖ ≤ E_fp := by
      intro ψ₁ t ht
      let T_fp : ℕ := ⌊(M : ℝ) ^ (1 / 10 : ℝ)⌋₊
      have hM_ge_exp : Real.exp (L * δ0) ≤ (M : ℝ) := by
        calc Real.exp (L * δ0) = (Real.exp L) ^ δ0 := Real.exp_mul L δ0
          _ = (X : ℝ) ^ δ0 := by rw [← hX_eq_exp]
          _ ≤ (M : ℝ) := hMge
      have hM10_ge : Real.exp (L * δ0 / 10) ≤ (M : ℝ) ^ (1 / 10 : ℝ) := by
        calc Real.exp (L * δ0 / 10) = (Real.exp (L * δ0)) ^ (1 / 10 : ℝ) := by
              rw [← Real.exp_mul]; congr 1; ring
          _ ≤ (M : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hM_ge_exp (by norm_num)
      have hTfp_ge1 : 1 ≤ T_fp := Nat.le_floor (by linarith)
      have hTfp_leM : T_fp ≤ M := Nat.floor_le_of_le (by
        calc (M : ℝ) ^ (1 / 10 : ℝ) ≤ (M : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by norm_num)
          _ = (M : ℝ) := Real.rpow_one _)
      have hZ_ge8 : 8 ≤ q1n x := Nat.le_floor (by
        have h9 : (9 : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (3 / 10 : ℝ)) := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 9)]
          exact Real.exp_le_exp.mpr (hZ_ge_log9.trans (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)))
        linarith)
      have hfp := hqfp (q * h) h M (q1n x) T_fp hM1 hZ_ge8 hTfp_ge1 hTfp_leM
        (DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁)⁻¹ (t + v0)
      unfold q2w
      refine hfp.trans ?_
      have hfp_t1 : 2 * C_M * (((q * h : ℕ) : ℝ) * (h : ℝ) * (2 + |t + v0|)) ^ eps * (T_fp : ℝ) *
          ((2 * M : ℕ) : ℝ) ^ (q0a (1 / 2 : ℝ) + eps) / (M : ℝ) ≤ E_fp / 2 := by
        have htv0 : 2 + |t + v0| ≤ Real.exp ((C_0 + 1) * L) := by
          have htri : |t + v0| ≤ T_bad + (X : ℝ) ^ C_0 := (abs_add_le t v0).trans (add_le_add ht hv0)
          have hXC0 : (X : ℝ) ^ C_0 = Real.exp (C_0 * L) := by rw [hX_eq_exp, ← Real.exp_mul]; congr 1; ring
          rw [hXC0] at htri; linarith
        have hbase : ((q * h : ℕ) : ℝ) * (h : ℝ) * (2 + |t + v0|) ≤ Real.exp ((C_0 + 2) * L) := by
          calc ((q * h : ℕ) : ℝ) * (h : ℝ) * (2 + |t + v0|)
              ≤ (Real.exp (L / 2) * Real.exp (L / 4)) * Real.exp ((C_0 + 1) * L) := by gcongr
            _ ≤ Real.exp L * Real.exp ((C_0 + 1) * L) := mul_le_mul_of_nonneg_right hQH_ev (Real.exp_pos _).le
            _ = Real.exp ((C_0 + 2) * L) := by rw [← Real.exp_add]; congr 1; ring
        have hpow_eps : (((q * h : ℕ) : ℝ) * (h : ℝ) * (2 + |t + v0|)) ^ eps ≤ Real.exp ((δ0 / 100) * L) := by
          calc _ ≤ (Real.exp ((C_0 + 2) * L)) ^ eps := Real.rpow_le_rpow (by positivity) hbase heps_pos.le
            _ = Real.exp (((C_0 + 2) * L) * eps) := (Real.exp_mul _ _).symm
            _ ≤ Real.exp ((δ0 / 100) * L) := Real.exp_le_exp.mpr (by
                have h1 : (C_0 + 2) * eps ≤ δ0 / 100 := by
                  calc (C_0 + 2) * eps ≤ (C_0 + 2) * (δ0 / (100 * (C_0 + 2))) :=
                        mul_le_mul_of_nonneg_left heps_le2 (by linarith)
                    _ = δ0 / 100 := by field_simp [(by linarith : (0 : ℝ) < C_0 + 2).ne']
                nlinarith only [h1, hL_pos])
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
        have hTfp_le : (T_fp : ℝ) ≤ (M : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
        have h2M_pow : ((2 * M : ℕ) : ℝ) ^ (q0a (1 / 2 : ℝ) + eps) ≤ 2 * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) := by
          have hq0a : q0a (1 / 2 : ℝ) = 3 / 4 := by unfold q0a; norm_num
          rw [hq0a]; push_cast
          calc (2 * (M : ℝ)) ^ (3 / 4 + eps) ≤ (2 * (M : ℝ)) ^ (3 / 4 + 1 / 100 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * M)) (by linarith)
            _ = (2 : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) :=
                Real.mul_rpow (by norm_num) hM_pos.le
            _ ≤ 2 * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) := by
                have h2le : (2 : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                rw [Real.rpow_one] at h2le
                exact mul_le_mul_of_nonneg_right h2le (by positivity)
        have hM_neg : (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) / (M : ℝ) ≤ Real.exp (-(14 / 100 * δ0) * L) := by
          have h1 : (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) / (M : ℝ) = (M : ℝ) ^ (-(14 / 100 : ℝ)) := by
            rw [← Real.rpow_add hM_pos, ← Real.rpow_sub_one hM_pos.ne']; norm_num
          rw [h1]
          calc (M : ℝ) ^ (-(14 / 100 : ℝ)) ≤ (Real.exp (L * δ0)) ^ (-(14 / 100 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hM_ge_exp (by norm_num)
            _ = Real.exp (-(14 / 100 * δ0) * L) := by rw [← Real.exp_mul]; congr 1; ring
        calc 2 * C_M * (((q * h : ℕ) : ℝ) * (h : ℝ) * (2 + |t + v0|)) ^ eps * (T_fp : ℝ) *
              ((2 * M : ℕ) : ℝ) ^ (q0a (1 / 2 : ℝ) + eps) / (M : ℝ)
            ≤ 2 * C_M * Real.exp ((δ0 / 100) * L) * (M : ℝ) ^ (1 / 10 : ℝ) *
              (2 * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ)) / (M : ℝ) := by gcongr
          _ = 2 * C_M * 2 * (Real.exp ((δ0 / 100) * L) *
              ((M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) / (M : ℝ))) := by ring
          _ ≤ 2 * C_M * 2 * (Real.exp ((δ0 / 100) * L) * Real.exp (-(14 / 100 * δ0) * L)) := by gcongr
          _ = 2 * C_M * 2 * Real.exp (-(13 / 100 * δ0) * L) := by rw [← Real.exp_add]; congr 2; ring
          _ ≤ 2 * C_M * 2 * Real.exp (-(δ0 / 20) * L) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hδ0_pos, hL_pos])) (by positivity)
          _ ≤ E_fp / 2 := hqfp1_ev
      have hfp_t2 : 192 * Real.exp 6 * ((q1n x : ℝ) ^ 6) * (T_fp : ℝ) ^ (-(1 / Real.log (q1n x : ℝ))) ≤ E_fp / 2 := by
        have hZ_le : (q1n x : ℝ) ≤ Real.exp (L ^ (1 / 3 : ℝ)) := by
          have h1 : (q1n x : ℝ) ≤ Real.exp (Real.log (x : ℝ) ^ (3 / 10 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
          have h2 : Real.log (x : ℝ) ^ (3 / 10 : ℝ) ≤ L ^ (1 / 3 : ℝ) :=
            (Real.rpow_le_rpow (by linarith only [hLx_ge, le_max_right L0 64]) hLx_le_2L (by norm_num)).trans hZ_exp_le
          exact h1.trans (Real.exp_le_exp.mpr h2)
        have hZ_pos : (0 : ℝ) < (q1n x : ℝ) := by exact_mod_cast (by omega : 0 < q1n x)
        have hlogZ_pos : 0 < Real.log (q1n x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q1n x))
        have hlogZ_le : Real.log (q1n x : ℝ) ≤ L ^ (1 / 3 : ℝ) := by
          rw [← Real.log_exp (L ^ (1 / 3 : ℝ))]; exact Real.log_le_log hZ_pos hZ_le
        have hTfp_ge : Real.exp (L * δ0 / 12) ≤ (T_fp : ℝ) := by
          have hfl := Nat.lt_floor_add_one ((M : ℝ) ^ (1 / 10 : ℝ))
          dsimp [T_fp]; linarith only [hfl, hM10_ge, hTfp3]
        have hTfp_pow : (T_fp : ℝ) ^ (-(1 / Real.log (q1n x : ℝ))) ≤ Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) := by
          calc (T_fp : ℝ) ^ (-(1 / Real.log (q1n x : ℝ)))
              ≤ (Real.exp (L * δ0 / 12)) ^ (-(1 / Real.log (q1n x : ℝ))) :=
                Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hTfp_ge (by rw [neg_nonpos]; positivity)
            _ = Real.exp (-(L * δ0 / 12 / Real.log (q1n x : ℝ))) := by rw [← Real.exp_mul]; congr 1; ring
            _ ≤ Real.exp (-(L * δ0 / 12 / L ^ (1 / 3 : ℝ))) := by
                refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity) hlogZ_pos hlogZ_le))
            _ = Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) := by
                congr 1
                have hL23 : L / L ^ (1 / 3 : ℝ) = L ^ (2 / 3 : ℝ) := by
                  rw [div_eq_iff (Real.rpow_pos_of_pos hL_pos _).ne', ← Real.rpow_add hL_pos,
                    show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
                calc -(L * δ0 / 12 / L ^ (1 / 3 : ℝ)) = -(δ0 / 12) * (L / L ^ (1 / 3 : ℝ)) := by ring
                  _ = -(δ0 / 12) * L ^ (2 / 3 : ℝ) := by rw [hL23]
        have hZ6 : (q1n x : ℝ) ^ 6 ≤ Real.exp (6 * L ^ (1 / 3 : ℝ)) := by
          calc (q1n x : ℝ) ^ 6 ≤ (Real.exp (L ^ (1 / 3 : ℝ))) ^ 6 := pow_le_pow_left₀ hZ_pos.le hZ_le 6
            _ = Real.exp (6 * L ^ (1 / 3 : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
        calc 192 * Real.exp 6 * (q1n x : ℝ) ^ 6 * (T_fp : ℝ) ^ (-(1 / Real.log (q1n x : ℝ)))
            ≤ 192 * Real.exp 6 * Real.exp (6 * L ^ (1 / 3 : ℝ)) * Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) := by gcongr
          _ ≤ E_fp / 2 := hqfp2_ev
      linarith only [hfp_t1, hfp_t2]
    have htriple : ∀ ξ ψ₁ ψ₂ : DirichletCharacter ℂ q,
        ((q : ℝ) / ((q * h).totient : ℝ)) *
          ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
            ∑ χ : DirichletCharacter ℂ (q * h),
              ‖q34 A_set (q27 x h k J) Y ω (fun a => (jv j a : ℂ)) (q * h)
                  (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) t *
                q2w M h (q1n x) v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
              ‖q34 A_set (q27 x h k J) Y (-ω) (fun a => (jv j a : ℂ)) (q * h)
                  ((χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ *
                    DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₂⁻¹) (u - t) *
                q2w M h (q1n x) (-v0) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t) *
                q30 N (fun n => star (β n)) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t)‖ ≤
          (X : ℝ)⁻¹ * L ^ (-E_t) := by
      intro ξ ψ₁ ψ₂
      have hBbeta1 : 1 ≤ L ^ C_beta := Real.one_le_rpow (by linarith) k0
      have hTbad_nn : 0 ≤ T_bad := add_nonneg
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hL_pos.le _))
        (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg (by norm_num) (by linarith only [abs_nonneg ω])))
          (Nat.cast_nonneg _)) hC_grh.le) (Real.rpow_nonneg hL_pos.le _))
      have hst := single_triple_ut_bound hCG_pos hG_cont hG_dec h_hls
        hM1 hN1 hq1 hh1 hV_pos hY_pos hBbeta1 (Real.rpow_pos_of_pos hL_pos (-K2)) hBt0_ge1 hTbad_nn
        (Real.exp_pos _).le hr_ge1 hBt0_ge_r (fun a => (jv j a : ℂ)) β hA_rng hβbd hq34_bd
        ξ ψ₁ ψ₂ (hbad_loc ψ₁) (hq2w_bad ψ₁)
      refine hst.trans ?_
      have h1_log_nn : 0 ≤ 1 + Real.log (4 * (X : ℝ)) := by
        have h4X1 : (1 : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (show 1 ≤ 4 * X by omega)
        linarith only [Real.log_nonneg h4X1]
      have h1_log : 1 + Real.log (4 * (X : ℝ)) ≤ 3 * L := by
        rw [Real.log_mul (by norm_num) hX_pos.ne']
        have hlog4 : Real.log 4 ≤ L := by
          have : (4 : ℝ) ≤ (X : ℝ) := by rw [hX_eq_exp]; linarith [Real.add_one_le_exp L]
          exact Real.log_le_log (by norm_num) this
        dsimp [L]; linarith
      have hCls_le : 4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 ≤
          4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3 := by
        have hsq : (L ^ C_beta) ^ 2 = L ^ (2 * C_beta) := by
          rw [← Real.rpow_natCast (L ^ C_beta) 2, ← Real.rpow_mul hL_pos.le]; push_cast; congr 1; ring
        rw [hsq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1_log_nn h1_log 3) (by positivity)
      have hrBt0 : r_xh / B_t0 = L ^ (-K1) := by
        dsimp only [B_t0]
        rw [Real.rpow_neg hL_pos.le]; field_simp [(by linarith : (0 : ℝ) < r_xh).ne', (Real.rpow_pos_of_pos hL_pos K1).ne']
      have hBt0r : B_t0 / r_xh = L ^ K1 := by
        dsimp only [B_t0]; field_simp [(by linarith : (0 : ℝ) < r_xh).ne']
      have hLK1_ge1 : 1 ≤ L ^ K1 := Real.one_le_rpow (by linarith) (by dsimp [K1, E_t, A_pos]; linarith [le_max_right A 1])
      have hLnegK1_le1 : L ^ (-K1) ≤ 1 := by
        rw [Real.rpow_neg hL_pos.le]; exact inv_le_one_of_one_le₀ hLK1_ge1
      have hqh_tot : ((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ) ≤ 2 * L := by
        have hphi_pos : (0 : ℝ) < ((q * h).totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq1 hh1)
        rw [div_le_iff₀ hphi_pos, mul_comm (2 * L)]
        refine (qc3 (Nat.mul_pos hq1 hh1)).trans (mul_le_mul_of_nonneg_left ?_ hphi_pos.le)
        have h2pow : (2 : ℝ) ^ (q * h).primeFactors.card ≤ ((q * h : ℕ) : ℝ) := by
          have hnat : 2 ^ (q * h).primeFactors.card ≤ q * h := by
            calc 2 ^ (q * h).primeFactors.card = ∏ _p ∈ (q * h).primeFactors, 2 := by rw [Finset.prod_const]
              _ ≤ ∏ p ∈ (q * h).primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
              _ ≤ q * h := Nat.le_of_dvd (Nat.mul_pos hq1 hh1) (Nat.prod_primeFactors_dvd (q * h))
          exact_mod_cast hnat
        have hlg := Real.log_le_log (by positivity) (h2pow.trans hqh_le_exp)
        rw [Real.log_pow, Real.log_exp] at hlg
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 := by
            rw [← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]; linarith only [Real.exp_one_lt_d9]
          nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
        nlinarith only [hlg, hlog2, hL64, Nat.cast_nonneg (α := ℝ) (q * h).primeFactors.card]
      have hBsq : (L ^ C_beta) ^ 2 = L ^ (2 * C_beta) := by
        rw [← Real.rpow_natCast (L ^ C_beta) 2, ← Real.rpow_mul hL_pos.le]; push_cast; congr 1; ring
      have hterm1 : C_G * (1 + |ω|) ^ 4 * (256 * (2 * Real.pi) ^ 3 * (q : ℝ) * (L ^ C_beta) ^ 2 / (X : ℝ) ^ 2) ≤
          (X : ℝ)⁻¹ * (L ^ (-E_t) / 4) := by
        rw [hBsq, show (X : ℝ) ^ 2 = (X : ℝ) * (X : ℝ) by ring, ← div_div, div_eq_mul_inv _ (X : ℝ),
          mul_comm _ (X : ℝ)⁻¹, ← mul_assoc, mul_comm (C_G * (1 + |ω|) ^ 4) (X : ℝ)⁻¹, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hX_pos.le)
        rw [hX_eq_exp]
        calc C_G * (1 + |ω|) ^ 4 * (256 * (2 * Real.pi) ^ 3 * (q : ℝ) * L ^ (2 * C_beta) / Real.exp L)
            = C_G * (1 + |ω|) ^ 4 * (256 * (2 * Real.pi) ^ 3 * (q : ℝ) * L ^ (2 * C_beta)) / Real.exp L := by ring
          _ ≤ C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 * L ^ (2 * C_beta)) / Real.exp L := by gcongr
          _ ≤ L ^ (-E_t) / 4 := hT1_ev
      have hterm2 : C_G * (1 + |ω|) ^ 4 * (256 * (2 * Real.pi) ^ 3 * (q : ℝ) *
          (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
          ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ)) ≤ (X : ℝ)⁻¹ * (L ^ (-E_t) / 4) := by
        rw [div_eq_mul_inv _ (X : ℝ), mul_comm _ (X : ℝ)⁻¹, ← mul_assoc, mul_comm (C_G * (1 + |ω|) ^ 4) (X : ℝ)⁻¹, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hX_pos.le)
        have h17 : r_xh / B_t0 + 16 * (r_xh / B_t0) ^ 2 ≤ 17 * L ^ (-K1) := by
          rw [hrBt0]; nlinarith only [hLnegK1_le1, Real.rpow_pos_of_pos hL_pos (-K1)]
        have hCls_nn : 0 ≤ 4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 :=
          mul_nonneg (by positivity) (pow_nonneg h1_log_nn 3)
        calc C_G * (1 + |ω|) ^ 4 * (256 * (2 * Real.pi) ^ 3 * (q : ℝ) *
              (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
              (r_xh / B_t0 + 16 * (r_xh / B_t0) ^ 2))
            ≤ C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 *
              (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ (-K1))) := by gcongr
          _ ≤ L ^ (-E_t) / 4 := hT2_ev
      have hterm3 : C_G * (1 + |ω|) ^ 4 * (16 * (2 * Real.pi) * (q : ℝ) * Δ *
          (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
          (B_t0 / r_xh + 16) / (X : ℝ)) ≤ (X : ℝ)⁻¹ * (L ^ (-E_t) / 4) := by
        rw [div_eq_mul_inv _ (X : ℝ), mul_comm _ (X : ℝ)⁻¹, ← mul_assoc, mul_comm (C_G * (1 + |ω|) ^ 4) (X : ℝ)⁻¹, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hX_pos.le)
        have h17 : B_t0 / r_xh + 16 ≤ 17 * L ^ K1 := by rw [hBt0r]; linarith
        have hCls_nn : 0 ≤ 4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 :=
          mul_nonneg (by positivity) (pow_nonneg h1_log_nn 3)
        calc C_G * (1 + |ω|) ^ 4 * (16 * (2 * Real.pi) * (q : ℝ) * Δ *
              (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
              (B_t0 / r_xh + 16))
            ≤ C_G * (3 * L ^ A0) ^ 4 * (16 * (2 * Real.pi) * L ^ A0 * L ^ (-K2) *
              (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ K1)) := by
              dsimp only [Δ]; gcongr
          _ ≤ L ^ (-E_t) / 4 := hT3_ev
      have hterm4 : C_G * (1 + |ω|) ^ 4 * (64 * (2 * Real.pi) * (((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ)) *
          (L ^ C_beta) ^ 2 * T_bad * E_fp / (X : ℝ)) ≤ (X : ℝ)⁻¹ * (L ^ (-E_t) / 4) := by
        rw [hBsq, div_eq_mul_inv _ (X : ℝ), mul_comm _ (X : ℝ)⁻¹, ← mul_assoc, mul_comm (C_G * (1 + |ω|) ^ 4) (X : ℝ)⁻¹, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hX_pos.le)
        have hpart1 : C_G * (1 + |ω|) ^ 4 ≤ C_G * (3 * L ^ A0) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [abs_nonneg ω]) h1ω 4) hCG_pos.le
        have hpart2 : 64 * (2 * Real.pi) * (((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ)) * L ^ (2 * C_beta) * T_bad ≤
            64 * (2 * Real.pi) * (2 * L) * L ^ (2 * C_beta) * L ^ (2 * K2 + 4 * A0 + 20) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hqh_tot (by positivity))
              (Real.rpow_nonneg hL_pos.le _))
            hTbad_le hTbad_nn (by positivity)
        have hpart : C_G * (1 + |ω|) ^ 4 * (64 * (2 * Real.pi) * (((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ)) *
              L ^ (2 * C_beta) * T_bad * E_fp) ≤
            C_G * (3 * L ^ A0) ^ 4 * (64 * (2 * Real.pi) * (2 * L) * L ^ (2 * C_beta) *
              L ^ (2 * K2 + 4 * A0 + 20) * Real.exp (-(L ^ (1 / 2 : ℝ)))) :=
          mul_le_mul hpart1 (mul_le_mul_of_nonneg_right hpart2 (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
              (Real.rpow_nonneg hL_pos.le _)) hTbad_nn) (Real.exp_pos _).le)
            (by positivity)
        exact hpart.trans hT4_ev
      have hsum4 : C_G * (1 + |ω|) ^ 4 * (
          256 * (2 * Real.pi) ^ 3 * (q : ℝ) * (L ^ C_beta) ^ 2 / (X : ℝ) ^ 2 +
          256 * (2 * Real.pi) ^ 3 * (q : ℝ) * (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
            ((r_xh / B_t0) + 16 * (r_xh / B_t0) ^ 2) / (X : ℝ) +
          16 * (2 * Real.pi) * (q : ℝ) * Δ * (4 * Real.exp 1 * Real.sqrt Real.pi * (L ^ C_beta) ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3) *
            (B_t0 / r_xh + 16) / (X : ℝ) +
          64 * (2 * Real.pi) * (((q * h : ℕ) : ℝ) / ((q * h).totient : ℝ)) * (L ^ C_beta) ^ 2 * T_bad * E_fp / (X : ℝ)) ≤
          (X : ℝ)⁻¹ * L ^ (-E_t) := by linarith only [hterm1, hterm2, hterm3, hterm4]
      exact hsum4
    have hcard_q : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ L ^ A0 := by
      rw [card_dirichlet_eq_totient]
      exact (by exact_mod_cast Nat.totient_le q : (q.totient : ℝ) ≤ (q : ℝ)).trans hq_le
    refine hcm.trans ?_
    have hsum_triples : (∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
        ((q : ℝ) / ((q * h).totient : ℝ)) *
          ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
            ∑ χ : DirichletCharacter ℂ (q * h),
              ‖q34 A_set (q27 x h k J) Y ω (fun a => (jv j a : ℂ)) (q * h)
                  (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) t *
                q2w M h (q1n x) v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
              ‖q34 A_set (q27 x h k J) Y (-ω) (fun a => (jv j a : ℂ)) (q * h)
                  ((χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ *
                    DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₂⁻¹) (u - t) *
                q2w M h (q1n x) (-v0) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t) *
                q30 N (fun n => star (β n)) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t)‖) ≤
        (L ^ A0) ^ 3 * ((X : ℝ)⁻¹ * L ^ (-E_t)) := by
      calc _ ≤ ∑ _ξ : DirichletCharacter ℂ q, ∑ _ψ₁ : DirichletCharacter ℂ q, ∑ _ψ₂ : DirichletCharacter ℂ q,
              ((X : ℝ)⁻¹ * L ^ (-E_t)) :=
            Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun ψ₁ _ => Finset.sum_le_sum fun ψ₂ _ => htriple ξ ψ₁ ψ₂
        _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ) ^ 3 * ((X : ℝ)⁻¹ * L ^ (-E_t)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ (L ^ A0) ^ 3 * ((X : ℝ)⁻¹ * L ^ (-E_t)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_q 3) (by positivity)
    have hpull : ((X : ℝ) * Y) ^ 2 * ((q : ℝ) / ((q * h).totient : ℝ)) *
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
            ∑ χ : DirichletCharacter ℂ (q * h),
              ‖q34 A_set (q27 x h k J) Y ω (fun a => (jv j a : ℂ)) (q * h)
                  (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) t *
                q2w M h (q1n x) v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
              ‖q34 A_set (q27 x h k J) Y (-ω) (fun a => (jv j a : ℂ)) (q * h)
                  ((χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ *
                    DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₂⁻¹) (u - t) *
                q2w M h (q1n x) (-v0) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t) *
                q30 N (fun n => star (β n)) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t)‖ =
        ((X : ℝ) * Y) ^ 2 *
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ((q : ℝ) / ((q * h).totient : ℝ)) *
            ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
              ∑ χ : DirichletCharacter ℂ (q * h),
                ‖q34 A_set (q27 x h k J) Y ω (fun a => (jv j a : ℂ)) (q * h)
                    (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₁) t *
                  q2w M h (q1n x) v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
                ‖q34 A_set (q27 x h k J) Y (-ω) (fun a => (jv j a : ℂ)) (q * h)
                    ((χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ *
                      DirichletCharacter.changeLevel (dvd_mul_right q h) ψ₂⁻¹) (u - t) *
                  q2w M h (q1n x) (-v0) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t) *
                  q30 N (fun n => star (β n)) (q * h) (χ * DirichletCharacter.changeLevel (dvd_mul_right q h) ξ)⁻¹ (u - t)‖ := by
      simp_rw [← Finset.mul_sum]; ring
    rw [hpull]
    calc ((X : ℝ) * Y) ^ 2 * _ ≤ ((X : ℝ) * Y) ^ 2 * ((L ^ A0) ^ 3 * ((X : ℝ)⁻¹ * L ^ (-E_t))) :=
          mul_le_mul_of_nonneg_left hsum_triples (sq_nonneg _)
      _ = (X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2) := by
          have hpow3 : (L ^ A0) ^ 3 * L ^ (-E_t) = L ^ (-A_pos - 3 * A0 - 2) := by
            rw [← Real.rpow_natCast (L ^ A0) 3, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]
            push_cast; congr 1; dsimp [E_t]; ring
          calc ((X : ℝ) * Y) ^ 2 * ((L ^ A0) ^ 3 * ((X : ℝ)⁻¹ * L ^ (-E_t)))
              = (((X : ℝ) * Y) ^ 2 * (X : ℝ)⁻¹) * ((L ^ A0) ^ 3 * L ^ (-E_t)) := by ring
            _ = (X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2) := by
                rw [hpow3]; field_simp [hX_pos.ne']
  rw [hqcr, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY_pos.le]
  have hsum_bd : ‖∑ q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, ∑ j_arc ∈ (Finset.range q).filter (fun j_arc => j_arc.Coprime q),
        ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
          q72_comp (jx x h k J) M N q h (q1n x) (q27 x h k J) Y v0 ω (j_arc : ℤ) (fun a => (jv j a : ℂ)) β K_sep‖ ≤
      (L ^ A0) ^ 2 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))) := by
    calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, ∑ j_arc ∈ (Finset.range q).filter (fun j_arc => j_arc.Coprime q),
            ‖∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
              q72_comp (jx x h k J) M N q h (q1n x) (q27 x h k J) Y v0 ω (j_arc : ℤ) (fun a => (jv j a : ℂ)) β K_sep‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, ∑ _j_arc ∈ (Finset.range q).filter (fun j_arc => j_arc.Coprime q),
            ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))) := by
          refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun j_arc hj_arc => ?_
          have hvol : volume.real (Set.Icc (-2 * L ^ A0) (2 * L ^ A0)) = 4 * L ^ A0 := by
            rw [Real.volume_real_Icc_of_le (by linarith)]; ring
          calc ‖∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0), _‖
              ≤ ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2)) * volume.real (Set.Icc (-2 * L ^ A0) (2 * L ^ A0)) :=
                norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
                  (fun ω hω => hq72_each q hq j_arc hj_arc ω hω)
            _ = (4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2)) := by rw [hvol]; ring
      _ ≤ ∑ _q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, (L ^ A0 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2)))) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (((Finset.range q).filter (fun j_arc => j_arc.Coprime q)).card : ℝ) ≤ L ^ A0 := by
            have h1 : ((Finset.range q).filter (fun j_arc => j_arc.Coprime q)).card ≤ q :=
              (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
            have h2 : (q : ℝ) ≤ L ^ A0 :=
              (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ (⌊L ^ A0⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
            exact (by exact_mod_cast h1 : (((Finset.range q).filter _).card : ℝ) ≤ (q : ℝ)).trans h2
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (L ^ A0) ^ 2 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : ((⌊L ^ A0⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ L ^ A0 := by
            simp only [Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
          have hnn : 0 ≤ L ^ A0 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))) := by positivity
          calc ((⌊L ^ A0⌋₊ + 1 - 1 : ℕ) : ℝ) * (L ^ A0 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))))
              ≤ L ^ A0 * (L ^ A0 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2)))) :=
                mul_le_mul_of_nonneg_right hcard hnn
            _ = (L ^ A0) ^ 2 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))) := by ring
  calc Y⁻¹ * ‖∑ q ∈ Finset.Icc 1 ⌊L ^ A0⌋₊, _‖
      ≤ Y⁻¹ * ((L ^ A0) ^ 2 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2)))) :=
        mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hY_pos.le)
    _ = (X : ℝ) * Y * (4 * L ^ (-(2 : ℝ)) * L ^ (-A_pos)) := by
        have hpow : (L ^ A0) ^ 2 * L ^ A0 * L ^ (-A_pos - 3 * A0 - 2) = L ^ (-(2 : ℝ)) * L ^ (-A_pos) := by
          rw [← Real.rpow_natCast (L ^ A0) 2, ← Real.rpow_mul hL_pos.le,
            ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
          push_cast; congr 1; ring
        calc Y⁻¹ * ((L ^ A0) ^ 2 * ((4 * L ^ A0) * ((X : ℝ) * Y ^ 2 * L ^ (-A_pos - 3 * A0 - 2))))
            = (X : ℝ) * (Y⁻¹ * Y ^ 2) * (4 * ((L ^ A0) ^ 2 * L ^ A0 * L ^ (-A_pos - 3 * A0 - 2))) := by ring
          _ = (X : ℝ) * Y * (4 * L ^ (-(2 : ℝ)) * L ^ (-A_pos)) := by
              rw [hpow]; field_simp [hY_pos.ne']
    _ ≤ (X : ℝ) * Y * L ^ (-A) := by
        have h4L2 : 4 * L ^ (-(2 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg hL_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            ← div_eq_mul_inv, div_le_one (sq_pos_of_pos hL_pos)]
          nlinarith only [hL64]
        have hA_le : L ^ (-A_pos) ≤ L ^ (-A) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_max_left A 1))
        have hprod : 4 * L ^ (-(2 : ℝ)) * L ^ (-A_pos) ≤ L ^ (-A) :=
          (mul_le_of_le_one_left (Real.rpow_pos_of_pos hL_pos _).le h4L2).trans hA_le
        exact mul_le_mul_of_nonneg_left hprod (by positivity)

theorem qfx_comp_subexp_inst (k : ℕ) (hk : 1 ≤ k)
    {A0 C_beta C_0 : ℝ} (vu : 0 ≤ A0) (k0 : 0 ≤ C_beta) (hC0 : 0 ≤ C_0) (A : ℝ) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ ∀ x h M N : ℕ, ∀ J : Finset ℕ, ∀ β : ℕ → ℂ, ∀ j : ℤ, ∀ v0 : ℝ,
      x0 ≤ x → 1 ≤ h → (h : ℝ) ≤ Real.exp (2 * Real.log (x : ℝ) ^ ((1 : ℝ) / 3)) →
      1 ≤ M → 1 ≤ N → x ≤ 4 * (M * N) → M * N ≤ 2 * x →
      ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (M : ℝ) →
      ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (N : ℝ) →
      J ∈ (Finset.range (q6j x)).powersetCard (3 * k) →
      |v0| ≤ ((M * N : ℕ) : ℝ) ^ C_0 →
      (∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ C_beta) →
      (∀ n ∈ Finset.Ioc N (2 * N), β n ≠ 0 → n.Coprime h ∧ ∀ p ∈ n.primeFactors, q1n x < p) →
      let α_pure : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
          q25 (q1n x) m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)
      ‖q71_comp x h k J M N α_pure β j A0‖ ≤
        ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * (Real.log ((M * N : ℕ) : ℝ)) ^ (-A) := by
  obtain ⟨C_G, hCG_pos, hG_dec0⟩ := GoldbachSubexp.G2D_hat_decay (qod ⊤) (fun x hx => q8j hx)
  obtain ⟨C_grh, hC_grh, hgrh_rec⟩ := GoldbachSubexp.grh_twisted_prime_reciprocal_sum
  let G2D_flip : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℂ := fun ψ r_xh ω t u =>
    GoldbachSubexp.G2D_hat ψ r_xh (-ω) t u
  have hG_cont : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω : ℝ),
      Continuous (Function.uncurry (fun t u : ℝ => G2D_flip q5e r_xh ω t u)) := by
    intro r_xh hr ω
    have hH := GoldbachSubexp.H2D_hat_continuous (qod ⊤) (fun x hx => q8j hx) hr (-ω)
    have hlin : Continuous (fun p : ℝ × ℝ => (p.1 / (2 * Real.pi * r_xh), p.2 / (2 * Real.pi))) :=
      (continuous_fst.div_const _).prodMk (continuous_snd.div_const _)
    have heq : Function.uncurry (fun t u : ℝ => G2D_flip q5e r_xh ω t u) =
        fun p : ℝ × ℝ => (((2 * Real.pi) ^ 2 * r_xh : ℝ) : ℂ)⁻¹ *
          Function.uncurry (fun ξ η : ℝ => GoldbachSubexp.H2D_hat q5e r_xh (-ω) ξ η)
            (p.1 / (2 * Real.pi * r_xh), p.2 / (2 * Real.pi)) := by
      funext ⟨t, u⟩; rfl
    rw [heq]
    exact continuous_const.mul (hH.comp hlin)
  have hG_dec : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω t u : ℝ),
      ‖G2D_flip q5e r_xh ω t u‖ ≤ C_G * (1 / r_xh) * (1 + |ω|) ^ 4 *
        (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)) := by
    intro r_xh hr ω t u
    simpa only [G2D_flip, abs_neg] using hG_dec0 hr (-ω) t u
  have hG_sep : ∀ {r_xh ω Y X u1 u2 : ℝ}, 1 ≤ r_xh → 0 < Y → 0 < X →
      Y * X ≤ u1 → u1 ≤ 16 * (Y * X) → Y * X ≤ u2 → u2 ≤ 16 * (Y * X) →
      (q5e ((u1 - u2) / (Y * X / r_xh)) : ℂ) * q2h (-(-ω) * ((u1 - u2) / (Y * X / r_xh))) =
        ∫ u : ℝ, ∫ t : ℝ, G2D_flip q5e r_xh ω t u *
          (((Y * X : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
          ((u1 : ℂ) ^ ((t : ℂ) * Complex.I)) *
          ((u2 : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)) :=
    fun hr hY hX h1l h1u h2l h2u =>
      GoldbachSubexp.G2D_hat_separation (qod ⊤) (fun x hx => q8j hx) hr hY hX h1l h1u h2l h2u
  have h_hls : ∀ (Q : ℕ) [NeZero Q] (X : ℕ), 1 ≤ X → ∀ (T : ℝ), 1 ≤ T → ∀ (c : ℕ → ℂ),
      (∑ χ : DirichletCharacter ℂ Q,
        ∫ t in Set.Icc (-T) T,
          ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp 1 * Real.sqrt Real.pi * (Q.totient : ℝ) * (T + 16 * (X : ℝ) / (Q : ℝ)) *
        ∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2 :=
    fun Q _ X hX T hT c => GoldbachSubexp.hybrid_large_sieve_dirichlet Q X hX T (by linarith) c
  have hgrh_rec' : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
      (A B : ℕ), 16 ≤ A → A ≤ B → B ≤ 2 * A → ∀ (u : ℝ),
      ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)‖ ≤
        C_grh * ((if χ = 1 then 1 / (1 + |u|) else 0) +
          (A : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (2 * (Q : ℝ) * (2 + |u| + (B : ℝ))) ^ 2) := by
    intro Q _ χ A B hA hAB hB u
    convert hgrh_rec Q χ A B hA hAB hB u
  exact qfx_comp_subexp GoldbachSubexp.grh_half hCG_pos hG_cont hG_dec hG_sep h_hls hC_grh hgrh_rec' k hk vu k0 hC0 A

end
end KcOmegaWindowPoisson.TypeIIMinusMajor
