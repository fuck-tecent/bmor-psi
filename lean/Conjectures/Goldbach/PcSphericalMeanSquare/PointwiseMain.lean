import Conjectures.Goldbach.PcSphericalMeanSquare.EulerTail

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs
open PCMom PCFourier PCDist
open scoped Classical

namespace PCSphere

def B_box (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ)
    (F G : ℕ → ℝ) : ℝ :=
  (((box_of b dstep σ ℓ r).card : ℝ)⁻¹) *
    ∑ x ∈ box_of b dstep σ ℓ r,
      F (valD b x) * G (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs

def D_of (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ) : ℝ :=
  B_box b dstep σ ℓ r eps (P0 b h) (P0 b h) -
    B_box b dstep σ ℓ r eps (M0 b h) (M0 b h)

def D_w_of (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ) : ℝ :=
  B_box b dstep σ ℓ r eps (P0_w b h) (P0_w b h) -
    B_box b dstep σ ℓ r eps (M0_w b h) (M0_w b h)

theorem W_of_eq_B_box {b dstep K : ℕ} {h : ℕ} {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ} {eps : ℤ}
    (hc : PCDist.Cases b dstep K) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr : ∀ j, r j ≤ K) (hl : ∀ j, PCDist.Caps b dstep K (ℓ j))
    (he : eps = -1 ∨ eps = 1) :
    W_of b dstep σ ℓ r eps = B_box b dstep σ ℓ r eps P_wt P_wt := by
  unfold W_of B_box
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have hy0 := (mem_box_bounds hc hs hr hl he hx).2.1
  dsimp only
  rw [ite_eq_left_iff.mpr fun h => (h hy0).elim]

theorem D_of_eq_bilinear (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ) :
    D_of b dstep σ ℓ r eps =
      B_box b dstep σ ℓ r eps (f0 b h) (P0 b h) +
        B_box b dstep σ ℓ r eps (M0 b h) (f0 b h) := by
  unfold D_of B_box f0
  rw [← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem D_w_of_eq_bilinear (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ) :
    D_w_of b dstep σ ℓ r eps =
      B_box b dstep σ ℓ r eps (f0_w b h) (P0_w b h) +
        B_box b dstep σ ℓ r eps (M0_w b h) (f0_w b h) := by
  unfold D_w_of B_box f0_w
  rw [← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem S_sing_le_logs_sq {X : ℕ} {N : ℤ} (hX : 10 ≤ X) (hN : N ≠ 0)
    (hN_le : N.natAbs ≤ 2 * X) :
    S_sing N ≤ 120 * (PCFourier.logs X) ^ 2 := by
  unfold S_sing
  rw [ite_eq_right_iff.mpr fun h => (hN h).elim]
  let A := N.natAbs
  have hA_pos : 1 ≤ A := Int.natAbs_pos.mpr hN
  have hsub : A.primeFactors.filter (fun p => 2 < p) ⊆ A.primeFactors := filter_subset _ _
  have hle_tot : ∏ p ∈ A.primeFactors.filter (fun p => 2 < p), ((p : ℝ) / ((p : ℝ) - 1)) ≤
      (A : ℝ) / (A.totient : ℝ) := by
    rw [totient_div_self_prod hA_pos, ← prod_sdiff hsub]
    have hge1 : 1 ≤ ∏ p ∈ A.primeFactors \ A.primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) / ((p : ℝ) - 1)) := by
      refine one_le_prod₀ fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).two_le
      rw [one_le_div (by linarith)]
      linarith
    have hnn : 0 ≤ ∏ p ∈ A.primeFactors.filter (fun p => 2 < p), ((p : ℝ) / ((p : ℝ) - 1)) := by
      refine prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    exact le_mul_of_one_le_left hnn hge1
  have hdiv : (A : ℝ) / (A.totient : ℝ) ≤ 30 * (Real.log ((A : ℝ) + 2)) ^ 2 :=
    div_totient_le hA_pos
  have hA_sq : (A : ℝ) + 2 ≤ (X : ℝ) ^ 2 := by
    have h1 : (A : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN_le
    have h2 : (10 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    nlinarith
  have hlog_le : Real.log ((A : ℝ) + 2) ≤ 2 * PCFourier.logs X := by
    have h1 : Real.log ((A : ℝ) + 2) ≤ Real.log ((X : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hA_sq
    rw [Real.log_pow] at h1
    unfold PCFourier.logs
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hnn_log : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    push_cast at h1
    linarith
  have hlogA_nn : 0 ≤ Real.log ((A : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) A])
  calc
    ∏ p ∈ A.primeFactors.filter (fun p => 2 < p), ((p : ℝ) / ((p : ℝ) - 1))
      ≤ 30 * (Real.log ((A : ℝ) + 2)) ^ 2 := hle_tot.trans hdiv
    _ ≤ 30 * (2 * PCFourier.logs X) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogA_nn hlog_le 2) (by norm_num)
    _ = 120 * (PCFourier.logs X) ^ 2 := by ring

theorem cell_LambdaQZ_corr (b : ℕ) (hb : 100 ≤ b) :
    ∃ C_cell c_cell : ℝ, ∃ h_cell : ℕ, 0 < C_cell ∧ 0 < c_cell ∧ 1000 ≤ h_cell ∧
      ∀ (dstep K h : ℕ) (hpos : 0 < h),
        1 ≤ h_low h →
        ∀ (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ) (q_hi : ℕ),
        h_cell ≤ h →
        PCDist.Cases b dstep K →
        (∀ j, σ j = 1 ∨ σ j = -1) →
        (∀ j, r j ≤ K) →
        (∀ j, PCDist.Caps b dstep K (ℓ j)) →
        (eps = -1 ∨ eps = 1) →
        N_of b dstep σ ℓ r eps ≠ 0 →
        let X₀ := q_hi * Y_cut b h
        let B_low := Fintype.piFinset (fun j : Fin (h_low h) =>
          I_set b dstep σ ℓ r ⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_of_le_mul (by linarith))⟩)
        |(B_low.card : ℝ)⁻¹ *
            (∑ x_low ∈ B_low,
              LambdaQZ (Q_cut (b ^ h)) ((X₀ + valD b x_low : ℕ) : ℤ) *
                LambdaQZ (Q_cut (b ^ h))
                  (N_of b dstep σ ℓ r eps + eps * ((X₀ + valD b x_low : ℕ) : ℤ))) -
          sing_of b dstep hpos σ ℓ r eps| ≤
          C_cell * Real.exp (-c_cell * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ))) := by
  obtain ⟨C_low, c_low, h_low0, hC_pos, hc_pos, hh0_1000, htail⟩ :=
    LambdaQZ_tail_corr_formula b hb
  obtain ⟨C_div20, hCd20, hdiv20⟩ := PCDist.divisorPower 20 (by decide)
  let c_cell : ℝ := min (c_low / 2) (1 / 40)
  have hcc_pos : 0 < c_cell := lt_min (by positivity) (by norm_num)
  let C_l2 : ℝ := 24 / ((c_low / 2) ^ 4)
  let C_e1 : ℝ := (b : ℝ) ^ 2 * 16 * 120 * 9 * C_low * C_l2
  let C_e2 : ℝ := (b : ℝ) ^ 2 * 48000000 * (2 * C_div20) * (2 * Real.sqrt (b : ℝ))
  refine ⟨C_e1 + C_e2 + 1, c_cell, max h_low0 1000, by dsimp [C_e1, C_e2, C_l2]; positivity,
    hcc_pos, le_max_right _ _, ?_⟩
  intro dstep K h hpos hhl σ ℓ r eps q_hi hh hc hs hr hl he hN X₀ B_low
  have hh0 : h_low0 ≤ h := (le_max_left _ _).trans hh
  have hh1000 : 1000 ≤ h := (le_max_right _ _).trans hh
  have hlow_le_h : h_low h ≤ h := by unfold h_low; omega
  let X := b ^ h
  let Q := Q_cut X
  let N := N_of b dstep σ ℓ r eps
  have hX10 : 10 ≤ X := by
    dsimp only [X]
    calc
      10 ≤ 100 ^ 2 := by decide
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      _ ≤ b ^ h := Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ h)
  have hL_ge1 : 1 ≤ Real.log ((X : ℝ)) := by
    have h3 : Real.exp 1 ≤ (X : ℝ) := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hx10 : (10 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10
      linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h3
  let H := h_low h - 1
  have hH_succ : H + 1 = h_low h := by dsimp only [H]; omega
  let j₀ : Fin h := ⟨0, hpos⟩
  let I₀ := I_set b dstep σ ℓ r j₀
  let lo_t : Fin H → ℕ := fun i => I_lo b dstep σ ℓ r ⟨i.1 + 1, by omega⟩
  let hi_t : Fin H → ℕ := fun i => I_hi b dstep σ ℓ r ⟨i.1 + 1, by omega⟩
  let B_tail := Fintype.piFinset (fun i : Fin H => Icc (lo_t i) (hi_t i))
  have hvalid : PCDist.Valid b
      (fun i => if hi' : i < H then (Icc (lo_t ⟨i, hi'⟩) (hi_t ⟨i, hi'⟩)).card else b) H := by
    intro i hi_lt
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hi_lt)]
    let idx : Fin h := ⟨i + 1, by omega⟩
    have hcard : (Icc (lo_t ⟨i, hi_lt⟩) (hi_t ⟨i, hi_lt⟩)).card = m_len b dstep (ℓ idx) (r idx) :=
      (I_set_eq (hs idx) (m_len_bounds hc (hr idx) (hl idx)).2.1).2.2
    rw [hcard]
    exact (PCDist.permitted hc (hr idx) (hl idx)).2
  have hI₀_pos : 0 < I₀.card := by
    dsimp only [I₀]
    rw [(I_set_eq (hs j₀) (m_len_bounds hc (hr j₀) (hl j₀)).2.1).2.2]
    have := (m_len_bounds hc (hr j₀) (hl j₀)).2.2.1
    omega
  have hBtail_pos : 0 < B_tail.card := by
    dsimp only [B_tail]
    rw [Fintype.card_piFinset]
    refine prod_pos fun i _ => ?_
    have hal := hvalid i.1 i.2
    dsimp only at hal
    rw [dite_eq_left_of_eq_true (eq_true i.2)] at hal
    exact lt_of_lt_of_le (by decide : 0 < 2) (PCDist.dims hal).2.1
  let cons_low : ℕ × (Fin H → ℕ) → (Fin (h_low h) → ℕ) := fun p j =>
    if hj0 : (j : ℕ) = 0 then p.1 else p.2 ⟨(j : ℕ) - 1, by omega⟩
  have hBlow_split :
      (B_low.card : ℝ)⁻¹ *
        ∑ x_low ∈ B_low,
          LambdaQZ Q ((X₀ + valD b x_low : ℕ) : ℤ) *
            LambdaQZ Q (N + eps * ((X₀ + valD b x_low : ℕ) : ℤ)) =
      (I₀.card : ℝ)⁻¹ * ∑ u₀ ∈ I₀, (B_tail.card : ℝ)⁻¹ * ∑ w ∈ B_tail,
        LambdaQZ Q (((X₀ : ℤ) + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ)) *
          LambdaQZ Q (N + eps * (((X₀ : ℤ) + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ))) := by
    have hcard_eq : (B_low.card : ℝ) = (I₀.card : ℝ) * (B_tail.card : ℝ) := by
      have h1 : B_low.card = I₀.card * B_tail.card := by
        dsimp only [B_low, I₀, B_tail, I_set]
        rw [Fintype.card_piFinset, Fintype.card_piFinset]
        let e : Fin (H + 1) ≃ Fin (h_low h) := finCongr hH_succ
        rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
        congr 1
      exact_mod_cast h1
    rw [hcard_eq, mul_inv_rev, mul_comm (B_tail.card : ℝ)⁻¹, mul_assoc, ← mul_sum]
    refine congrArg ((I₀.card : ℝ)⁻¹ * ·) ?_
    refine congrArg ((B_tail.card : ℝ)⁻¹ * ·) ?_
    rw [← sum_product']
    symm
    refine sum_bij (fun p _ => cons_low p) ?_ ?_ ?_ ?_
    · rintro ⟨u₀, w⟩ hp
      obtain ⟨hu₀, hw⟩ := mem_product.mp hp
      refine Fintype.mem_piFinset.mpr fun j => ?_
      dsimp only [cons_low]
      by_cases hj0 : (j : ℕ) = 0
      · rw [dite_eq_left_of_eq_true (eq_true hj0)]
        have hj_eq : (⟨j.1, lt_of_lt_of_le j.2 hlow_le_h⟩ : Fin h) = j₀ := Fin.ext hj0
        rwa [hj_eq]
      · rw [dite_eq_right_of_eq_false (eq_false hj0)]
        have hw_i := Fintype.mem_piFinset.mp hw ⟨(j : ℕ) - 1, by omega⟩
        dsimp only [lo_t, hi_t] at hw_i
        have hidx_eq : (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin h) =
            ⟨j.1, lt_of_lt_of_le j.2 hlow_le_h⟩ :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0))
        unfold I_set
        rwa [← hidx_eq]
    · rintro ⟨u₁, w₁⟩ _ ⟨u₂, w₂⟩ _ heq
      have hu : u₁ = u₂ := by
        have h0 := congrFun heq ⟨0, hhl⟩
        simpa [cons_low] using h0
      have hw : w₁ = w₂ := funext fun i => by
        have hi_eq := congrFun heq ⟨i.1 + 1, by omega⟩
        simpa [cons_low] using hi_eq
      exact Prod.ext hu hw
    · intro x hx
      let u₀ := x ⟨0, hhl⟩
      let w : Fin H → ℕ := fun i => x ⟨i.1 + 1, by omega⟩
      have hu₀ : u₀ ∈ I₀ := Fintype.mem_piFinset.mp hx ⟨0, hhl⟩
      have hw : w ∈ B_tail := Fintype.mem_piFinset.mpr fun i =>
        Fintype.mem_piFinset.mp hx ⟨i.1 + 1, by omega⟩
      refine ⟨(u₀, w), mem_product.mpr ⟨hu₀, hw⟩, funext fun j => ?_⟩
      dsimp only [cons_low, u₀, w]
      by_cases hj0 : (j : ℕ) = 0
      · rw [dite_eq_left_of_eq_true (eq_true hj0)]
        exact congrArg x (Fin.ext hj0.symm)
      · rw [dite_eq_right_of_eq_false (eq_false hj0)]
        exact congrArg x (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)))
    · rintro ⟨u₀, w⟩ _
      have hval : valD b (cons_low (u₀, w)) = u₀ + b * valD b w := by
        unfold valD
        let e : Fin (H + 1) ≃ Fin (h_low h) := finCongr hH_succ
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        have h0 : cons_low (u₀, w) (e 0) * b ^ ((e 0 : Fin (h_low h)) : ℕ) = u₀ := by
          dsimp only [e, cons_low]; simp
        rw [h0, mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        have hi_val : ((e i.succ : Fin (h_low h)) : ℕ) = i.1 + 1 := rfl
        have hi_cons : cons_low (u₀, w) (e i.succ) = w i := by
          dsimp only [cons_low]
          have hne0 : ((e i.succ : Fin (h_low h)) : ℕ) ≠ 0 := by
            rw [hi_val]; exact Nat.succ_ne_zero i.1
          rw [dite_eq_right_of_eq_false (eq_false hne0)]
          apply congrArg w
          exact Fin.ext (by simp [hi_val])
        rw [hi_cons, hi_val, pow_succ']
        ring
      dsimp only
      rw [hval]
      push_cast
      ring_nf
  rw [hBlow_split, ← rho_euler_eq_sing_of hpos hc hs hr hl he hN]
  have hrew_sing :
      (((I₀.card : ℝ)⁻¹) * ∑ u₀ ∈ I₀,
        (∑ u ∈ rad_divs b, c_rad u (u₀ : ℤ)) *
          (∑ v ∈ rad_divs b, c_rad v (N + eps * (u₀ : ℤ)))) *
        (∏' p : ℕ, (1 + euler_term b N p)) =
      (I₀.card : ℝ)⁻¹ * ∑ u₀ ∈ I₀,
        ∑ u ∈ rad_divs b, ∑ v ∈ rad_divs b,
          c_rad u (u₀ : ℤ) * c_rad v (N + eps * (u₀ : ℤ)) *
            (∏' p : ℕ, (1 + euler_term b N p)) := by
    rw [mul_assoc, sum_mul]
    refine congrArg ((I₀.card : ℝ)⁻¹ * ·) (sum_congr rfl fun u₀ _ => ?_)
    rw [sum_mul_sum, sum_mul]
    exact sum_congr rfl fun u _ => sum_mul _ _ _
  rw [hrew_sing, ← mul_sub, ← sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hQb_ge : 1 ≤ Q / b ∧ (X : ℝ) ^ ((1 / 5 : ℝ)) / (4 * (b : ℝ)) ≤ ((Q / b : ℕ) : ℝ) := by
    have hX_5 : (4 * (b : ℝ)) ^ 5 ≤ (X : ℝ) := by
      have hb100 : (100 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hb2 : (1024 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
      have h4b : (4 * (b : ℝ)) ^ 5 ≤ (b : ℝ) ^ 10 := by
        calc
          (4 * (b : ℝ)) ^ 5 = 1024 * (b : ℝ) ^ 5 := by ring
          _ ≤ (b : ℝ) ^ 2 * (b : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_right hb2 (pow_nonneg (by linarith) 5)
          _ = (b : ℝ) ^ 7 := by ring
          _ ≤ (b : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
      have hb10 : (b : ℝ) ^ 10 ≤ (X : ℝ) := by
        dsimp only [X]
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ h)
      exact h4b.trans hb10
    have hX_02 : 4 * (b : ℝ) ≤ (X : ℝ) ^ ((1 / 5 : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_5 (show (0 : ℝ) ≤ 1 / 5 by norm_num)
      rw [← Real.rpow_natCast (4 * (b : ℝ)) 5,
        ← Real.rpow_mul (by positivity : 0 ≤ 4 * (b : ℝ))] at h1
      simpa using h1
    have hX_244 : (X : ℝ) ^ ((1 / 5 : ℝ)) ≤ (X : ℝ) ^ ((244 / 1000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
    have hQ_gt : (X : ℝ) ^ ((1 / 5 : ℝ)) - 1 < (Q : ℝ) :=
      lt_of_le_of_lt (sub_le_sub_right hX_244 1) (Nat.sub_one_lt_floor _)
    have hQ_ge_2b : 2 * b ≤ Q := by
      have : (2 * (b : ℝ)) < (Q : ℝ) := by
        have hb_r : (100 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        linarith
      exact_mod_cast this.le
    have hQb1 : 1 ≤ Q / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hQb_r : (X : ℝ) ^ ((1 / 5 : ℝ)) / (4 * (b : ℝ)) ≤ ((Q / b : ℕ) : ℝ) := by
      have hdiv_lt : Q < b * (Q / b + 1) := by
        have h1 := Nat.lt_div_mul_add (a := Q) (by omega : 0 < b)
        nlinarith
      have hdiv_r : (Q : ℝ) ≤ (b : ℝ) * (((Q / b : ℕ) : ℝ) + 1) := by
        have hc_lt : (Q : ℝ) < ((b * (Q / b + 1) : ℕ) : ℝ) := by exact_mod_cast hdiv_lt
        push_cast at hc_lt
        linarith
      have hQb1_r : (1 : ℝ) ≤ ((Q / b : ℕ) : ℝ) := by exact_mod_cast hQb1
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
      have hb_le_mul : (b : ℝ) ≤ (b : ℝ) * ((Q / b : ℕ) : ℝ) :=
        le_mul_of_one_le_right hb_pos.le hQb1_r
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact ⟨hQb1, hQb_r⟩
  have hErr1_le : ((rad_divs b).card : ℝ) ^ 2 * (16 * S_sing N) *
      C_low * Real.exp (-c_low * Real.sqrt (Real.log (X : ℝ))) ≤
      C_e1 * Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ))) := by
    have hN_le : N.natAbs ≤ 2 * X := N_of_natAbs_le hc hs hr hl
    have hS_le : S_sing N ≤ 120 * (PCFourier.logs X) ^ 2 := S_sing_le_logs_sq hX10 hN hN_le
    have hrad_le : ((rad_divs b).card : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast rad_divs_card_le (by omega)
    have hlogs_eq : (PCFourier.logs X) ^ 2 = 9 * (Real.log (X : ℝ)) ^ 2 := by
      unfold PCFourier.logs; ring
    have hexp4 := Real.pow_div_factorial_le_exp
      ((c_low / 2) * Real.sqrt (Real.log (X : ℝ))) (by positivity) 4
    have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac4, div_le_iff₀ (by norm_num : (0 : ℝ) < 24), mul_pow] at hexp4
    have hsq4 : (Real.sqrt (Real.log (X : ℝ))) ^ 4 = (Real.log (X : ℝ)) ^ 2 := by
      calc
        (Real.sqrt (Real.log (X : ℝ))) ^ 4 = ((Real.sqrt (Real.log (X : ℝ))) ^ 2) ^ 2 := by ring
        _ = (Real.log (X : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by linarith)]
    rw [hsq4] at hexp4
    have hL2_exp : (Real.log (X : ℝ)) ^ 2 * Real.exp (-c_low * Real.sqrt (Real.log (X : ℝ))) ≤
        C_l2 * Real.exp (-(c_low / 2) * Real.sqrt (Real.log (X : ℝ))) := by
      dsimp only [C_l2]
      have h1 : (Real.log (X : ℝ)) ^ 2 ≤
          (24 / ((c_low / 2) ^ 4)) * Real.exp ((c_low / 2) * Real.sqrt (Real.log (X : ℝ))) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      calc
        (Real.log (X : ℝ)) ^ 2 * Real.exp (-c_low * Real.sqrt (Real.log (X : ℝ)))
          ≤ (24 / ((c_low / 2) ^ 4)) * Real.exp ((c_low / 2) * Real.sqrt (Real.log (X : ℝ))) *
              Real.exp (-c_low * Real.sqrt (Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (24 / ((c_low / 2) ^ 4)) * Real.exp (-(c_low / 2) * Real.sqrt (Real.log (X : ℝ))) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; ring
    have hexp_mono : Real.exp (-(c_low / 2) * Real.sqrt (Real.log (X : ℝ))) ≤
        Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hle_c : c_cell ≤ c_low / 2 := min_le_left _ _
      have hsq_nn : 0 ≤ Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_nonneg _
      nlinarith
    have hrad_sq : ((rad_divs b).card : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_le 2
    calc
      ((rad_divs b).card : ℝ) ^ 2 * (16 * S_sing N) *
          C_low * Real.exp (-c_low * Real.sqrt (Real.log (X : ℝ)))
        ≤ (b : ℝ) ^ 2 * (16 * (120 * (9 * (Real.log (X : ℝ)) ^ 2))) *
            C_low * Real.exp (-c_low * Real.sqrt (Real.log (X : ℝ))) := by
          rw [← hlogs_eq]
          have h1 : ((rad_divs b).card : ℝ) ^ 2 * (16 * S_sing N) ≤
              (b : ℝ) ^ 2 * (16 * (120 * (PCFourier.logs X) ^ 2)) :=
            mul_le_mul hrad_sq (mul_le_mul_of_nonneg_left hS_le (by norm_num))
              (mul_nonneg (by norm_num) (le_trans zero_le_one (S_sing_ge_one hN))) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hC_pos.le) (Real.exp_pos _).le
      _ = ((b : ℝ) ^ 2 * 16 * 120 * 9 * C_low) *
            ((Real.log (X : ℝ)) ^ 2 * Real.exp (-c_low * Real.sqrt (Real.log (X : ℝ)))) := by ring
      _ ≤ ((b : ℝ) ^ 2 * 16 * 120 * 9 * C_low) *
            (C_l2 * Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hL2_exp.trans (mul_le_mul_of_nonneg_left hexp_mono (by dsimp [C_l2]; positivity)))
            (by positivity)
      _ = C_e1 * Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ))) := by dsimp only [C_e1]; ring
  have hErr2_le : ((rad_divs b).card : ℝ) ^ 2 *
      ((48000000 : ℝ) * (N.natAbs.divisors.card : ℝ) / Real.sqrt ((Q / b : ℕ) : ℝ)) ≤
      C_e2 * Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ))) := by
    have hN_le : N.natAbs ≤ 2 * X := N_of_natAbs_le hc hs hr hl
    have hN_pos : 0 < N.natAbs := Int.natAbs_pos.mpr hN
    have htau20 : (N.natAbs.divisors.card : ℝ) ^ 20 ≤ C_div20 * (2 * (X : ℝ)) := by
      have h1 := hdiv20 N.natAbs hN_pos
      have h2 : (N.natAbs : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN_le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    have htau_le : (N.natAbs.divisors.card : ℝ) ≤ (2 * C_div20) * (X : ℝ) ^ ((1 / 20 : ℝ)) := by
      have h2C_ge1 : 1 ≤ 2 * C_div20 := by linarith
      have h2C_pow : 2 * C_div20 ≤ (2 * C_div20) ^ 20 := le_self_pow₀ h2C_ge1 (by decide)
      have hpow20 : (N.natAbs.divisors.card : ℝ) ^ 20 ≤
          ((2 * C_div20) * (X : ℝ) ^ ((1 / 20 : ℝ))) ^ 20 := by
        rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (X : ℝ))]
        have hexp1 : (1 / 20 : ℝ) * (20 : ℕ) = 1 := by norm_num
        rw [hexp1, Real.rpow_one]
        calc
          (N.natAbs.divisors.card : ℝ) ^ 20 ≤ (2 * C_div20) * (X : ℝ) := by linarith
          _ ≤ (2 * C_div20) ^ 20 * (X : ℝ) := mul_le_mul_of_nonneg_right h2C_pow (by positivity)
      exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity) hpow20
    have hsqrt_Qb : (X : ℝ) ^ ((1 / 10 : ℝ)) / (2 * Real.sqrt (b : ℝ)) ≤
        Real.sqrt ((Q / b : ℕ) : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hQb_ge.2
      rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity : 0 ≤ (X : ℝ))] at h1
      have h4b : Real.sqrt (4 * (b : ℝ)) = 2 * Real.sqrt (b : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
      rw [h4b] at h1
      have hexp10 : (1 / 5 : ℝ) * (1 / 2 : ℝ) = 1 / 10 := by norm_num
      rwa [hexp10] at h1
    have hdiv_Qb : (N.natAbs.divisors.card : ℝ) / Real.sqrt ((Q / b : ℕ) : ℝ) ≤
        (2 * C_div20) * (2 * Real.sqrt (b : ℝ)) * (X : ℝ) ^ ((-1 / 20 : ℝ)) := by
      have hp1 : 0 < (X : ℝ) ^ ((1 / 10 : ℝ)) / (2 * Real.sqrt (b : ℝ)) := by positivity
      have hp2 : 0 < Real.sqrt ((Q / b : ℕ) : ℝ) := lt_of_lt_of_le hp1 hsqrt_Qb
      calc
        (N.natAbs.divisors.card : ℝ) / Real.sqrt ((Q / b : ℕ) : ℝ)
          ≤ ((2 * C_div20) * (X : ℝ) ^ ((1 / 20 : ℝ))) /
              ((X : ℝ) ^ ((1 / 10 : ℝ)) / (2 * Real.sqrt (b : ℝ))) :=
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp1 hsqrt_Qb).trans
              (div_le_div_of_nonneg_right htau_le hp1.le)
        _ = (2 * C_div20) * (2 * Real.sqrt (b : ℝ)) *
              ((X : ℝ) ^ ((1 / 20 : ℝ)) * ((X : ℝ) ^ ((1 / 10 : ℝ)))⁻¹) := by
            rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
        _ = (2 * C_div20) * (2 * Real.sqrt (b : ℝ)) * (X : ℝ) ^ ((-1 / 20 : ℝ)) := by
            rw [← Real.rpow_neg (by positivity : 0 ≤ (X : ℝ)),
              ← Real.rpow_add (by positivity : 0 < (X : ℝ))]
            norm_num
    have hrpow_exp : (X : ℝ) ^ ((-1 / 20 : ℝ)) ≤
        Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ))) := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < (X : ℝ))]
      apply Real.exp_le_exp.mpr
      have hsq_le : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
        have h1 : (Real.sqrt (Real.log (X : ℝ))) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]
          nlinarith [hL_ge1]
        exact le_of_sq_le_sq h1 (by linarith)
      have hc_le : c_cell ≤ 1 / 40 := min_le_right _ _
      nlinarith [Real.sqrt_nonneg (Real.log (X : ℝ))]
    have hrad_sq : ((rad_divs b).card : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast rad_divs_card_le (by omega)) 2
    have h2C_nn : 0 ≤ (2 * C_div20) * (2 * Real.sqrt (b : ℝ)) :=
      mul_nonneg (by linarith) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    calc
      ((rad_divs b).card : ℝ) ^ 2 *
          ((48000000 : ℝ) * (N.natAbs.divisors.card : ℝ) / Real.sqrt ((Q / b : ℕ) : ℝ))
        = ((rad_divs b).card : ℝ) ^ 2 * (48000000 : ℝ) *
            ((N.natAbs.divisors.card : ℝ) / Real.sqrt ((Q / b : ℕ) : ℝ)) := by ring
      _ ≤ (b : ℝ) ^ 2 * (48000000 : ℝ) *
            ((2 * C_div20) * (2 * Real.sqrt (b : ℝ)) *
              Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hrad_sq (by norm_num))
            (hdiv_Qb.trans (mul_le_mul_of_nonneg_left hrpow_exp h2C_nn))
            (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
            (mul_nonneg (sq_nonneg _) (by norm_num))
      _ = C_e2 * Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ))) := by dsimp only [C_e2]; ring
  have hrow : ∀ u₀ ∈ I₀,
      |(B_tail.card : ℝ)⁻¹ * ∑ w ∈ B_tail,
          LambdaQZ Q (((X₀ : ℤ) + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ)) *
            LambdaQZ Q (N + eps * (((X₀ : ℤ) + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ))) -
        ∑ u ∈ rad_divs b, ∑ v ∈ rad_divs b,
          c_rad u (u₀ : ℤ) * c_rad v (N + eps * (u₀ : ℤ)) *
            (∏' p : ℕ, (1 + euler_term b N p))| ≤
      (C_e1 + C_e2 + 1) * Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ))) := by
    intro u₀ _
    have hmod_X0 : Int.ModEq (b : ℤ) ((X₀ : ℤ) + (u₀ : ℤ)) (u₀ : ℤ) := by
      have hdvd_Y : (b : ℤ) ∣ (X₀ : ℤ) := by
        dsimp only [X₀, Y_cut]
        have h1 : b ∣ b ^ h_low h := dvd_pow_self b (by omega)
        exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right h1 q_hi)
      simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr hdvd_Y).add (Int.ModEq.refl (u₀ : ℤ))
    have ht1 := htail h lo_t hi_t eps ((X₀ : ℤ) + (u₀ : ℤ)) N (u₀ : ℤ) hh0 he.symm hmod_X0 hvalid
    rw [ite_eq_right_iff.mpr fun h0 => (hN h0).elim] at ht1
    let Mid_u0 := ∑ u ∈ rad_divs b, ∑ v ∈ rad_divs b,
      c_rad u (u₀ : ℤ) * c_rad v (N + eps * (u₀ : ℤ)) *
        ∑ r ∈ (Icc 1 (min (Q / u) (Q / v))).filter (fun r => Squarefree r ∧ r.Coprime b),
          ramR r N / ((r.totient : ℝ) ^ 2)
    have ht2 : |Mid_u0 - ∑ u ∈ rad_divs b, ∑ v ∈ rad_divs b,
        c_rad u (u₀ : ℤ) * c_rad v (N + eps * (u₀ : ℤ)) *
          (∏' p : ℕ, (1 + euler_term b N p))| ≤
        ((rad_divs b).card : ℝ) ^ 2 *
          ((48000000 : ℝ) * (N.natAbs.divisors.card : ℝ) / Real.sqrt ((Q / b : ℕ) : ℝ)) := by
      dsimp only [Mid_u0]
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      let E_tail := (48000000 : ℝ) * (N.natAbs.divisors.card : ℝ) / Real.sqrt ((Q / b : ℕ) : ℝ)
      have hu_e : ∀ u ∈ rad_divs b,
          |∑ v ∈ rad_divs b, c_rad u (u₀ : ℤ) * c_rad v (N + eps * (u₀ : ℤ)) *
              ∑ r ∈ (Icc 1 (min (Q / u) (Q / v))).filter (fun r => Squarefree r ∧ r.Coprime b),
                ramR r N / ((r.totient : ℝ) ^ 2) -
            ∑ v ∈ rad_divs b, c_rad u (u₀ : ℤ) * c_rad v (N + eps * (u₀ : ℤ)) *
              (∏' p : ℕ, (1 + euler_term b N p))| ≤ ((rad_divs b).card : ℝ) * E_tail := by
        intro u hu
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hv_e : ∀ v ∈ rad_divs b,
            |c_rad u (u₀ : ℤ) * c_rad v (N + eps * (u₀ : ℤ)) *
                ∑ r ∈ (Icc 1 (min (Q / u) (Q / v))).filter (fun r => Squarefree r ∧ r.Coprime b),
                  ramR r N / ((r.totient : ℝ) ^ 2) -
              c_rad u (u₀ : ℤ) * c_rad v (N + eps * (u₀ : ℤ)) *
                (∏' p : ℕ, (1 + euler_term b N p))| ≤ E_tail := by
          intro v hv
          rw [← mul_sub, abs_mul, abs_mul]
          have hcu := c_rad_abs_le_one (mem_filter.mp hu).2 (u₀ : ℤ)
          have hcv := c_rad_abs_le_one (mem_filter.mp hv).2 (N + eps * (u₀ : ℤ))
          have hcc : |c_rad u (u₀ : ℤ)| * |c_rad v (N + eps * (u₀ : ℤ))| ≤ 1 :=
            (mul_le_mul hcu hcv (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          have hu_le : u ≤ b := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors (mem_filter.mp hu).1)
          have hv_le : v ≤ b := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors (mem_filter.mp hv).1)
          have hu_pos : 0 < u := Nat.pos_of_mem_divisors (mem_filter.mp hu).1
          have hv_pos : 0 < v := Nat.pos_of_mem_divisors (mem_filter.mp hv).1
          have hM_ge : Q / b ≤ min (Q / u) (Q / v) :=
            le_min (Nat.div_le_div_left hu_le hu_pos) (Nat.div_le_div_left hv_le hv_pos)
          have hM1 : 1 ≤ min (Q / u) (Q / v) := hQb_ge.1.trans hM_ge
          have het := euler_tprod_sub_finite_le (b := b) (N := N) (M := min (Q / u) (Q / v)) (by omega) hN hM1
          rw [abs_sub_comm]
          have hsq_mono : Real.sqrt ((Q / b : ℕ) : ℝ) ≤ Real.sqrt ((min (Q / u) (Q / v) : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hM_ge)
          have hdiv_mono : (48000000 : ℝ) * (N.natAbs.divisors.card : ℝ) /
              Real.sqrt ((min (Q / u) (Q / v) : ℕ) : ℝ) ≤ E_tail :=
            div_le_div_of_nonneg_left (by positivity)
              (Real.sqrt_pos.mpr (by exact_mod_cast hQb_ge.1)) hsq_mono
          exact (mul_le_of_le_one_left (abs_nonneg _) hcc).trans (het.trans hdiv_mono)
        calc
          ∑ v ∈ rad_divs b, _ ≤ ∑ _v ∈ rad_divs b, E_tail := sum_le_sum hv_e
          _ = ((rad_divs b).card : ℝ) * E_tail := by rw [sum_const, nsmul_eq_mul]
      calc
        ∑ u ∈ rad_divs b, _ ≤ ∑ _u ∈ rad_divs b, (((rad_divs b).card : ℝ) * E_tail) := sum_le_sum hu_e
        _ = ((rad_divs b).card : ℝ) ^ 2 * E_tail := by rw [sum_const, nsmul_eq_mul]; ring
    have htri := abs_sub_le
      ((B_tail.card : ℝ)⁻¹ * ∑ w ∈ B_tail,
        LambdaQZ Q (((X₀ : ℤ) + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ)) *
          LambdaQZ Q (N + eps * (((X₀ : ℤ) + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ))))
      Mid_u0
      (∑ u ∈ rad_divs b, ∑ v ∈ rad_divs b,
        c_rad u (u₀ : ℤ) * c_rad v (N + eps * (u₀ : ℤ)) *
          (∏' p : ℕ, (1 + euler_term b N p)))
    have hexp_pos : 0 < Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ))) := Real.exp_pos _
    have hsum_err :
        ((rad_divs b).card : ℝ) ^ 2 * (16 * S_sing N) * C_low *
            Real.exp (-c_low * Real.sqrt (Real.log (X : ℝ))) +
          ((rad_divs b).card : ℝ) ^ 2 *
            ((48000000 : ℝ) * (N.natAbs.divisors.card : ℝ) / Real.sqrt ((Q / b : ℕ) : ℝ)) ≤
        (C_e1 + C_e2 + 1) * Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ))) := by
      linarith [hErr1_le, hErr2_le, hexp_pos]
    exact (htri.trans (add_le_add ht1 ht2)).trans hsum_err
  calc
    (I₀.card : ℝ)⁻¹ * |∑ u₀ ∈ I₀, _|
      ≤ (I₀.card : ℝ)⁻¹ * ∑ u₀ ∈ I₀, |_ - _| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (I₀.card : ℝ)⁻¹ * ∑ _u₀ ∈ I₀,
          ((C_e1 + C_e2 + 1) * Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ)))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hrow) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (C_e1 + C_e2 + 1) * Real.exp (-c_cell * Real.sqrt (Real.log (X : ℝ))) := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast hI₀_pos.ne'), one_mul]

theorem cut_exponents_spec {h : ℕ} (hh : 1000 ≤ h) :
    let k_low := h_low h
    let k_Z := Nat.ceil ((985 : ℝ) * (h : ℝ) / 1000)
    1 ≤ k_low ∧ k_low < k_Z ∧ k_Z ≤ h ∧
      h / 250 ≤ k_Z - k_low ∧ h / 100 ≤ h - k_Z := by
  intro k_low k_Z
  have hk_low1 : 1 ≤ k_low := by dsimp only [k_low, h_low]; omega
  have hk_low_le : (k_low : ℝ) ≤ (98 : ℝ) * (h : ℝ) / 100 := by
    dsimp only [k_low, h_low]
    have hle : ((98 * h) / 100) * 100 ≤ 98 * h := Nat.div_mul_le_self _ _
    have hle_r : (((98 * h) / 100 : ℕ) : ℝ) * 100 ≤ 98 * (h : ℝ) := by exact_mod_cast hle
    linarith
  have hkZ_ge : (985 : ℝ) * (h : ℝ) / 1000 ≤ (k_Z : ℝ) := Nat.le_ceil _
  have hkZ_lt : (k_Z : ℝ) < (985 : ℝ) * (h : ℝ) / 1000 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hh_r : (1000 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hlt1 : k_low < k_Z := by
    have : (k_low : ℝ) < (k_Z : ℝ) := by linarith
    exact_mod_cast this
  have hle_h : k_Z ≤ h := by
    have : (k_Z : ℝ) < (h : ℝ) + 1 := by linarith
    have hlt_succ : k_Z < h + 1 := by exact_mod_cast this
    omega
  have hd1 : h / 250 ≤ k_Z - k_low := by
    have hdiv_r : ((h / 250 : ℕ) : ℝ) ≤ (h : ℝ) / 250 := by
      have h1 : (h / 250) * 250 ≤ h := Nat.div_mul_le_self _ _
      have h2 : ((h / 250 : ℕ) : ℝ) * 250 ≤ (h : ℝ) := by exact_mod_cast h1
      linarith
    have hdiff_r : ((h / 250 : ℕ) : ℝ) ≤ ((k_Z - k_low : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlt1.le]
      linarith
    exact_mod_cast hdiff_r
  have hd2 : h / 100 ≤ h - k_Z := by
    have hdiv_r : ((h / 100 : ℕ) : ℝ) ≤ (h : ℝ) / 100 := by
      have h1 : (h / 100) * 100 ≤ h := Nat.div_mul_le_self _ _
      have h2 : ((h / 100 : ℕ) : ℝ) * 100 ≤ (h : ℝ) := by exact_mod_cast h1
      linarith
    have hdiff_r : ((h / 100 : ℕ) : ℝ) < ((h - k_Z : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hle_h]
      linarith
    have hlt_s : h / 100 < (h - k_Z) + 1 := by exact_mod_cast hdiff_r
    omega
  exact ⟨hk_low1, hlt1, hle_h, hd1, hd2⟩

theorem bad_high_piFinset_le {b m_hi d_Z : ℕ} (hb : 2 ≤ b) (lo_h hi_h : Fin m_hi → ℕ)
    (_hdZ : d_Z ≤ m_hi)
    (hcard2 : ∀ k : Fin m_hi, 2 ≤ (Icc (lo_h k) (hi_h k)).card) :
    let B_hi := Fintype.piFinset (fun k : Fin m_hi => Icc (lo_h k) (hi_h k))
    ((B_hi.filter (fun x_hi => valD b x_hi < b ^ d_Z)).card : ℝ) ≤
      (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (m_hi - d_Z) := by
  intro B_hi
  let B_sub := Fintype.piFinset (fun k : Fin m_hi =>
    if k.1 < d_Z then Icc (lo_h k) (hi_h k) else ({0} : Finset ℕ))
  have hsub : B_hi.filter (fun x_hi => valD b x_hi < b ^ d_Z) ⊆ B_sub := by
    intro x_hi hx
    obtain ⟨hxB, hlt⟩ := mem_filter.mp hx
    refine Fintype.mem_piFinset.mpr fun k => ?_
    by_cases hk : k.1 < d_Z
    · rw [ite_eq_left_iff.mpr fun h => (h hk).elim]
      exact Fintype.mem_piFinset.mp hxB k
    · rw [ite_eq_right_iff.mpr fun h => (hk h).elim, mem_singleton]
      by_contra hne0
      have hx1 : 1 ≤ x_hi k := Nat.pos_of_ne_zero hne0
      have hdk : d_Z ≤ k.1 := Nat.le_of_not_lt hk
      have hpow_le : b ^ d_Z ≤ x_hi k * b ^ k.1 :=
        (Nat.pow_le_pow_right (by omega) hdk).trans
          (Nat.le_mul_of_pos_left _ hx1)
      have hterm_le : x_hi k * b ^ k.1 ≤ valD b x_hi := by
        unfold valD
        exact single_le_sum (f := fun j : Fin m_hi => x_hi j * b ^ (j : ℕ))
          (fun _ _ => Nat.zero_le _) (mem_univ k)
      omega
  have hcard_sub : (B_sub.card : ℝ) ≤ (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (m_hi - d_Z) := by
    dsimp only [B_sub, B_hi]
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod]
    have hprod_le :
        (∏ k : Fin m_hi, ((if k.1 < d_Z then Icc (lo_h k) (hi_h k) else {0}).card : ℝ)) ≤
        ∏ k : Fin m_hi, (((Icc (lo_h k) (hi_h k)).card : ℝ) *
          (if k.1 < d_Z then (1 : ℝ) else 1 / 2)) := by
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k _ => ?_
      by_cases hk : k.1 < d_Z
      · simp [hk]
      · simp only [hk, ite_false, card_singleton, Nat.cast_one]
        have hc2 : (2 : ℝ) ≤ ((Icc (lo_h k) (hi_h k)).card : ℝ) := by exact_mod_cast hcard2 k
        linarith
    refine hprod_le.trans_eq ?_
    rw [prod_mul_distrib]
    congr 1
    rw [← prod_filter_mul_prod_filter_not univ (fun k : Fin m_hi => k.1 < d_Z)]
    have h1 : ∏ k ∈ univ.filter (fun k : Fin m_hi => k.1 < d_Z),
        (if k.1 < d_Z then (1 : ℝ) else 1 / 2) = 1 :=
      prod_eq_one fun k hk => ite_eq_left_iff.mpr fun h => (h (mem_filter.mp hk).2).elim
    have h2 : ∏ k ∈ univ.filter (fun k : Fin m_hi => ¬ k.1 < d_Z),
        (if k.1 < d_Z then (1 : ℝ) else 1 / 2) = (1 / 2 : ℝ) ^ (m_hi - d_Z) := by
      have heq_c : ∀ k ∈ univ.filter (fun k : Fin m_hi => ¬ k.1 < d_Z),
          (if k.1 < d_Z then (1 : ℝ) else 1 / 2) = 1 / 2 :=
        fun k hk => ite_eq_right_iff.mpr fun h => ((mem_filter.mp hk).2 h).elim
      rw [prod_congr rfl heq_c, prod_const]
      congr 1
      have hbij_f : (univ.filter (fun k : Fin m_hi => ¬ k.1 < d_Z)).image Fin.val =
          Ico d_Z m_hi := by
        ext n
        simp only [mem_image, mem_filter, mem_univ, true_and, not_lt, mem_Ico]
        exact ⟨fun ⟨k, hk, hkn⟩ => ⟨hkn ▸ hk, hkn ▸ k.2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨n, h2⟩, h1, rfl⟩⟩
      have hinj_f : Set.InjOn Fin.val
          (((univ.filter (fun k : Fin m_hi => ¬ k.1 < d_Z)) : Finset (Fin m_hi)) : Set (Fin m_hi)) :=
        fun _ _ _ _ h => Fin.ext h
      rw [← card_image_of_injOn hinj_f, hbij_f, Nat.card_Ico]
    rw [h1, one_mul, h2]
  exact (by exact_mod_cast card_le_card hsub :
    ((B_hi.filter (fun x_hi => valD b x_hi < b ^ d_Z)).card : ℝ) ≤ (B_sub.card : ℝ)).trans hcard_sub

def y_dual (b d : ℕ) (eps s : ℤ) (x : ℕ) : ℕ :=
  y_map b eps s ((b - d) - 1 - x_map b s x)

theorem y_dual_bij {b d : ℕ} {eps s : ℤ} (he : eps = -1 ∨ eps = 1)
    (hs : s = 1 ∨ s = -1) (hd : d < b) :
    let lo_x := if s = -1 then 0 else d
    let hi_x := if s = -1 then b - 1 - d else b - 1
    let lo_y := if eps * s = 1 then 0 else d
    let hi_y := if eps * s = 1 then b - 1 - d else b - 1
    Set.InjOn (y_dual b d eps s) ((Icc lo_x hi_x : Finset ℕ) : Set ℕ) ∧
    (Icc lo_x hi_x).image (y_dual b d eps s) = Icc lo_y hi_y ∧
    (Icc lo_y hi_y).card = b - d := by
  intro lo_x hi_x lo_y hi_y
  have hmaps : ∀ x ∈ Icc lo_x hi_x, y_dual b d eps s x ∈ Icc lo_y hi_y := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_Icc.mp hx
    dsimp only [lo_x, hi_x, lo_y, hi_y] at h1 h2 ⊢
    unfold y_dual y_map x_map
    rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> simp at h1 h2 ⊢ <;> omega
  have hinj : Set.InjOn (y_dual b d eps s) ((Icc lo_x hi_x : Finset ℕ) : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨h1₁, h2₁⟩ := mem_Icc.mp hx₁
    obtain ⟨h1₂, h2₂⟩ := mem_Icc.mp hx₂
    dsimp only [lo_x, hi_x] at h1₁ h2₁ h1₂ h2₂
    unfold y_dual y_map x_map at heq
    rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> simp at h1₁ h2₁ h1₂ h2₂ heq <;> omega
  have hcard_x : (Icc lo_x hi_x).card = b - d := by
    dsimp only [lo_x, hi_x]
    rcases hs with rfl | rfl <;> simp [Nat.card_Icc] <;> omega
  have hcard_y : (Icc lo_y hi_y).card = b - d := by
    dsimp only [lo_y, hi_y]
    rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [Nat.card_Icc] <;> omega
  have himg : (Icc lo_x hi_x).image (y_dual b d eps s) = Icc lo_y hi_y :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hmaps)
      (by rw [card_image_of_injOn hinj, hcard_x, hcard_y])
  exact ⟨hinj, himg, hcard_y⟩

theorem coset_mem_Z_iff {b h q u : ℕ} (hb : 100 ≤ b) (hh : 1000 ≤ h)
    (hu : u < Y_cut b h) :
    (Z_cut b h ≤ q * Y_cut b h + u ∧ q * Y_cut b h + u < b ^ h) ↔
      (Z_cut b h ≤ q * Y_cut b h ∧ q * Y_cut b h < b ^ h) := by
  obtain ⟨_, hlt_Z, hle_h, _, _⟩ := cut_exponents_spec hh
  let k_low := h_low h
  let k_Z := Nat.ceil ((985 : ℝ) * (h : ℝ) / 1000)
  have hY_pos : 0 < Y_cut b h := pow_pos (by omega) _
  have hZ_mul : Z_cut b h = b ^ (k_Z - k_low) * Y_cut b h := by
    unfold Z_cut Y_cut
    change b ^ k_Z = b ^ (k_Z - k_low) * b ^ k_low
    rw [← pow_add, Nat.sub_add_cancel hlt_Z.le]
  have hX_mul : b ^ h = b ^ (h - k_low) * Y_cut b h := by
    unfold Y_cut
    change b ^ h = b ^ (h - k_low) * b ^ k_low
    rw [← pow_add, Nat.sub_add_cancel (hlt_Z.le.trans hle_h)]
  rw [hZ_mul, hX_mul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, lt_of_le_of_lt (Nat.le_add_right _ u) h2⟩
    by_contra hlt_q
    have hq_le : q + 1 ≤ b ^ (k_Z - k_low) := Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun hge =>
      hlt_q (Nat.mul_le_mul_right _ hge)))
    have hqu_lt : q * Y_cut b h + u < (q + 1) * Y_cut b h := by nlinarith
    have hqu_lt2 : q * Y_cut b h + u < b ^ (k_Z - k_low) * Y_cut b h :=
      lt_of_lt_of_le hqu_lt (Nat.mul_le_mul_right _ hq_le)
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨le_trans h1 (Nat.le_add_right _ u), ?_⟩
    have hq_lt : q < b ^ (h - k_low) := Nat.lt_of_mul_lt_mul_right h2
    have hq1 : q + 1 ≤ b ^ (h - k_low) := Nat.succ_le_of_lt hq_lt
    calc
      q * Y_cut b h + u < (q + 1) * Y_cut b h := by nlinarith
      _ ≤ b ^ (h - k_low) * Y_cut b h := Nat.mul_le_mul_right _ hq1

theorem omega_wt_cell_diff_le {b h q u : ℕ} (hb : 100 ≤ b) (hh : 1000 ≤ h)
    (hu : u < Y_cut b h) (hZ : Z_cut b h ≤ q * Y_cut b h)
    (hX : q * Y_cut b h < b ^ h) :
    |omega_wt b h (q * Y_cut b h + u) - omega_wt b h (q * Y_cut b h)| ≤
      4 * (1 / 2 : ℝ) ^ (h / 250) := by
  have hmem_u := (coset_mem_Z_iff hb hh hu).mpr ⟨hZ, hX⟩
  unfold omega_wt
  rw [ite_eq_left_iff.mpr fun hc => (hc hmem_u).elim,
      ite_eq_left_iff.mpr fun hc => (hc ⟨hZ, hX⟩).elim]
  let X₀ := q * Y_cut b h
  let L := Real.log ((b ^ h : ℕ) : ℝ)
  obtain ⟨_, hlt_Z, _, hd250, _⟩ := cut_exponents_spec hh
  let k_Z := Nat.ceil ((985 : ℝ) * (h : ℝ) / 1000)
  have hkZ_half : (h : ℝ) / 2 ≤ (k_Z : ℝ) := by
    have h1 := Nat.le_ceil ((985 : ℝ) * (h : ℝ) / 1000)
    have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    linarith
  have hlogb_pos : 0 < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hL_eq : L = (h : ℝ) * Real.log (b : ℝ) := by
    dsimp only [L]; rw [Nat.cast_pow, Real.log_pow]
  have hL_ge1 : 1 ≤ L := by
    rw [hL_eq]
    have h1 : (1 : ℝ) ≤ Real.log (b : ℝ) := by
      have he : Real.exp 1 ≤ (b : ℝ) := by
        have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hb_r : (100 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        linarith
      exact (Real.le_log_iff_exp_le (by positivity)).mpr he
    have hh1000 : (1000 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    nlinarith
  have hZ_pos : (1 : ℝ) < (Z_cut b h : ℝ) := by
    have hkZ_pos : 1 ≤ k_Z := (lt_of_le_of_lt (cut_exponents_spec hh).1 hlt_Z).le
    change (1 : ℝ) < ((b ^ k_Z : ℕ) : ℝ)
    exact Nat.one_lt_cast.mpr (one_lt_pow₀ (by omega : 1 < b) (by omega : k_Z ≠ 0))
  have hX0_gt1 : (1 : ℝ) < (X₀ : ℝ) := lt_of_lt_of_le hZ_pos (by exact_mod_cast hZ)
  have hlog_X0 : L / 2 ≤ Real.log (X₀ : ℝ) := by
    have h1 : Real.log (Z_cut b h : ℝ) ≤ Real.log (X₀ : ℝ) :=
      Real.log_le_log (lt_trans zero_lt_one hZ_pos) (by exact_mod_cast hZ)
    have h2 : Real.log (Z_cut b h : ℝ) = (k_Z : ℝ) * Real.log (b : ℝ) := by
      unfold Z_cut; change Real.log ((b ^ k_Z : ℕ) : ℝ) = _; rw [Nat.cast_pow, Real.log_pow]
    rw [hL_eq]
    nlinarith [mul_le_mul_of_nonneg_right hkZ_half hlogb_pos.le]
  have hlog_Xu : Real.log (X₀ : ℝ) ≤ Real.log ((X₀ + u : ℕ) : ℝ) :=
    Real.log_le_log (lt_trans zero_lt_one hX0_gt1) (by exact_mod_cast Nat.le_add_right X₀ u)
  have hlog_diff : Real.log ((X₀ + u : ℕ) : ℝ) - Real.log (X₀ : ℝ) ≤
      (Y_cut b h : ℝ) / (Z_cut b h : ℝ) := by
    have hX0_pos : (0 : ℝ) < (X₀ : ℝ) := lt_trans zero_lt_one hX0_gt1
    have hXu_pos : (0 : ℝ) < ((X₀ + u : ℕ) : ℝ) :=
      lt_of_lt_of_le hX0_pos (by exact_mod_cast Nat.le_add_right X₀ u)
    rw [← Real.log_div hXu_pos.ne' hX0_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hXu_pos hX0_pos)
    have h2 : ((X₀ + u : ℕ) : ℝ) / (X₀ : ℝ) - 1 = (u : ℝ) / (X₀ : ℝ) := by
      push_cast; field_simp; ring
    rw [h2] at h1
    have hu_le : (u : ℝ) ≤ (Y_cut b h : ℝ) := by exact_mod_cast hu.le
    have hZ_le : (Z_cut b h : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hZ
    exact h1.trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg u)
      (lt_trans zero_lt_one hZ_pos) hZ_le).trans
      (div_le_div_of_nonneg_right hu_le (by positivity)))
  have hYZ_le : (Y_cut b h : ℝ) / (Z_cut b h : ℝ) ≤ (1 / 2 : ℝ) ^ (h / 250) := by
    unfold Y_cut Z_cut
    change ((b ^ h_low h : ℕ) : ℝ) / ((b ^ k_Z : ℕ) : ℝ) ≤ _
    have hpow_sub : (b ^ k_Z : ℕ) = b ^ h_low h * b ^ (k_Z - h_low h) := by
      rw [← pow_add, Nat.add_sub_of_le hlt_Z.le]
    rw [hpow_sub, Nat.cast_mul, div_mul_eq_div_div,
      div_self (by positivity : ((b ^ h_low h : ℕ) : ℝ) ≠ 0), Nat.cast_pow, one_div, ← inv_pow]
    have hinv_b : ((b : ℝ)⁻¹) ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ b by omega))
    exact (pow_le_pow_left₀ (by positivity) hinv_b _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd250)
  change |L / Real.log ((X₀ + u : ℕ) : ℝ) - L / Real.log (X₀ : ℝ)| ≤ _
  have hpos1 : 0 < Real.log (X₀ : ℝ) := by linarith
  have hpos2 : 0 < Real.log ((X₀ + u : ℕ) : ℝ) := lt_of_lt_of_le hpos1 hlog_Xu
  rw [div_sub_div _ _ hpos2.ne' hpos1.ne', abs_div,
    abs_of_pos (mul_pos hpos2 hpos1)]
  have hnum_neg : L * Real.log (X₀ : ℝ) - Real.log ((X₀ + u : ℕ) : ℝ) * L =
      -(L * (Real.log ((X₀ + u : ℕ) : ℝ) - Real.log (X₀ : ℝ))) := by ring
  rw [hnum_neg, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hlog_Xu))]
  have hden_ge : (L / 2) * (L / 2) ≤ Real.log ((X₀ + u : ℕ) : ℝ) * Real.log (X₀ : ℝ) :=
    mul_le_mul (hlog_X0.trans hlog_Xu) hlog_X0 (by linarith) hpos2.le
  calc
    L * (Real.log ((X₀ + u : ℕ) : ℝ) - Real.log (X₀ : ℝ)) /
        (Real.log ((X₀ + u : ℕ) : ℝ) * Real.log (X₀ : ℝ))
      ≤ L * ((1 / 2 : ℝ) ^ (h / 250)) / ((L / 2) * (L / 2)) :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlog_diff.trans hYZ_le) (by linarith)) (by positivity))
    _ = (4 / L) * (1 / 2 : ℝ) ^ (h / 250) := by field_simp; ring
    _ ≤ 4 * (1 / 2 : ℝ) ^ (h / 250) :=
        mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hL_ge1) (by positivity)

end PCSphere
end
end SphMS
