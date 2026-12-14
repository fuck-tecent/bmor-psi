import Conjectures.Tfc.Tf078.OperatorBasis

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace Tf078Helpers

/-! ### Section 4: 5x5 Cholesky Sum-of-Squares and Operator Bounds A & B -/

def u1Q : Fin 5 → ℚ := ![419 / 250, -133 / 200, 17 / 1000, -3 / 250, -3 / 500]
def u2Q : Fin 5 → ℚ := ![367 / 1000, 531 / 250, -907 / 500, 411 / 1000, -13 / 200]

def q1Q : Fin 5 → ℚ := ![173879 / 64000, -5859 / 3200, -6111 / 32000, 14157 / 16000, -7293 / 12800]
def q2Q : Fin 5 → ℚ := ![-931747 / 128000, 202369 / 6400, -2639133 / 64000, 770913 / 32000, -31603 / 5120]

def phi1 (r : ℝ) : ℝ := ∑ i : Fin 5, (u1Q i : ℝ) * P_odd i r
def phi2 (r : ℝ) : ℝ := ∑ i : Fin 5, (u2Q i : ℝ) * P_odd i r

private lemma q1_eq_Q (a : Fin 5) : (∑ i : Fin 5, u1Q i * PcoeffQ i a) = q1Q a := by
  fin_cases a <;> simp [Fin.sum_univ_five, u1Q, PcoeffQ, q1Q] <;> norm_num

private lemma q2_eq_Q (a : Fin 5) : (∑ i : Fin 5, u2Q i * PcoeffQ i a) = q2Q a := by
  fin_cases a <;> simp [Fin.sum_univ_five, u2Q, PcoeffQ, q2Q] <;> norm_num

lemma phi1_eq_r_mul_q1 (r : ℝ) : phi1 r = r * ∑ a : Fin 5, (q1Q a : ℝ) * (r ^ 2) ^ a.val := by
  dsimp only [phi1, P_odd]
  have h1 : ∑ i : Fin 5, (u1Q i : ℝ) * ∑ a : Fin 5, (PcoeffQ i a : ℝ) * r ^ (2 * a.val + 1) =
      ∑ a : Fin 5, (∑ i : Fin 5, (u1Q i : ℝ) * (PcoeffQ i a : ℝ)) * r ^ (2 * a.val + 1) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring))
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hQ := congrArg (fun q : ℚ => (q : ℝ)) (q1_eq_Q a)
  push_cast at hQ; rw [hQ, pow_succ, pow_mul]; ring

lemma phi2_eq_r_mul_q2 (r : ℝ) : phi2 r = r * ∑ a : Fin 5, (q2Q a : ℝ) * (r ^ 2) ^ a.val := by
  dsimp only [phi2, P_odd]
  have h1 : ∑ i : Fin 5, (u2Q i : ℝ) * ∑ a : Fin 5, (PcoeffQ i a : ℝ) * r ^ (2 * a.val + 1) =
      ∑ a : Fin 5, (∑ i : Fin 5, (u2Q i : ℝ) * (PcoeffQ i a : ℝ)) * r ^ (2 * a.val + 1) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring))
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hQ := congrArg (fun q : ℚ => (q : ℝ)) (q2_eq_Q a)
  push_cast at hQ; rw [hQ, pow_succ, pow_mul]; ring

private def B2_Q (i j : Fin 5) : ℚ :=
  K_P_rat_lit i j - ∑ k : Fin 5, wQ k * A_P_lit i k * A_P_lit k j

private def B2_lit : Fin 5 → Fin 5 → ℚ
  | 0 => ![-15668911 / 35721000, 1741129 / 55566000, 1 / 317520, 31 / 5715360, 13 / 680400]
  | 1 => ![1741129 / 55566000, -4061801 / 194481000, 26399 / 5556600, 1 / 158760, 71 / 3175200]
  | 2 => ![1 / 317520, 26399 / 5556600, -6487 / 1270080, 48971 / 31752000, 1 / 32400]
  | 3 => ![31 / 5715360, 1 / 158760, 48971 / 31752000, -281437 / 142884000, 70033 / 95256000]
  | 4 => ![13 / 680400, 71 / 3175200, 1 / 32400, 70033 / 95256000, -50041 / 66679200]

private lemma B2_Q_eq_lit (i j : Fin 5) : B2_Q i j = B2_lit i j := by
  fin_cases i <;> fin_cases j <;>
    simp [B2_Q, B2_lit, Fin.sum_univ_five, K_P_rat_lit, wQ, A_P_lit] <;> norm_num

private def pi0Q : ℚ := 31415925 / 10000000
private def epsQ : ℚ := 12 / 1000
private def penQ : ℚ := 1 / 100000

private def M_rat_Q (sig g1 g2 : ℚ) (i j : Fin 5) : ℚ :=
  (if i = j then sig / wQ i - penQ else 0) +
  g1 * (u1Q i / wQ i) * (u1Q j / wQ j) +
  g2 * (u2Q i / wQ i) * (u2Q j / wQ j) -
  A_P_lit i j / pi0Q -
  (K_P_pi2_lit i j + B2_Q i j / (pi0Q ^ 2)) / epsQ

private def L_A_Q : Fin 5 → Fin 5 → ℚ
  | 0 => ![1, 0, 0, 0, 0]
  | 1 => ![8223 / 5000, 1, 0, 0, 0]
  | 2 => ![20817 / 10000, 2381 / 2000, 1, 0, 0]
  | 3 => ![1421 / 5000, 1399 / 10000, 11797 / 5000, 1, 0]
  | 4 => ![-241 / 5000, 87 / 1250, 1171 / 10000, 611 / 2500, 1]

private def D_A_Q : Fin 5 → ℚ := ![3 / 3125, 163 / 100000, 17 / 25000, 33 / 10000, 233 / 50000]

private def L_B_Q : Fin 5 → Fin 5 → ℚ
  | 0 => ![1, 0, 0, 0, 0]
  | 1 => ![1131 / 1000, 1, 0, 0, 0]
  | 2 => ![1453 / 1000, 597 / 500, 1, 0, 0]
  | 3 => ![169 / 500, 67 / 250, 379 / 200, 1, 0]
  | 4 => ![-3 / 50, 43 / 1000, 39 / 200, 131 / 500, 1]

private def D_B_Q : Fin 5 → ℚ := ![1 / 1000, 19 / 10000, 3 / 5000, 29 / 10000, 2 / 625]

private def E_Q (sig g1 g2 : ℚ) (L : Fin 5 → Fin 5 → ℚ) (D : Fin 5 → ℚ) (i j : Fin 5) : ℚ :=
  M_rat_Q sig g1 g2 i j - ∑ k : Fin 5, L i k * L j k * D k

private lemma pen_check_Q (i : Fin 5) :
    (1 / 10000000 : ℚ) * (∑ j : Fin 5, |A_P_lit i j|) +
      ((1 / 10000000 : ℚ) / epsQ) * (∑ j : Fin 5, |B2_Q i j|) ≤ penQ := by
  simp_rw [B2_Q_eq_lit]
  fin_cases i <;> simp [Fin.sum_univ_five, A_P_lit, B2_lit, epsQ, penQ] <;> norm_num

private lemma B2_symm_Q (i j : Fin 5) : B2_Q i j = B2_Q j i := by
  rw [B2_Q_eq_lit, B2_Q_eq_lit]
  fin_cases i <;> fin_cases j <;> simp [B2_lit]

private lemma K_P_pi2_symm_Q (i j : Fin 5) : K_P_pi2_lit i j = K_P_pi2_lit j i := by
  fin_cases i <;> fin_cases j <;> simp [K_P_pi2_lit]

private lemma E_Q_symm (sig g1 g2 : ℚ) (L : Fin 5 → Fin 5 → ℚ) (D : Fin 5 → ℚ) (i j : Fin 5) :
    E_Q sig g1 g2 L D i j = E_Q sig g1 g2 L D j i := by
  dsimp only [E_Q, M_rat_Q]
  have hsum : ∑ k : Fin 5, L i k * L j k * D k = ∑ k : Fin 5, L j k * L i k * D k :=
    Finset.sum_congr rfl (fun k _ => by ring)
  rw [hsum, A_P_symm_Q i j, K_P_pi2_symm_Q i j, B2_symm_Q i j]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ite_false]; ring

set_option maxHeartbeats 800000 in
private lemma E_A_diagDom_Q (i : Fin 5) :
    ∑ j ∈ Finset.univ.erase i, |E_Q (197 / 1000) (303 / 1000) 0 L_A_Q D_A_Q i j| ≤
      E_Q (197 / 1000) (303 / 1000) 0 L_A_Q D_A_Q i i := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  fin_cases i <;>
    simp [Fin.sum_univ_five, E_Q, M_rat_Q, B2_Q_eq_lit, B2_lit, wQ, u1Q, u2Q, A_P_lit, K_P_pi2_lit,
      L_A_Q, D_A_Q, pi0Q, epsQ, penQ] <;>
    norm_num

private lemma D_A_nonneg_Q (k : Fin 5) : 0 ≤ D_A_Q k := by
  fin_cases k <;> simp [D_A_Q] <;> norm_num

set_option maxHeartbeats 800000 in
private lemma E_B_diagDom_Q (i : Fin 5) :
    ∑ j ∈ Finset.univ.erase i, |E_Q (172 / 1000) (329 / 1000) (26 / 1000) L_B_Q D_B_Q i j| ≤
      E_Q (172 / 1000) (329 / 1000) (26 / 1000) L_B_Q D_B_Q i i := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  fin_cases i <;>
    simp [Fin.sum_univ_five, E_Q, M_rat_Q, B2_Q_eq_lit, B2_lit, wQ, u1Q, u2Q, A_P_lit, K_P_pi2_lit,
      L_B_Q, D_B_Q, pi0Q, epsQ, penQ] <;>
    norm_num

private lemma D_B_nonneg_Q (k : Fin 5) : 0 ≤ D_B_Q k := by
  fin_cases k <;> simp [D_B_Q] <;> norm_num

private lemma quadForm_nonneg_of_diagDom {E : Fin 5 → Fin 5 → ℝ}
    (hsym : ∀ i j, E i j = E j i)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ E i i)
    (c : Fin 5 → ℝ) :
    0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, E i j * c i * c j := by
  have hbound : ∀ i j : Fin 5, -(|E i j| * ((c i) ^ 2 + (c j) ^ 2) / 2) ≤ E i j * c i * c j := by
    intro i j
    have habs : -(E i j * c i * c j) ≤ |E i j| * (|c i| * |c j|) := by
      have h1 : -(E i j * c i * c j) ≤ |E i j * c i * c j| := neg_le_abs _
      rw [abs_mul, abs_mul] at h1; linarith
    have ham : |c i| * |c j| ≤ ((c i) ^ 2 + (c j) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|c i| - |c j|), sq_abs (c i), sq_abs (c j)]
    have hmul := mul_le_mul_of_nonneg_left ham (abs_nonneg (E i j))
    linarith
  have hsplit : ∀ i : Fin 5, ∑ j : Fin 5, E i j * c i * c j =
      E i i * (c i) ^ 2 + ∑ j ∈ Finset.univ.erase i, E i j * c i * c j := by
    intro i; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hoff : -(∑ i : Fin 5, (∑ j ∈ Finset.univ.erase i, |E i j|) * (c i) ^ 2) ≤
      ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, E i j * c i * c j := by
    have h1 : ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, -(|E i j| * ((c i) ^ 2 + (c j) ^ 2) / 2) ≤
        ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, E i j * c i * c j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hbound i j))
    have hsym_sum : ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, |E i j| * ((c i) ^ 2 + (c j) ^ 2) / 2 =
        ∑ i : Fin 5, (∑ j ∈ Finset.univ.erase i, |E i j|) * (c i) ^ 2 := by
      have ha : ∀ i j : Fin 5, |E i j| * ((c i) ^ 2 + (c j) ^ 2) / 2 =
          |E i j| * (c i) ^ 2 / 2 + |E i j| * (c j) ^ 2 / 2 := fun i j => by ring
      simp_rw [ha, Finset.sum_add_distrib]
      have hswap : ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, |E i j| * (c j) ^ 2 / 2 =
          ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, |E i j| * (c i) ^ 2 / 2 := by
        have hite : ∀ i : Fin 5, ∑ j ∈ Finset.univ.erase i, |E i j| * (c j) ^ 2 / 2 =
            ∑ j : Fin 5, if j ≠ i then |E i j| * (c j) ^ 2 / 2 else 0 := fun i => by
          rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext j; simp) (fun _ _ => rfl)
        have hite2 : ∀ i : Fin 5, ∑ j ∈ Finset.univ.erase i, |E i j| * (c i) ^ 2 / 2 =
            ∑ j : Fin 5, if j ≠ i then |E i j| * (c i) ^ 2 / 2 else 0 := fun i => by
          rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext j; simp) (fun _ _ => rfl)
        simp_rw [hite, hite2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
        by_cases h : i = j
        · subst h; simp
        · rw [if_pos (Ne.symm h), if_pos h, hsym i j]
      rw [hswap]
      have hcomb : ∀ i : Fin 5, (∑ j ∈ Finset.univ.erase i, |E i j| * (c i) ^ 2 / 2) +
          (∑ j ∈ Finset.univ.erase i, |E i j| * (c i) ^ 2 / 2) =
          (∑ j ∈ Finset.univ.erase i, |E i j|) * (c i) ^ 2 := by
        intro i; rw [← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hcomb i)
    simp_rw [Finset.sum_neg_distrib] at h1
    linarith
  have hdiag : 0 ≤ ∑ i : Fin 5, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * (c i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hdom i)) (sq_nonneg _))
  have hsub_eq : ∑ i : Fin 5, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * (c i) ^ 2 =
      (∑ i : Fin 5, E i i * (c i) ^ 2) - ∑ i : Fin 5, (∑ j ∈ Finset.univ.erase i, |E i j|) * (c i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun i _ => by ring)
  linarith

private lemma quadForm_M_rat_nonneg {sig g1 g2 : ℚ} {L : Fin 5 → Fin 5 → ℚ} {D : Fin 5 → ℚ}
    (hsym : ∀ i j, E_Q sig g1 g2 L D i j = E_Q sig g1 g2 L D j i)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |E_Q sig g1 g2 L D i j| ≤ E_Q sig g1 g2 L D i i)
    (hD : ∀ k, 0 ≤ D k) (c : Fin 5 → ℝ) :
    0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, (M_rat_Q sig g1 g2 i j : ℝ) * c i * c j := by
  have hsplit : ∀ i j : Fin 5, (M_rat_Q sig g1 g2 i j : ℝ) =
      (∑ k : Fin 5, (L i k : ℝ) * (L j k : ℝ) * (D k : ℝ)) + (E_Q sig g1 g2 L D i j : ℝ) := by
    intro i j; dsimp only [E_Q]; push_cast; ring
  have hrew : ∑ i : Fin 5, ∑ j : Fin 5, (M_rat_Q sig g1 g2 i j : ℝ) * c i * c j =
      (∑ k : Fin 5, (D k : ℝ) * (∑ i : Fin 5, (L i k : ℝ) * c i) ^ 2) +
      (∑ i : Fin 5, ∑ j : Fin 5, (E_Q sig g1 g2 L D i j : ℝ) * c i * c j) := by
    simp_rw [hsplit, add_mul, Finset.sum_add_distrib]
    congr 1
    have h1 : ∀ i j : Fin 5, (∑ k : Fin 5, (L i k : ℝ) * (L j k : ℝ) * (D k : ℝ)) * c i * c j =
        ∑ k : Fin 5, (D k : ℝ) * ((L i k : ℝ) * c i) * ((L j k : ℝ) * c j) := by
      intro i j; rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl (fun k _ => by ring)
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hrew]
  have hSOS : 0 ≤ ∑ k : Fin 5, (D k : ℝ) * (∑ i : Fin 5, (L i k : ℝ) * c i) ^ 2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (by exact_mod_cast hD k) (sq_nonneg _))
  have hE : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, (E_Q sig g1 g2 L D i j : ℝ) * c i * c j := by
    refine quadForm_nonneg_of_diagDom (fun i j => by exact_mod_cast hsym i j) (fun i => ?_) c
    have hQ : ((∑ j ∈ Finset.univ.erase i, |E_Q sig g1 g2 L D i j| : ℚ) : ℝ) ≤
        (E_Q sig g1 g2 L D i i : ℝ) := by exact_mod_cast hdom i
    push_cast at hQ; exact hQ
  linarith

set_option maxHeartbeats 800000 in
private lemma operator_bound_core {sig g1 g2 : ℚ} {L : Fin 5 → Fin 5 → ℚ} {D : Fin 5 → ℚ}
    (hsig : (1649 / 10000 : ℝ) ≤ (sig : ℝ))
    (hsym : ∀ i j, E_Q sig g1 g2 L D i j = E_Q sig g1 g2 L D j i)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |E_Q sig g1 g2 L D i j| ≤ E_Q sig g1 g2 L D i i)
    (hD : ∀ k, 0 ≤ D k)
    {F : ℝ → ℝ} (hF_meas : Measurable F) {C : ℝ} (hF_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, |F r| ≤ C) :
    ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r ≤
      (sig : ℝ) * (∫ r in Ioo (0 : ℝ) 1, (F r) ^ 2) +
      (g1 : ℝ) * (∫ r in Ioo (0 : ℝ) 1, phi1 r * F r) ^ 2 +
      (g2 : ℝ) * (∫ r in Ioo (0 : ℝ) 1, phi2 r * F r) ^ 2 := by
  let c : Fin 5 → ℝ := fun i => (wQ i : ℝ) * ∫ r in Ioo (0 : ℝ) 1, P_odd i r * F r
  let F_V : ℝ → ℝ := fun r => ∑ i : Fin 5, c i * P_odd i r
  let F_perp : ℝ → ℝ := fun r => F r - F_V r
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hF_bdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hF_V_cont : Continuous F_V :=
    continuous_finset_sum_aux Finset.univ (fun i _ => continuous_const.mul (continuous_P_odd i))
  have hF_V_bdd : ∃ CV : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, |F_V r| ≤ CV := by
    obtain ⟨CV, hCV⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_V_cont.continuousOn
    exact ⟨CV, fun r hr => by simpa [Real.norm_eq_abs] using hCV r (Ioo_subset_Icc_self hr)⟩
  obtain ⟨CV, hCV⟩ := hF_V_bdd
  have hF_perp_meas : Measurable F_perp := hF_meas.sub hF_V_cont.measurable
  have hF_perp_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, |F_perp r| ≤ C + CV := fun r hr => by
    dsimp only [F_perp]
    calc |F r - F_V r| ≤ |F r| + |F_V r| := abs_sub _ _
      _ ≤ C + CV := add_le_add (hF_bdd r hr) (hCV r hr)
  have hF_int : IntegrableOn F (Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      hF_meas.aestronglyMeasurable C ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall (fun r hr => by rw [Real.norm_eq_abs]; exact hF_bdd r hr)))
  have hPF_int : ∀ i : Fin 5, IntegrableOn (fun r : ℝ => P_odd i r * F r) (Ioo (0 : ℝ) 1) := fun i => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_P_odd i).continuousOn
    refine (hF_int.bdd_mul (c := B) (continuous_P_odd i).aestronglyMeasurable ?_).congr
      (Filter.Eventually.of_forall (fun r => by ring))
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r hr => hB r (Ioo_subset_Icc_self hr))
  have hP_mul_int : ∀ i j : Fin 5, IntegrableOn (fun r : ℝ => P_odd i r * P_odd j r) (Ioo (0 : ℝ) 1) :=
    fun i j => ((continuous_P_odd i).mul (continuous_P_odd j)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have horth : ∀ i : Fin 5, ∫ r in Ioo (0 : ℝ) 1, P_odd i r * F_perp r = 0 := by
    intro i
    have hsplit : (fun r : ℝ => P_odd i r * F_perp r) = fun r => P_odd i r * F r - P_odd i r * F_V r := by
      ext r; dsimp only [F_perp]; ring
    have hPV_int : IntegrableOn (fun r : ℝ => P_odd i r * F_V r) (Ioo (0 : ℝ) 1) :=
      ((continuous_P_odd i).mul hF_V_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hsplit, integral_sub (hPF_int i) hPV_int]
    have hPV_val : ∫ r in Ioo (0 : ℝ) 1, P_odd i r * F_V r = ∫ r in Ioo (0 : ℝ) 1, P_odd i r * F r := by
      have hrew : (fun r : ℝ => P_odd i r * F_V r) = fun r => ∑ j : Fin 5, c j * (P_odd i r * P_odd j r) := by
        ext r; dsimp only [F_V]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hrew, integral_finset_sum_aux Finset.univ (fun j _ => (hP_mul_int i j).const_mul _)]
      have hterm : ∀ j : Fin 5, ∫ r in Ioo (0 : ℝ) 1, c j * (P_odd i r * P_odd j r) =
          if i = j then ∫ r in Ioo (0 : ℝ) 1, P_odd i r * F r else 0 := by
        intro j
        rw [integral_const_mul, inner_P_odd]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
          dsimp only [c]
          have hwi : (wQ i : ℝ) ≠ 0 := by fin_cases i <;> simp [wQ]
          field_simp [hwi]
        · rw [if_neg hij, if_neg hij]; ring
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    linarith
  have hFV2_int : IntegrableOn (fun r : ℝ => (F_V r) ^ 2) (Ioo (0 : ℝ) 1) :=
    (hF_V_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hFp2_int : IntegrableOn (fun r : ℝ => (F_perp r) ^ 2) (Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (hF_perp_meas.pow_const 2).aestronglyMeasurable ((C + CV) ^ 2) ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall (fun r hr => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h := hF_perp_bdd r hr
          exact sq_le_sq' (by linarith [neg_abs_le (F_perp r)]) (le_trans (le_abs_self _) h))))
  have hFV_Fp_int : IntegrableOn (fun r : ℝ => F_V r * F_perp r) (Ioo (0 : ℝ) 1) := by
    have hCV_nn : 0 ≤ CV := le_trans (abs_nonneg _) (hCV (1 / 2) ⟨by norm_num, by norm_num⟩)
    exact MeasureTheory.IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (hF_V_cont.measurable.mul hF_perp_meas).aestronglyMeasurable (CV * (C + CV))
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCV r hr) (hF_perp_bdd r hr) (abs_nonneg _) hCV_nn)))
  have hFV_Fp_0 : ∫ r in Ioo (0 : ℝ) 1, F_V r * F_perp r = 0 := by
    have hrew : (fun r : ℝ => F_V r * F_perp r) = fun r => ∑ i : Fin 5, c i * (P_odd i r * F_perp r) := by
      ext r; dsimp only [F_V]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring)
    have hPFp_int : ∀ i : Fin 5, IntegrableOn (fun r : ℝ => P_odd i r * F_perp r) (Ioo (0 : ℝ) 1) := fun i => by
      have hsp : (fun r : ℝ => P_odd i r * F_perp r) = fun r => P_odd i r * F r - P_odd i r * F_V r := by
        ext r; dsimp only [F_perp]; ring
      rw [hsp]; exact (hPF_int i).sub (((continuous_P_odd i).mul hF_V_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ => (hPFp_int i).const_mul _)]
    exact Finset.sum_eq_zero (fun i _ => by rw [integral_const_mul, horth i, mul_zero])
  have hF2_split : ∫ r in Ioo (0 : ℝ) 1, (F r) ^ 2 =
      (∫ r in Ioo (0 : ℝ) 1, (F_V r) ^ 2) + (∫ r in Ioo (0 : ℝ) 1, (F_perp r) ^ 2) := by
    have hrew : (fun r : ℝ => (F r) ^ 2) = fun r => ((F_V r) ^ 2 + (F_perp r) ^ 2) + 2 * (F_V r * F_perp r) := by
      ext r; dsimp only [F_perp]; ring
    rw [hrew, integral_add (int_add_pt hFV2_int hFp2_int) (hFV_Fp_int.const_mul 2),
      integral_add hFV2_int hFp2_int, integral_const_mul, hFV_Fp_0, mul_zero, add_zero]
  have hFV2_val : ∫ r in Ioo (0 : ℝ) 1, (F_V r) ^ 2 = ∑ i : Fin 5, (1 / (wQ i : ℝ)) * (c i) ^ 2 := by
    have hrew : (fun r : ℝ => (F_V r) ^ 2) = fun r => ∑ i : Fin 5, ∑ j : Fin 5, (c i * c j) * (P_odd i r * P_odd j r) := by
      ext r; dsimp only [F_V]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ =>
      (hP_mul_int i j).const_mul _))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun j _ => (hP_mul_int i j).const_mul _)]
    have hterm : ∀ j : Fin 5, ∫ r in Ioo (0 : ℝ) 1, (c i * c j) * (P_odd i r * P_odd j r) =
        if i = j then (1 / (wQ i : ℝ)) * (c i) ^ 2 else 0 := by
      intro j; rw [integral_const_mul, inner_P_odd]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]; ring
      · rw [if_neg hij, if_neg hij]; ring
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hphi1_val : ∫ r in Ioo (0 : ℝ) 1, phi1 r * F r = ∑ i : Fin 5, ((u1Q i : ℝ) / (wQ i : ℝ)) * c i := by
    have hrew : (fun r : ℝ => phi1 r * F r) = fun r => ∑ i : Fin 5, (u1Q i : ℝ) * (P_odd i r * F r) := by
      ext r; dsimp only [phi1]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ => (hPF_int i).const_mul _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul]; dsimp only [c]
    have hwi : (wQ i : ℝ) ≠ 0 := by fin_cases i <;> simp [wQ]
    field_simp [hwi]
  have hphi2_val : ∫ r in Ioo (0 : ℝ) 1, phi2 r * F r = ∑ i : Fin 5, ((u2Q i : ℝ) / (wQ i : ℝ)) * c i := by
    have hrew : (fun r : ℝ => phi2 r * F r) = fun r => ∑ i : Fin 5, (u2Q i : ℝ) * (P_odd i r * F r) := by
      ext r; dsimp only [phi2]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ => (hPF_int i).const_mul _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul]; dsimp only [c]
    have hwi : (wQ i : ℝ) ≠ 0 := by fin_cases i <;> simp [wQ]
    field_simp [hwi]
  let TF_V : ℝ → ℝ := fun r => ∑ i : Fin 5, c i * TP_odd i r
  have hTF_V_eq : ∀ r ∈ Ioo (0 : ℝ) 1, T_op F_V r = TF_V r := by
    intro r hr
    dsimp only [T_op, F_V, TF_V]
    have hrew : ∀ s : ℝ, Real.log (|(r + s) / (r - s)|) * (∑ i : Fin 5, c i * P_odd i s) =
        ∑ i : Fin 5, c i * (Real.log (|(r + s) / (r - s)|) * P_odd i s) := by
      intro s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    simp_rw [hrew]
    have hint_i : ∀ i : Fin 5, IntegrableOn (fun s : ℝ => c i * (Real.log (|(r + s) / (r - s)|) * P_odd i s)) (Ioo (0 : ℝ) 1) := by
      intro i; dsimp only [P_odd]
      have h1 : IntegrableOn (fun s : ℝ => ∑ a : Fin 5, (c i * (PcoeffQ i a : ℝ)) *
          (s ^ (2 * a.val + 1) * Real.log (|(r + s) / (r - s)|))) (Ioo (0 : ℝ) 1) := by
        refine integrable_finset_sum_aux Finset.univ (fun a _ => ?_)
        refine (((integrableOn_log_abs_ratio hr.1 (by norm_num)).bdd_mul (c := (1 : ℝ))
          (continuous_pow (2 * a.val)).aestronglyMeasurable ?_).const_mul (c i * (PcoeffQ i a : ℝ))).congr
          (Filter.Eventually.of_forall (fun s => by dsimp only; rw [pow_succ]; ring))
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall (fun s hs => by
          change ‖s ^ (2 * a.val)‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le _)]
          exact pow_le_one₀ hs.1.le hs.2.le)
      refine h1.congr (Filter.Eventually.of_forall (fun s => ?_))
      dsimp only; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by ring)
    rw [integral_finset_sum_aux Finset.univ (fun i _ => hint_i i), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul, ← T_op_P_odd i hr]; dsimp only [T_op]; ring
  let μ := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))
  have hK_symm_int : ∀ {G H : ℝ → ℝ}, Measurable G → Measurable H →
      (∃ B : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, |G r| ≤ B) → (∃ B : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, |H r| ≤ B) →
      Integrable (fun p : ℝ × ℝ => K_ker p.1 p.2 * G p.1 * H p.2) μ := by
    intro G H hGm hHm ⟨BG, hBG⟩ ⟨BH, hBH⟩
    have hBG_nn : 0 ≤ BG := le_trans (abs_nonneg _) (hBG (1 / 2) ⟨by norm_num, by norm_num⟩)
    have hdom : Integrable (fun p : ℝ × ℝ => ((K_ker p.1 p.2) ^ 2 + (BG * BH) ^ 2) / 2) μ :=
      (int_add_pt hs_norm_sq_and_integrable.1 (integrable_const _)).div_const 2
    refine hdom.mono' ((measurable_K_ker_prod.mul
      (hGm.comp measurable_fst)).mul (hHm.comp measurable_snd)).aestronglyMeasurable ?_
    dsimp only [μ]
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
    exact Filter.Eventually.of_forall (fun p hp => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hGH : |G p.1| * |H p.2| ≤ BG * BH := mul_le_mul (hBG p.1 hp.1) (hBH p.2 hp.2) (abs_nonneg _) hBG_nn
      have h1 : |K_ker p.1 p.2| * |G p.1| * |H p.2| ≤ |K_ker p.1 p.2| * (BG * BH) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGH (abs_nonneg _)
      nlinarith [sq_nonneg (|K_ker p.1 p.2| - BG * BH), sq_abs (K_ker p.1 p.2)])
  have hFTF_split : ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r =
      (∫ r in Ioo (0 : ℝ) 1, F_V r * TF_V r) +
      2 * (∫ r in Ioo (0 : ℝ) 1, F_perp r * TF_V r) +
      (∫ r in Ioo (0 : ℝ) 1, F_perp r * T_op F_perp r) := by
    have hI1 : ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r = ∫ p, K_ker p.1 p.2 * F p.1 * F p.2 ∂μ := by
      dsimp only [μ]
      rw [integral_prod _ (hK_symm_int hF_meas hF_meas ⟨C, hF_bdd⟩ ⟨C, hF_bdd⟩)]
      refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => ?_)
      dsimp only [T_op, K_ker]; rw [← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => by ring)
    have hIVV : ∫ r in Ioo (0 : ℝ) 1, F_V r * TF_V r = ∫ p, K_ker p.1 p.2 * F_V p.1 * F_V p.2 ∂μ := by
      dsimp only [μ]
      rw [integral_prod _ (hK_symm_int hF_V_cont.measurable hF_V_cont.measurable ⟨CV, hCV⟩ ⟨CV, hCV⟩)]
      refine setIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
      rw [← hTF_V_eq r hr]; dsimp only [T_op, K_ker]; rw [← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => by ring)
    have hIpV : ∫ r in Ioo (0 : ℝ) 1, F_perp r * TF_V r = ∫ p, K_ker p.1 p.2 * F_perp p.1 * F_V p.2 ∂μ := by
      dsimp only [μ]
      rw [integral_prod _ (hK_symm_int hF_perp_meas hF_V_cont.measurable ⟨C + CV, hF_perp_bdd⟩ ⟨CV, hCV⟩)]
      refine setIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
      rw [← hTF_V_eq r hr]; dsimp only [T_op, K_ker]; rw [← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => by ring)
    have hIVp : ∫ p, K_ker p.1 p.2 * F_V p.1 * F_perp p.2 ∂μ = ∫ p, K_ker p.1 p.2 * F_perp p.1 * F_V p.2 ∂μ := by
      dsimp only [μ]
      rw [integral_prod_symm _ (hK_symm_int hF_V_cont.measurable hF_perp_meas ⟨CV, hCV⟩ ⟨C + CV, hF_perp_bdd⟩),
        integral_prod _ (hK_symm_int hF_perp_meas hF_V_cont.measurable ⟨C + CV, hF_perp_bdd⟩ ⟨CV, hCV⟩)]
      refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => setIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_))
      dsimp only [K_ker]
      have hsym : |(s + r) / (s - r)| = |(r + s) / (r - s)| := by rw [add_comm s r, abs_div, abs_div, abs_sub_comm s r]
      rw [hsym]; ring
    have hIpp : ∫ r in Ioo (0 : ℝ) 1, F_perp r * T_op F_perp r = ∫ p, K_ker p.1 p.2 * F_perp p.1 * F_perp p.2 ∂μ := by
      dsimp only [μ]
      rw [integral_prod _ (hK_symm_int hF_perp_meas hF_perp_meas ⟨C + CV, hF_perp_bdd⟩ ⟨C + CV, hF_perp_bdd⟩)]
      refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => ?_)
      dsimp only [T_op, K_ker]; rw [← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => by ring)
    have hpt : (fun p : ℝ × ℝ => K_ker p.1 p.2 * F p.1 * F p.2) = fun p =>
        ((K_ker p.1 p.2 * F_V p.1 * F_V p.2 + K_ker p.1 p.2 * F_perp p.1 * F_V p.2) +
          K_ker p.1 p.2 * F_V p.1 * F_perp p.2) + K_ker p.1 p.2 * F_perp p.1 * F_perp p.2 := by
      ext p; dsimp only [F_perp]; ring
    have hKVV := hK_symm_int hF_V_cont.measurable hF_V_cont.measurable ⟨CV, hCV⟩ ⟨CV, hCV⟩
    have hKpV := hK_symm_int hF_perp_meas hF_V_cont.measurable ⟨C + CV, hF_perp_bdd⟩ ⟨CV, hCV⟩
    have hKVp := hK_symm_int hF_V_cont.measurable hF_perp_meas ⟨CV, hCV⟩ ⟨C + CV, hF_perp_bdd⟩
    have hKpp := hK_symm_int hF_perp_meas hF_perp_meas ⟨C + CV, hF_perp_bdd⟩ ⟨C + CV, hF_perp_bdd⟩
    rw [hI1, hpt,
      integral_add (int_add_pt (int_add_pt hKVV hKpV) hKVp) hKpp,
      integral_add (int_add_pt hKVV hKpV) hKVp,
      integral_add hKVV hKpV,
      hIVp, ← hIVV, ← hIpV, ← hIpp]
    ring
  have hFV_TFV : ∫ r in Ioo (0 : ℝ) 1, F_V r * TF_V r =
      (1 / Real.pi) * ∑ i : Fin 5, ∑ j : Fin 5, (A_P_lit i j : ℝ) * c i * c j := by
    have hrew : (fun r : ℝ => F_V r * TF_V r) = fun r => ∑ i : Fin 5, ∑ j : Fin 5, (c i * c j) * (P_odd i r * TP_odd j r) := by
      ext r; dsimp only [F_V, TF_V]; rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ =>
      (integrableOn_P_odd_mul_TP_odd i j).const_mul _)), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum_aux Finset.univ (fun j _ => (integrableOn_P_odd_mul_TP_odd i j).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, inner_P_odd_TP_odd]; ring
  let P_TFV : ℝ → ℝ := fun r => ∑ k : Fin 5, ((wQ k : ℝ) * ∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi)) * P_odd k r
  let R_TFV : ℝ → ℝ := fun r => TF_V r - P_TFV r
  have hP_TFV_cont : Continuous P_TFV :=
    continuous_finset_sum_aux Finset.univ (fun k _ => continuous_const.mul (continuous_P_odd k))
  have hTFV2_int : IntegrableOn (fun r : ℝ => (TF_V r) ^ 2) (Ioo (0 : ℝ) 1) := by
    have hrew : (fun r : ℝ => (TF_V r) ^ 2) = fun r => ∑ i : Fin 5, ∑ j : Fin 5, (c i * c j) * (TP_odd i r * TP_odd j r) := by
      ext r; dsimp only [TF_V]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hrew]
    exact integrable_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ =>
      (integrableOn_TP_odd_mul_TP_odd i j).const_mul _))
  have hR_TFV2_int : IntegrableOn (fun r : ℝ => (R_TFV r) ^ 2) (Ioo (0 : ℝ) 1) := by
    have hP2 : IntegrableOn (fun r : ℝ => (P_TFV r) ^ 2) (Ioo (0 : ℝ) 1) :=
      (hP_TFV_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hTP : IntegrableOn (fun r : ℝ => TF_V r * P_TFV r) (Ioo (0 : ℝ) 1) := by
      have hrew : (fun r : ℝ => TF_V r * P_TFV r) = fun r =>
          ∑ i : Fin 5, ∑ k : Fin 5, (c i * ((wQ k : ℝ) * ∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi))) *
            (P_odd k r * TP_odd i r) := by
        ext r; dsimp only [TF_V, P_TFV]; rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))
      rw [hrew]
      exact integrable_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun k _ =>
        (integrableOn_P_odd_mul_TP_odd k i).const_mul _))
    have hrew : (fun r : ℝ => (R_TFV r) ^ 2) = fun r => (TF_V r) ^ 2 - 2 * (TF_V r * P_TFV r) + (P_TFV r) ^ 2 := by
      ext r; dsimp only [R_TFV]; ring
    rw [hrew]; exact (hTFV2_int.sub (hTP.const_mul 2)).add hP2
  have hcross_ub : 2 * (∫ r in Ioo (0 : ℝ) 1, F_perp r * TF_V r) ≤
      (epsQ : ℝ) * (∫ r in Ioo (0 : ℝ) 1, (F_perp r) ^ 2) +
      (1 / (epsQ : ℝ)) * (∫ r in Ioo (0 : ℝ) 1, (R_TFV r) ^ 2) := by
    have hFp_P_0 : ∫ r in Ioo (0 : ℝ) 1, F_perp r * P_TFV r = 0 := by
      have hrew : (fun r : ℝ => F_perp r * P_TFV r) = fun r =>
          ∑ k : Fin 5, ((wQ k : ℝ) * ∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi)) * (P_odd k r * F_perp r) := by
        ext r; dsimp only [P_TFV]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      have hPFp_int : ∀ k : Fin 5, IntegrableOn (fun r : ℝ => P_odd k r * F_perp r) (Ioo (0 : ℝ) 1) := fun k => by
        have hsp : (fun r : ℝ => P_odd k r * F_perp r) = fun r => P_odd k r * F r - P_odd k r * F_V r := by
          ext r; dsimp only [F_perp]; ring
        rw [hsp]; exact (hPF_int k).sub (((continuous_P_odd k).mul hF_V_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      rw [hrew, integral_finset_sum_aux Finset.univ (fun k _ => (hPFp_int k).const_mul _)]
      exact Finset.sum_eq_zero (fun k _ => by rw [integral_const_mul, horth k, mul_zero])
    have hFp_TFV_int : IntegrableOn (fun r : ℝ => F_perp r * TF_V r) (Ioo (0 : ℝ) 1) := by
      have hdom := (int_add_pt hFp2_int hTFV2_int).div_const 2
      have hm : Measurable (fun r : ℝ => F_perp r * TF_V r) :=
        hF_perp_meas.mul (Finset.measurable_sum Finset.univ (fun i _ => measurable_const.mul (measurable_TP_odd i)))
      refine hdom.mono' hm.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall (fun r => by
        rw [Real.norm_eq_abs]
        rcases le_or_gt 0 (F_perp r * TF_V r) with h | h
        · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (F_perp r - TF_V r)]
        · rw [abs_of_neg h]; nlinarith [sq_nonneg (F_perp r + TF_V r)])
    have hFp_P_int : IntegrableOn (fun r : ℝ => F_perp r * P_TFV r) (Ioo (0 : ℝ) 1) := by
      have hP2_i : IntegrableOn (fun r : ℝ => (P_TFV r) ^ 2) (Ioo (0 : ℝ) 1) :=
        (hP_TFV_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hdom := (int_add_pt hFp2_int hP2_i).div_const 2
      refine hdom.mono' (hF_perp_meas.mul hP_TFV_cont.measurable).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall (fun r => by
        rw [Real.norm_eq_abs]
        rcases le_or_gt 0 (F_perp r * P_TFV r) with h | h
        · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (F_perp r - P_TFV r)]
        · rw [abs_of_neg h]; nlinarith [sq_nonneg (F_perp r + P_TFV r)])
    have hFp_R_eq : ∫ r in Ioo (0 : ℝ) 1, F_perp r * TF_V r = ∫ r in Ioo (0 : ℝ) 1, F_perp r * R_TFV r := by
      have hrew : (fun r : ℝ => F_perp r * R_TFV r) = fun r => F_perp r * TF_V r - F_perp r * P_TFV r := by
        ext r; dsimp only [R_TFV]; ring
      rw [hrew, integral_sub hFp_TFV_int hFp_P_int, hFp_P_0, sub_zero]
    rw [hFp_R_eq, ← integral_const_mul]
    have hpt : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * (F_perp r * R_TFV r) ≤
        (epsQ : ℝ) * (F_perp r) ^ 2 + (1 / (epsQ : ℝ)) * (R_TFV r) ^ 2 := by
      intro r _
      have heps : (0 : ℝ) < (epsQ : ℝ) := by dsimp only [epsQ]; norm_num
      have hsq : 0 ≤ ((epsQ : ℝ) * F_perp r - R_TFV r) ^ 2 / (epsQ : ℝ) := div_nonneg (sq_nonneg _) heps.le
      have hrew : (epsQ : ℝ) * (F_perp r) ^ 2 + (1 / (epsQ : ℝ)) * (R_TFV r) ^ 2 - 2 * (F_perp r * R_TFV r) =
          ((epsQ : ℝ) * F_perp r - R_TFV r) ^ 2 / (epsQ : ℝ) := by field_simp [heps.ne']; ring
      linarith
    have hlhs_int : IntegrableOn (fun r : ℝ => 2 * (F_perp r * R_TFV r)) (Ioo (0 : ℝ) 1) :=
      ((hFp_TFV_int.sub hFp_P_int).congr
        (Filter.Eventually.of_forall (fun r => by dsimp only [R_TFV]; simp only [Pi.sub_apply]; ring))).const_mul 2
    have hrhs_int : IntegrableOn (fun r : ℝ =>
        (epsQ : ℝ) * (F_perp r) ^ 2 + (1 / (epsQ : ℝ)) * (R_TFV r) ^ 2) (Ioo (0 : ℝ) 1) :=
      int_add_pt (hFp2_int.const_mul (epsQ : ℝ)) (hR_TFV2_int.const_mul (1 / (epsQ : ℝ)))
    have hm := setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioo hpt
    rw [integral_add (hFp2_int.const_mul _) (hR_TFV2_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hm
    rw [integral_const_mul]
    exact hm
  have hR_TFV2_val : ∫ r in Ioo (0 : ℝ) 1, (R_TFV r) ^ 2 =
      ∑ i : Fin 5, ∑ j : Fin 5, ((K_P_pi2_lit i j : ℝ) + (B2_Q i j : ℝ) / Real.pi ^ 2) * c i * c j := by
    have hP2_int : IntegrableOn (fun r : ℝ => (P_TFV r) ^ 2) (Ioo (0 : ℝ) 1) :=
      (hP_TFV_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hTP_int : IntegrableOn (fun r : ℝ => TF_V r * P_TFV r) (Ioo (0 : ℝ) 1) := by
      have hrew : (fun r : ℝ => TF_V r * P_TFV r) = fun r =>
          ∑ i : Fin 5, ∑ k : Fin 5, (c i * ((wQ k : ℝ) * ∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi))) *
            (P_odd k r * TP_odd i r) := by
        ext r; dsimp only [TF_V, P_TFV]; rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))
      rw [hrew]
      exact integrable_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun k _ =>
        (integrableOn_P_odd_mul_TP_odd k i).const_mul _))
    have hI_TFV2 : ∫ r in Ioo (0 : ℝ) 1, (TF_V r) ^ 2 =
        ∑ i : Fin 5, ∑ j : Fin 5, ((K_P_pi2_lit i j : ℝ) + (K_P_rat_lit i j : ℝ) / Real.pi ^ 2) * c i * c j := by
      have hrew : (fun r : ℝ => (TF_V r) ^ 2) = fun r => ∑ i : Fin 5, ∑ j : Fin 5, (c i * c j) * (TP_odd i r * TP_odd j r) := by
        ext r; dsimp only [TF_V]; rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      rw [hrew, integral_finset_sum_aux Finset.univ (fun i _ => integrable_finset_sum_aux Finset.univ (fun j _ =>
        (integrableOn_TP_odd_mul_TP_odd i j).const_mul _))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_finset_sum_aux Finset.univ (fun j _ => (integrableOn_TP_odd_mul_TP_odd i j).const_mul _)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [integral_const_mul, inner_TP_odd_TP_odd]; ring
    have hI_P2 : ∫ r in Ioo (0 : ℝ) 1, (P_TFV r) ^ 2 =
        ∑ k : Fin 5, (wQ k : ℝ) * (∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi)) ^ 2 := by
      let α : Fin 5 → ℝ := fun k => (wQ k : ℝ) * ∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi)
      have hrew : (fun r : ℝ => (P_TFV r) ^ 2) = fun r => ∑ k : Fin 5, ∑ l : Fin 5, (α k * α l) * (P_odd k r * P_odd l r) := by
        ext r; dsimp only [P_TFV, α]; rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
      rw [hrew, integral_finset_sum_aux Finset.univ (fun k _ => integrable_finset_sum_aux Finset.univ (fun l _ =>
        (hP_mul_int k l).const_mul _))]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_finset_sum_aux Finset.univ (fun l _ => (hP_mul_int k l).const_mul _)]
      have hl : ∀ l : Fin 5, ∫ r in Ioo (0 : ℝ) 1, (α k * α l) * (P_odd k r * P_odd l r) =
          if k = l then (wQ k : ℝ) * (∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi)) ^ 2 else 0 := by
        intro l; rw [integral_const_mul, inner_P_odd]
        by_cases hkl : k = l
        · subst hkl; rw [if_pos rfl, if_pos rfl]; dsimp only [α]
          have hwk : (wQ k : ℝ) ≠ 0 := by fin_cases k <;> simp [wQ]
          field_simp [hwk]
        · rw [if_neg hkl, if_neg hkl]; ring
      simp_rw [hl, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hI_TP : ∫ r in Ioo (0 : ℝ) 1, TF_V r * P_TFV r =
        ∑ k : Fin 5, (wQ k : ℝ) * (∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi)) ^ 2 := by
      let α : Fin 5 → ℝ := fun k => (wQ k : ℝ) * ∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi)
      have hrew : (fun r : ℝ => TF_V r * P_TFV r) = fun r => ∑ k : Fin 5, ∑ i : Fin 5, (α k * c i) * (P_odd k r * TP_odd i r) := by
        ext r; dsimp only [TF_V, P_TFV, α]; rw [Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))
      rw [hrew, integral_finset_sum_aux Finset.univ (fun k _ => integrable_finset_sum_aux Finset.univ (fun i _ =>
        (integrableOn_P_odd_mul_TP_odd k i).const_mul _))]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_finset_sum_aux Finset.univ (fun i _ => (integrableOn_P_odd_mul_TP_odd k i).const_mul _)]
      have hsum : ∑ i : Fin 5, ∫ r in Ioo (0 : ℝ) 1, (α k * c i) * (P_odd k r * TP_odd i r) =
          α k * ∑ i : Fin 5, c i * ((A_P_lit k i : ℝ) / Real.pi) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by rw [integral_const_mul, inner_P_odd_TP_odd]; ring)
      rw [hsum]; dsimp only [α]; ring
    have hR2_rew : (fun r : ℝ => (R_TFV r) ^ 2) = fun r => (TF_V r) ^ 2 - 2 * (TF_V r * P_TFV r) + (P_TFV r) ^ 2 := by
      ext r; dsimp only [R_TFV]; ring
    rw [hR2_rew, integral_add (int_sub_pt hTFV2_int (hTP_int.const_mul 2)) hP2_int,
      integral_sub hTFV2_int (hTP_int.const_mul 2), integral_const_mul, hI_TFV2, hI_TP, hI_P2]
    have hP2_expand : ∑ k : Fin 5, (wQ k : ℝ) * (∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi)) ^ 2 =
        ∑ i : Fin 5, ∑ j : Fin 5, ((∑ k : Fin 5, (wQ k : ℝ) * (A_P_lit i k : ℝ) * (A_P_lit k j : ℝ)) / Real.pi ^ 2) * c i * c j := by
      have h1 : ∀ k : Fin 5, (wQ k : ℝ) * (∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi)) ^ 2 =
          ∑ i : Fin 5, ∑ j : Fin 5, ((wQ k : ℝ) * (A_P_lit i k : ℝ) * (A_P_lit k j : ℝ) / Real.pi ^ 2) * c i * c j := by
        intro k; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by rw [A_P_symm_Q i k]; ring))
      simp_rw [h1]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
    have hsub : (∑ i : Fin 5, ∑ j : Fin 5, ((K_P_pi2_lit i j : ℝ) + (K_P_rat_lit i j : ℝ) / Real.pi ^ 2) * c i * c j) -
        ∑ k : Fin 5, (wQ k : ℝ) * (∑ j : Fin 5, c j * ((A_P_lit k j : ℝ) / Real.pi)) ^ 2 =
        ∑ i : Fin 5, ∑ j : Fin 5, ((K_P_pi2_lit i j : ℝ) + (B2_Q i j : ℝ) / Real.pi ^ 2) * c i * c j := by
      rw [hP2_expand, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [B2_Q]; push_cast; ring
    linarith
  have hpi_err1 : |1 / Real.pi - 1 / (pi0Q : ℝ)| ≤ 1 / 10000000 := by
    have hgt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hlt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
    have h1 : 1 / (3.141593 : ℝ) ≤ 1 / Real.pi := div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hlt.le
    have h2 : 1 / Real.pi ≤ 1 / (3.141592 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hgt.le
    rw [abs_le]; dsimp only [pi0Q]; push_cast; constructor <;> linarith
  have hpi_err2 : |1 / Real.pi ^ 2 - 1 / (pi0Q : ℝ) ^ 2| ≤ 1 / 10000000 := by
    have hgt : (3.141592 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 2
    have hlt : Real.pi ^ 2 ≤ (3.141593 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
    have h1 : 1 / (3.141593 : ℝ) ^ 2 ≤ 1 / Real.pi ^ 2 := div_le_div_of_nonneg_left (by norm_num) (pow_pos Real.pi_pos 2) hlt
    have h2 : 1 / Real.pi ^ 2 ≤ 1 / (3.141592 : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hgt
    rw [abs_le]; dsimp only [pi0Q]; push_cast; constructor <;> linarith
  have hquad_err : ∀ (B : Fin 5 → Fin 5 → ℝ), (∀ i j, B i j = B j i) →
      ∀ δ : ℝ, |δ| ≤ 1 / 10000000 →
      δ * (∑ i : Fin 5, ∑ j : Fin 5, B i j * c i * c j) ≤
        ∑ i : Fin 5, ((1 / 10000000 : ℝ) * ∑ j : Fin 5, |B i j|) * (c i) ^ 2 := by
    intro B hBs δ hδ
    have hstep1 : δ * (∑ i : Fin 5, ∑ j : Fin 5, B i j * c i * c j) ≤
        (1 / 10000000 : ℝ) * ∑ i : Fin 5, ∑ j : Fin 5, |B i j| * ((c i) ^ 2 + (c j) ^ 2) / 2 := by
      have h1 : δ * (∑ i : Fin 5, ∑ j : Fin 5, B i j * c i * c j) ≤
          |δ| * |∑ i : Fin 5, ∑ j : Fin 5, B i j * c i * c j| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |∑ i : Fin 5, ∑ j : Fin 5, B i j * c i * c j| ≤
          ∑ i : Fin 5, ∑ j : Fin 5, |B i j| * ((c i) ^ 2 + (c j) ^ 2) / 2 := by
        calc |∑ i : Fin 5, ∑ j : Fin 5, B i j * c i * c j|
            ≤ ∑ i : Fin 5, |∑ j : Fin 5, B i j * c i * c j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 5, ∑ j : Fin 5, |B i j * c i * c j| :=
              Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : Fin 5, ∑ j : Fin 5, |B i j| * ((c i) ^ 2 + (c j) ^ 2) / 2 := by
              refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
              rw [abs_mul, abs_mul, mul_assoc]
              have ham : |c i| * |c j| ≤ ((c i) ^ 2 + (c j) ^ 2) / 2 := by
                nlinarith [sq_nonneg (|c i| - |c j|), sq_abs (c i), sq_abs (c j)]
              have hmul := mul_le_mul_of_nonneg_left ham (abs_nonneg (B i j))
              linarith
      exact le_trans h1 (mul_le_mul hδ h2 (abs_nonneg _) (by norm_num))
    have hsym_eq : ∑ i : Fin 5, ∑ j : Fin 5, |B i j| * ((c i) ^ 2 + (c j) ^ 2) / 2 =
        ∑ i : Fin 5, (∑ j : Fin 5, |B i j|) * (c i) ^ 2 := by
      have ha : ∀ i j : Fin 5, |B i j| * ((c i) ^ 2 + (c j) ^ 2) / 2 =
          |B i j| * (c i) ^ 2 / 2 + |B i j| * (c j) ^ 2 / 2 := fun i j => by ring
      simp_rw [ha, Finset.sum_add_distrib]
      have hswap : ∑ i : Fin 5, ∑ j : Fin 5, |B i j| * (c j) ^ 2 / 2 =
          ∑ i : Fin 5, ∑ j : Fin 5, |B i j| * (c i) ^ 2 / 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by rw [hBs i j]))
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hsym_eq] at hstep1
    refine le_trans hstep1 (le_of_eq ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have herr_A := hquad_err (fun i j => (A_P_lit i j : ℝ)) (fun i j => by exact_mod_cast A_P_symm_Q i j)
    (1 / Real.pi - 1 / (pi0Q : ℝ)) hpi_err1
  have herr_B2 := hquad_err (fun i j => (B2_Q i j : ℝ)) (fun i j => by exact_mod_cast B2_symm_Q i j)
    (1 / Real.pi ^ 2 - 1 / (pi0Q : ℝ) ^ 2) hpi_err2
  have hM_nn := quadForm_M_rat_nonneg hsym hdom hD c
  have hperp_bd := orth_perp_T_bound hF_perp_meas hF_perp_bdd horth
  have hpen_tot : ∑ i : Fin 5, ((1 / 10000000 : ℝ) * (∑ j : Fin 5, |(A_P_lit i j : ℝ)|) +
      ((1 / 10000000 : ℝ) / (epsQ : ℝ)) * (∑ j : Fin 5, |(B2_Q i j : ℝ)|)) * (c i) ^ 2 ≤
      ∑ i : Fin 5, (penQ : ℝ) * (c i) ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hQ : (((1 / 10000000 : ℚ) * (∑ j : Fin 5, |A_P_lit i j|) +
        ((1 / 10000000 : ℚ) / epsQ) * (∑ j : Fin 5, |B2_Q i j|) : ℚ) : ℝ) ≤ (penQ : ℝ) := by
      exact_mod_cast pen_check_Q i
    push_cast at hQ; exact hQ
  have hM_expand : ∑ i : Fin 5, ∑ j : Fin 5, (M_rat_Q sig g1 g2 i j : ℝ) * c i * c j =
      (sig : ℝ) * (∑ i : Fin 5, (1 / (wQ i : ℝ)) * (c i) ^ 2) -
      (∑ i : Fin 5, (penQ : ℝ) * (c i) ^ 2) +
      (g1 : ℝ) * (∑ i : Fin 5, ((u1Q i : ℝ) / (wQ i : ℝ)) * c i) ^ 2 +
      (g2 : ℝ) * (∑ i : Fin 5, ((u2Q i : ℝ) / (wQ i : ℝ)) * c i) ^ 2 -
      (1 / (pi0Q : ℝ)) * (∑ i : Fin 5, ∑ j : Fin 5, (A_P_lit i j : ℝ) * c i * c j) -
      (1 / (epsQ : ℝ)) * (∑ i : Fin 5, ∑ j : Fin 5, ((K_P_pi2_lit i j : ℝ) + (B2_Q i j : ℝ) / (pi0Q : ℝ) ^ 2) * c i * c j) := by
    have hterm : ∀ i j : Fin 5, (M_rat_Q sig g1 g2 i j : ℝ) * c i * c j =
        (if i = j then ((sig : ℝ) / (wQ i : ℝ) - (penQ : ℝ)) * (c i) ^ 2 else 0) +
        (g1 : ℝ) * (((u1Q i : ℝ) / (wQ i : ℝ)) * c i) * (((u1Q j : ℝ) / (wQ j : ℝ)) * c j) +
        (g2 : ℝ) * (((u2Q i : ℝ) / (wQ i : ℝ)) * c i) * (((u2Q j : ℝ) / (wQ j : ℝ)) * c j) -
        (1 / (pi0Q : ℝ)) * ((A_P_lit i j : ℝ) * c i * c j) -
        (1 / (epsQ : ℝ)) * (((K_P_pi2_lit i j : ℝ) + (B2_Q i j : ℝ) / (pi0Q : ℝ) ^ 2) * c i * c j) := by
      intro i j; dsimp only [M_rat_Q]
      by_cases hij : i = j
      · subst hij; simp only [ite_true]; push_cast; ring
      · simp only [hij, ite_false]; push_cast; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hdiag_eq : ∑ i : Fin 5, ((sig : ℝ) / (wQ i : ℝ) - (penQ : ℝ)) * (c i) ^ 2 =
        (sig : ℝ) * (∑ i : Fin 5, (1 / (wQ i : ℝ)) * (c i) ^ 2) - ∑ i : Fin 5, (penQ : ℝ) * (c i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun i _ => by ring)
    have hg1_eq : ∑ i : Fin 5, ∑ j : Fin 5, (g1 : ℝ) * (((u1Q i : ℝ) / (wQ i : ℝ)) * c i) * (((u1Q j : ℝ) / (wQ j : ℝ)) * c j) =
        (g1 : ℝ) * (∑ i : Fin 5, ((u1Q i : ℝ) / (wQ i : ℝ)) * c i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring))
    have hg2_eq : ∑ i : Fin 5, ∑ j : Fin 5, (g2 : ℝ) * (((u2Q i : ℝ) / (wQ i : ℝ)) * c i) * (((u2Q j : ℝ) / (wQ j : ℝ)) * c j) =
        (g2 : ℝ) * (∑ i : Fin 5, ((u2Q i : ℝ) / (wQ i : ℝ)) * c i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring))
    have hA_eq : ∑ i : Fin 5, ∑ j : Fin 5, (1 / (pi0Q : ℝ)) * ((A_P_lit i j : ℝ) * c i * c j) =
        (1 / (pi0Q : ℝ)) * ∑ i : Fin 5, ∑ j : Fin 5, (A_P_lit i j : ℝ) * c i * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
    have hK_eq : ∑ i : Fin 5, ∑ j : Fin 5, (1 / (epsQ : ℝ)) * (((K_P_pi2_lit i j : ℝ) + (B2_Q i j : ℝ) / (pi0Q : ℝ) ^ 2) * c i * c j) =
        (1 / (epsQ : ℝ)) * ∑ i : Fin 5, ∑ j : Fin 5, ((K_P_pi2_lit i j : ℝ) + (B2_Q i j : ℝ) / (pi0Q : ℝ) ^ 2) * c i * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
    rw [hdiag_eq, hg1_eq, hg2_eq, hA_eq, hK_eq]
  have hpi_diff_A : (1 / Real.pi) * (∑ i : Fin 5, ∑ j : Fin 5, (A_P_lit i j : ℝ) * c i * c j) -
      (1 / (pi0Q : ℝ)) * (∑ i : Fin 5, ∑ j : Fin 5, (A_P_lit i j : ℝ) * c i * c j) =
      (1 / Real.pi - 1 / (pi0Q : ℝ)) * (∑ i : Fin 5, ∑ j : Fin 5, (A_P_lit i j : ℝ) * c i * c j) := by ring
  have hpi_diff_B2 : (∑ i : Fin 5, ∑ j : Fin 5, ((K_P_pi2_lit i j : ℝ) + (B2_Q i j : ℝ) / Real.pi ^ 2) * c i * c j) -
      (∑ i : Fin 5, ∑ j : Fin 5, ((K_P_pi2_lit i j : ℝ) + (B2_Q i j : ℝ) / (pi0Q : ℝ) ^ 2) * c i * c j) =
      (1 / Real.pi ^ 2 - 1 / (pi0Q : ℝ) ^ 2) * (∑ i : Fin 5, ∑ j : Fin 5, (B2_Q i j : ℝ) * c i * c j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have hheps : (0 : ℝ) < (epsQ : ℝ) := by dsimp only [epsQ]; norm_num
  have hB2_scaled : (1 / (epsQ : ℝ)) * ((1 / Real.pi ^ 2 - 1 / (pi0Q : ℝ) ^ 2) *
      (∑ i : Fin 5, ∑ j : Fin 5, (B2_Q i j : ℝ) * c i * c j)) ≤
      ∑ i : Fin 5, (((1 / 10000000 : ℝ) / (epsQ : ℝ)) * ∑ j : Fin 5, |(B2_Q i j : ℝ)|) * (c i) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left herr_B2 (by positivity : 0 ≤ 1 / (epsQ : ℝ))
    refine le_trans hmul (le_of_eq ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have hsum_err : ∑ i : Fin 5, ((1 / 10000000 : ℝ) * ∑ j : Fin 5, |(A_P_lit i j : ℝ)|) * (c i) ^ 2 +
      ∑ i : Fin 5, (((1 / 10000000 : ℝ) / (epsQ : ℝ)) * ∑ j : Fin 5, |(B2_Q i j : ℝ)|) * (c i) ^ 2 =
      ∑ i : Fin 5, ((1 / 10000000 : ℝ) * (∑ j : Fin 5, |(A_P_lit i j : ℝ)|) +
        ((1 / 10000000 : ℝ) / (epsQ : ℝ)) * (∑ j : Fin 5, |(B2_Q i j : ℝ)|)) * (c i) ^ 2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have hFp_nn : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, (F_perp r) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo (fun _ _ => sq_nonneg _)
  have heps_val : (epsQ : ℝ) = 12 / 1000 := by dsimp only [epsQ]; norm_num
  have hperp_tot : ((1529 / 10000 : ℝ) + (epsQ : ℝ)) * (∫ r in Ioo (0 : ℝ) 1, (F_perp r) ^ 2) ≤
      (sig : ℝ) * (∫ r in Ioo (0 : ℝ) 1, (F_perp r) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hFp_nn
  have hB2_diff : (1 / (epsQ : ℝ)) * (∑ i : Fin 5, ∑ j : Fin 5, ((K_P_pi2_lit i j : ℝ) + (B2_Q i j : ℝ) / Real.pi ^ 2) * c i * c j) -
      (1 / (epsQ : ℝ)) * (∑ i : Fin 5, ∑ j : Fin 5, ((K_P_pi2_lit i j : ℝ) + (B2_Q i j : ℝ) / (pi0Q : ℝ) ^ 2) * c i * c j) =
      (1 / (epsQ : ℝ)) * ((1 / Real.pi ^ 2 - 1 / (pi0Q : ℝ) ^ 2) * (∑ i : Fin 5, ∑ j : Fin 5, (B2_Q i j : ℝ) * c i * c j)) := by
    rw [← mul_sub, hpi_diff_B2]
  rw [hFTF_split, hF2_split, hFV2_val, hphi1_val, hphi2_val, hFV_TFV]
  rw [hR_TFV2_val] at hcross_ub
  rw [hM_expand] at hM_nn
  linarith

theorem operator_bound_A {F : ℝ → ℝ} (hF_meas : Measurable F) {C : ℝ}
    (hF_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, |F r| ≤ C) :
    ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r ≤
      (197 / 1000 : ℝ) * (∫ r in Ioo (0 : ℝ) 1, (F r) ^ 2) +
      (303 / 1000 : ℝ) * (∫ r in Ioo (0 : ℝ) 1, phi1 r * F r) ^ 2 := by
  have h := operator_bound_core (sig := 197 / 1000) (g1 := 303 / 1000) (g2 := 0)
    (L := L_A_Q) (D := D_A_Q) (by norm_num) (E_Q_symm _ _ _ _ _) E_A_diagDom_Q D_A_nonneg_Q hF_meas hF_bdd
  push_cast at h
  linarith

theorem operator_bound_B {F : ℝ → ℝ} (hF_meas : Measurable F) {C : ℝ}
    (hF_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, |F r| ≤ C) :
    ∫ r in Ioo (0 : ℝ) 1, F r * T_op F r ≤
      (172 / 1000 : ℝ) * (∫ r in Ioo (0 : ℝ) 1, (F r) ^ 2) +
      (329 / 1000 : ℝ) * (∫ r in Ioo (0 : ℝ) 1, phi1 r * F r) ^ 2 +
      (26 / 1000 : ℝ) * (∫ r in Ioo (0 : ℝ) 1, phi2 r * F r) ^ 2 := by
  have h := operator_bound_core (sig := 172 / 1000) (g1 := 329 / 1000) (g2 := 26 / 1000)
    (L := L_B_Q) (D := D_B_Q) (by norm_num) (E_Q_symm _ _ _ _ _) E_B_diagDom_Q D_B_nonneg_Q hF_meas hF_bdd
  push_cast at h
  linarith

end Tf078Helpers
