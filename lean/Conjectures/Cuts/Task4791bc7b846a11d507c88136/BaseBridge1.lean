import Mathlib
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseAnaDefs
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseLow2
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseToom2

namespace Task4791Bridge
open Finset
noncomputable def cellBudgetLo (q l u : ℕ) : ℝ :=
  (l : ℝ) / ((3360 : ℝ) * Real.log (u : ℝ)) -
    (Real.log 4 + (Task4791Analytic.resPenNum q : ℝ) / 1000000) * Real.sqrt (u : ℝ) -
    2 * (u : ℝ) ^ (1 / 3 : ℝ) * Real.log (u : ℝ)
noncomputable def cellBudgetHi (l u : ℕ) : ℝ :=
  (l : ℝ) / ((3360 : ℝ) * Real.log (u : ℝ)) -
    Real.log 4 * Real.sqrt (u : ℝ) -
    2 * (u : ℝ) ^ (1 / 3 : ℝ) * Real.log (u : ℝ)
def CellBoundTheta (node : ℕ → ℕ) (q a i : ℕ) : Prop :=
  let l := node i
  let u := node (i + 1)
  2 ≤ l ∧
    (u : ℝ) / (q.totient : ℝ) - cellBudgetLo q l u ≤ Low43.Mesh.psi q a l ∧
    Low43.Mesh.psi q a u ≤ (l : ℝ) / (q.totient : ℝ) + cellBudgetHi l u
theorem interpolate_psi {q a l n u : ℕ}
    (hl2 : 2 ≤ l) (hln : l ≤ n) (hnu : n ≤ u)
    (hlo : (u : ℝ) / (q.totient : ℝ) - cellBudgetLo q l u ≤ Low43.Mesh.psi q a l)
    (hhi : Low43.Mesh.psi q a u ≤ (l : ℝ) / (q.totient : ℝ) + cellBudgetHi l u) :
    (n : ℝ) / (q.totient : ℝ) - (Task4791Analytic.rhsTheta (n : ℝ) -
      (Task4791Analytic.resPenNum q : ℝ) / 1000000 * Real.sqrt (n : ℝ)) ≤ Low43.Mesh.psi q a n ∧
    Low43.Mesh.psi q a n ≤ (n : ℝ) / (q.totient : ℝ) + Task4791Analytic.rhsTheta (n : ℝ) := by
  have hlR : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
  have hlnR : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln
  have hnuR : (n : ℝ) ≤ (u : ℝ) := by exact_mod_cast hnu
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlogu_ge : Real.log (n : ℝ) ≤ Real.log (u : ℝ) := Real.log_le_log hn_pos hnuR
  have hden_n : 0 < (3360 : ℝ) * Real.log (n : ℝ) := by positivity
  have hden_le : (3360 : ℝ) * Real.log (n : ℝ) ≤ (3360 : ℝ) * Real.log (u : ℝ) := by nlinarith
  have hmain : (l : ℝ) / ((3360 : ℝ) * Real.log (u : ℝ)) ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg l) hden_n hden_le).trans
      (div_le_div_of_nonneg_right hlnR hden_n.le)
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (u : ℝ) := Real.sqrt_le_sqrt hnuR
  have hcbrt_le : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (u : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hn_pos.le hnuR (by norm_num)
  have hcbrt_log : (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) ≤
      (u : ℝ) ^ (1 / 3 : ℝ) * Real.log (u : ℝ) :=
    mul_le_mul hcbrt_le hlogu_ge hlogn_pos.le (Real.rpow_nonneg (by linarith) _)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpen_nn : 0 ≤ (Task4791Analytic.resPenNum q : ℝ) / 1000000 := by positivity
  have hbudLo : cellBudgetLo q l u ≤
      Task4791Analytic.rhsTheta (n : ℝ) -
        (Task4791Analytic.resPenNum q : ℝ) / 1000000 * Real.sqrt (n : ℝ) := by
    unfold cellBudgetLo Task4791Analytic.rhsTheta
    have hsq := mul_le_mul_of_nonneg_left hsqrt_le (add_nonneg hlog4_nn hpen_nn)
    linarith only [hmain, hsq, hcbrt_log]
  have hbudHi : cellBudgetHi l u ≤ Task4791Analytic.rhsTheta (n : ℝ) := by
    unfold cellBudgetHi Task4791Analytic.rhsTheta
    have hsq := mul_le_mul_of_nonneg_left hsqrt_le hlog4_nn
    linarith only [hmain, hsq, hcbrt_log]
  have hphi_nn : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hlowM : (l : ℝ) / (q.totient : ℝ) ≤ (n : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right hlnR hphi_nn
  have hhighM : (n : ℝ) / (q.totient : ℝ) ≤ (u : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right hnuR hphi_nn
  have hpsi_lo := Low43.Mesh.psi_mono q a hln
  have hpsi_hi := Low43.Mesh.psi_mono q a hnu
  exact ⟨by linarith only [hlo, hpsi_lo, hhighM, hbudLo],
         by linarith only [hhi, hpsi_hi, hlowM, hbudHi]⟩
theorem low_of_cells_psi {node : ℕ → ℕ} {k q a n : ℕ}
    (hk : 0 < k) (hl : node 0 ≤ n) (hu : n ≤ node k)
    (cert : ∀ i < k, CellBoundTheta node q a i) :
    (n : ℝ) / (q.totient : ℝ) - (Task4791Analytic.rhsTheta (n : ℝ) -
      (Task4791Analytic.resPenNum q : ℝ) / 1000000 * Real.sqrt (n : ℝ)) ≤ Low43.Mesh.psi q a n ∧
    Low43.Mesh.psi q a n ≤ (n : ℝ) / (q.totient : ℝ) + Task4791Analytic.rhsTheta (n : ℝ) := by
  obtain ⟨i, hi, hlo, hup⟩ := Low43.Mesh.bracket node n k hk hl hu
  obtain ⟨h2, hcellLo, hcellHi⟩ := cert i hi
  exact interpolate_psi h2 hlo hup hcellLo hcellHi
def LowBandPsiOK (q : ℕ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ x : ℕ, 10 ^ 12 ≤ x → x ≤ Task4791Analytic.highCut q →
    (x : ℝ) / (q.totient : ℝ) - (Task4791Analytic.rhsTheta (x : ℝ) -
      (Task4791Analytic.resPenNum q : ℝ) / 1000000 * Real.sqrt (x : ℝ)) ≤ Low43.Mesh.psi q a x ∧
    Low43.Mesh.psi q a x ≤ (x : ℝ) / (q.totient : ℝ) + Task4791Analytic.rhsTheta (x : ℝ)
def rho43Num : ℕ := 802632499200
def rho43Den : ℕ := 5663533044013
noncomputable def rho43 (q : ℕ) : ℝ :=
  ((rho43Num : ℝ) / (rho43Den : ℝ)) / (q.totient : ℝ)
noncomputable def loSum (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℕ :=
  ∑ i ∈ range (j + 1 - k), i * Low43.BinTransfer.count q B bin k c i
noncomputable def hiSum (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℕ :=
  ∑ i ∈ range (j + 1), (i + k) * Low43.BinTransfer.count q B bin k c i
noncomputable def shortLo420 (q B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℤ :=
  ((420 * loSum q B bin 1 c j + 140 * loSum q B bin 3 c j +
    84 * loSum q B bin 5 c j + 60 * loSum q B bin 7 c j : ℕ) : ℤ) -
  ((210 * hiSum q B bin 2 c j + 105 * hiSum q B bin 4 c j +
    70 * hiSum q B bin 6 c j : ℕ) : ℤ)
noncomputable def shortHi420 (q B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℤ :=
  ((420 * hiSum q B bin 1 c j + 140 * hiSum q B bin 3 c j +
    84 * hiSum q B bin 5 c j + 60 * hiSum q B bin 7 c j : ℕ) : ℤ) -
  ((210 * loSum q B bin 2 c j + 105 * loSum q B bin 4 c j +
    70 * loSum q B bin 6 c j : ℕ) : ℤ)
private theorem loSum_eq_R_lo (R : ℕ+) (q B : ℕ) (bin : ℕ → ℕ) {k c j : ℕ} (hk : k ≤ j + 1) :
    (loSum q B bin k c j : ℝ) = ((R : ℕ) : ℝ) * Low43.ShortMass.lo R q B bin k c j := by
  have hR : ((R : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.2.ne'
  have hset : (range (j + 1)).filter (fun i => i + k ≤ j) = range (j + 1 - k) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  unfold loSum Low43.ShortMass.lo Low43.BinTransfer.lowWeight
  rw [hset, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hR]
private theorem hiSum_eq_R_hi (R : ℕ+) (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) :
    (hiSum q B bin k c j : ℝ) = ((R : ℕ) : ℝ) * Low43.ShortMass.hi R q B bin k c j := by
  have hR : ((R : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.2.ne'
  unfold hiSum Low43.ShortMass.hi Low43.BinTransfer.highWeight
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hR]
theorem shortLo420_eq (R : ℕ+) (q B : ℕ) (bin : ℕ → ℕ) (c : ℕ) {j : ℕ} (hj : 7 ≤ j + 1) :
    (shortLo420 q B bin c j : ℝ) =
      (420 * ((R : ℕ) : ℝ)) * Low43.ShortMass.bound R false q B bin c j := by
  unfold shortLo420 Low43.ShortMass.bound Low43.LogShort.terms Low43.ShortMass.shortWeight
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hs0 : (0 : ℝ) ≤ (-1 : ℝ) ^ 0 / ((0 : ℕ) + 1 : ℝ) := by norm_num
  have hs1 : ¬ (0 : ℝ) ≤ (-1 : ℝ) ^ 1 / ((1 : ℕ) + 1 : ℝ) := by norm_num
  have hs2 : (0 : ℝ) ≤ (-1 : ℝ) ^ 2 / ((2 : ℕ) + 1 : ℝ) := by norm_num
  have hs3 : ¬ (0 : ℝ) ≤ (-1 : ℝ) ^ 3 / ((3 : ℕ) + 1 : ℝ) := by norm_num
  have hs4 : (0 : ℝ) ≤ (-1 : ℝ) ^ 4 / ((4 : ℕ) + 1 : ℝ) := by norm_num
  have hs5 : ¬ (0 : ℝ) ≤ (-1 : ℝ) ^ 5 / ((5 : ℕ) + 1 : ℝ) := by norm_num
  have hs6 : (0 : ℝ) ≤ (-1 : ℝ) ^ 6 / ((6 : ℕ) + 1 : ℝ) := by norm_num
  simp only [decide_eq_true hs0, decide_eq_false hs1, decide_eq_true hs2, decide_eq_false hs3,
    decide_eq_true hs4, decide_eq_false hs5, decide_eq_true hs6, Bool.false_eq_true, ite_true,
    ite_false]
  push_cast
  rw [loSum_eq_R_lo R q B bin (by omega), loSum_eq_R_lo R q B bin (by omega),
    loSum_eq_R_lo R q B bin (by omega), loSum_eq_R_lo R q B bin (by omega),
    hiSum_eq_R_hi R q B bin 2 c j, hiSum_eq_R_hi R q B bin 4 c j, hiSum_eq_R_hi R q B bin 6 c j]
  ring
theorem shortHi420_eq (R : ℕ+) (q B : ℕ) (bin : ℕ → ℕ) (c : ℕ) {j : ℕ} (hj : 7 ≤ j + 1) :
    (shortHi420 q B bin c j : ℝ) =
      (420 * ((R : ℕ) : ℝ)) * Low43.ShortMass.bound R true q B bin c j := by
  unfold shortHi420 Low43.ShortMass.bound Low43.LogShort.terms Low43.ShortMass.shortWeight
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hs0 : (0 : ℝ) ≤ (-1 : ℝ) ^ 0 / ((0 : ℕ) + 1 : ℝ) := by norm_num
  have hs1 : ¬ (0 : ℝ) ≤ (-1 : ℝ) ^ 1 / ((1 : ℕ) + 1 : ℝ) := by norm_num
  have hs2 : (0 : ℝ) ≤ (-1 : ℝ) ^ 2 / ((2 : ℕ) + 1 : ℝ) := by norm_num
  have hs3 : ¬ (0 : ℝ) ≤ (-1 : ℝ) ^ 3 / ((3 : ℕ) + 1 : ℝ) := by norm_num
  have hs4 : (0 : ℝ) ≤ (-1 : ℝ) ^ 4 / ((4 : ℕ) + 1 : ℝ) := by norm_num
  have hs5 : ¬ (0 : ℝ) ≤ (-1 : ℝ) ^ 5 / ((5 : ℕ) + 1 : ℝ) := by norm_num
  have hs6 : (0 : ℝ) ≤ (-1 : ℝ) ^ 6 / ((6 : ℕ) + 1 : ℝ) := by norm_num
  simp only [decide_eq_true hs0, decide_eq_false hs1, decide_eq_true hs2, decide_eq_false hs3,
    decide_eq_true hs4, decide_eq_false hs5, decide_eq_true hs6, Bool.true_eq_false, ite_true,
    ite_false]
  push_cast
  rw [hiSum_eq_R_hi R q B bin 1 c j, hiSum_eq_R_hi R q B bin 3 c j,
    hiSum_eq_R_hi R q B bin 5 c j, hiSum_eq_R_hi R q B bin 7 c j,
    loSum_eq_R_lo R q B bin (by omega), loSum_eq_R_lo R q B bin (by omega),
    loSum_eq_R_lo R q B bin (by omega)]
  ring
theorem log4_le_rat : Real.log 4 ≤ (1386295 : ℝ) / 1000000 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  linarith [Real.log_two_lt_d9, h4]
structure RefTier where
  R : ℕ+
  B : ℕ
  hB_pos : 0 < B
  bin : ℕ → ℕ
  hbin : Low43.BinTransfer.binGood R B bin
  stride : ℕ
  J0 : ℕ
  hJ0 : 7 ≤ J0 + 1
  cellCount : ℕ
  nodeW : ℕ
  hnodeW : 2 ≤ nodeW
  node : ℕ → ℕ
  node_ge2 : ∀ i ≤ cellCount, 2 ≤ node i
  node_power : ∀ i ≤ cellCount, (node i) ^ 2 ≤ B ^ 3
  node_prod : ∀ i ≤ cellCount, node i < (B + 1) * (B + 1)
  node_cap : ∀ i ≤ cellCount, node i < 47 ^ (Low43.LogShort.terms + 1)
  node_log_lo : ∀ i ≤ cellCount,
    ((J0 + stride * i : ℕ) : ℝ) / ((R : ℕ) : ℝ) ≤ Real.log (node i : ℝ)
  node_log_hi : ∀ i ≤ cellCount,
    Real.log (node i : ℝ) < (((J0 + stride * i : ℕ) : ℝ) + 1) / ((R : ℕ) : ℝ)
  u420RW : ℕ
  l420RW : ℕ
  netBudgetLoW : ℕ
  sqrtUnitHiW : ℕ
  centerLoW : ℕ
  centerHiW : ℕ
  nzLogLoW : ℕ
  nzLogHiW : ℕ
  log14HiW : ℕ
  netBudgetLo : ℕ → ℕ
  sqrtUnitHi : ℕ → ℕ
  centerLo : ℕ → ℕ
  centerHi : ℕ → ℕ
  nzLogLo : ℕ → ℕ
  nzLogHi : ℕ → ℕ
  log14Hi : ℕ → ℕ
  u420RW_eq : u420RW = Cyclo43.Words.packed nodeW cellCount (fun i => 420 * (R : ℕ) * node (i + 1))
  l420RW_eq : l420RW = Cyclo43.Words.packed nodeW cellCount (fun i => 420 * (R : ℕ) * node i)
  netBudgetLoW_eq : netBudgetLoW = Cyclo43.Words.packed nodeW cellCount netBudgetLo
  sqrtUnitHiW_eq : sqrtUnitHiW = Cyclo43.Words.packed nodeW cellCount sqrtUnitHi
  centerLoW_eq : centerLoW = Cyclo43.Words.packed nodeW cellCount centerLo
  centerHiW_eq : centerHiW = Cyclo43.Words.packed nodeW cellCount centerHi
  nzLogLoW_eq : nzLogLoW = Cyclo43.Words.packed nodeW cellCount nzLogLo
  nzLogHiW_eq : nzLogHiW = Cyclo43.Words.packed nodeW cellCount nzLogHi
  log14HiW_eq : log14HiW = Cyclo43.Words.packed nodeW cellCount log14Hi
  u420RCap : ℕ
  l420RCap : ℕ
  netBudgetCap : ℕ
  sqrtUnitCap : ℕ
  centerCap : ℕ
  nzLogCap : ℕ
  log14Cap : ℕ
  u420R_le : ∀ i < cellCount, 420 * (R : ℕ) * node (i + 1) ≤ u420RCap
  l420R_le : ∀ i < cellCount, 420 * (R : ℕ) * node i ≤ l420RCap
  netBudget_le : ∀ i < cellCount, netBudgetLo i ≤ netBudgetCap
  sqrtUnit_le : ∀ i < cellCount, sqrtUnitHi i ≤ sqrtUnitCap
  centerLo_le : ∀ i < cellCount, centerLo i ≤ centerCap
  centerHi_le : ∀ i < cellCount, centerHi i ≤ centerCap
  nzLogLo_le : ∀ i < cellCount, nzLogLo i ≤ nzLogCap
  nzLogHi_le : ∀ i < cellCount, nzLogHi i ≤ nzLogCap
  log14_le : ∀ i < cellCount, log14Hi i ≤ log14Cap
  netBudgetLo_spec : ∀ i < cellCount,
    (netBudgetLo i : ℝ) ≤
      ((R : ℕ) : ℝ) * (node i : ℝ) / (8 * Real.log (node (i + 1) : ℝ)) -
      840 * ((R : ℕ) : ℝ) * (node (i + 1) : ℝ) ^ (1 / 3 : ℝ) * Real.log (node (i + 1) : ℝ)
  sqrtUnitHi_spec : ∀ i < cellCount,
    (420 * ((R : ℕ) : ℝ)) * Real.sqrt (node (i + 1) : ℝ) / 1000000 ≤ (sqrtUnitHi i : ℝ)
  centerLo_spec : ∀ i < cellCount,
    (centerLo i : ℝ) ≤
      (420 * ((R : ℕ) : ℝ)) * ((rho43Num : ℝ) / (rho43Den : ℝ)) *
        ∑ d ∈ Low43.Long.divs B (node i),
          (ArithmeticFunction.moebius d : ℝ) * Low43.Long.mainTerm B (node i) d
  centerHi_spec : ∀ i < cellCount,
    (420 * ((R : ℕ) : ℝ)) * ((rho43Num : ℝ) / (rho43Den : ℝ)) *
        ∑ d ∈ Low43.Long.divs B (node (i + 1)),
          (ArithmeticFunction.moebius d : ℝ) * Low43.Long.mainTerm B (node (i + 1)) d ≤
      (centerHi i : ℝ)
  nzLogLo_spec : ∀ i < cellCount,
    (420 * ((R : ℕ) : ℝ)) * ((Low43.Long.nonzeroDivs B (node i)).card : ℝ) *
        Real.log (node i : ℝ) ≤ (nzLogLo i : ℝ)
  nzLogHi_spec : ∀ i < cellCount,
    (420 * ((R : ℕ) : ℝ)) * ((Low43.Long.nonzeroDivs B (node (i + 1))).card : ℝ) *
        Real.log (node (i + 1) : ℝ) ≤ (nzLogHi i : ℝ)
  log14Hi_spec : ∀ i < cellCount,
    (420 * ((R : ℕ) : ℝ)) * (14 * Real.log (node (i + 1) : ℝ)) ≤ (log14Hi i : ℝ)
def RefTier.J (T : RefTier) (i : ℕ) : ℕ := T.J0 + T.stride * i
def RefTier.nodeCount (T : RefTier) : ℕ := T.cellCount + 1
def RefTier.phiLoPosFn (T : RefTier) (phiQ penNum Dlong i : ℕ) : ℕ :=
  420 * (T.R : ℕ) * T.node (i + 1) +
    (phiQ * (1386295 + penNum)) * T.sqrtUnitHi i +
    (phiQ * Dlong) * T.nzLogLo i
def RefTier.phiLoNegFn (T : RefTier) (phiQ i : ℕ) : ℕ :=
  phiQ * T.netBudgetLo i + T.centerLo i
def RefTier.phiHiPosFn (T : RefTier) (phiQ i : ℕ) : ℕ :=
  420 * (T.R : ℕ) * T.node i + phiQ * T.netBudgetLo i
def RefTier.phiHiNegFn (T : RefTier) (phiQ Dlong i : ℕ) : ℕ :=
  (phiQ * 1386295) * T.sqrtUnitHi i + T.centerHi i +
    (phiQ * Dlong) * T.nzLogHi i + phiQ * T.log14Hi i
def RefTier.phiLoPosCap (T : RefTier) (phiQ penNum Dlong : ℕ) : ℕ :=
  T.u420RCap + (phiQ * (1386295 + penNum)) * T.sqrtUnitCap + (phiQ * Dlong) * T.nzLogCap
def RefTier.phiLoNegCap (T : RefTier) (phiQ : ℕ) : ℕ :=
  phiQ * T.netBudgetCap + T.centerCap
def RefTier.phiHiPosCap (T : RefTier) (phiQ : ℕ) : ℕ :=
  T.l420RCap + phiQ * T.netBudgetCap
def RefTier.phiHiNegCap (T : RefTier) (phiQ Dlong : ℕ) : ℕ :=
  (phiQ * 1386295) * T.sqrtUnitCap + T.centerCap +
    (phiQ * Dlong) * T.nzLogCap + phiQ * T.log14Cap
def RefTier.phiLoPosW (T : RefTier) (nCells phiQ penNum Dlong : ℕ) : ℕ :=
  let m := (1 <<< (T.nodeW * nCells)) - 1
  (T.u420RW &&& m) + (phiQ * (1386295 + penNum)) * (T.sqrtUnitHiW &&& m) +
    (phiQ * Dlong) * (T.nzLogLoW &&& m)
def RefTier.phiLoNegW (T : RefTier) (nCells phiQ : ℕ) : ℕ :=
  let m := (1 <<< (T.nodeW * nCells)) - 1
  phiQ * (T.netBudgetLoW &&& m) + (T.centerLoW &&& m)
def RefTier.phiHiPosW (T : RefTier) (nCells phiQ : ℕ) : ℕ :=
  let m := (1 <<< (T.nodeW * nCells)) - 1
  (T.l420RW &&& m) + phiQ * (T.netBudgetLoW &&& m)
def RefTier.phiHiNegW (T : RefTier) (nCells phiQ Dlong : ℕ) : ℕ :=
  let m := (1 <<< (T.nodeW * nCells)) - 1
  (phiQ * 1386295) * (T.sqrtUnitHiW &&& m) + (T.centerHiW &&& m) +
    (phiQ * Dlong) * (T.nzLogHiW &&& m) + phiQ * (T.log14HiW &&& m)
theorem packed_and_prefix {w n m : ℕ} (_hw : 0 < w) (hmn : m ≤ n)
    (f : ℕ → ℕ) (fit : Cyclo43.Words.Fits w n f) :
    Cyclo43.Words.packed w n f &&& ((1 <<< (w * m)) - 1) = Cyclo43.Words.packed w m f := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hfitm : Cyclo43.Words.Fits w m f := fun i hi => fit i (by omega)
  have hlt := Cyclo43.Words.packed_lt w m f hfitm
  unfold Cyclo43.Words.packed
  rw [Cyclo43.Words.split (2 ^ w) m d f, ← pow_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
theorem packed_shr_one_and {w n m : ℕ} (hw : 0 < w) (hmn : m + 1 ≤ n)
    (f : ℕ → ℕ) (fit : Cyclo43.Words.Fits w n f) :
    (Cyclo43.Words.packed w n f >>> w) &&& ((1 <<< (w * m)) - 1) =
      Cyclo43.Words.packed w m (fun i => f (i + 1)) := by
  have hshr : Cyclo43.Words.packed w n f >>> w =
      Cyclo43.Words.packed w (n - 1) (fun i => f (i + 1)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    have hn : n = k + 1 := by omega
    rw [hn, show k + 1 - 1 = k by omega]
    exact Cyclo43.MomentLaw.shr_one w k f (hn ▸ fit)
  rw [hshr]
  exact packed_and_prefix hw (by omega) (fun i => f (i + 1)) (fun i hi => fit (i + 1) (by omega))
private theorem cellBudgetLo_mul (R : ℕ+) (q l u : ℕ)
    (hphi : (q.totient : ℝ) ≠ 0) (hlog : Real.log (u : ℝ) ≠ 0) :
    420 * ((R : ℕ) : ℝ) * (q.totient : ℝ) * ((u : ℝ) / (q.totient : ℝ) - cellBudgetLo q l u) =
      420 * ((R : ℕ) : ℝ) * (u : ℝ) -
      (q.totient : ℝ) * (((R : ℕ) : ℝ) * (l : ℝ) / (8 * Real.log (u : ℝ)) -
        840 * ((R : ℕ) : ℝ) * (u : ℝ) ^ (1 / 3 : ℝ) * Real.log (u : ℝ)) +
      (q.totient : ℝ) * (Real.log 4 + (Task4791Analytic.resPenNum q : ℝ) / 1000000) *
        (420 * ((R : ℕ) : ℝ) * Real.sqrt (u : ℝ)) := by
  unfold cellBudgetLo
  field_simp [hphi, hlog]
  ring
private theorem cellBudgetHi_mul (R : ℕ+) (q l u : ℕ)
    (hphi : (q.totient : ℝ) ≠ 0) (hlog : Real.log (u : ℝ) ≠ 0) :
    420 * ((R : ℕ) : ℝ) * (q.totient : ℝ) * ((l : ℝ) / (q.totient : ℝ) + cellBudgetHi l u) =
      420 * ((R : ℕ) : ℝ) * (l : ℝ) +
      (q.totient : ℝ) * (((R : ℕ) : ℝ) * (l : ℝ) / (8 * Real.log (u : ℝ)) -
        840 * ((R : ℕ) : ℝ) * (u : ℝ) ^ (1 / 3 : ℝ) * Real.log (u : ℝ)) -
      (q.totient : ℝ) * Real.log 4 * (420 * ((R : ℕ) : ℝ) * Real.sqrt (u : ℝ)) := by
  unfold cellBudgetHi
  field_simp [hphi, hlog]
  ring
private theorem cell_penLo_bound {phi R sq pen sqrtU : ℝ}
    (hphi : 0 ≤ phi) (hR : 0 ≤ R) (hsq : 0 ≤ sq) (hpen : 0 ≤ pen)
    (hsqU : 420 * R * sq / 1000000 ≤ sqrtU) :
    phi * (Real.log 4 + pen / 1000000) * (420 * R * sq) ≤
      phi * (1386295 + pen) * sqrtU := by
  have h1 : Real.log 4 + pen / 1000000 ≤ (1386295 + pen) / 1000000 := by
    linarith only [log4_le_rat]
  have h2 : 0 ≤ 420 * R * sq := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have h4 : (1386295 + pen) / 1000000 * (420 * R * sq) =
      (1386295 + pen) * (420 * R * sq / 1000000) := by ring
  have h5 := mul_le_mul_of_nonneg_left hsqU (by linarith : (0 : ℝ) ≤ 1386295 + pen)
  have h6 : (Real.log 4 + pen / 1000000) * (420 * R * sq) ≤ (1386295 + pen) * sqrtU := by
    linarith only [h3, h4, h5]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left h6 hphi
private theorem cell_penHi_bound {phi R sq sqrtU : ℝ}
    (hphi : 0 ≤ phi) (hR : 0 ≤ R) (hsq : 0 ≤ sq)
    (hsqU : 420 * R * sq / 1000000 ≤ sqrtU) :
    phi * Real.log 4 * (420 * R * sq) ≤ phi * 1386295 * sqrtU := by
  have h2 : 0 ≤ 420 * R * sq := by positivity
  have h3 := mul_le_mul_of_nonneg_right log4_le_rat h2
  have h4 : ((1386295 : ℝ) / 1000000) * (420 * R * sq) =
      1386295 * (420 * R * sq / 1000000) := by ring
  have h5 := mul_le_mul_of_nonneg_left hsqU (by norm_num : (0 : ℝ) ≤ 1386295)
  have h6 : Real.log 4 * (420 * R * sq) ≤ 1386295 * sqrtU := by
    linarith only [h3, h4, h5]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left h6 hphi
private theorem cell_scale_short {R phi b s : ℝ} (hs : s = 420 * R * b) :
    420 * R * phi * b = phi * s := by
  rw [hs]; ring
private theorem cell_scale_rho {R phi rho r s : ℝ} (hr : phi * rho = r) :
    420 * R * phi * (rho * s) = 420 * R * r * s := by
  rw [show 420 * R * phi * (rho * s) = 420 * R * (phi * rho) * s by ring, hr]
private theorem cell_scale_nz {R phi c D lg nz : ℝ}
    (hphi : 0 ≤ phi) (hD : 0 ≤ D) (hnz : 420 * R * c * lg ≤ nz) :
    420 * R * phi * (c * (D * lg)) ≤ phi * D * nz := by
  have h1 : 420 * R * phi * (c * (D * lg)) = phi * D * (420 * R * c * lg) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left hnz (mul_nonneg hphi hD)
private theorem cell_scale_l14 {R phi lg l14 : ℝ}
    (hphi : 0 ≤ phi) (hl14 : 420 * R * (14 * lg) ≤ l14) :
    420 * R * phi * (14 * lg) ≤ phi * l14 := by
  have h1 : 420 * R * phi * (14 * lg) = phi * (420 * R * (14 * lg)) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left hl14 hphi
private theorem cell_lo_combine
    {u420 netN netR penTerm penBound cN cR nzTerm nzBound sVal sPsi phi : ℝ}
    (hphi : 0 ≤ phi)
    (hlo : u420 + penBound + nzBound - (phi * netN + cN) ≤ sVal)
    (hsharp : sVal + cR - nzTerm ≤ sPsi)
    (hnet : netN ≤ netR)
    (hpen : penTerm ≤ penBound)
    (hc : cN ≤ cR)
    (hnz : nzTerm ≤ nzBound) :
    u420 - phi * netR + penTerm ≤ sPsi := by
  have hnetM := mul_le_mul_of_nonneg_left hnet hphi
  linarith only [hlo, hsharp, hnetM, hpen, hc, hnz]
private theorem cell_hi_combine
    {l420 netN netR penTerm penBound cR cN nzTerm nzBound l14Term l14Bound sVal sPsi phi : ℝ}
    (hphi : 0 ≤ phi)
    (hhi : sVal ≤ l420 + phi * netN - (penBound + cN + nzBound + l14Bound))
    (hsharp : sPsi ≤ sVal + cR + nzTerm + l14Term)
    (hnet : netN ≤ netR)
    (hpen : penTerm ≤ penBound)
    (hc : cR ≤ cN)
    (hnz : nzTerm ≤ nzBound)
    (hl14 : l14Term ≤ l14Bound) :
    sPsi ≤ l420 + phi * netR - penTerm := by
  have hnetM := mul_le_mul_of_nonneg_left hnet hphi
  linarith only [hhi, hsharp, hnetM, hpen, hc, hnz, hl14]
private theorem int_sub_le_mul_cast {a b c : ℕ} {d : ℤ}
    (h : (a : ℤ) - (b : ℤ) ≤ (c : ℤ) * d) :
    (a : ℝ) - (b : ℝ) ≤ (c : ℝ) * (d : ℝ) := by
  have h1 : (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) ≤ (((c : ℤ) * d : ℤ) : ℝ) := Int.cast_le.mpr h
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using h1
private theorem int_mul_le_sub_cast {a : ℕ} {b : ℤ} {c d : ℕ}
    (h : (a : ℤ) * b ≤ (c : ℤ) - (d : ℤ)) :
    (a : ℝ) * (b : ℝ) ≤ (c : ℝ) - (d : ℝ) := by
  have h1 : (((a : ℤ) * b : ℤ) : ℝ) ≤ (((c : ℤ) - (d : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr h
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using h1
private theorem RefTier.cell_lo_of_shortInt (T : RefTier) {q a Dlong i : ℕ}
    (hq_pos : 0 < q) (hdiv : q ∣ Low43.LogShort.wheel43)
    (ha : a < q) (hcop : a.Coprime q)
    {E E0 : ℝ} (den : Low43.Density.ErrorBound q Low43.LogShort.wheel43 (rho43 q) E)
    (hE : 0 ≤ E) (ep : Low43.SharpLong.AtEndpoint q Low43.LogShort.wheel43 (rho43 q) T.B E0)
    (hE0 : 0 ≤ E0) (hD : 4 * E + 3 * E0 ≤ 3 * (Dlong : ℝ))
    (hi : i < T.cellCount)
    (hlo : (T.phiLoPosFn q.totient (Task4791Analytic.resPenNum q) Dlong i : ℤ) -
      (T.phiLoNegFn q.totient i : ℤ) ≤ (q.totient : ℤ) * shortLo420 q T.B T.bin a (T.J i)) :
    (T.node (i + 1) : ℝ) / (q.totient : ℝ) - cellBudgetLo q (T.node i) (T.node (i + 1)) ≤
      Low43.Mesh.psi q a (T.node i) := by
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
  have hR_pos : (0 : ℝ) < ((T.R : ℕ) : ℝ) := by exact_mod_cast T.R.2
  have hscale_pos : (0 : ℝ) < 420 * ((T.R : ℕ) : ℝ) * (q.totient : ℝ) := by positivity
  have hl2 : 2 ≤ T.node i := T.node_ge2 i hi.le
  have hu2 : 2 ≤ T.node (i + 1) := T.node_ge2 (i + 1) hi
  have hsharpLo := Low43.Mesh.sharp_bounds hq_pos hdiv ha hcop den T.hB_pos
    (by omega : 1 ≤ T.node i) hE ep hE0 hD
    (T.node_power i hi.le) (T.node_prod i hi.le) (T.node_cap i hi.le)
    T.hbin (T.node_log_lo i hi.le) (T.node_log_hi i hi.le)
  have hjLo : 7 ≤ T.J i + 1 := by unfold RefTier.J; have := T.hJ0; omega
  have hSLo := shortLo420_eq T.R q T.B T.bin a hjLo
  have hrho_cancel : (q.totient : ℝ) * rho43 q = (rho43Num : ℝ) / (rho43Den : ℝ) := by
    unfold rho43; field_simp [hphi_pos.ne']
  have hlog_ne : Real.log (T.node (i + 1) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < T.node (i + 1)))).ne'
  have hloR := int_sub_le_mul_cast hlo
  unfold RefTier.phiLoPosFn RefTier.phiLoNegFn RefTier.J at hloR
  push_cast at hloR
  have hshortEq := cell_scale_short (phi := (q.totient : ℝ)) (by simpa only [RefTier.J] using hSLo)
  have hsharpMul := mul_le_mul_of_nonneg_left hsharpLo.1 hscale_pos.le
  rw [mul_sub, mul_add, hshortEq, cell_scale_rho hrho_cancel] at hsharpMul
  have hmul := cell_lo_combine hphi_pos.le hloR hsharpMul (T.netBudgetLo_spec i hi)
    (cell_penLo_bound hphi_pos.le hR_pos.le (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      (T.sqrtUnitHi_spec i hi))
    (T.centerLo_spec i hi)
    (cell_scale_nz hphi_pos.le (Nat.cast_nonneg Dlong) (T.nzLogLo_spec i hi))
  rw [← cellBudgetLo_mul T.R q (T.node i) (T.node (i + 1)) hphi_pos.ne' hlog_ne] at hmul
  exact le_of_mul_le_mul_left hmul hscale_pos
private theorem RefTier.cell_hi_of_shortInt (T : RefTier) {q a Dlong i : ℕ}
    (hq_pos : 0 < q) (hdiv : q ∣ Low43.LogShort.wheel43)
    (ha : a < q) (hcop : a.Coprime q)
    {E E0 : ℝ} (den : Low43.Density.ErrorBound q Low43.LogShort.wheel43 (rho43 q) E)
    (hE : 0 ≤ E) (ep : Low43.SharpLong.AtEndpoint q Low43.LogShort.wheel43 (rho43 q) T.B E0)
    (hE0 : 0 ≤ E0) (hD : 4 * E + 3 * E0 ≤ 3 * (Dlong : ℝ))
    (hi : i < T.cellCount)
    (hhi : (q.totient : ℤ) * shortHi420 q T.B T.bin a (T.J (i + 1)) ≤
      (T.phiHiPosFn q.totient i : ℤ) - (T.phiHiNegFn q.totient Dlong i : ℤ)) :
    Low43.Mesh.psi q a (T.node (i + 1)) ≤
      (T.node i : ℝ) / (q.totient : ℝ) + cellBudgetHi (T.node i) (T.node (i + 1)) := by
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
  have hR_pos : (0 : ℝ) < ((T.R : ℕ) : ℝ) := by exact_mod_cast T.R.2
  have hscale_pos : (0 : ℝ) < 420 * ((T.R : ℕ) : ℝ) * (q.totient : ℝ) := by positivity
  have hu2 : 2 ≤ T.node (i + 1) := T.node_ge2 (i + 1) hi
  have hsharpHi := Low43.Mesh.sharp_bounds hq_pos hdiv ha hcop den T.hB_pos
    (by omega : 1 ≤ T.node (i + 1)) hE ep hE0 hD
    (T.node_power (i + 1) hi) (T.node_prod (i + 1) hi) (T.node_cap (i + 1) hi)
    T.hbin (T.node_log_lo (i + 1) hi) (T.node_log_hi (i + 1) hi)
  have hjHi : 7 ≤ T.J (i + 1) + 1 := by unfold RefTier.J; have := T.hJ0; omega
  have hSHi := shortHi420_eq T.R q T.B T.bin a hjHi
  have hrho_cancel : (q.totient : ℝ) * rho43 q = (rho43Num : ℝ) / (rho43Den : ℝ) := by
    unfold rho43; field_simp [hphi_pos.ne']
  have hlog_ne : Real.log (T.node (i + 1) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < T.node (i + 1)))).ne'
  have hhiR := int_mul_le_sub_cast hhi
  unfold RefTier.phiHiPosFn RefTier.phiHiNegFn RefTier.J at hhiR
  push_cast at hhiR
  have hshortEq := cell_scale_short (phi := (q.totient : ℝ)) (by simpa only [RefTier.J] using hSHi)
  have hsharpMul := mul_le_mul_of_nonneg_left hsharpHi.2 hscale_pos.le
  rw [mul_add, mul_add, mul_add, hshortEq, cell_scale_rho hrho_cancel] at hsharpMul
  have hmul := cell_hi_combine hphi_pos.le hhiR hsharpMul (T.netBudgetLo_spec i hi)
    (cell_penHi_bound hphi_pos.le hR_pos.le (Real.sqrt_nonneg _) (T.sqrtUnitHi_spec i hi))
    (T.centerHi_spec i hi)
    (cell_scale_nz hphi_pos.le (Nat.cast_nonneg Dlong) (T.nzLogHi_spec i hi))
    (cell_scale_l14 hphi_pos.le (T.log14Hi_spec i hi))
  rw [← cellBudgetHi_mul T.R q (T.node i) (T.node (i + 1)) hphi_pos.ne' hlog_ne] at hmul
  exact le_of_mul_le_mul_left hmul hscale_pos
theorem RefTier.cell_of_shortInt (T : RefTier) {q a Dlong i : ℕ}
    (hq_pos : 0 < q) (hdiv : q ∣ Low43.LogShort.wheel43)
    (ha : a < q) (hcop : a.Coprime q)
    {E E0 : ℝ} (den : Low43.Density.ErrorBound q Low43.LogShort.wheel43 (rho43 q) E)
    (hE : 0 ≤ E) (ep : Low43.SharpLong.AtEndpoint q Low43.LogShort.wheel43 (rho43 q) T.B E0)
    (hE0 : 0 ≤ E0) (hD : 4 * E + 3 * E0 ≤ 3 * (Dlong : ℝ))
    (hi : i < T.cellCount)
    (hlo : (T.phiLoPosFn q.totient (Task4791Analytic.resPenNum q) Dlong i : ℤ) -
      (T.phiLoNegFn q.totient i : ℤ) ≤ (q.totient : ℤ) * shortLo420 q T.B T.bin a (T.J i))
    (hhi : (q.totient : ℤ) * shortHi420 q T.B T.bin a (T.J (i + 1)) ≤
      (T.phiHiPosFn q.totient i : ℤ) - (T.phiHiNegFn q.totient Dlong i : ℤ)) :
    CellBoundTheta T.node q a i :=
  ⟨T.node_ge2 i hi.le,
    T.cell_lo_of_shortInt hq_pos hdiv ha hcop den hE ep hE0 hD hi hlo,
    T.cell_hi_of_shortInt hq_pos hdiv ha hcop den hE ep hE0 hD hi hhi⟩
open Cyclo43.Words Cyclo43.MomentLaw
theorem sqrtEdge_hi {R : ℕ+} {x h k s : ℕ}
    (hlog : Real.log (x : ℝ) < ((2 * h + k : ℕ) : ℝ) / ((R : ℕ) : ℝ))
    (hs : Real.exp (((h + (k + 1) / 2 : ℕ) : ℝ) / ((R : ℕ) : ℝ)) ≤ (s : ℝ)) :
    Real.sqrt (x : ℝ) ≤ (s : ℝ) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0)
    have hR_pos : (0 : ℝ) < ((R : ℕ) : ℝ) := Nat.cast_pos.mpr R.2
    have hle_num : (2 * h + k : ℕ) ≤ 2 * (h + (k + 1) / 2) := by omega
    have hle_exp : ((2 * h + k : ℕ) : ℝ) / ((R : ℕ) : ℝ) ≤
        2 * (((h + (k + 1) / 2 : ℕ) : ℝ) / ((R : ℕ) : ℝ)) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hR_pos.le
      exact_mod_cast hle_num
    have hx_le : (x : ℝ) ≤ (s : ℝ) ^ 2 := by
      calc (x : ℝ) = Real.exp (Real.log (x : ℝ)) := (Real.exp_log hx_pos).symm
        _ ≤ Real.exp (((2 * h + k : ℕ) : ℝ) / ((R : ℕ) : ℝ)) := (Real.exp_lt_exp.mpr hlog).le
        _ ≤ Real.exp (2 * (((h + (k + 1) / 2 : ℕ) : ℝ) / ((R : ℕ) : ℝ))) :=
            Real.exp_le_exp.mpr hle_exp
        _ = (Real.exp (((h + (k + 1) / 2 : ℕ) : ℝ) / ((R : ℕ) : ℝ))) ^ 2 := by
            rw [sq, ← Real.exp_add, two_mul]
        _ ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hs 2
    exact (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg s, hx_le⟩
def sparseWord (w : ℕ) (events : List (ℕ × ℕ)) : ℕ :=
  events.foldl (fun acc e => acc + (e.2 <<< (w * e.1))) 0
def sparseImpulse (events : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  ((events.filter (fun e => decide (e.1 = i))).map Prod.snd).sum
def sparseStep (events : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  ((events.filter (fun e => decide (e.1 ≤ i))).map Prod.snd).sum
private theorem sparseWord_foldl_eq (w n : ℕ) :
    ∀ (events : List (ℕ × ℕ)) (g : ℕ → ℕ),
      (∀ e ∈ events, e.1 < n) →
      events.foldl (fun acc e => acc + (e.2 <<< (w * e.1))) (packed w n g) =
        packed w n (fun i => g i + sparseImpulse events i)
  | [], g, _ => by simp [sparseImpulse]
  | e :: rest, g, hidx => by
    have he : e.1 < n := hidx e List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1 < n := fun x hx => hidx x (List.mem_cons_of_mem _ hx)
    have hstep : packed w n g + (e.2 <<< (w * e.1)) =
        packed w n (fun i => g i + if e.1 = i then e.2 else 0) := by
      have hsingle : e.2 <<< (w * e.1) = packed w n (fun i => if e.1 = i then e.2 else 0) := by
        rw [Nat.shiftLeft_eq, pow_mul]
        unfold packed word
        rw [Finset.sum_eq_single e.1]
        · simp
        · intro i _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (mem_range.mpr he) h
      rw [hsingle, pack_add]
    rw [List.foldl_cons, hstep, sparseWord_foldl_eq w n rest _ hrest]
    refine pack_congr _ _ fun i _ => ?_
    unfold sparseImpulse
    rw [List.filter_cons]
    by_cases h : e.1 = i
    · simp only [h, decide_true, List.map_cons, List.sum_cons, ite_true]; omega
    · simp [h]
theorem sparseWord_eq (w n : ℕ) (events : List (ℕ × ℕ)) (hidx : ∀ e ∈ events, e.1 < n) :
    sparseWord w events = packed w n (sparseImpulse events) := by
  have h := sparseWord_foldl_eq w n events (fun _ => 0) hidx
  have h0 : packed w n (fun _ => 0) = 0 := by simp [packed, word]
  rw [h0] at h
  simpa only [sparseWord, Nat.zero_add] using h
private theorem sparseImpulse_total (n : ℕ) :
    ∀ (events : List (ℕ × ℕ)), (∀ e ∈ events, e.1 < n) →
      total (sparseImpulse events) n = (events.map Prod.snd).sum
  | [], _ => by simp [total, sparseImpulse]
  | e :: rest, hidx => by
    have he : e.1 < n := hidx e List.mem_cons_self
    have hrest := sparseImpulse_total n rest (fun x hx => hidx x (List.mem_cons_of_mem _ hx))
    unfold total
    have hpt : ∀ i ∈ range n, sparseImpulse (e :: rest) i =
        (if e.1 = i then e.2 else 0) + sparseImpulse rest i := fun i _ => by
      unfold sparseImpulse
      rw [List.filter_cons]
      by_cases h : e.1 = i <;> simp [h]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    change (∑ x ∈ range n, if e.1 = x then e.2 else 0) + total (sparseImpulse rest) n = _
    rw [hrest, Finset.sum_eq_single e.1]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_range.mpr he) h
private theorem sparseImpulse_cumulative (i : ℕ) :
    ∀ (events : List (ℕ × ℕ)), cumulative (sparseImpulse events) i = sparseStep events i
  | [] => by simp [cumulative, total, sparseImpulse, sparseStep]
  | e :: rest => by
    have hrest := sparseImpulse_cumulative i rest
    unfold cumulative total
    have hpt : ∀ j ∈ range (i + 1), sparseImpulse (e :: rest) j =
        (if e.1 = j then e.2 else 0) + sparseImpulse rest j := fun j _ => by
      unfold sparseImpulse
      rw [List.filter_cons]
      by_cases h : e.1 = j <;> simp [h]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    change (∑ j ∈ range (i + 1), if e.1 = j then e.2 else 0) + cumulative (sparseImpulse rest) i = _
    rw [hrest]
    unfold sparseStep
    rw [List.filter_cons]
    by_cases hle : e.1 ≤ i
    · have hmem : e.1 ∈ range (i + 1) := mem_range.mpr (by omega)
      rw [Finset.sum_eq_single e.1]
      · simp [hle]
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hmem h
    · have hz : ∑ j ∈ range (i + 1), (if e.1 = j then e.2 else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hj' := mem_range.mp hj
          simp [show e.1 ≠ j by omega]
      simp [hz, hle]
theorem sparsePrefix_eq {w n : ℕ} (hw : 0 < w) (events : List (ℕ × ℕ))
    (hidx : ∀ e ∈ events, e.1 < n) (htot : (events.map Prod.snd).sum < 2 ^ w - 1) :
    prefixW w n (sparseWord w events) = packed w n (sparseStep events) := by
  rw [sparseWord_eq w n events hidx,
    prefix_eq hw (sparseImpulse events) n (by rwa [sparseImpulse_total n events hidx])]
  exact pack_congr _ _ fun i _ => sparseImpulse_cumulative i events
theorem packed_slice_range {w N off len : ℕ} (hw : 0 < w) (hbd : off + len ≤ N)
    (f : ℕ → ℕ) (fit : Fits w N f) :
    ((packed w N f >>> (w * off)) &&& ((1 <<< (w * len)) - 1)) =
      packed w len (fun j => f (off + j)) := by
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le hbd
  have h1 : off + len + rem = off + (len + rem) := by omega
  have hfit_lo : Fits w off f := fun i hi => fit i (by omega)
  have hfit_hi : Fits w (len + rem) (fun j => f (off + j)) := fun j hj => fit (off + j) (by omega)
  have hlt := packed_lt w off f hfit_lo
  have hshr : packed w (off + len + rem) f >>> (w * off) =
      packed w (len + rem) (fun j => f (off + j)) := by
    rw [h1, Nat.shiftRight_eq_div_pow]
    unfold packed
    rw [Cyclo43.Words.split (2 ^ w) off (len + rem) f, ← pow_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [hshr]
  exact packed_and_prefix hw (Nat.le_add_right len rem) _ hfit_hi
private theorem residue_word4 {w : ℕ} (hw : 0 < w) (L r x : ℕ) (hr : r < 4) :
    ((x >>> (w * r)) &&& mask (4 * w) L w) = packed (4 * w) L (fun m => lane w (4 * m + r) x) := by
  have h4w : 0 < 4 * w := by omega
  have hpow : 2 ^ w ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by decide) (by omega)
  have ml : ∀ i < L, 2 ^ w - 1 < 2 ^ (4 * w) := fun _ _ => by have := Nat.two_pow_pos w; omega
  apply extWord h4w
  · exact Nat.lt_of_le_of_lt Nat.and_le_right
      (by rw [mask_eq _ _ _ h4w]; exact word_bound _ _ _ (Nat.two_pow_pos _) ml)
  · exact fun i _ => (Nat.mod_lt _ (Nat.two_pow_pos w)).trans_le hpow
  · intro i hi
    rw [lane_shift_mask (k := w) (s := w * r) (by
        have := Nat.mul_le_mul_left w (show r + 1 ≤ 4 by omega); rw [Nat.mul_succ] at this; omega)
      (by rw [mask_eq _ _ _ h4w]; exact lane_word (4 * w) L _ ml hi)]
    exact lane_sub w 4 i r x hr
private theorem regroup4 (F : ℕ → ℕ) (L : ℕ) :
    ∑ t ∈ range (4 * L), F t =
      ∑ m ∈ range L, (F (4 * m) + F (4 * m + 1) + F (4 * m + 2) + F (4 * m + 3)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 4 * (L + 1) = 4 * L + 4 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ (n := L)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero]
def lowSums4 (w L cut x : ℕ) : ℕ × ℕ :=
  let xl := x % (1 <<< (w * cut))
  let u := (1 <<< (4 * w)) - 1
  let m := mask (4 * w) L w
  let a0 := ((xl >>> (w * 0)) &&& m) % (u * u)
  let a1 := ((xl >>> (w * 1)) &&& m) % (u * u)
  let a2 := ((xl >>> (w * 2)) &&& m) % (u * u)
  let a3 := ((xl >>> (w * 3)) &&& m) % (u * u)
  (a0 % u + a1 % u + a2 % u + a3 % u,
   4 * (a0 / u + a1 / u + a2 / u + a3 / u) + a1 % u + 2 * (a2 % u) + 3 * (a3 % u))
theorem lowSums4_eq {w : ℕ} (hw : 17 ≤ w) (L cut x : ℕ) (hc : cut ≤ 4 * L) (hL : L ≤ 2 ^ 24) :
    lowSums4 w L cut x = (∑ t ∈ range cut, lane w t x, ∑ t ∈ range cut, t * lane w t x) := by
  have wp : 0 < w := by omega
  have u_eq : (1 <<< (4 * w)) - 1 = 2 ^ (4 * w) - 1 := by rw [Nat.one_shiftLeft]
  have h24 : (2 : ℕ) ^ 24 * 2 ^ 24 = 2 ^ 48 := by rw [← pow_add]
  have h48 : 2 ^ 48 * 2 ^ w + 2 ^ 24 * 2 ^ w + 1 < 2 ^ (4 * w) := by
    have h1 : 2 ^ 48 * 2 ^ w = 2 ^ (48 + w) := (pow_add 2 48 w).symm
    have h2 : 2 ^ 24 * 2 ^ w ≤ 2 ^ 48 * 2 ^ w := Nat.mul_le_mul_right _ (by decide)
    have h3 : 2 ^ (50 + w) ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (50 + w) = 4 * 2 ^ (48 + w) := by
      rw [show 50 + w = 2 + (48 + w) by omega, pow_add]; norm_num
    have hpos : 0 < 2 ^ (48 + w) := Nat.two_pow_pos _
    omega
  have hxl : ∀ t, lane w t (x % (1 <<< (w * cut))) = if t < cut then lane w t x else 0 := by
    intro t
    rw [low_lanes w cut x wp,
      lane_packed w cut (fun t => lane w t x) (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))]
  have hb : ∀ t, lane w t (x % (1 <<< (w * cut))) < 2 ^ w := fun t => Nat.mod_lt _ (Nat.two_pow_pos _)
  have q1 : L * 2 ^ w ≤ 2 ^ 24 * 2 ^ w := Nat.mul_le_mul_right _ hL
  have q2 : L * (L * 2 ^ w) ≤ 2 ^ 48 * 2 ^ w := by
    rw [← Nat.mul_assoc, ← h24]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hL hL)
  have lt0 (r : ℕ) : total (fun m => lane w (4 * m + r) (x % (1 <<< (w * cut)))) L < 2 ^ (4 * w) - 1 := by
    have t0 := total_cap (n := L) (f := fun m => lane w (4 * m + r) (x % (1 <<< (w * cut))))
      fun m _ => (hb _).le
    omega
  have key (r : ℕ) (hr : r < 4) :
      (((x % (1 <<< (w * cut))) >>> (w * r)) &&& mask (4 * w) L w) %
        ((2 ^ (4 * w) - 1) * (2 ^ (4 * w) - 1)) =
        total (fun m => lane w (4 * m + r) (x % (1 <<< (w * cut)))) L +
          (2 ^ (4 * w) - 1) * total (fun m => m * lane w (4 * m + r) (x % (1 <<< (w * cut)))) L := by
    rw [residue_word4 wp L r _ hr]
    apply mod_square
    have t0 := lt0 r
    have t1 := total_cap (n := L) (f := fun m => m * lane w (4 * m + r) (x % (1 <<< (w * cut))))
      (L := L * 2 ^ w) fun m hm => Nat.mul_le_mul hm.le (hb _).le
    have h1 : total (fun m => m * lane w (4 * m + r) (x % (1 <<< (w * cut)))) L + 1 ≤ 2 ^ (4 * w) - 1 := by
      have := t1.trans q2; omega
    have hu_pos : 0 < 2 ^ (4 * w) - 1 := by have := Nat.two_pow_pos (4 * w); omega
    have hmul : (2 ^ (4 * w) - 1) * (total (fun m => m * lane w (4 * m + r) (x % (1 <<< (w * cut)))) L + 1) ≤
        (2 ^ (4 * w) - 1) * (2 ^ (4 * w) - 1) := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have splitU (S0 S1 : ℕ) (hs : S0 < 2 ^ (4 * w) - 1) :
      (S0 + (2 ^ (4 * w) - 1) * S1) % (2 ^ (4 * w) - 1) = S0 ∧
      (S0 + (2 ^ (4 * w) - 1) * S1) / (2 ^ (4 * w) - 1) = S1 := by
    have pos : 0 < 2 ^ (4 * w) - 1 := by
      have : 2 ≤ 2 ^ (4 * w) := Nat.le_self_pow (by omega) 2; omega
    exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs],
      by rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hs, Nat.zero_add]⟩
  simp only [lowSums4]
  rw [u_eq, key 0 (by decide), key 1 (by decide), key 2 (by decide), key 3 (by decide)]
  obtain ⟨m0, d0⟩ := splitU _ _ (lt0 0)
  obtain ⟨m1, d1⟩ := splitU _ _ (lt0 1)
  obtain ⟨m2, d2⟩ := splitU _ _ (lt0 2)
  obtain ⟨m3, d3⟩ := splitU _ _ (lt0 3)
  rw [m0, d0, m1, d1, m2, d2, m3, d3]
  have full : ∀ G : ℕ → ℕ, ∑ t ∈ range cut, G t * lane w t x =
      ∑ t ∈ range (4 * L), G t * lane w t (x % (1 <<< (w * cut))) := by
    intro G
    rw [← sum_cut (fun t => G t * lane w t x) hc]
    exact sum_congr rfl fun t _ => by rw [hxl]; split <;> simp
  have f1 := full (fun _ => 1)
  have f2 := full (fun t => t)
  simp only [one_mul] at f1
  rw [f1, f2, regroup4, regroup4]
  refine Prod.ext ?_ ?_
  · simp only [total, ← Finset.sum_add_distrib, Nat.add_zero]
  · simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.add_zero]
    exact sum_congr rfl fun m _ => by ring
def lowOf4 (w L base cut e x : ℕ) : ℕ :=
  let l := lowSums4 w L cut x
  (base + e) * l.1 + l.2
theorem lowOf4_eq {w : ℕ} (hw : 17 ≤ w) (L base cut e x : ℕ) (hc : cut ≤ 4 * L) (hL : L ≤ 2 ^ 24) :
    lowOf4 w L base cut e x = ∑ t ∈ range cut, (base + e + t) * lane w t x := by
  unfold lowOf4
  dsimp only
  rw [lowSums4_eq hw L cut x hc hL, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => by ring
def streamLen (w m cut a x : ℕ) : ℕ :=
  ((x >>> (w * cut)) <<< (w * a)) % (1 <<< (w * m))
theorem streamLen_eq {w : ℕ} (hw : 0 < w) (m cut a x : ℕ) :
    streamLen w m cut a x = packed w m (zl w cut a x) := by
  rw [streamLen, low_lanes w _ _ hw]
  exact pack_congr _ _ fun p _ => by rw [lane_shl _ _ _ _ hw, zl]; split <;> simp [lane_shr]
theorem zl_eq_Fx (w base Q x p : ℕ) :
    zl w (Q - base) (base - Q) x p = Fx w base x (Q + p) := by
  unfold zl Fx
  by_cases h : base ≤ Q + p
  · rw [ite_eq_left (by omega), ite_eq_left h]
    congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right h]
theorem stream_moment_split (w Q base e x stride i : ℕ) :
    (∑ t ∈ range (Q - base), (base + e + t) * lane w t x) +
      (∑ p ∈ range (stride * i), (Q + e + p) * zl w (Q - base) (base - Q) x p) =
    ∑ b ∈ range (Q + stride * i), (b + e) * Fx w base x b := by
  rw [Finset.sum_range_add]
  congr 1
  · by_cases hb : base ≤ Q
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hb
      rw [hc, Finset.sum_range_add, show base + c - base = c by omega]
      have z : ∑ b ∈ range base, (b + e) * Fx w base x b = 0 :=
        Finset.sum_eq_zero fun b hb' => by simp [Fx, show ¬ base ≤ b by simp at hb'; omega]
      rw [z, Nat.zero_add]
      exact sum_congr rfl fun t _ => by
        simp only [Fx, show base ≤ base + t by omega, ite_true, show base + t - base = t by omega]; ring
    · rw [show Q - base = 0 by omega, Finset.range_zero, Finset.sum_empty]
      exact (Finset.sum_eq_zero fun b hb' => by simp [Fx, show ¬ base ≤ b by simp at hb'; omega]).symm
  · refine sum_congr rfl fun p _ => ?_
    rw [zl_eq_Fx]; ring
def pipe1 (w nodeW D cellCount Q base e x : ℕ) : ℕ × ℕ :=
  let z := streamLen w cellCount (Q - base) (base - Q) x
  let cw := expand D w nodeW z
  ((Q + e) * cw, cw)
def pipe2 (w nodeW D cellCount Q base e x : ℕ) : ℕ × ℕ :=
  let z := streamLen w (2 * cellCount) (Q - base) (base - Q) x
  let ev := evens w cellCount z
  let od := odds w cellCount z
  let cw := expand D (2 * w) nodeW (ev + od)
  let dw := expand D (2 * w) nodeW od
  ((Q + e) * cw + dw, cw)
def cnt2 (g : ℕ → ℕ) (b : ℕ) : ℕ := g (2 * b) + g (2 * b + 1)
def delta2 (g : ℕ → ℕ) (b : ℕ) : ℕ := g (2 * b + 1)
theorem pipe1_eq {w nodeW D cellCount : ℕ} (hw : 0 < w) (hwn : w ≤ nodeW) (hD : cellCount ≤ 2 ^ D)
    (Q base e x : ℕ) :
    pipe1 w nodeW D cellCount Q base e x =
      (packed nodeW cellCount (fun b => (Q + e) * zl w (Q - base) (base - Q) x b),
       packed nodeW cellCount (zl w (Q - base) (base - Q) x)) := by
  unfold pipe1
  dsimp only
  rw [streamLen_eq hw, expand_n (by omega) hwn hD _ (fun b _ => zl_lt w _ _ x b), scale_pack]
theorem pipe2_eq {w nodeW D cellCount : ℕ} (hw : 2 ≤ w) (hwn : 2 * w ≤ nodeW) (hD : cellCount ≤ 2 ^ D)
    (Q base e x : ℕ) :
    pipe2 w nodeW D cellCount Q base e x =
      (packed nodeW cellCount (fun b =>
          (Q + e) * cnt2 (zl w (Q - base) (base - Q) x) b + delta2 (zl w (Q - base) (base - Q) x) b),
       packed nodeW cellCount (cnt2 (zl w (Q - base) (base - Q) x))) := by
  have wp : 0 < w := by omega
  have h2w : 2 * 2 ^ w ≤ 2 ^ (2 * w) := by
    rw [show 2 * 2 ^ w = 2 ^ (w + 1) by rw [pow_succ']]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let g := zl w (Q - base) (base - Q) x
  have hfg : Fits w (2 * cellCount) g := fun p _ => zl_lt w _ _ x p
  have hev : evens w cellCount (packed w (2 * cellCount) g) =
      packed (2 * w) cellCount (fun b => g (2 * b)) := evens_eq wp g hfg
  have hod : odds w cellCount (packed w (2 * cellCount) g) =
      packed (2 * w) cellCount (fun b => g (2 * b + 1)) := odds_eq wp g hfg
  have fsum : Fits (2 * w) cellCount (cnt2 g) := fun b _ => by
    have a := zl_lt w (Q - base) (base - Q) x (2 * b)
    have c := zl_lt w (Q - base) (base - Q) x (2 * b + 1)
    unfold cnt2 g; omega
  have fod : Fits (2 * w) cellCount (delta2 g) := fun b _ =>
    (zl_lt w (Q - base) (base - Q) x (2 * b + 1)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  unfold pipe2
  dsimp only
  rw [streamLen_eq wp, hev, hod, pack_add]
  change ((Q + e) * expand D (2 * w) nodeW (packed (2 * w) cellCount (cnt2 g)) +
      expand D (2 * w) nodeW (packed (2 * w) cellCount (delta2 g)),
    expand D (2 * w) nodeW (packed (2 * w) cellCount (cnt2 g))) = _
  rw [expand_n (by omega) hwn hD _ fsum, expand_n (by omega) hwn hD _ fod, scale_pack, pack_add]
theorem block_moment1 (W : ℕ) (g : ℕ → ℕ) (i : ℕ) :
    ∑ p ∈ range (1 * i), (W + p) * g p = total (fun b => W * g b + 1 * (b * g b)) i := by
  rw [Nat.one_mul]
  unfold total
  refine sum_congr rfl fun b _ => by ring
theorem block_moment2 (W : ℕ) (g : ℕ → ℕ) (i : ℕ) :
    ∑ p ∈ range (2 * i), (W + p) * g p =
      total (fun b => (W * cnt2 g b + delta2 g b) + 2 * (b * cnt2 g b)) i := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, Finset.sum_range_add, ih]
    simp only [total, Finset.sum_range_succ, Finset.sum_range_zero, cnt2, delta2]
    ring
def combineS (stride nodeW cellCount D low Y C : ℕ) : ℕ :=
  low * ones nodeW (cellCount + 1) +
    (prefixW nodeW cellCount (Y + stride * fast D nodeW C) <<< nodeW)
theorem shl_one_packed (w n : ℕ) (h : ℕ → ℕ) :
    packed w n h <<< w = packed w (n + 1) (fun i => if i = 0 then 0 else h (i - 1)) := by
  rw [Nat.shiftLeft_eq]
  have sp := Cyclo43.Words.split (2 ^ w) 1 n (fun i => if i = 0 then 0 else h (i - 1))
  rw [Nat.add_comm 1 n] at sp
  change word (2 ^ w) n h * 2 ^ w = word (2 ^ w) (n + 1) _
  rw [sp]
  have h0 : word (2 ^ w) 1 (fun i => if i = 0 then 0 else h (i - 1)) = 0 := by
    simp [word]
  rw [h0, Nat.zero_add, pow_one, Nat.mul_comm (2 ^ w)]
  congr 1
  exact sum_congr rfl fun j _ => by simp
theorem combineS_eq {stride nodeW cellCount D : ℕ} (hnw : 0 < nodeW) (hD : cellCount ≤ 2 ^ D)
    (low : ℕ) (yv cv : ℕ → ℕ) (fc : Fits nodeW cellCount cv)
    (small : total (fun b => yv b + stride * (b * cv b)) cellCount < 2 ^ nodeW - 1) :
    combineS stride nodeW cellCount D low (packed nodeW cellCount yv) (packed nodeW cellCount cv) =
      packed nodeW (cellCount + 1) (fun i => low + total (fun b => yv b + stride * (b * cv b)) i) := by
  unfold combineS
  rw [fast_ok hnw hD cv fc, scale_pack, pack_add, prefix_eq hnw _ _ small, shl_one_packed,
    Nat.mul_comm low, constant_eq _ _ _ hnw, pack_add]
  refine pack_congr _ _ fun i _ => ?_
  cases i with
  | zero => simp [total]
  | succ j => simp [cumulative]
def comb4S (stride nodeW cellCount D low a1 a2 a3 a4 : ℕ) (p1 p2 p3 p4 : ℕ × ℕ) : ℕ :=
  combineS stride nodeW cellCount D low
    (a1 * p1.1 + a2 * p2.1 + a3 * p3.1 + a4 * p4.1)
    (a1 * p1.2 + a2 * p2.2 + a3 * p3.2 + a4 * p4.2)
def comb3S (stride nodeW cellCount D low a1 a2 a3 : ℕ) (p1 p2 p3 : ℕ × ℕ) : ℕ :=
  combineS stride nodeW cellCount D low
    (a1 * p1.1 + a2 * p2.1 + a3 * p3.1)
    (a1 * p1.2 + a2 * p2.2 + a3 * p3.2)
theorem comb4S_eq {stride nodeW cellCount D : ℕ} (hnw : 0 < nodeW) (hD : cellCount ≤ 2 ^ D)
    (low a1 a2 a3 a4 : ℕ) (y1 y2 y3 y4 c1 c2 c3 c4 : ℕ → ℕ)
    (fc : Fits nodeW cellCount (fun b => a1 * c1 b + a2 * c2 b + a3 * c3 b + a4 * c4 b))
    (small : total (fun b =>
      (a1 * y1 b + a2 * y2 b + a3 * y3 b + a4 * y4 b) +
        stride * (b * (a1 * c1 b + a2 * c2 b + a3 * c3 b + a4 * c4 b))) cellCount < 2 ^ nodeW - 1) :
    comb4S stride nodeW cellCount D low a1 a2 a3 a4
      (packed nodeW cellCount y1, packed nodeW cellCount c1)
      (packed nodeW cellCount y2, packed nodeW cellCount c2)
      (packed nodeW cellCount y3, packed nodeW cellCount c3)
      (packed nodeW cellCount y4, packed nodeW cellCount c4) =
    packed nodeW (cellCount + 1) (fun i => low +
      (a1 * total (fun b => y1 b + stride * (b * c1 b)) i +
       a2 * total (fun b => y2 b + stride * (b * c2 b)) i +
       a3 * total (fun b => y3 b + stride * (b * c3 b)) i +
       a4 * total (fun b => y4 b + stride * (b * c4 b)) i)) := by
  unfold comb4S
  simp only [scale_pack, pack_add]
  rw [combineS_eq hnw hD low _ _ fc small]
  refine pack_congr _ _ fun i _ => ?_
  simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact sum_congr rfl fun b _ => by ring
theorem comb3S_eq {stride nodeW cellCount D : ℕ} (hnw : 0 < nodeW) (hD : cellCount ≤ 2 ^ D)
    (low a1 a2 a3 : ℕ) (y1 y2 y3 c1 c2 c3 : ℕ → ℕ)
    (fc : Fits nodeW cellCount (fun b => a1 * c1 b + a2 * c2 b + a3 * c3 b))
    (small : total (fun b =>
      (a1 * y1 b + a2 * y2 b + a3 * y3 b) +
        stride * (b * (a1 * c1 b + a2 * c2 b + a3 * c3 b))) cellCount < 2 ^ nodeW - 1) :
    comb3S stride nodeW cellCount D low a1 a2 a3
      (packed nodeW cellCount y1, packed nodeW cellCount c1)
      (packed nodeW cellCount y2, packed nodeW cellCount c2)
      (packed nodeW cellCount y3, packed nodeW cellCount c3) =
    packed nodeW (cellCount + 1) (fun i => low +
      (a1 * total (fun b => y1 b + stride * (b * c1 b)) i +
       a2 * total (fun b => y2 b + stride * (b * c2 b)) i +
       a3 * total (fun b => y3 b + stride * (b * c3 b)) i)) := by
  unfold comb3S
  simp only [scale_pack, pack_add]
  rw [combineS_eq hnw hD low _ _ fc small]
  refine pack_congr _ _ fun i _ => ?_
  simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact sum_congr rfl fun b _ => by ring
theorem count_zero_of_lt_mul_o {R : ℕ+} {q B o : ℕ} {bin : ℕ → ℕ}
    (_good : Low43.BinTransfer.binGood R B bin)
    (ho : ∀ m, 47 ≤ m → m ≤ B → o ≤ bin m) (k c b : ℕ) (hb : b < k * o) :
    Low43.BinTransfer.count q B bin k c b = 0 := by
  rw [Low43.BinTransfer.count_tuples]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hge : k * o ≤ Low43.AtomTuples.index bin t := by
    unfold Low43.AtomTuples.index
    have hle : ∀ i : Fin k, o ≤ bin (Low43.AtomTuples.value (t i)) := fun i =>
      ho _ (Low43.AtomTuples.value_ge_47 (t i)) (by unfold Low43.AtomTuples.value; have := (t i).val.isLt; omega)
    calc k * o = ∑ _i : Fin k, o := by simp
      _ ≤ ∑ i : Fin k, bin (Low43.AtomTuples.value (t i)) := Finset.sum_le_sum fun i _ => hle i
  have hne : Low43.AtomTuples.index bin t ≠ b := by omega
  simp [hne]
def traceWeight (S : Cyclo43.CycloToom.CycloSpec) (f : ℕ) (ind : ℕ → ℕ) (row : List ℤ) (c : ℕ) : ℤ :=
  ∑ r ∈ range S.d, row.getD r 0 * (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0
def traceWeightList (S : Cyclo43.CycloToom.CycloSpec) (f : ℕ) (ind : ℕ → ℕ) (row : List ℤ) (c : ℕ) : ℤ :=
  Cyclo43.CycloToom.listDotZ row (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f)))
private theorem redCol_length (d : ℕ) (phi : List ℤ) : ∀ j, (Cyclo43.CycloToom.redCol d phi j).length = d
  | 0 => by simp [Cyclo43.CycloToom.redCol, Cyclo43.CycloToom.basisVec]
  | j + 1 => by simp [Cyclo43.CycloToom.redCol, Cyclo43.CycloToom.shiftReduce]
private theorem listDotZ_eq_sum : ∀ (xs ys : List ℤ), xs.length = ys.length →
    Cyclo43.CycloToom.listDotZ xs ys = ∑ r ∈ range xs.length, xs.getD r 0 * ys.getD r 0
  | [], [], _ => by simp [Cyclo43.CycloToom.listDotZ]
  | x :: xs, y :: ys, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [Cyclo43.CycloToom.listDotZ, listDotZ_eq_sum xs ys hlen, List.length_cons, Finset.sum_range_succ']
    simp [List.getD]
    ring
theorem traceWeightList_eq (S : Cyclo43.CycloToom.CycloSpec) (f : ℕ) (ind : ℕ → ℕ)
    {row : List ℤ} (hrow : row.length = S.d) (c : ℕ) :
    traceWeightList S f ind row c = traceWeight S f ind row c := by
  unfold traceWeightList traceWeight
  rw [listDotZ_eq_sum _ _ (hrow.trans (redCol_length S.d S.phiCoeffs _).symm), hrow]
private theorem weighted_loSum_lift {f q B : ℕ} (hq : 0 < q) (hf : 0 < f)
    (hfq : f ∣ q) (hqw : q ∣ Low43.LogShort.wheel43) (bin : ℕ → ℕ) (k j : ℕ)
    (w : ℕ → ℤ) (hw : ∀ x y, x % f = y % f → w x = w y) :
    ∑ c ∈ (range q).filter (fun c => c.Coprime q), w c * (loSum q B bin k c j : ℤ) =
    ∑ c ∈ (range f).filter (fun c => c.Coprime f), w c * (loSum f B bin k c j : ℤ) := by
  unfold loSum
  simp_rw [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ m, (∑ c ∈ (range m).filter (fun c => c.Coprime m),
      w c * ((i : ℤ) * (Low43.BinTransfer.count m B bin k c i : ℤ))) =
      (i : ℤ) * ∑ c ∈ (range m).filter (fun c => c.Coprime m),
        w c * (Low43.BinTransfer.count m B bin k c i : ℤ) := fun m => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
  rw [h1 q, h1 f, Low43.BinTransfer.prim_weighted_count_eq hq hf hfq hqw bin k i w hw]
private theorem weighted_hiSum_lift {f q B : ℕ} (hq : 0 < q) (hf : 0 < f)
    (hfq : f ∣ q) (hqw : q ∣ Low43.LogShort.wheel43) (bin : ℕ → ℕ) (k j : ℕ)
    (w : ℕ → ℤ) (hw : ∀ x y, x % f = y % f → w x = w y) :
    ∑ c ∈ (range q).filter (fun c => c.Coprime q), w c * (hiSum q B bin k c j : ℤ) =
    ∑ c ∈ (range f).filter (fun c => c.Coprime f), w c * (hiSum f B bin k c j : ℤ) := by
  unfold hiSum
  simp_rw [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ m, (∑ c ∈ (range m).filter (fun c => c.Coprime m),
      w c * (((i + k : ℕ) : ℤ) * (Low43.BinTransfer.count m B bin k c i : ℤ))) =
      ((i + k : ℕ) : ℤ) * ∑ c ∈ (range m).filter (fun c => c.Coprime m),
        w c * (Low43.BinTransfer.count m B bin k c i : ℤ) := fun m => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
  rw [h1 q, h1 f, Low43.BinTransfer.prim_weighted_count_eq hq hf hfq hqw bin k i w hw]
theorem weighted_shortLo420_lift {f q B : ℕ} (hq : 0 < q) (hf : 0 < f)
    (hfq : f ∣ q) (hqw : q ∣ Low43.LogShort.wheel43) (bin : ℕ → ℕ) (j : ℕ)
    (w : ℕ → ℤ) (hw : ∀ x y, x % f = y % f → w x = w y) :
    ∑ c ∈ (range q).filter (fun c => c.Coprime q), w c * shortLo420 q B bin c j =
    ∑ c ∈ (range f).filter (fun c => c.Coprime f), w c * shortLo420 f B bin c j := by
  have expand (m : ℕ) :
      ∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * shortLo420 m B bin c j =
      420 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (loSum m B bin 1 c j : ℤ)) +
      140 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (loSum m B bin 3 c j : ℤ)) +
       84 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (loSum m B bin 5 c j : ℤ)) +
       60 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (loSum m B bin 7 c j : ℤ)) -
      210 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (hiSum m B bin 2 c j : ℤ)) -
      105 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (hiSum m B bin 4 c j : ℤ)) -
       70 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (hiSum m B bin 6 c j : ℤ)) := by
    unfold shortLo420
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [expand q, expand f,
    weighted_loSum_lift hq hf hfq hqw bin 1 j w hw,
    weighted_loSum_lift hq hf hfq hqw bin 3 j w hw,
    weighted_loSum_lift hq hf hfq hqw bin 5 j w hw,
    weighted_loSum_lift hq hf hfq hqw bin 7 j w hw,
    weighted_hiSum_lift hq hf hfq hqw bin 2 j w hw,
    weighted_hiSum_lift hq hf hfq hqw bin 4 j w hw,
    weighted_hiSum_lift hq hf hfq hqw bin 6 j w hw]
theorem weighted_shortHi420_lift {f q B : ℕ} (hq : 0 < q) (hf : 0 < f)
    (hfq : f ∣ q) (hqw : q ∣ Low43.LogShort.wheel43) (bin : ℕ → ℕ) (j : ℕ)
    (w : ℕ → ℤ) (hw : ∀ x y, x % f = y % f → w x = w y) :
    ∑ c ∈ (range q).filter (fun c => c.Coprime q), w c * shortHi420 q B bin c j =
    ∑ c ∈ (range f).filter (fun c => c.Coprime f), w c * shortHi420 f B bin c j := by
  have expand (m : ℕ) :
      ∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * shortHi420 m B bin c j =
      420 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (hiSum m B bin 1 c j : ℤ)) +
      140 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (hiSum m B bin 3 c j : ℤ)) +
       84 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (hiSum m B bin 5 c j : ℤ)) +
       60 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (hiSum m B bin 7 c j : ℤ)) -
      210 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (loSum m B bin 2 c j : ℤ)) -
      105 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (loSum m B bin 4 c j : ℤ)) -
       70 * (∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (loSum m B bin 6 c j : ℤ)) := by
    unfold shortHi420
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [expand q, expand f,
    weighted_hiSum_lift hq hf hfq hqw bin 1 j w hw,
    weighted_hiSum_lift hq hf hfq hqw bin 3 j w hw,
    weighted_hiSum_lift hq hf hfq hqw bin 5 j w hw,
    weighted_hiSum_lift hq hf hfq hqw bin 7 j w hw,
    weighted_loSum_lift hq hf hfq hqw bin 2 j w hw,
    weighted_loSum_lift hq hf hfq hqw bin 4 j w hw,
    weighted_loSum_lift hq hf hfq hqw bin 6 j w hw]
structure PrincipalData (T : RefTier) where
  pL : ℕ
  nL : ℕ
  pH : ℕ
  nH : ℕ
  bpL : ℕ
  bnL : ℕ
  bpH : ℕ
  bnH : ℕ
  pL_fn : ℕ → ℕ
  nL_fn : ℕ → ℕ
  pH_fn : ℕ → ℕ
  nH_fn : ℕ → ℕ
  bpL_fn : ℕ → ℕ
  bnL_fn : ℕ → ℕ
  bpH_fn : ℕ → ℕ
  bnH_fn : ℕ → ℕ
  pL_eq : pL = packed T.nodeW T.nodeCount pL_fn
  nL_eq : nL = packed T.nodeW T.nodeCount nL_fn
  pH_eq : pH = packed T.nodeW T.nodeCount pH_fn
  nH_eq : nH = packed T.nodeW T.nodeCount nH_fn
  bpL_eq : bpL = packed T.nodeW T.nodeCount bpL_fn
  bnL_eq : bnL = packed T.nodeW T.nodeCount bnL_fn
  bpH_eq : bpH = packed T.nodeW T.nodeCount bpH_fn
  bnH_eq : bnH = packed T.nodeW T.nodeCount bnH_fn
  cap : ℕ
  hcap_lt : cap < 2 ^ T.nodeW
  pL_le : ∀ i < T.nodeCount, pL_fn i ≤ cap
  nL_le : ∀ i < T.nodeCount, nL_fn i ≤ cap
  pH_le : ∀ i < T.nodeCount, pH_fn i ≤ cap
  nH_le : ∀ i < T.nodeCount, nH_fn i ≤ cap
  bpL_le : ∀ i < T.nodeCount, bpL_fn i ≤ cap
  bnL_le : ∀ i < T.nodeCount, bnL_fn i ≤ cap
  bpH_le : ∀ i < T.nodeCount, bpH_fn i ≤ cap
  bnH_le : ∀ i < T.nodeCount, bnH_fn i ≤ cap
  specLo : ∀ i < T.nodeCount,
    (pL_fn i : ℤ) - (nL_fn i : ℤ) - ((bpL_fn i : ℤ) - (bnL_fn i : ℤ)) =
      shortLo420 1 T.B T.bin 0 (T.J i)
  specHi : ∀ i < T.nodeCount,
    (pH_fn i : ℤ) - (nH_fn i : ℤ) - ((bpH_fn i : ℤ) - (bnH_fn i : ℤ)) =
      shortHi420 1 T.B T.bin 0 (T.J i)
theorem PrincipalData.sum_lo {T : RefTier} (P0 : PrincipalData T) {q : ℕ}
    (hq : 0 < q) (hqw : q ∣ Low43.LogShort.wheel43) {i : ℕ} (hi : i < T.nodeCount) :
    ∑ c ∈ (range q).filter (fun c => c.Coprime q), shortLo420 q T.B T.bin c (T.J i) =
      (P0.pL_fn i : ℤ) - (P0.nL_fn i : ℤ) - ((P0.bpL_fn i : ℤ) - (P0.bnL_fn i : ℤ)) := by
  have h := weighted_shortLo420_lift (f := 1) (B := T.B) hq (by decide) (one_dvd q) hqw T.bin (T.J i)
    (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul, show (range 1).filter (fun c => c.Coprime 1) = {0} by decide,
    Finset.sum_singleton] at h
  exact h.trans (P0.specLo i hi).symm
theorem PrincipalData.sum_hi {T : RefTier} (P0 : PrincipalData T) {q : ℕ}
    (hq : 0 < q) (hqw : q ∣ Low43.LogShort.wheel43) {i : ℕ} (hi : i < T.nodeCount) :
    ∑ c ∈ (range q).filter (fun c => c.Coprime q), shortHi420 q T.B T.bin c (T.J i) =
      (P0.pH_fn i : ℤ) - (P0.nH_fn i : ℤ) - ((P0.bpH_fn i : ℤ) - (P0.bnH_fn i : ℤ)) := by
  have h := weighted_shortHi420_lift (f := 1) (B := T.B) hq (by decide) (one_dvd q) hqw T.bin (T.J i)
    (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul, show (range 1).filter (fun c => c.Coprime 1) = {0} by decide,
    Finset.sum_singleton] at h
  exact h.trans (P0.specHi i hi).symm
structure OrbitData (T : RefTier) where
  f : ℕ
  hf_pos : 0 < f
  S : Cyclo43.CycloToom.CycloSpec
  ind : ℕ → ℕ
  pL : List ℕ
  nL : List ℕ
  pH : List ℕ
  nH : List ℕ
  bpL : ℕ
  bnL : ℕ
  bpH : ℕ
  bnH : ℕ
  pL_fn : ℕ → ℕ → ℕ
  nL_fn : ℕ → ℕ → ℕ
  pH_fn : ℕ → ℕ → ℕ
  nH_fn : ℕ → ℕ → ℕ
  bpL_fn : ℕ → ℕ
  bnL_fn : ℕ → ℕ
  bpH_fn : ℕ → ℕ
  bnH_fn : ℕ → ℕ
  len_pL : pL.length = S.d
  len_nL : nL.length = S.d
  len_pH : pH.length = S.d
  len_nH : nH.length = S.d
  pL_eq : ∀ r < S.d, pL.getD r 0 = packed T.nodeW T.nodeCount (pL_fn r)
  nL_eq : ∀ r < S.d, nL.getD r 0 = packed T.nodeW T.nodeCount (nL_fn r)
  pH_eq : ∀ r < S.d, pH.getD r 0 = packed T.nodeW T.nodeCount (pH_fn r)
  nH_eq : ∀ r < S.d, nH.getD r 0 = packed T.nodeW T.nodeCount (nH_fn r)
  bpL_eq : bpL = packed T.nodeW T.nodeCount bpL_fn
  bnL_eq : bnL = packed T.nodeW T.nodeCount bnL_fn
  bpH_eq : bpH = packed T.nodeW T.nodeCount bpH_fn
  bnH_eq : bnH = packed T.nodeW T.nodeCount bnH_fn
  cap : ℕ
  hcap_lt : cap < 2 ^ T.nodeW
  pL_le : ∀ r < S.d, ∀ i < T.nodeCount, pL_fn r i ≤ cap
  nL_le : ∀ r < S.d, ∀ i < T.nodeCount, nL_fn r i ≤ cap
  pH_le : ∀ r < S.d, ∀ i < T.nodeCount, pH_fn r i ≤ cap
  nH_le : ∀ r < S.d, ∀ i < T.nodeCount, nH_fn r i ≤ cap
  bpL_le : ∀ i < T.nodeCount, bpL_fn i ≤ cap
  bnL_le : ∀ i < T.nodeCount, bnL_fn i ≤ cap
  bpH_le : ∀ i < T.nodeCount, bpH_fn i ≤ cap
  bnH_le : ∀ i < T.nodeCount, bnH_fn i ≤ cap
  specLo : ∀ r < S.d, ∀ i < T.nodeCount,
    (pL_fn r i : ℤ) - (nL_fn r i : ℤ) - ((bpL_fn i : ℤ) - (bnL_fn i : ℤ)) =
      ∑ c ∈ (range f).filter (fun c => c.Coprime f),
        (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0 *
          shortLo420 f T.B T.bin c (T.J i)
  specHi : ∀ r < S.d, ∀ i < T.nodeCount,
    (pH_fn r i : ℤ) - (nH_fn r i : ℤ) - ((bpH_fn i : ℤ) - (bnH_fn i : ℤ)) =
      ∑ c ∈ (range f).filter (fun c => c.Coprime f),
        (Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))).getD r 0 *
          shortHi420 f T.B T.bin c (T.J i)
def listL1 (row : List ℤ) : ℕ :=
  (row.map Int.natAbs).sum
def rowCombGo : List ℤ → List ℕ → List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, _, accP, accN => (accP, accN)
  | _, [], _, accP, accN => (accP, accN)
  | _, _, [], accP, accN => (accP, accN)
  | c :: cs, p :: ps, n :: ns, accP, accN =>
    if c = 0 then rowCombGo cs ps ns accP accN
    else if 0 < c then
      let k := c.toNat
      rowCombGo cs ps ns (accP + k * p) (accN + k * n)
    else
      let k := (-c).toNat
      rowCombGo cs ps ns (accP + k * n) (accN + k * p)
def rowCombW (pList nList : List ℕ) (bp bn : ℕ) (row : List ℤ) : ℕ × ℕ :=
  let raw := rowCombGo row pList nList 0 0
  let net := row.sum
  if 0 ≤ net then
    let k := net.toNat
    (raw.1 + k * bn, raw.2 + k * bp)
  else
    let k := (-net).toNat
    (raw.1 + k * bp, raw.2 + k * bn)
def rowCombFn (pf nf : ℕ → ℕ → ℕ) (bpf bnf : ℕ → ℕ) (row : List ℤ) (i : ℕ) : ℕ × ℕ :=
  let rawP := ∑ r ∈ range row.length,
    if 0 < row.getD r 0 then (row.getD r 0).toNat * pf r i
    else if row.getD r 0 < 0 then (-(row.getD r 0)).toNat * nf r i
    else 0
  let rawN := ∑ r ∈ range row.length,
    if 0 < row.getD r 0 then (row.getD r 0).toNat * nf r i
    else if row.getD r 0 < 0 then (-(row.getD r 0)).toNat * pf r i
    else 0
  let net := row.sum
  if 0 ≤ net then
    (rawP + net.toNat * bnf i, rawN + net.toNat * bpf i)
  else
    (rawP + (-net).toNat * bpf i, rawN + (-net).toNat * bnf i)
private theorem rowCombGo_eq (w len : ℕ) :
    ∀ (row : List ℤ) (ps ns : List ℕ) (pf nf : ℕ → ℕ → ℕ) (accPf accNf : ℕ → ℕ),
      ps.length = row.length → ns.length = row.length →
      (∀ r < row.length, ps.getD r 0 = packed w len (pf r)) →
      (∀ r < row.length, ns.getD r 0 = packed w len (nf r)) →
      rowCombGo row ps ns (packed w len accPf) (packed w len accNf) =
        (packed w len (fun i => accPf i + ∑ r ∈ range row.length,
            if 0 < row.getD r 0 then (row.getD r 0).toNat * pf r i
            else if row.getD r 0 < 0 then (-(row.getD r 0)).toNat * nf r i else 0),
         packed w len (fun i => accNf i + ∑ r ∈ range row.length,
            if 0 < row.getD r 0 then (row.getD r 0).toNat * nf r i
            else if row.getD r 0 < 0 then (-(row.getD r 0)).toNat * pf r i else 0))
  | [], [], [], pf, nf, accPf, accNf, _, _, _, _ => by simp [rowCombGo]
  | c :: cs, p :: ps, n :: ns, pf, nf, accPf, accNf, hlp, hln, hp, hn => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlp hln
    have hp0 : p = packed w len (pf 0) := by simpa [List.getD] using hp 0 (by simp)
    have hn0 : n = packed w len (nf 0) := by simpa [List.getD] using hn 0 (by simp)
    have hps : ∀ r < cs.length, ps.getD r 0 = packed w len (pf (r + 1)) := fun r hr => by
      simpa [List.getD] using hp (r + 1) (by simp; omega)
    have hns : ∀ r < cs.length, ns.getD r 0 = packed w len (nf (r + 1)) := fun r hr => by
      simpa [List.getD] using hn (r + 1) (by simp; omega)
    unfold rowCombGo
    by_cases hc0 : c = 0
    · simp only [hc0, ite_true]
      rw [rowCombGo_eq w len cs ps ns (fun r => pf (r + 1)) (fun r => nf (r + 1)) accPf accNf hlp hln hps hns]
      refine Prod.ext (pack_congr _ _ fun i _ => ?_) (pack_congr _ _ fun i _ => ?_)
      · rw [List.length_cons, Finset.sum_range_succ']; simp [List.getD]; rfl
      · rw [List.length_cons, Finset.sum_range_succ']; simp [List.getD]; rfl
    · simp only [hc0, ite_false]
      by_cases hpos : 0 < c
      · simp only [hpos, ite_true, hp0, hn0, scale_pack, pack_add]
        rw [rowCombGo_eq w len cs ps ns (fun r => pf (r + 1)) (fun r => nf (r + 1))
          (fun i => accPf i + c.toNat * pf 0 i) (fun i => accNf i + c.toNat * nf 0 i) hlp hln hps hns]
        refine Prod.ext (pack_congr _ _ fun i _ => ?_) (pack_congr _ _ fun i _ => ?_)
        · rw [List.length_cons, Finset.sum_range_succ']; simp [List.getD, hpos]; ring
        · rw [List.length_cons, Finset.sum_range_succ']; simp [List.getD, hpos]; ring
      · have hneg : c < 0 := by omega
        simp only [hpos, ite_false, hp0, hn0, scale_pack, pack_add]
        rw [rowCombGo_eq w len cs ps ns (fun r => pf (r + 1)) (fun r => nf (r + 1))
          (fun i => accPf i + (-c).toNat * nf 0 i) (fun i => accNf i + (-c).toNat * pf 0 i) hlp hln hps hns]
        refine Prod.ext (pack_congr _ _ fun i _ => ?_) (pack_congr _ _ fun i _ => ?_)
        · rw [List.length_cons, Finset.sum_range_succ']; simp [List.getD, hpos, hneg]; ring
        · rw [List.length_cons, Finset.sum_range_succ']; simp [List.getD, hpos, hneg]; ring
private theorem packed_zero_fn (w len : ℕ) : (0 : ℕ) = packed w len (fun _ => 0) := by
  simp [packed, word]
theorem rowCombW_eq {w len : ℕ} {row : List ℤ} {ps ns : List ℕ} {bp bn : ℕ}
    {pf nf : ℕ → ℕ → ℕ} {bpf bnf : ℕ → ℕ}
    (hlp : ps.length = row.length) (hln : ns.length = row.length)
    (hp : ∀ r < row.length, ps.getD r 0 = packed w len (pf r))
    (hn : ∀ r < row.length, ns.getD r 0 = packed w len (nf r))
    (hbp : bp = packed w len bpf) (hbn : bn = packed w len bnf) :
    rowCombW ps ns bp bn row =
      (packed w len (fun i => (rowCombFn pf nf bpf bnf row i).1),
       packed w len (fun i => (rowCombFn pf nf bpf bnf row i).2)) := by
  unfold rowCombW rowCombFn
  have hgo := rowCombGo_eq w len row ps ns pf nf (fun _ => 0) (fun _ => 0) hlp hln hp hn
  rw [← packed_zero_fn w len] at hgo
  rw [hgo, hbp, hbn]
  dsimp only
  simp only [Nat.zero_add]
  split_ifs with hnet
  · simp only [scale_pack, pack_add]
  · simp only [scale_pack, pack_add]
private theorem list_sum_eq_range (row : List ℤ) :
    row.sum = ∑ r ∈ range row.length, row.getD r 0 := by
  induction row with
  | nil => simp
  | cons c cs ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [List.getD]
    ring
private theorem listL1_eq_sum (row : List ℤ) :
    listL1 row = ∑ r ∈ range row.length, (row.getD r 0).natAbs := by
  unfold listL1
  induction row with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [List.getD]
    ring
theorem rowCombFn_diff (pf nf : ℕ → ℕ → ℕ) (bpf bnf : ℕ → ℕ) (row : List ℤ) (i : ℕ) :
    ((rowCombFn pf nf bpf bnf row i).1 : ℤ) - ((rowCombFn pf nf bpf bnf row i).2 : ℤ) =
      ∑ r ∈ range row.length,
        row.getD r 0 * ((pf r i : ℤ) - (nf r i : ℤ) - ((bpf i : ℤ) - (bnf i : ℤ))) := by
  unfold rowCombFn
  have hraw :
      ((∑ r ∈ range row.length,
          if 0 < row.getD r 0 then (row.getD r 0).toNat * pf r i
          else if row.getD r 0 < 0 then (-(row.getD r 0)).toNat * nf r i else 0 : ℕ) : ℤ) -
      ((∑ r ∈ range row.length,
          if 0 < row.getD r 0 then (row.getD r 0).toNat * nf r i
          else if row.getD r 0 < 0 then (-(row.getD r 0)).toNat * pf r i else 0 : ℕ) : ℤ) =
      ∑ r ∈ range row.length, row.getD r 0 * ((pf r i : ℤ) - (nf r i : ℤ)) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    set c := row.getD r 0
    by_cases hpos : 0 < c
    · simp only [hpos, ite_true, Int.toNat_of_nonneg hpos.le]; ring
    · by_cases hneg : c < 0
      · have hnn : 0 ≤ -c := by omega
        simp only [hpos, hneg, ite_false, ite_true, Int.toNat_of_nonneg hnn]; ring
      · have hc0 : c = 0 := by omega
        simp [hc0]
  have hbias : ∑ r ∈ range row.length, row.getD r 0 * ((bpf i : ℤ) - (bnf i : ℤ)) =
      row.sum * ((bpf i : ℤ) - (bnf i : ℤ)) := by
    rw [← Finset.sum_mul, list_sum_eq_range]
  have hsplit : ∑ r ∈ range row.length,
      row.getD r 0 * ((pf r i : ℤ) - (nf r i : ℤ) - ((bpf i : ℤ) - (bnf i : ℤ))) =
      (∑ r ∈ range row.length, row.getD r 0 * ((pf r i : ℤ) - (nf r i : ℤ))) -
      row.sum * ((bpf i : ℤ) - (bnf i : ℤ)) := by
    rw [← hbias, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit]
  by_cases hnet : 0 ≤ row.sum
  · simp only [hnet, ite_true, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hnet]
    linarith only [hraw]
  · have hnn : 0 ≤ -row.sum := by omega
    simp only [hnet, ite_false, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hnn]
    linarith only [hraw]
theorem rowCombFn_le {pf nf : ℕ → ℕ → ℕ} {bpf bnf : ℕ → ℕ} {row : List ℤ} {i cap : ℕ}
    (hp : ∀ r < row.length, pf r i ≤ cap) (hn : ∀ r < row.length, nf r i ≤ cap)
    (hbp : bpf i ≤ cap) (hbn : bnf i ≤ cap) :
    (rowCombFn pf nf bpf bnf row i).1 ≤ (listL1 row + row.sum.natAbs) * cap ∧
    (rowCombFn pf nf bpf bnf row i).2 ≤ (listL1 row + row.sum.natAbs) * cap := by
  have hP : (∑ r ∈ range row.length,
      if 0 < row.getD r 0 then (row.getD r 0).toNat * pf r i
      else if row.getD r 0 < 0 then (-(row.getD r 0)).toNat * nf r i else 0) ≤
      listL1 row * cap := by
    rw [listL1_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' : r < row.length := mem_range.mp hr
    set c := row.getD r 0
    by_cases hpos : 0 < c
    · simp only [hpos, ite_true]
      have ha : c.toNat = c.natAbs := by omega
      rw [ha]; exact Nat.mul_le_mul_left _ (hp r hr')
    · by_cases hneg : c < 0
      · simp only [hpos, hneg, ite_false, ite_true]
        have ha : (-c).toNat = c.natAbs := by omega
        rw [ha]; exact Nat.mul_le_mul_left _ (hn r hr')
      · simp [hpos, hneg]
  have hN : (∑ r ∈ range row.length,
      if 0 < row.getD r 0 then (row.getD r 0).toNat * nf r i
      else if row.getD r 0 < 0 then (-(row.getD r 0)).toNat * pf r i else 0) ≤
      listL1 row * cap := by
    rw [listL1_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' : r < row.length := mem_range.mp hr
    set c := row.getD r 0
    by_cases hpos : 0 < c
    · simp only [hpos, ite_true]
      have ha : c.toNat = c.natAbs := by omega
      rw [ha]; exact Nat.mul_le_mul_left _ (hn r hr')
    · by_cases hneg : c < 0
      · simp only [hpos, hneg, ite_false, ite_true]
        have ha : (-c).toNat = c.natAbs := by omega
        rw [ha]; exact Nat.mul_le_mul_left _ (hp r hr')
      · simp [hpos, hneg]
  unfold rowCombFn
  rw [Nat.add_mul]
  by_cases hnet : 0 ≤ row.sum
  · simp only [hnet, ite_true]
    have ha : row.sum.toNat = row.sum.natAbs := by omega
    rw [ha]
    exact ⟨Nat.add_le_add hP (Nat.mul_le_mul_left _ hbn),
           Nat.add_le_add hN (Nat.mul_le_mul_left _ hbp)⟩
  · simp only [hnet, ite_false]
    have ha : (-row.sum).toNat = row.sum.natAbs := by omega
    rw [ha]
    exact ⟨Nat.add_le_add hP (Nat.mul_le_mul_left _ hbp),
           Nat.add_le_add hN (Nat.mul_le_mul_left _ hbn)⟩
theorem OrbitData.trace_lo {T : RefTier} (O : OrbitData T) {q : ℕ}
    (hq : 0 < q) (hfq : O.f ∣ q) (hqw : q ∣ Low43.LogShort.wheel43)
    {row : List ℤ} (hrow : row.length = O.S.d) {i : ℕ} (hi : i < T.nodeCount) :
    ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).1 : ℤ) -
    ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).2 : ℤ) =
      ∑ c ∈ (range q).filter (fun c => c.Coprime q),
        traceWeight O.S O.f O.ind row c * shortLo420 q T.B T.bin c (T.J i) := by
  rw [rowCombFn_diff, hrow]
  have h1 : ∑ r ∈ range O.S.d,
      row.getD r 0 * ((O.pL_fn r i : ℤ) - (O.nL_fn r i : ℤ) - ((O.bpL_fn i : ℤ) - (O.bnL_fn i : ℤ))) =
      ∑ r ∈ range O.S.d, row.getD r 0 *
        ∑ c ∈ (range O.f).filter (fun c => c.Coprime O.f),
          (Cyclo43.CycloToom.redCol O.S.d O.S.phiCoeffs (O.ind (c % O.f))).getD r 0 *
            shortLo420 O.f T.B T.bin c (T.J i) :=
    Finset.sum_congr rfl fun r hr => by rw [O.specLo r (mem_range.mp hr) i hi]
  rw [h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∑ c ∈ (range O.f).filter (fun c => c.Coprime O.f),
      ∑ r ∈ range O.S.d,
        row.getD r 0 * ((Cyclo43.CycloToom.redCol O.S.d O.S.phiCoeffs (O.ind (c % O.f))).getD r 0 *
          shortLo420 O.f T.B T.bin c (T.J i)) =
      ∑ c ∈ (range O.f).filter (fun c => c.Coprime O.f),
        traceWeight O.S O.f O.ind row c * shortLo420 O.f T.B T.bin c (T.J i) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold traceWeight
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h2]
  exact (weighted_shortLo420_lift hq O.hf_pos hfq hqw T.bin (T.J i)
    (traceWeight O.S O.f O.ind row) (fun x y hxy => by unfold traceWeight; rw [hxy])).symm
theorem OrbitData.trace_hi {T : RefTier} (O : OrbitData T) {q : ℕ}
    (hq : 0 < q) (hfq : O.f ∣ q) (hqw : q ∣ Low43.LogShort.wheel43)
    {row : List ℤ} (hrow : row.length = O.S.d) {i : ℕ} (hi : i < T.nodeCount) :
    ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).1 : ℤ) -
    ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).2 : ℤ) =
      ∑ c ∈ (range q).filter (fun c => c.Coprime q),
        traceWeight O.S O.f O.ind row c * shortHi420 q T.B T.bin c (T.J i) := by
  rw [rowCombFn_diff, hrow]
  have h1 : ∑ r ∈ range O.S.d,
      row.getD r 0 * ((O.pH_fn r i : ℤ) - (O.nH_fn r i : ℤ) - ((O.bpH_fn i : ℤ) - (O.bnH_fn i : ℤ))) =
      ∑ r ∈ range O.S.d, row.getD r 0 *
        ∑ c ∈ (range O.f).filter (fun c => c.Coprime O.f),
          (Cyclo43.CycloToom.redCol O.S.d O.S.phiCoeffs (O.ind (c % O.f))).getD r 0 *
            shortHi420 O.f T.B T.bin c (T.J i) :=
    Finset.sum_congr rfl fun r hr => by rw [O.specHi r (mem_range.mp hr) i hi]
  rw [h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∑ c ∈ (range O.f).filter (fun c => c.Coprime O.f),
      ∑ r ∈ range O.S.d,
        row.getD r 0 * ((Cyclo43.CycloToom.redCol O.S.d O.S.phiCoeffs (O.ind (c % O.f))).getD r 0 *
          shortHi420 O.f T.B T.bin c (T.J i)) =
      ∑ c ∈ (range O.f).filter (fun c => c.Coprime O.f),
        traceWeight O.S O.f O.ind row c * shortHi420 O.f T.B T.bin c (T.J i) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold traceWeight
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h2]
  exact (weighted_shortHi420_lift hq O.hf_pos hfq hqw T.bin (T.J i)
    (traceWeight O.S O.f O.ind row) (fun x y hxy => by unfold traceWeight; rw [hxy])).symm
def bandOf : List ℕ → ℕ → ℕ
  | [], _ => 0
  | len :: lens, i => if i < len then 0 else 1 + bandOf lens (i - len)
def stitchBands (nodeW : ℕ) : List ℕ → List ℕ → List ℕ → ℕ
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | len :: lens, wb :: wbs, th :: ths =>
    th * wb + (stitchBands nodeW lens wbs ths <<< (nodeW * len))
private theorem stitchBands_eq_aux (nodeW : ℕ) :
    ∀ (lens wbs ths : List ℕ) (W : ℕ → ℕ) (off : ℕ),
      wbs.length = lens.length → ths.length = lens.length →
      (∀ b < lens.length,
        wbs.getD b 0 = packed nodeW (lens.getD b 0) (fun j => W (off + (lens.take b).sum + j))) →
      stitchBands nodeW lens wbs ths =
        packed nodeW lens.sum (fun i => ths.getD (bandOf lens i) 0 * W (off + i))
  | [], [], [], _, _, _, _, _ => by simp [stitchBands, packed, word]
  | len :: lens, wb :: wbs, th :: ths, W, off, hwb, hth, hw => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hwb hth
    have hwb0 : wb = packed nodeW len (fun j => W (off + j)) := by
      simpa [List.getD] using hw 0 (by simp)
    have hrest : ∀ b < lens.length,
        wbs.getD b 0 = packed nodeW (lens.getD b 0) (fun j => W (off + len + (lens.take b).sum + j)) := by
      intro b hb
      have h := hw (b + 1) (by simp; omega)
      simpa [List.getD, List.take_succ_cons, Nat.add_assoc] using h
    have ih := stitchBands_eq_aux nodeW lens wbs ths W (off + len) hwb hth hrest
    rw [stitchBands, hwb0, ih, scale_pack, List.sum_cons, Nat.shiftLeft_eq, pow_mul]
    change word (2 ^ nodeW) len (fun j => th * W (off + j)) +
        word (2 ^ nodeW) lens.sum (fun i => ths.getD (bandOf lens i) 0 * W (off + len + i)) *
          (2 ^ nodeW) ^ len =
      word (2 ^ nodeW) (len + lens.sum) _
    rw [Cyclo43.Words.split (2 ^ nodeW) len lens.sum, Nat.mul_comm _ ((2 ^ nodeW) ^ len)]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hj' : j < len := mem_range.mp hj
      simp [bandOf, hj', List.getD]
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      have hnot : ¬ len + j < len := by omega
      simp [bandOf, hnot, List.getD, Nat.add_assoc, Nat.add_comm 1]
structure BandWeights (T : RefTier) where
  lens : List ℕ
  wbs : List ℕ
  W : ℕ → ℕ
  maxW : ℕ
  hlen_sum : lens.sum = T.nodeCount
  hwbs_len : wbs.length = lens.length
  hwbs_eq : ∀ b < lens.length,
    wbs.getD b 0 = packed T.nodeW (lens.getD b 0) (fun j => W ((lens.take b).sum + j))
  hW_le : ∀ i < T.nodeCount, W i ≤ maxW
theorem BandWeights.stitch_eq {T : RefTier} (BW : BandWeights T) {ths : List ℕ}
    (hths : ths.length = BW.lens.length) :
    stitchBands T.nodeW BW.lens BW.wbs ths =
      packed T.nodeW T.nodeCount (fun i => ths.getD (bandOf BW.lens i) 0 * BW.W i) := by
  have h := stitchBands_eq_aux T.nodeW BW.lens BW.wbs ths BW.W 0 BW.hwbs_len hths
    (by intro b hb; simpa using BW.hwbs_eq b hb)
  simpa [BW.hlen_sum] using h
def sliceBands (nodeW Wfull off : ℕ) : List ℕ → List ℕ
  | [] => []
  | len :: rest =>
    ((Wfull >>> (nodeW * off)) &&& ((1 <<< (nodeW * len)) - 1)) ::
      sliceBands nodeW Wfull (off + len) rest
private theorem sliceBands_length (nodeW Wfull off : ℕ) :
    ∀ (lens : List ℕ), (sliceBands nodeW Wfull off lens).length = lens.length
  | [] => rfl
  | len :: rest => by simp [sliceBands, sliceBands_length nodeW Wfull (off + len) rest]
private theorem sliceBands_getD (nodeW N : ℕ) (hw : 0 < nodeW) (W : ℕ → ℕ) (fit : Fits nodeW N W) :
    ∀ (lens : List ℕ) (off b : ℕ), off + lens.sum ≤ N → b < lens.length →
      (sliceBands nodeW (packed nodeW N W) off lens).getD b 0 =
        packed nodeW (lens.getD b 0) (fun j => W (off + (lens.take b).sum + j))
  | [], _, _, _, hb => by simp at hb
  | len :: rest, off, 0, hbd, _ => by
    simp only [sliceBands, List.getD, List.getElem?_cons_zero, Option.getD_some,
      List.take_zero, List.sum_nil, Nat.add_zero]
    rw [List.sum_cons] at hbd
    exact packed_slice_range hw (by omega) W fit
  | len :: rest, off, b + 1, hbd, hb => by
    simp only [sliceBands, List.getD, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons,
      List.length_cons] at hbd hb ⊢
    have hrec := sliceBands_getD nodeW N hw W fit rest (off + len) b (by omega) (by omega)
    simpa only [List.getD, Nat.add_assoc] using hrec
def mkBandWeights {T : RefTier} (lens : List ℕ) (Wfull : ℕ) (W : ℕ → ℕ) (maxW : ℕ)
    (hlen_sum : lens.sum = T.nodeCount)
    (hWfull : Wfull = packed T.nodeW T.nodeCount W)
    (hmax_lt : maxW < 2 ^ T.nodeW)
    (hW_le : ∀ i < T.nodeCount, W i ≤ maxW) : BandWeights T where
  lens := lens
  wbs := sliceBands T.nodeW Wfull 0 lens
  W := W
  maxW := maxW
  hlen_sum := hlen_sum
  hwbs_len := sliceBands_length T.nodeW Wfull 0 lens
  hwbs_eq := fun b hb => by
    have hw0 : 0 < T.nodeW := by have := T.hnodeW; omega
    have fit : Fits T.nodeW T.nodeCount W := fun i hi => (hW_le i hi).trans_lt hmax_lt
    rw [hWfull]
    have h := sliceBands_getD T.nodeW T.nodeCount hw0 W fit lens 0 b (by omega) hb
    simpa only [Nat.zero_add] using h
  hW_le := hW_le
def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)
theorem le_listMax : ∀ (l : List ℕ) (i : ℕ), l.getD i 0 ≤ listMax l
  | [], _ => by simp [List.getD, listMax]
  | x :: xs, 0 => by simp [List.getD, listMax]
  | x :: xs, i + 1 => by
    simp only [List.getD, List.getElem?_cons_succ, listMax]
    exact (le_listMax xs i).trans (le_max_right _ _)
def orbitRowOK (nodeW nodeCount S cap maxW maxTh thrW : ℕ)
    (pL nL pH nH : List ℕ) (bpL bnL bpH bnH : ℕ) (row : List ℤ) : Bool :=
  let factor := listL1 row + row.sum.natAbs
  let halfCap := 1 <<< (nodeW - 1)
  if decide (S * (factor * cap) + maxTh * maxW < halfCap) then
    let cL := rowCombW pL nL bpL bnL row
    let cH := rowCombW pH nH bpH bnH row
    allLe nodeW nodeCount (S * cL.1) (S * cL.2 + thrW) &&
    allLe nodeW nodeCount (S * cL.2) (S * cL.1 + thrW) &&
    allLe nodeW nodeCount (S * cH.1) (S * cH.2 + thrW) &&
    allLe nodeW nodeCount (S * cH.2) (S * cH.1 + thrW)
  else false
def orbitBandOK {T : RefTier} (BW : BandWeights T) (S : ℕ) (O : OrbitData T)
    (rows : List (List ℤ)) (thetaRows : List (List ℕ)) : Bool :=
  decide (rows.length = thetaRows.length) &&
  (List.range rows.length).all fun r =>
    let row := rows.getD r []
    let thetas := thetaRows.getD r []
    let thrW := stitchBands T.nodeW BW.lens BW.wbs thetas
    let maxTh := listMax thetas
    decide (thetas.length = BW.lens.length ∧ row.length = O.S.d) &&
    orbitRowOK T.nodeW T.nodeCount S O.cap BW.maxW maxTh thrW
      O.pL O.nL O.pH O.nH O.bpL O.bnL O.bpH O.bnH row
def orbitBandUniformOK {T : RefTier} (BW : BandWeights T) (S : ℕ) (O : OrbitData T)
    (rows : List (List ℤ)) (thetas : List ℕ) : Bool :=
  let thrW := stitchBands T.nodeW BW.lens BW.wbs thetas
  let maxTh := listMax thetas
  decide (thetas.length = BW.lens.length) &&
  rows.all fun row =>
    decide (row.length = O.S.d) &&
    orbitRowOK T.nodeW T.nodeCount S O.cap BW.maxW maxTh thrW
      O.pL O.nL O.pH O.nH O.bpL O.bnL O.bpH O.bnH row
def OrbitEnvSound {T : RefTier} (BW : BandWeights T) (S : ℕ) (O : OrbitData T)
    (rows : List (List ℤ)) (thetaRows : List (List ℕ)) : Prop :=
  rows.length = thetaRows.length ∧
  ∀ r < rows.length,
    let row := rows.getD r []
    let thetas := thetaRows.getD r []
    row.length = O.S.d ∧ ∀ i < T.nodeCount,
      (S : ℤ) * |((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).1 : ℤ) -
          ((rowCombFn O.pL_fn O.nL_fn O.bpL_fn O.bnL_fn row i).2 : ℤ)| ≤
        (thetas.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ) ∧
      (S : ℤ) * |((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).1 : ℤ) -
          ((rowCombFn O.pH_fn O.nH_fn O.bpH_fn O.bnH_fn row i).2 : ℤ)| ≤
        (thetas.getD (bandOf BW.lens i) 0 : ℤ) * (BW.W i : ℤ)
end Task4791Bridge
