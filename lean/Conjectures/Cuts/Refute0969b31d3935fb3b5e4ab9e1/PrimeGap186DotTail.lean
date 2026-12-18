import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.CapFiber

open PrimeGap186 Finset
open scoped Classical

namespace Physical186.DotTail

open DickmanNat

private theorem coordinate_le_total {d : ℕ} (j : Fin d → ℕ) (i : Fin d) :
    j i ≤ total j := by
  unfold total
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem trueS_initial (W : FiberWeight) {M L b : ℕ}
    (hM : 0 < M) (hL : 0 < L) (hM' : M ≤ 68225) (hL' : L ≤ 68225)
    (hbM : b ≤ M) (hbL : b ≤ L) (s : Fin 3) :
    trueS W M 0 b s = trueS W L 0 b s := by
  rw [trueS_eq, trueS_eq]
  refine sum_congr rfl fun j _ => ?_
  split
  · rename_i hj
    apply congrArg (fun x : ℝ => x * quadScale W s (natGrid j))
    apply prod_congr rfl
    intro i _
    have hji := (coordinate_le_total (natGrid j) i).trans_lt hj.2
    change ratio M (natGrid j i) = ratio L (natGrid j i)
    rw [ratio_eq_one hM hM' (hji.trans_le hbM), ratio_eq_one hL hL' (hji.trans_le hbL)]
  · rfl

theorem trueS_join (W : FiberWeight) (M : ℕ) (s : Fin 3) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    trueS W M a c s = trueS W M a b s + trueS W M b c s := by
  rw [trueS_eq, trueS_eq, trueS_eq, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : a ≤ total (natGrid j)
  · by_cases hj' : total (natGrid j) < b
    · have hc := hj'.trans_le hbc
      simp only [hj, hj', hc, and_self, ite_true, not_le.mpr hj', false_and, ite_false, add_zero]
    · simp only [hj, hj', and_false, ite_false, not_lt.mp hj', true_and, zero_add]
  · have hb : ¬ b ≤ total (natGrid j) := fun h => hj (hab.trans h)
    simp only [hj, hb, false_and, ite_false, zero_add]

theorem true_core (W : FiberWeight) {b : ℕ} (hb : 49152 ≤ b) :
    gateCoreTrue W b =
      trueS W 46580 0 b 2 +
      (trueS W 49152 46580 b 1 - trueS W 46580 46580 b 1) +
      (trueS W 68225 49152 b 0 - trueS W 49152 49152 b 0) := by
  have hl : 46580 ≤ b := (by decide : 46580 ≤ 49152).trans hb
  unfold gateCoreTrue
  rw [trueS_join W 68225 0 (Nat.zero_le 49152) hb,
    trueS_join W 49152 0 (Nat.zero_le 49152) hb,
    trueS_join W 49152 1 (Nat.zero_le 46580) hl,
    trueS_join W 46580 1 (Nat.zero_le 46580) hl,
    trueS_initial W (by decide : 0 < 68225) (by decide : 0 < 49152)
      (by decide) (by decide) (by decide : 49152 ≤ 68225) le_rfl 0,
    trueS_initial W (by decide : 0 < 49152) (by decide : 0 < 46580)
      (by decide) (by decide) (by decide : 46580 ≤ 49152) le_rfl 1]
  ring

noncomputable def coreLo (W : FiberWeight) (b : ℕ) : ℝ :=
  S W 46580 0 b 2 +
    (S W 49152 46580 b 1 - factor 1151 * S W 46580 46580 b 1) +
    (S W 68225 49152 b 0 - factor 1151 * S W 49152 49152 b 0)

noncomputable def coreHi (W : FiberWeight) (b : ℕ) : ℝ :=
  factor 1151 * S W 46580 0 b 2 +
    (factor 1151 * S W 49152 46580 b 1 - S W 46580 46580 b 1) +
    (factor 1151 * S W 68225 49152 b 0 - S W 49152 49152 b 0)

theorem coreLo_le (W : FiberWeight) {b : ℕ} (hb : 49152 ≤ b) (hb' : b ≤ N) :
    coreLo W b ≤ gateCoreTrue W b := by
  rw [true_core W hb]
  unfold coreLo
  refine add_le_add (add_le_add ?_ (sub_le_sub ?_ ?_)) (sub_le_sub ?_ ?_)
  · exact S_le_trueS W (by decide) (by decide) _ _ _
  · exact S_le_trueS W (by decide) (by decide) _ _ _
  · exact trueS_le W endOuterWidth (by decide)
      (fun _ h₁ h₂ => False.elim (h₂.not_ge (hb'.trans h₁)))
  · exact S_le_trueS W (by decide) (by decide) _ _ _
  · exact trueS_le W midOuterWidth (by decide) (fun j h _ => prefix_one_vanish W j h _ (by decide))

theorem le_coreHi (W : FiberWeight) {b : ℕ} (hb : 49152 ≤ b) (hb' : b ≤ N) :
    gateCoreTrue W b ≤ coreHi W b := by
  rw [true_core W hb]
  unfold coreHi
  refine add_le_add (add_le_add ?_ (sub_le_sub ?_ ?_)) (sub_le_sub ?_ ?_)
  · exact trueS_le W endOuterWidth (by decide)
      (fun _ h₁ h₂ => False.elim (h₂.not_ge (hb'.trans h₁)))
  · exact trueS_le W midOuterWidth (by decide) (fun j h _ => prefix_one_vanish W j h _ le_rfl)
  · exact S_le_trueS W (by decide) (by decide) _ _ _
  · exact trueS_le W topOuterWidth (by decide) (fun j h _ => prefix_zero_vanish W j h)
  · exact S_le_trueS W (by decide) (by decide) _ _ _

noncomputable def baseLo (W : FiberWeight) : ℝ :=
  coreLo W 84931 + S W 44781 84931 87195 2 + S W 35265 87195 89525 2

noncomputable def plusLo (W : FiberWeight) : ℝ :=
  coreLo W 85162 + S W 44976 85162 87250 2 + S W 35419 87250 89915 2

noncomputable def jValue (W : FiberWeight) : ℝ :=
  (1-1/10^9) * ((1-2479900401/2500000000+843183/1000000000)*baseLo W +
    (2479900401/2500000000)*plusLo W) - (1+1/10^9)*(843183/1000000000)*coreHi W N -
    80/10^24

theorem j_lower {W : FiberWeight} (hW : FiberApprox W) (hI : trialIH ≤ Imax) :
    jValue W ≤ trialJLambdaH := by
  have hbase : baseLo W ≤ 40 * newCells W 89525 baseCap / trialPhysicalNormalizer := by
    have he (r : ℕ) : baseCap r = if r < 84931 then 68225 else if r < 87195 then 44781 else 35265 := by
      simp only [baseCap, show (84931:ℕ) = 84930+1 by rfl, show (87195:ℕ) = 87194+1 by rfl,
        Nat.lt_succ_iff]
    rw [gate_decompose W (by decide) (by decide) (by decide) (by decide) (by decide) he, baseLo]
    exact add_le_add (add_le_add (coreLo_le W (by decide) (by decide))
      (S_le_trueS W (by decide) (by decide) _ _ _)) (S_le_trueS W (by decide) (by decide) _ _ _)
  have hplus : plusLo W ≤ 40 * newCells W 89915 enlargedCap / trialPhysicalNormalizer := by
    have he (r : ℕ) : enlargedCap r =
        if r < 85162 then 68225 else if r < 87250 then 44976 else 35419 := by
      simp only [enlargedCap, show (85162:ℕ) = 85161+1 by rfl, show (87250:ℕ) = 87249+1 by rfl,
        Nat.lt_succ_iff]
    rw [gate_decompose W (by decide) (by decide) (by decide) (by decide) (by decide) he, plusLo]
    exact add_le_add (add_le_add (coreLo_le W (by decide) (by decide))
      (S_le_trueS W (by decide) (by decide) _ _ _)) (S_le_trueS W (by decide) (by decide) _ _ _)
  have hfull : 40 * newCells W N fullCap / trialPhysicalNormalizer ≤ coreHi W N := by
    rw [core_eq W le_rfl]
    exact le_coreHi W (by decide) le_rfl
  refine le_trans ?_ (j_transfer hW hI)
  unfold jValue
  linear_combination (1-(1:ℝ)/10^9)*(1-2479900401/2500000000+843183/1000000000)*hbase +
    (1-(1:ℝ)/10^9)*(2479900401/2500000000)*hplus + (1+(1:ℝ)/10^9)*(843183/1000000000)*hfull

end Physical186.DotTail
