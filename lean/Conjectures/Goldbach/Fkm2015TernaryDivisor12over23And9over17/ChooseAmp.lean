import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ChoosePrimes
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.BudgetDefs

/-!
# Prime sets for the two amplifier scales

The lower bound from dyadic prime counting absorbs the logarithms into Z.
The bound on the divisors holds uniformly through the square of the common
cutoff D, including both endpoints.
-/

open Finset Filter

namespace Dwork.FKM

private lemma eventually_absorb :
    ∀ᶠ X : ℕ in atTop, ∀ {Y : ℝ}, 1 ≤ Y → Y ≤ (X:ℝ)^3 →
      Y / (X:ℝ)^(1/10000:ℝ) ≤ (1/2:ℝ)*Y / (1+Real.log Y) := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/10000)).def
    (by norm_num : (0:ℝ) < 1/12)
  have hpow := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10000)
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hlog,
    tendsto_natCast_atTop_atTop.eventually (hpow.eventually (eventually_ge_atTop 4))]
    with X hx hl hp
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  change 4 ≤ (X:ℝ)^(1/10000:ℝ) at hp
  rw [Real.norm_of_nonneg (Real.log_nonneg hx'),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hl
  intro Y hy hy'
  have hy0 : 0 < Y := by linarith
  have hly := Real.log_le_log hy0 hy'
  rw [Real.log_pow] at hly
  push_cast at hly
  have hd : 0 < 1 + Real.log Y := by linarith [Real.log_nonneg hy]
  rw [div_le_div_iff₀ (by positivity) hd, mul_comm (1/2:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hy0.le

private lemma cutoff_sq_le {X p D : ℕ} (hx : 4 ≤ X) (hp : (p:ℝ) ≤ X)
    (hd : D = ⌊2*(p:ℝ)*(X:ℝ)^3⌋₊) : D^2 ≤ X^9 := by
  have hp' : p ≤ X := by exact_mod_cast hp
  have hde : D ≤ 2*p*X^3 := by
    rw [hd]
    apply Nat.floor_le_of_le
    push_cast
    exact le_rfl
  calc
    _ ≤ (2*X*X^3)^2 := by gcongr; exact hde.trans (by gcongr)
    _ = 4 * X^8 := by ring
    _ ≤ X * X^8 := by gcongr
    _ = X^9 := by ring

theorem eventually_choose_amp :
    ∀ᶠ X : ℕ in atTop, ∀ {p U V W : ℕ} {P R T E B K : ℝ}, HardRange X p U V W →
    let L := (X:ℝ)^(8/100:ℝ)
    let C := (X:ℝ)^3
    let Z := (X:ℝ)^(1/10000:ℝ)
    let D := ⌊2*(p:ℝ)*C⌋₊
    OuterBudget.Paid X p P R T L C Z E D B K →
    ∃ Cs Ls, AmpRange p Cs Ls C L (P*R) T D ∧
      C / Z ≤ (Cs.card:ℝ) ∧ L / Z ≤ (Ls.card:ℝ) ∧
      (∀ n ∈ Icc 1 (D^2), (n.divisors.card:ℝ) ≤ Z) ∧
      8*L*T < (p:ℝ) ∧ 32*(P*R)*L < C ∧ 2*P ≤ 2*(P*R) ∧
      R ≤ P*R ∧ (P*R)*L^2 ≤ C ∧ L^2 ≤ (p:ℝ) := by
  have hl : Tendsto (fun X : ℕ => (X:ℝ)^(8/100:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 8/100)).comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun X : ℕ => (X:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, eventually_absorb, divisors_eventually_nat,
    hl.eventually choose_dyadic_L, hc.eventually choose_dyadic_C] with X hx hab hd hl' hc'
  intro p U V W P R T E B K hRange L C Z D h
  obtain ⟨Ls,hLs,hLhi,hLlo⟩ := hl'
  obtain ⟨Cs,hCs,hChi,hClo,hDc⟩ := hc'
  obtain ⟨_, hDc'⟩ := hDc p hRange.prime.pos
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hp : (p:ℝ) ≤ X := hRange.qhi.trans (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  have hXC : (X:ℝ) ≤ C := le_self_pow₀ hx1 (by decide : (3:ℕ) ≠ 0)
  have hLC : L ≤ C := (Real.rpow_le_self_of_one_le hx1 (by norm_num : (8:ℝ)/100 ≤ 1)).trans hXC
  have hL2 : L^2 ≤ (p:ℝ) := by
    unfold L
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ X)]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (8/100:ℝ)*↑(2:ℕ) ≤
      51/100)) hRange.qlo
  have hPR : P*R ≤ (X:ℝ) :=
    h.hMm.trans (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  have h1 := h.hP
  have h2 := h.hR
  refine ⟨Cs, Ls, ⟨h.hC, h.hL, h.hM, h.hT, h.hLT, h.hpC, hCs, hLs, hDc', hChi, hLhi, h.hD⟩,
    (hab h.hC le_rfl).trans hClo, (hab h.hL hLC).trans hLlo, ?_, h.hLT, h.hML, ?_, ?_, ?_, hL2⟩
  · intro n hn
    exact hd n ((mem_Icc.mp hn).2.trans (cutoff_sq_le hx hp rfl))
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) h2) (by norm_num)
  · exact le_mul_of_one_le_left (by linarith) h1
  · calc
      _ ≤ (X:ℝ) * X := mul_le_mul hPR (hL2.trans hp) (by positivity) (by positivity)
      _ = (X:ℝ)^2 := (sq _).symm
      _ ≤ C := pow_le_pow_right₀ hx1 (by decide : (2:ℕ) ≤ 3)

/-- Turn either of the positive cardinality bounds into an inhabited index
set and the corresponding bound without a denominator. -/
lemma amp_card_bounds {α : Type*} {S : Finset α} {Y Z : ℝ}
    (hy : 1 ≤ Y) (hz : 1 ≤ Z) (hb : Y / Z ≤ (S.card : ℝ)) :
    S.Nonempty ∧ Y ≤ (S.card:ℝ)*Z := by
  have hy' : 0 < Y := by linarith
  have hz' : 0 < Z := by linarith
  have hcard := (div_pos hy' hz').trans_le hb
  exact ⟨card_pos.mp (by exact_mod_cast hcard), (div_le_iff₀ hz').mp hb⟩

end Dwork.FKM
