import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineMoment
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineLevel
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APMean
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APLoss
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APBound
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.BufferHigh
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineSites

/-!
The cost of the diagonal is paid by the size of the set of exponents.
The average over distinct shifts is paid by the small primes in M.
Both choices of constants are made before M and its period are fixed.
-/
noncomputable section
open Finset Filter GBLin GBLin.Fiber GBLin.ShiftSel
open scoped BigOperators Classical ContDiff
namespace Five.Line

open GBLin.ShiftDisp

private theorem pay_diag {C Z n k b : ℝ} {M : ℕ} (hc : 0 < C) (hm : 0 < M)
    (hz : 1+10^16*C ≤ Z) (hn : 0 ≤ n)
    (hl : b ≤ 32*n) (hk : Z*n ≤ ((M:ℝ)/M.totient)*k) :
    C * normW M * b ≤ 1/10^14*k := by
  have hp := Nat.totient_pos.mpr hm
  have he : normW M * ((M:ℝ)/M.totient) = 1 := by unfold normW; field_simp
  have hw : 0 < normW M := by unfold normW; positivity
  have hk' := mul_le_mul_of_nonneg_left hk hw.le
  rw [← mul_assoc _ _ k, he, one_mul] at hk'
  have h1 := mul_le_mul_of_nonneg_right hz (mul_nonneg hw.le hn)
  have h2 := mul_le_mul_of_nonneg_left hl (mul_nonneg hc.le hw.le)
  linarith only [h1,h2,hk',mul_nonneg hw.le hn,mul_nonneg hc.le (mul_nonneg hw.le hn)]

private theorem pay_loss {C D p n k : ℝ} (hc : 0 < C) (hp : 0 ≤ p) (hd : 1 ≤ D)
    (hn : 0 ≤ n) (h : n ≤ D*k) (hk : C*D^6*p ≤ 1/10^14) :
    C*D^4*p*n^2 ≤ 1/10^14*k^2 := by
  calc
    _ ≤ C*D^4*p*(D*k)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn h 2) (by positivity)
    _ = C*D^6*p*k^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (sq_nonneg k)


theorem family_strong : ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧
    ∀ (P M d : ℕ) [NeZero d], 2 ≤ P → Squarefree M →
    (∀ p : ℕ, p.Prime → p ≤ P → p ∣ M) →
    C*((M:ℝ)/M.totient)^6*(P:ℝ)^(-(1:ℝ)/8) ≤ 1/10^14 →
    ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m],
      shiftDiv d m M → aligned d m M T →
      Real.log ((M*T:ℕ):ℝ) ≤ 32*((d*m:ℕ):ℝ) →
      ∀ (I : Finset ℕ) (r : ℕ → ℕ) (v : ℕ → ZMod T), Family M T (d*m) I r v →
      Z*((d*m:ℕ):ℝ) ≤ ((M:ℝ)/M.totient)*I.card →
      Strong M T d m (buffer M T I r v) := by
  obtain ⟨u,hu,hc,h01,h0,h1,_⟩ := GBLin.ShiftSel.exists_level
  obtain ⟨C₁,hC₁,diag⟩ := AP.diagonal u hu hc h0
  obtain ⟨C₂,hC₂,loss⟩ := AP.loss h01 h1
  obtain ⟨C₃,hC₃,high⟩ := buffer_high
  let Z := 1+10^16*C₁
  have hZ : 1 ≤ Z := le_add_of_nonneg_right (by positivity)
  refine ⟨Z,C₂+C₃,hZ,by positivity,?_⟩
  intro P M d _ hP hs hpr hh
  have hM := Nat.pos_of_ne_zero hs.ne_zero
  let D := (M:ℝ)/M.totient
  have hφ : (0:ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
  have hD : 1 ≤ D := (one_le_div hφ).mpr (by exact_mod_cast Nat.totient_le M)
  have hhigh : C₃*D^2*(P:ℝ)^(-(1:ℝ)/8) ≤ 1/10^14 := by
    refine le_trans ?_ hh
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left hC₂.le) (pow_le_pow_right₀ hD (by norm_num : 2 ≤ 6))
        (sq_nonneg D) (by positivity)) (by positivity)
  have hcost : C₂*D^6*(P:ℝ)^(-(1:ℝ)/8) ≤ 1/10^14 := by
    refine le_trans ?_ hh
    gcongr
    exact le_add_of_nonneg_right hC₃.le
  have hm : Tendsto (fun T : ℕ => M*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T hM) tendsto_id
  filter_upwards [hm.eventually (diag M hM),hm.eventually (level_good h01 h1 M),
    (level_tendsto.comp hm).eventually loss,
    AP.pair_bound hu hc h01 h0 h1 hs (ε := 1/10^14) (by norm_num) (by norm_num),
    AP.site_mean hu hc h01 h0 h1 hs (ε := 10^(-12:ℤ)) (by norm_num),
    high P M d hP hM hpr D hD hhigh] with T hd hr hl hp hmean hb
  intro _ m _ hdiv hal hlog I r v hI hcard
  let R := level (M*T)
  obtain ⟨hrl,hrn,hrc,hrp,hg,hgg,hg1⟩ := hr
  have hcount : ((d*m:ℕ):ℝ) ≤ D*I.card :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hZ).trans hcard
  obtain ⟨havg,hlarge⟩ := hb m hdiv hal I r v hI hcount
  refine ⟨by linarith only [(abs_le.mp havg).1],?_,hlarge⟩
  refine energy _ (fun t => 𝔼 i ∈ I, row u M T R r v i t)
    (fun t => (majorizes hI hrc hg hgg hg1 t).1)
    (fun t => (majorizes hI hrc hg hgg hg1 t).2) havg ?_ ?_
  · refine avg_row_lower hI fun s hs hlt hu' => hmean R s hs hlt hu' hrl ?_ hg1
    exact (Nat.cast_le.mpr hrc).trans (Nat.floor_le (by positivity))
  let err (i j : ℕ) := 2*(∑ q ∈ AP.active M R, AP.folded u M R q ^ 2 *
    |(ramSum q ((2:ℤ)^(i+1)-2^(j+1)).natAbs:ℝ)|)
  refine (mean_sq (ε := 1/10^14) hI.nonempty (row u M T R r v) err ?_
    (hp R (d*m) I r v hI hal.2 hrl hrp hg1) ?_ (by norm_num)).trans (by norm_num)
  · have hg' : 0.28 * Real.log ((M*T:ℕ):ℝ) ≤ G u R 2 := by
      have h1' : (1:ℝ) ≤ ((M*T:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hM (NeZero.pos T)
      exact (mul_le_mul_of_nonneg_right (by norm_num : (0.28:ℝ) ≤ 0.28566)
        (Real.log_nonneg h1')).trans hg
    intro i hi
    exact (row_sq hI hM (C := C₁) (fun s hs => hd s hs R hrl hrn hg') i hi).trans
      (pay_diag hC₁ hM le_rfl (Nat.cast_nonneg _) hlog hcard)
  · exact (hl M P (d*m) hs hP hpr I hI.subset).trans
      (pay_loss hC₂ (by positivity) hD (Nat.cast_nonneg _) hcount hcost)

theorem double_ratio {Q : ℕ} (ho : Odd Q) :
    ((2*Q:ℕ):ℝ)/(2*Q).totient = 2*((Q:ℝ)/Q.totient) := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho)]
  norm_num [Nat.totient_two, mul_div_assoc]

theorem wheel_strong : ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧
    ∀ (P Q d : ℕ) [NeZero Q] [NeZero d], 2 ≤ P → Odd Q → Squarefree Q →
    2^d ≡ 1 [MOD Q] → (∀ p : ℕ, p.Prime → p ≤ P → p ∣ 2*Q) →
    C*(((2*Q:ℕ):ℝ) / (2*Q).totient)^6*(P:ℝ)^(-(1:ℝ)/8) ≤ 1/10^14 →
    StrongWheel Q d Z := by
  obtain ⟨Z,C,hZ,hC,bound⟩ := family_strong
  refine ⟨Z,C,hZ,hC,?_⟩
  intro P Q d _ _ hP ho hs hp hpr hcost
  have hsq : Squarefree (2*Q) :=
    (Nat.squarefree_mul (Nat.coprime_two_left.mpr ho)).mpr ⟨Nat.prime_two.squarefree,hs⟩
  filter_upwards [bound P (2*Q) d hP hsq hpr hcost] with T hT
  intro _ m _ hal hl x hx
  have hx' : 0 < Aux.active Q d x := zero_lt_one.trans_le (hZ.trans hx)
  apply hT m (wheel_shift hp m) hal hl _ _ _ (family ho hp x hx')
  rw [double_ratio ho, mul_assoc, ← active_count hp x m]
  exact le_trans (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end Five.Line
