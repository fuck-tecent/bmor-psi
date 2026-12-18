import Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520.PrimeGap186.CapCore
import Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520.PrimeGap186.CapLoad

section
open PrimeGap186 Finset
open scoped Classical

namespace Physical186
noncomputable section
open DickmanNat

def FiberApprox (W : FiberWeight) : Prop :=
  ∀ M ∈ ({68225,49152,46580} : Finset ℕ), ∀ i < N,
    |W M i - down M 96 i * g i| ≤ ratio M i * g i / 10^12

def unitCost (r a : ℕ) : ℝ :=
  if r+a < N then
    if a < outerCap (r+a) then 1
    else if r+a ≤ 89196 then 71 else if r+a ≤ 95598 then 689 else 1152
  else 0

theorem outerCap_mem (r : ℕ) : outerCap r ∈ ({68225,49152,46580}:Finset ℕ) := by
  rw [outerCap_eq]
  split_ifs <;> simp

theorem outerCap_bounds (r : ℕ) : 0 < outerCap r ∧ outerCap r ≤ 68225 := by
  rw [outerCap_eq]
  split_ifs <;> decide

theorem outerRatio (r a : ℕ) (ha : r+a < N) :
    ratio (outerCap (r+a)) a ≤
      (1 + ((unitCost r a - 1)/10^12)) * down (outerCap (r+a)) 96 a := by
  have hwidth {M J C : ℕ} (h : ProductWidth M 96 J C) (ha : a < J) :
      ratio M a ≤ factor C * down M 96 a := by
    simpa using (h (fun _ : Fin 1 => a) (by simpa using ha)).2
  rw [unitCost,ite_eq_left ha]
  split
  · rename_i hm
    obtain ⟨h0,h1⟩ := outerCap_bounds (r+a)
    rw [ratio_eq_one h0 h1 hm,down_initial _ _ _ hm]
    norm_num
  rw [outerCap_eq]
  split
  · convert hwidth topOuterWidth (by omega) using 2
    norm_num [factor]
  split
  · convert hwidth midOuterWidth (by omega) using 2
    norm_num [factor]
  · convert hwidth endOuterWidth ((Nat.le_add_left a r).trans_lt ha) using 2
    norm_num [factor]

theorem unitCost_ge_one {r a : ℕ} (ha : r+a < N) : 1 ≤ unitCost r a := by
  rw [unitCost,ite_eq_left ha]
  split_ifs <;> norm_num

theorem ratio_abs_error {D R G U Y : ℝ} (hl : D ≤ R) (hG : 0 ≤ G)
    (hu : 1 ≤ U) (hr : R ≤ (1 + (U-1)/10^12) * D) (hw : |Y-D*G| ≤ R*G/10^12) :
    |R*G-Y| ≤ R*G*(U/10^12) := by
  have hrg := mul_le_mul_of_nonneg_right hr hG
  have hlg := mul_le_mul_of_nonneg_right hl hG
  have hu' := mul_le_mul_of_nonneg_right hlg (sub_nonneg.mpr hu)
  obtain ⟨hw1,hw2⟩ := abs_le.mp hw
  rw [abs_le]
  constructor <;> linarith only [hrg,hlg,hu',hw1,hw2]

theorem FiberApprox.error {W : FiberWeight} (h : FiberApprox W)
    {r a : ℕ} (ha : r+a < N) :
    |capMass (outerCap (r+a)) a * g a - (trialMesh:ℝ) * W (outerCap (r+a)) a| ≤
      capMass (outerCap (r+a)) a * g a * (unitCost r a / 10^12) := by
  let M := outerCap (r+a)
  obtain ⟨h0,h1⟩ := outerCap_bounds (r+a)
  have he := ratio_abs_error (down_le h0 h1 96 a) (ProfileInt.g_nonneg a)
    (unitCost_ge_one ha) (outerRatio _ _ ha)
    (h M (outerCap_mem _) _ ((Nat.le_add_left _ _).trans_lt ha))
  have hm : (trialMesh:ℝ) * ratio M a = capMass M a := by
    rw [ratio,mul_div_cancel₀ _ mesh_pos.ne']
  have hh := mul_le_mul_of_nonneg_left he mesh_pos.le
  rw [← abs_of_nonneg mesh_pos.le,← abs_mul,mul_sub,← mul_assoc,hm,abs_of_nonneg mesh_pos.le,
    ← mul_assoc,← mul_assoc,hm] at hh
  exact hh

end
end Physical186
end

section
open PrimeGap186 Finset
open scoped Classical

namespace Physical186
noncomputable section

theorem sum_shift_indicator_le (A B n r : ℕ) (x : ℝ) :
    (∑ a ∈ range n, if r+a ∈ Ico A B then x^2 else 0) ≤ ((B-A:ℕ):ℝ) * x^2 := by
  let F := (range n).filter (fun a => r+a ∈ Ico A B)
  have hF : F.card ≤ (Ico A B).card :=
    card_le_card_of_injOn (fun a => r+a)
      (fun _ ha => (mem_filter.mp ha).2) (fun _ _ _ _ h => Nat.add_left_cancel h)
  rw [Nat.card_Ico] at hF
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF) (sq_nonneg _)

def gapCharge (A B r a : ℕ) (x : ℝ) := if r+a ∈ Ico A B then x^2 else 0

theorem gapCharge_nonneg (A B r a : ℕ) (x : ℝ) : 0 ≤ gapCharge A B r a x := by
  unfold gapCharge
  split <;> [exact sq_nonneg _;exact le_rfl]

theorem unitCost_sq_le (r a : ℕ) :
    unitCost r a ^ 2 ≤ 1 +
      gapCharge 68225 89197 r a 71 + gapCharge 89197 95599 r a 689 +
      gapCharge 95599 N r a 1152 := by
  have ha := gapCharge_nonneg 68225 89197 r a 71
  have hb := gapCharge_nonneg 89197 95599 r a 689
  have hc := gapCharge_nonneg 95599 N r a 1152
  rw [unitCost]
  split
  · split
    · linarith
    · rename_i hn
      rw [outerCap_eq] at hn
      split
      · rename_i hx
        rw [ite_eq_left hx] at hn
        have he : r+a ∈ Ico 68225 89197 := mem_Ico.mpr (by omega)
        unfold gapCharge at ha
        rw [ite_eq_left he] at ha
        have eq : gapCharge 68225 89197 r a 71 = 71^2 := ite_eq_left he
        linarith only [eq,hb,hc]
      · rename_i hx
        rw [ite_eq_right hx] at hn
        split
        · rename_i hy
          have eq : gapCharge 89197 95599 r a 689 = 689^2 :=
            ite_eq_left (mem_Ico.mpr (by omega))
          linarith only [eq,ha,hc]
        · have eq : gapCharge 95599 N r a 1152 = 1152^2 :=
            ite_eq_left (mem_Ico.mpr (by omega))
          linarith only [eq,ha,hb]
  · linarith

theorem unitCost_sum (r : ℕ) :
    ∑ a ∈ range N, unitCost r a ^ 2 ≤ 98264 + 20972*71^2 + 6402*689^2 + 2665*1152^2 := by
  refine (sum_le_sum (s := range N) (fun a _ => unitCost_sq_le r a)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,mul_one]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · norm_num [N]
  · exact (sum_shift_indicator_le 68225 89197 N r 71).trans_eq (by norm_num [N])
  · exact (sum_shift_indicator_le 89197 95599 N r 689).trans_eq (by norm_num [N])
  · exact (sum_shift_indicator_le 95599 N N r 1152).trans_eq (by norm_num [N])

def errCharge (r a : ℕ) := capMass (outerCap (r+a)) a * (unitCost r a / 10^12)^2

theorem errCharge_nonneg (r a : ℕ) : 0 ≤ errCharge r a :=
  mul_nonneg (capMass_nonneg _ _) (sq_nonneg _)

theorem errCharge_sum (r : ℕ) :
    ∑ a ∈ range N, errCharge r a ≤ 8 / 10^20 := by
  have hm (a : ℕ) : capMass (outerCap (r+a)) a ≤ (trialMesh:ℝ) := by
    obtain ⟨hp,ht⟩ := outerCap_bounds (r+a)
    exact capMass_le_mesh _ _ hp ht
  refine (sum_le_sum (s := range N) (fun a _ =>
    mul_le_mul_of_nonneg_right (hm a) (sq_nonneg (unitCost r a / 10^12)))).trans ?_
  simp only [← mul_sum,div_pow,← sum_div]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (unitCost_sum r) (show (0:ℝ) ≤ (10^12)^2 by norm_num))
    mesh_pos.le).trans ?_
  norm_num [trialMesh]

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical

namespace Physical186
noncomputable section

def energy (Y : Face) : ℝ :=
  ∫ X : Config, trialStepFunction ((0:Fin 40).insertNth X Y) ^ 2 ∂trialPhysicalMeasure

theorem energy_nonneg (Y : Face) : 0 ≤ energy Y :=
  integral_nonneg (fun _ => sq_nonneg _)

def trueTerm (Y : Face) (a : ℕ) :=
  let j := coords Y
  if total j + a < N ∧ fits (outerCap (total j + a)) Y
  then profile j * (g a * extraBody j a) else 0

def energyTerm (Y : Face) (a : ℕ) :=
  capMass (outerCap (total (coords Y)+a)) a * trueTerm Y a ^ 2

theorem energyTerm_nonneg (Y : Face) (a : ℕ) : 0 ≤ energyTerm Y a :=
  mul_nonneg (capMass_nonneg _ _) (sq_nonneg _)

theorem energy_eq (Y : Face) : energy Y = ∑ a ∈ range N, energyTerm Y a := by
  let c (a : ℕ) := outerCap (total (coords Y) + a)
  have he (X : Config) : trialStepFunction ((0:Fin 40).insertNth X Y)^2 =
      if trialCellIndex X < N ∧ below (c (trialCellIndex X)) X
        then trueTerm Y (trialCellIndex X)^2 else 0 := by
    rw [step_insert]
    dsimp only [c,trueTerm]
    by_cases ht : total (coords Y) + trialCellIndex X < N
    · have : trialCellIndex X < N := (Nat.le_add_left _ _).trans_lt ht
      simp only [ht,this,true_and]
      by_cases hc : below (c (trialCellIndex X)) X <;> simp [c] at hc <;> simp [hc]
    · simp [ht]
  rw [energy]
  simp_rw [he]
  exact integral_one N c (fun a => trueTerm Y a ^ 2)

theorem step_sq_integrable :
    Integrable (fun X : Fin 40 → Config => trialStepFunction X ^ 2) (productLaw 40) := by
  have he (X : Fin 40 → Config) :
      trialStepFunction X ^ 2 = radial N outerCap (fun j => (profile j * body j) ^ 2) X := by
    rw [step_repr]
    unfold radial
    split <;> simp
  simp_rw [he]
  exact radial_integrable _ _ _

theorem energy_integrable_eq :
    Integrable energy (productLaw 39) ∧
      (∫ Y, energy Y ∂productLaw 39) =
        ∫ X : Fin 40 → Config, trialStepFunction X^2 ∂productLaw 40 := by
  let ins : (Config × Face) ≃ᵐ (Fin 40 → Config) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 40 => Config) 0).symm
  have hp : MeasurePreserving ins (trialPhysicalMeasure.prod (productLaw 39)) (productLaw 40) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 40 => trialPhysicalMeasure) 0).symm
  let f := fun X : Fin 40 → Config => trialStepFunction X ^ 2
  have hi : Integrable (f ∘ ins) (trialPhysicalMeasure.prod (productLaw 39)) :=
    hp.integrable_comp_of_integrable step_sq_integrable
  exact ⟨hi.integral_prod_right,(integral_prod_symm _ hi).symm.trans (hp.integral_comp' f)⟩

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical

namespace Physical186
noncomputable section

def diffTerm (W : FiberWeight) (Y : Face) (a : ℕ) :=
  let j := coords Y
  let M := outerCap (total j + a)
  if total j + a < N ∧ fits M Y
  then (capMass M a * g a - (trialMesh:ℝ) * W M a) * (profile j * extraBody j a) else 0

theorem marginal_diff (W : FiberWeight) (Y : Face) :
    trialMarginal 0 Y - newMarginal W Y = ∑ a ∈ range N, diffTerm W Y a := by
  rw [marginal_cells,newMarginal_sum,← mul_sub,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro a _
  dsimp only [diffTerm,erasedTerm]
  split <;> ring

theorem diffTerm_sq {W : FiberWeight} (hw : FiberApprox W) (Y : Face) (a : ℕ) :
    diffTerm W Y a ^ 2 ≤ errCharge (total (coords Y)) a * energyTerm Y a := by
  unfold diffTerm
  dsimp only
  split
  · rename_i h
    rw [energyTerm,trueTerm,errCharge]
    rw [ite_eq_left h,mul_pow]
    have he := pow_le_pow_left₀ (abs_nonneg _) (hw.error h.1) 2
    rw [sq_abs] at he
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (errCharge_nonneg _ _) (energyTerm_nonneg _ _)

theorem marginal_diff_sq {W : FiberWeight} (hw : FiberApprox W) (Y : Face) :
    (trialMarginal 0 Y - newMarginal W Y)^2 ≤ 8 / 10^20 * energy Y := by
  rw [marginal_diff]
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (range N)
    (fun a _ => errCharge_nonneg (total (coords Y)) a)
    (fun a _ => energyTerm_nonneg Y a) (fun a _ => diffTerm_sq hw Y a)
  rw [← energy_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (errCharge_sum _) (energy_nonneg _))

theorem scalar_lower (p q : ℝ) :
    (1 - 1 / 10^9) * q^2 - (10:ℝ)^9 * (p-q)^2 ≤ p^2 := by
  have h := sq_nonneg (q + 10^9 * (p-q))
  linarith only [h,sq_nonneg (p-q)]

theorem scalar_upper (p q : ℝ) :
    p^2 ≤ (1 + 1 / 10^9) * q^2 + ((10:ℝ)^9+1) * (p-q)^2 := by
  have h := sq_nonneg (q - 10^9 * (p-q))
  linarith only [h]

theorem scalar_transfer {p q e : ℝ} (he : (p-q)^2 ≤ 8 / 10^20 * e) :
    (1 - 1/10^9) * q^2 - (81/10^12)*e ≤ p^2 ∧
    p^2 ≤ (1 + 1/10^9) * q^2 + (81/10^12)*e := by
  constructor <;> linarith only [scalar_lower p q,scalar_upper p q,he,sq_nonneg (p-q)]

theorem gate_transfer {W : FiberWeight} (hw : FiberApprox W)
    (b : ℕ) (c : ℕ → ℕ) (Y : Face) :
    (1-1/10^9) * (gate b c Y * newMarginal W Y ^ 2) - 81/10^12 * energy Y ≤
      gate b c Y * trialMarginal 0 Y ^ 2 ∧
    gate b c Y * trialMarginal 0 Y ^ 2 ≤
      (1+1/10^9) * (gate b c Y * newMarginal W Y ^ 2) + 81/10^12 * energy Y := by
  have h0 : 0 ≤ 81/10^12 * energy Y := mul_nonneg (by norm_num) (energy_nonneg _)
  have hh := scalar_transfer (marginal_diff_sq hw Y)
  rw [gate_eq]
  split
  · simpa only [one_mul] using hh
  · simp only [zero_mul,mul_zero,zero_add,zero_sub]
    exact ⟨neg_nonpos.mpr h0,h0⟩

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical

namespace Physical186
noncomputable section

theorem cells_transfer {W : FiberWeight} (hw : FiberApprox W) (b : ℕ) (c : ℕ → ℕ) :
    (1-1/10^9)*newCells W b c - 81/10^12 * (∫ Y, energy Y ∂productLaw 39) ≤ faceCells b c ∧
    faceCells b c ≤ (1+1/10^9)*newCells W b c + 81/10^12 * (∫ Y, energy Y ∂productLaw 39) := by
  have hi := energy_integrable_eq.1.const_mul (81/10^12)
  have hl := (newGate_integrable W b c).const_mul (1-1/10^9)
  have hu := (newGate_integrable W b c).const_mul (1+1/10^9)
  have ht := gate_integrable b c 0
  have lo := integral_mono (hl.sub hi) ht (fun Y => (gate_transfer hw b c Y).1)
  have up := integral_mono ht (hu.add hi) (fun Y => (gate_transfer hw b c Y).2)
  simp only [Pi.sub_apply] at lo
  simp only [Pi.add_apply] at up
  rw [integral_sub hl hi,integral_const_mul,integral_const_mul,newGate_integral,gate_integral] at lo
  rw [integral_add hu hi,integral_const_mul,integral_const_mul,newGate_integral,gate_integral] at up
  exact ⟨lo,up⟩

private theorem combine_gate_transfer {a b c A B C I Z : ℝ}
    (ha : (1-1/10^9)*a - 81/10^12 * I ≤ A)
    (hb : (1-1/10^9)*b - 81/10^12 * I ≤ B)
    (hc : C ≤ (1+1/10^9)*c + 81/10^12 * I)
    (hz : 0 ≤ Z) (hi : I / Z ≤ Imax) :
    40 * ((1-1/10^9)*((1-2479900401/2500000000+843183/1000000000)*a +
      (2479900401/2500000000)*b) - (1+1/10^9)*(843183/1000000000)*c) / Z - 80/10^24 ≤
      40 * ((1-2479900401/2500000000+843183/1000000000)*A + (2479900401/2500000000)*B -
        (843183/1000000000)*C) / Z := by
  let x := 40 * ((1-1/10^9)*((1-2479900401/2500000000+843183/1000000000)*a +
      (2479900401/2500000000)*b) - (1+1/10^9)*(843183/1000000000)*c)
  let y := 40 * ((1-2479900401/2500000000+843183/1000000000)*A +
      (2479900401/2500000000)*B - (843183/1000000000)*C)
  let k : ℝ := 40*(1+2*843183/1000000000)*(81/10^12)
  have he : x-y ≤ k*I := by unfold x y k;linarith only [ha,hb,hc]
  have hk : 0 ≤ k := by norm_num [k]
  have hk' : k*Imax ≤ 80/10^24 := by norm_num [k,Imax]
  have h := div_le_div_of_nonneg_right he hz
  rw [sub_div,mul_div_assoc k I Z] at h
  have hh := h.trans ((mul_le_mul_of_nonneg_left hi hk).trans hk')
  exact sub_le_comm.mp hh

theorem j_transfer {W : FiberWeight} (hW : FiberApprox W) (hI : trialIH ≤ Imax) :
    40 * ((1-1/10^9)*((1-2479900401/2500000000+843183/1000000000)*newCells W 89525 baseCap +
      (2479900401/2500000000)*newCells W 89915 enlargedCap) -
      (1+1/10^9)*(843183/1000000000)*newCells W N fullCap) /
      trialPhysicalNormalizer - 80/10^24 ≤ trialJLambdaH := by
  rw [trialJLambdaH_eq_cells]
  refine combine_gate_transfer (cells_transfer hW _ _).1 (cells_transfer hW _ _).1
    (cells_transfer hW _ _).2 normalizer_nonneg ?_
  rw [energy_integrable_eq.2]
  exact hI

end
end Physical186
end

section
open PrimeGap186 Finset
open scoped Classical

namespace Physical186
noncomputable section
open DickmanNat

variable (W : FiberWeight)

def S (M a b : ℕ) (s : Fin 3) :=
  (40 * (trialMesh:ℝ) / (trialProfileNormalizer:ℝ)) *
    ∑ j : Grid N 39, if a ≤ total (natGrid j) ∧ total (natGrid j) < b then
      (∏ i, kernel M (j i)) * (newPrefix W (natGrid j) s / (trialMesh:ℝ))^2 else 0

def gateCoreLo (stop : ℕ) :=
  S W 68225 0 stop 0 + S W 49152 0 stop 1 - factor 1151 * S W 49152 0 stop 0 +
    S W 46580 0 stop 2 - factor 1151 * S W 46580 0 stop 1

def gateCoreHi (stop : ℕ) :=
  factor 1151 * S W 68225 0 stop 0 + factor 1151 * S W 49152 0 stop 1 -
    S W 49152 0 stop 0 + factor 1151 * S W 46580 0 stop 2 - S W 46580 0 stop 1

def baseLo := gateCoreLo W 84931 + S W 44781 84931 87195 2 + S W 35265 87195 89525 2

def plusLo := gateCoreLo W 85162 + S W 44976 85162 87250 2 + S W 35419 87250 89915 2

def fullHi := gateCoreHi W N

def jValue :=
  (1-1/10^9) * ((1-2479900401/2500000000+843183/1000000000)*baseLo W +
    (2479900401/2500000000)*plusLo W) - (1+1/10^9)*(843183/1000000000)*fullHi W -
    80/10^24

def trueS (M a b : ℕ) (s : Fin 3) :=
  40 * (∑ j : Grid N 39, if a ≤ total (natGrid j) ∧ total (natGrid j) < b then
      (∏ i, capMass M (j i)) * (profile (natGrid j)*newPrefix W (natGrid j) s)^2 else 0) /
    trialPhysicalNormalizer

def quadScale (s : Fin 3) (j : FaceGrid) :=
  40 * (profile j * newPrefix W j s)^2 / ((trialMesh:ℝ) * (trialProfileNormalizer:ℝ)^40)

theorem quadScale_nonneg (s : Fin 3) (j : FaceGrid) : 0 ≤ quadScale W s j :=
  div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg mesh_pos.le (Even.pow_nonneg (by decide : Even 40) _))

theorem trueS_eq (M a b : ℕ) (s : Fin 3) :
    trueS W M a b s = ∑ j : Grid N 39, if a ≤ total (natGrid j) ∧ total (natGrid j) < b then
      (∏ i, ratio M (j i)) * quadScale W s (natGrid j) else 0 := by
  rw [trueS,mul_sum,sum_div]
  refine sum_congr rfl ?_
  intro j _
  split
  · simp only [ratio,quadScale,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
      trialPhysicalNormalizer,mul_pow]
    rw [div_mul_div_comm]
    ring
  · rw [mul_zero,zero_div]

theorem S_eq (M a b : ℕ) (s : Fin 3) :
    S W M a b s = ∑ j : Grid N 39, if a ≤ total (natGrid j) ∧ total (natGrid j) < b then
      (∏ i, down M 96 (j i)) * quadScale W s (natGrid j) else 0 := by
  rw [S,mul_sum]
  refine sum_congr rfl ?_
  intro j _
  split
  · simp only [kernel,quadScale,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
      prod_mul_distrib,prod_pow,profile,natGrid,mul_pow,div_pow]
    rw [div_mul_div_comm,div_mul_div_comm]
    have he := mesh_pos.ne'
    by_cases hz : (trialProfileNormalizer:ℝ) = 0
    · simp [hz]
    field_simp
  · rw [mul_zero]

end
end Physical186
end

section
open PrimeGap186 Finset
open scoped Classical

namespace Physical186
noncomputable section
open DickmanNat

variable (W : FiberWeight) {M a b J K : ℕ} {s : Fin 3}

theorem S_nonneg (M a b : ℕ) (s : Fin 3) : 0 ≤ S W M a b s := by
  rw [S_eq]
  refine sum_nonneg ?_
  intro j _
  split
  · exact mul_nonneg (prod_nonneg fun _ _ => down_nonneg _ _ _) (quadScale_nonneg _ _ _)
  · exact le_rfl

theorem S_le_trueS (hM : 0 < M) (ht : M ≤ 68225) (a b : ℕ) (s : Fin 3) :
    S W M a b s ≤ trueS W M a b s := by
  rw [S_eq,trueS_eq]
  refine sum_le_sum ?_
  intro j _
  split
  · exact mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun _ _ => down_nonneg _ _ _) (fun _ _ => down_le hM ht 96 _))
      (quadScale_nonneg _ _ _)
  · exact le_rfl

theorem trueS_le (h : ProductWidth M 96 J K) (hk : K ≤ 1151)
    (hz : ∀ j : FaceGrid, J ≤ total j → total j < b → newPrefix W j s = 0) :
    trueS W M a b s ≤ factor 1151 * S W M a b s := by
  rw [S_eq,trueS_eq,mul_sum]
  refine sum_le_sum ?_
  intro j _
  split
  · rename_i hj
    by_cases hj' : total (natGrid j) < J
    · have he := (h (natGrid j) hj').2
      have hf : factor K ≤ factor 1151 := by
        rw [factor,factor]
        exact div_le_div_of_nonneg_right
          (add_le_add le_rfl (Nat.cast_le.mpr hk)) (by norm_num)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he.trans
        (mul_le_mul_of_nonneg_right hf (prod_nonneg fun _ _ => down_nonneg _ _ _)))
        (quadScale_nonneg _ _ _)
    · simp only [quadScale,hz (natGrid j) (not_lt.mp hj') hj.2,mul_zero,zero_pow
        (by decide : 2 ≠ 0),zero_div,le_refl]
  · exact (mul_zero _).symm.le

theorem prefix_one_vanish (j : FaceGrid) (hj : 95599 ≤ total j) (s : Fin 3)
    (hs : s ≤ 1) : newPrefix W j s = 0 := by
  apply sum_eq_zero
  intro v _
  split
  · rename_i hv
    rw [newFiber_sum]
    refine sum_eq_zero ?_
    intro i _
    have he : shell (total j+i) = 2 :=
      by simp [shell,show ¬ total j+i ≤ 89196 by omega,show ¬ total j+i ≤ 95598 by omega]
    refine ite_eq_right ?_
    intro h
    exact (show ¬ (2:Fin 3) ≤ 1 by decide) ((he.symm.trans h.2).le.trans (hv.trans hs))
  · rfl

theorem prefix_zero_vanish (j : FaceGrid) (hj : 89197 ≤ total j) : newPrefix W j 0 = 0 := by
  apply sum_eq_zero
  intro v _
  split
  · rename_i hv
    rw [newFiber_sum]
    refine sum_eq_zero ?_
    intro i _
    have he : shell (total j+i) ≠ 0 := by
      rw [shell,ite_eq_right (show ¬ total j+i ≤ 89196 by omega)]
      split <;> decide
    exact ite_eq_right fun h => he (h.2.trans (le_antisymm hv (Fin.zero_le _)))
  · rfl

def gateCoreTrue (stop : ℕ) :=
  trueS W 68225 0 stop 0 + trueS W 49152 0 stop 1 - trueS W 49152 0 stop 0 +
    trueS W 46580 0 stop 2 - trueS W 46580 0 stop 1

theorem gate_core_lo (b : ℕ) (hb : b ≤ N) : gateCoreLo W b ≤ gateCoreTrue W b := by
  unfold gateCoreLo gateCoreTrue
  refine sub_le_sub (add_le_add (sub_le_sub (add_le_add ?_ ?_) ?_) ?_) ?_
  · exact S_le_trueS _ (by decide) (by decide) _ _ _
  · exact S_le_trueS _ (by decide) (by decide) _ _ _
  · exact trueS_le _ midOuterWidth (by decide) (fun j hj _ => prefix_one_vanish W j hj _ (by decide))
  · exact S_le_trueS _ (by decide) (by decide) _ _ _
  · exact trueS_le _ endOuterWidth (by decide) (fun _ h h' => False.elim ((h'.trans_le hb).not_ge h))

theorem gate_core_hi : gateCoreTrue W N ≤ gateCoreHi W N := by
  unfold gateCoreTrue gateCoreHi
  refine sub_le_sub (add_le_add (sub_le_sub (add_le_add ?_ ?_) ?_) ?_) ?_
  · exact trueS_le _ topOuterWidth (by decide) (fun j hj _ => prefix_zero_vanish W j hj)
  · exact trueS_le _ midOuterWidth (by decide) (fun j hj _ => prefix_one_vanish W j hj _ le_rfl)
  · exact S_le_trueS _ (by decide) (by decide) _ _ _
  · exact trueS_le _ endOuterWidth (by decide) (fun _ h h' => False.elim (h'.not_ge h))
  · exact S_le_trueS _ (by decide) (by decide) _ _ _

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical

namespace Physical186
noncomputable section

variable (W : FiberWeight) {M a b : ℕ}

def segSq (M a b : ℕ) (s : Fin 3) (Y : Face) :=
  if a ≤ total (coords Y) ∧ total (coords Y) < b then
    flag M Y * (profile (coords Y) * newPrefix W (coords Y) s)^2 else 0

theorem segSq_radial (M a : ℕ) (hb : b ≤ N) (s : Fin 3) :
    segSq W M a b s = radial N (fun _ => M) (fun j =>
      if a ≤ total j ∧ total j < b then (profile j * newPrefix W j s)^2 else 0) := by
  funext Y
  rw [segSq,radial,flag]
  by_cases h : a ≤ total (coords Y) ∧ total (coords Y) < b
  · simp only [h,h.2.trans_le hb,true_and,ite_true]
    split <;> simp
  · simp [h]

theorem segSq_int (M a : ℕ) (hb : b ≤ N) (s : Fin 3) :
    Integrable (segSq W M a b s) (productLaw 39) := by
  rw [segSq_radial _ _ _ hb]
  exact radial_integrable _ _ _

theorem segSq_trueS (M a : ℕ) (hb : b ≤ N) (s : Fin 3) :
    40 * (∫ Y, segSq W M a b s Y ∂productLaw 39) / trialPhysicalNormalizer =
      trueS W M a b s := by
  rw [segSq_radial _ _ _ hb,radial_integral,cellSum,trueS]
  refine congrArg (fun x : ℝ => 40 * x / trialPhysicalNormalizer) (sum_congr rfl ?_)
  intro j _
  by_cases h : a ≤ total (natGrid j) ∧ total (natGrid j) < b
  · simp [h,h.2.trans_le hb]
  · simp [h]

theorem full_expansion (Y : Face) :
    newMarginal W Y ^ 2 =
      flag 68225 Y * (profile (coords Y) * newPrefix W (coords Y) 0)^2 +
      flag 49152 Y * (profile (coords Y) * newPrefix W (coords Y) 1)^2 -
      flag 49152 Y * (profile (coords Y) * newPrefix W (coords Y) 0)^2 +
      flag 46580 Y * (profile (coords Y) * newPrefix W (coords Y) 2)^2 -
      flag 46580 Y * (profile (coords Y) * newPrefix W (coords Y) 1)^2 := by
  rw [newMarginal_square]
  simp only [Fin.sum_univ_three,newDelta,newPrefix,
    show ceiling 0 = 68225 by rfl, show ceiling 1 = 49152 by rfl,show ceiling 2 = 46580 by rfl]
  norm_num only [show (0:Fin 3) ≤ 0 by decide, show (0:Fin 3) ≤ 1 by decide,
    show (0:Fin 3) ≤ 2 by decide, show ¬ (1:Fin 3) ≤ 0 by decide,
    show (1:Fin 3) ≤ 1 by decide, show (1:Fin 3) ≤ 2 by decide,
    show ¬ (2:Fin 3) ≤ 0 by decide, show ¬ (2:Fin 3) ≤ 1 by decide,
    show (2:Fin 3) ≤ 2 by decide,ite_true,ite_false,add_zero]
  ring

theorem segSq_core (b : ℕ) (Y : Face) :
    gate b fullCap Y * newMarginal W Y ^ 2 =
      segSq W 68225 0 b 0 Y + segSq W 49152 0 b 1 Y - segSq W 49152 0 b 0 Y +
      segSq W 46580 0 b 2 Y - segSq W 46580 0 b 1 Y := by
  simp only [segSq,gate,fullCap,Nat.zero_le,true_and]
  split
  · rw [full_expansion]
    simp only [mul_add,mul_sub,← mul_assoc]
    rw [mul_comm (flag 68225 Y) (flag 49152 Y),mul_comm (flag 68225 Y) (flag 46580 Y),
      flag_mul le_rfl,flag_mul (by decide : 49152 ≤ 68225),flag_mul (by decide : 46580 ≤ 68225)]
  · simp

theorem core_eq (hb : b ≤ N) :
    40 * newCells W b fullCap / trialPhysicalNormalizer = gateCoreTrue W b := by
  have h1 := segSq_int W 68225 0 hb 0
  have h2 := segSq_int W 49152 0 hb 1
  have h3 := segSq_int W 49152 0 hb 0
  have h4 := segSq_int W 46580 0 hb 2
  have h5 := segSq_int W 46580 0 hb 1
  rw [← newGate_integral]
  simp_rw [segSq_core]
  have h12 : Integrable (fun Y => segSq W 68225 0 b 0 Y + segSq W 49152 0 b 1 Y)
      (productLaw 39) := h1.add h2
  have h123 := h12.sub' h3
  have h1234 : Integrable (fun Y => segSq W 68225 0 b 0 Y + segSq W 49152 0 b 1 Y -
      segSq W 49152 0 b 0 Y + segSq W 46580 0 b 2 Y) (productLaw 39) := h123.add h4
  rw [integral_sub h1234 h5,integral_add h123 h4,integral_sub h12 h3,integral_add h1 h2]
  simp only [gateCoreTrue,mul_add,mul_sub,add_div,sub_div,segSq_trueS W _ _ hb]

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical

namespace Physical186
noncomputable section

variable (W : FiberWeight)

theorem below_full (M : ℕ) (hM : M ≤ 46580) (Y : Face) :
    flag M Y * newMarginal W Y ^ 2 =
      flag M Y * (profile (coords Y) * newPrefix W (coords Y) 2)^2 := by
  have h1 : M ≤ 49152 := by omega
  have h2 : M ≤ 68225 := by omega
  rw [full_expansion]
  simp only [mul_add,mul_sub,← mul_assoc,flag_mul hM,flag_mul h1,flag_mul h2]
  ring

theorem gate_segments {a b n M L : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (hM : M ≤ 46580) (hL : L ≤ 46580)
    {c : ℕ → ℕ} (hc : ∀ r, c r = if r < a then 68225 else if r < b then M else L)
    (Y : Face) :
    gate n c Y * newMarginal W Y ^ 2 =
      gate a fullCap Y * newMarginal W Y ^ 2 +
      segSq W M a b 2 Y + segSq W L b n 2 Y := by
  let r := total (coords Y)
  simp only [gate,segSq,hc,fullCap]
  by_cases ha : r < a
  · have h1 := ha.trans_le hab
    have h2 := h1.trans_le hbn
    simp only [← show r = total (coords Y) from rfl,ha,h1,h2,ite_true,ha.not_ge,h1.not_ge,
      false_and,ite_false,add_zero]
  · by_cases hb : r < b
    · have h2 := hb.trans_le hbn
      simp only [← show r = total (coords Y) from rfl,ha,hb,h2,ite_true,not_lt.mp ha,hb.not_ge,
        false_and,true_and,ite_false,zero_mul,zero_add,add_zero]
      exact below_full W M hM Y
    · by_cases hn : r < n
      · simp only [← show r = total (coords Y) from rfl,ha,hb,hn,ite_true,not_lt.mp hb,
          and_false,true_and,ite_false,zero_mul,zero_add]
        exact below_full W L hL Y
      · simp [← show r = total (coords Y) from rfl,ha,hb,hn]

theorem gate_decompose {a b n M L : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (hn : n ≤ N)
    (hM : M ≤ 46580) (hL : L ≤ 46580)
    {c : ℕ → ℕ} (hc : ∀ r, c r = if r < a then 68225 else if r < b then M else L) :
    40 * newCells W n c / trialPhysicalNormalizer =
      gateCoreTrue W a + trueS W M a b 2 + trueS W L b n 2 := by
  have hi := newGate_integrable W a fullCap
  have hj := segSq_int W M a (hbn.trans hn) 2
  have hk := segSq_int W L b hn 2
  have hij : Integrable (fun Y => gate a fullCap Y * newMarginal W Y ^ 2 +
      segSq W M a b 2 Y) (productLaw 39) := hi.add hj
  rw [← newGate_integral]
  simp_rw [gate_segments W hab hbn hM hL hc]
  rw [integral_add hij hk,integral_add hi hj,newGate_integral]
  simp only [mul_add,add_div,segSq_trueS W M a (hbn.trans hn),segSq_trueS W L b hn,
    core_eq W (hab.trans (hbn.trans hn))]

theorem base_le : baseLo W ≤ 40 * newCells W 89525 baseCap / trialPhysicalNormalizer := by
  have he : ∀ r, baseCap r = if r < 84931 then 68225 else if r < 87195 then 44781 else 35265 := by
    intro r
    simp only [baseCap,show (84931:ℕ) = 84930+1 by rfl,show (87195:ℕ) = 87194+1 by rfl,
      Nat.lt_succ_iff]
  rw [gate_decompose W (by decide) (by decide) (by decide) (by decide) (by decide) he,baseLo]
  exact add_le_add (add_le_add (gate_core_lo W _ (by decide))
    (S_le_trueS _ (by decide) (by decide) _ _ _)) (S_le_trueS _ (by decide) (by decide) _ _ _)

theorem plus_le : plusLo W ≤ 40 * newCells W 89915 enlargedCap / trialPhysicalNormalizer := by
  have he : ∀ r, enlargedCap r = if r < 85162 then 68225 else if r < 87250 then 44976 else 35419 := by
    intro r
    simp only [enlargedCap,show (85162:ℕ) = 85161+1 by rfl,show (87250:ℕ) = 87249+1 by rfl,
      Nat.lt_succ_iff]
  rw [gate_decompose W (by decide) (by decide) (by decide) (by decide) (by decide) he,plusLo]
  exact add_le_add (add_le_add (gate_core_lo W _ (by decide))
    (S_le_trueS _ (by decide) (by decide) _ _ _)) (S_le_trueS _ (by decide) (by decide) _ _ _)

theorem full_le : 40 * newCells W N fullCap / trialPhysicalNormalizer ≤ fullHi W := by
  rw [core_eq W le_rfl]
  exact gate_core_hi W

end
end Physical186
end

section
open PrimeGap186

namespace Physical186

theorem j_lower {W : FiberWeight} (hW : FiberApprox W) (hI : trialIH ≤ Imax) :
    jValue W ≤ trialJLambdaH := by
  refine le_trans ?_ (j_transfer hW hI)
  have he := base_le W
  have hp := plus_le W
  have hf := full_le W
  unfold jValue
  linear_combination (1-(1:ℝ)/10^9)*(1-2479900401/2500000000+843183/1000000000)*he +
    (1-(1:ℝ)/10^9)*(2479900401/2500000000)*hp + (1+(1:ℝ)/10^9)*(843183/1000000000)*hf

end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section
open DickmanNat PackedNat

variable (W : FiberWeight)

def signedRadial (s : Fin 3) (σ : Multiset ℕ) (r : ℕ) :=
  mergedWeight (squareForm (fun u => newPrefixCoeff W s r u / (trialMesh:ℝ))) σ

def sApprox (X : Multiset ℕ → ℕ) (a b : ℕ) (s : Fin 3) :=
  (40 * (trialMesh:ℝ) / (ProfileInt.zFixed:ℝ)) *
    ∑ σ ∈ trialMergedSignatures, ∑ r ∈ Ico a b, signedRadial W s σ r * (get 448 (X σ) r : ℝ)

def jAngular (M : ℕ) (σ : Multiset ℕ) (r : ℕ) :=
  (contracted 39 (inputSeries M) σ).coeff r

theorem prefix_div_sq (s : Fin 3) (j : FaceGrid) :
    (newPrefix W j s / (trialMesh:ℝ))^2 =
      pairForm (squareForm (fun u => newPrefixCoeff W s (total j) u / (trialMesh:ℝ))) j := by
  rw [newPrefix_dot,← dot_sq]
  refine congrArg (fun x : ℝ => x^2) ?_
  simp only [dot,sum_div]
  exact sum_congr rfl (fun _ _ => div_mul_eq_mul_div _ _ _ |>.symm)

theorem S_mixed (M a b : ℕ) (s : Fin 3) :
    S W M a b s = 40 * (trialMesh:ℝ) / (trialProfileNormalizer:ℝ) *
      ∑ r ∈ Ico a b, mixedWeight N 39 (fun i => kernel M i) r
        (squareForm (fun u => newPrefixCoeff W s r u / (trialMesh:ℝ))) := by
  rw [S]
  simp only [mixedWeight_eq,prefix_div_sq]
  rw [sum_comm (s := Ico a b)]
  refine congrArg (fun v : ℝ => 40 * (trialMesh:ℝ) / (trialProfileNormalizer:ℝ) * v)
    (sum_congr rfl ?_)
  intro j _
  rw [sum_ite_eq]
  exact if_congr mem_Ico.symm rfl rfl

theorem S_signed (M a b : ℕ) (s : Fin 3) :
    S W M a b s = 40 * (trialMesh:ℝ) / (trialProfileNormalizer:ℝ) *
      ∑ σ ∈ trialMergedSignatures, ∑ r ∈ Ico a b, signedRadial W s σ r * jAngular M σ r := by
  rw [S_mixed,sum_comm (s := trialMergedSignatures)]
  refine congrArg (fun v : ℝ => 40 * (trialMesh:ℝ) / (trialProfileNormalizer:ℝ) * v)
    (sum_congr rfl ?_)
  intro r _
  simp only [mixedWeight,mixedMoment_contracted,signedRadial,jAngular]
  exact sum_merged (squareForm (fun u => newPrefixCoeff W s r u / (trialMesh:ℝ)))
    (fun σ => (contracted 39 (inputSeries M) σ).coeff r)

def sigCost (σ : Multiset ℕ) := mergedWeight (squareForm (fun _ => 10^13)) σ

theorem sigCost_nonneg (σ : Multiset ℕ) : 0 ≤ sigCost σ := by
  unfold sigCost mergedWeight squareForm
  refine sum_nonneg ?_
  intro u _
  split <;> norm_num

theorem sigCost_total : (∑ σ ∈ trialMergedSignatures, sigCost σ) = 121 * 10^26 := by
  have he := sum_merged (squareForm (fun _ => 10^13)) (fun _ => 1)
  simp only [mul_one] at he
  unfold sigCost
  rw [← he]
  norm_num [squareForm,Basis]

theorem signedRadial_bound {r : ℕ} {s : Fin 3}
    (hw : ∀ u, |newPrefixCoeff W s r u / (trialMesh:ℝ)| ≤ 10^13) (σ : Multiset ℕ) :
    |signedRadial W s σ r| ≤ sigCost σ := by
  rw [signedRadial,sigCost,mergedWeight,mergedWeight]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro u _
  split
  · rw [squareForm,squareForm,abs_mul]
    exact mul_le_mul (hw u.1) (hw u.2) (abs_nonneg _) (by positivity)
  · exact abs_zero.le

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section
open DickmanNat PackedNat

theorem z_lower : 1900 ≤ ProfileInt.Z := by
  have hz := ProfileInt.z_bounds.2
  rw [ProfileInt.S_real,ProfileInt.zFixed_eq] at hz
  norm_num only [ProfileInt.zFixed,N,Nat.cast_ofNat] at hz
  linarith only [hz]

theorem z_bias_small : ProfileInt.bias ≤ 1 / 10^60 := by
  have hz := ProfileInt.z_bounds.2
  have hp := ProfileInt.Zup_real_pos
  rw [ProfileInt.bias,sub_le_comm,le_div_iff₀ hp]
  rw [ProfileInt.zFixed_eq] at hz ⊢
  norm_num only [ProfileInt.zFixed,N,Nat.cast_ofNat] at hz ⊢
  linarith only [hz]

def radialScale := 40 * (trialMesh:ℝ) / (trialProfileNormalizer:ℝ)

theorem radialScale_nonneg : 0 ≤ radialScale :=
  div_nonneg (mul_nonneg (by norm_num) mesh_pos.le) ProfileInt.Z_pos.le

theorem radialScale_le : radialScale ≤ 23 / 10^8 := by
  change 40 * (trialMesh:ℝ) / ProfileInt.Z ≤ _
  rw [div_le_iff₀ ProfileInt.Z_pos]
  change 40 * (trialMesh:ℝ) ≤ 23 / 10^8 * ProfileInt.Z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z_lower (by norm_num))
  norm_num [trialMesh]

def angularDigit (x r : ℕ) := (get 448 x r : ℝ) / 2^208

def angularRebased (x r : ℕ) := (1 - ProfileInt.bias) * angularDigit x r

theorem radial_rebase (x r : ℕ) (c : ℝ) :
    radialScale * (c * angularRebased x r) =
      40 * (trialMesh:ℝ) / (ProfileInt.zFixed:ℝ) * (c * (get 448 x r : ℝ)) := by
  have hz := ProfileInt.Z_pos
  have hp := ProfileInt.Zup_real_pos
  rw [radialScale,angularRebased,angularDigit,ProfileInt.bias,sub_sub_cancel,
    ← ProfileInt.zFixed_eq,ProfileInt.S_real]
  change 40 * (trialMesh:ℝ) / ProfileInt.Z *
    (c * (2^208 * ProfileInt.Z / (ProfileInt.Zup:ℝ) * ((get 448 x r:ℝ) / 2^208))) = _
  field_simp

theorem sApprox_rebase (W : FiberWeight) (X : Multiset ℕ → ℕ) (a b : ℕ) (s : Fin 3) :
    sApprox W X a b s = radialScale *
      ∑ σ ∈ trialMergedSignatures, ∑ r ∈ Ico a b,
        signedRadial W s σ r * angularRebased (X σ) r := by
  simp only [sApprox,mul_sum,radial_rebase]

theorem angular_loss {P : ℝ[X]} {x : ℕ} (hX : AngularRow N P x) :
    ∑ r ∈ range N, |P.coeff r - angularRebased x r| ≤ 11 * 10^16 / 2^208 := by
  have hsum : ∑ r ∈ range N, angularDigit x r ≤ 40^6 * 2 := by
    simp only [angularDigit,← sum_div,← Nat.cast_sum]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2^208)]
    have h0 : ((∑ i ∈ range N, get 448 x i : ℕ):ℝ) ≤ (40:ℝ)^6 * (2*2^208) := by
      exact_mod_cast hX.small
    exact h0.trans_eq (by ring)
  have hpos (r : ℕ) : 0 ≤ angularDigit x r := by unfold angularDigit; positivity
  calc
    _ ≤ ∑ r ∈ range N, (|P.coeff r - angularDigit x r| + ProfileInt.bias * angularDigit x r) := by
      refine sum_le_sum ?_
      intro r _
      rw [angularRebased,sub_mul,one_mul,sub_sub_eq_add_sub,add_sub_right_comm]
      simpa only [abs_of_nonneg (mul_nonneg ProfileInt.bias_nonneg (hpos r))] using
        abs_add_le (P.coeff r - angularDigit x r) (ProfileInt.bias * angularDigit x r)
    _ ≤ (10^17 / 2^208 : ℝ) + 1 / 10^60 * (40^6 * 2) := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add hX.bound (mul_le_mul z_bias_small hsum
        (sum_nonneg (fun i _ => hpos i)) (by positivity))
    _ ≤ _ := by norm_num

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section
open DickmanNat PackedNat

theorem s_error {W : FiberWeight} {M a b : ℕ} {s : Fin 3} {X : Multiset ℕ → ℕ}
    (hb : b ≤ N)
    (hw : ∀ r ∈ Ico a b, ∀ u, |newPrefixCoeff W s r u / (trialMesh:ℝ)| ≤ 10^13)
    (hX : ∀ σ ∈ trialMergedSignatures, AngularRow N (contracted 39 (inputSeries M) σ) (X σ)) :
    |S W M a b s - sApprox W X a b s| ≤ 1 / 10^24 := by
  have hsub : Ico a b ⊆ range N := fun r hr => mem_range.mpr ((mem_Ico.mp hr).2.trans_le hb)
  rw [S_signed,sApprox_rebase,← show radialScale = 40 * (trialMesh:ℝ) /
      (trialProfileNormalizer:ℝ) from rfl,← mul_sub,abs_mul,abs_of_nonneg radialScale_nonneg,
      ← sum_sub_distrib]
  refine (mul_le_mul radialScale_le (abs_sum_le_sum_abs _ _) (abs_nonneg _) (by norm_num)).trans ?_
  suffices h :
      (∑ σ ∈ trialMergedSignatures,
        |(∑ r ∈ Ico a b, signedRadial W s σ r * jAngular M σ r) -
          ∑ r ∈ Ico a b, signedRadial W s σ r * angularRebased (X σ) r|) ≤
        121 * 10^26 * (11 * 10^16 / 2^208) by
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 23/10^8)).trans (by norm_num)
  rw [← sigCost_total,sum_mul]
  refine sum_le_sum ?_
  intro σ hσ
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (∑ r ∈ Ico a b, |jAngular M σ r - angularRebased (X σ) r|) ≤
      11 * 10^16 / 2^208 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
      (angular_loss (hX σ hσ))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sigCost_nonneg _))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro r hr
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (signedRadial_bound W (hw _ hr) σ) (abs_nonneg _)

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section
open DickmanNat PackedNat

abbrev RoundedWeight := Fin 3 → ℕ → Basis → ℝ

variable (q : RoundedWeight)

def roundedS (M a b : ℕ) (s : Fin 3) :=
  radialScale * ∑ j : Grid N 39, if a ≤ total (natGrid j) ∧ total (natGrid j) < b then
    (∏ i, kernel M (j i)) * dot (q s (total (natGrid j))) (natGrid j)^2 else 0

def roundedRadial (s : Fin 3) (σ : Multiset ℕ) (r : ℕ) :=
  mergedWeight (squareForm (q s r)) σ

def roundedApprox (X : Multiset ℕ → ℕ) (a b : ℕ) (s : Fin 3) :=
  (40 * (trialMesh:ℝ) / (ProfileInt.zFixed:ℝ)) *
    ∑ σ ∈ trialMergedSignatures, ∑ r ∈ Ico a b, roundedRadial q s σ r * (get 448 (X σ) r : ℝ)

theorem roundedS_mixed (M a b : ℕ) (s : Fin 3) :
    roundedS q M a b s = 40 * (trialMesh:ℝ) / (trialProfileNormalizer:ℝ) *
      ∑ r ∈ Ico a b, mixedWeight N 39 (fun i => kernel M i) r
        (squareForm (q s r)) := by
  rw [roundedS,radialScale]
  simp only [mixedWeight_eq,dot_sq]
  rw [sum_comm (s := Ico a b)]
  refine congrArg (fun v : ℝ => 40 * (trialMesh:ℝ) / (trialProfileNormalizer:ℝ) * v)
    (sum_congr rfl ?_)
  intro j _
  rw [sum_ite_eq]
  exact if_congr mem_Ico.symm rfl rfl

theorem roundedS_signed (M a b : ℕ) (s : Fin 3) :
    roundedS q M a b s = 40 * (trialMesh:ℝ) / (trialProfileNormalizer:ℝ) *
      ∑ σ ∈ trialMergedSignatures, ∑ r ∈ Ico a b, roundedRadial q s σ r * jAngular M σ r := by
  rw [roundedS_mixed,sum_comm (s := trialMergedSignatures)]
  refine congrArg (fun v : ℝ => 40 * (trialMesh:ℝ) / (trialProfileNormalizer:ℝ) * v)
    (sum_congr rfl ?_)
  intro r _
  simp only [mixedWeight,mixedMoment_contracted,roundedRadial,jAngular]
  exact sum_merged (squareForm (q s r))
    (fun σ => (contracted 39 (inputSeries M) σ).coeff r)

theorem roundedRadial_bound {r : ℕ} {s : Fin 3}
    (hw : ∀ u, |q s r u| ≤ 10^13) (σ : Multiset ℕ) :
    |roundedRadial q s σ r| ≤ sigCost σ := by
  rw [roundedRadial,sigCost,mergedWeight,mergedWeight]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro u _
  split
  · rw [squareForm,squareForm,abs_mul]
    exact mul_le_mul (hw u.1) (hw u.2) (abs_nonneg _) (by positivity)
  · exact abs_zero.le

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section
open DickmanNat PackedNat

theorem roundedApprox_rebase (q : RoundedWeight) (X : Multiset ℕ → ℕ) (a b : ℕ) (s : Fin 3) :
    roundedApprox q X a b s = radialScale *
      ∑ σ ∈ trialMergedSignatures, ∑ r ∈ Ico a b,
        roundedRadial q s σ r * angularRebased (X σ) r := by
  simp only [roundedApprox,mul_sum,radial_rebase]

theorem roundedS_error {q : RoundedWeight} {M a b : ℕ} {s : Fin 3} {X : Multiset ℕ → ℕ}
    (hb : b ≤ N)
    (hw : ∀ r ∈ Ico a b, ∀ u, |q s r u| ≤ 10^13)
    (hX : ∀ σ ∈ trialMergedSignatures, AngularRow N (contracted 39 (inputSeries M) σ) (X σ)) :
    |roundedS q M a b s - roundedApprox q X a b s| ≤ 1 / 10^24 := by
  have hsub : Ico a b ⊆ range N := fun r hr => mem_range.mpr ((mem_Ico.mp hr).2.trans_le hb)
  rw [roundedS_signed,roundedApprox_rebase,← show radialScale = 40 * (trialMesh:ℝ) /
      (trialProfileNormalizer:ℝ) from rfl,← mul_sub,abs_mul,abs_of_nonneg radialScale_nonneg,
      ← sum_sub_distrib]
  refine (mul_le_mul radialScale_le (abs_sum_le_sum_abs _ _) (abs_nonneg _) (by norm_num)).trans ?_
  suffices h :
      (∑ σ ∈ trialMergedSignatures,
        |(∑ r ∈ Ico a b, roundedRadial q s σ r * jAngular M σ r) -
          ∑ r ∈ Ico a b, roundedRadial q s σ r * angularRebased (X σ) r|) ≤
        121 * 10^26 * (11 * 10^16 / 2^208) by
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 23/10^8)).trans (by norm_num)
  rw [← sigCost_total,sum_mul]
  refine sum_le_sum ?_
  intro σ hσ
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (∑ r ∈ Ico a b, |jAngular M σ r - angularRebased (X σ) r|) ≤
      11 * 10^16 / 2^208 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
      (angular_loss (hX σ hσ))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sigCost_nonneg _))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro r hr
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (roundedRadial_bound q (hw _ hr) σ) (abs_nonneg _)

end
end Physical186
end

section
open PrimeGap186 Finset
open scoped Classical

namespace Physical186
noncomputable section
open DickmanNat

private theorem face_scale (j : FaceGrid) :
    ∑ i, ProfileInt.T (j i) = (2 * total j + 39) * 13714985 := by
  simp only [ProfileInt.T,total,← sum_mul,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one,← mul_sum]

private theorem face_scale_le {r : ℕ} (hr : r < N) :
    (((2*r+39)*13714985:ℕ):ℝ) / (ProfileInt.D:ℝ) ≤ 21/20 := by
  have ht : (r:ℝ) < 98264 := by exact_mod_cast hr
  norm_num [ProfileInt.D]
  linarith only [ht]

theorem face_midpoint_sum {j : FaceGrid} (hj : total j < N) :
    ∑ i, t (j i) ≤ 21 / 20 := by
  simp only [ProfileInt.t_eq,← sum_div,← Nat.cast_sum]
  rw [face_scale]
  exact face_scale_le hj

theorem face_moment_bound {j : FaceGrid} (hj : total j < N) {e : ℕ} (he : 0 < e) :
    ∑ i, t (j i)^e ≤ (21/20:ℝ)^e := by
  induction e, he using Nat.le_induction with
  | base => simpa using face_midpoint_sum hj
  | succ e _ ih =>
    simp only [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 21/20))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      ((single_le_sum (f := fun k => t (j k)) (fun k _ => (ProfileInt.t_pos _).le)
        (mem_univ i)).trans (face_midpoint_sum hj)) (pow_nonneg (ProfileInt.t_pos _).le _)

theorem face_ang_bound {j : FaceGrid} (hj : total j < N) (u : Basis) :
    |ang j (trialAngularSignature u)| ≤ 8 := by
  have h : ∀ σ : Multiset ℕ, (∀ e ∈ σ, 0 < e ∧ e ≤ 6) →
      |ang j σ| ≤ 2 ^ σ.card := by
    intro σ
    induction σ using Multiset.induction_on with
    | empty => simp [ang,angularMonomial]
    | @cons e σ ih =>
      intro hs
      obtain ⟨he,hf⟩ := hs e (Multiset.mem_cons_self ..)
      have hm : |∑ i, t (j i)^e| ≤ 2 := by
        rw [abs_of_nonneg (sum_nonneg fun _ _ => pow_nonneg (ProfileInt.t_pos _).le _)]
        exact (face_moment_bound hj he).trans ((pow_le_pow_right₀
          (by norm_num : (1:ℝ) ≤ 21/20) hf).trans (by norm_num))
      rw [show ang j (e ::ₘ σ) = (∑ i, t (j i)^e) * ang j σ by
        simp [ang,angularMonomial],abs_mul,Multiset.card_cons,pow_succ']
      exact mul_le_mul hm (ih fun e h => hs e (Multiset.mem_cons_of_mem h))
        (abs_nonneg _) (by norm_num)
  have hs : ∀ u : Basis, (∀ e ∈ trialAngularSignature u, 0 < e ∧ e ≤ 6) ∧
      (trialAngularSignature u).card ≤ 3 := by decide +kernel
  exact (h _ (hs u).1).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (hs u).2).trans (by norm_num))

theorem face_dot_bound {j : FaceGrid} (hj : total j < N) {p q : Basis → ℝ}
    (hq : ∀ u, |q u - p u| ≤ 1/2^54) :
    |dot q j - dot p j| ≤ 88 / 2^54 := by
  rw [dot_sub,dot]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Basis, (1/2^54:ℝ)*8 := by
      refine sum_le_sum ?_
      intro u _
      rw [abs_mul]
      exact mul_le_mul (hq _) (face_ang_bound hj u) (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num [Basis]

theorem round_mass_nonneg (M i : ℕ) : 0 ≤ kernel M i :=
  div_nonneg (mul_nonneg (down_nonneg _ _ _) (sq_nonneg _)) ProfileInt.Z_pos.le

theorem round_mass_total {M : ℕ} (hM : 0 < M ∧ M ≤ 68225) :
    ∑ j : Grid N 39, ∏ i, kernel M (j i) ≤ 1 := by
  have h : ∑ i : Fin N, kernel M i ≤ 1 := by
    change ∑ i : Fin N, down M 96 i * g i ^ 2 / ProfileInt.Z ≤ _
    rw [← sum_div,div_le_one ProfileInt.Z_pos,ProfileInt.Z_sum,← Fin.sum_univ_eq_sum_range]
    apply sum_le_sum
    intro i _
    exact mul_le_of_le_one_left (sq_nonneg _) ((down_le hM.1 hM.2 96 i).trans
      ((div_le_one mesh_pos).mpr (capMass_le_mesh _ _ hM.1 hM.2)))
  rw [← Fintype.prod_sum (fun _ : Fin 39 => fun i : Fin N => kernel M i)]
  rw [prod_const]
  exact pow_le_one₀ (sum_nonneg fun _ _ => round_mass_nonneg ..) h

end
end Physical186
end

section
open PrimeGap186 Finset
open scoped Classical

namespace Physical186
noncomputable section
open DickmanNat

def roundLoss : ℝ := (10^11+1) * (88 / 2^54)^2

theorem roundLoss_nonneg : 0 ≤ roundLoss := by norm_num [roundLoss]

theorem rounded_local {p q : ℝ} (he : |q-p| ≤ 88/2^54) :
    (1-1/10^11)*q^2 - roundLoss ≤ p^2 ∧
    p^2 ≤ (1+1/10^11)*q^2 + roundLoss := by
  have he' := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at he'
  unfold roundLoss
  constructor
  · linarith only [sq_nonneg (q - 10^11 * (q-p)),sq_nonneg (q-p),he']
  · linarith only [sq_nonneg (q + 10^11 * (q-p)),he']

def RoundedIn (W : FiberWeight) (q : RoundedWeight) (a b : ℕ) (s : Fin 3) : Prop :=
  ∀ r ∈ Ico a b, ∀ u, |q s r u - newPrefixCoeff W s r u / (trialMesh:ℝ)| ≤ 1/2^54

variable {W : FiberWeight} {q : RoundedWeight} {M a b : ℕ} {s : Fin 3}

theorem rounded_cell (M : ℕ) (hb : b ≤ N) (hq : RoundedIn W q a b s) (j : Grid N 39) :
    let x := natGrid j
    let k := ∏ i, kernel M (j i)
    let p := if a ≤ total x ∧ total x < b then k * (newPrefix W x s / (trialMesh:ℝ))^2 else 0
    let d := if a ≤ total x ∧ total x < b then k * (dot (q s (total x)) x)^2 else 0
    (1-1/10^11)*d - k*roundLoss ≤ p ∧ p ≤ (1+1/10^11)*d + k*roundLoss := by
  dsimp only
  have hk : 0 ≤ ∏ i, kernel M (j i) := prod_nonneg fun _ _ => round_mass_nonneg ..
  split
  · next h =>
    have hh := rounded_local (face_dot_bound (h.2.trans_le hb) (hq _ (mem_Ico.mpr h)))
    have he : dot (fun u => newPrefixCoeff W s (total (natGrid j)) u / (trialMesh:ℝ))
        (natGrid j) = newPrefix W (natGrid j) s / (trialMesh:ℝ) := by
      rw [newPrefix_dot]
      simp only [dot,sum_div,div_mul_eq_mul_div]
    rw [he] at hh
    have hl := mul_le_mul_of_nonneg_left hh.1 hk
    have hu := mul_le_mul_of_nonneg_left hh.2 hk
    rw [mul_sub,mul_left_comm _ (1-1/10^11)] at hl
    rw [mul_add,mul_left_comm _ (1+1/10^11)] at hu
    exact ⟨hl,hu⟩
  · have he := mul_nonneg hk roundLoss_nonneg
    simp only [mul_zero,zero_sub,zero_add]
    exact ⟨neg_nonpos.mpr he,he⟩

theorem rounded_total (hM : 0 < M ∧ M ≤ 68225) :
    radialScale * (∑ j : Grid N 39, ∏ i, kernel M (j i)) * roundLoss ≤ 1/10^24 := by
  have hl := mul_le_of_le_one_right radialScale_nonneg (round_mass_total hM)
  exact (mul_le_mul_of_nonneg_right (hl.trans radialScale_le) roundLoss_nonneg).trans
    (by norm_num [roundLoss])

theorem rounded_transfer (hM : 0 < M ∧ M ≤ 68225)
    (hb : b ≤ N) (hq : RoundedIn W q a b s) :
    (1-1/10^11)*roundedS q M a b s - 1/10^24 ≤ S W M a b s ∧
    S W M a b s ≤ (1+1/10^11)*roundedS q M a b s + 1/10^24 := by
  have hl := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun j _ => (rounded_cell M hb hq j).1) radialScale_nonneg
  have hu := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun j _ => (rounded_cell M hb hq j).2) radialScale_nonneg
  rw [sum_sub_distrib,← mul_sum,← sum_mul,mul_sub,
    mul_left_comm _ (1-1/10^11),← mul_assoc _ _ roundLoss] at hl
  rw [sum_add_distrib,← mul_sum,← sum_mul,mul_add,
    mul_left_comm _ (1+1/10^11),← mul_assoc _ _ roundLoss] at hu
  exact ⟨(sub_le_sub_left (rounded_total hM) _).trans hl,
    hu.trans (add_le_add le_rfl (rounded_total hM))⟩

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset
open scoped Classical

namespace Physical186
noncomputable section
open DickmanNat

private theorem combine_round {p q r : ℝ}
    (hp : (1-1/10^11)*q - 1/10^24 ≤ p ∧ p ≤ (1+1/10^11)*q + 1/10^24)
    (hq : |q-r| ≤ 1/10^24) :
    (1-1/10^11)*r - 3/10^24 ≤ p ∧ p ≤ (1+1/10^11)*r + 3/10^24 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hq
  constructor <;> linarith only [hp.1,hp.2,h₁,h₂]

theorem rounded_error {W : FiberWeight} {q : RoundedWeight}
    {M a b : ℕ} {s : Fin 3} {X : Multiset ℕ → ℕ}
    (hM : 0 < M ∧ M ≤ 68225) (hb : b ≤ N)
    (hX : ∀ σ ∈ trialMergedSignatures, AngularRow N (contracted 39 (inputSeries M) σ) (X σ))
    (hw : ∀ r ∈ Ico a b, ∀ u, |q s r u| ≤ 10^13)
    (hq : ∀ r ∈ Ico a b, ∀ u, |q s r u - newPrefixCoeff W s r u / (trialMesh:ℝ)| ≤ 1/2^54) :
    (1-1/10^11)*roundedApprox q X a b s - 3/10^24 ≤ S W M a b s ∧
    S W M a b s ≤ (1+1/10^11)*roundedApprox q X a b s + 3/10^24 :=
  combine_round (rounded_transfer hM hb hq) (roundedS_error hb hw hX)

end
end Physical186
end

section
/-! Balanced transformation of adjacent packed fields. All right shifts are
local to the current subtree, independent of the absolute grid position. -/

namespace Physical186.PackedNat

def mapFields (w W : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, j, x => f j (get w x 0)
  | k+1, n, j, x =>
    if n = 1 then f j (get w x 0) else
    let l := n/2
    append W l (mapFields w W f k l j (lowField w l x))
      (mapFields w W f k (n-l) (j+l) (x >>> (w*l)))

theorem get_lt (w x i : ℕ) : get w x i < 2^w := by
  rw [get_eq_div_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem get_lowField {n i : ℕ} (w x : ℕ) (hi : i < n) :
    get w (lowField w n x) i = get w x i := by
  rw [lowField_pack,get_pack hi _ (fun _ _ => get_lt _ _ _)]

theorem mapFields_eq {n k : ℕ} (hn : 0 < n) (hk : n ≤ 2^k)
    (w W : ℕ) (f : ℕ → ℕ → ℕ) (j x : ℕ) :
    mapFields w W f k n j x =
      pack (2^W) n (fun i => f (j+i) (get w x i)) := by
  induction k generalizing n j x with
  | zero =>
    rw [pow_zero] at hk
    simp [show n=1 by omega,mapFields,pack]
  | succ k ih =>
    rw [mapFields]
    split
    · subst n
      simp [pack]
    rw [pow_succ] at hk
    dsimp only
    rw [ih (by omega : 0 < n/2) (by omega),ih (by omega : 0 < n-n/2) (by omega)]
    have hl : pack (2^W) (n/2) (fun i => f (j+i) (get w (lowField w (n/2) x) i)) =
        pack (2^W) (n/2) (fun i => f (j+i) (get w x i)) := by
      unfold pack
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only
      rw [get_lowField w x (Finset.mem_range.mp hi)]
    have hr : (fun i => f (j+n/2+i) (get w (x >>> (w*(n/2))) i)) =
        (fun i => f (j+(n/2+i)) (get w x (n/2+i))) := by
      funext i
      rw [Nat.add_assoc,get,get,Nat.mul_add,Nat.shiftRight_add]
    rw [hl,hr,append_pack W (n/2) (n-n/2) (fun i => f (j+i) (get w x i)),
      Nat.add_sub_of_le (by omega : n/2 ≤ n)]

end Physical186.PackedNat
end

section
/-! Balanced packing with reversed output order for correlation. -/

namespace Physical186.PackedNat
open Finset

def mirror (b n : ℕ) (f : ℕ → ℕ) := pack (2^b) n (fun i => f (n-1-i))

theorem mirror_add (b l r : ℕ) (f : ℕ → ℕ) :
    mirror b (l+r) f = append b r (mirror b r (fun i => f (l+i))) (mirror b l f) := by
  rw [mirror,add_comm l r,pack_append,append,Nat.shiftLeft_eq,pow_mul,mul_comm (mirror b l f)]
  congr 1
  · unfold mirror pack
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [show r+l-1-i=l+(r-1-i) by have := mem_range.mp hi; omega]
  · congr 1
    unfold mirror pack
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [show r+l-1-(r+i)=l-1-i by omega]

def reverseMap (w b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, j, x => f j (get w x 0)
  | k+1, n, j, x =>
    if n = 1 then f j (get w x 0) else
    let l := n/2
    append b (n-l) (reverseMap w b f k (n-l) (j+l) (x >>> (w*l)))
      (reverseMap w b f k l j (lowField w l x))

theorem reverseMap_eq {n k : ℕ} (hn : 0 < n) (hk : n ≤ 2^k)
    (w b : ℕ) (f : ℕ → ℕ → ℕ) (j x : ℕ) :
    reverseMap w b f k n j x = mirror b n (fun i => f (j+i) (get w x i)) := by
  induction k generalizing n j x with
  | zero =>
    rw [pow_zero] at hk
    simp [show n=1 by omega,reverseMap,mirror,pack]
  | succ k ih =>
    rw [reverseMap]
    split
    · subst n
      simp [mirror,pack]
    rw [pow_succ] at hk
    dsimp only
    rw [ih (by omega : 0 < n-n/2) (by omega),ih (by omega : 0 < n/2) (by omega)]
    have hl : mirror b (n/2) (fun i => f (j+i) (get w (lowField w (n/2) x) i)) =
        mirror b (n/2) (fun i => f (j+i) (get w x i)) := by
      unfold mirror pack
      apply sum_congr rfl
      intro i hi
      dsimp only
      rw [get_lowField w x (by have := mem_range.mp hi; omega : n/2-1-i < n/2)]
    have hr : (fun i => f (j+n/2+i) (get w (x >>> (w*(n/2))) i)) =
        (fun i => f (j+(n/2+i)) (get w x (n/2+i))) := by
      funext i
      rw [Nat.add_assoc,get,get,Nat.mul_add,Nat.shiftRight_add]
    rw [hl,hr,← mirror_add b (n/2) (n-n/2) (fun i => f (j+i) (get w x i)),
      Nat.add_sub_of_le (by omega : n/2 ≤ n)]

theorem forwardCorrelation {n r : ℕ} (H : 0 < n) (x y : ℕ → ℕ) :
    convolution n n x (fun i => y (n-1-i)) (n-1+r) =
      ∑ a ∈ range n, if r+a < n then x (r+a)*y a else 0 := by
  rw [convolution,sum_comm,← sum_range_reflect (fun a => if r+a < n then x (r+a)*y a else 0) n]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have he (j : ℕ) : j+i=n-1+r ↔ j=r+(n-1-i) := by omega
  simp only [he,sum_ite_eq',mem_range]

end Physical186.PackedNat
end

section
namespace Physical186.FiberCache

def block00 : ℕ :=
  joinBlock 30039 strip00 (joinBlock 21645 (joinBlock 19073 fixed3
 fixed2)
 (joinBlock 41580 fixed1
 fixed0)) <<< 108

def block01 : ℕ :=
  joinBlock 30039 strip01 ((joinBlock 21645 (joinBlock 19073 fixed3
 fixed2)
 (joinBlock 41580 fixed1
 fixed0)) + filled 68225) <<< 108

def block10 : ℕ :=
  joinBlock 49112 strip10 (joinBlock 2572 fixed2
 (joinBlock 41580 fixed1
 fixed0)) <<< 108

def block11 : ℕ :=
  joinBlock 49112 strip11 ((joinBlock 2572 fixed2
 (joinBlock 41580 fixed1
 fixed0)) + filled 49152) <<< 108

def block20 : ℕ :=
  joinBlock 51684 strip20 (joinBlock 41580 fixed1
 fixed0) <<< 108

def block21 : ℕ :=
  joinBlock 51684 strip21 ((joinBlock 41580 fixed1
 fixed0) + filled 46580) <<< 108

end Physical186.FiberCache
end

section
/-! Input mass and one-sided fixed-point error for every angular series. -/

open PrimeGap186 Finset Polynomial

namespace Physical186.ProfileInt
open DickmanNat PackedNat

theorem ceiling_pos (s : Fin 3) : 0 < ceiling s := by fin_cases s <;> decide
theorem ceiling_top (s : Fin 3) : ceiling s ≤ 68225 := by fin_cases s <;> decide
theorem stop_lower (s : Fin 3) : N ≤ 2*stop s := by fin_cases s <;> decide

structure Window where
  cap : ℕ
  n : ℕ
  capPos : 0 < cap
  capLe : cap ≤ 68225
  lower : N ≤ 2*n
  upper : n ≤ N

def outerWindow (s : Fin 3) : Window :=
  ⟨ceiling s,stop s,ceiling_pos s,ceiling_top s,stop_lower s,stop_le s⟩

theorem down_upper (s : Window) (i : ℕ) : down (s.cap) 96 i ≤ 1 := by
  apply (down_le (s.capPos) (s.capLe) _ _).trans
  rw [ratio,div_le_one mesh_pos]
  exact capMass_le_mesh _ _ (s.capPos) (s.capLe)

theorem ideal_sum (s : Window) (e : ℕ) :
    (∑ i ∈ range (s.n), ideal (s.cap) e i) ≤ capFactor e := by
  have hz := Z_pos
  calc
    _ ≤ ∑ i ∈ range (s.n), (g i^2 / Z) * capFactor e := by
      refine sum_le_sum fun i hi => ?_
      exact mul_le_mul
        (div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) (down_upper s i)) hz.le)
        (t_pow ((mem_range.mp hi).trans_le (s.upper)) e)
        (pow_nonneg (t_pos _).le _) (div_nonneg (sq_nonneg _) hz.le)
    _ ≤ _ := by
      rw [← sum_mul,← sum_div]
      exact mul_le_of_le_one_left (capFactor_nonneg _)
        ((div_le_one hz).mpr (partial_g (s.upper)))

private theorem series_coeff (n e c : ℕ) {i : ℕ} (hi : i < n) :
    @AddMonoidAlgebra.coeff ℝ ℕ Real.semiring (series n (fun j => kernel c j) (fun j => t j) e) i = ideal c e i := by
  have h := congrFun (truncate_poly n (fun j => kernel c j * t j ^ e)) (⟨i,hi⟩ : Fin n)
  simpa only [truncate,series,ideal] using h

theorem ideal_coeff (c e : ℕ) {i : ℕ} (hi : i < N) :
    (inputSeries c e).coeff i = ideal c e i := by
  rw [inputSeries]
  exact series_coeff N e c hi

end Physical186.ProfileInt
end

section
/-! Directed single-coordinate input for the erased profile. Both sides
share the same integer denominator, even where the Dickman mass vanishes. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open DickmanNat ProfileInt

def profileDigit (i : ℕ) := (2^80 * U i) / V i

def rawDigit (upper : Bool) (M i : ℕ) :=
  let a := mass M (2^96) i
  if upper then a.2 * (profileDigit i + 1) else a.1 * profileDigit i

noncomputable def rawW (M i : ℕ) : ℝ := (rawDigit false M i:ℝ) / 2^176

theorem g_bounds (i : ℕ) (hi : i < N) : 1/10 ≤ g i ∧ g i ≤ 1 := by
  rw [g,← trialProfile_midpoint,← t,trialProfile]
  have hk := t_pos i
  have ht := t_le hi
  constructor
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    linarith
  · apply (add_le_add
      (div_le_self (by norm_num : (0:ℝ) ≤ 21/200) (by linarith : 1 ≤ 1 + t i / 100))
      (div_le_self (by norm_num : (0:ℝ) ≤ 179/200) (by linarith : 1 ≤ 1 + 907/5*t i))).trans
    norm_num

theorem profile_bounds (i : ℕ) :
    (profileDigit i:ℝ) ≤ 2^80 * g i ∧ 2^80*g i ≤ (profileDigit i:ℝ) + 1 := by
  have h := div_loss (2^80 * U i) (V i) (V_pos i)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv, mul_assoc,← div_eq_mul_inv,
    ← g_eq] at h
  exact h

theorem rawW_eq (M i : ℕ) :
    rawW M i = down M 96 i * ((profileDigit i:ℝ)/2^80) := by
  simp only [rawW,rawDigit,Bool.false_eq_true,ite_false,Nat.cast_mul,down,div_mul_div_comm]
  norm_num

theorem rawW_approx : ∀ M ∈ ({68225,49152,46580}:Finset ℕ), ∀ i < N,
    |rawW M i - down M 96 i * g i| ≤ ratio M i * g i / 10^14 := by
  intro M hM i hi
  have hm : 0 < M ∧ M ≤ 68225 := by
    simp only [mem_insert,mem_singleton] at hM
    omega
  have ⟨ha,hb⟩ := profile_bounds i
  have hd := down_nonneg M 96 i
  rw [rawW_eq,← mul_sub,abs_mul,abs_of_nonneg hd,abs_of_nonpos]
  · have h : -((profileDigit i:ℝ)/2^80 - g i) ≤ g i / 10^14 := by
      linarith only [hb,(g_bounds i hi).1]
    rw [mul_div_assoc]
    exact mul_le_mul (down_le hm.1 hm.2 _ _) h
      (neg_nonneg.mpr (sub_nonpos.mpr ((div_le_iff₀ (by positivity : (0:ℝ)<2^80)).mpr
        (by linarith only [ha])))) ((down_nonneg _ _ _).trans (down_le hm.1 hm.2 96 _))
  · rw [sub_nonpos,div_le_iff₀ (by positivity : (0:ℝ)<2^80)]
    linarith only [ha]

theorem rawDigit_bounds {M : ℕ} (hM : 0 < M) (ht : M ≤ 68225) (i : ℕ) :
    (rawDigit false M i:ℝ) / 2^176 ≤ ratio M i * g i ∧
      ratio M i * g i ≤ (rawDigit true M i:ℝ) / 2^176 := by
  have ⟨ha,hb⟩ := profile_bounds i
  have ⟨hl,hu,_⟩ := mass_covers hM ht (2^96) i
  have hr := (down_nonneg M 96 i).trans (down_le hM ht _ _)
  push_cast at hl hu
  have h₁ := mul_le_mul hl ha (Nat.cast_nonneg _) (mul_nonneg (by positivity) hr)
  have h₂ := mul_le_mul hu hb (mul_nonneg (by positivity) (g_nonneg _)) (Nat.cast_nonneg _)
  simp only [rawDigit,Bool.false_eq_true,ite_false,ite_true,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [h₁,h₂]

theorem rawDigit_le (upper : Bool) (s : Fin 3) {i : ℕ} (hi : i < N) :
    rawDigit upper (ceiling s) i ≤ 2^176 + 2^96 := by
  obtain ⟨ha,hb,hc⟩ := mass_covers (ceiling_pos s) (ceiling_top s) (2^96) i
  have hl : (mass (ceiling s) (2^96) i).1 ≤ 2^96 :=
    (Nat.cast_le (α := ℝ)).mp (ha.trans (hb.trans (Nat.cast_le.mpr hc)))
  have hg : profileDigit i ≤ 2^80 := by
    have h : (profileDigit i:ℝ) ≤ 2^80 := (profile_bounds i).1.trans
      (mul_le_of_le_one_right (by positivity) (g_bounds i hi).2)
    exact_mod_cast h
  rw [rawDigit]
  split
  · exact (Nat.mul_le_mul hc (Nat.add_le_add_right hg 1)).trans (by decide)
  · exact (Nat.mul_le_mul hl hg).trans (by decide)

end Physical186.FiberTable
end

section
/-! Quantize the product at 68 fractional bits. The common denominator
remains unchanged so all later multiplications are exact integers. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open DickmanNat ProfileInt PackedNat

def quantize (upper : Bool) (x : ℕ) :=
  (if upper then up x (2^108) else x / 2^108) * 2^108

def digit (upper : Bool) (M i : ℕ) := quantize upper (rawDigit upper M i)

noncomputable def W (M i : ℕ) : ℝ := (digit false M i:ℝ) / 2^176

theorem quantize_upper (x : ℕ) : x ≤ quantize true x ∧ quantize true x ≤ x+2^108 := by
  rw [quantize,ite_eq_left rfl,up]
  have hd := Nat.div_mul_le_self (x+2^108-1) (2^108)
  have hv := Nat.div_add_mod (x+2^108-1) (2^108)
  rw [mul_comm (2^108)] at hv
  have hw := Nat.mod_lt (x+2^108-1) (by decide : 0 < 2^108)
  omega

theorem quantize_lower (x : ℕ) : quantize false x ≤ x ∧ x ≤ quantize false x + 2^108 := by
  rw [quantize,ite_eq_right (by decide)]
  have hd := Nat.div_mul_le_self x (2^108)
  have hv := Nat.div_add_mod x (2^108)
  rw [mul_comm (2^108)] at hv
  have hw := Nat.mod_lt x (by decide : 0 < 2^108)
  omega

theorem digit_bounds {M : ℕ} (hM : 0 < M) (ht : M ≤ 68225) (i : ℕ) :
    (digit false M i:ℝ) / 2^176 ≤ ratio M i * g i ∧
      ratio M i * g i ≤ (digit true M i:ℝ) / 2^176 := by
  obtain ⟨hl,hu⟩ := rawDigit_bounds hM ht i
  exact ⟨(div_le_div_of_nonneg_right (Nat.cast_le.mpr (quantize_lower _).1) (by positivity)).trans hl,
    hu.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (quantize_upper _).1) (by positivity))⟩

theorem digit_le (upper : Bool) (s : Fin 3) {i : ℕ} (hi : i < N) :
    digit upper (ceiling s) i ≤ 2^177 := by
  have h := rawDigit_le upper s hi
  cases upper
  · exact ((quantize_lower _).1.trans h).trans (by decide)
  · exact (quantize_upper _).2.trans ((Nat.add_le_add_right h _).trans (by decide))

def formula (upper : Bool) (s : Fin 3) : ℕ :=
  let v := grid (ceiling s) (2^96) 97 N
  let f := fun (i y : ℕ) => quantize upper (y * (profileDigit i + if upper then 1 else 0))
  reverseMap 97 832 f 17 N 0 (if upper then v.2 else v.1)

theorem formula_eq (upper : Bool) (s : Fin 3) :
    formula upper s = mirror 832 N (digit upper (ceiling s)) := by
  rw [formula,reverseMap_eq (by decide : 0 < N) (by decide),mirror,mirror]
  simp only [PackedNat.pack]
  apply sum_congr rfl
  intro i hi
  have hj : N-1-i < N := by have := mem_range.mp hi; omega
  have h := grid_digit (ceiling_pos s) (ceiling_top s)
    (by decide : 2^96 < (2:ℕ)^97) (by decide) hj
  cases upper
  · simpa only [Bool.false_eq_true,ite_false,zero_add,add_zero,digit,rawDigit] using
      congrArg (fun v : Pair => quantize false (v.1 * profileDigit (N-1-i)) * (2^832)^i) h
  · simpa only [ite_true,zero_add,digit,rawDigit] using
      congrArg (fun v : Pair => quantize true (v.2 * (profileDigit (N-1-i)+1)) * (2^832)^i) h

end Physical186.FiberTable
end

section
/-! A direct all-lane test bounds the relative rounding correction. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open DickmanNat ProfileInt PackedNat

def floorTest (x : ℕ) :=
  let q := rep 832 N
  comparePrefix 831 N N 1 0 (x,q * 2^160)

set_option maxRecDepth 4096 in
theorem floorTest_sound {s : Fin 3} (hh : floorTest (formula false s) = true)
    {i : ℕ} (hi : i < N) : 2^160 ≤ digit false (ceiling s) i := by
  simp only [floorTest,formula_eq,mirror,rep_eq_pack (by decide : 0 < 832),
    pack_eq_packedNat] at hh
  have hh' := comparePrefix_sound (p := 831) (J := N) (L := N) (D := 1) (C := 0)
    (a := fun j => digit false (ceiling s) (N-1-j)) (b := fun _ => 2^160) (fun j hj => by
      simpa only [add_zero,mul_one] using
        (digit_le false s (by omega : N-1-j < N)).trans_lt (by decide : 2^177 < (2:ℕ)^831))
    (fun _ _ => by decide) hh (by omega : N-1-i < N) (by omega)
  simpa only [mul_one,add_zero,show N-1-(N-1-i)=i by omega] using hh'

theorem relative_error {s : Fin 3}
    {i : ℕ} (hi : i < N) (hh : 2^160 ≤ digit false (ceiling s) i) :
    |W (ceiling s) i - down (ceiling s) 96 i * g i| ≤ ratio (ceiling s) i * g i / 10^12 := by
  have ht : ceiling s ∈ ({68225,49152,46580}:Finset ℕ) := by fin_cases s <;> decide
  have h := rawW_approx _ ht i hi
  have hc : (2:ℝ)^160 ≤ (digit false (ceiling s) i:ℝ) := by exact_mod_cast hh
  have hp := (digit_bounds (ceiling_pos s) (ceiling_top s) i).1
  have hq := quantize_lower (rawDigit false (ceiling s) i)
  change digit false (ceiling s) i ≤ _ ∧ _ ≤ digit false (ceiling s) i + _ at hq
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr hq.1
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr hq.2
  push_cast at h₂
  rw [rawW,abs_le] at h
  rw [W,abs_le]
  constructor <;> linarith only [hc,hp,h₁,h₂,h.1,h.2]

end Physical186.FiberTable
end

section
/-! Pack the k-th bit of all indices into a mask with alternating runs
of 2^k dark and light fields. Repeat the pattern by doubling. -/

namespace Physical186.PackedNat
open Finset

def stripe (w k : ℕ) : ℕ → ℕ
  | 0 =>
    let l := w*2^k
    ((1 <<< l)-1) <<< l
  | d+1 =>
    let x := stripe w k d
    append w (2^(k+1+d)) x x

def flag (k i : ℕ) := i / 2^k % 2

theorem ones_packed (w n : ℕ) :
    (1 <<< (w*n))-1 = pack (2^w) n (fun _ => 2^w-1) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ,← pack,← ih,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
      one_mul,one_mul,pow_mul,pow_mul,pow_succ,Nat.sub_mul,one_mul]
    have h₁ := Nat.two_pow_pos w
    have h₂ := Nat.one_le_pow n (2^w) h₁
    have h₃ := Nat.mul_le_mul_left ((2^w)^n) h₁
    rw [Nat.mul_comm (2^w) ((2^w)^n)]
    omega

theorem flag_add (k d i : ℕ) : flag k (2^(k+1+d)+i) = flag k i := by
  rw [flag,flag,add_assoc,pow_add,Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.add_comm 1 d,pow_succ',Nat.mul_add_mod_self_left]

theorem stripe_eq (w k d : ℕ) :
    stripe w k d = pack (2^w) (2^(k+1+d)) (fun i => flag k i * (2^w-1)) := by
  induction d with
  | zero =>
    rw [stripe,add_zero,pow_succ,Nat.mul_two,pack_append]
    have hl : pack (2^w) (2^k) (fun i => flag k i * (2^w-1)) = 0 := by
      unfold pack
      apply sum_eq_zero
      intro i hi
      simp [flag,Nat.div_eq_of_lt (mem_range.mp hi)]
    have hu : pack (2^w) (2^k) (fun i => flag k (2^k+i) * (2^w-1)) =
        pack (2^w) (2^k) (fun _ => 2^w-1) := by
      unfold pack
      apply sum_congr rfl
      intro i hi
      simp [flag,Nat.add_div_left _ (Nat.two_pow_pos k),Nat.div_eq_of_lt (mem_range.mp hi)]
    rw [hl,zero_add,hu,← ones_packed]
    simp only [Nat.shiftLeft_eq,one_mul,pow_mul]
    ring
  | succ d ih =>
    rw [stripe,ih,show k+1+(d+1)=k+1+d+1 by omega,pow_succ,Nat.mul_two,pack_append]
    simp only [flag_add,append,Nat.shiftLeft_eq,pow_mul]
    ring

theorem get_stripe {w k d i : ℕ} (hi : i < 2^(k+1+d)) :
    get w (stripe w k d) i = flag k i * (2^w-1) := by
  rw [stripe_eq,get_pack hi]
  intro j _
  have : flag k j ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  apply (Nat.mul_le_mul_right (2^w-1) this).trans_lt
  rw [one_mul]
  exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)

theorem land_stripe {w k d i : ℕ} (hi : i < 2^(k+1+d)) (x : ℕ) :
    get w (x &&& stripe w k d) i = flag k i * get w x i := by
  rw [get_land,get_stripe hi]
  have : flag k i < 2 := Nat.mod_lt _ (by decide)
  rcases show flag k i = 0 ∨ flag k i = 1 by omega with he|he
  · simp [he]
  · rw [he,one_mul,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (get_lt _ _ _)]

end Physical186.PackedNat
end

section
/-! Pointwise products by selecting each bit simultaneously in all lanes. -/

namespace Physical186.PackedNat
open Finset

def selectMask (w n b x k : ℕ) :=
  lowField w n ((x >>> k) &&& DickmanNat.rep w n) * ((1 <<< b)-1)

def bitProduct (w n b x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    bitProduct w n b x y k +
      (lowField w n (y &&& selectMask w n b x k) <<< k)

def hadamard (w n b x y : ℕ) := bitProduct w n b x y b

theorem bit_at {w k : ℕ} (hk : k < w) (x i : ℕ) :
    get w (x >>> k) i % 2 = flag k (get w x i) := by
  have he : (get w (x >>> k) i).testBit 0 = (get w x i).testBit k := by
    rw [testBit_get,testBit_get,Nat.testBit_shiftRight]
    simp [hk,show 0 < w by omega,Nat.add_comm k]
  rw [Nat.testBit_zero,Nat.testBit_eq_decide_div_mod_eq] at he
  rw [flag]
  rcases Nat.mod_two_eq_zero_or_one (get w (x >>> k) i) with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one (get w x i / 2^k) with h'|h' <;> simp_all

theorem get_mask {w n b k i : ℕ} (hb : b ≤ w) (hk : k < w) (hi : i < n) (x : ℕ) :
    get w (selectMask w n b x k) i = flag k (get w x i) * (2^b-1) := by
  have hr : DickmanNat.rep w n = pack (2^w) n (fun _ => 1) := by
    rw [← mul_one (DickmanNat.rep w n),DickmanNat.rep_eq_pack (by omega : 0<w),
      DickmanNat.pack_eq_packedNat]
  have h1 : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) (by omega)
  have hh : selectMask w n b x k =
      pack (2^w) n (fun j => flag k (get w x j) * (2^b-1)) := by
    rw [selectMask,lowField_pack,pack,sum_mul,pack,Nat.shiftLeft_eq,one_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [get_land,hr,get_pack (mem_range.mp hj) _ (fun _ _ => h1),
      show (1:ℕ) = 2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod,pow_one,bit_at hk]
    ring
  rw [hh,get_pack hi]
  intro j _
  have hf : flag k (get w x j) ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  refine (Nat.mul_le_mul_right _ hf).trans_lt ?_
  rw [one_mul]
  exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) hb)

theorem select_value {w n b k i x y : ℕ} (hb : b ≤ w) (hk : k < w) (hi : i < n)
    (hy : get w y i < 2^b) :
    get w (y &&& selectMask w n b x k) i = flag k (get w x i) * get w y i := by
  rw [get_land,get_mask hb hk hi]
  have hf : flag k (get w x i) = 0 ∨ flag k (get w x i) = 1 :=
    Nat.mod_two_eq_zero_or_one _
  rcases hf with h|h
  · simp [h]
  · rw [h,one_mul,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hy]

theorem bitProduct_eq {w n b x y k : ℕ} (hw : b ≤ w) (hk : k ≤ b)
    (hy : ∀ i < n, get w y i < 2^b) :
    bitProduct w n b x y k =
      pack (2^w) n (fun i => (get w x i % 2^k) * get w y i) := by
  induction k with
  | zero => simp [bitProduct,pack,Nat.mod_one]
  | succ k ih =>
    rw [bitProduct,ih (by omega),lowField_pack,Nat.shiftLeft_eq,
      pack,pack,pack,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [select_value hw (by omega) (mem_range.mp hi) (hy i (mem_range.mp hi)),
      pow_succ (2:ℕ) k,Nat.mod_mul,flag]
    ring

theorem hadamard_eq {w n b x y : ℕ} (hw : b ≤ w)
    (hx : ∀ i < n, get w x i < 2^b) (hy : ∀ i < n, get w y i < 2^b) :
    hadamard w n b x y = pack (2^w) n (fun i => get w x i * get w y i) := by
  rw [hadamard,bitProduct_eq hw le_rfl hy,pack,pack]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.mod_eq_of_lt (hx i (mem_range.mp hi))]

theorem get_hadamard {w n b x y i : ℕ} (hw : 2*b ≤ w)
    (hx : ∀ i < n, get w x i < 2^b) (hy : ∀ i < n, get w y i < 2^b)
    (hi : i < n) : get w (hadamard w n b x y) i = get w x i * get w y i := by
  rw [hadamard_eq (by omega) hx hy,get_pack hi]
  intro j hj
  have hh : 2^b * 2^b ≤ (2:ℕ)^w := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_lt_mul_of_lt_of_lt (hx j hj) (hy j hj)).trans_le hh

end Physical186.PackedNat
end

section
/-! Reverse the order of an entire vector, changing lane width while
swapping adjacent runs of increasing length. -/

namespace Physical186.PackedNat
open Finset

def runMask (t : ℕ) : ℕ → ℕ
  | 0 => (1 <<< t)-1
  | k+1 =>
    let v := runMask t k
    append (2*t) (2^k) v v

def swapPairs (w W k x : ℕ) :=
  let m := runMask w k
  ((x &&& m) <<< W) + ((x >>> w) &&& m)

def swap : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | k+1, w, W, x => swap k (2*w) (2*W) (swapPairs w W k x)

theorem runMask_pack (t k : ℕ) :
    runMask t k = pack (2^(2*t)) (2^k) (fun _ => 2^t-1) := by
  induction k with
  | zero => simp [runMask,pack,Nat.shiftLeft_eq]
  | succ k ih =>
    rw [runMask,ih,pow_succ,Nat.mul_two]
    exact append_pack _ _ _ (fun _ => 2^t-1)

theorem low_of_lt {w n x : ℕ} (h : x < (2^w)^n) : lowField w n x = x := by
  rw [lowField_pack,pack_get,Nat.mod_eq_of_lt h]

theorem cutMask (w k x : ℕ) :
    x &&& runMask w k = pack (2^(2*w)) (2^k) (fun i => get w x (2*i)) := by
  have hlt (j : ℕ) (_ : j < 2^k) : 2^w-1 < (2:ℕ)^(2*w) :=
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h : runMask w k < (2^(2*w))^(2^k) := by rw [runMask_pack];exact pack_lt _ hlt
  rw [← low_of_lt (Nat.and_le_right (n:=x) |>.trans_lt h),lowField_pack,pack,pack]
  refine sum_congr rfl fun i hi => ?_
  rw [get_land,runMask_pack,get_pack (mem_range.mp hi) _ hlt,Nat.and_two_pow_sub_one_eq_mod,
    get_eq_div_mod,get_eq_div_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]
  rw [← pow_mul,← pow_mul,show 2*w*i=w*(2*i) by ring]

theorem groupPack (W n : ℕ) (f : ℕ → ℕ) :
    pack (2^(2*W)) n (fun i => f (2*i)+f (2*i+1)*2^W) = pack (2^W) (2*n) f := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ,← pack,ih,Nat.mul_succ,pack,pack,sum_range_succ,sum_range_succ]
    rw [← pow_mul,← pow_mul,← pow_mul,show (2*W*n)=W*(2*n) by ring,
      Nat.mul_add W (2*n) 1,pow_add,Nat.mul_one]
    ring

end Physical186.PackedNat
end

section
namespace Physical186.PackedNat
open Finset

theorem pack_pairs {w k : ℕ} {f : ℕ → ℕ} (hf : ∀ i < 2^(k+1), f i < 2^w) (W : ℕ) :
    swapPairs w W k (pack (2^w) (2^(k+1)) f) =
      pack (2^(2*w)) (2^k) (fun i => f (2*i+1)+f (2*i)*2^W) := by
  have hr (x : ℕ) (i : ℕ) : get w (x >>> w) (2*i) = get w x (2*i+1) := by
    rw [get,get,Nat.mul_add,Nat.mul_one,Nat.add_comm _ w,Nat.shiftRight_add]
  rw [swapPairs,cutMask,cutMask,Nat.shiftLeft_eq]
  simp only [pack,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi₀ := mem_range.mp hi
  have hi₁ : 2*i+1 < 2^(k+1) := by rw [pow_succ];omega
  rw [← pack,hr,get_pack hi₁ _ hf,get_pack (show 2*i < 2^(k+1) by omega) _ hf]
  ring

theorem pack_swap {w W k : ℕ} (hw : W ≤ w) (f : ℕ → ℕ)
    (hf : ∀ i < 2^k, f i < 2^W) :
    swap k w W (pack (2^w) (2^k) f) = mirror W (2^k) f := by
  induction k generalizing w W f with
  | zero => simp [swap,mirror,pack]
  | succ k ih =>
    let g (i : ℕ) := f (2*i+1)+f (2*i)*2^W
    have hb : ∀ i < 2^k, g i < 2^(2*W) := by
      intro i hi
      have h₁ := hf (2*i+1) (by rw [pow_succ];omega)
      have h₂ := hf (2*i) (by rw [pow_succ];omega)
      unfold g
      rw [two_mul W,pow_add]
      exact (Nat.add_lt_add_right h₁ _).trans_le (by
        rw [← one_add_mul]
        exact Nat.mul_le_mul_right _ (by omega))
    have hf' : ∀ i < 2^(k+1), f i < 2^w := fun i hi =>
      (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hw)
    rw [swap,pack_pairs hf',ih (show 2*W ≤ 2*w by omega) g hb,mirror,mirror,
      pow_succ',← groupPack]
    rw [pack,pack]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    dsimp only [g]
    rw [show 2*(2^k-1-i)+1=2*2^k-1-2*i by omega,
        show 2*(2^k-1-i)=2*2^k-1-(2*i+1) by omega]

def revResize (w W k n x : ℕ) :=
  swap k w W (lowField w n x) >>> (W*(2^k-n))

end Physical186.PackedNat
end

section
namespace Physical186.PackedNat
open Finset

theorem revResize_eq {w W k n x : ℕ} (hw : W ≤ w) (hn : n ≤ 2^k)
    (hf : ∀ i < n, get w x i < 2^W) :
    revResize w W k n x = mirror W n (get w x) := by
  let f (i : ℕ) := if i < n then get w x i else 0
  have h₁ : lowField w n x = pack (2^w) (2^k) f := by
    rw [lowField_pack,pack,pack]
    trans ∑ i ∈ range n, f i * (2^w)^i
    · exact sum_congr rfl fun i hi => by unfold f;rw [ite_eq_left (mem_range.mp hi)]
    · refine sum_subset (range_mono hn) fun i _ hi => ?_
      unfold f
      rw [ite_eq_right (mt mem_range.mpr hi),zero_mul]
  have h₂ (i : ℕ) (_ : i < 2^k) : f i < 2^W := by
    unfold f
    split
    · exact hf _ (by assumption)
    · exact Nat.two_pow_pos _
  rw [revResize,h₁,pack_swap hw _ h₂]
  have h₃ : mirror W (2^k) f = mirror W n (get w x) <<< (W*(2^k-n)) := by
    rw [mirror,mirror,Nat.shiftLeft_eq,pack,pack,sum_mul]
    rw [← Nat.sub_add_cancel hn,sum_range_add]
    have he : ∑ i ∈ range (2^k-n), f (2^k-n+n-1-i)*(2^W)^i = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [show f (2^k-n+n-1-i) = 0 by unfold f;rw [ite_eq_right (by omega)],zero_mul]
    rw [he,zero_add,Nat.sub_add_cancel hn]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show 2^k-1-(2^k-n+i)=n-1-i by omega,show f (n-1-i) = get w x (n-1-i) by
      unfold f;rw [ite_eq_left (by omega)],pow_add,pow_mul]
    ring
  rw [h₃,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem get_revResize {w W k n x i : ℕ} (hw : W ≤ w) (hn : n ≤ 2^k)
    (hf : ∀ j < n, get w x j < 2^W) (hi : i < n) :
    get W (revResize w W k n x) i = get w x (n-1-i) := by
  rw [revResize_eq hw hn hf,mirror,get_pack hi _ (fun _ _ => hf _ (by omega))]

end Physical186.PackedNat
end

section
/-! A reusable full-range profile at 68 fractional bits. The direct test
links its packed expansion to the floor of the rational function. -/

open PrimeGap186

namespace Physical186.FiberTable
open PackedNat ProfileInt FiberCache

def G (i : ℕ) := (2^68 * U i) / V i

def reversedG :=
  joinBlock 30039 fixed4 (joinBlock 21645 (joinBlock 19073 fixed3 fixed2)
    (joinBlock 41580 fixed1 fixed0))

theorem G_bounds (i : ℕ) : (G i:ℝ) / 2^68 ≤ g i ∧ g i ≤ ((G i:ℝ)+1) / 2^68 := by
  have h := div_loss (2^68 * U i) (V i) (V_pos i)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,mul_assoc,← div_eq_mul_inv,
    ← g_eq] at h
  rw [G,div_le_iff₀ (by positivity : (0:ℝ)<2^68), le_div_iff₀ (by positivity : (0:ℝ)<2^68),
    mul_comm (g i)]
  exact h

theorem G_le {i : ℕ} (hi : i < N) : G i ≤ 2^68 := by
  have h := (G_bounds i).1.trans (g_bounds i hi).2
  rw [div_le_one (by positivity : (0:ℝ)<2^68)] at h
  exact_mod_cast h

def rawG := reverseMap 1 832 (fun i _ => G i) 17 N 0 0

theorem rawG_eq : rawG = mirror 832 N G := by
  rw [rawG,reverseMap_eq (by decide : 0 < N) (by decide)]
  simp only [zero_add]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem fiberChecks :
    (formula false 0 = block00 ∧ formula true 0 = block01 ∧ floorTest block00 = true) ∧
    (formula false 1 = block10 ∧ formula true 1 = block11 ∧ floorTest block10 = true) ∧
    (formula false 2 = block20 ∧ formula true 2 = block21 ∧ floorTest block20 = true) ∧
    (reversedG = rawG) := by
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem check00 : formula false 0 = block00 := fiberChecks.1.1
theorem check01 : formula true 0 = block01 := fiberChecks.1.2.1

theorem floor00 : floorTest (formula false 0) = true := by
  rw [check00]
  exact fiberChecks.1.2.2

theorem check10 : formula false 1 = block10 := fiberChecks.2.1.1
theorem check11 : formula true 1 = block11 := fiberChecks.2.1.2.1

theorem floor10 : floorTest (formula false 1) = true := by
  rw [check10]
  exact fiberChecks.2.1.2.2

theorem check20 : formula false 2 = block20 := fiberChecks.2.2.1.1
theorem check21 : formula true 2 = block21 := fiberChecks.2.2.1.2.1

theorem floor20 : floorTest (formula false 2) = true := by
  rw [check20]
  exact fiberChecks.2.2.1.2.2

theorem reversedG_eq : reversedG = mirror 832 N G :=
  fiberChecks.2.2.2.trans rawG_eq

end Physical186.FiberTable
end

section
namespace Physical186.FiberTable
open FiberCache PackedNat

def reversed : Bool → Fin 3 → ℕ
  | false, 0 => block00
  | true, 0 => block01
  | false, 1 => block10
  | true, 1 => block11
  | false, 2 => block20
  | true, 2 => block21

theorem reversed_eq (upper : Bool) (s : Fin 3) :
    reversed upper s = mirror 832 N (digit upper (ceiling s)) := by
  rw [← formula_eq]
  cases upper <;> fin_cases s
  · exact check00.symm
  · exact check10.symm
  · exact check20.symm
  · exact check01.symm
  · exact check11.symm
  · exact check21.symm

theorem W_approx : FiberApprox W := by
  intro M hM i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hM
  rcases hM with h|h|h <;> subst M
  · rw [show 68225 = ceiling 0 by decide]
    exact relative_error (s := 0) hi (floorTest_sound floor00 hi)
  · rw [show 49152 = ceiling 1 by decide]
    exact relative_error (s := 1) hi (floorTest_sound floor10 hi)
  · rw [show 46580 = ceiling 2 by decide]
    exact relative_error (s := 2) hi (floorTest_sound floor20 hi)

end Physical186.FiberTable
end

section
/-! Adjustable lane widths for the standard-order profile. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open PackedNat

def forwardG (w : ℕ) := reverseMap 832 w (fun _ x => x) 17 N 0 reversedG
def forwardGUp (w : ℕ) := forwardG w + DickmanNat.rep w N

theorem forwardG_eq (w : ℕ) : forwardG w = pack (2^w) N G := by
  rw [forwardG,reverseMap_eq (by decide : 0 < N) (by decide),reversedG_eq,mirror,mirror]
  rw [pack]
  conv_rhs => rw [pack]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have h (j : ℕ) (hj : j < N) : G (N-1-j) < 2^832 := by
    apply (G_le (by omega : N-1-j<N)).trans_lt
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  rw [get_pack (by omega : N-1-i<N) _ h, show N-1-(N-1-i)=i by omega]

theorem forwardGUp_eq {w : ℕ} (hw : 0 < w) :
    forwardGUp w = pack (2^w) N (fun i => G i+1) := by
  rw [forwardGUp,forwardG_eq,← mul_one (DickmanNat.rep w N),DickmanNat.rep_eq_pack hw,
      DickmanNat.pack_eq_packedNat]
  simp only [pack,add_mul,sum_add_distrib]

theorem forwardG_get {w i : ℕ} (hw : 69 ≤ w) (hi : i < N) :
    get w (forwardG w) i = G i := by
  rw [forwardG_eq,get_pack hi]
  exact fun _ hj => (G_le hj).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem forwardGUp_get {w i : ℕ} (hw : 69 ≤ w) (hi : i < N) :
    get w (forwardGUp w) i = G i + 1 := by
  rw [forwardGUp_eq (by omega),get_pack hi]
  intro j hj
  exact (Nat.add_le_add_right (G_le hj) _).trans_lt
    (lt_of_lt_of_le (by decide : 2^68+1 < (2:ℕ)^69) (Nat.pow_le_pow_right (by decide) hw))

end Physical186.FiberTable
end

section
/-! Reverse the full grid while moving the fields into 480-bit lanes.
Each pass swaps neighboring runs and closes the gap between them. -/

open PrimeGap186

namespace Physical186.FiberTable
open PackedNat

def directG := revResize 832 480 17 N reversedG

def directGUp := directG + DickmanNat.rep 480 N

theorem directG_eq : directG = pack (2^480) N G := by
  have h (j : ℕ) (hj : j < N) : G (N-1-j) < 2^832 :=
    (G_le (by omega : N-1-j<N)).trans_lt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hf (j : ℕ) (hj : j < N) : get 832 reversedG j < 2^480 := by
    rw [reversedG_eq,mirror,get_pack hj _ h]
    exact (G_le (by omega : N-1-j<N)).trans_lt (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [directG,revResize_eq (by decide) (by decide) hf,← forwardG_eq,
    forwardG,reverseMap_eq (by decide : 0 < N) (by decide)]

theorem directG_get {i : ℕ} (hi : i < N) : get 480 directG i = G i := by
  rw [directG_eq,← forwardG_eq,forwardG_get (by decide) hi]

theorem directGUp_get {i : ℕ} (hi : i < N) : get 480 directGUp i = G i+1 := by
  rw [directGUp,directG_eq,← forwardG_eq]
  exact forwardGUp_get (by decide) hi

end Physical186.FiberTable
end
