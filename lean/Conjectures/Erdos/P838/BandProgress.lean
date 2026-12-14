import Conjectures.Erdos.P838.BandPotential
import Conjectures.Erdos.P838.BandSparseSensor

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

def sparseBins (q : ℕ) : ℕ := 24*(q+1)

def sparseClasses (q : ℕ) : ℕ := ((q+1)*sparseBins q + 1)^2

theorem sparseClasses_pos (q : ℕ) : 0 < sparseClasses q := by
  unfold sparseClasses
  positivity

theorem sparseLog_nonneg (q : ℕ) : 0 ≤ Real.log (sparseClasses q : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (sparseClasses_pos q))

theorem sparseClasses_le (q : ℕ) : sparseClasses q ≤ 625 * (q+1)^6 := by
  change ((q+1)*(24*(q+1))+1)^2 ≤ 625 * (q+1)^6
  have hq : 1 ≤ q+1 := by omega
  have hq' : 1 ≤ (q+1)^3 := one_le_pow₀ hq
  have hq'' : (q+1)^2 ≤ (q+1)^3 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hA : (q+1)*(24*(q+1))+1 ≤ 25*(q+1)^3 := by
    have he : (q+1)*(24*(q+1)) = 24*(q+1)^2 := by ring
    rw [he]
    omega
  calc
    _ ≤ (25*(q+1)^3)^2 := Nat.pow_le_pow_left hA _
    _ = _ := by ring

theorem sparseLog_le (q : ℕ) :
    Real.log (sparseClasses q : ℝ) ≤ Real.log 625 + 6 * Real.log ((q:ℝ)+1) := by
  have hP : (0:ℝ) < sparseClasses q := by exact_mod_cast sparseClasses_pos q
  have hh : (sparseClasses q : ℝ) ≤ 625 * ((q:ℝ)+1)^6 := by exact_mod_cast sparseClasses_le q
  have h := Real.log_le_log hP hh
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by positivity)), Real.log_pow] at h
  exact h

variable {P S : Finset Pt} {step ell w : ℝ}

def BandData.timePot (d : BandData P S step ell w) (m : ℕ) (τ : ℝ) (t : ℕ) (X : Tree.State) : ℝ :=
  Tree.timePotential (fun s => (d.potential s : ℝ)) m τ t X

def BandData.extraPot (d : BandData P S step ell w) (m : ℕ) (τ κ : ℝ) (X : Tree.State) : ℝ :=
  Tree.extraPotential (fun s => (d.potential s : ℝ)) m τ κ (Real.log (sparseClasses (bandCount P step))) X

theorem BandData.timePot_ge (d : BandData P S step ell w) (m : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (t : ℕ) (X : Tree.State) : (t : ℝ) * Tree.unfinished X ≤ d.timePot m τ t X :=
  Tree.timePotential_ge _ m hτ t X (Nat.cast_nonneg _)

theorem BandData.timePot_nonneg (d : BandData P S step ell w) (m : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (t : ℕ) (X : Tree.State) : 0 ≤ d.timePot m τ t X :=
  Tree.timePotential_nonneg _ m hτ t X (Nat.cast_nonneg _)

theorem BandData.extraPot_nonneg (d : BandData P S step ell w) (m : ℕ) (τ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (X : Tree.State) : 0 ≤ d.extraPot m τ κ X :=
  Tree.extraPotential_nonneg _ m τ hκ (sparseLog_nonneg _) X (Nat.cast_nonneg _)

theorem BandData.timePot_initial (d : BandData P S step ell w) (m : ℕ) {τ L : ℝ} (hτ : 0 < τ)
    (X : Tree.State) (hs : X.s ⊆ S) (hL : Tree.entropy X ≤ L) :
    d.timePot m τ 0 X ≤ (m : ℝ)^2 + (4/τ)*L + 16 * Real.sqrt τ *
      ((bandCount P step : ℝ) * bandHeightBound step ell w) :=
  Tree.timePotential_initial _ m hτ X hL (by exact_mod_cast d.potential_le hs)

theorem BandData.extraPot_initial (d : BandData P S step ell w) (m : ℕ) (τ : ℝ) {κ L : ℝ} (hκ : 0 ≤ κ)
    (X : Tree.State) (hs : X.s ⊆ S) (hL : Tree.entropy X ≤ L) :
    d.extraPot m τ κ X ≤ (m : ℝ)^2 + κ*L + 16 * Real.sqrt τ *
      Real.log (sparseClasses (bandCount P step)) * ((bandCount P step : ℝ) * bandHeightBound step ell w) :=
  Tree.extraPotential_initial _ m τ hκ (sparseLog_nonneg _) X hL (by exact_mod_cast d.potential_le hs)

theorem BandData.sensor_potential_mono (d : BandData P S step ell w)
    {X : Tree.State} (Z : Tree.Sensor X) :
    Z.E (fun o => (d.potential (Z.step o).s : ℝ)) ≤ (d.potential X.s : ℝ) :=
  Z.potential_nonincrease (fun s => (d.potential s : ℝ))
    (fun _ _ h => Nat.cast_le.mpr (d.potential_mono h))

theorem BandData.heavy_progress (d : BandData P S step ell w)
    (X : Tree.State) (hX : 1 < X.s.card) {m : ℕ} (hm : 0 < m)
    {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 ≤ κ) (t : ℕ)
    {a : Pt} (ha : a ∈ X.s) (hHeavy : ((m : ℝ)^2)⁻¹ < X.μ a) :
    let Z := Tree.heavySensor X a
    (∀ o ∈ Z.obs, ∀ b ∈ (Z.step o).s, 0 ≤ Tree.posteriorGain X (Z.step o) b) ∧
    Z.E (fun o => d.timePot m τ (t+1) (Z.step o)) ≤ d.timePot m τ t X ∧
    Z.E (fun o => d.extraPot m τ κ (Z.step o)) + Tree.expectedGain Z ≤ d.extraPot m τ κ X := by
  let Z := Tree.heavySensor X a
  have hGain : ∀ o ∈ Z.obs, ∀ b ∈ (Z.step o).s, 0 ≤ Tree.posteriorGain X (Z.step o) b :=
    fun _ ho _ hb => Tree.Sensor.ofMap_gain_nonneg X (Tree.atomMap a) ho hb
  have he : 0 ≤ Tree.expectedGain Z := (X.avg_const 0) ▸ Z.avg_le_expectedGain (fun _ => 0) hGain
  have hU := Tree.heavySensor_potential_drop X ha hX
  change X.μ a ≤ Tree.unfinished X - Z.E (fun o => Tree.unfinished (Z.step o)) at hU
  have hP := d.sensor_potential_mono Z
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hsq := sq_pos_of_pos hmR
  let δU := Tree.unfinished X - Z.E (fun o => Tree.unfinished (Z.step o))
  let δP := (d.potential X.s : ℝ) - Z.E (fun o => (d.potential (Z.step o).s : ℝ))
  have hδU : 0 ≤ δU := (X.law.pos a ha).le.trans hU
  have hδP : 0 ≤ δP := sub_nonneg.mpr hP
  have hMU : 1 ≤ (m:ℝ)^2 * δU := by
    have hh := (div_le_iff₀ hsq).mp (by simpa [one_div] using hHeavy.le.trans hU :
      1 / (m:ℝ)^2 ≤ δU)
    rwa [mul_comm]
  refine ⟨hGain, ?_, ?_⟩
  · apply Z.timePotential_le
    change 1 ≤ ((m : ℝ)^2+t+1)*δU + (4/τ)*Tree.expectedGain Z + (16*Real.sqrt τ)*δP
    have h₁ := mul_le_mul_of_nonneg_right
      (show (m:ℝ)^2 ≤ (m:ℝ)^2+t+1 by linarith [Nat.cast_nonneg (α := ℝ) t]) hδU
    have h₂ := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hτ.le) he
    have h₃ := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (Real.sqrt_nonneg τ)) hδP
    linarith
  · have h := Z.extraPotential_le (fun s => (d.potential s : ℝ)) m τ κ
      (Real.log (sparseClasses (bandCount P step))) (fun _ => 0) ?_
    · rw [X.avg_const, sub_zero] at h
      exact h
    · rw [X.avg_const, sub_zero]
      change Tree.expectedGain Z ≤ (m:ℝ)^2*δU + κ*Tree.expectedGain Z +
        (16*Real.sqrt τ*Real.log (sparseClasses (bandCount P step)))*δP
      have h₂ := mul_nonneg hκ he
      have h₃ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16)
        (Real.sqrt_nonneg τ)) (sparseLog_nonneg (bandCount P step))) hδP
      linarith [Tree.heavySensor_expectedGain_le X a, Real.log_two_lt_d9.le]

theorem BandData.sparse_progress (d : BandData P S step ell w) (X : Tree.State) (hs : X.s ⊆ S)
    (m : ℕ) {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 ≤ κ) (t : ℕ)
    (hAtom : ∀ a ∈ X.s, X.μ a ≤ 1/4)
    (hSmall : ∀ r, Poset.comparableProb X.s (d.reversal r) X.μ ≤ τ) :
    ∃ Z : Tree.Sensor X,
      (∀ o ∈ Z.obs, ∀ b ∈ (Z.step o).s, 0 ≤ Tree.posteriorGain X (Z.step o) b) ∧
      Z.E (fun o => d.timePot m τ (t+1) (Z.step o)) ≤ d.timePot m τ t X ∧
      Z.E (fun o => d.extraPot m τ κ (Z.step o)) + Tree.expectedGain Z ≤ d.extraPot m τ κ X := by
  obtain ⟨Z,_,hGainEq,hExpected,hDrop⟩ :=
    d.exists_sparse_sensor X hs (R := sparseBins (bandCount P step)) le_rfl hτ hAtom hSmall
  have hGain : ∀ o ∈ Z.obs, ∀ a ∈ (Z.step o).s, 0 ≤ Tree.posteriorGain X (Z.step o) a := by
    intro o ho a ha
    rw [hGainEq o ho a ha]
    exact neg_nonneg.mpr (Real.log_nonpos (Z.law.pos o ho).le (Z.outcome_le_one ho))
  have he : 0 ≤ Tree.expectedGain Z := (X.avg_const 0) ▸ Z.avg_le_expectedGain (fun _ => 0) hGain
  let δU := Tree.unfinished X - Z.E (fun o => Tree.unfinished (Z.step o))
  let δP := (d.potential X.s : ℝ) - Z.E (fun o => (d.potential (Z.step o).s : ℝ))
  have hδU : 0 ≤ δU := sub_nonneg.mpr Z.unfinished_mono
  have hh : 0 < 16 * Real.sqrt τ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hτ)
  have hδP : 1 ≤ (16*Real.sqrt τ)*δP := by
    change 1 / (16*Real.sqrt τ) ≤ δP at hDrop
    have h : 1 ≤ δP * (16*Real.sqrt τ) := (div_le_iff₀ hh).mp hDrop
    simpa only [mul_comm] using h
  refine ⟨Z,hGain,?_,?_⟩
  · apply Z.timePotential_le
    change 1 ≤ ((m : ℝ)^2+t+1)*δU + (4/τ)*Tree.expectedGain Z + (16*Real.sqrt τ)*δP
    have h₁ := mul_nonneg (show (0:ℝ) ≤ (m:ℝ)^2+t+1 by positivity) hδU
    have h₂ := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hτ.le) he
    linarith
  · have h := Z.extraPotential_le (fun s => (d.potential s : ℝ)) m τ κ
      (Real.log (sparseClasses (bandCount P step))) (fun _ => 0) ?_
    · rw [X.avg_const, sub_zero] at h
      exact h
    · rw [X.avg_const, sub_zero]
      change Tree.expectedGain Z ≤ (m:ℝ)^2*δU + κ*Tree.expectedGain Z +
        (16*Real.sqrt τ*Real.log (sparseClasses (bandCount P step)))*δP
      have h₁ := mul_nonneg (sq_nonneg (m:ℝ)) hδU
      have h₂ := mul_nonneg hκ he
      have h₃ := mul_le_mul_of_nonneg_right hδP (sparseLog_nonneg (bandCount P step))
      change Tree.expectedGain Z ≤ Real.log (sparseClasses (bandCount P step)) at hExpected
      nlinarith

theorem BandData.dense_progress (d : BandData P S step ell w)
    {X : Tree.State} (Z : Tree.Sensor X) (m : ℕ) {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 ≤ κ) (t : ℕ)
    (z : Pt → ℝ) (hGain : ∀ o ∈ Z.obs, ∀ b ∈ (Z.step o).s, z b ≤ Tree.posteriorGain X (Z.step o) b)
    (hDense : τ/4 ≤ X.avg z) (hExtra : Tree.expectedGain Z ≤ X.avg z + κ*X.avg z) :
    Z.E (fun o => d.timePot m τ (t+1) (Z.step o)) ≤ d.timePot m τ t X ∧
    Z.E (fun o => d.extraPot m τ κ (Z.step o)) + Tree.expectedGain Z - X.avg z ≤ d.extraPot m τ κ X := by
  have he := Z.avg_le_expectedGain z hGain
  let δU := Tree.unfinished X - Z.E (fun o => Tree.unfinished (Z.step o))
  let δP := (d.potential X.s : ℝ) - Z.E (fun o => (d.potential (Z.step o).s : ℝ))
  have hδU : 0 ≤ δU := sub_nonneg.mpr Z.unfinished_mono
  have hδP : 0 ≤ δP := sub_nonneg.mpr (d.sensor_potential_mono Z)
  constructor
  · apply Z.timePotential_le
    change 1 ≤ ((m : ℝ)^2+t+1)*δU + (4/τ)*Tree.expectedGain Z + (16*Real.sqrt τ)*δP
    have h₁ := mul_nonneg (show (0:ℝ) ≤ (m:ℝ)^2+t+1 by positivity) hδU
    have h₂ := mul_le_mul_of_nonneg_left (hDense.trans he) (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hτ.le)
    have h₂' : (4/τ)*(τ/4) = 1 := by field_simp
    have h₃ := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (Real.sqrt_nonneg τ)) hδP
    linarith
  · apply Z.extraPotential_le
    change Tree.expectedGain Z - X.avg z ≤ (m:ℝ)^2*δU + κ*Tree.expectedGain Z +
      (16*Real.sqrt τ*Real.log (sparseClasses (bandCount P step)))*δP
    have h₁ := mul_nonneg (sq_nonneg (m:ℝ)) hδU
    have h₂ := mul_le_mul_of_nonneg_left he hκ
    have h₃ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16)
      (Real.sqrt_nonneg τ)) (sparseLog_nonneg (bandCount P step))) hδP
    linarith

theorem BandData.idle_progress (d : BandData P S step ell w) (X : Tree.State)
    (hX : X.s.card = 1) (m : ℕ) (τ κ : ℝ) (t : ℕ) :
    let Z := Tree.idleSensor X
    (∀ o ∈ Z.obs, ∀ a ∈ (Z.step o).s, 0 ≤ Tree.posteriorGain X (Z.step o) a) ∧
    Z.E (fun o => d.timePot m τ (t+1) (Z.step o)) ≤ d.timePot m τ t X ∧
    Z.E (fun o => d.extraPot m τ κ (Z.step o)) + Tree.expectedGain Z ≤ d.extraPot m τ κ X := by
  have hU : Tree.unfinished X = 0 := by rw [Tree.unfinished_spec]; simp [hX]
  dsimp only
  refine ⟨fun o ho a ha => ?_, ?_, ?_⟩
  · exact le_of_eq (sub_self _).symm
  · rw [Tree.idleSensor_E]
    change d.timePot m τ (t+1) X ≤ d.timePot m τ t X
    simp [BandData.timePot, Tree.timePotential, hU]
  · rw [Tree.idleSensor_E, Tree.idleSensor_expectedGain, add_zero]
    exact le_rfl

theorem BandData.nondense_progress (d : BandData P S step ell w) (X : Tree.State) (hs : X.s ⊆ S)
    {m : ℕ} (hm : 2 ≤ m) {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 ≤ κ) (t : ℕ)
    (hSmall : (∀ a ∈ X.s, X.μ a ≤ ((m : ℝ)^2)⁻¹) →
      ∀ r, Poset.comparableProb X.s (d.reversal r) X.μ ≤ τ) :
    ∃ Z : Tree.Sensor X,
      (∀ o ∈ Z.obs, ∀ a ∈ (Z.step o).s, 0 ≤ Tree.posteriorGain X (Z.step o) a) ∧
      Z.E (fun o => d.timePot m τ (t+1) (Z.step o)) ≤ d.timePot m τ t X ∧
      Z.E (fun o => d.extraPot m τ κ (Z.step o)) + Tree.expectedGain Z ≤ d.extraPot m τ κ X := by
  by_cases hX : X.s.card = 1
  · exact ⟨Tree.idleSensor X, d.idle_progress X hX m τ κ t⟩
  have hX' : 1 < X.s.card := by
    have h := card_pos.mpr X.law.nonempty
    omega
  by_cases hH : ∃ a ∈ X.s, ((m : ℝ)^2)⁻¹ < X.μ a
  · obtain ⟨a,ha,hA⟩ := hH
    exact ⟨Tree.heavySensor X a, d.heavy_progress X hX' (by omega) hτ hκ t ha hA⟩
  have hA : ∀ a ∈ X.s, X.μ a ≤ ((m:ℝ)^2)⁻¹ :=
    fun a ha => le_of_not_gt (fun h => hH ⟨a,ha,h⟩)
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hM : ((m:ℝ)^2)⁻¹ ≤ 1/4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  exact d.sparse_progress X hs m hτ hκ t (fun a ha => (hA a ha).trans hM) (hSmall hA)

end Erdos838
