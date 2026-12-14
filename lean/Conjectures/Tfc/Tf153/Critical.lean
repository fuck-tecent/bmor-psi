import Conjectures.Tfc.Tf153.Base

open TF153Prior TF153Prior.TfcTf000 MeasureTheory Filter Topology Set
open CriticalScale SmallSetInteraction HardCap

namespace Gap153

/- The compactness argument uses the estimates of team109 in
   Conjectures.Tfc.Tf022Part01.FixedShapeCompact and FixedExplicitSubseq
   (f3a5992f2, Apache-2.0) via the adaptation of lmhy006, TF-022-02
   (7181827ae) in Conjectures.Tfc.Tf022Part05.Tf022Part01Group3. -/

private theorem as_frozen {N : ℕ} {α p q : ℝ} {u : Profile N}
    (hu : IsGroundState ⟨N,α,p,q⟩ u) : frozenGround N α p q u := by
  let a : Parameters := ⟨N,α,p,q⟩
  obtain ⟨⟨h₂,hq⟩,hnz,hP⟩ := hu.isPohozaevCompetitor
  refine ⟨⟨h₂,hq,hnz,(pohozaev_eq_localEnergy a u).symm.trans hP⟩,
    hu.isSolution.2.1,hu.isSolution.2.2.2,?_⟩
  rintro w ⟨h₂',hq',hne,hP'⟩
  exact hu.minimizes w ⟨⟨h₂',hq'⟩,hne,(pohozaev_eq_localEnergy a w).trans hP'⟩

private theorem scaled_integrable {a : Parameters} {v : Profile a.N}
    (hv : IsGroundState a v) {r l : ℝ} (M : ℝ) (hl : 0 < l)
    (hr : 2 ≤ r) (hrq : r ≤ a.q) :
    Integrable (absPow r (fun x => v (l • x) / M)) (lebesgue a.N) := by
  have hd := hv.isSolution.1.dilate (inv_pos.mpr hl)
  have hu : AdmissibleFunction a (fun x => v (l • x) / M) := by
    simpa only [dilate, inv_inv, div_eq_mul_inv] using
      (show AdmissibleFunction a (fun x => dilate l⁻¹ v x * M⁻¹) from
        ⟨hd.1.mul_const _, hd.2.mul_const _⟩)
  exact hu.absPow_integrable_between hv.isAdmissible hr hrq

private theorem bubble_three : bubbleV 3 1 = W := by
  have hs : bubbleScale 3 1 = 2 := by
    norm_num [bubbleScale, Real.Gamma_one, Real.Gamma_two, Real.rpow_neg_one]
  funext x
  norm_num [bubbleV, hs, W, Real.rpow_neg_one]

private theorem mass_three : (∫ x, (W x)^3) = J := by
  let g := fun r : ℝ => ((1 + r^2/4)⁻¹)^3
  have h := integral_fun_norm_addHaar (volume : Measure (Space 3)) g
  have hdim : Module.finrank ℝ (Space 3) = 3 := by simp [Space]
  rw [hdim,nsmul_eq_mul,smul_eq_mul,unit_volume_real (by decide)] at h
  have hrad : (∫ r in Ioi (0:ℝ), r^(3-1:ℕ) • g r) =
      (2:ℝ)^3 * (ProbabilityTheory.beta (3/2) (3/2)/2) := by
    have hh := radial_beta (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ)<3)
      (by norm_num : (0:ℝ)<2)
    rw [show ((2:ℝ)^3)=(2:ℝ)^(3:ℝ) by norm_num, ←hh]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only
    rw [smul_eq_mul, show (3:ℝ)-1=2 by norm_num, Real.rpow_two,
      show -(((3:ℝ)+3)/2)= -((3:ℕ):ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    norm_num [g]
  change (∫ x : Space 3, g ‖x‖) = 2*Real.pi^2
  rw [h,hrad,ProbabilityTheory.beta]
  have hΓ : Real.Gamma (3/2) = Real.sqrt Real.pi / 2 := by
    rw [show (3:ℝ)/2 = 1/2+1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hπ : Real.pi^((3:ℝ)/2) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, show (3:ℝ)/2 = 1+1/2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one]
  push_cast
  rw [Real.Gamma_add_one (by norm_num : (3:ℝ)/2 ≠ 0),show (3:ℝ)/2+3/2=2+1 by norm_num,
    Real.Gamma_add_one (by norm_num : (2:ℝ)≠0), Real.Gamma_two, hΓ, hπ]
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  nlinarith [Real.sq_sqrt Real.pi_pos.le]


set_option maxHeartbeats 1200000 in
private theorem subsequence_three {q : ℕ → ℝ} {u : ℕ → Profile 3}
    (hq : Tendsto q atTop (𝓝 6)) (hqr : ∀ j, 6 < q j)
    (hg : ∀ j, IsGroundState ⟨3,1,4,q j⟩ (u j)) : Critical ∧ Model := by
  let a := fun j => (⟨3,1,4,q j⟩ : Parameters)
  have hn : 1 ≤ (3:ℕ) := by decide
  have ha : (0:ℝ) < 1 := by norm_num
  have han : (1:ℝ) < min 2 ((3:ℕ):ℝ) := by norm_num
  have hp : (2:ℝ) < 4 := by norm_num
  have hr : (6:ℝ) = 2 * ((3:ℕ):ℝ) * 4 / (((3:ℕ):ℝ) + 1) := by norm_num
  have hq' := hq
  have hqr' := hqr
  rw [hr] at hq' hqr'
  have hfg j := as_frozen (hg j)
  choose z v R hwit using fun j => exists_centeredWitness (hg j) hp
  have hvgs j : IsGroundState (a j) (v j) := (hwit j).2.2.2.2.2.2.1
  obtain ⟨_,hMt,_,_,_,V,φ,hφ,_,hV,hw,_,hIV,hEq,hceil⟩ :=
    fixed_energy_ceiling hn ha han hp hq' hqr' hfg z v R hwit
  -- Identify the potential on this subsequence by a further explicit limit.
  obtain ⟨τ,hτ,_,hτV,_⟩ :=
    fixed_explicit_subsequence hn ha han hp (hq'.comp hφ.tendsto_atTop)
      (fun n => hqr' (φ n)) (fun n => hfg (φ n)) (z ∘ φ) (v ∘ φ) (R ∘ φ)
      (fun n => hwit (φ n))
  have hW : (V : Profile 3) = W := by
    rw [← bubble_three]
    funext x
    exact tendsto_nhds_unique
      ((hV.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)).comp hτ.tendsto_atTop)
      (hτV.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
  rw [hW, show (2:ℝ) * ((3:ℕ):ℝ) / (((3:ℕ):ℝ) - 1) = ((3:ℕ):ℝ) by norm_num] at hIV
  simp only [Real.rpow_natCast] at hIV
  rw [hW, show (((3:ℕ):ℝ) + 1) / (((3:ℕ):ℝ) - 1) = 2 by norm_num] at hEq
  simp only [Real.rpow_two] at hEq
  refine ⟨?_,hEq,hIV,mass_three⟩
  let b := fun x => (V x)^(((6:ℝ)-4)⁻¹)
  have hpow : absPow 6 b = fun x => (W x)^3 := by
    funext x
    have hx : 0 < W x := by unfold W; positivity
    dsimp only [absPow,b]
    rw [hW,abs_of_pos (Real.rpow_pos_of_pos hx _),←Real.rpow_mul hx.le,
      show ((6:ℝ)-4)⁻¹ * 6 = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hbi : Integrable (absPow 6 b) (lebesgue 3) := by rw [hpow]; exact hIV
  have hJ : localLq 6 b = J := by rw [localLq,hpow]; exact mass_three
  have hpos : 0 < localLq 6 b := by rw [hJ]; unfold J; positivity
  let M := fun j => essSup (u j) (lebesgue 3)
  have hM j : 0 < M j := (peak_ae_bound (hg j)).2
  obtain ⟨e,ψ,hψ,he⟩ := subsequence_cost (by norm_num : (1:ℝ)<4)
    (fun n => le_trans (by norm_num : (2:ℝ)≤6) (hqr (φ n)).le) (fun n => hg (φ n))
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hcost := hceil σ e hσ he
  rw [←hr] at hcost
  have hve : Tendsto (fun n => energy (a (σ n)) (v (σ n))) atTop (𝓝 e) := by
    apply he.congr'
    apply Eventually.of_forall
    intro n
    exact le_antisymm ((hg (σ n)).minimizes _ (hvgs (σ n)).isPohozaevCompetitor)
      ((hvgs (σ n)).minimizes _ (hg (σ n)).isPohozaevCompetitor)
  have hC := scaled_energy_no_loss (by norm_num : 0 < ((3:ℕ):ℝ)) ha
    (by norm_num : (1:ℝ)<4) hr (by norm_num) (fun n => hqr (σ n)) (fun n => hM (σ n))
    (hMt.comp hσ.tendsto_atTop) (fun n => hvgs (σ n)) hpos hbi hve hcost
  rw [←hr] at hw
  have heq := (hC
    (fun n => scaled_integrable (hvgs (σ n)) (M (σ n))
      (Real.rpow_pos_of_pos (hM (σ n)) _) (by norm_num) (hqr (σ n)).le)
    (fun x => (hw.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)).comp
      hψ.tendsto_atTop)).1
  rw [hJ] at heq
  norm_num at heq
  have heJ : e = J / 24 := by linarith
  refine ⟨q ∘ σ, u ∘ σ, hq.comp hσ.tendsto_atTop, fun n => hqr (σ n), fun n => hg (σ n), ?_⟩
  rw [←heJ]
  exact he

theorem criticalModel (h : ExistG) : Critical ∧ Model := by
  let q := fun n : ℕ => 6 + 1 / ((n:ℝ)+1)
  have hq : Tendsto q atTop (𝓝 6) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 6
  have hqr (n : ℕ) : 6 < q n := lt_add_of_pos_right _ (by positivity)
  have had (j : ℕ) : (⟨3,1,4,q j⟩ : Parameters).IsAdmissible := by
    norm_num [Parameters.IsAdmissible]
    exact hqr j
  choose u hu using fun j => h _ (had j)
  exact subsequence_three hq hqr hu

end Gap153
