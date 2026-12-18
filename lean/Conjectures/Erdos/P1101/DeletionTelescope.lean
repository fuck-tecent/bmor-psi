import Mathlib
import Conjectures.Erdos.P1101.BlockSampling
import Conjectures.Erdos.P1101.BlockEnergy
import Conjectures.Erdos.P1101.BlockComparison
import Conjectures.Erdos.P1101.DeletionStages

noncomputable section
open scoped Classical BigOperators
open Module

namespace Conjectures.Erdos.P1101
open BlockSampling BlockEnergy

variable {cfg : BlockParams} {Q U : Finset ℕ} (data : BlockData cfg Q U)
  (coeff : ℕ → ℤ) (π : PoolOrder U) (noise : cfg.sched.Noise) {i j d : ℕ} {x_pos : Fin U.card}

def stageTest (data : BlockData cfg Q U) (coeff : ℕ → ℤ) (π : PoolOrder U)
    (noise : cfg.sched.Noise) (j d val : ℕ) : Prop :=
  bgTestPasses (freeGrid (stageState data coeff π noise d j) (cfg.sched.A_set π noise j d))
    (axisVec (stageState data coeff π noise d j)) cfg.r cfg.X cfg.Y val

def UniformBgSupply (data : BlockData cfg Q U) (coeff : ℕ → ℤ) : Prop :=
  ∀ (π : PoolOrder U) (noise : cfg.sched.Noise) (j d : ℕ), j ≤ cfg.J → d + j ≤ cfg.J + 1 →
    PriorStage data coeff π noise j d →
    ((U.filter (fun val => ¬stageTest data coeff π noise j d val)).card : ℝ) ≤
      cfg.ε * ((U.card - cfg.sched.top 0 : ℕ) : ℝ)

theorem stageTest_prefix {π π' : PoolOrder U} (ha : AgreeFirst π π' (cfg.sched.top 0))
    (hj : j ≤ cfg.J) (d val : ℕ) :
    stageTest data coeff π noise j d val ↔ stageTest data coeff π' noise j d val := by
  let pass := fun (pack : PackedStage Q U) sel =>
    bgTestPasses (freeGrid pack.2 sel) (axisVec pack.2) cfg.r cfg.X cfg.Y val
  change pass (stagePack data coeff π noise d j) (cfg.sched.A_set π noise j d) ↔
    pass (stagePack data coeff π' noise d j) (cfg.sched.A_set π' noise j d)
  rw [stage_prefix data coeff noise ha (Nat.le_succ_of_le hj), cfg.sched.agree_A ha noise hj d]

def deletionScale (cfg : BlockParams) (i : ℕ) := cfg.b ^ (-2 * ((cfg.J - i : ℕ) : ℤ))

theorem deletionScale_pos (cfg : BlockParams) (i : ℕ) : 0 < deletionScale cfg i :=
  zpow_pos cfg.b_pos _

theorem deletionScale_le (cfg : BlockParams) (i : ℕ) : deletionScale cfg i ≤ 1 :=
  zpow_le_one_of_nonpos₀ cfg.b_one (by omega)

theorem deletionScale_step (hi : i < cfg.J) :
    deletionScale cfg i * ((cfg.m : ℝ) ^ cfg.a) ^ 2 = deletionScale cfg (i + 1) := by
  rw [← cfg.hb, deletionScale, deletionScale, ← zpow_natCast, ← zpow_add₀ cfg.b_pos.ne']
  congr 1
  omega

theorem deletion_initial_link (d : ℕ) (other : PoolOrder U) :
    Nonempty (GridLink (stageState data coeff π noise d 0)
      (stageState data coeff other noise (d + 1) 0) (deletionScale cfg 0) 1) := by
  have hscale : deletionScale cfg 0 = (cfg.m : ℝ) ^ (-cfg.θ) := by
    rw [deletionScale, Nat.sub_zero, cfg.hscale]
  have hfirst : cfg.lam_d (d + 1) = deletionScale cfg 0 * cfg.lam_d d := by
    rw [cfg.lam_succ, hscale]
  have hsecond : cfg.R_d (d + 1) = deletionScale cfg 0 * cfg.R_d d := by
    rw [cfg.rad_succ, hscale]
  suffices ∀ (lam rad : ℝ) (hlam : 0 < lam), lam = deletionScale cfg 0 * cfg.lam_d d →
      rad = deletionScale cfg 0 * cfg.R_d d →
      Nonempty (GridLink (initDigitGrid Q U coeff (cfg.lam_d d) (cfg.R_d d) (cfg.lam_pos d) data.posU)
        (initDigitGrid Q U coeff lam rad hlam data.posU) (deletionScale cfg 0) 1) from
    this _ _ (cfg.lam_pos (d + 1)) hfirst hsecond
  rintro _ _ _ rfl rfl
  exact ⟨init_depth_link Q coeff (cfg.lam_pos d) (cfg.rad_pos d) (deletionScale_pos cfg 0)
    (deletionScale_le cfg 0) data.posU⟩

theorem deletion_carry_link {src dst : PackedStage Q U} {sel nextSel block nextBlock : Finset ℕ}
    {digit mult : ℕ} (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hi : i < cfg.J)
    (link : GridLink src.2 dst.2 (deletionScale cfg i) mult)
    (hx : digit ∈ sel) (hsel : sel ⊆ U \ src.2.retained) (hblock : block ⊆ sel.erase digit)
    (hpool : block ⊆ U) (hnext : nextBlock ⊆ U)
    (hcharge : ∑ val ∈ block, deltaCharge cfg.m src.2 sel digit val ≤ cfg.a)
    (hshift : nextSel = sel.erase digit) (hsame : nextBlock = block) :
    ∃ factor : ℕ, 1 ≤ factor ∧ (factor : ℝ) ≤ cfg.b ∧ Nonempty (GridLink
      (packedCarry cfg src sel block hpool).2 (packedCarry cfg dst nextSel nextBlock hnext).2
      (deletionScale cfg (i + 1)) (mult * factor)) := by
  subst nextSel nextBlock
  have hcontract := (deletionScale_step hi).le.trans (deletionScale_le cfg (i + 1))
  have hshort := cfg.hshort
  rw [cfg.hb] at hshort
  obtain ⟨factor, hpos, hbound, hlink⟩ := carry_step_link cfg.hm_two hpair link hx hsel hblock
    cfg.t_pos cfg.hradius cfg.ha hcharge hshort (deletionScale_pos cfg i).le
    (deletionScale_le cfg i) hcontract
  rw [deletionScale_step hi] at hlink
  rw [← cfg.hb] at hbound
  exact ⟨factor, hpos, hbound, hlink⟩

theorem iterated_deletion_link (hx : x_pos ∈ cfg.sched.blockPos U.card j) (hd : d + j ≤ cfg.J)
    (hij : i ≤ j) (hcharge : ∀ idx < i, chargeAt data coeff π noise idx j d x_pos ≤ cfg.a) :
    ∃ mult : ℕ, 1 ≤ mult ∧ (mult : ℝ) ≤ cfg.b ^ i ∧
      Nonempty (GridLink (stageState data coeff π noise d i)
        (stageState data coeff (shiftDelete x_pos π) noise (d + 1) i) (deletionScale cfg i) mult) := by
  have hj : j ≤ cfg.J := by omega
  have hdepth : d ≤ cfg.J + 1 := by omega
  induction i with
  | zero => exact ⟨1, le_rfl, by simp, deletion_initial_link data coeff π noise d _⟩
  | succ idx ih =>
    have hlt : idx < j := hij
    obtain ⟨mult, hpos, hbound, ⟨link⟩⟩ := ih hlt.le (fun k hk => hcharge k (by omega))
    have hpool : cfg.sched.C_set π idx ⊆ U := slice_pool π _ _
    have hother : cfg.sched.C_set (shiftDelete x_pos π) idx ⊆ U := slice_pool _ _ _
    obtain ⟨factor, hf, hfb, hlink⟩ := deletion_carry_link
      (src := stagePack data coeff π noise d idx)
      (dst := stagePack data coeff (shiftDelete x_pos π) noise (d + 1) idx)
      data.pairU (hlt.trans_le hj) link (marked_in_stage π noise hx hlt.le hj hdepth)
      (stage_available data coeff π noise idx d) (earlier_block_erase π noise hx hlt hj hdepth)
      hpool hother (hcharge idx (Nat.lt_succ_self _))
      (cfg.sched.shift_A π noise data.pool_size.le hx hlt.le hj hdepth) (cfg.sched.shift_C π hx hlt)
    refine ⟨mult * factor, Nat.mul_pos hpos hf, ?_, hlink⟩
    rw [Nat.cast_mul, pow_succ]
    exact mul_le_mul hbound hfb (Nat.cast_nonneg _) (pow_nonneg cfg.b_pos.le _)

theorem shifted_marked_success (hx : x_pos ∈ cfg.sched.blockPos U.card j) (hd : d + j ≤ cfg.J)
    (hcharge : ∀ idx < j, chargeAt data coeff π noise idx j d x_pos ≤ cfg.a)
    (htest : stageTest data coeff (shiftDelete x_pos π) noise j (d + 1) (elem π x_pos)) :
    rowSuccess (stageState data coeff π noise d j) (cfg.sched.A_set π noise j d) cfg.r cfg.X
      (elem π x_pos) := by
  have hj : j ≤ cfg.J := by omega
  have hdepth : d ≤ cfg.J + 1 := by omega
  have hmem := elem_mem π x_pos
  obtain ⟨mult, _, hbound, ⟨link⟩⟩ := iterated_deletion_link data coeff π noise hx hd le_rfl hcharge
  have hX := zero_lt_one.trans_le cfg.X_one
  have hsize := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hbound.trans (pow_le_pow_right₀ cfg.b_one hj)) hX.le) cfg.hY.le).trans
      (cfg.hsize.trans (data.u_range _ hmem).1)
  unfold stageTest at htest
  rw [cfg.sched.shift_A π noise data.pool_size.le hx le_rfl hj hdepth] at htest
  exact link_transfer_success data.pairU (data.copQ hmem) (stage_available data coeff π noise j d)
    (marked_in_stage π noise hx le_rfl hj hdepth) (data.posU _ hmem) link (deletionScale_le cfg j)
    hX cfg.hY hsize htest

theorem shifted_last_success (hx : x_pos ∈ cfg.sched.blockPos U.card j) (hd : d + j ≤ cfg.J)
    (hcharge : ∀ idx < j, chargeAt data coeff π noise idx j d x_pos ≤ cfg.a)
    {last : Fin U.card} (hlast : last.val + 1 = U.card)
    (htest : stageTest data coeff (shiftDelete x_pos π) noise j (d + 1)
      (elem (shiftDelete x_pos π) last)) :
    rowSuccess (stageState data coeff π noise d j) (cfg.sched.A_set π noise j d) cfg.r cfg.X
      (elem π x_pos) := by
  rw [shift_last π x_pos hlast] at htest
  exact shifted_marked_success data coeff π noise hx hd hcharge htest

theorem shifted_background_failure (supply : UniformBgSupply data coeff) (x_pos : Fin U.card)
    (hj : j ≤ cfg.J) (hd : d + j ≤ cfg.J + 1) :
    prob (fun pt : PoolOrder U × cfg.sched.Noise =>
      PriorStage data coeff (shiftDelete x_pos pt.1) pt.2 j d ∧
      ¬stageTest data coeff (shiftDelete x_pos pt.1) pt.2 j d (elem pt.1 x_pos)) ≤ cfg.ε :=
  cfg.sched.shifted_test_bound data.pool_size x_pos cfg.hε.le
    (fun ref hnoise => PriorStage data coeff ref hnoise j d)
    (fun ref hnoise val => ¬stageTest data coeff ref hnoise j d val)
    (fun _ _ ha hnoise => prior_prefix data coeff hnoise ha (Nat.le_succ_of_le hj) d)
    (fun _ _ ha hnoise val => not_congr (stageTest_prefix data coeff hnoise ha hj d val))
    (fun ref hnoise hp => by
      refine le_trans (le_of_eq ?_) (supply ref hnoise j d hj hd hp)
      exact congrArg (fun sel : Finset ℕ => (sel.card : ℝ)) (@Finset.filter_congr_decidable _ U _ _ _))

def rowFails (data : BlockData cfg Q U) (coeff : ℕ → ℤ) (j d : ℕ)
    (pt : PoolOrder U × cfg.sched.Noise) (row : Fin U.card) : Prop :=
  ¬rowSuccess (stageState data coeff pt.1 pt.2 d j) (cfg.sched.A_set pt.1 pt.2 j d) cfg.r cfg.X
    (elem pt.1 row)

theorem marked_row_failure (supply : UniformBgSupply data coeff)
    (hx : x_pos ∈ cfg.sched.blockPos U.card j) (hd : d + j ≤ cfg.J) :
    prob (fun pt => rowFails data coeff j d pt x_pos) ≤
      prob (fun pt : PoolOrder U × cfg.sched.Noise => ¬PriorStage data coeff pt.1 pt.2 j (d + 1)) +
        (j + 1 : ℕ) * cfg.ε := by
  let prior := fun ref hnoise => PriorStage data coeff ref hnoise j (d + 1)
  rw [← cfg.sched.prior_shift x_pos prior]
  refine marked_failure (j := j) (ε := cfg.ε) (fun pt => rowFails data coeff j d pt x_pos)
    (fun pt => ¬prior (shiftDelete x_pos pt.1) pt.2) (fun pt => prior (shiftDelete x_pos pt.1) pt.2 ∧
      ¬stageTest data coeff (shiftDelete x_pos pt.1) pt.2 j (d + 1) (elem pt.1 x_pos))
    (fun idx pt => cfg.a < chargeAt data coeff pt.1 pt.2 idx j d x_pos) ?_
    (shifted_background_failure data coeff supply x_pos (d := d + 1) (by omega : j ≤ cfg.J) (by omega))
    (fun _ hi => charge_probability_eps data coeff hx hi hd)
  intro pt hfail
  by_cases hp : prior (shiftDelete x_pos pt.1) pt.2
  · right
    by_cases ht : stageTest data coeff (shiftDelete x_pos pt.1) pt.2 j (d + 1) (elem pt.1 x_pos)
    · right
      by_contra hnone
      exact hfail (shifted_marked_success data coeff pt.1 pt.2 hx hd
        (fun idx hi => le_of_not_gt (fun hbad => hnone ⟨idx, hi, hbad⟩)) ht)
    · exact Or.inl ⟨hp, ht⟩
  · exact Or.inl hp

theorem not_good_half (hj : j ≤ cfg.J) (d : ℕ) (pt : PoolOrder U × cfg.sched.Noise)
    (hbad : ¬GoodStage data coeff pt.1 pt.2 j d) :
    cfg.sched.c j ≤ 2 * ((cfg.sched.blockPos U.card j).filter (rowFails data coeff j d pt)).card := by
  let success := rowSuccess (stageState data coeff pt.1 pt.2 d j) (cfg.sched.A_set pt.1 pt.2 j d)
    cfg.r cfg.X
  let passes := fun row => success (elem pt.1 row)
  have hcount := Finset.card_filter_add_card_filter_not (s := cfg.sched.blockPos U.card j) passes
  rw [cfg.sched.blockPos_card data.pool_size.le hj] at hcount
  have hsmall : 2 * ((cfg.sched.blockPos U.card j).filter passes).card < cfg.sched.c j := by
    unfold GoodStage at hbad
    rw [cfg.sched.C_card pt.1 data.pool_size.le hj, BlockSchedule.C_set, sliceSet, Finset.filter_image,
      Finset.card_image_of_injective _ (elem_inj pt.1)] at hbad
    exact lt_of_not_ge hbad
  have heq : (cfg.sched.blockPos U.card j).filter (rowFails data coeff j d pt) =
      (cfg.sched.blockPos U.card j).filter (fun row => ¬passes row) :=
    Finset.filter_congr fun _ _ => Iff.rfl
  rw [heq]
  omega

theorem prior_failure_le (supply : UniformBgSupply data coeff) (hd : d + j ≤ cfg.J + 1) :
    prob (fun pt : PoolOrder U × cfg.sched.Noise => ¬PriorStage data coeff pt.1 pt.2 j d) ≤
      (4 : ℝ) ^ j * (cfg.J + 1 : ℕ) * cfg.ε := by
  apply cfg.sched.prior_recursion data.pool_size.le cfg.hε.le
    (fun idx depth pt => PriorStage data coeff pt.1 pt.2 idx depth) (rowFails data coeff)
    (fun _ _ _ => trivial) _ _ hd
  · intro idx depth hsum pt hbad
    exact not_good_half data coeff (show idx ≤ cfg.J from (Nat.le_add_left _ _).trans hsum) depth pt hbad
  · exact fun _ _ hsum _ hx => marked_row_failure data coeff supply hx hsum

theorem good_stage_failure_le (supply : UniformBgSupply data coeff) :
    prob (fun pt : PoolOrder U × cfg.sched.Noise => ¬GoodStage data coeff pt.1 pt.2 cfg.J 0) ≤
      (4 : ℝ) ^ (cfg.J + 1) * (cfg.J + 1 : ℕ) * cfg.ε :=
  prior_failure_le data coeff supply (d := 0) (j := cfg.J + 1) (by omega)

section Energy

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {sel rest block : Finset ℕ} {r height : ℕ}

def shortPlanes (grid : DigitGrid U (prodOf Q) V) (sel : Finset ℕ) (radius : ℝ) (val : ℕ) :=
  realHull (shortProjGrid grid sel radius val)

theorem short_plane_projection {grid : DigitGrid U (prodOf Q) V} {vec : V} {radius : ℝ}
    (hfree : vec ∈ freeGrid grid sel) (hnorm : ‖vec‖ ≤ radius) (val : ℕ) :
    (shortPlanes grid sel radius val).starProjection vec = rowCleanMap grid sel val vec := by
  let cut := bottomSlice (rowBase grid sel val)
  have hle : shortPlanes grid sel radius val ≤ (realHull cut)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨orig, _, rfl⟩
    exact ((realHull cut).mem_orthogonal _).mpr fun _ hv => grid_off_orthogonal cut orig hv
  have hproj := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hle) vec
  rw [← hproj, ContinuousLinearMap.comp_apply, Submodule.starProjection_orthogonal_val]
  exact (short_proj_eq_starProj hfree hnorm val).symm

theorem short_plane_energy {grid : DigitGrid U (prodOf Q) V} {vec : V} {radius : ℝ}
    (hrest : rest ⊆ sel) (hfree : vec ∈ freeGrid grid rest) (hnorm : ‖vec‖ ≤ radius)
    (hsmall : radius < 1) (henergy : PlaneEnergy sel rest (shortPlanes grid sel radius) r height) :
    ∑ val ∈ sel, ‖rowCleanMap grid sel val vec‖ ^ 2 ≤
      (r : ℝ) * (4 + 32 * (height : ℝ) ^ 2) * ‖vec‖ ^ 2 := by
  have hproj := short_plane_projection (freeGrid_mono grid hrest hfree) hnorm
  have hzero : ∀ val ∈ sel, val ∉ rest → (shortPlanes grid sel radius val).starProjection vec = 0 := by
    intro val _ hn
    rw [hproj]
    have hsub : rest ⊆ sel.erase val := fun _ hv =>
      Finset.mem_erase.mpr ⟨fun heq => hn (heq ▸ hv), hrest hv⟩
    exact rowClean_short_zero (G := grid) (A := sel) (y := val)
      (freeGrid_mono grid hsub hfree) (hnorm.trans_lt hsmall)
  simpa only [hproj] using henergy vec hzero

def liftedPlanes (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (planes : ℕ → Submodule ℝ V) (val : ℕ) : Submodule ℝ W :=
  if hmap : Nonempty (V →ₗᵢ[ℝ] W) then (planes val).map (Classical.choice hmap).toLinearMap else ⊥

omit [FiniteDimensional ℝ W] in
theorem liftedPlanes_rank (planes : ℕ → Submodule ℝ V) (val : ℕ) :
    finrank ℝ (liftedPlanes W planes val) ≤ finrank ℝ (planes val) := by
  by_cases hmap : Nonempty (V →ₗᵢ[ℝ] W)
  · have heq : liftedPlanes W planes val = (planes val).map (Classical.choice hmap).toLinearMap := by
      rw [liftedPlanes, dite_eq_left hmap]
    rw [heq]
    exact Submodule.finrank_map_le (Classical.choice hmap).toLinearMap (planes val)
  · have heq : liftedPlanes W planes val = ⊥ := by rw [liftedPlanes, dite_eq_right hmap]
    rw [heq]
    simp

theorem energy_of_lifted (planes : ℕ → Submodule ℝ V) (hmap : Nonempty (V →ₗᵢ[ℝ] W))
    (henergy : PlaneEnergy sel rest (liftedPlanes W planes) r height) :
    PlaneEnergy sel rest planes r height := by
  let embed := Classical.choice hmap
  intro vec hzero
  have hproj (val : ℕ) : (liftedPlanes W planes val).starProjection (embed vec) =
      embed ((planes val).starProjection vec) := by
    rw [liftedPlanes, dite_eq_left hmap]
    exact (embed.map_starProjection (planes val) vec).symm
  have hzero' : ∀ val ∈ sel, val ∉ rest → (liftedPlanes W planes val).starProjection (embed vec) = 0 := by
    intro val hv hn
    rw [hproj, hzero val hv hn, map_zero]
  simpa only [hproj, embed.norm_map] using henergy (embed vec) hzero'

def stageEmbedding {ι : Type} [Fintype ι] (rooms : ι → StageRoom) (idx : ι) :
    (rooms idx).space →ₗᵢ[ℝ] PiLp 2 (fun key => (rooms key).space) where
  toFun := PiLp.single 2 (β := fun key => (rooms key).space) idx
  map_add' := fun _ _ => PiLp.single_add 2 (β := fun key => (rooms key).space) idx
  map_smul' := by
    intro scalar vec
    apply PiLp.ext
    intro key
    rw [PiLp.smul_apply, RingHom.id_apply]
    by_cases heq : key = idx
    · subst key
      simp
    · simp [heq]
  norm_map' := PiLp.norm_single 2 (fun key => (rooms key).space) idx

abbrev EnergyAmbient (Q U : Finset ℕ) (sched : BlockSchedule) :=
  PiLp 2 (fun key : Fin sched.J × PoolOrder U => StageSpace Q U sched key.2 key.1.val)

def stagePlanes (data : BlockData cfg Q U) (coeff : ℕ → ℤ) (j : ℕ) (π : PoolOrder U)
    (noise : cfg.sched.Noise) : ℕ → Submodule ℝ (EnergyAmbient Q U cfg.sched) :=
  liftedPlanes (EnergyAmbient Q U cfg.sched)
    (shortPlanes (stageState data coeff π noise 0 j) (cfg.sched.A_set π noise j 0) cfg.R0)

theorem stagePlanes_internal (hj : j < cfg.J) {σ : Equiv.Perm (Fin U.card)}
    (hs : Supported σ (cfg.sched.l_pos j) (cfg.sched.endPt noise j 0)) :
    stagePlanes data coeff j (reorder σ π) noise = stagePlanes data coeff j π noise := by
  obtain ⟨heq, hsel⟩ := stage_internal data coeff π noise hj.le (Nat.zero_le _) hs
  let planes := fun (pack : PackedStage Q U) sel => liftedPlanes (EnergyAmbient Q U cfg.sched)
    (shortPlanes pack.2 sel cfg.R0)
  change planes (stagePack data coeff (reorder σ π) noise 0 j) (cfg.sched.A_set (reorder σ π) noise j 0) =
    planes (stagePack data coeff π noise 0 j) (cfg.sched.A_set π noise j 0)
  rw [heq, hsel]

def MainEnergy (data : BlockData cfg Q U) (coeff : ℕ → ℤ) (π : PoolOrder U)
    (noise : cfg.sched.Noise) : Prop :=
  ∀ j < cfg.J, PlaneEnergy (cfg.sched.A_set π noise j 0) (cfg.sched.S_set π j)
    (shortPlanes (stageState data coeff π noise 0 j) (cfg.sched.A_set π noise j 0) cfg.R0) cfg.r cfg.h_bit

theorem main_energy_failure_le :
    prob (fun pt : PoolOrder U × cfg.sched.Noise => ¬MainEnergy data coeff pt.1 pt.2) ≤
      (cfg.J : ℝ) * cfg.ε := by
  have herr := cfg.henergy
  rw [cfg.hbit] at herr
  have hbound := cfg.sched.main_energy data.pool_size.le herr (stagePlanes data coeff)
    (fun _ hj ref hnoise _ hs => stagePlanes_internal data coeff ref hnoise hj hs)
    (fun idx _ ref hnoise val hv => (liftedPlanes_rank _ val).trans
      (stage_rank_le data coeff ref hnoise hv))
  refine le_trans (prob_mono ?_) hbound
  intro pt hbad
  by_contra hnone
  apply hbad
  intro idx hi
  have hembed : Nonempty (StageSpace Q U cfg.sched pt.1 idx →ₗᵢ[ℝ] EnergyAmbient Q U cfg.sched) :=
    ⟨stageEmbedding (fun key : Fin cfg.J × PoolOrder U => stageRoom Q cfg.sched key.2 key.1.val)
      (⟨idx, hi⟩, pt.1)⟩
  rw [cfg.hbit]
  apply energy_of_lifted _ hembed
  exact by_contra fun hfail => hnone ⟨idx, hi, hfail⟩

end Energy

def ClueEvent (cfg : BlockParams) (Q U : Finset ℕ) (coeff : ℕ → ℤ) (L : ℕ) (sel : Finset ℕ) : Prop :=
  ∃ mult : ℕ, 1 ≤ mult ∧ mult ≤ L ∧ ∀ val ∈ Q, ∃ digit : ℤ,
    (mult : ℤ) * (∏ entry ∈ U \ sel, (entry : ℤ)) ≡ coeff val * digit [ZMOD (val : ℤ)] ∧
    |(digit : ℝ)| ≤ (val : ℝ) * (cfg.m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)

def SmallLabel (data : BlockData cfg Q U) (coeff : ℕ → ℤ) (π : PoolOrder U)
    (noise : cfg.sched.Noise) (label : ℤ) (j : ℕ) : Prop :=
  ∃ vec ∈ freeGrid (stageState data coeff π noise 0 j) (cfg.sched.S_set π j),
    (label, vec) ∈ (stageState data coeff π noise 0 j).graph ∧ ‖vec‖ ≤ cfg.ρ ^ j * cfg.R0

variable {L : ℕ} {label : ℤ}

include data in
theorem clue_horizontal_le {sel : Finset ℕ} (hsel : sel ⊆ U) (hcard : sel.card = cfg.sched.s_total)
    (hL : (L : ℝ) ≤ (cfg.m : ℝ) ^ (cfg.β * cfg.m)) :
    cfg.lam_d 0 * L / prodOf sel ≤ (cfg.m : ℝ) ^ (-1 : ℝ) := by
  have hprod : (cfg.m : ℝ) ^ (cfg.α * cfg.sched.s_total) ≤ (prodOf sel : ℝ) := by
    rw [← hcard, Real.rpow_mul_natCast cfg.base_pos.le, ← Finset.prod_const, prodOf, Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos cfg.base_pos _).le)
      (fun val hv => (data.u_range val (hsel hv)).1)
  have hpos := Real.rpow_pos_of_pos cfg.base_pos (cfg.α * cfg.sched.s_total)
  have hnum := mul_le_mul_of_nonneg_left hL (cfg.lam_pos 0).le
  refine (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)).trans ?_
  refine (div_le_div_of_nonneg_left (mul_nonneg (cfg.lam_pos 0).le
    (Real.rpow_pos_of_pos cfg.base_pos _).le) hpos hprod).trans_eq ?_
  rw [BlockParams.lam_d, ← Real.rpow_add cfg.base_pos, ← Real.rpow_sub cfg.base_pos]
  congr 1
  unfold lambdaExp
  push_cast
  ring

include data in
theorem clue_norm_le {sel : Finset ℕ} (hsel : sel ⊆ U) (hcard : sel.card = cfg.sched.s_total)
    (hL : (L : ℝ) ≤ (cfg.m : ℝ) ^ (cfg.β * cfg.m)) :
    (cfg.lam_d 0 * L / prodOf sel) ^ 2 + (Q.card : ℝ) * cfg.R_d 0 ^ 2 *
      ((cfg.m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)) ^ 2 ≤ cfg.R0 ^ 2 := by
  have hnonneg : 0 ≤ cfg.lam_d 0 * L / prodOf sel :=
    div_nonneg (mul_nonneg (cfg.lam_pos 0).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hradius : cfg.R_d 0 = (cfg.m : ℝ) ^ (1 / 20 : ℝ) := by
    simp [BlockParams.R_d, radiusExp]
  rw [hradius]
  exact (add_le_add (pow_le_pow_left₀ hnonneg (clue_horizontal_le data hsel hcard hL) 2)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr data.q_upper)
      (sq_nonneg _)) (sq_nonneg _))).trans cfg.hclue

theorem clue_initial_label (hL : (L : ℝ) ≤ (cfg.m : ℝ) ^ (cfg.β * cfg.m))
    (hclue : ClueEvent cfg Q U coeff L (sliceSet π 0 cfg.sched.s_total)) :
    ∃ mult : ℕ, 1 ≤ mult ∧ mult ≤ L ∧ SmallLabel data coeff π noise
      ((mult : ℤ) * prodOf (U \ sliceSet π 0 cfg.sched.s_total)) 0 := by
  obtain ⟨mult, hpos, hle, hwitness⟩ := hclue
  choose! digits hcong hsmall using hwitness
  have hsel := slice_pool π 0 cfg.sched.s_total
  have hcard := card_slice π (start := 0) (cfg.sched.s_le_m.trans data.pool_size.le)
  rw [Nat.sub_zero] at hcard
  have hcong' : ∀ val ∈ Q, (mult : ℤ) * prodOf (U \ sliceSet π 0 cfg.sched.s_total) ≡
      coeff val * digits val [ZMOD (val : ℤ)] := by
    rw [prodOf, Nat.cast_prod]
    exact hcong
  obtain ⟨vec, hfree, hgraph, hnorm⟩ := clue_short_vector (cfg.lam_pos 0) (cfg.rad_pos 0) data.posU
    data.posQ hsel hpos hle hcong' hsmall
  refine ⟨mult, hpos, hle, vec, ?_, hgraph, ?_⟩
  · rw [BlockSchedule.S_set, cfg.sched.l_zero]
    exact hfree
  · rw [pow_zero, one_mul]
    exact le_of_sq_le_sq (hnorm.trans (clue_norm_le data hsel hcard hL)) cfg.hradius.le

theorem carry_norm_contraction (cfg : BlockParams) {before after energy : ℝ}
    (hbefore : 0 ≤ before) (henergy : energy ≤ (cfg.r : ℝ) * (4 + 32 * (cfg.h_bit : ℝ) ^ 2) * before ^ 2)
    (hstep : after ^ 2 ≤ cfg.t ^ 2 * (before ^ 2 + energy)) : after ≤ cfg.ρ * before := by
  refine le_of_sq_le_sq (hstep.trans ?_) (mul_nonneg cfg.hρ.le hbefore)
  calc
    _ ≤ cfg.t ^ 2 * (before ^ 2 + (cfg.r : ℝ) * (4 + 32 * (cfg.h_bit : ℝ) ^ 2) * before ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl henergy) (sq_nonneg _)
    _ = cfg.t ^ 2 * (1 + (cfg.r : ℝ) * (4 + 32 * (cfg.h_bit : ℝ) ^ 2)) * before ^ 2 := by ring
    _ ≤ cfg.ρ ^ 2 * before ^ 2 := mul_le_mul_of_nonneg_right cfg.hcontract (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

theorem smallLabel_next (energy : MainEnergy data coeff π noise) (hj : j < cfg.J)
    (hlabel : SmallLabel data coeff π noise label j) : SmallLabel data coeff π noise label (j + 1) := by
  obtain ⟨vec, hfree, hgraph, hnorm⟩ := hlabel
  have hsmall := hnorm.trans (mul_le_of_le_one_left cfg.hradius.le (pow_le_one₀ cfg.hρ.le cfg.hρ_top))
  have hpool : cfg.sched.C_set π j ⊆ U := slice_pool π _ _
  have hrest := cfg.sched.S_sub_A π noise le_rfl hj.le (Nat.zero_le _)
  have henergy := short_plane_energy hrest hfree hsmall cfg.radius_lt_one (energy j hj)
  obtain ⟨next, hnext, hnextgraph, hnextnorm⟩ := carry_short_vector cfg.t_pos hpool
    (cfg.sched.C_sub_S π hj.le) hrest hgraph hfree hsmall
  have hdiff : cfg.sched.S_set π j \ cfg.sched.C_set π j = cfg.sched.S_set π (j + 1) := by
    rw [← cfg.sched.C_union_S π hj.le, Finset.union_sdiff_cancel_left (cfg.sched.C_disjoint_S π j)]
  rw [hdiff] at hnext
  refine ⟨next, hnext, hnextgraph, ?_⟩
  rw [pow_succ', mul_assoc]
  exact (carry_norm_contraction cfg (norm_nonneg vec) henergy hnextnorm).trans
    (mul_le_mul_of_nonneg_left hnorm cfg.hρ.le)

theorem propagate_label (energy : MainEnergy data coeff π noise)
    (hinit : SmallLabel data coeff π noise label 0) (hj : j ≤ cfg.J) :
    SmallLabel data coeff π noise label j := by
  induction j with
  | zero => exact hinit
  | succ idx ih => exact smallLabel_next data coeff π noise energy hj (ih (Nat.le_of_succ_le hj))

section Orders

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {grid : DigitGrid U (prodOf Q) V} {sel rest block : Finset ℕ} {mult val : ℕ} {vec : V}

theorem successful_order_lower (hsuccess : rowSuccess grid sel cfg.r cfg.X val) :
    cfg.X ≤ (rowOrder grid sel val : ℝ) := by
  have hrank : gridRank (⊥ : Grid V) = 0 := grid_rank_zero_iff.mpr rfl
  have hle := hsuccess ⊥ bot_le (hrank.le.trans (Nat.zero_le _))
  rw [grid_empty, mul_one] at hle
  exact hle

include data in
theorem short_order_dvd_mult (hsel : sel ⊆ U \ grid.retained) (hv : val ∈ sel) (hin : val ∈ rest)
    (hfree : vec ∈ freeGrid grid sel) (hgraph : ((mult : ℤ) * prodOf (U \ rest), vec) ∈ grid.graph)
    (hnorm : ‖vec‖ ≤ cfg.ρ ^ cfg.J * cfg.R0) : rowOrder grid sel val ∣ mult := by
  have hu := (Finset.mem_sdiff.mp (hsel hv)).1
  have hpos := data.posU _ hu
  have hsmall : (val : ℝ) * ‖vec‖ < 1 := by
    rw [mul_comm]
    exact (mul_le_mul hnorm (data.u_range _ hu).2.1 (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg cfg.hρ.le _) cfg.hradius.le)).trans_lt cfg.hfinal
  have hdvd := rowOrder_dvd_label_of_short data.pairU (data.copQ hu) hsel hv hpos hgraph hfree hsmall
  rw [← Nat.cast_mul, Int.natCast_dvd_natCast] at hdvd
  have hout : Nat.Coprime val (prodOf (U \ rest)) := Nat.Coprime.prod_right fun _ hw =>
    data.pairU hu (Finset.mem_sdiff.mp hw).1 (fun heq => (Finset.mem_sdiff.mp hw).2 (heq ▸ hin))
  have horder := (rowOrder_dvd data.pairU (data.copQ hu) hsel hv hpos).2
  exact (Nat.Coprime.of_dvd_left horder hout).dvd_of_dvd_mul_right hdvd

include data in
theorem short_orders_product_dvd (hsel : sel ⊆ U \ grid.retained) (hblock : block ⊆ sel)
    (hin : block ⊆ rest) (hfree : vec ∈ freeGrid grid sel)
    (hgraph : ((mult : ℤ) * prodOf (U \ rest), vec) ∈ grid.graph)
    (hnorm : ‖vec‖ ≤ cfg.ρ ^ cfg.J * cfg.R0) : (∏ digit ∈ block, rowOrder grid sel digit) ∣ mult := by
  have hpool := hblock.trans (hsel.trans Finset.sdiff_subset)
  have horder : ∀ digit ∈ block, rowOrder grid sel digit ∣ digit := fun digit hv =>
    (rowOrder_dvd data.pairU (data.copQ (hpool hv)) hsel (hblock hv) (data.posU digit (hpool hv))).2
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · exact fun left hl right hr hne => (Nat.Coprime.of_dvd (horder left hl) (horder right hr)
      (data.pairU (hpool hl) (hpool hr) hne)).isCoprime
  · exact fun _ hv => Int.natCast_dvd_natCast.mpr
      (short_order_dvd_mult data hsel (hblock hv) (hin hv) hfree hgraph hnorm)

include data in
theorem short_success_lower (hpos : 1 ≤ mult) (hsel : sel ⊆ U \ grid.retained) (hblock : block ⊆ sel)
    (hin : block ⊆ rest) (hfree : vec ∈ freeGrid grid sel)
    (hgraph : ((mult : ℤ) * prodOf (U \ rest), vec) ∈ grid.graph)
    (hnorm : ‖vec‖ ≤ cfg.ρ ^ cfg.J * cfg.R0)
    (hsuccess : ∀ digit ∈ block, rowSuccess grid sel cfg.r cfg.X digit) :
    cfg.X ^ block.card ≤ (mult : ℝ) := by
  have hdvd := short_orders_product_dvd data hsel hblock hin hfree hgraph hnorm
  refine le_trans ?_ (Nat.cast_le.mpr (Nat.le_of_dvd hpos hdvd))
  rw [Nat.cast_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans cfg.X_one)
    (fun digit hv => successful_order_lower (hsuccess digit hv))

end Orders

theorem last_stage_lower {mult : ℕ} (hpos : 1 ≤ mult) (hgood : GoodStage data coeff π noise cfg.J 0)
    (hlabel : SmallLabel data coeff π noise ((mult : ℤ) * prodOf (U \ sliceSet π 0 cfg.sched.s_total)) cfg.J) :
    cfg.X ^ ((cfg.sched.c cfg.J + 1) / 2) ≤ (mult : ℝ) := by
  let success := rowSuccess (stageState data coeff π noise 0 cfg.J) (cfg.sched.A_set π noise cfg.J 0)
    cfg.r cfg.X
  let rows := (cfg.sched.C_set π cfg.J).filter success
  have hhalf : (cfg.sched.C_set π cfg.J).card ≤ 2 * rows.card := hgood
  rw [cfg.sched.C_card π data.pool_size.le le_rfl] at hhalf
  change cfg.sched.c cfg.J ≤ 2 * rows.card at hhalf
  have hcount : (cfg.sched.c cfg.J + 1) / 2 ≤ rows.card := by omega
  obtain ⟨vec, hfree, hgraph, hnorm⟩ := hlabel
  have hrest : cfg.sched.S_set π cfg.J ⊆ cfg.sched.A_set π noise cfg.J 0 :=
    cfg.sched.S_sub_A π noise le_rfl le_rfl (Nat.zero_le _)
  have hrows : rows ⊆ cfg.sched.S_set π cfg.J :=
    (Finset.filter_subset _ _).trans (cfg.sched.C_sub_S π le_rfl)
  have hin : rows ⊆ sliceSet π 0 cfg.sched.s_total := by
    rw [← cfg.sched.N_union_S π (Nat.le_succ cfg.J)]
    exact hrows.trans Finset.subset_union_right
  exact (pow_le_pow_right₀ cfg.X_one hcount).trans
    (short_success_lower data hpos (stage_available data coeff π noise cfg.J 0) (hrows.trans hrest) hin
      (freeGrid_mono _ hrest hfree) hgraph hnorm (fun _ hv => (Finset.mem_filter.mp hv).2))

theorem exclude_main_clue (hL : (L : ℝ) ≤ (cfg.m : ℝ) ^ (cfg.β * cfg.m))
    (hgood : GoodStage data coeff π noise cfg.J 0) (energy : MainEnergy data coeff π noise) :
    ¬ClueEvent cfg Q U coeff L (sliceSet π 0 cfg.sched.s_total) := by
  intro hclue
  obtain ⟨mult, hpos, hle, hinit⟩ := clue_initial_label data coeff π noise hL hclue
  have hlast := propagate_label data coeff π noise energy hinit le_rfl
  have hlower := last_stage_lower data coeff π noise hpos hgood hlast
  exact (not_le_of_gt cfg.horders) (hlower.trans ((Nat.cast_le.mpr hle).trans hL))

theorem clue_joint_probability (supply : UniformBgSupply data coeff)
    (hL : (L : ℝ) ≤ (cfg.m : ℝ) ^ (cfg.β * cfg.m)) :
    prob (fun pt : PoolOrder U × cfg.sched.Noise =>
      ClueEvent cfg Q U coeff L (sliceSet pt.1 0 cfg.sched.s_total)) ≤ cfg.δ := by
  have hunion := prob_union (fun pt : PoolOrder U × cfg.sched.Noise => ¬GoodStage data coeff pt.1 pt.2 cfg.J 0)
    (fun pt => ¬MainEnergy data coeff pt.1 pt.2)
  have hsum := add_le_add (good_stage_failure_le data coeff supply) (main_energy_failure_le data coeff)
  rw [← add_mul] at hsum
  refine le_trans (prob_mono ?_) (hunion.trans (hsum.trans cfg.hbudget))
  intro pt hclue
  by_cases hgood : GoodStage data coeff pt.1 pt.2 cfg.J 0
  · exact Or.inr fun energy => exclude_main_clue data coeff pt.1 pt.2 hL hgood energy hclue
  · exact Or.inl hgood

theorem clue_prob_le_of_supply (supply : UniformBgSupply data coeff)
    (hL : (L : ℝ) ≤ (cfg.m : ℝ) ^ (cfg.β * cfg.m)) :
    (((U.powersetCard cfg.sched.s_total).filter (ClueEvent cfg Q U coeff L)).card : ℝ) /
      ((U.powersetCard cfg.sched.s_total).card : ℝ) ≤ cfg.δ := by
  rw [← cfg.sched.prefix_fraction data.pool_size.le (ClueEvent cfg Q U coeff L), ← prob_card]
  exact clue_joint_probability data coeff supply hL

end Conjectures.Erdos.P1101
