import Mathlib
import Conjectures.Erdos.P1101.BlockSampling
import Conjectures.Erdos.P1101.BlockEnergy
import Conjectures.Erdos.P1101.BlockComparison

noncomputable section
open scoped Classical BigOperators
open Module

namespace Conjectures.Erdos.P1101
open BlockSampling BlockEnergy

def lambdaExp (sched : BlockSchedule) (α β θ : ℝ) (d : ℕ) : ℝ :=
  α * sched.s_total - β * sched.m - 1 - θ * d

def radiusExp (θ : ℝ) (d : ℕ) : ℝ := 1 / 20 - θ * d

structure BlockParams extends BlockSchedule where
  r : ℕ
  δ : ℝ
  g : ℝ
  γ : ℝ
  ε : ℝ
  a : ℝ
  θ : ℝ
  β : ℝ
  c_star : ℝ
  α : ℝ
  X : ℝ
  Y : ℝ
  b : ℝ
  R0 : ℝ
  t : ℝ
  ρ : ℝ
  h_bit : ℕ
  hm_two : 2 ≤ m
  hα : (3 : ℝ) / 4 ≤ α
  hαK : α ≤ (K : ℝ)
  hβ : 0 < β
  hg : 0 < g
  hγ : 0 < γ
  hcost : 0 < c_star
  hε : 0 < ε
  ha : 0 < a
  hθ : 0 ≤ θ
  hdepth : 0 ≤ radiusExp θ (J + 1)
  hX : X = (m : ℝ) ^ g
  hY : 0 < Y
  hb : b = (m : ℝ) ^ a
  hscale : (m : ℝ) ^ (-θ) = b ^ (-2 * (J : ℤ))
  hradius : 0 < R0
  hshort : b * R0 < 1
  hsize : X * b ^ J * Y ≤ (m : ℝ) ^ α
  hrank : R0 ^ (r + 1) * (m : ℝ) ^ K < 1
  ht : t = (m : ℝ) ^ (-2 * γ)
  ht_top : t ≤ 1
  hρ : 0 < ρ
  hρ_top : ρ ≤ 1
  hbit : h_bit = energyHeight m
  hcontract : t ^ 2 * (1 + (r : ℝ) * (4 + 32 * (h_bit : ℝ) ^ 2)) ≤ ρ ^ 2
  henergy : (r : ℝ) * h_bit * (2 : ℝ) ^ (-(h_bit : ℤ)) ≤ ε
  hcharge : (K : ℝ) / (H * a) ≤ ε
  hfinal : ρ ^ J * R0 * (m : ℝ) ^ K < 1
  horders : (m : ℝ) ^ (β * m) < X ^ ((toBlockSchedule.c J + 1) / 2)
  hbudget : (4 ^ (J + 1) * (J + 1 : ℕ) + J : ℝ) * ε ≤ δ
  hclue : ((m : ℝ) ^ (-1 : ℝ)) ^ 2 + (m : ℝ) * ((m : ℝ) ^ (1 / 20 : ℝ)) ^ 2 *
    ((m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)) ^ 2 ≤ R0 ^ 2
  hinit_cost : c_star * m ≤ lambdaExp toBlockSchedule α β θ (J + 1) +
    radiusExp θ (J + 1) * ((m : ℝ) / 4) - (α + β) * toBlockSchedule.top 0
  hcarry_cost : ∀ j < J, c_star * m ≤ -2 * γ * ((j + 1 : ℕ) : ℝ) +
    lambdaExp toBlockSchedule α β θ (J + 1) - (α + β) * toBlockSchedule.top (j + 1) +
    -2 * γ * ((r * toBlockSchedule.c j : ℕ) : ℝ) + g * ((toBlockSchedule.c j : ℝ) / 2)

namespace BlockParams

abbrev sched (cfg : BlockParams) := cfg.toBlockSchedule

variable (cfg : BlockParams)

def lam_d (d : ℕ) := (cfg.m : ℝ) ^ lambdaExp cfg.sched cfg.α cfg.β cfg.θ d

def R_d (d : ℕ) := (cfg.m : ℝ) ^ radiusExp cfg.θ d

theorem base_one : (1 : ℝ) ≤ cfg.m := (comparison_base cfg.hm_two).le

theorem base_pos : (0 : ℝ) < cfg.m := zero_lt_one.trans_le cfg.base_one

theorem b_one : 1 ≤ cfg.b := by
  rw [cfg.hb]
  exact Real.one_le_rpow cfg.base_one cfg.ha.le

theorem b_pos : 0 < cfg.b := zero_lt_one.trans_le cfg.b_one

theorem X_one : 1 ≤ cfg.X := by
  rw [cfg.hX]
  exact Real.one_le_rpow cfg.base_one cfg.hg.le

theorem t_pos : 0 < cfg.t := by
  rw [cfg.ht]
  exact Real.rpow_pos_of_pos cfg.base_pos _

theorem radius_lt_one : cfg.R0 < 1 :=
  (le_mul_of_one_le_left cfg.hradius.le cfg.b_one).trans_lt cfg.hshort

theorem lam_pos (d : ℕ) : 0 < cfg.lam_d d := Real.rpow_pos_of_pos cfg.base_pos _

theorem rad_pos (d : ℕ) : 0 < cfg.R_d d := Real.rpow_pos_of_pos cfg.base_pos _

theorem lam_succ (d : ℕ) : cfg.lam_d (d + 1) = (cfg.m : ℝ) ^ (-cfg.θ) * cfg.lam_d d := by
  rw [lam_d, lam_d, ← Real.rpow_add cfg.base_pos]
  congr 1
  unfold lambdaExp
  push_cast
  ring

theorem rad_succ (d : ℕ) : cfg.R_d (d + 1) = (cfg.m : ℝ) ^ (-cfg.θ) * cfg.R_d d := by
  rw [R_d, R_d, ← Real.rpow_add cfg.base_pos]
  congr 1
  unfold radiusExp
  push_cast
  ring

theorem lambda_anti : Antitone (lambdaExp cfg.sched cfg.α cfg.β cfg.θ) :=
  fun _ _ hle => sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) cfg.hθ) _

theorem radius_anti : Antitone (radiusExp cfg.θ) :=
  fun _ _ hle => sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) cfg.hθ) _

end BlockParams

structure BlockData (cfg : BlockParams) (Q U : Finset ℕ) : Prop where
  disjoint : Disjoint Q U
  pos : ∀ val ∈ Q ∪ U, 0 < val
  pair : ((Q ∪ U : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime
  q_lower : cfg.m ≤ 4 * Q.card
  q_upper : Q.card ≤ cfg.m
  pool_size : cfg.m < U.card
  q_range : ∀ val ∈ Q, (cfg.m : ℝ) ^ cfg.α ≤ (val : ℝ) ∧ (val : ℝ) ≤ (cfg.m : ℝ) ^ cfg.K
  u_range : ∀ val ∈ U, (cfg.m : ℝ) ^ cfg.α ≤ (val : ℝ) ∧ (val : ℝ) ≤ (cfg.m : ℝ) ^ cfg.K ∧
    (val : ℝ) ≤ (cfg.m : ℝ) ^ (cfg.α + cfg.β)

variable {cfg : BlockParams} {Q U : Finset ℕ} (data : BlockData cfg Q U)
  (coeff : ℕ → ℤ) (π : PoolOrder U) (noise : cfg.sched.Noise) {i j d : ℕ}

namespace BlockData
include data

theorem posQ : ∀ val ∈ Q, 0 < val := fun _ hv => data.pos _ (Finset.mem_union_left _ hv)

theorem posU : ∀ val ∈ U, 0 < val := fun _ hv => data.pos _ (Finset.mem_union_right _ hv)

theorem pairU : (U : Set ℕ).Pairwise Nat.Coprime :=
  fun _ hv _ hw hne => data.pair (Finset.mem_union_right _ hv) (Finset.mem_union_right _ hw) hne

theorem copQ {val : ℕ} (hv : val ∈ U) : Nat.Coprime val (prodOf Q) :=
  Nat.Coprime.prod_right fun _ hw => data.pair (Finset.mem_union_right _ hv)
    (Finset.mem_union_left _ hw) (fun heq => Finset.disjoint_left.mp data.disjoint hw (heq ▸ hv))

theorem rad_le (d : ℕ) : ∀ val ∈ Q, cfg.R_d d ≤ (val : ℝ) := by
  intro val hv
  refine (Real.rpow_le_rpow_of_exponent_le cfg.base_one ?_).trans (data.q_range val hv).1
  exact (sub_le_self _ (mul_nonneg cfg.hθ (Nat.cast_nonneg d))).trans
    ((by norm_num : (1 : ℝ) / 20 ≤ 3 / 4).trans cfg.hα)

end BlockData

structure StageRoom where
  space : Type
  normed : NormedAddCommGroup space
  innerSpace : letI := normed; InnerProductSpace ℝ space
  finite : letI := normed; letI := innerSpace; FiniteDimensional ℝ space

instance (room : StageRoom) : NormedAddCommGroup room.space := room.normed

instance (room : StageRoom) : InnerProductSpace ℝ room.space := room.innerSpace

instance (room : StageRoom) : FiniteDimensional ℝ room.space := room.finite

def initialRoom (Q : Finset ℕ) : StageRoom := ⟨InitSpace Q, inferInstance, inferInstance, inferInstance⟩

def nextRoom (room : StageRoom) (block : Finset ℕ) : StageRoom :=
  ⟨CarrySpace room.space block, inferInstance, inferInstance, inferInstance⟩

def stageRoom (Q : Finset ℕ) (sched : BlockSchedule) (π : PoolOrder U) : ℕ → StageRoom :=
  Nat.rec (initialRoom Q) (fun idx room => nextRoom room (sched.C_set π idx))

abbrev StageSpace (Q U : Finset ℕ) (sched : BlockSchedule) (π : PoolOrder U) (j : ℕ) :=
  (stageRoom Q sched π j).space

def stageState (data : BlockData cfg Q U) (coeff : ℕ → ℤ) (π : PoolOrder U)
    (noise : cfg.sched.Noise) (d : ℕ) : ∀ j, DigitGrid U (prodOf Q) (StageSpace Q U cfg.sched π j) :=
  Nat.rec (motive := fun idx => DigitGrid U (prodOf Q) (StageSpace Q U cfg.sched π idx))
    (initDigitGrid Q U coeff (cfg.lam_d d) (cfg.R_d d) (cfg.lam_pos d) data.posU)
    (fun idx grid => carryDigitGrid grid (cfg.sched.A_set π noise idx d) (cfg.sched.C_set π idx)
      cfg.t cfg.R0 cfg.t_pos (slice_pool π _ _))

theorem stageState_zero (d : ℕ) : stageState data coeff π noise d 0 =
    initDigitGrid Q U coeff (cfg.lam_d d) (cfg.R_d d) (cfg.lam_pos d) data.posU := rfl

theorem stageState_succ (d j : ℕ) : stageState data coeff π noise d (j + 1) =
    carryDigitGrid (stageState data coeff π noise d j) (cfg.sched.A_set π noise j d)
      (cfg.sched.C_set π j) cfg.t cfg.R0 cfg.t_pos (slice_pool π _ _) := rfl

theorem stage_retained (d j : ℕ) : (stageState data coeff π noise d j).retained = cfg.sched.N_set π j := by
  induction j with
  | zero =>
    change ∅ = cfg.sched.N_set π 0
    rw [BlockSchedule.N_set, cfg.sched.l_zero]
    ext val
    simp [mem_slice]
  | succ idx ih =>
    change (stageState data coeff π noise d idx).retained ∪ cfg.sched.C_set π idx = _
    rw [ih, cfg.sched.N_union_C]

theorem stage_available (j d : ℕ) :
    cfg.sched.A_set π noise j d ⊆ U \ (stageState data coeff π noise d j).retained := by
  rw [stage_retained]
  exact fun _ hv => Finset.mem_sdiff.mpr ⟨slice_pool π _ _ hv,
    fun hn => Finset.disjoint_left.mp (cfg.sched.N_disjoint_A π noise j d) hn hv⟩

abbrev PackedStage (Q U : Finset ℕ) := Σ room : StageRoom, DigitGrid U (prodOf Q) room.space

def stagePack (data : BlockData cfg Q U) (coeff : ℕ → ℤ) (π : PoolOrder U)
    (noise : cfg.sched.Noise) (d j : ℕ) : PackedStage Q U :=
  ⟨stageRoom Q cfg.sched π j, stageState data coeff π noise d j⟩

def packedCarry (cfg : BlockParams) (pack : PackedStage Q U) (sel block : Finset ℕ)
    (hblock : block ⊆ U) : PackedStage Q U :=
  ⟨nextRoom pack.1 block, carryDigitGrid pack.2 sel block cfg.t cfg.R0 cfg.t_pos hblock⟩

theorem stagePack_succ (d j : ℕ) : stagePack data coeff π noise d (j + 1) =
    packedCarry cfg (stagePack data coeff π noise d j) (cfg.sched.A_set π noise j d)
      (cfg.sched.C_set π j) (slice_pool π _ _) := rfl

theorem stagePack_congr {π π' : PoolOrder U} {noise noise' : cfg.sched.Noise}
    (hC : ∀ idx < j, cfg.sched.C_set π idx = cfg.sched.C_set π' idx)
    (hA : ∀ idx < j, cfg.sched.A_set π noise idx d = cfg.sched.A_set π' noise' idx d) :
    stagePack data coeff π noise d j = stagePack data coeff π' noise' d j := by
  induction j with
  | zero => rfl
  | succ idx ih =>
    rw [stagePack_succ, stagePack_succ, ih (fun k hk => hC k (by omega)) (fun k hk => hA k (by omega)),
      hA idx (Nat.lt_succ_self _)]
    have heq : (⟨cfg.sched.C_set π idx, slice_pool π _ _⟩ : {block : Finset ℕ // block ⊆ U}) =
        ⟨cfg.sched.C_set π' idx, slice_pool π' _ _⟩ := Subtype.ext (hC idx (Nat.lt_succ_self _))
    exact congrArg (fun block : {block : Finset ℕ // block ⊆ U} => packedCarry cfg
      (stagePack data coeff π' noise' d idx) (cfg.sched.A_set π' noise' idx d) block.val block.property)
        heq

theorem stage_internal {σ : Equiv.Perm (Fin U.card)} (hj : j ≤ cfg.J) (hd : d ≤ cfg.J + 1)
    (hs : Supported σ (cfg.sched.l_pos j) (cfg.sched.endPt noise j d)) :
    stagePack data coeff (reorder σ π) noise d j = stagePack data coeff π noise d j ∧
    cfg.sched.A_set (reorder σ π) noise j d = cfg.sched.A_set π noise j d :=
  ⟨stagePack_congr data coeff (fun _ hi => cfg.sched.internal_C π noise hs hi)
    (fun _ hi => cfg.sched.internal_A π noise hs hi.le hj hd),
    cfg.sched.internal_A π noise hs le_rfl hj hd⟩

theorem stage_noise_update (idx : Fin (cfg.J + 1)) (value : cfg.sched.Coord idx) (d : ℕ) :
    stagePack data coeff π (Function.update noise idx value) d idx.val =
      stagePack data coeff π noise d idx.val :=
  stagePack_congr data coeff (fun _ _ => rfl)
    (fun _ hi => cfg.sched.A_update_ne π noise idx value hi.ne d)

theorem stageState_noise_update (idx : Fin (cfg.J + 1)) (value : cfg.sched.Coord idx) (d : ℕ) :
    stageState data coeff π (Function.update noise idx value) d idx.val =
      stageState data coeff π noise d idx.val := by
  have heq := stage_noise_update data coeff π noise idx value d
  unfold stagePack at heq
  exact eq_of_heq (Sigma.mk.inj heq).2

include data in
theorem background_noise_injective (idx : Fin (cfg.J + 1)) (hd : d ≤ cfg.J + 1) :
    Function.Injective (fun value : cfg.sched.Coord idx =>
      (cfg.sched.A_set π (Function.update noise idx value) idx.val d).card) := by
  intro left right heq
  have hi : idx.val ≤ cfg.sched.J := Nat.le_of_lt_succ idx.isLt
  have hroom := cfg.sched.Hc_room idx.val
  have hdepth : d ≤ cfg.sched.J + 1 := hd
  simp only [cfg.sched.A_card π _ data.pool_size.le hi, cfg.sched.noiseAt_fin,
    Function.update_self] at heq
  apply Fin.ext
  omega

theorem stage_prefix {π π' : PoolOrder U} (ha : AgreeFirst π π' (cfg.sched.top 0))
    (hj : j ≤ cfg.J + 1) (d : ℕ) :
    stagePack data coeff π noise d j = stagePack data coeff π' noise d j :=
  stagePack_congr data coeff (fun _ hi => cfg.sched.agree_C ha (Nat.le_of_lt_succ (hi.trans_le hj)))
    (fun _ hi => cfg.sched.agree_A ha noise (Nat.le_of_lt_succ (hi.trans_le hj)) d)

def GoodStage (data : BlockData cfg Q U) (coeff : ℕ → ℤ) (π : PoolOrder U)
    (noise : cfg.sched.Noise) (j d : ℕ) : Prop :=
  (cfg.sched.C_set π j).card ≤ 2 * ((cfg.sched.C_set π j).filter
    (rowSuccess (stageState data coeff π noise d j) (cfg.sched.A_set π noise j d) cfg.r cfg.X)).card

def PriorStage (data : BlockData cfg Q U) (coeff : ℕ → ℤ) (π : PoolOrder U)
    (noise : cfg.sched.Noise) (j d : ℕ) : Prop :=
  match j with
  | 0 => True
  | idx + 1 => GoodStage data coeff π noise idx d

theorem prior_prefix {π π' : PoolOrder U} (ha : AgreeFirst π π' (cfg.sched.top 0))
    (hj : j ≤ cfg.J + 1) (d : ℕ) :
    PriorStage data coeff π noise j d ↔ PriorStage data coeff π' noise j d := by
  cases j with
  | zero => rfl
  | succ idx =>
    have hi : idx ≤ cfg.J := Nat.le_of_succ_le_succ hj
    let good := fun (pack : PackedStage Q U) (sel block : Finset ℕ) =>
      block.card ≤ 2 * (block.filter (rowSuccess pack.2 sel cfg.r cfg.X)).card
    change good (stagePack data coeff π noise d idx) (cfg.sched.A_set π noise idx d) (cfg.sched.C_set π idx) ↔
      good (stagePack data coeff π' noise d idx) (cfg.sched.A_set π' noise idx d) (cfg.sched.C_set π' idx)
    rw [stage_prefix data coeff noise ha (show idx ≤ cfg.J + 1 by omega),
      cfg.sched.agree_A ha noise hi d, cfg.sched.agree_C ha hi]

theorem stage_step_size (d j : ℕ) :
    ‖(stageState data coeff π noise d j).stepVec‖ * (prodOf U : ℝ) = cfg.t ^ j * cfg.lam_d d := by
  induction j with
  | zero =>
    have hpool : (0 : ℝ) < prodOf U := Nat.cast_pos.mpr (prodOf_pos data.posU)
    have heq := init_stepVec Q coeff (cfg.R_d d) (cfg.lam_pos d) data.posU
    change ‖(initDigitGrid Q U coeff (cfg.lam_d d) (cfg.R_d d) (cfg.lam_pos d) data.posU).stepVec‖ * _ = _
    rw [heq, blockAxis_norm, Real.norm_eq_abs, abs_of_pos (div_pos (cfg.lam_pos d) hpool),
      div_mul_cancel₀ _ hpool.ne', pow_zero, one_mul]
  | succ idx ih =>
    change ‖blockAxis (cfg.sched.C_set π idx) (cfg.t • (stageState data coeff π noise d idx).stepVec)‖ *
      (prodOf U : ℝ) = _
    rw [blockAxis_norm, norm_smul, Real.norm_eq_abs, abs_of_pos cfg.t_pos, mul_assoc, ih,
      pow_succ', mul_assoc]

theorem stage_axis_height (d j : ℕ) :
    ‖axisVec (stageState data coeff π noise d j)‖ ≤ (cfg.m : ℝ) ^ (2 * cfg.K * cfg.m) := by
  have hpow := pow_le_pow_right₀ cfg.base_one (Nat.mul_le_mul_left cfg.K data.q_upper)
  have hQ : (prodOf Q : ℝ) ≤ (cfg.m : ℝ) ^ (cfg.K * cfg.m) := by
    refine le_trans ?_ hpow
    rw [prodOf, Nat.cast_prod, pow_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun val hv => (data.q_range val hv).2)
  have hlam : cfg.lam_d d ≤ (cfg.m : ℝ) ^ (cfg.K * cfg.m) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le cfg.base_one
    unfold lambdaExp
    rw [Nat.cast_mul]
    have hmain := mul_le_mul cfg.hαK (Nat.cast_le.mpr cfg.sched.s_le_m : (cfg.sched.s_total : ℝ) ≤ cfg.m)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact (sub_le_self _ (mul_nonneg cfg.hθ (Nat.cast_nonneg d))).trans
      ((sub_le_self _ zero_le_one).trans ((sub_le_self _ (mul_nonneg cfg.hβ.le cfg.base_pos.le)).trans hmain))
  rw [axisVec, norm_smul, Real.norm_natCast, Nat.cast_mul]
  rw [mul_assoc, mul_comm (prodOf U : ℝ), stage_step_size, mul_assoc 2, two_mul, pow_add]
  exact mul_le_mul hQ ((mul_le_of_le_one_left (cfg.lam_pos d).le
    (pow_le_one₀ cfg.t_pos.le cfg.ht_top)).trans hlam) (mul_nonneg (pow_nonneg cfg.t_pos.le _)
      (cfg.lam_pos d).le) (by positivity)

theorem stage_rank_le {val : ℕ} (hv : val ∈ cfg.sched.A_set π noise j d) :
    gridRank (shortProjGrid (stageState data coeff π noise d j) (cfg.sched.A_set π noise j d)
      cfg.R0 val) ≤ cfg.r := by
  have hu := (Finset.mem_sdiff.mp (stage_available data coeff π noise j d hv)).1
  exact shortProj_rank_le data.pairU (data.copQ hu) (stage_available data coeff π noise j d) hv
    (data.posU val hu) ((mul_le_mul_of_nonneg_left (data.u_range val hu).2.1
      (pow_nonneg cfg.hradius.le _)).trans_lt cfg.hrank)

include data in
theorem stage_product_upper (hj : j ≤ cfg.J) (hd : d ≤ cfg.J + 1) :
    (prodOf (cfg.sched.N_set π j ∪ cfg.sched.A_set π noise j d) : ℝ) ≤
      (cfg.m : ℝ) ^ ((cfg.α + cfg.β) * cfg.sched.top j) := by
  have hbase : 1 ≤ (cfg.m : ℝ) ^ (cfg.α + cfg.β) := Real.one_le_rpow cfg.base_one
    (add_nonneg ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans cfg.hα) cfg.hβ.le)
  rw [cfg.sched.N_union_A π noise hj hd, Real.rpow_mul_natCast cfg.base_pos.le]
  have hcard := card_slice π (start := 0) ((cfg.sched.end_le noise hj d).trans data.pool_size.le)
  rw [Nat.sub_zero] at hcard
  refine le_trans ?_ (pow_le_pow_right₀ hbase (hcard.le.trans (cfg.sched.end_le_top noise j d)))
  rw [prodOf, Nat.cast_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun val hv => (data.u_range val (slice_pool π _ _ hv)).2.2)

include data in
theorem stage_initial_cost (hd : d ≤ cfg.J + 1) :
    (cfg.m : ℝ) ^ (cfg.c_star * cfg.m) ≤ cfg.lam_d d * cfg.R_d d ^ Q.card /
      prodOf (cfg.sched.A_set π noise 0 d) := by
  have hsize : (cfg.m : ℝ) / 4 ≤ Q.card := by
    have hcast : (cfg.m : ℝ) ≤ 4 * (Q.card : ℝ) := by exact_mod_cast data.q_lower
    linarith
  have hrad := mul_le_mul (cfg.radius_anti hd) hsize (by positivity)
    (cfg.hdepth.trans (cfg.radius_anti hd))
  have hexp := cfg.hinit_cost.trans (sub_le_sub_right
    (add_le_add (cfg.lambda_anti hd) hrad) ((cfg.α + cfg.β) * cfg.sched.top 0))
  have hle := Real.rpow_le_rpow_of_exponent_le cfg.base_one hexp
  rw [Real.rpow_sub cfg.base_pos, Real.rpow_add cfg.base_pos,
    Real.rpow_mul_natCast cfg.base_pos.le (radiusExp cfg.θ d)] at hle
  have hprod := stage_product_upper data π noise (Nat.zero_le _) hd
  have hN : cfg.sched.N_set π 0 = ∅ := by
    rw [BlockSchedule.N_set, cfg.sched.l_zero]
    ext val
    simp [mem_slice]
  rw [hN, Finset.empty_union] at hprod
  exact hle.trans (div_le_div_of_nonneg_left (mul_nonneg (cfg.lam_pos d).le
    (pow_nonneg (cfg.rad_pos d).le _)) (Nat.cast_pos.mpr (prodOf_pos
      (fun _ hv => data.posU _ (slice_pool π _ _ hv)))) hprod)

include data in
theorem stage_carry_cost {count : ℕ} (hj : j < cfg.J) (hd : d ≤ cfg.J + 1)
    (hcount : cfg.sched.c j ≤ 2 * count) :
    (cfg.m : ℝ) ^ (cfg.c_star * cfg.m) ≤
      cfg.t ^ (j + 1) * cfg.lam_d d / prodOf (cfg.sched.N_set π (j + 1) ∪ cfg.sched.A_set π noise (j + 1) d) *
      cfg.t ^ (cfg.r * cfg.sched.c j) * cfg.X ^ count := by
  have hhalf : (cfg.sched.c j : ℝ) / 2 ≤ count := by
    have hcast : (cfg.sched.c j : ℝ) ≤ 2 * (count : ℝ) := by exact_mod_cast hcount
    linarith
  have hexp := (cfg.hcarry_cost j hj).trans (add_le_add (add_le_add_left
    (sub_le_sub_right (add_le_add le_rfl (cfg.lambda_anti hd))
      ((cfg.α + cfg.β) * cfg.sched.top (j + 1))) (-2 * cfg.γ * ((cfg.r * cfg.sched.c j : ℕ) : ℝ)))
    (mul_le_mul_of_nonneg_left hhalf cfg.hg.le))
  have hle := Real.rpow_le_rpow_of_exponent_le cfg.base_one hexp
  rw [Real.rpow_add cfg.base_pos, Real.rpow_add cfg.base_pos, Real.rpow_sub cfg.base_pos,
    Real.rpow_add cfg.base_pos, Real.rpow_mul_natCast cfg.base_pos.le (-2 * cfg.γ) (j + 1), ← cfg.ht,
    Real.rpow_mul_natCast cfg.base_pos.le (-2 * cfg.γ), ← cfg.ht,
    Real.rpow_mul_natCast cfg.base_pos.le cfg.g, ← cfg.hX] at hle
  have hprod := stage_product_upper data π noise hj hd
  have hpos : (0 : ℝ) < prodOf (cfg.sched.N_set π (j + 1) ∪ cfg.sched.A_set π noise (j + 1) d) := by
    rw [cfg.sched.N_union_A π noise hj hd]
    exact Nat.cast_pos.mpr (prodOf_pos (fun _ hv => data.posU _ (slice_pool π _ _ hv)))
  exact hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg cfg.t_pos.le _) (cfg.lam_pos d).le) hpos hprod)
    (pow_nonneg cfg.t_pos.le _)) (pow_nonneg (zero_le_one.trans cfg.X_one) _))

theorem prior_stage_cost (hj : j ≤ cfg.J) (hd : d + j ≤ cfg.J + 1)
    (hprior : PriorStage data coeff π noise j d) :
    throughCost (freeGrid (stageState data coeff π noise d j) (cfg.sched.A_set π noise j d))
      (axisVec (stageState data coeff π noise d j)) ((cfg.m : ℝ) ^ (cfg.c_star * cfg.m)) := by
  have hdepth : d ≤ cfg.J + 1 := by omega
  cases j with
  | zero =>
    have hA : cfg.sched.A_set π noise 0 d ⊆ U := slice_pool π _ _
    have hcost := init_throughCost coeff (cfg.lam_pos d) (cfg.rad_pos d) data.posU data.posQ
      data.disjoint data.pair (data.rad_le d) hA
    exact fun grid hgrid haxis => (stage_initial_cost data π noise hdepth).trans (hcost grid hgrid haxis)
  | succ idx =>
    have hi : idx ≤ cfg.J := by omega
    have hsel := stage_available data coeff π noise idx d
    have hblock := cfg.sched.C_sub_A π noise le_rfl hi hdepth
    have hnext := stage_available data coeff π noise (idx + 1) d
    have hcost := carry_throughCost (C := cfg.sched.C_set π idx) data.pairU (prodOf_pos data.posQ) data.posU
      (fun _ hv => data.copQ (slice_pool π _ _ hv)) hsel hblock hnext cfg.t_pos cfg.ht_top cfg.X_one
      (fun _ hv => stage_rank_le data coeff π noise (hblock hv))
    let success := rowSuccess (stageState data coeff π noise d idx) (cfg.sched.A_set π noise idx d) cfg.r cfg.X
    have hhalf : (cfg.sched.C_set π idx).card ≤ 2 * ((cfg.sched.C_set π idx).filter success).card := hprior
    rw [cfg.sched.C_card π data.pool_size.le hi] at hhalf
    intro grid hgrid haxis
    refine le_trans ?_ (hcost grid hgrid haxis)
    have hgain : (∏ val ∈ cfg.sched.C_set π idx, if success val then cfg.X else 1) =
        cfg.X ^ ((cfg.sched.C_set π idx).filter success).card := by
      rw [← Finset.prod_filter success (fun _ => cfg.X), Finset.prod_const]
    rw [hgain, stage_retained, cfg.sched.N_union_C, cfg.sched.C_card π data.pool_size.le hi,
      mul_assoc cfg.t, stage_step_size, ← mul_assoc cfg.t, ← pow_succ']
    exact stage_carry_cost data π noise hj hdepth hhalf

theorem prior_stage_bg_bounds (hj : j ≤ cfg.J) (hd : d + j ≤ cfg.J + 1)
    (hprior : PriorStage data coeff π noise j d) :
    let grid := stageState data coeff π noise d j
    let background := freeGrid grid (cfg.sched.A_set π noise j d)
    axisVec grid ∈ background ∧ locallyFiniteGrid background ∧
      ‖axisVec grid‖ ≤ (cfg.m : ℝ) ^ (2 * cfg.K * cfg.m) ∧
      throughCost background (axisVec grid) ((cfg.m : ℝ) ^ (cfg.c_star * cfg.m)) :=
  ⟨axisVec_mem _ _, freeGrid_locallyFinite _ _, stage_axis_height data coeff π noise d j,
    prior_stage_cost data coeff π noise hj hd hprior⟩

variable {x_pos : Fin U.card}

theorem marked_in_stage (hx : x_pos ∈ cfg.sched.blockPos U.card j) (hij : i ≤ j)
    (hj : j ≤ cfg.J) (hd : d ≤ cfg.J + 1) : elem π x_pos ∈ cfg.sched.A_set π noise i d :=
  cfg.sched.C_sub_A π noise hij hj hd ((elem_slice π x_pos).mpr (cfg.sched.blockPos_mem.mp hx))

theorem earlier_block_erase (hx : x_pos ∈ cfg.sched.blockPos U.card j) (hij : i < j)
    (hj : j ≤ cfg.J) (hd : d ≤ cfg.J + 1) :
    cfg.sched.C_set π i ⊆ (cfg.sched.A_set π noise i d).erase (elem π x_pos) := by
  have hnot : elem π x_pos ∉ cfg.sched.C_set π i := fun hmem =>
    not_lt_of_ge ((cfg.sched.l_mono hij).trans (cfg.sched.blockPos_mem.mp hx).1)
      ((elem_slice π x_pos).mp hmem).2
  intro val hv
  exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hv),
    cfg.sched.C_sub_A π noise le_rfl (hij.le.trans hj) hd hv⟩

def chargeAt (data : BlockData cfg Q U) (coeff : ℕ → ℤ) (π : PoolOrder U)
    (noise : cfg.sched.Noise) (i _j d : ℕ) (x_pos : Fin U.card) : ℝ :=
  ∑ val ∈ cfg.sched.C_set π i, deltaCharge cfg.m (stageState data coeff π noise d i)
    (cfg.sched.A_set π noise i d) (elem π x_pos) val

def markedMargin (data : BlockData cfg Q U) (coeff : ℕ → ℤ) (i d : ℕ) (x_pos : Fin U.card)
    (π : PoolOrder U) (noise : cfg.sched.Noise) (sel : Finset ℕ) : ℝ :=
  rowMargin cfg.m (stageState data coeff π noise d i) sel (elem π x_pos)

theorem chargeAt_eq (i j d : ℕ) (x_pos : Fin U.card) :
    chargeAt data coeff π noise i j d x_pos =
      cfg.sched.charge (markedMargin data coeff i d x_pos) i d (π, noise) := by
  rw [cfg.sched.charge_sum]
  exact Finset.sum_congr rfl (fun val _ => deltaCharge_eq_sub_margin _ _ _ _ val)

theorem chargeAt_nonneg (i j d : ℕ) (x_pos : Fin U.card) :
    0 ≤ chargeAt data coeff π noise i j d x_pos :=
  Finset.sum_nonneg (fun _ _ => deltaCharge_nonneg cfg.hm_two _ _ _ _ data.pairU)

theorem charge_mean_le (hx : x_pos ∈ cfg.sched.blockPos U.card j) (hij : i < j)
    (hd : d + j ≤ cfg.J) :
    (𝔼 pt : PoolOrder U × cfg.sched.Noise, chargeAt data coeff pt.1 pt.2 i j d x_pos) ≤
      cfg.sched.c i * (cfg.K : ℝ) / (cfg.H * cfg.sched.c i + 1 : ℕ) := by
  have hj : j ≤ cfg.J := by omega
  have hdepth : d ≤ cfg.J := by omega
  let idx : Fin (cfg.sched.J + 1) := ⟨i, Nat.lt_succ_of_le (hij.le.trans hj)⟩
  simp_rw [chargeAt_eq]
  apply cfg.sched.deletion_charge data.pool_size.le idx hij hj hdepth hx
    (markedMargin data coeff i d x_pos)
  · intro ref other hnoise hother helem hblock hsel sel
    let margin := fun (pack : PackedStage Q U) (digit : ℕ) => rowMargin cfg.m pack.2 sel digit
    change margin (stagePack data coeff ref hnoise d i) (elem ref x_pos) =
      margin (stagePack data coeff other hother d i) (elem other x_pos)
    rw [stagePack_congr data coeff hblock hsel, helem]
  · intro ref hnoise
    have hmem := elem_mem ref x_pos
    exact rowMargin_le_K cfg.hm_two data.pairU (data.copQ hmem)
      (stage_available data coeff ref hnoise i d) (marked_in_stage ref hnoise hx hij.le hj (by omega))
      (data.posU _ hmem) (data.u_range _ hmem).2.1
  · exact fun _ _ _ _ => rowMargin_nonneg cfg.hm_two _ _ _

theorem charge_probability_le (hx : x_pos ∈ cfg.sched.blockPos U.card j) (hij : i < j)
    (hd : d + j ≤ cfg.J) :
    prob (fun pt : PoolOrder U × cfg.sched.Noise => cfg.a < chargeAt data coeff pt.1 pt.2 i j d x_pos) ≤
      (cfg.K : ℝ) / (cfg.H * cfg.a) := by
  have hmean := charge_mean_le data coeff hx hij hd
  simp_rw [chargeAt_eq] at hmean ⊢
  apply cfg.sched.charge_probability (markedMargin data coeff i d x_pos) (Nat.cast_nonneg _) cfg.ha _ hmean
  rintro ⟨ref, hnoise⟩
  rw [← chargeAt_eq data coeff ref hnoise i j d x_pos]
  exact chargeAt_nonneg data coeff ref hnoise i j d x_pos

theorem charge_probability_eps (hx : x_pos ∈ cfg.sched.blockPos U.card j) (hij : i < j)
    (hd : d + j ≤ cfg.J) :
    prob (fun pt : PoolOrder U × cfg.sched.Noise => cfg.a < chargeAt data coeff pt.1 pt.2 i j d x_pos) ≤
      cfg.ε := (charge_probability_le data coeff hx hij hd).trans cfg.hcharge

theorem charge_union_le (hx : x_pos ∈ cfg.sched.blockPos U.card j) (hd : d + j ≤ cfg.J) :
    prob (fun pt : PoolOrder U × cfg.sched.Noise =>
      ∃ idx < j, cfg.a < chargeAt data coeff pt.1 pt.2 idx j d x_pos) ≤ (j : ℝ) * cfg.ε := by
  have hunion := prob_any (Finset.range j) (fun idx (pt : PoolOrder U × cfg.sched.Noise) =>
    cfg.a < chargeAt data coeff pt.1 pt.2 idx j d x_pos)
    (fun _ hi => charge_probability_eps data coeff hx (Finset.mem_range.mp hi) hd)
  simpa only [Finset.mem_range, Finset.card_range] using hunion

end Conjectures.Erdos.P1101
