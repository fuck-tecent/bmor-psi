import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Bridge
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Reciprocity

section

/-!
Ranges needed for the dispersion and the physical cost.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 012, 015, 019 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

theorem r7_zero_scales :
    ∀ᶠ H : ℕ in atTop, ∀ N Q D R : ℕ, 0 < N →
    (333/1000 ≤ Real.log N / Real.log H ∧ Real.log N / Real.log H ≤ 1/2) →
    Scale H (r4X H N) Q D R →
    ((Q*D*r4ZeroE H N:ℕ):ℝ)*(H:ℝ)^(1/1000000:ℝ) ≤ (N:ℝ) ∧ 2*R ≤ H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000000:ℝ) by norm_num)).eventually_ge_atTop 2)]
    with H hH hu N Q D R hn hν h
  change 1 < (H:ℝ) at hH
  change 2 ≤ (H:ℝ)^(1/1000000:ℝ) at hu
  have h₀ := zero_lt_one.trans hH
  let ν := Real.log N / Real.log H
  let x := r4X H N
  have hν' : 333/1000 ≤ ν := hν.1
  obtain ⟨hlo,hhi,hx,_⟩ := hbSplit_admissible (ν := ν) (by linarith) hν.2
  have he : (r4ZeroE H N:ℝ) ≤ (H:ℝ)^(5/1000000:ℝ) := by
    unfold r4ZeroE
    split
    · simpa only [Nat.cast_one] using Real.one_le_rpow hH.le (show 0 ≤ (5/1000000:ℝ) by norm_num)
    · have h₁ := Real.one_le_rpow hH.le (show 0 ≤ (4/1000000:ℝ) by norm_num)
      have h₂ := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
      refine h₂.le.trans ?_
      calc
        _ ≤ 2*(H:ℝ)^(4/1000000:ℝ) := by linarith
        _ ≤ (H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(4/1000000:ℝ) := by gcongr
        _ = _ := by
          rw [← Real.rpow_add h₀,show (1/1000000+4/1000000:ℝ) = 5/1000000 by norm_num]
  have hd := h.dmax
  unfold r3Y at hd
  constructor
  · rw [Nat.cast_mul,Nat.cast_mul]
    calc
      _ ≤ (H:ℝ)^x * (H:ℝ)^(1/1000000:ℝ) * (H:ℝ)^(5/1000000:ℝ) *
          (H:ℝ)^(1/1000000:ℝ) := by have hq := h.qmax; gcongr
      _ ≤ (H:ℝ)^ν := by
        repeat rw [← Real.rpow_add h₀]
        apply Real.rpow_le_rpow_of_exponent_le hH.le
        change x + 1/100000 ≤ ν at hx
        linarith
      _ = N := Real.rpow_logb h₀ hH.ne' (by positivity)
  · have hr : (2:ℝ)*R ≤ (H:ℝ) := by
      calc
        _ ≤ (H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(limit-x) :=
          mul_le_mul hu h.rmax (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← Real.rpow_add h₀]
          apply Real.rpow_le_self_of_one_le hH.le
          unfold limit
          change 332/1000 ≤ x at hlo
          linarith
    exact_mod_cast hr
end WangS7
end

/-!
Variance, energy, exceptional moduli and trimming.
Moving-argument reductions adapted from FouvryIwaniec1983GoldbachUpperBound34over9,
MoveReplace and MoveTrim (Apache-2.0).
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 011, 012, 018 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open FIGold
open private FIGold.moveModuli from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.moveModuli_sub from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.move_form_rows from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.move_average_eq from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trimModuli from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trimModuli_sub from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trimPairs from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trim_diff from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trim_pair_support from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trim_pair_mem from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trim_log_loss from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trimLoss from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates

theorem r7_moduli_mem :
    ∀ᶠ H : ℕ in atTop, ∀ (x : ℝ) (Q D R : ℕ), Scale H x Q D R →
      ∀ t ∈ r4Moduli H Q D R, ablTripleModulus t ∈ Ioc 0 H := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 0 (C := 8) (by norm_num)
      (η := 416949/1000000) (by norm_num))] with H hH h₈ x Q D R h t ht
  rw [pow_zero,mul_one] at h₈
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  obtain ⟨hd,hr⟩ := mem_product.mp hb
  have ht' (m L : ℕ) (hm : m ∈ r4Band L) : 0 < m ∧ (m:ℝ) ≤ 2*L :=
    ⟨(mem_filter.mp hm).2.1.pos,by exact_mod_cast (mem_Ico.mp (mem_filter.mp hm).1).2.le⟩
  obtain ⟨ha₀,ha'⟩ := ht' _ _ ha
  obtain ⟨hd₀,hd'⟩ := ht' _ _ (mem_filter.mp hd).1
  obtain ⟨hr₀,hr'⟩ := ht' _ _ (mem_filter.mp hr).1
  refine mem_Ioc.mpr ⟨Nat.mul_pos (Nat.mul_pos ha₀ hd₀) hr₀,?_⟩
  have hx : 0 < (H:ℝ) := by positivity
  have hd'₁ := h.dmax
  unfold r3Y at hd'₁
  have hq₁ := h.qmax
  have hr₁ := h.rmax
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [ablTripleModulus,Nat.cast_mul]
  calc
    _ ≤ (2*(Q:ℝ))*(2*(D:ℝ))*(2*(R:ℝ)) := by gcongr
    _ = 8*(Q:ℝ)*D*R := by ring
    _ ≤ (H:ℝ)^(416949/1000000:ℝ)*(H:ℝ)^x*(H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(limit-x) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx,
        show (416949/1000000:ℝ)+x+1/1000000+(limit-x)=1 by unfold limit; ring,Real.rpow_one]

theorem r7_outer_bound (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (γ : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R → R4Gamma J Q D H γ →
      r4OuterCost H M N Q D B γ ≤ (M:ℝ)*Q*D*(Real.log H)^r4CostPow J := by
  filter_upwards [r4_aux_cost, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2, eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      (abl_eventually_logPower_mul_le_rpow 0 (C := 2) (by norm_num)
        (η := 11/25) (by norm_num))] with H haux hl hh h₂ P M N Q D R B A γ hp hs hg
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ : 0 < Real.log H := by linarith
  have hqH : 2*Q ≤ H := by
    obtain ⟨hx,hy⟩ := hp.exponent
    have hx' : r4X H N ≤ 14/25 := (hbSplit_admissible (by linarith) hy).2.1
    have hu := hs.qmax.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh.le) hx')
    rw [pow_zero,mul_one] at h₂
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul h₂ hu (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.rpow_add (by positivity), show (11/25:ℝ)+14/25 = 1 by norm_num, Real.rpow_one])
  have hm := hp.short.trans hp.order
  have hM : 2*M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by have := hp.short; omega)).trans_eq
      (Nat.mul_comm _ _)).trans hp.upper
  have hms : r4MS M ⊆ Ioc 0 (2*M) :=
    (filter_subset _ _).trans (Ioc_subset_Ioc_left (Nat.zero_le _))
  have hm' := r4_L2 (j := 7) (by omega : 0 < M) hM hms hl' (fun m => |B m|)
    (fun m _ => hp.longWeight m) (fun _ _ => abs_nonneg _)
  rw [r4_outer_eq]
  apply (mul_le_mul (mul_le_mul (haux N) hm' (sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)) (r4_Gamma_energy hg hs.qpos hqH hl')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
  unfold r4CostPow
  rw [pow_add,pow_add]
  ring

theorem r7_zero_sum :
    ∀ᶠ H : ℕ in atTop, ∀ (J A P M N Q D R : ℕ) (B F : ℕ → ℝ),
      R4Physical H P M N B F → Scale H (r4X H N) Q D R →
      ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
      ∀ a : ℕ → ℂ, R4BDHAt H N 8 (2*J+2) (r4ZeroBudget J A) (1/1000000) a →
      r4ZeroSum H N Q D R ell a ≤ (N:ℝ)^2 / ((Q:ℝ)*D*(Real.log H)^A) := by
  filter_upwards [r7_zero_scales,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with H hs hl J A P M N Q D R B F hp hx ell hℓ a hb
  have hn := hp.short
  obtain ⟨hy,hr⟩ := hs N Q D R (by omega) hp.exponent hx
  exact r4_zero_sum_finite hl hx.qpos hx.dpos hℓ hx.rpos hr hy hb

theorem r7_control (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R → R4Lambda J D R H ell →
      r5VarianceError H M N Q D R A ell ≤
      (∑ w ∈ r4Outer H M N Q D, ((w.2.2.2.divisors.card:ℝ)^J /
        ((w.2.2.1*w.2.2.2).totient:ℝ) * r5RowMass N A w.1.1 w.1.2)^2)
      * ((Real.log H)^a)⁻¹ := by
  filter_upwards [r5_loss_le J a,r7_zero_scales] with H hh h0 P M N Q D R B A ell hp hs he
  have hN := hp.short
  have hM : 2*M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by omega)).trans_eq (Nat.mul_comm _ _)).trans hp.upper
  have hR := (h0 N Q D R (by omega) hp.exponent hs).2
  rw [r5VarianceError,sum_mul]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨_,hmd⟩ := mem_product.mp hw
  obtain ⟨hm,hqd⟩ := mem_product.mp hmd
  obtain ⟨hq,hd⟩ := mem_product.mp hqd
  have hl := Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have h := hh _ _ _ _ _ _ he hd hs.rpos hR hl (mem_filter.mp hm).2.pos
    ((mem_Ioc.mp (mem_filter.mp hm).1).2.trans hM)
  refine (pow_le_pow_left₀ (norm_nonneg _) (r5_row_error H N R A ell w.1.1 w.1.2 w.2.1 _ _ hl) 2).trans ?_
  rw [div_pow,mul_pow]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring

theorem r7_energy_ranges :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R →
      2*r4ZeroE H N ≤ N ∧ 4*(Q*D) ≤ H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r7_zero_scales,eventually_gt_atTop 0,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000000:ℝ) by norm_num)).eventually_ge_atTop 4)]
    with H hs hH hu P M N Q D R B A hp h
  change 4 ≤ (H:ℝ)^(1/1000000:ℝ) at hu
  have hn := hp.short
  have h₀ := (hs N Q D R (by omega) hp.exponent h).1
  have h₁ : Q*D*r4ZeroE H N*4 ≤ N :=
    by exact_mod_cast (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans h₀
  have h₂ := Nat.le_mul_of_pos_left (r4ZeroE H N) (Nat.mul_pos h.qpos h.dpos)
  have h₃ := Nat.le_mul_of_pos_right (Q*D) (r4_zero_e_pos hH N)
  have h₄ := (Nat.le_mul_of_pos_left N (by have := hp.order; omega : 0 < M)).trans hp.upper
  constructor <;> omega

theorem r7_outer_energy :
    ∀ᶠ H : ℕ in atTop, ∀ (J P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R →
      (∑ w ∈ r4Outer H M N Q D,
        ((w.2.2.2.divisors.card:ℝ)^J / ((w.2.2.1*w.2.2.2).totient:ℝ) *
          r5RowMass N A w.1.1 w.1.2)^2) ≤
        (M:ℝ)*N^2/((Q:ℝ)*D)*(Real.log H)^r5EnergyPow J := by
  filter_upwards [r7_energy_ranges,eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with H hh hH hl J P M N Q D R B A hp hs
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ := Real.log_natCast_nonneg H
  obtain ⟨he,hqd⟩ := hh P M N Q D R B A hp hs
  have hm : ((r4MS M).card:ℝ) ≤ (M:ℝ) := by
    have hc : (r4MS M).card ≤ M := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast hc
  rw [r5_outer_factor H M N Q D (fun q d => (d.divisors.card:ℝ)^J / ((q*d).totient:ℝ))
    (r5RowMass N A)]
  refine (mul_le_mul (mul_le_mul hm (r5_mod_energy J hs.qpos hs.dpos hqd hl')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      (r5_aux_row_energy hp hH hl' he) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans_eq ?_
  have hpow : r5EnergyPow J = (2+2*(2^(2*(J+1)+1)-1))+530 := by unfold r5EnergyPow; omega
  rw [hpow,pow_add (Real.log H) _ 530]
  ring

theorem r7_replacement (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R → R4Lambda J D R H ell →
      r5VarianceError H M N Q D R A ell ≤ r4V0 H M N Q D a := by
  filter_upwards [r7_control J (a+r5EnergyPow J),r7_outer_energy] with
    H hh hu P M N Q D R B A ell hp hs he
  have hl := Real.log_natCast_nonneg H
  refine (hh _ _ _ _ _ _ _ _ _ hp hs he).trans ?_
  refine (mul_le_mul_of_nonneg_right (hu J _ _ _ _ _ _ _ _ hp hs) (by positivity)).trans ?_
  have h₀ : 1 < H := calc
    1 < M*N := by have := hp.short; have := hp.order; nlinarith
    _ ≤ H := hp.upper
  have hL := Real.log_pos (by exact_mod_cast h₀ : (1:ℝ) < H)
  have hq := hs.qpos
  have hd := hs.dpos
  rw [r4V0,pow_add]
  exact le_of_eq (by field_simp)

def PhysicalBound (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A →
    ∀ Q D R : ℕ, Scale H (r4X H N) Q D R →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
    f H M N Q D R A ell ≤ r4V0 H M N Q D a

theorem r7_bad_scale (a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R → R5BadScale H N Q D R a := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r7_zero_scales,eventually_ge_atTop 6,hlog.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1000,
    ht.eventually (abl_eventually_roughPrime_omega_budget 2 a)]
    with H hs hH hL hU hw P M N Q D R B A hp h
  change 2 ≤ Real.log H at hL
  change 1000 ≤ Real.log (Real.log H) at hU
  have h₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hz : (ablRoughPrimeBound H:ℝ) ≤ (H:ℝ)^(1/1000000:ℝ) := by
    refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff; positivity)).trans ?_
    rw [ablRoughCutoff,Real.rpow_def_of_pos h₀,Real.exp_le_exp]
    have hh : 0 < Real.log (Real.log H) := by linarith
    rw [div_le_iff₀ (pow_pos hh 2),mul_assoc]
    refine le_mul_of_one_le_right (by linarith) ?_
    nlinarith
  have hn := hp.short
  obtain ⟨hu,hr⟩ := hs N Q D R (by omega) hp.exponent h
  refine ⟨hH,hL,h.qpos,h.dpos,h.rpos,by omega,
    (Nat.mul_le_mul_right N (show 2 ≤ M by have := hp.order; omega)).trans hp.upper,
    hr,hw.1,?_,?_⟩
  · unfold r5Y
    exact_mod_cast (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans hu
  · intro j hj hu
    exact hw.2 j hj (by exact_mod_cast hu.trans (show 6*H ≤ H^2 by nlinarith))

theorem r7_bad_z_bound : PhysicalBound r5BadZCost := by
  intro J P a
  let b := r5BadZPow J+r4EnergyPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r7_bad_scale (b+(a+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop
      (32*r5Integral)] with k hu hl H M N B A hp Q D R hs ell hℓ
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  refine (h.z_sum hp hℓ).trans (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hl hL))
  unfold r4V0
  rw [pow_add (Real.log H) b (a+1)]
  unfold b
  field_simp; rfl

theorem r7_move_replacement (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
    ∀ P M N Q D R : ℕ, ∀ (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → Inside L B A → Scale H (r4X H N) Q D R →
      R4Gamma J Q D H γ → R4Lambda J D R H ell →
      ‖moveAverage H L M N Q D R B A γ ell - moveForm H L Q D R γ ell (r4Rect L M N B A)‖ ≤
        ((H:ℝ)/(Real.log H)^a)/2 := by
  classical
  have h := r4_average (δ := 4/1000000) (B := 1) (C := 1) (ε := 1/2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (J+J+J) 11 11 a
  filter_upwards [r7_moduli_mem,tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 0]
    with H hm ha hh L _ _ hL P M N Q D R B A γ ell hp hi hs hg he
  rw [FIGold.move_form_rows hi,FIGold.move_average_eq hi]
  have hl := Real.log_natCast_nonneg H
  by_cases hu : Real.log N / Real.log H < 4399/10000
  · simp [r4Aux,hu]
    positivity
  · have hT := hm _ Q D R hs
    have hsub := FIGold.moveModuli_sub H L Q D R
    have hML : r4Support L M N ⊆ r4Support H M N := by
      intro p hp'
      obtain ⟨hmem, hlt⟩ := mem_filter.mp hp'
      exact mem_filter.mpr ⟨hmem, hlt.trans_le hL⟩
    have hrow (p : ℕ × ℕ) (hp' : p ∈ r4Support L M N) :
        p.1 * p.2 ∈ (Ioc 0 H).erase L :=
      mem_erase.mpr ⟨(mem_filter.mp hp').2.ne, (mem_erase.mp (r4_support_mem (hML hp'))).2⟩
    have he' := ha L H (r4E H) hh hL (by rw [one_mul]) (Nat.le_ceil _)
      (r4Support L M N) (fun _ => FIGold.moveModuli H L Q D R)
      hrow (fun _ _ _ h => hT _ (hsub h)) (r4Weight B A γ ell)
      (fun _ h₁ t h₂ => r4_weight_bound hp hg he (hML h₁) (hsub h₂) (hT t (hsub h₂)))
    rw [r4Aux,ite_eq_right hu]
    rw [show (H:ℝ)/(Real.log H)^a/2 = (1/2:ℝ)*H/(Real.log H)^a by ring]
    exact he'

theorem r7_trim_error (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2 ^ k
      ∀ L : ℕ, Even L → H ≤ 2 * L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Inside L B A →
      ∀ Q D R : ℕ, Scale H (r4X H N) Q D R →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell → RightUnits L ell →
      ‖moveForm H L Q D R γ ell (r4Rect L M N B A) -
        moveForm H L Q D R γ ell (r4Rect L M N B (trim L A))‖ ≤ (H : ℝ) / (Real.log H) ^ a := by
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht)
  filter_upwards [ht.eventually r7_moduli_mem, hlog.eventually_ge_atTop 8,
    ht.eventually (moveRare_card (1 + 11 * 2 + 2 * FIGold.trimLoss J + a * 2))]
    with k hmod hlog hrare
  classical
  intro H L _ hH hLH M N B A hp hi Q D R hs γ ell hγ he _
  have hH0 : 0 < H := by unfold H; positivity
  have hL0 : 0 < L := by change H ≤ 2 * L at hH; omega
  let I := (moveRare H L H).erase L
  have hI : I ⊆ (Ioc 0 H).erase L :=
    erase_subset_erase _ (filter_subset _ _)
  have hiCard : (I.card : ℝ) ≤ (H : ℝ) / (Real.log H) ^ (1 + 11 * 2 + 2 * FIGold.trimLoss J + a * 2) :=
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (hrare L H hL0 hLH)
  have hT (t) (ht : t ∈ FIGold.trimModuli H L Q D R) : ablTripleModulus t ∈ Ioc 0 H :=
    hmod _ _ _ _ hs t (FIGold.trimModuli_sub _ _ _ _ _ ht)
  have hbound := abl_dispersion_absolute_mass_sq_le_of_product_set hLH hH0 I hI
    (FIGold.trimPairs L M N A) (fun _ => FIGold.trimModuli H L Q D R)
    (fun _ hm => FIGold.trim_pair_mem hp hLH hm) (fun _ _ => hT) (r4Weight B A γ ell)
    (by positivity : 0 ≤ 1 * (Real.log H) ^ 11)
    (fun _ hm t hn => r4_weight_bound hp hγ he (FIGold.trim_pair_support hLH hm)
      (FIGold.trimModuli_sub _ _ _ _ _ hn) (hT t hn))
  rw [FIGold.trim_diff _ _ _ _ _ _ _ _ _ hi]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => norm_sum_le _ _)).trans ?_)
  exact FIGold.trim_log_loss (W := FIGold.trimLoss J) (Nat.cast_nonneg H) hlog (Nat.cast_nonneg I.card) hiCard hbound

end WangS7
end

end

section

/-!
Grouping at a cutoff of 0.58405. The largest free coordinate can be as small
as a third of the complementary exponent, so 0.138 replaces 0.146 here.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 006, 010, 011 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open private Goldbach.Dyadic2k.HighModulus.r3_group_rough_lower from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006

variable {ι : Type*} [DecidableEq ι]

theorem r7_long_inner {s t : Finset ι} {a : ι → ℝ}
    (hc : s.card ≤ 4) (ht : t ⊆ s)
    (ha : ∀ i ∈ s, a i ≤ 58405 / 100000)
    (hlo : 999 / 1000 ≤ ∑ i ∈ s, a i)
    (hmin : 333 / 1000 ≤ ∑ i ∈ t, a i) :
    ∃ i ∈ t, 138 / 1000 ≤ a i := by
  by_contra! h
  have h₀ : 0 < t.card := by
    by_contra! hh
    have : t = ∅ := card_eq_zero.mp (by omega)
    rw [this, sum_empty] at hmin
    norm_num at hmin
  have ht' : (∑ i ∈ t, a i) < (t.card : ℝ) * (138 / 1000) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_lt_sum_of_nonempty (card_pos.mp h₀) h)
  have hs : (∑ i ∈ s \ t, a i) ≤ ((s \ t).card : ℝ) * (58405 / 100000) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := s \ t) (g := fun _ => (58405 / 100000 : ℝ))
        (fun i hi => ha i (mem_sdiff.mp hi).1))
  have hc' : ((s \ t).card : ℝ) + (t.card : ℝ) ≤ 4 := by
    exact_mod_cast (show (s \ t).card + t.card ≤ 4 by rw [card_sdiff_add_card_eq_card ht]; exact hc)
  have ht₃ : 3 ≤ t.card := by
    by_contra! hh
    have ht₂ : (t.card : ℝ) ≤ 2 := by exact_mod_cast (show t.card ≤ 2 by omega)
    linarith only [ht₂, ht', hmin]
  have ht₃' : (3 : ℝ) ≤ t.card := by exact_mod_cast ht₃
  linarith only [ht', hs, hc', ht₃', hlo, sum_sdiff ht (f := a)]

theorem r7_select {s : Finset ι} {a : ι → ℝ}
    (hc : s.card ≤ 4) (ha : ∀ i ∈ s, a i ≤ 58405/100000)
    (hl : 99999/100000 ≤ ∑ i ∈ s, a i) :
    ∃ t ⊆ s, (∑ i ∈ s, a i)/3 ≤ (∑ i ∈ t, a i) ∧
      (∑ i ∈ t, a i) ≤ (∑ i ∈ s \ t, a i) ∧ ∃ j ∈ t, 138/1000 ≤ a j := by
  let L := (∑ i ∈ s, a i)/3
  have hm (t : Finset ι) (ht : t ⊆ s) (h : L ≤ ∑ i ∈ t, a i) :
      ∃ j ∈ t, 138/1000 ≤ a j :=
    r7_long_inner hc ht ha (by linarith) (by unfold L at h; linarith)
  rcases exists_balanced_blocks_or_long_slot s a (L := L) (by unfold L; linarith)
      (by unfold L; linarith) with ⟨t,ht,h,_⟩ | ⟨i,hi,h⟩
  · obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
    rcases le_total (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i) with h'|h'
    · exact ⟨t,ht,h₁,h',hm t ht h₁⟩
    · exact ⟨s \ t,sdiff_subset,h₂,by rwa [Finset.sdiff_sdiff_eq_self ht],hm _ sdiff_subset h₂⟩
  · unfold L at h
    linarith [ha i hi]

theorem r7_group_finite {H : ℝ} (hH : 1 < H) (P : ℕ)
    (hp : 2*(Real.log H)^P ≤ H^(6/1000000:ℝ))
    {s : Finset ι} {S T : ι → ℝ} (hc : s.card ≤ 4)
    (hS : ∀ i ∈ s, 1 ≤ S i ∧ S i ≤ H^(1/1000000:ℝ))
    (hT : ∀ i ∈ s, 1 ≤ T i ∧ T i ≤ H^(58405/100000:ℝ))
    (hl : H/(Real.log H)^P ≤ 2*(∏ i ∈ s, S i*T i))
    (hu : (∏ i ∈ s, S i*T i) ≤ H) :
    ∃ t ⊆ s, H^(33333/100000:ℝ) ≤ r3N₀ t T ∧ r3N₀ t T ≤ r3M₀ s t S T ∧
      r3N₀ t T ≤ H^(1/2:ℝ) ∧ ∃ j ∈ t, H^(138/1000:ℝ) ≤ T j := by
  have hH₀ := zero_lt_one.trans hH
  have hL := Real.log_pos hH
  let a := fun i => Real.log (T i) / Real.log H
  have ht (i : ι) (hi : i ∈ s) := zero_lt_one.trans_le (hT i hi).1
  have hpos (u : Finset ι) (hu : u ⊆ s) : 0 < ∏ i ∈ u, T i :=
    prod_pos (fun i hi => ht i (hu hi))
  have he (u : Finset ι) (hu : u ⊆ s) :
      (∑ i ∈ u, a i) = Real.log (∏ i ∈ u, T i) / Real.log H := by
    rw [Real.log_prod (fun i hi => (ht i (hu hi)).ne'),sum_div]
  have ha (i : ι) (hi : i ∈ s) : a i ≤ 58405/100000 := by
    apply (div_le_iff₀ hL).mpr
    rw [← Real.log_rpow hH₀]
    exact Real.log_le_log (ht i hi) (hT _ hi).2
  have hr : 99999/100000 ≤ ∑ i ∈ s, a i := by
    rw [he _ Subset.rfl,le_div_iff₀ hL,← Real.log_rpow hH₀]
    exact Real.log_le_log (by positivity)
      (Goldbach.Dyadic2k.HighModulus.r3_group_rough_lower hH P hp hc hS (fun i hi => (hT i hi).1) hl)
  obtain ⟨t,hts,hlo,hbalance,j,hj,hj'⟩ := r7_select hc ha hr
  have hn : H^(33333/100000:ℝ) ≤ r3N₀ t T := by
    have h : 33333/100000 ≤ ∑ i ∈ t, a i := by linarith
    rw [he _ hts,le_div_iff₀ hL,← Real.log_rpow hH₀] at h
    exact (Real.log_le_log_iff (by positivity) (hpos _ hts)).mp h
  have hm : r3N₀ t T ≤ r3M₀ s t S T := by
    rw [he _ hts,he _ sdiff_subset,div_le_div_iff_of_pos_right hL] at hbalance
    have hb := (Real.log_le_log_iff (hpos _ hts) (hpos _ sdiff_subset)).mp hbalance
    exact hb.trans (le_mul_of_one_le_left (hpos _ sdiff_subset).le
      (one_le_prod₀ (fun i hi => (hS _ hi).1)))
  have hn' : r3N₀ t T ≤ H^(1/2:ℝ) := by
    rw [r3N₀, ← Real.sqrt_eq_rpow, Real.le_sqrt (hpos _ hts).le hH₀.le, pow_two]
    exact (mul_le_mul_of_nonneg_right hm (hpos _ hts).le).trans
      ((r3_group_product hts S T).trans_le hu)
  refine ⟨t,hts,hn,hm,hn',j,hj,?_⟩
  unfold a at hj'
  rw [le_div_iff₀ hL, ← Real.log_rpow hH₀] at hj'
  exact (Real.log_le_log_iff (by positivity) (ht _ (hts hj))).mp hj'

theorem r7_group (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (s : Finset ι) (S T : ι → ℝ), s.card ≤ 4 →
    (∀ i ∈ s, 1 ≤ S i ∧ S i ≤ (H:ℝ)^(1/1000000:ℝ)) →
    (∀ i ∈ s, 1 ≤ T i ∧ T i ≤ (H:ℝ)^(58405/100000:ℝ)) →
    (H:ℝ)/(Real.log H)^P ≤ 2*(∏ i ∈ s, S i*T i) → (∏ i ∈ s, S i*T i) ≤ (H:ℝ) →
    ∃ t ⊆ s, (H:ℝ)^(33333/100000:ℝ) ≤ r3N₀ t T ∧ r3N₀ t T ≤ r3M₀ s t S T ∧
      r3N₀ t T ≤ (H:ℝ)^(1/2:ℝ) ∧ ∃ j ∈ t, (H:ℝ)^(138/1000:ℝ) ≤ T j := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 1, ht.eventually
      (abl_eventually_logPower_mul_le_rpow P (C := 2) (by norm_num)
        (η := 6/1000000) (by norm_num))] with H hH hp s S T
  exact r7_group_finite hH P hp

theorem r7_grid_large_fiber (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i : ℕ, (H:ℝ)^(138/1000:ℝ) ≤ r3Base H (P+2) i →
      let B := r3Left (r3Base H (P+2) i)
      let Y := r3Right H (P+2) i
      r3Fiber H (P+2) i = Ioc B Y ∧ (H:ℝ)^(1/8:ℝ) ≤ B ∧
        Y ≤ 2*B ∧ Y ≤ H := by
  filter_upwards [r3_grid_ratio P, eventually_gt_atTop 1, r3_rounded_exp
    (β := 1/8) (α := 138/1000) (by norm_num) (by norm_num)] with H hr hH he i hi
  have hb := he _ hi
  refine ⟨r3_fiber_Ioc hH _ _,hb.lower,?_,min_le_left _ _⟩
  let Y := r3Right H (P+2) i
  have hu : (Y:ℝ) < r3Base H (P+2) (i+1) :=
    lt_of_le_of_lt (by exact_mod_cast (show Y ≤ r3Left (r3Base H (P+2) (i+1))
      from min_le_right _ _)) (r3_left_lt (zero_lt_one.trans_le (r3_base_ge _ _ _)))
  have heq : r3Base H (P+2) (i+1) = (1+r3Rho H (P+2))^1 * r3Base H (P+2) i := by
    rw [pow_one]
    exact pow_succ' _ _
  have hp := zero_le_one.trans (r3_base_ge H (P+2) i)
  have ht : (Y:ℝ) ≤ 2*(r3Left (r3Base H (P+2) i):ℝ) := by
    rw [heq] at hu
    exact (hu.le.trans (mul_le_mul_of_nonneg_right (hr 1 (by decide)) hp)).trans
      (by linarith [hb.upper])
  exact_mod_cast ht

structure Grouping (H P : ℕ) (s : Finset ι) (p : ι → ℕ × ℕ) (t : Finset ι) (j : ι) : Prop where
  sub : t ⊆ s
  card : s.card ≤ 4
  member : j ∈ t
  large : (H:ℝ)^(138/1000:ℝ) ≤ r3TBase H (P+2) p j
  fiber : r3Fiber H (P+2) (p j).2 =
    Ioc (r3Left (r3TBase H (P+2) p j)) (r3Right H (P+2) (p j).2)
  bmin : (H:ℝ)^(1/8:ℝ) ≤ r3Left (r3TBase H (P+2) p j)
  ymax : r3Right H (P+2) (p j).2 ≤ 2*r3Left (r3TBase H (P+2) p j)
  ycap : r3Right H (P+2) (p j).2 ≤ H
  ratio : ∀ d : ℕ, d ≤ 8 → (1+r3Rho H (P+2))^d ≤ 3/2
  box : R3DyadicBox H P (r3N₀ t (r3TBase H (P+2) p))
    (r3M₀ s t (r3SBase H (P+2) p) (r3TBase H (P+2) p))
  inside : (1+r3Rho H (P+2))^(2*s.card) * (∏ i ∈ s, r3Size H (P+2) (p i)) < H

theorem r7_grouping (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (s : Finset ι) (p : ι → ℕ × ℕ), s.card ≤ 4 →
    (∀ i ∈ s, r3SBase H (P+2) p i ≤ r3Y H ∧
      r3TBase H (P+2) p i ≤ (H:ℝ)^(58405/100000:ℝ)) →
    (H:ℝ)/(Real.log H)^P ≤ 2*(∏ i ∈ s, r3Size H (P+2) (p i)) →
    (1+r3Rho H (P+2))^(2*s.card) * (∏ i ∈ s, r3Size H (P+2) (p i)) < H →
    ∃ t j, Grouping H P s p t j := by
  filter_upwards [r7_group (ι := ι) P, r3_dyadic_box P,r7_grid_large_fiber P,r3_grid_ratio P]
    with H hg hd hf hr s p hc hp hl hu
  let S := r3SBase H (P+2) p
  let T := r3TBase H (P+2) p
  have hS (i : ι) (_ : i ∈ s) : 1 ≤ S i := r3_base_ge _ _ _
  have hT (i : ι) (_ : i ∈ s) : 1 ≤ T i := r3_base_ge _ _ _
  have hh : (∏ i ∈ s, S i * T i) ≤ (H:ℝ) := by
    refine le_trans (le_mul_of_one_le_left ?_ (one_le_pow₀
      (le_add_of_nonneg_right (r3_rho_nonneg H (P+2))) (n := 2*s.card))) hu.le
    exact zero_le_one.trans (one_le_prod₀ fun i hi =>
      one_le_mul_of_one_le_of_one_le (hS i hi) (hT i hi))
  obtain ⟨t,ht,h1,h2,h3,j,hj,hj'⟩ := hg s S T hc
    (fun i hi => ⟨hS i hi,(hp i hi).1⟩) (fun i hi => ⟨hT i hi,(hp i hi).2⟩) hl hh
  obtain ⟨h4,h5,h6,h7⟩ := hf _ hj'
  exact ⟨t,j,ht,hc,hj,hj',h4,h5,h6,h7,hr,
    hd _ _ h1 h2 h3 (by rw [r3_group_product ht]; exact hl)
      (by rw [r3_group_product ht]; exact hh),hu⟩

def GroupAvailable (Good : R4Condition) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ d P : ℕ, ∀ (p : Fin d → ℕ × ℕ) (t : Finset (Fin d)) (j : Fin d),
    Grouping H P univ p t j → ∀ g : Fin d → ℕ → ℝ, (∀ i, R4Kind (g i)) →
    Good H (r3N H P p t) (r3ShortSide H (P+2) p t g)

def MixedMove (opt : BOptions) : Prop :=
  DirichletGRH → ∀ J P a : ℕ, ∃ Good : R4Condition,
    GroupAvailable Good ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k → MixedMoveAt opt J P a k L Good

end WangS7
end

/-!
Siegel–Walfisz and energy bounds for a grouped product.
Based on the Wang S4 distribution argument, using the modules
MoveZero, APRect of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open private FIGold.trim_mask from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.mask_pair from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.short_mask from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates

open scoped Classical

section
variable {ι : Type*} [DecidableEq ι]

theorem Grouping.support {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : Grouping H P s p t j) {A B : ι → ArithmeticFunction ℝ}
    (ha : ∀ i ∈ s, R3Band H (P+2) 1 (r3SBase H (P+2) p i) (A i))
    (hb : ∀ i ∈ s, R3Band H (P+2) 1 (r3TBase H (P+2) p i) (B i)) :
    let F := ∏ i ∈ t, B i
    let G := (∏ i ∈ s, A i)*(∏ i ∈ s \ t, B i)
    (∀ n, F n ≠ 0 → n ∈ Ioc (r3N H P p t) (2*r3N H P p t)) ∧
    (∀ m, G m ≠ 0 → m ∈ Ioc (r3MSize H P p s t) (2*r3MSize H P p s t)) ∧
    (∀ n m, F n ≠ 0 → G m ≠ 0 → m*n < H) := by
  have hn := r3_band_prod t (fun i hi => hb i (hg.sub hi))
  have hm := (r3_band_prod s ha).mul (r3_band_prod (s \ t)
    (fun i hi => hb i (mem_sdiff.mp hi).1))
  have hc := hg.card
  have ht := card_le_card hg.sub
  have hd : (s \ t).card ≤ s.card := card_le_card sdiff_subset
  refine ⟨fun n h => hg.box.short.band (hg.ratio t.card (by omega))
    (hn.2 _ h).1 (hn.2 _ h).2,fun m h => hg.box.long.band
      (hg.ratio (s.card+(s \ t).card) (by omega)) (hm.2 _ h).1 (hm.2 _ h).2,?_⟩
  intro n m h₁ h₂
  have hn' := (hn.2 _ h₁).2
  have hm' := (hm.2 _ h₂).2
  have hc' : s.card + (s \ t).card + t.card = 2*s.card := by
    rw [Nat.add_assoc,card_sdiff_add_card_eq_card hg.sub,two_mul]
  have hmn : (m:ℝ)*n < H := by
    refine (mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')).trans_lt ?_
    rw [mul_mul_mul_comm, ← pow_add,hc']
    have he := r3_group_product hg.sub (r3SBase H (P+2) p) (r3TBase H (P+2) p)
    unfold r3N₀ r3M₀ at he
    rw [he]
    exact hg.inside
  exact_mod_cast hmn

theorem Grouping.realized {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : Grouping H P s p t j) (hH : 1 < H) (f g : ι → ℕ → ℝ) :
    let F := r3ShortSide H (P+2) p t g
    let G := r3LongSide H (P+2) p s t f g
    (∀ n, F n ≠ 0 → n ∈ Ioc (r3N H P p t) (2*r3N H P p t)) ∧
    (∀ m, G m ≠ 0 → m ∈ Ioc (r3MSize H P p s t) (2*r3MSize H P p s t)) ∧
    (∀ n m, F n ≠ 0 → G m ≠ 0 → m*n < H) :=
  hg.support (A := fun i => r3Smooth H (P+2) (p i).1 (f i))
    (B := fun i => r3Rough H (P+2) (p i).2 (g i))
    (fun i _ => r3_smooth_band hH _ _ _) (fun i _ => r3_rough_band hH _ _ _)

variable {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}

theorem Grouping.outer_support (hg : Grouping H P s p t j) (hH : 1 < H)
    (f : ι → ℕ → ℝ) (n : ℕ) (hn : r3ShortSide H (P+2) p (t.erase j) f n ≠ 0) :
    n ∈ Ioc 0 (2*r3N H P p t) := by
  have hu := card_le_card ((erase_subset j t).trans hg.sub)
  have hc := hg.card
  have hr := hg.ratio (t.erase j).card (by omega)
  have hp := r3_base_ge H (P+2) (p j).2
  have ha := r3_band_prod (x := r3TBase H (P+2) p)
    (A := fun i => r3Rough H (P+2) (p i).2 (f i)) (t.erase j)
    (fun i _ => r3_rough_band hH _ _ _)
  have hm : r3N₀ (t.erase j) (r3TBase H (P+2) p) ≤ r3N₀ t (r3TBase H (P+2) p) := by
    unfold r3N₀
    exact (le_mul_of_one_le_right (zero_le_one.trans ha.1) hp).trans_eq
      (prod_erase_mul _ _ hg.member)
  have h₁ := (ha.2 n hn).1
  have h₂ := (ha.2 n hn).2
  have h₃ : (n:ℝ) ≤ 2*(r3N H P p t:ℝ) := by
    refine (h₂.trans (mul_le_mul hr hm (zero_le_one.trans ha.1) (by norm_num))).trans ?_
    unfold r3N
    linarith [hg.box.short.upper]
  exact mem_Ioc.mpr ⟨by exact_mod_cast zero_lt_one.trans_le (ha.1.trans h₁),
    by exact_mod_cast h₃⟩

theorem Grouping.outer_mass (hg : Grouping H P s p t j) (hH : 1 < H)
    (hL : 1 ≤ Real.log H) (X : ℕ)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ t, R4Kind (f i)) :
    (r3Right H (P+2) (p j).2:ℝ) *
      (∑ n ∈ Ioc 0 X, |r3ShortSide H (P+2) p (t.erase j) f n|) ≤
        4*(r3N H P p t:ℝ)*(Real.log H)^4 := by
  let T := r3TBase H (P+2) p
  let D := r3N₀ (t.erase j) T
  have hD : 0 ≤ D := zero_le_one.trans (one_le_prod₀ fun i _ => r3_base_ge H (P+2) (p i).2)
  have hT := zero_lt_one.trans_le (show 1 ≤ T j from r3_base_ge _ _ _)
  have hL₀ := zero_le_one.trans hL
  have hu := card_le_card ((erase_subset j t).trans hg.sub)
  have hc := hg.card
  have hr := hg.ratio (t.erase j).card (by omega)
  have hY : (r3Right H (P+2) (p j).2:ℝ) ≤ 2*T j :=
    le_trans (by exact_mod_cast hg.ymax)
      (mul_le_mul_of_nonneg_left (r3_left_lt hT).le (by norm_num))
  have hm := r4_short_l1 (P := P) hH hL X p (t.erase j)
    (fun i hi => hf i (mem_of_mem_erase hi))
  have hm' : (∑ n ∈ Ioc 0 X, |r3ShortSide H (P+2) p (t.erase j) f n|) ≤
      3/2 * D * (Real.log H)^4 :=
    hm.trans (mul_le_mul (mul_le_mul_of_nonneg_right hr hD) (pow_le_pow_right₀ hL (by omega))
      (by positivity) (by positivity))
  have he : D*T j = r3N₀ t T := prod_erase_mul _ _ hg.member
  refine (mul_le_mul hY hm' (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = 3*(D*T j)*(Real.log H)^4 := by ring
    _ ≤ _ := by
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold r3N
      exact (mul_le_mul_of_nonneg_left hg.box.short.upper (by norm_num : (0:ℝ) ≤ 3)).trans_eq
        (by ring)

theorem Grouping.short_exact (hg : Grouping H P s p t j) (hH : 1 < H)
    (f : ι → ℕ → ℝ) :
    (fun n => (r3ShortSide H (P+2) p t f n : ℂ)) =
    ablBoxWeight (Ioc 0 (2*r3N H P p t))
      (Ioc (r3Left (r3TBase H (P+2) p j)) (r3Right H (P+2) (p j).2))
      (fun x => (r3ShortSide H (P+2) p (t.erase j) f x : ℂ))
      (r4RoughCoefficient H (f j)) := by
  let A := r3ShortSide H (P+2) p (t.erase j) f
  let B := r3Rough H (P+2) (p j).2 (f j)
  have he : r3ShortSide H (P+2) p t f = A*B := (prod_erase_mul _ _ hg.member).symm
  rw [he,← hg.fiber]
  refine r4_convolution_box (fun _ h => (mem_Ioc.mp h).1)
    (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).1) (hg.outer_support hH f) ?_ ?_
  · intro y hy
    change y ∈ r3Fiber H (P+2) (p j).2
    by_contra h
    simp [B,r3Rough_eval,h] at hy
  · intro y hy
    change y ∈ r3Fiber H (P+2) (p j).2 at hy
    simp only [B,r3Rough_eval,ite_eq_left hy,r4RoughCoefficient]

theorem Grouping.short_box (hg : Grouping H P s p t j) (hH : 1 < H)
    (hL : 1 ≤ Real.log H) {f : ι → ℕ → ℝ} (hf : ∀ i ∈ t, R4Kind (f i)) :
    ∃ (I : Finset ℕ) (B Y : ℕ) (F g : ℕ → ℂ),
      (fun n => (r3ShortSide H (P+2) p t f n:ℂ)) = ablBoxWeight I (Ioc B Y) F g ∧
      (∀ x ∈ I, 0 < x) ∧ (H:ℝ)^(1/8:ℝ) ≤ B ∧ Y ≤ 2*B ∧ Y ≤ H ∧
      (g = ablRoughMobiusCoefficient H ∨ g = ablRoughPlainCoefficient H ∨
        g = ablRoughLogCoefficient H) ∧
      (Y:ℝ)*(∑ x ∈ I, ‖F x‖) ≤ 4*(r3N H P p t:ℝ)*(Real.log H)^4 := by
  refine ⟨_,_,_,_,_,hg.short_exact hH f,fun _ hx => (mem_Ioc.mp hx).1,hg.bmin,hg.ymax,
    hg.ycap,(hf j hg.member).rough H,?_⟩
  simp only [Complex.norm_real,Real.norm_eq_abs]
  exact hg.outer_mass hH hL _ hf

theorem Grouping.short_weight (hg : Grouping H P s p t j) (hL : 1 ≤ Real.log H)
    {g : ι → ℕ → ℝ} (h : ∀ i ∈ t, R4Kind (g i)) :
    R4Envelope H 4 (r3ShortSide H (P+2) p t g) :=
  (r4_short_envelope hL _ _ _ h).mono hL ((card_le_card hg.sub).trans hg.card)

theorem Grouping.long_weight (hg : Grouping H P s p t j) (hL : 1 ≤ Real.log H)
    {f g : ι → ℕ → ℝ} (hf : ∀ i ∈ s, R4Kind (f i)) (h : ∀ i ∈ s, R4Kind (g i)) :
    R4Envelope H 7 (r3LongSide H (P+2) p s t f g) := by
  have he := r4_short_envelope hL (P+2) p (s \ t) (fun i hi => h i (mem_sdiff.mp hi).1)
  have ht := r4_prod_envelope (A := fun i => r3Smooth H (P+2) (p i).1 (f i)) s he
    (fun i hi => r4_smooth_weight hL _ _ (hf i hi))
  have hc := hg.card
  have hc' := card_sdiff_add_card_eq_card hg.sub
  have ht' : 0 < t.card := card_pos.mpr ⟨j,hg.member⟩
  exact ht.mono hL (by omega)

theorem Grouping.ranges (hg : Grouping H P s p t j) :
    2 * r3MSize H P p s t ≤ H ∧ 2 * r3N H P p t ≤ H := by
  have hm : 4 ≤ r3MSize H P p s t := hg.box.long.size
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  have hp : r3MSize H P p s t * r3N H P p t ≤ H := hg.box.product
  exact ⟨(Nat.mul_le_mul_right _ (show 2 ≤ r3N H P p t by omega)).trans
    ((Nat.mul_comm _ _).trans_le hp), (Nat.mul_le_mul_right _
      (show 2 ≤ r3MSize H P p s t by omega)).trans hp⟩

end

theorem Grouping.physical {d H P : ℕ} {p : Fin d → ℕ × ℕ} {t : Finset (Fin d)} {j : Fin d}
    (hg : Grouping H P univ p t j) (hh : 1 < H) (hl : 1 ≤ Real.log H)
    {f g : Fin d → ℕ → ℝ} (hf : ∀ i, R4Kind (f i)) (hw : ∀ i, R4Kind (g i)) :
    R4Physical H P (r3MSize H P p univ t) (r3N H P p t)
      (r3LongSide H (P+2) p univ t f g) (r3ShortSide H (P+2) p t g) := by
  obtain ⟨ha,hb,hc⟩ := hg.realized hh f g
  exact ⟨hg.box.short.size,hg.box.order,hg.box.mass,hg.box.product,hg.box.exponent,
    hg.box.half,hb,ha,hc,fun _ ht _ hp => r4_short_rough _ _ _ _ _ ht hp,
    hg.long_weight hl (fun i _ => hf i) (fun i _ => hw i),hg.short_weight hl (fun i _ => hw i)⟩

theorem Grouping.short_energy {ι : Type*} [DecidableEq ι]
    {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : Grouping H P s p t j) (hL : 2 ≤ Real.log H)
    {g : ι → ℕ → ℝ} (h : ∀ i ∈ t, R4Kind (g i)) (r : ℕ) :
    let N := r3N H P p t
    let a := fun n => (r3ShortSide H (P+2) p t g n:ℂ)
    (∑ n ∈ Ioc N (2*N), ‖hbMasked r a n‖^2) ≤ (N:ℝ)*(Real.log H)^527 := by
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  exact (hg.short_weight (by linarith) h).dyadic_energy (by omega) hg.ranges.2 hL r

universe v

theorem r7_short_sw (hgrh : DirichletGRH) (u G J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (ι : Type v) [DecidableEq ι] (P : ℕ)
      (s t : Finset ι) (p : ι → ℕ × ℕ) (j : ι), Grouping H P s p t j →
      ∀ f : ι → ℕ → ℝ, (∀ i ∈ t, R4Kind (f i)) →
      R4ShortAt H (r3N H P p t) u G J (fun n => (r3ShortSide H (P+2) p t f n:ℂ)) := by
  obtain ⟨C,hC,h⟩ := grh_abl_groupedRoughMasked_interval_uniform hgrh
    (η := 1/8) (by norm_num) u (G+1) (J+5)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually h, hlog.eventually_ge_atTop (4*C),
    hlog.eventually_ge_atTop 1, eventually_gt_atTop 1] with H h hc hl hH
  intro ι _ P s t p j hg f hf q _ χ hχ hq b A X hb hb'
  change 4*C ≤ Real.log H at hc
  change 1 ≤ Real.log H at hl
  have hL := zero_lt_one.trans_le hl
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH.le
  obtain ⟨I,B,Y,F,g,he,hi,hB,_,hY,hg',hm⟩ := hg.short_box hH hl hf
  have hb'' := hb'.trans (pow_le_pow_right₀ hH' (Nat.le_succ G))
  have hY' : (Y:ℝ) ≤ (H:ℝ)^(G+1) := le_trans
    (by exact_mod_cast hY) (le_self_pow₀ hH' (by omega))
  rw [he]
  refine (h q χ hχ hq b A X B Y hb hb'' hB hY' I F g hi hg').trans ?_
  rw [div_mul_eq_mul_div,mul_assoc]
  let N := r3N H P p t
  calc
    _ ≤ C * (4*(N:ℝ)*(Real.log H)^4)/(Real.log H)^(J+5) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC.le) (by positivity)
    _ = (4*C)*(N:ℝ)*(Real.log H)^4 / (Real.log H)^(J+5) := by ring
    _ ≤ Real.log H * N * (Real.log H)^4 / (Real.log H)^(J+5) := by gcongr
    _ = (N:ℝ)/(Real.log H)^J := by
      rw [pow_add]
      field_simp

private theorem r7_short_bdh (h : DirichletGRH) (K B A : ℕ) (hK : 0 < K)
    {η : ℝ} (hη : 0 < η) :
    GroupAvailable (fun H N a => ∀ L : ℕ, 0 < L → L ≤ H →
      R4BDHAt H N K B A η (fun n => (trim L a n : ℂ))) := by
  let T := r4BdhCut B A
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r7_short_sw.{0} h T 3 T, hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (3 * (K : ℝ)),
    hlog.eventually_ge_atTop (2 * ((K : ℝ)^2 + 4 * (1 + (2 * Real.pi)^2))),
    ht.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (K : ℝ)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow T (C := 1) (by norm_num) hη)]
    with H hsw hl hk hc hk' ht'
  intro d P p t j hg g hf L hL hLH
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  have hh := hg.ranges.2
  have hkind : ∀ i ∈ t, R4Kind (g i) := fun i _ => hf i
  have hw := FIGold.short_mask (hsw (Fin d) P univ t p j hg g hkind) hL hLH
  rw [FIGold.trim_mask]
  refine hw.bdh (by omega) (by omega) hK ?_ hl hk hc hk' (by simpa only [one_mul] using ht')
  intro r
  rw [FIGold.mask_pair]
  exact hg.short_energy hl hkind (r * L)

theorem r7_short_available (h : DirichletGRH) (J a : ℕ) : GroupAvailable (shortBudget J a) :=
  r7_short_bdh h 8 (2 * J + 2) (r4ZeroBudget J a) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 1000000)

theorem Grouping.inside_target {d H L P : ℕ} {p : Fin d → ℕ × ℕ} {t : Finset (Fin d)} {j : Fin d}
    (hg : Grouping H P univ p t j) (hH : 1 < H)
    (hcut : (1+r3Rho H (P+2))^(2*(univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size H (P+2) (p i)) < L)
    (f g : Fin d → ℕ → ℝ) :
    Inside L (r3LongSide H (P+2) p univ t f g) (r3ShortSide H (P+2) p t g) := by
  let s : Finset (Fin d) := univ
  have hs : t ⊆ s := hg.sub
  have ha (i : Fin d) :
      R3Band H (P+2) 1 (r3SBase H (P+2) p i) (r3Smooth H (P+2) (p i).1 (f i)) :=
    r3_smooth_band hH _ _ _
  have hb (i : Fin d) :
      R3Band H (P+2) 1 (r3TBase H (P+2) p i) (r3Rough H (P+2) (p i).2 (g i)) :=
    r3_rough_band hH _ _ _
  have hn := r3_band_prod t (fun i _ => hb i)
  have hm := (r3_band_prod s (fun i _ => ha i)).mul (r3_band_prod (s \ t) (fun i _ => hb i))
  intro n m h₁ h₂
  have hn' := (hn.2 _ h₁).2
  have hm' := (hm.2 _ h₂).2
  have hc : s.card + (s \ t).card + t.card = 2*s.card := by
    rw [Nat.add_assoc,card_sdiff_add_card_eq_card hs,two_mul]
  have hmn : (m:ℝ)*n < L := by
    refine (mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')).trans_lt ?_
    rw [mul_mul_mul_comm, ← pow_add,hc]
    have he := r3_group_product hs (r3SBase H (P+2) p) (r3TBase H (P+2) p)
    unfold r3N₀ r3M₀ at he
    rw [he]
    exact hcut
  exact_mod_cast hmn

end WangS7
end

end

section

/-!
Structure and scales of the mixed term.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 018 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open private Goldbach.Dyadic2k.HighModulus.r5_mix_cancel from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018
open private Goldbach.Dyadic2k.HighModulus.r5_tiny from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018
open private Goldbach.Dyadic2k.HighModulus.r5_mix_cancel_right from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018

/-- On the short side the first variable absorbs the entire modulus.
On the long side the square root in the Weil estimate saves more. -/
def mixB (U : ℝ) (N : ℕ) : ℕ := if (N:ℝ) ≤ U^4000 then 40 else 840

theorem mixB_le (U : ℝ) (N : ℕ) : mixB U N ≤ 840 := by
  unfold mixB
  split <;> decide

structure MixScale (H M N Q D R : ℕ) (U : ℝ) : Prop where
  big : 8 ≤ U
  base : U^10000 = (H:ℝ)
  long : (H:ℝ) ≤ U * ((M:ℝ)*N)
  upper : (N:ℝ) ≤ U^5000
  lower : U^3330 ≤ (N:ℝ)
  qlow : (N:ℝ) ≤ (Q:ℝ)*U^836
  qhigh : 2*Q ≤ N
  qr : (Q:ℝ)*R ≤ U^5831
  small : (D:ℝ) ≤ U
  bd : R5BadScale H N Q D R 0
  aux : 2*r4ZeroE H N ≤ N
  tau : ∀ a : ℕ, 0 < a → a ≤ H^3 → (a.divisors.card:ℝ)*(3 + 2*Real.log a) ≤ U
  log : 1+Real.log H ≤ U
  profile : ∀ b : ℝ, |b| ≤ U → 5*r5C r5Fourier b ≤ U^3
  tail : r5Tail 8000 (U^(mixB U N)) (U^10) ≤ 1/U^70000

def MixTailNum : Prop :=
  ∀ (H M N Q D R r : ℕ) (U : ℝ), MixScale H M N Q D R U → 0 < M → M ≤ H →
    r ∈ r4Rs H R → Q * ((r:ℝ)*r5Tail 8000 (U^(mixB U N)) (U^10)) ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U)/2

def MixFreqNum : Prop :=
  ∀ (H M N Q D R n d a : ℕ) (U : ℝ), MixScale H M N Q D R U →
    0 < M → M ≤ H → n ∈ Ioc N (2*N) → d ∈ r4Ds H D → 0 < a → a ≤ H^3 →
    (M:ℝ)/d * (∑ t ∈ r5Frequencies (U^(mixB U N+10)),
      (5*r5C r5Fourier ((H:ℝ)/((M:ℝ)*n))/(Q:ℝ)^2) * r5Prefix n d a (2*Q) t) ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U)/2

theorem r7_mix_tail_large :
    ∀ᶠ U : ℝ in atTop, ∀ N : ℕ, r5Tail 8000 (U^(mixB U N)) (U^10) ≤ 1/U^70000 := by
  filter_upwards [eventually_ge_atTop (r5Tail 8000 1 1),eventually_ge_atTop 1] with U hu h1 N
  have h₀ := zero_lt_one.trans_le h1
  have h : r5Tail 8000 (U^(mixB U N)) (U^10) = r5Tail 8000 1 1 * U^(mixB U N) / U^80000 := by
    unfold r5Tail r3TailCost
    rw [← pow_mul,one_pow,div_one]
    norm_num only [Nat.reduceMul]
    ring
  rw [h]
  calc
    _ ≤ U * U^(mixB U N) / U^80000 := by gcongr
    _ = U^(mixB U N+1) / U^80000 := by rw [mul_comm,pow_succ U (mixB U N)]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ h1 (by have := mixB_le U N; omega)

theorem r7_mix_q_lower {Q D R N : ℕ} {U : ℝ} (hu : 8 ≤ U) (hd : (D:ℝ) ≤ U)
    (hr : (R:ℝ)*N ≤ U^5833) (h : U^4999 ≤ 8*(Q:ℝ)*D*R) :
    (N:ℝ) ≤ Q*U^836 := by
  have h₀ : 0 < U := by linarith
  have step (i j k : ℕ) (hij : i+2 = j+k) (hr' : (R:ℝ)*N ≤ U^i) (h' : U^j ≤ 8*(Q:ℝ)*D*R) :
      (N:ℝ) ≤ Q*U^k := by
    refine Goldbach.Dyadic2k.HighModulus.r5_mix_cancel hu hd hr' h' (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
    rw [← pow_add,← hij,pow_add];ring
  exact step 5833 4999 836 (by decide) hr h

theorem r7_mix_sizes {H Q D R N : ℕ} (hh : 1 < (H:ℝ)) (hu : 8 ≤ r5U H)
    (hn : 0 < N) (hv : 333/1000 ≤ Real.log N / Real.log H)
    (hs : Scale H (r4X H N) Q D R) :
    r5U H^3330 ≤ (N:ℝ) ∧ (Q:ℝ)*R ≤ r5U H^5831 ∧
    (D:ℝ) ≤ r5U H ∧ (N:ℝ) ≤ Q*r5U H^836 := by
  have hH := zero_lt_one.trans hh
  let ν := Real.log N / Real.log H
  let x := r4X H N
  have hn' : (H:ℝ)^ν = N := Real.rpow_logb hH hh.ne' (by positivity)
  have hd : (D:ℝ) ≤ r5U H := hs.dmax.trans (Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num))
  have hr : (R:ℝ)*N ≤ r5U H^5833 := by
    rw [r5_u_pow,← hn']
    refine (mul_le_mul_of_nonneg_right hs.rmax (by positivity)).trans ?_
    rw [← Real.rpow_add hH]
    apply Real.rpow_le_rpow_of_exponent_le hh.le
    change limit-hbSplit ν+ν ≤ _
    unfold limit hbSplit
    split <;> norm_num <;> linarith
  have hl : r5U H^4999 ≤ 8*(Q:ℝ)*D*R := by
    rw [r5_u_pow]
    exact (Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num : (1/10000:ℝ)*(4999:ℕ) ≤ 49999/100000)).trans hs.lower.le
  refine ⟨?_,?_,hd,r7_mix_q_lower hu hd hr hl⟩
  · rw [r5_u_pow,← hn']
    exact Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num;exact hv)
  · refine (mul_le_mul hs.qmax hs.rmax (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add hH,add_sub_cancel,r5_u_pow]
    exact Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num [limit])

theorem r7_mix_scale (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N Q D R : ℕ) (B A : ℕ → ℝ),
    R4Physical H P M N B A → Scale H (r4X H N) Q D R →
    MixScale H M N Q D R (r5U H) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r5_u_large.eventually_ge_atTop 8,r5_u_large.eventually r5_mix_profile_large,
    r5_u_large.eventually r7_mix_tail_large,r5_tau_small,r7_bad_scale 0,r7_energy_ranges,
    ht.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (η := 1/10000)
      (by norm_num) (by norm_num)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow 1 (C := 2) (η := 1/10000)
      (by norm_num) (by norm_num)),
    ht.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000000)).eventually_ge_atTop 2),
    r7_zero_scales] with H hu hC hT hτ hb he hpw hlg hz h₁ M N Q D R B A hp hs
  have h := hb P M N Q D R B A hp hs
  have hh : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by have := h.hH;omega)
  obtain ⟨hl,hqr,hd,hq⟩ := r7_mix_sizes hh hu h.hN hp.exponent.1 hs
  have hN : (N:ℝ) ≤ r5U H^5000 := by rw [r5_u_pow];norm_num;exact hp.half
  have hQ : 2*Q ≤ N := by
    have hw := (h₁ N Q D R h.hN hp.exponent hs).1
    have hg := Nat.le_mul_of_pos_right Q hs.dpos
    have hf := Nat.le_mul_of_pos_right (Q*D) (r4_zero_e_pos (zero_lt_one.trans
      (show 1 < H by exact_mod_cast hh)) N)
    have hl' : Q*D*r4ZeroE H N*2 ≤ N :=
      by exact_mod_cast (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans hw
    omega
  have hx : (H:ℝ) ≤ r5U H*((M:ℝ)*N) := calc
    _ ≤ 4*(M:ℝ)*N*(Real.log H)^P := hp.lower
    _ = 4*(Real.log H)^P*((M:ℝ)*N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpw (by positivity)
  have hv : 1+Real.log H ≤ r5U H := by
    change 2*(Real.log H)^1 ≤ r5U H at hlg
    rw [pow_one] at hlg
    linarith [h.hL]
  exact ⟨hu,r5_u_eq H,hx,hN,hl,hq,hQ,hqr,hd,h,(he P M N Q D R B A hp hs).1,hτ,hv,hC,hT N⟩

theorem r7_mix_tail_num : MixTailNum := by
  intro H M N Q D R r U h hm _ hr
  have hU : 1 ≤ U := by linarith [h.big]
  have hH := h.bd.hH
  have hq := h.bd.hQ
  have hd := h.bd.hD
  have hQ : Q ≤ H := by have := h.qhigh;have := h.bd.hNH;omega
  have hD : D ≤ H := by have := h.bd.hDH;omega
  have hrH := (r4_zero_r_range hr).2.2.trans h.bd.hRH
  have hu : U ≤ (H:ℝ) := by rw [← h.base];exact le_self_pow₀ hU (by decide)
  have he : U^70000 = (H:ℝ)^7 := by rw [← h.base,← pow_mul]
  have ht := h.tail
  rw [he] at ht
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r))
    (Nat.cast_nonneg Q)).trans ?_
  exact Goldbach.Dyadic2k.HighModulus.r5_tiny (by exact_mod_cast (show 2 ≤ H by omega)) (by exact_mod_cast hm)
    (by positivity) (by positivity) (by positivity) (by linarith) (by exact_mod_cast hQ)
    (by exact_mod_cast hD) hu (by exact_mod_cast hrH)

variable {H M N Q D R d e q r v : ℕ} {U : ℝ}

theorem MixScale.m_lower (h : MixScale H M N Q D R U) : U^5833 ≤ U^(mixB U N) * (M:ℝ) := by
  have hU : 0 < U := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) h.big
  have step (i j : ℕ) (hb : U^(i+(j+1)) = (H:ℝ)) (hn : (N:ℝ) ≤ U^j) :
      U^i ≤ (M:ℝ) := by
    refine Goldbach.Dyadic2k.HighModulus.r5_mix_cancel_right (pow_pos hU (j+1)) ?_
    calc
      U^i * U^(j+1) = (H:ℝ) := by rw [← pow_add]; exact hb
      _ ≤ U * ((M:ℝ)*N) := h.long
      _ ≤ U * ((M:ℝ)*U^j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) hU.le
      _ = (M:ℝ)*U^(j+1) := by rw [pow_succ' U j,mul_left_comm]
  have h1 : 1 ≤ U := by linarith [h.big]
  unfold mixB
  split
  · rename_i hm
    have hs := step 5999 4000 h.base hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ U^40))
    rw [← pow_add]
    exact pow_le_pow_right₀ h1 (by decide)
  · have hs := step 4999 5000 h.base h.upper
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ U^840))
    rw [← pow_add]
    exact pow_le_pow_right₀ h1 (by decide)

theorem MixScale.root_lower (h : MixScale H M N Q D R U) :
    U^((mixB U N+861)*2) ≤ (N:ℝ) := by
  have h1 : 1 ≤ U := by linarith [h.big]
  unfold mixB
  split
  · exact (pow_le_pow_right₀ h1 (by decide : (40+861)*2 ≤ 3330)).trans h.lower
  · rename_i hn
    exact (pow_le_pow_right₀ h1 (by decide : (840+861)*2 ≤ 4000)).trans (le_of_not_ge hn)

theorem MixScale.x_bound (h : MixScale H M N Q D R U) (hm : 0 < M)
    (hd : d ∈ r4Ds H D) (hr : r ∈ r4Rs H R) (hq : q ∈ Ico Q (2*Q)) :
    ((q*d*r:ℕ):ℝ)/M ≤ U^(mixB U N) := by
  have hU : 1 ≤ U := le_trans (by norm_num : (1:ℝ) ≤ 8) h.big
  have h₀ := zero_lt_one.trans_le hU
  rw [div_le_iff₀ (by positivity : 0 < (M:ℝ))]
  have hd' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.le
  have hqr : q*d*r ≤ 8*D*(Q*R) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (mem_Ico.mp hq).2.le hd') (r4_zero_r_range hr).2.2).trans_eq
      (by ring)
  calc
    _ ≤ 8*(D:ℝ)*((Q:ℝ)*R) := by exact_mod_cast hqr
    _ ≤ U*U*U^5831 := mul_le_mul (mul_le_mul h.big h.small (Nat.cast_nonneg _) h₀.le)
      h.qr (by positivity) (by positivity)
    _ = U^5833 := by rw [← sq,← pow_add]
    _ ≤ _ := h.m_lower

end WangS7
end

/-!
The mixed Fourier sum. Averaging the gcd factor over signed frequencies
keeps a power saving even at the shortest side of an admissible rectangle.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 018, 019 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

private theorem mix_nroot {U N n : ℝ} {b : ℕ} (hu : 8 ≤ U) (hn : 0 < N)
    (hl : U^(b*2) ≤ N) (hh : n ≤ 2*N) : Real.sqrt n ≤ U*N/U^b := by
  have hu₀ : 0 < U := by linarith
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  rw [div_pow,← pow_mul,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2*N*N := mul_le_mul hh hl (by positivity) (by positivity)
    _ = 2*N^2 := by ring
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)


theorem MixScale.gcd_total {H M N Q D R n : ℕ} {U : ℝ}
    (h : MixScale H M N Q D R U) (hn : n ∈ Ioc N (2*N)) :
    (∑ j ∈ r5Frequencies (U^(mixB U N+10)), (n.gcd j.natAbs : ℝ)) ≤ U^(mixB U N+12) := by
  have hu : 0 < U := by linarith [h.big]
  have hn₀ := h.bd.hN.trans (mem_Ioc.mp hn).1
  have hnH := (mem_Ioc.mp hn).2.trans h.bd.hNH
  have he : r5Frequencies (U^(mixB U N+10)) = r3SignedFrequencies ⌊U^(mixB U N+10)⌋₊ := by
    unfold r5Frequencies r3SignedFrequencies
    rw [Int.natCast_floor_eq_floor (by positivity)]
  have ht : (r3Tau H:ℝ) ≤ U := by
    obtain ⟨a,ha,he⟩ := exists_mem_eq_sup (Icc 1 H) ⟨n,mem_Icc.mpr ⟨hn₀,hnH⟩⟩
      (fun v : ℕ => v.divisors.card)
    rw [r3Tau,he]
    have hl := Real.log_natCast_nonneg a
    exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 3+2*Real.log a)).trans
      (h.tau a (mem_Icc.mp ha).1 ((mem_Icc.mp ha).2.trans (Nat.le_self_pow (by decide) _)))
  rw [he]
  refine (WangS1.Phase.gcd_signed hn₀ hnH _).trans ?_
  calc
    _ ≤ U * U^(mixB U N+10) * U := mul_le_mul (mul_le_mul (by linarith [h.big])
      (Nat.floor_le (by positivity)) (by positivity) hu.le) ht (by positivity) (by positivity)
    _ = U^(mixB U N+12) := by rw [← pow_succ', ← pow_succ]

theorem sqrt_gcd_le (n : ℕ) (t : ℤ) (hn : 0 < n) :
    Real.sqrt (n.gcd t.natAbs) ≤ n.gcd t.natAbs := by
  have h : (1:ℝ) ≤ (n.gcd t.natAbs:ℝ) := by exact_mod_cast (Nat.gcd_pos_of_pos_left _ hn)
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, le_self_pow₀ h (by decide)⟩

private theorem r7_pay_prefix (b : ℕ) {U N Q G : ℝ} (hu : 8 ≤ U) (h : N ≤ Q*U^836) (hg : 0 ≤ G) :
    1 * (U^2 * (U * (U * G * (U*N/U^(b+861))))) ≤ Q / U^(b+20) * G := by
  have hu₀ : 0 < U := by linarith
  calc
    _ ≤ 1 * (U^2 * (U * (U * G * (U*(Q*U^836)/U^(b+861))))) := by gcongr
    _ = _ := by rw [pow_add U b 861,pow_add U b 20];field_simp

theorem MixScale.initialSegment {H M N Q D R n d a : ℕ} {U : ℝ}
    (h : MixScale H M N Q D R U) (hn : n ∈ Ioc N (2*N))
    (hd : d ∈ r4Ds H D) (ha : 0 < a) (ha' : a ≤ H^3)
    (t : ℤ) :
    r5Prefix n d a (2*Q) t ≤ Q / U^(mixB U N+20) * n.gcd t.natAbs := by
  have hu : 0 < U := by linarith [h.big]
  have hd₁ : 1 ≤ (d.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have hn₀ := h.bd.hN.trans (mem_Ioc.mp hn).1
  have hnH := (mem_Ioc.mp hn).2.trans h.bd.hNH
  have hh : H ≤ H^3 := Nat.le_self_pow (by decide) _
  have hc : (a.divisors.card:ℝ) ≤ U := by
    have hl := Real.log_natCast_nonneg a
    exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 3+2*Real.log a)).trans
      (h.tau a ha ha')
  have hq := h.bd.hQ
  have hqH : 2*Q ≤ H := h.qhigh.trans ((mem_Ioc.mp hn).1.le.trans hnH)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<↑(2*Q:ℕ))
    (show ((2*Q:ℕ):ℝ) ≤ H by exact_mod_cast hqH)
  have hL := Real.log_natCast_nonneg (2*Q)
  have hl' := (add_le_add_right hl (1:ℝ)).trans h.log
  have hN := h.bd.hN
  have hs := mix_nroot h.big (by positivity : (0:ℝ)<N) h.root_lower
    (show (n:ℝ) ≤ 2*N by exact_mod_cast (mem_Ioc.mp hn).2)
  have hw : r5Weil n t ≤ U * (n.gcd t.natAbs:ℝ) * (U*N/U^(mixB U N+861)) := by
    have hl₀ := Real.log_natCast_nonneg n
    rw [r5Weil,← mul_assoc,← mul_assoc,mul_comm (3 + 2*Real.log n)]
    exact mul_le_mul (mul_le_mul (h.tau n hn₀ (hnH.trans hh)) (sqrt_gcd_le n t hn₀)
      (by positivity) hu.le) hs (by positivity) (by positivity)
  unfold r5Prefix
  refine le_trans ?_ (r7_pay_prefix (mixB U N) h.big h.qlow (by positivity))
  have hw₀ := r5_weil_nn n t
  exact mul_le_mul (inv_le_one_of_one_le₀ hd₁)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hl' _) (mul_le_mul hc hw hw₀ hu.le)
      (by positivity) (by positivity)) (by positivity) zero_le_one

private theorem r7_mix_freq_pay (b : ℕ) {U M Q D : ℝ} (hu : 8 ≤ U) (hM : 0 ≤ M)
    (hQ : 0 < Q) (hD : 0 < D) (hd : D ≤ U) :
    M*(U^(b+12)*(U^3/Q^2*(Q/U^(b+20)))) ≤ M/(Q*D^2*U)/2 := by
  have hu₀ : 0 < U := by linarith
  have h : Q*D^2*U*2 ≤ Q*U^5 := calc
    _ ≤ Q*U^2*U*U := by gcongr; linarith
    _ = Q*U^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide)) hQ.le
  rw [div_div]
  refine le_trans ?_ (div_le_div_of_nonneg_left hM (by positivity) h)
  exact le_of_eq (by rw [pow_add U b 12,pow_add U b 20];field_simp)

theorem r7_mix_freq_num : MixFreqNum := by
  intro H M N Q D R n d a U h hm _ hn hd ha ha'
  have hu : 0 < U := by linarith [h.big]
  have hq := h.bd.hQ
  have hd₀ := h.bd.hD
  have hN := h.bd.hN
  have hn₁ := (mem_Ioc.mp hn).1
  have hn₀ := hN.trans hn₁
  have h₁ : |(H:ℝ)/((M:ℝ)*n)| ≤ U := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    refine h.long.trans ?_
    gcongr
  have hw := h.profile _ h₁
  have hmd : (M:ℝ)/d ≤ M := div_le_self (by positivity)
    (by exact_mod_cast (mem_filter.mp (mem_filter.mp hd).1).2.1.pos)
  refine le_trans ?_ (r7_mix_freq_pay (mixB U N) h.big (Nat.cast_nonneg M)
    (by exact_mod_cast hq : (0:ℝ) < Q) (by exact_mod_cast hd₀ : (0:ℝ) < D) h.small)
  have hc := r5C_nonneg r5Fourier ((H:ℝ)/((M:ℝ)*n))
  have hterm (t : ℤ) (_ht : t ∈ r5Frequencies (U^(mixB U N+10))) :
      5*r5C r5Fourier ((H:ℝ)/((M:ℝ)*n))/(Q:ℝ)^2 * r5Prefix n d a (2*Q) t ≤
        U^3/(Q:ℝ)^2*((Q:ℝ)/U^(mixB U N+20) * n.gcd t.natAbs) := by
    have hv := r5_weil_nn n t
    exact mul_le_mul (div_le_div_of_nonneg_right hw (sq_nonneg _))
      (h.initialSegment hn hd ha ha' t) (by unfold r5Prefix;positivity) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity : 0 ≤ (M:ℝ)/d)) ?_

  rw [← mul_sum,← mul_sum]
  refine mul_le_mul hmd ?_ (by positivity) (Nat.cast_nonneg _)
  rw [mul_comm (U^(mixB U N+12)),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.gcd_total hn) (by positivity)) (by positivity)

end WangS7
end

end
