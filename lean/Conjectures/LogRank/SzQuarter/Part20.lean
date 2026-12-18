import Conjectures.LogRank.SzQuarter.Part19

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentBudget.Stable
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

lemma moderate_shift {f d g : Regime → ℝ}
    (hf : Moderate f) (hd : Moderate d) (hg : Poly g) (hp : ∀ q, 0 < g q) :
    ∀ᶠ q in large, f q * q.K^(-(g q)⁻¹ / 3) ≤ ((d q)⁻¹)^2 := by
  have hh := (hf.mul (hd.pow 2)).narrow
    ((Poly.cnst (by norm_num : (0:ℝ) ≤ 3)).mul hg) (fun q => mul_pos (by norm_num) (hp q))
  filter_upwards [hh] with q hq
  have h := hd.pos q
  have ht : 0 < q.K^((3*g q)⁻¹) := rpow_pos_of_pos q.pos _
  rw [show -(g q)⁻¹ / 3 = -(3*g q)⁻¹ by rw [szRealInv]; ring,rpow_neg q.pos.le]
  rw [mul_inv_le_iff₀ ht,inv_pow,le_inv_mul_iff₀ (by positivity),mul_comm]
  exact hq

namespace Rates
variable (c : Rates)

lemma rescale :
    ∀ᶠ q in large, ∀ r : ℝ, (8*c.H q)^4 * q.K^(r-(c.gap q)⁻¹/2) ≤ q.K^r := by
  have hf := ((Moderate.cnst (by norm_num : (1:ℝ) ≤ 8)).mul c.H_mod).pow 4
  have hg := (Poly.cnst (by norm_num : (0:ℝ) ≤ 2)).mul c.gap_poly
  filter_upwards [hf.narrow hg (fun q => mul_pos (by norm_num) (c.gap_pos q))] with q hq r
  refine (mul_le_mul_of_nonneg_right hq (rpow_pos_of_pos q.pos _).le).trans_eq ?_
  rw [← rpow_add q.pos,szRealInv]
  congr 1
  ring

lemma stable :
    ∀ᶠ q in large, 10^4*(8*c.H q)^2*q.K^(-(c.gap q)⁻¹/3) ≤
      min ((c.delta q)^2) (((c.cov q)⁻¹)^2) := by
  have hf := (Moderate.cnst (by norm_num : (1:ℝ) ≤ 10^4)).mul
    (((Moderate.cnst (by norm_num : (1:ℝ) ≤ 8)).mul c.H_mod).pow 2)
  filter_upwards [moderate_shift hf c.delta_mod c.gap_poly c.gap_pos,
    moderate_shift hf c.cov_mod c.gap_poly c.gap_pos] with q hd hc
  exact le_min hd hc

lemma restriction_mod :
    Moderate (fun q => 1 + 2*log (10^4*c.G q*c.W q)) := by
  have he := ((Moderate.cnst (by norm_num : (1:ℝ) ≤ 10^4)).mul c.G_mod).mul c.W_mod
  exact ((Poly.cnst zero_le_one).add ((Poly.cnst (by norm_num)).mul he.cost)).moderate
    fun q => le_add_of_nonneg_right (mul_nonneg (by norm_num) (he.cost.nn _))

lemma cost :
    ∀ᶠ q in large, (c.T q:ℝ)*(q.K^(2*rate) + 2*log (10^4*c.G q/(c.W q)⁻¹)) ≤
      q.K^(0.05:ℝ) := by
  filter_upwards [(c.T_mod.mul c.restriction_mod).room (by norm_num : (0:ℝ) < 0.01)]
    with q hq
  have h : 1 ≤ q.K^(2*rate) := one_le_rpow q.one (by norm_num [rate])
  have he := ((Moderate.cnst (by norm_num : (1:ℝ) ≤ 10^4)).mul c.G_mod).mul c.W_mod
  rw [div_inv_eq_mul]
  calc
    _ ≤ (c.T q:ℝ)*(1 + 2*log (10^4*c.G q*c.W q))*q.K^(2*rate) := by
      rw [mul_assoc (c.T q:ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [le_mul_of_one_le_right (he.cost.nn q) h]
    _ ≤ q.K^(0.01:ℝ)*q.K^(2*rate) :=
      mul_le_mul_of_nonneg_right hq (zero_le_one.trans h)
    _ ≤ _ := by
      rw [← rpow_add q.pos]
      exact rpow_le_rpow_of_exponent_le q.one (by norm_num [rate])

end Rates

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Trials
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

namespace Rates
variable (c : Rates) (q : Regime)

def load := (c.size q + log (c.last q) + c.gap q + log (2*c.fine q)) ^ c.U

def capacity :=
  2 + 5*q.width + 1/rate + (log (2*c.last q) + c.load q) + log (2+log q.K)

lemma load_poly : Poly c.load :=
  (((c.size_poly.add c.last_mod.cost).add c.gap_poly).add
    ((Moderate.cnst (by norm_num)).mul c.fine_mod).cost).pow c.U

lemma capacity_poly : Poly c.capacity :=
  ((((Poly.cnst (by norm_num)).add ((Poly.cnst (by norm_num)).mul Regime.width_poly)).add
    (Poly.cnst (by norm_num [rate]))).add
      (((Moderate.cnst (by norm_num)).mul c.last_mod).cost.add c.load_poly)).add Poly.loglog

lemma search :
    ∀ᶠ q in large, (c.size q + log (c.first q) + 1/(c.gap q)⁻¹)^c.U ≤ log q.K := by
  simp only [div_inv_eq_mul,one_mul]
  exact (((c.size_poly.add c.first_mod.cost).add c.gap_poly).pow c.U).room

lemma work_le {m : ℕ} (hm : (c.plan q).possible c.B m) :
    TangentCoarse.work q.K q.width (c.delta q) (c.gap q)⁻¹ m (c.fine q)⁻¹ ^ c.U ≤
      c.load q := by
  have h₁ : (1:ℝ) ≤ m := (c.first_mod.ge q).trans (Nat.cast_le.mpr hm.1)
  have h₂ : (m:ℝ) ≤ c.last q := hm.2
  have h₃ := log_nonneg (show 1 ≤ 2*c.fine q by linarith [c.fine_mod.ge q])
  unfold TangentCoarse.work load
  rw [div_inv_eq_mul,div_inv_eq_mul,one_mul]
  exact pow_le_pow_left₀ (add_nonneg (add_nonneg
    (add_nonneg (c.size_poly.nn q) (log_nonneg h₁)) (c.gap_poly.nn q)) h₃)
    (by unfold size; gcongr) _

lemma trial :
    ∀ᶠ q in large, ∀ m, (c.plan q).possible c.B m →
      TangentCoarse.work q.K q.width (c.delta q) (c.gap q)⁻¹ m (c.fine q)⁻¹ ^ c.U ≤
        log q.K := by
  filter_upwards [c.load_poly.room] with q hq m hm
  exact (c.work_le q hm).trans hq

lemma size_bounds {m : ℕ} (hm : (c.plan q).possible c.B m) {ε' : ℝ}
    (he : exp (-(TangentCoarse.work q.K q.width (c.delta q) (c.gap q)⁻¹ m
      (c.fine q)⁻¹ ^ c.U)) ≤ ε') (he' : ε' ≤ (c.fine q)⁻¹) :
    0 ≤ TangentQuantum.size q.K (5*q.width) rate m 1 ε' ∧
      TangentQuantum.size q.K (5*q.width) rate m 1 ε' ≤ c.capacity q := by
  have h₁ : (1:ℝ) ≤ m := (c.first_mod.ge q).trans (Nat.cast_le.mpr hm.1)
  have h₂ : (m:ℝ) ≤ c.last q := hm.2
  have h₃ := (exp_pos _).trans_le he
  have h₄ := he'.trans (inv_le_one_of_one_le₀ (c.fine_mod.ge q))
  have h₅ := (le_log_iff_exp_le h₃).mpr he
  have h₆ : log (2*(m:ℝ)) ≤ log (2*c.last q) := log_le_log (by linarith) (by linarith)
  unfold TangentQuantum.size capacity
  rw [mul_one]
  constructor
  · have hw := Regime.width_poly.nn q
    have hlog := log_nonneg ((le_div_iff₀ h₃).mpr (by linarith) : 1 ≤ 2*m/ε')
    have h := q.loglog_nn
    unfold rate
    linarith only [hlog,h,hw]
  rw [log_div (by positivity) h₃.ne']
  linarith only [c.work_le q hm,h₅,h₆]

lemma rank (L : ℕ) :
    ∀ᶠ q in large, ∀ m, (c.plan q).possible c.B m → ∀ ε' : ℝ,
      exp (-(TangentCoarse.work q.K q.width (c.delta q) (c.gap q)⁻¹ m
        (c.fine q)⁻¹ ^ c.U)) ≤ ε' → ε' ≤ (c.fine q)⁻¹ →
      (c.N q:ℝ)*c.T q*TangentQuantum.rankCost q.K (5*q.width) rate m ε' L ≤
        q.K^(rate/2) := by
  have hf := (c.N_mod.mul c.T_mod).mul (c.capacity_poly.pow L).exponential
  filter_upwards [hf.room (by norm_num [rate] : 0 < rate/2)] with q hq m hm ε' he he'
  obtain ⟨hn,ht⟩ := c.size_bounds q hm he he'
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (pow_le_pow_left₀ hn ht L))
    (by positivity)).trans hq

end Rates

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Main
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

namespace Rates
variable (c : Rates)

theorem feasible (L₀ L J : ℕ) :
    ∀ᶠ q in large, Checks (c.plan q) q.K c.C₀ c.C q.D L₀ L c.B c.U J := by
  filter_upwards [Regime.dimension,c.relative L₀,c.projection,c.log_gap,c.regularize J,
    c.rescale,c.stable,c.search,c.trial,c.rank L,c.cost] with
    q hdim hrel hproj hgap hreg hres hstable hsearch htrial hrank hcost
  exact {
    n_eq := Regime.grade_eq q
    D₀_eq := rfl
    N_pos := c.N_pos q
    T_pos := c.T_pos q
    m₀_pos := c.first_pos q
    H_ge := c.H_ge q
    G_ge := c.G_mod.ge q
    G₀_ge := c.G₀_mod.ge q
    h_ge := c.h_mod.ge q
    h_le := c.h_le q
    R_ge := c.R_mod.ge q
    w_pos := inv_pos.mpr (c.W_mod.pos q)
    w_le := inv_le_one_of_one_le₀ (c.W_mod.ge q)
    δ_pos := c.delta_pos q
    δ_le := c.delta_le q
    σ_pos := inv_pos.mpr (c.gap_pos q)
    η_pos := inv_pos.mpr (c.Y_mod.pos q)
    η_le := inv_le_one_of_one_le₀ (c.Y_mod.ge q)
    ζ_pos := inv_pos.mpr (c.Z_mod.pos q)
    ε₁_pos := inv_pos.mpr (c.P_mod.pos q)
    εcov_pos := inv_pos.mpr (c.cov_mod.pos q)
    ε_pos := inv_pos.mpr (c.fine_mod.pos q)
    ε_le := c.epsilon_le q
    terminal := q.terminal
    dimension := hdim
    relative := hrel
    signal := (c.signal q).le
    accuracy := c.accuracy q
    projection := hproj
    growth := rfl
    gain := (c.gain q).le
    markov := c.markov q
    sigma := c.sigma q
    gap := c.block_gap q
    log_gap := hgap
    regularize := hreg
    rescale := hres
    stable := hstable
    degree := c.initial_degree q
    search := hsearch
    trial := htrial
    rank := hrank
    precision := fun _ => c.precision q
    compress := c.compress q
    covariance := c.covariance q
    clip := c.clip q
    perturb := c.perturb q
    double := c.double q
    cost := hcost
    coefficient := c.coefficient_bound q
    product := c.product_bound q
    stop := c.stop q
  }

end Rates

theorem choices {C₀ C : ℝ} (hc₀ : 1 ≤ C₀) (hc : 1 ≤ C) (L₀ L B U J : ℕ) :
    ∃ N : ℕ, ∀ {K : ℝ} {D : ℕ}, 2 ≤ K → 2 ≤ D → (2+(D:ℝ))^N ≤ log K →
      ∃ p, Checks p K C₀ C D L₀ L B U J := by
  let c : Rates := ⟨C₀,C,B,U,hc₀,hc⟩
  obtain ⟨N,hN⟩ := large_iff.mp (c.feasible L₀ L J)
  refine ⟨N,fun {K D} hk hd hK => ?_⟩
  let q : Regime := ⟨K,D,hk,hd⟩
  exact ⟨c.plan q,hN q hK⟩

end LogRank.TangentBudget
end

-- LogRank.TangentBalance.Relative
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel (Op)
variable {Y V : Type} [Fintype Y] [Fintype V]
  {μ : Law Y} {s : Y → V → ℝ}
  {K C M η : ℝ} {D L : ℕ}

omit [Fintype V] in
lemma independent_second (μ : Law Y) (s : Y → V → ℝ) :
    second μ s ⊗ₖ second μ s =
      ∑ x, μ x • second μ (fun y => prodVec (s y) (s x)) := by
  ext i j
  simp only [kron_entry,second,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,projector,vecMulVec_apply,prodVec,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma measured_energy (μ : Law Y) (v : Y → V → ℝ) (A : Mat V) :
    (μ.E fun y => vnorm (A *ᵥ v y)^2) = (Aᵀ * A * second μ v).trace := by
  simp only [← trace_second,quad_gram,vnorm_sq]

lemma independent_energy (μ : Law Y) (s : Y → V → ℝ) (A : Mat (V × V)) :
    (μ.E fun x => μ.E fun y => vnorm (A *ᵥ prodVec (s y) (s x))^2) =
      (Aᵀ * A * (second μ s ⊗ₖ second μ s)).trace := by
  rw [independent_second]
  simp only [measured_energy]
  simp only [Law.E,Finset.mul_sum,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul]

def halved (s : Y → V → ℝ) (y : Y) : V → ℝ := (1/2:ℝ) • s y

omit [Fintype Y] in
lemma halved_bound (hs : ∀ y, vnorm (s y) ≤ 2) (y : Y) : vnorm (halved s y) ≤ 1 := by
  rw [halved,vnorm_scale,abs_of_pos (by norm_num)]
  linarith only [hs y]

omit [Fintype Y] in
lemma halved_energy (s : Y → V → ℝ) (A : Mat (V × V)) (x y : Y) :
    vnorm (A *ᵥ prodVec (halved s y) (halved s x))^2 =
      (1/16:ℝ) * vnorm (A *ᵥ prodVec (s y) (s x))^2 := by
  rw [halved,halved,ScaleAlgebra.prodVec_scale,mulVec_smul,vnorm_scale,mul_pow,
    sq_abs]
  ring

lemma relative_of_energies (hm : 1 ≤ M) (hη : 0 ≤ η)
    (h : ∀ A : Mat (V × V), Small A →
      (μ.E fun x => vnorm (A *ᵥ prodVec (halved s x) (halved s x))^2) ≤
        M * (μ.E fun x => μ.E fun y =>
          vnorm (A *ᵥ prodVec (halved s y) (halved s x))^2) + (η/4)^2) :
    Relative μ s M η := by
  refine ⟨hm,hη,?_⟩
  unfold doubleSample
  rw [sample_gram]
  refine ScaleCuts.order_of_trace (second_psd _ _) (kron_psd (second_psd _ _) (second_psd _ _))
    (by linarith : 0 ≤ M) ?_
  intro A hA
  have he := h A hA
  simp only [halved_energy,Law.E_mul_left] at he
  rw [independent_energy,measured_energy] at he
  linarith only [he]

end LogRank.TangentBalance
end

-- LogRank.TangentBalance.Regular
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel (Op)
variable {Y V : Type} [Fintype Y] [Fintype V]
  {p μ : Law Y} {s : Y → V → ℝ}
  {K C η A B : ℝ} {D L : ℕ}

lemma cubic_budget (hb : 4 ≤ B) (ha : 0 ≤ A) (hab : A ≤ 10*B)
    (hL : B^(3*L) ≤ log K) : A^L ≤ log K := by
  rw [pow_mul] at hL
  refine (pow_le_pow_left₀ ha (hab.trans ?_) L).trans hL
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

lemma regularize (h : Regularization L) (hk : 2 ≤ K) (hd : 2 ≤ D)
    (hL : (2+(D:ℝ))^(3*L) ≤ log K) (hv : (Fintype.card V : ℝ) ≤ K^D)
    (p : Law Y) (hs : ∀ y, vnorm (s y) ≤ 2) :
    ∃ μ : Law Y, Change p μ (K^(1/4:ℝ)) ∧ Scalar μ K (1/8) (halved s) := by
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have hL' : (2 + log (2 + (Fintype.card Unit : ℝ)) + log (2*D) +
      1/(1/4-1/8))^L ≤ log K := by
    norm_num
    refine cubic_budget (by linarith : 4 ≤ 2+(D:ℝ)) ?_ ?_ hL
    · linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 3),
        log_nonneg (by linarith : (1:ℝ) ≤ 2*D)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
      log_le_sub_one_of_pos (by linarith : (0:ℝ) < 2*D)]
  have hv' : (Fintype.card V : ℝ) ≤ K^(D:ℝ) := by rwa [Real.rpow_natCast]
  obtain ⟨μ,hμ,hs',_⟩ := h (V := fun _ : Unit => V) hk (by linarith : (1:ℝ) ≤ D)
    (by norm_num : (0:ℝ) < 1/8) (by norm_num : (1:ℝ)/8 < 1/4) (by norm_num) hL'
    (fun _ => hv') p (fun _ => halved s) (fun _ y _ => (halved_bound hs y).trans (by norm_num))
  exact ⟨μ,hμ,hs' ()⟩

lemma comparison_budget (hd : 2 ≤ D) (hη : 0 < η) (hη' : η ≤ 1)
    (hL : (2+(D:ℝ)+log (2/η))^(3*L) ≤ log K) :
    (2+2*(D:ℝ)+1/(1/8)+log (2*4/(η/4)))^L ≤ log K := by
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have ht := log_nonneg ((le_div_iff₀ hη).mpr (by linarith) : 1 ≤ 2/η)
  rw [show 2*4/(η/4) = 16*(2/η) by ring,log_mul (by norm_num) (by positivity)]
  refine cubic_budget (by linarith) ?_ ?_ hL
  · linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 16)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

lemma comparison_factor (hC : 1 ≤ C) (D : ℕ) :
    (ScaleCuts.multiplier C (2*D) (1/8))^2 ≤ exp (32*C*((D:ℝ)+1)) := by
  rw [ScaleCuts.multiplier,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith

theorem comparison (h : ScaleCuts.Relative C L) (hC : 1 ≤ C)
    (hk : 2 ≤ K) (hd : 2 ≤ D) (hv : (Fintype.card V : ℝ) ≤ K^D)
    (hs : ∀ y, vnorm (s y) ≤ 2) (hr : Scalar μ K (1/8) (halved s))
    (hη : 0 < η) (hη' : η ≤ 1) (hL : (2+(D:ℝ)+log (2/η))^(3*L) ≤ log K) :
    Relative μ s (exp (32*C*((D:ℝ)+1))) η := by
  have hv' : (Fintype.card V : ℝ) ≤ K^(2*(D:ℝ)) := by
    rw [← Real.rpow_natCast] at hv
    exact hv.trans (rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) D]))
  have hw : (Fintype.card (V × V) : ℝ) ≤ K^(2*(D:ℝ)) := by
    rw [Fintype.card_prod,Nat.cast_mul,two_mul,rpow_add (by linarith : 0 < K),rpow_natCast]
    exact mul_self_le_mul_self (by positivity) hv
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have hc := zero_lt_one.trans_le hC
  refine relative_of_energies (one_le_exp_iff.mpr (by positivity)) hη.le ?_
  intro A hA
  have ht := h hk (by linarith : 1 ≤ 2*(D:ℝ)) (le_refl 4) (by norm_num : (0:ℝ) < 1/8)
    (by norm_num) (div_pos hη (by norm_num : (0:ℝ) < 4)) (by linarith)
    (comparison_budget hd hη hη' hL) hv' hv' hw μ (halved s) (halved s) A
    (((Op.of_small hA).mono (by norm_num)).bound)
    (fun y _ => ⟨halved_bound hs y,halved_bound hs y⟩) hr
  exact ht.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (comparison_factor hC D)
      (μ.E_nonneg fun _ => μ.E_nonneg fun _ => sq_nonneg _)) _)

end LogRank.TangentBalance
end

-- LogRank.TangentBalance.Budget
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {D N : ℕ} {K R : ℝ}

lemma size_budget (hd : 2 ≤ D) (hn : 6 ≤ N) (ht : (2+(D:ℝ))^N ≤ log K) :
    4096 ≤ log K ∧ 64*D ≤ log K := by
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have hN := (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 2+D) hn).trans ht
  have h₁ : 4 ≤ 2+(D:ℝ) := by linarith
  constructor
  · exact (show (4096:ℝ) = 4^6 by norm_num).trans_le
      ((pow_le_pow_left₀ (by norm_num) h₁ 6).trans hN)
  rw [pow_succ] at hN
  have hh : 64 ≤ (2+(D:ℝ))^5 :=
    le_trans (by norm_num : (64:ℝ) ≤ 4^5) (pow_le_pow_left₀ (by norm_num) h₁ _)
  exact (mul_le_mul hh (by linarith : (D:ℝ) ≤ 2+D) (by positivity) (by positivity)).trans hN

lemma quarter_large (hk : 2 ≤ K) (h : 4096 ≤ log K) : 288 ≤ K^(1/4:ℝ) := by
  rw [rpow_def_of_pos (by linarith : 0 < K)]
  exact le_trans (by linarith) (add_one_le_exp _)

lemma eighth_large (hk : 2 ≤ K) (h : 4096 ≤ log K) :
    128 / K^(1/4:ℝ) ≤ (K^(-(1/16:ℝ)))^2 := by
  have hp : 0 < K := by linarith
  rw [div_le_iff₀ (by positivity),← rpow_mul_natCast hp.le,← rpow_add hp,
    rpow_def_of_pos hp]
  push_cast
  exact le_trans (by linarith) (add_one_le_exp _)

lemma dimension_budget (hk : 2 ≤ K) (h : 64*D ≤ log K) :
    1 + D*log K ≤ K^(1/4:ℝ) := by
  have hp : 0 < K := by linarith
  have h₀ := log_nonneg (by linarith : 1 ≤ K)
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ log K * (1/8) + 1)
    (add_one_le_exp _) 2
  rw [sq (exp _),← exp_add,show log K * (1/8) + log K * (1/8) = log K * (1/4) by ring,
    ← rpow_def_of_pos hp] at he
  nlinarith only [h₀,he,mul_le_mul_of_nonneg_right h h₀]

lemma union_budget (hk : 2 ≤ K) (h : 64*D ≤ log K) (hr : R ≤ K^D) :
    R * exp (-(K^(1/4:ℝ))) ≤ 1/2 := by
  refine (mul_le_mul_of_nonneg_right hr (exp_pos _).le).trans ?_
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul,
    ← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by norm_num),log_pow]
  linarith only [dimension_budget hk h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end LogRank.TangentBalance
end

-- LogRank.TangentBalance.Matching
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel (Op)
variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V]
  {p μ : Law Y} {ν ρ : Law X} {s : Y → V → ℝ} {t : X → V → ℝ}
  {b L : ℝ} {Θ : Mat V} {M : Matrix Y X ℝ}

def restrict (p : Law Y) (s : Y → V → ℝ) (y : Y) : V → ℝ :=
  if 0 < p y then s y else 0

lemma restrict_bound (h : Matched p s Θ b) (y : Y) : vnorm (restrict p s y) ≤ 2 := by
  unfold restrict
  split
  · exact h.bound y ‹_›
  simp

lemma restrict_match (h : Matched p s Θ b) : Matched p (restrict p s) Θ b := by
  refine ⟨fun y _ => restrict_bound h y,fun ρ hρ => ?_⟩
  have he : sample ρ (restrict p s) = sample ρ s := by
    ext y i
    rcases (ρ.nn y).eq_or_lt with he|he
    · simp [sample,← he]
    simp [sample,restrict,hρ.ac y he]
  rw [← sample_gram,he,sample_gram]
  exact h.close ρ hρ

lemma restrict_represents (h : Represents M p ν L s t) :
    Represents M p ν L (restrict p s) (restrict ν t) := by
  intro y x hy hx
  simpa only [restrict,ite_eq_left hy,ite_eq_left hx] using h y x hy hx

lemma trace_bound (μ : Law Y) (hs : ∀ y, vnorm (s y) ≤ 2) : (second μ s).trace ≤ 4 := by
  rw [← sample_gram,← hs2_tr,sample_sq]
  refine μ.E_le_of_forall_le fun y _ => ?_
  exact (pow_le_pow_left₀ (vnorm_nn _) (hs y) 2).trans_eq (by norm_num)

lemma mass_bound (μ : Law Y) (hs : ∀ y, vnorm (s y) ≤ 2) : fnorm (doubleSample μ s) ≤ 9 := by
  rw [doubleSample,fnorm_iff (by norm_num),sample_sq]
  refine μ.E_le_of_forall_le fun y _ => ?_
  rw [vnorm_prod,← sq]
  exact (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (vnorm_nn _) (hs y) 2) 2).trans
    (by norm_num)

lemma closeness (hs : Matched p s Θ b) (ht : Matched ν t Θ b)
    (hμ : Change p μ b) (hρ : Change ν ρ b) :
    nuclear (second μ s - second ρ t) ≤ 16 / b := by
  rw [show second μ s - second ρ t = second μ s - Θ + (Θ - second ρ t) by abel]
  apply (ScaleNuclear.triangle _ _).trans
  rw [ScaleNuclear.sub_comm Θ]
  exact (add_le_add (hs.close μ hμ) (ht.close ρ hρ)).trans_eq (by ring)

lemma first_lower [DecidableEq V] (hΘ : Θ.PosSemidef) (hT : Θ.trace = 1)
    (hs : Matched p s Θ b) (ht : Matched ν t Θ b) (hb : 288 ≤ b)
    (hμ : Change p μ b) (hρ : Change ν ρ b) :
    1/2 ≤ nuclear (sample ρ t * thetaRoot μ s) := by
  let A := root hΘ
  have ha : Aᵀ * A = Θ := root_gram _
  have he : hs2 A = 1 := by rw [hs2_tr,ha,hT]
  have hε : 8/b ≤ (1/6:ℝ)^2 := (div_le_iff₀ (by linarith : 0 < b)).mpr (by linarith)
  have h₁ : nuclear (Aᵀ * A - (sample ρ t)ᵀ * sample ρ t) ≤ (1/6:ℝ)^2 := by
    rw [ha,sample_gram,ScaleNuclear.sub_comm]
    exact (ht.close ρ hρ).trans hε
  have h₂ : nuclear (Aᵀ * A - (thetaRoot μ s)ᵀ * thetaRoot μ s) ≤ (1/6:ℝ)^2 := by
    rw [ha,thetaRoot_gram,ScaleNuclear.sub_comm]
    exact (hs.close μ hμ).trans hε
  have h := (abs_le.mp (ScaleNuclear.pairing (by norm_num) (by norm_num)
    he.le he.le h₁ h₂)).2
  rw [psd_eq (cogram_psd A),← hs2_trace,he,thetaRoot,root_symm] at h
  unfold thetaRoot
  linarith

lemma square_pair (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M μ ν L s t)
    (hL : 1 ≤ L) (y : Y) (x : X) (hy : 0 < μ y) (hx : 0 < ν x) :
    (s y ⬝ᵥ t x)^2 = 1/L^2 := by
  have e := hm y x
  rw [h y x hy hx,mul_pow] at e
  exact (eq_div_iff (pow_ne_zero 2 (by linarith : L ≠ 0))).mpr
    ((mul_comm _ _).trans e)

lemma paired_moment (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M μ ν L s t)
    (hL : 1 ≤ L) : (second μ s * second ν t).trace = 1/L^2 := by
  rw [trace_mul_comm,← trace_second]
  refine (μ.E_congr fun y hy => ?_).trans (μ.E_const _)
  rw [quad_second]
  exact (ν.E_congr fun x hx => square_pair hm h hL y x hy hx).trans (ν.E_const _)

lemma moment_small (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M μ ν L s t)
    (hL : 1 ≤ L) (hb : 0 < b) (hl : b < 64 * L^2)
    (hs : ∀ y, vnorm (s y) ≤ 2) (hc : nuclear (second μ s - second ν t) ≤ 16/b) :
    hs2 (second μ s) ≤ 128/b := by
  have hf : fnorm (sample μ s) ≤ 2 := by
    rw [fnorm_iff (by norm_num),hs2_tr,sample_gram]
    exact (trace_bound μ hs).trans_eq (by norm_num)
  have ho := (Op.frob (sample μ s)).mono hf
  have ho' : Op (second μ s) 4 := by
    simpa only [sample_gram,show (2:ℝ)*2 = 4 by norm_num] using ho.transpose.comp ho
  have he := op_dual ho' (by norm_num) (second μ s - second ν t)
  rw [ip,symm_of_psd (second_psd μ s),Matrix.mul_sub,trace_sub,paired_moment hm h hL] at he
  have hi : 1/L^2 ≤ 64/b := by
    have : 0 < L := by linarith
    field_simp
    linarith
  rw [hs2_tr,symm_of_psd (second_psd μ s),show 128/b = 4*(16/b)+64/b by ring]
  linarith only [he,hi,hc]

end LogRank.TangentBalance
end

-- LogRank.TangentBalance.Projection
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {X Y V : Type} [Fintype Y] [Fintype V]

lemma projection (A B : Matrix Y V ℝ) (u : X → V → ℝ)
    (h : ∀ x, A *ᵥ u x = B *ᵥ u x) :
    ∃ P : Mat V, Pᵀ = P ∧ P * P = P ∧ Small P ∧
      (∀ x, P *ᵥ u x = 0) ∧ fnorm (A - A * P) ≤ fnorm B := by
  let P := back (A-B) * (A-B)
  have ht : Pᵀ = P := back_symm _
  have hi : P * P = P := by unfold P; rw [← Matrix.mul_assoc,back_left]
  refine ⟨P,ht,hi,back_small _,fun x => ?_,?_⟩
  · unfold P
    rw [← mulVec_mulVec,sub_mulVec,h x,sub_self,mulVec_zero]
  have hs : Gram.Small (1 - P) := by
    apply small_of_projection
    · rw [transpose_sub,transpose_one,ht]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
  have he : (A-B) * P = A-B := by unfold P; rw [← Matrix.mul_assoc,back_right]
  rw [Matrix.sub_mul] at he
  have he' : A - A * P = B * (1-P) := by
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_iff_eq_add.mp he]
    abel
  rw [he']
  exact fnorm_small_right hs _

lemma mean_energy (μ : Law Y) (s : Y → V → ℝ) :
    vnorm (mean μ (fun y => prodVec (s y) (s y))) ^ 2 = hs2 (second μ s) := by
  simp only [vnorm_sq,dot_sq,Fintype.sum_prod_type,mean,Finset.sum_apply,Pi.smul_apply,
    prodVec,hs2,second,Matrix.sum_apply,Matrix.smul_apply,projector,vecMulVec_apply]

omit [Fintype V] in
lemma zero_square (s : V → ℝ) : prodVec (0 : V → ℝ) s = 0 :=
  funext fun _ => zero_mul _

variable [Fintype X] {μ : Law Y} {ν : Law X} {s : Y → V → ℝ} {t : X → V → ℝ}
  {M : Matrix Y X ℝ} {L κ : ℝ}

lemma square_const (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M μ ν L s t)
    (hL : 1 ≤ L) (ht : ∀ x, ν x = 0 → t x = 0)
    (x : X) (y : Y) (hy : 0 < μ y) :
    prodVec (s y) (s y) ⬝ᵥ prodVec (t x) (t x) =
      mean μ (fun z => prodVec (s z) (s z)) ⬝ᵥ prodVec (t x) (t x) := by
  rcases (ν.nn x).eq_or_lt with hx|hx
  · rw [ht _ hx.symm,zero_square,dotProduct_zero,dotProduct_zero]
  rw [prod_dot,← sq,square_pair hm h hL y x hy hx,dotProduct_comm,dot_mean]
  refine (μ.E_const _).symm.trans (μ.E_congr fun z hz => ?_)
  rw [dotProduct_comm,prod_dot,← sq,square_pair hm h hL z x hz hx]

theorem square_projection (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M μ ν L s t)
    (hL : 1 ≤ L) (ht : ∀ x, ν x = 0 → t x = 0)
    (hk : 0 ≤ κ) (hc : hs2 (second μ s) ≤ κ^2) :
    ∃ P : Mat (V × V), Pᵀ = P ∧ P * P = P ∧ Small P ∧
      (∀ x, P *ᵥ prodVec (t x) (t x) = 0) ∧
      fnorm (doubleSample μ s - doubleSample μ s * P) ≤ κ := by
  let b := mean μ (fun y => prodVec (s y) (s y))
  let B := sample μ (fun _ => b)
  have he (x : X) : doubleSample μ s *ᵥ prodVec (t x) (t x) = B *ᵥ prodVec (t x) (t x) := by
    funext y
    change (√(μ y) • prodVec (s y) (s y)) ⬝ᵥ _ = (√(μ y) • b) ⬝ᵥ _
    rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    rcases (μ.nn y).eq_or_lt with hy|hy
    · rw [← hy,sqrt_zero,zero_mul,zero_mul]
    rw [square_const hm h hL ht x y hy]
  obtain ⟨P,hp,hi,hs,hv,hf⟩ := projection _ _ _ he
  refine ⟨P,hp,hi,hs,hv,hf.trans ?_⟩
  unfold B b
  rwa [fnorm_iff hk,sample_sq,Law.E_const,mean_energy]

end LogRank.TangentBalance
end

-- LogRank.TangentBalance.Start
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open TangentResidual

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {ν ρ : Law X} {μ : Law Y} {s : Y → V → ℝ} {t : X → V → ℝ}
  {P : Mat (V × V)} {K C : ℝ} {D L : ℕ}

omit [Fintype V] in
lemma initialRow_symmetric (W : Type) (n : ℕ) (v : V → ℝ) :
    Symmetric (initialRow W n v) := fun _ _ _ _ => rfl

omit [Fintype V] in
lemma initialRow_gram (W : Type) [Fintype W] (n : ℕ) (v : V → ℝ) :
    (initialRow W n v)ᵀ * initialRow W n v = projector v := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_sigma,transpose_apply,initialRow,of_apply]
  rw [sum_eq_single (0 : Fin (n+1))]
  · simp only [ite_true,projector,vecMulVec_apply]
    change (∑ _ : Fin 0 → W, v i * v j) = v i * v j
    rw [Fintype.sum_unique]
  · intro d _ hd
    simp [hd]
  · simp

lemma initialRow_norm (W : Type) [Fintype W] (n : ℕ) (v : V → ℝ) :
    fnorm (initialRow W n v) = vnorm v := by
  rw [fnorm,hs2_tr,initialRow_gram,projector,trace_vecMulVec]
  rfl

lemma initialRow_vanish (W : Type) [Fintype W] (n : ℕ) (v : V → ℝ)
    (hp : Pᵀ = P) (hv : P *ᵥ prodVec v v = 0) :
    square (initialRow W n v) * P = 0 := by
  have h : Pᵀ *ᵥ prodVec v v = 0 := by rw [hp,hv]
  have he : (initialRow W n v ⊗ₖ initialRow W n v) * P = 0 := by
    ext ⟨i,j⟩ k
    by_cases hi : i.1 = 0
    · by_cases hj : j.1 = 0
      · simpa only [Matrix.mul_apply,kron_entry,initialRow,of_apply,ite_eq_left hi,ite_eq_left hj,
          mulVec_apply,dotProduct,row_apply,transpose_apply,prodVec,mul_comm,
          Matrix.zero_apply,Pi.zero_apply] using congrFun h k
      simp [Matrix.mul_apply,initialRow,hj]
    simp [Matrix.mul_apply,initialRow,hi]
  rw [square,Matrix.mul_assoc,he,Matrix.mul_zero]

variable [DecidableEq V]

lemma initialRow_pairing (W : Type) [Fintype W] (n : ℕ)
    (μ : Law Y) (s : Y → V → ℝ) (ρ : Law X) (t : X → V → ℝ) :
    pairing μ s ρ (fun x => initialRow W n (t x)) =
      nuclear (sample ρ t * thetaRoot μ s) := by
  have he : (weightedStack ρ (fun x => initialRow W n (t x)))ᵀ *
      weightedStack ρ (fun x => initialRow W n (t x)) = (sample ρ t)ᵀ * sample ρ t := by
    simp only [weightedStack_gram,initialRow_gram,sample_gram,matMean,second]
  simpa only [TangentResidual.pairing,transpose_transpose] using product_eq he (thetaRoot μ s)ᵀ

theorem Initial.start (h : Initial μ s ν t P K C D L) (W : Type) [Fintype W] (n : ℕ)
    (hρ : Change ν ρ (K^(1/4:ℝ))) :
    (∀ x, Symmetric (initialRow W n (t x))) ∧
    (∀ x, fnorm (initialRow W n (t x)) ≤ 2) ∧
    (∀ x, square (initialRow W n (t x)) * P = 0) ∧
    1/2 ≤ pairing μ s ρ (fun x => initialRow W n (t x)) :=
  ⟨fun _ => initialRow_symmetric _ _ _,fun x => (initialRow_norm _ _ _).trans_le (h.t_bound x),
    fun x => initialRow_vanish _ _ _ h.symm (h.vanish x),
    (h.lower ρ hρ).trans_eq (initialRow_pairing _ _ μ s ρ t).symm⟩

end LogRank.TangentBalance
end

-- LogRank.TangentBalance.Reduction
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] [DecidableEq V]
  {p : Law Y} {ν : Law X} {s : Y → V → ℝ} {t : X → V → ℝ}
  {K C L : ℝ} {D G N J : ℕ} {Θ : Mat V} {M : Matrix Y X ℝ}

theorem prepare (hg : Regularization G) (hc : ScaleCuts.Relative C J) (hC : 1 ≤ C)
    (hk : 2 ≤ K) (hd : 2 ≤ D) (hK : 4096 ≤ log K)
    (hG : (2+(D:ℝ))^(3*G) ≤ log K) (hv : (Fintype.card V : ℝ) ≤ K^D)
    (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M p ν L s t)
    (hL : 1 ≤ L) (hl : K^(1/4:ℝ) < 64 * L^2)
    (hΘ : Θ.PosSemidef) (hT : Θ.trace = 1)
    (hs : Matched p s Θ (K^(1/4:ℝ))) (ht : Matched ν t Θ (K^(1/4:ℝ))) :
    ∃ (μ : Law Y) (P : Mat (V × V)),
      Initial μ (restrict p s) ν (restrict ν t) P K (32*C) D (3*J) := by
  obtain ⟨μ,hμ,hreg⟩ := regularize hg hk hd hG hv p (restrict_bound hs)
  have hb := quarter_large hk hK
  have h₀ : 0 < K^(1/4:ℝ) := by linarith
  have hν : Change ν ν (K^(1/4:ℝ)) :=
    fun x => le_mul_of_one_le_left (ν.nn x) (one_le_exp_iff.mpr h₀.le)
  have hr := (restrict_represents h).ac hμ.ac hν.ac
  have ha := restrict_match hs
  have hb' := restrict_match ht
  have hz (x) (hx : ν x = 0) : restrict ν t x = 0 := by simp [restrict,hx]
  have he := moment_small hm hr hL h₀ hl (restrict_bound hs) (closeness ha hb' hμ hν)
  obtain ⟨P,hp,hi,hs',hv',he'⟩ := square_projection hm hr hL hz (by positivity)
    (he.trans (eighth_large hk hK))
  exact ⟨μ,P,hv,restrict_bound hs,restrict_bound ht,trace_bound μ (restrict_bound hs),
    fun _ => comparison hc hC hk hd hv (restrict_bound hs) hreg,
    hp,hi,hs',hv',mass_bound μ (restrict_bound hs),he',
    fun _ => first_lower hΘ hT ha hb' hb hμ⟩

theorem reduction (hg : Regularization G) (hc : ScaleCuts.Relative C J) (hC : 1 ≤ C)
    (hx : Exclude (32*C) (3*J) N) : Rectangles (N+3*G+6) := by
  intro Y X _ _ M K R D hk hd hK hr hm hM p₀ ν₀
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have he : 1 ≤ 2+(D:ℝ) := by linarith
  have hN := (pow_le_pow_right₀ he (show N ≤ N+3*G+6 by omega)).trans hK
  have hG := (pow_le_pow_right₀ he (show 3*G ≤ N+3*G+6 by omega)).trans hK
  obtain ⟨h₁,h₂⟩ := size_budget hd (by omega) hK
  have hb := quarter_large hk h₁
  have hb' : (K^(1/4:ℝ))^4 ≤ K := by
    rw [← rpow_mul_natCast (by linarith : 0 ≤ K)]
    norm_num
  rcases dichotomy hm hM p₀ ν₀ (by linarith) hb' (union_budget hk h₂ hr)
    with h|⟨p,ν,V,_,s,t,Θ,L,hv,hL,hl,hΘ,hT,h,hs,ht⟩
  · exact h
  have hh := (Nat.cast_le.mpr hv).trans (hM.trans hr)
  obtain ⟨μ,P,hp⟩ := prepare hg hc hC hk hd h₁ hG hh hm h hL hl hΘ hT hs ht
  exact (hx hk hd hN hp).elim

end LogRank.TangentBalance
end

-- LogRank.ScaleCuts.Multi
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra
open ScaleModel (Op)

variable {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {u : X → ∀ i, U i → ℝ} {A : Mat (∀ i, U i)}
  {C D K a M ε δ : ℝ} {L : ℕ}

lemma multi_budget {L' q : ℕ} (hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 < a) (ha' : a ≤ 1)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hl : 2 * (liftDegree C * L) ≤ L')
    (hL : (2+D+q+1/a+log (2/ε))^L' ≤ log K) :
    (2+D+1/a+log (2*4/(ε/loss q (multiplier C D a))))^L ≤ log K := by
  let B := 2+D+q+1/a+log (2/ε)
  have h₁ : 1 ≤ 1/a := (one_le_div ha).mpr ha'
  have h₂ : 0 ≤ log (2/ε) := log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  have hq := Nat.cast_nonneg (α := ℝ) q
  have hb : 4 ≤ B := by unfold B; linarith
  have hh : (4*B)^(liftDegree C * L) ≤ log K := by
    apply le_trans _ hL
    calc
      _ ≤ (B^2)^(liftDegree C * L) :=
        pow_le_pow_left₀ (by linarith) (by nlinarith) _
      _ ≤ B^L' := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) hl
  apply raise_precision hC hD ha (by linarith : 4 ≤ 4*B) (by unfold B; linarith)
    (by unfold B; linarith) (by unfold B; linarith) (le_refl 4) hε hε' _ le_rfl hh
  rw [show (2:ℝ)*4/ε = 4*(2/ε) by ring,log_mul (by norm_num) (by positivity)]
  unfold B
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem multi_of_relative (h : Relative C L) (hC : 0 ≤ C)
    {C' : ℝ} {L' : ℕ} (hc : C ≤ C') (hl : 2 * (liftDegree C * L) ≤ L') :
    Multi C' L' := by
  intro X I _ _ U _ K D a ε hk hd ha ha' hε hε' hL hU μ u hu hs
  let q := Fintype.card I
  let M := multiplier C D a
  let δ := ε/loss q M
  have hm : 1 ≤ M := multiplier_ge hC hd ha
  have hf := loss_ge q hm
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδ' : δ ≤ 1 := (div_le_one (by linarith : 0 < loss q M)).mpr (hε'.trans hf)
  have hL' := multi_budget hC hd ha ha' hε hε' hl hL
  have hp := independent_psd μ u
  refine order_of_trace (second_psd _ _) hp (by unfold multiplier; positivity) ?_
  intro A hA
  cases isEmpty_or_nonempty (∀ i, U i) with
  | inl h₀ =>
    simp only [trace,sum_of_isEmpty,mul_zero,zero_add]
    positivity
  | inr hz =>
    obtain ⟨z⟩ := hz
    have hh := iterate h hC hk hd hδ hδ' ha ha' hL' hU z hA univ hu
      (fun i _ => hs i) (by simp)
    rw [card_univ,energy,mul_add] at hh
    apply hh.trans
    apply add_le_add
    · refine mul_le_mul_of_nonneg_right ?_ (psd_pair (gram_psd A) hp)
      rw [← pow_mul]
      apply le_trans _ (le_mul_of_one_le_left (by unfold multiplier; positivity)
        (by norm_num : (1:ℝ) ≤ 2))
      exact pow_le_pow_left₀ (by unfold multiplier; positivity) (multiplier_mono hc hd ha) _
    exact (loss_sq q hm ε).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Consequences
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra
open ScaleModel (Op)

variable {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {u : X → ∀ i, U i → ℝ} {A : Mat (∀ i, U i)}
  {C D K a M ε δ : ℝ} {L : ℕ}

def Pencils (C : ℝ) (L : ℕ) : Prop :=
  Cover C L ∧ Operator C L ∧ Relative C L ∧ Multi C L

theorem pencils (h : LinearTransfer C L) (hc : 0 ≤ C) :
    ∃ (c : ℝ) (l : ℕ), 1 ≤ c ∧ 1 ≤ l ∧
      ∀ {c' : ℝ} {l' : ℕ}, c ≤ c' → l ≤ l' → Pencils c' l' := by
  let D := C+16
  let E := 4*D
  let i := L+16
  let j := 2*i+16
  let k := liftDegree E * j + 16
  let l := 2 * (liftDegree E * k) + k + j + i
  have hd : 1 ≤ D := by unfold D; linarith
  have he : 0 ≤ E := by unfold E; linarith
  have h₁ : Cover D i := cover h hc le_rfl (by unfold i; omega) (by unfold i; omega)
  have h₂ : Operator E j := operator_of_cover h₁ le_rfl (by unfold j; omega) (by unfold j; omega)
  have h₃ : Relative E k := relative_of_operator h₂ he le_rfl (by unfold k; omega)
    (by unfold k; omega)
  have h₄ : 16 ≤ i := by unfold i; omega
  refine ⟨E,l,by unfold E; linarith,by unfold l; omega,?_⟩
  intro c' l' hc' hl'
  have h₅ : 2 * (liftDegree E * k) ≤ l' ∧ k ≤ l' ∧ j ≤ l' ∧ i ≤ l' := by
    unfold l at hl'
    omega
  obtain ⟨ha,hb,hd',hi⟩ := h₅
  exact ⟨cover h hc (by unfold E D at hc'; linarith)
      (le_trans (by unfold i; omega) hi) (h₄.trans hi),
    operator_of_cover h₁ hc' (by unfold j at hd'; omega) (h₄.trans hi),
    relative_of_operator h₂ he hc' (by unfold k at hb; omega) (h₄.trans hi),
    multi_of_relative h₃ he hc' ha⟩

end LogRank.ScaleCuts
end

-- LogRank.ScaleTransfer.Penalties
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H X : Type} [Fintype H] [DecidableEq H]

def penalty (N : Gauge H) : Mat H := 1 + ∑ j, (N.B j)ᵀ * N.B j

omit [Fintype H] in
lemma penalty_psd (N : Gauge H) : (penalty N).PosSemidef :=
  PosSemidef.one.add (posSemidef_sum _ fun _ _ => gram_psd _)

def penaltyRoot (N : Gauge H) := root (penalty_psd N)

lemma penalty_gram (N : Gauge H) : (penaltyRoot N)ᵀ * penaltyRoot N = penalty N :=
  root_gram _

lemma penalty_quad (N : Gauge H) (x : H → ℝ) :
    quad (penalty N) x = vnorm x^2 + ∑ j, vnorm (N.B j *ᵥ x)^2 := by
  have he : ∀ A B : Mat H, quad (A+B) x = quad A x + quad B x := by
    intro A B
    rw [quad,add_mulVec,dotProduct_add]
    rfl
  simp only [penalty,he,quad_sum,quad_one,quad_gram,vnorm_sq]

lemma penalty_real (N : Gauge H) (x : H → ℝ) :
    vnorm (penaltyRoot N *ᵥ x)^2 = vnorm x^2 + ∑ j, vnorm (N.B j *ᵥ x)^2 := by
  rw [vnorm_sq,← quad_gram,penalty_gram,penalty_quad]

lemma penalty_complex (N : Gauge H) (x : H → ℂ) :
    cnorm (opC (penaltyRoot N) x)^2 = cnorm x^2 + ∑ j, cnorm (opC (N.B j) x)^2 := by
  simp only [cnorm_parts,opC,mul_re,mul_im,penalty_real,sum_add_distrib]
  ring

lemma penalty_dom (N : Gauge H) : Dom 1 ((penaltyRoot N)ᵀ * penaltyRoot N) := by
  rw [penalty_gram]
  intro x
  rw [penalty_quad,quad_one,← vnorm_sq]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

lemma penalty_dom_test (N : Gauge H) (j : N.J) :
    Dom ((N.B j)ᵀ * N.B j) ((penaltyRoot N)ᵀ * penaltyRoot N) := by
  rw [penalty_gram]
  intro x
  rw [penalty_quad,quad_gram,← vnorm_sq]
  exact (single_le_sum (f := fun i => vnorm (N.B i *ᵥ x)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans (le_add_of_nonneg_left (sq_nonneg _))

lemma Reads.identity_of_dom (v : X → H → ℂ) {A : Mat H} (h : Dom 1 (Aᵀ * A)) :
    Reads (fun x => opC A (v x)) v 1 1 := by
  have hh : Dom ((1 : Mat H)ᵀ * 1) (Aᵀ * A) := by rwa [transpose_one,Matrix.mul_one]
  simpa only [opC_one] using Reads.of_dom v hh

lemma dom_c {A : Mat H} (h : Dom 1 (Aᵀ * A)) (x : H → ℂ) :
    cnorm x ≤ cnorm (opC A x) := by
  apply le_of_sq_le_sq _ (cnorm_nn _)
  have he : ∀ v, vnorm v ^ 2 ≤ vnorm (A *ᵥ v)^2 := by
    intro v
    rw [vnorm_sq,vnorm_sq,← quad_one,← quad_gram]
    exact h _
  rw [cnorm_parts,cnorm_parts,opC,mul_re,mul_im]
  exact add_le_add (he _) (he _)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.BlockRoot
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H : Type} [Fintype H] {b : ℕ}

def nextTests (L : Gauge (Fin b → H)) {n : ℕ} (B : Mat (Fin n → H)) :
    Gauge (Fin (b+n) → H) where
  J := L.J
  E j := L.E j × (Fin n → H)
  B j := ((2:ℝ)^b)⁻¹ • ((L.B j ⊗ₖ B) * splitM H b n)

lemma next_apply (L : Gauge (Fin b → H)) {n : ℕ} (B : Mat (Fin n → H))
    (j : L.J) (v : H → ℂ) :
    opC ((nextTests L B).B j) (pw (b+n) v) =
      ((((2:ℝ)^b)⁻¹:ℝ):ℂ) • pair (opC (L.B j) (pw b v)) (opC B (pw n v)) := by
  change opC (((2:ℝ)^b)⁻¹ • ((L.B j ⊗ₖ B) * splitM H b n)) (pw (b+n) v) = _
  rw [opC_scale,opC_mul,opC_split,opC_kron]

def nextRoot (L : Gauge (Fin b → H)) {n : ℕ} (B : Mat (Fin n → H))
    (k : ℕ) (e : b+n = k) : Mat (Fin k → H) :=
  e ▸ penaltyRoot (nextTests L B)

def blockRoot (L : Gauge (Fin b → H)) (k : ℕ) : Mat (Fin k → H) :=
  if h : 0 < b ∧ b ≤ k then
    nextRoot L (blockRoot L (k-b)) k (Nat.add_sub_of_le h.2)
  else 1
termination_by k
decreasing_by omega

lemma block_step (L : Gauge (Fin b → H)) (hb : 0 < b) (n : ℕ) :
    blockRoot L (b+n) = penaltyRoot (nextTests L (blockRoot L n)) := by
  have he : ∀ m (e : b+m = b+n), nextRoot L (blockRoot L m) (b+n) e =
      penaltyRoot (nextTests L (blockRoot L n)) := by
    intro m e
    have hmn : m = n := by omega
    subst m
    rfl
  rw [blockRoot,dite_eq_left ⟨hb,Nat.le_add_right _ _⟩]
  exact he _ _

lemma block_dom (L : Gauge (Fin b → H)) (k : ℕ) :
    Dom 1 ((blockRoot L k)ᵀ * blockRoot L k) := by
  by_cases h : 0 < b ∧ b ≤ k
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h.2
    rw [block_step L h.1]
    exact penalty_dom _
  rw [blockRoot,dite_eq_right h,transpose_one,one_mul]
  exact fun _ => le_rfl

def filtered (L : Gauge (Fin b → H)) (k : ℕ) (v : H → ℂ) :=
  opC (blockRoot L k) (pw k v)

lemma block_free (L : Gauge (Fin b → H)) (k : ℕ) : Reads (filtered L k) (pw k) 1 1 :=
  Reads.identity_of_dom _ (block_dom L k)

lemma block_energy (L : Gauge (Fin b → H)) (hb : 0 < b) (n : ℕ) (v : H → ℂ) :
    cnorm (filtered L (b+n) v)^2 = (cnorm v ^ (b+n)) ^ 2 +
      ∑ j : L.J, ((2^b:ℝ)⁻¹ * (cnorm (opC (L.B j) (pw b v)) * cnorm (filtered L n v)))^2 := by
  rw [filtered,block_step L hb,penalty_complex,cnorm_pw]
  congr 1
  change (∑ j : L.J, _) = _
  refine sum_congr rfl fun j _ => ?_
  rw [next_apply]
  change cnorm (((((2:ℝ)^b)⁻¹:ℝ):ℂ) • pair (opC (L.B j) (pw b v)) (filtered L n v))^2 = _
  rw [cnorm_real_smul,cnorm_pair,abs_of_pos (by positivity)]

lemma block_entry {s u : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hu : u^2 ≤ 1+1/256) (b : ℕ) :
    ((2^b:ℝ)⁻¹ * (s*u))^2 ≤ 2 / 4^b := by
  rw [mul_pow,inv_pow,mul_pow,pow_right_comm,inv_mul_eq_div]
  norm_num
  have he := pow_le_pow_left₀ hs hs' 2
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (sq_nonneg u) (by simpa using he)).trans (by linarith only [hu]))
    (by positivity)

theorem block_small (L : Gauge (Fin b → H)) (hb : 0 < b)
    (hcard : (Fintype.card L.J:ℝ)*512 ≤ 4^b) {v : H → ℂ} (hv : cnorm v ≤ 1)
    (hl : ∀ j, cnorm (opC (L.B j) (pw b v)) ≤ 1) (k : ℕ) :
    cnorm (filtered L k v)^2 ≤ 1 + 1/256 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hbase : (cnorm v ^ k)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (pow_nonneg (cnorm_nn _) k)
        (pow_le_one₀ (cnorm_nn _) hv) 2
    by_cases h : b ≤ k
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [block_energy L hb]
      refine add_le_add hbase ?_
      have hn := ih n (by omega)
      refine le_trans (sum_le_sum (g := fun _ => 2 / (4:ℝ)^b)
        (fun j _ => block_entry (cnorm_nn _) (hl j) hn _)) ?_
      rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [hcard]
    rw [filtered,blockRoot,dite_eq_right (show ¬(0 < b ∧ b ≤ k) from fun e => h e.2),
      opC_one,cnorm_pw]
    linarith only [hbase]

def BlockAtom (L : Gauge (Fin b → H)) (d : H → ℂ) (r : ℝ) : Prop :=
  ∃ j : L.J, ∃ u : L.E j → ℂ, cnorm u ≤ r ∧
    ∀ v : H → ℂ, opC (L.B j) (pw b v) ⬝ᵥ u = (v ⬝ᵥ d)^b

lemma read_next (L : Gauge (Fin b → H)) (hb : 0 < b) (j : L.J) (n : ℕ) :
    Reads (filtered L (b+n))
      (fun v => pair (opC (L.B j) (pw b v)) (filtered L n v)) 1 (2^b) := by
  have h := Reads.of_dom (V := L.E j × (Fin n → H)) (pw (b+n) (H := H)) (penalty_dom_test (nextTests L (blockRoot L n)) j)
  intro z
  obtain ⟨y,hy,he⟩ := h z
  rw [one_mul] at hy
  refine ⟨((2^b:ℝ):ℂ) • y,?_,?_⟩
  · rw [cnorm_real_smul,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  intro v
  rw [filtered,block_step L hb,dotProduct_smul,smul_eq_mul,he]
  simp only [Pi.one_apply,one_mul]
  change ((2^b:ℝ):ℂ) *
    (opC (((2:ℝ)^b)⁻¹ • ((L.B j ⊗ₖ blockRoot L n) * splitM H b n)) (pw (b+n) v) ⬝ᵥ z) = _
  rw [opC_scale,opC_mul,opC_split,opC_kron,smul_dotProduct,smul_eq_mul,
    Complex.ofReal_inv,mul_inv_cancel_left₀ (by positivity)]
  rfl

lemma BlockAtom.read {L : Gauge (Fin b → H)} {d : H → ℂ} {r : ℝ}
    (h : BlockAtom L d r) (hb : 0 < b) (n : ℕ) :
    Reads (filtered L (b+n)) (filtered L n) (fun v => (v ⬝ᵥ d)^b) (2^b * r) := by
  obtain ⟨j,u,hu,he⟩ := h
  have hh := (read_next L hb j n).comp (by positivity)
    (Reads.consume (fun v => opC (L.B j) (pw b v)) (filtered L n) u)
  exact (hh.mono (mul_le_mul_of_nonneg_left hu (by positivity))).congr
    fun v => by rw [Pi.one_apply,one_mul,he]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Segments
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H : Type} [Fintype H] {b m n : ℕ} {L : Gauge (Fin b → H)}
  {A : ∀ k, (H → ℂ) → (Fin k → H) → ℂ} {f g : (H → ℂ) → ℂ} {r s : ℝ}

def Segment (A : ∀ k, (H → ℂ) → (Fin k → H) → ℂ)
    (n : ℕ) (f : (H → ℂ) → ℂ) (r : ℝ) : Prop :=
  ∀ m, Reads (A (n+m)) (A m) f r

lemma Segment.empty (A : ∀ k, (H → ℂ) → (Fin k → H) → ℂ) :
    Segment A 0 1 1 := by
  intro m
  rw [zero_add]
  exact Reads.refl _

lemma Segment.mul (h : Segment A n f r) (hr : 0 ≤ r) (h' : Segment A m g s) :
    Segment A (n+m) (fun x => f x * g x) (r*s) := by
  intro k
  rw [add_assoc]
  exact (h _).comp hr (h' _)

lemma Segment.plain (u : H → ℂ) (n : ℕ) :
    Segment pw n (fun v => (v ⬝ᵥ u)^n) (cnorm u ^ n) :=
  fun m => Reads.power id n m u

def ReadGroup (L : Gauge (Fin b → H)) (n : ℕ) (f : (H → ℂ) → ℂ) (r : ℝ) : Prop :=
  ∃ i j f₁ f₂ r₁ r₂, n = i+j ∧ (∀ x, f x = f₁ x * f₂ x) ∧
    0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₁*r₂ ≤ r ∧
    Segment (filtered L) i f₁ r₁ ∧ Segment pw j f₂ r₂

namespace ReadGroup

lemma mono (h : ReadGroup L n f r) (hr : r ≤ s) : ReadGroup L n f s := by
  obtain ⟨i,j,f₁,f₂,r₁,r₂,a,c,d,e,h',q,w⟩ := h
  exact ⟨i,j,f₁,f₂,r₁,r₂,a,c,d,e,h'.trans hr,q,w⟩

lemma congr (h : ReadGroup L n f r) (he : ∀ x, f x = g x) : ReadGroup L n g r :=
  (funext he : f = g) ▸ h

lemma read (h : ReadGroup L n f r) (m : ℕ) :
    Reads (filtered L (n+m)) (pw m) f r := by
  obtain ⟨i,j,f₁,f₂,r₁,r₂,rfl,e,h₁,_,hr,ha,hb⟩ := h
  rw [add_assoc]
  exact (((ha _).comp h₁ ((block_free L _).one_comp (hb m))).mono hr).congr
    (fun v => (e v).symm)

lemma active (L : Gauge (Fin b → H)) (hr : 0 ≤ r)
    (h : Segment (filtered L) n f r) : ReadGroup L n f r :=
  ⟨n,0,f,1,r,1,(add_zero _).symm,by simp,hr,zero_le_one,by rw [mul_one],h,Segment.empty _⟩

lemma ordinary (L : Gauge (Fin b → H)) (hr : 0 ≤ r) (h : Segment pw n f r) :
    ReadGroup L n f r :=
  ⟨0,n,1,f,1,r,(zero_add _).symm,by simp,zero_le_one,hr,by rw [one_mul],Segment.empty _,h⟩

lemma empty (L : Gauge (Fin b → H)) : ReadGroup L 0 1 1 :=
  ordinary L zero_le_one (Segment.empty _)

lemma plain (L : Gauge (Fin b → H)) (u : H → ℂ) (n : ℕ) :
    ReadGroup L n (fun v => (v ⬝ᵥ u)^n) (cnorm u ^ n) :=
  ordinary L (pow_nonneg (cnorm_nn _) _) (Segment.plain _ _)

lemma mul (h : ReadGroup L n f r) (h' : ReadGroup L m g s) :
    ReadGroup L (n+m) (fun x => f x * g x) (r*s) := by
  obtain ⟨i,j,f₁,f₂,r₁,r₂,rfl,hf,ha,hb,hc,h₁,h₂⟩ := h
  obtain ⟨k,l,g₁,g₂,s₁,s₂,rfl,hg,hd,he,hh,h₃,h₄⟩ := h'
  refine ⟨i+k,j+l,_,_,_,_,by omega,?_,mul_nonneg ha hd,mul_nonneg hb he,?_,
    h₁.mul ha h₃,h₂.mul hb h₄⟩
  · exact fun v => by dsimp only; rw [hf,hg,mul_mul_mul_comm]
  rw [mul_mul_mul_comm]
  exact mul_le_mul hc hh (mul_nonneg hd he) ((mul_nonneg ha hb).trans hc)

lemma pow (h : ReadGroup L n f r) (k : ℕ) :
    ReadGroup L (k*n) (fun x => (f x)^k) (r^k) := by
  induction k with
  | zero => simpa [show (fun _ : H → ℂ => (1:ℂ)) = 1 from rfl] using empty L
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ]
    exact (ih.mul h).congr fun _ => (pow_succ _ _).symm

lemma prod {I : Type} (t : Finset I) {n : I → ℕ} {f : I → (H → ℂ) → ℂ} {r : I → ℝ}
    (h : ∀ i ∈ t, ReadGroup L (n i) (f i) (r i)) :
    ReadGroup L (∑ i ∈ t, n i) (fun x => ∏ i ∈ t, f i x) (∏ i ∈ t, r i) := by
  induction t using Finset.induction_on with
  | empty => simpa [show (fun _ : H → ℂ => (1:ℂ)) = 1 from rfl] using ReadGroup.empty L
  | @insert i t hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

end ReadGroup

lemma ReadGroup.repeat_atom {d : H → ℂ} {M a c : ℝ}
    (h : BlockAtom L d c) (hb : 0 < b) (hM : 1 ≤ M) (hd : cnorm d ≤ M)
    (ha : 1 ≤ a) (hc : 2^b*c ≤ a^b) (n : ℕ) :
    ReadGroup L n (fun v => (v ⬝ᵥ d)^n) (M^b * a^n) := by
  have hA : 0 ≤ a := zero_le_one.trans ha
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hseg : Segment (filtered L) b (fun v => (v ⬝ᵥ d)^b) (a^b) :=
    fun m => (h.read hb m).mono hc
  have hgroup := ReadGroup.active L (pow_nonneg hA b) hseg
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : b ≤ n
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
      have hi := ih t (by omega)
      have hh := hgroup.mul hi
      rw [pow_add,mul_left_comm (M^b)]
      exact hh.congr fun v => (pow_add _ _ _).symm
    exact (ReadGroup.plain L d n).mono (((pow_le_pow_left₀ (cnorm_nn _) hd n).trans
      (pow_le_pow_right₀ hM (by omega))).trans (le_mul_of_one_le_right
        (pow_nonneg hm _) (one_le_pow₀ ha)))

lemma group_cost {I : Type} [Fintype I] {r : I → ℕ} {M a : ℝ}
    {f : I → (H → ℂ) → ℂ} (h : ∀ i, ReadGroup L (r i) (f i) (M^b * a^(r i))) :
    ReadGroup L (∑ i, r i) (fun x => ∏ i, f i x)
      (M^(b * Fintype.card I) * a^(∑ i, r i)) := by
  have hh := ReadGroup.prod univ (fun i _ => h i)
  rwa [prod_mul_distrib,prod_const,card_univ,← pow_mul,prod_pow_eq_pow_sum] at hh

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.GaugeRun
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H X : Type} [Fintype H] [Fintype X] {k b L t : ℕ} {M ε : ℝ}

def observations (N : Gauge H) (b : ℕ) : Gauge (Fin b → H) where
  J := N.J
  E j := Fin b → N.E j
  B j := powM b (N.B j)

lemma repeated_atom (N : Gauge H) (b : ℕ) {d : H → ℂ} (hd : d ∈ atoms N) :
    BlockAtom (observations N b) d 1 := by
  obtain ⟨j,u,hu,rfl⟩ := Set.mem_iUnion.mp hd
  refine ⟨j,pw b u,?_,?_⟩
  · change cnorm (pw b u) ≤ 1
    rw [cnorm_pw]
    exact pow_le_one₀ (cnorm_nn _) hu
  intro v
  change opC (powM b (N.B j)) (pw b v) ⬝ᵥ pw b u = _
  rw [opC_powM,dot_pw,dot_adj]
  rfl

omit [Fintype X] in
lemma filtered_moment (N : Gauge H) (v : X → H → ℂ)
    (hb : 0 < b) (hM : 2 ≤ M) (hN : ∀ j, Bound (N.B j) (M-1)) (L k : ℕ) :
    Moment (fun x => filtered (observations N b) k (v x)) v 1 (atoms N) L k
      (M^(b*L)) := by
  intro d hd m hm r hr
  have hh : ∀ i, ReadGroup (observations N b) (r i) (fun u => (u ⬝ᵥ d i)^(r i))
      (M^b * 2^(r i)) := by
    intro i
    apply ReadGroup.repeat_atom (repeated_atom N b (hd i)) hb (by linarith only [hM]) _
      (by norm_num) (by rw [mul_one])
    exact (atom_bound hN (by linarith only [hM]) _ (hd i)).trans (by linarith)
  have hgr := group_cost hh
  rw [Fintype.card_fin,hr] at hgr
  have hread := hgr.read (k-m)
  rw [Nat.add_sub_of_le hm] at hread
  simpa only [Pi.one_apply,one_mul] using hread.pre v

lemma filtered_small (N : Gauge H) (hb : 0 < b)
    (hcard : (Fintype.card N.J:ℝ)*512 ≤ 4^b)
    {u : H → ℂ} (hu : N.admC u) (k : ℕ) :
    cnorm (filtered (observations N b) k u)^2 ≤ 1 + 1/256 := by
  refine block_small (observations N b) hb hcard hu.1 ?_ k
  simp only [observations]
  have h : ∀ j : N.J, cnorm (opC (powM b (N.B j)) (pw b u)) ≤ 1 := by
    intro j
    rw [opC_powM,cnorm_pw]
    exact pow_le_one₀ (cnorm_nn _) (hu.2 j)
  exact h

lemma opC_block_le (T : Gauge (Fin b → H)) (k : ℕ) (u : (Fin k → H) → ℂ) :
    cnorm u ≤ cnorm (opC (blockRoot T k) u) := dom_c (block_dom _ _) _

structure GaugeSize (q h : ℕ) (M : ℝ) (b k : ℕ) : Prop where
  radius : 2 ≤ M
  step : 0 < b
  cards : (h:ℝ)*512 ≤ 4^b
  fit : ∃ (L t : ℕ) (ε : ℝ),
    M^(t+2) ≤ 2^k ∧ 0 < ε ∧ 64*M^2*(q+1:ℝ)*ε ≤ 1 ∧
    64*(1+M)^2 ≤ ε^2 * (t+1:ℝ) ∧ 0 < (L:ℝ) ∧ 128*M^2 ≤ L ∧
    M^(b*L)*3^k ≤ 4^k

variable {J : Type} [Fintype J] {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {z : (∀ j, W j) → ℂ}

theorem filtered_power (h : GaugeSize (Fintype.card J) (Fintype.card N.J) M b k)
    (hN : ∀ j, Bound (N.B j) (M-1)) (hb : ∃ w, N.admC (product w))
    (hz : cnorm z ≤ M-1) (htest : Tests N z (1/64))
    {u : X → ∀ j, W j → ℂ} {c : X → ℂ}
    (hn : cnorm (opC (blockRoot (observations N b) k) (copies (fun i => product (u i)) c k)) ≤ 1) :
    ‖copies (fun i => product (u i)) c k ⬝ᵥ pw k z‖ ≤ 16^k := by
  obtain ⟨L,t,ε,ht,he,hs,hε,hL,hML,hfit⟩ := h.fit
  refine gauge_power h.radius ht he hs hε hL hML hN hb hz htest ?_ ?_
  · exact (opC_block_le _ _ _).trans hn
  rw [copies,opC_mix] at hn
  have hM : 0 ≤ M := by linarith only [h.radius]
  have hm := filtered_moment N (fun i => product (u i)) h.step h.radius hN L k
  simpa only [Pi.one_apply,mul_one] using hm.raw hL (pow_nonneg hM _) hfit hn

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Adapted
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H : Type} [Fintype H] {B P : Mat H} {S : Submodule ℝ (H → ℝ)}

lemma columns_span (S : Submodule ℝ (H → ℝ)) :
    ∃ (I : Type) (_ : Fintype I) (T : Matrix H I ℝ), LinearMap.range T.mulVecLin = S := by
  obtain ⟨t,ht⟩ := IsNoetherian.noetherian S
  let T : Matrix H t ℝ := Matrix.of fun i v => v.val i
  have he : Set.range T.col = (t : Set (H → ℝ)) := by
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    intro hv
    exact ⟨⟨v,hv⟩,rfl⟩
  exact ⟨t,inferInstance,T,by rw [range_mulVecLin,he,ht]⟩

structure Adapted (B : Mat H) (S : Submodule ℝ (H → ℝ)) (P : Mat H) : Prop where
  small : Small P
  cap : Small (B * P)
  range : ∀ u, P *ᵥ u ∈ S
  fix : ∀ u ∈ S, P *ᵥ (B *ᵥ u) = u

lemma adapted_exists [DecidableEq H] (S : Submodule ℝ (H → ℝ)) (hB : Dom 1 (Bᵀ * B)) :
    ∃ P, Adapted B S P := by
  obtain ⟨I,_,T,hT⟩ := columns_span S
  let P := T * back (B*T)
  have hBP : B * P = (B*T) * back (B*T) := (Matrix.mul_assoc _ _ _).symm
  have hcap : Small (B*P) := by rw [hBP]; exact range_small _
  refine ⟨P,?_,hcap,?_,?_⟩
  · intro v
    have h := hB (P *ᵥ v)
    rw [quad_one,quad_gram,mulVec_mulVec] at h
    exact h.trans (hcap _)
  · intro v
    rw [← hT]
    exact ⟨back (B*T) *ᵥ v,by rw [mulVecLin_apply,mulVec_mulVec]⟩
  intro u hu
  rw [← hT] at hu
  obtain ⟨w,rfl⟩ := hu
  rw [mulVecLin_apply]
  have h := hB (P *ᵥ (B *ᵥ (T *ᵥ w)) - T *ᵥ w)
  rw [quad_one,quad_gram,mulVec_sub,mulVec_mulVec _ B P,hBP,mulVec_mulVec _ B T,
    mulVec_mulVec _ (B*T*back (B*T)),back_right,sub_self,zero_dotProduct] at h
  rw [mulVec_mulVec _ B T]
  exact sub_eq_zero.mp (dot_eq_zero.mp (le_antisymm h (dot_nn _)))

lemma Adapted.fix_complex (h : Adapted B S P) {v : H → ℂ}
    (hr : (fun i => (v i).re) ∈ S) (hi : (fun i => (v i).im) ∈ S) :
    opC P (opC B v) = v := by
  have hre : (fun i => (opC P (opC B v) i).re) = (fun i => (v i).re) := by
    rw [opC,opC,mul_re,mul_re,h.fix _ hr]
  have him : (fun i => (opC P (opC B v) i).im) = (fun i => (v i).im) := by
    rw [opC,opC,mul_im,mul_im,h.fix _ hi]
  exact funext fun i => Complex.ext (congrFun hre i) (congrFun him i)

def realSection (Q : Submodule ℂ (H → ℂ)) : Submodule ℝ (H → ℝ) := by
  refine { carrier := {v | lift v ∈ Q}, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · intro u v hu hv
    change lift (u+v) ∈ Q
    rw [show lift (u+v) = lift u + lift v by funext i; simp [lift]]
    exact Q.add_mem hu hv
  · change lift (0 : H → ℝ) ∈ Q
    rw [show lift (0 : H → ℝ) = 0 by funext i; simp [lift]]
    exact Q.zero_mem
  · intro a u hu
    change lift (a • u) ∈ Q
    rw [show lift (a • u) = (a:ℂ) • lift u by funext i; simp [lift]]
    exact Q.smul_mem _ hu

omit [Fintype H] in
lemma realSection.parts {Q : Submodule ℂ (H → ℂ)} {v : H → ℂ}
    (hv : v ∈ Q) (hs : star v ∈ Q) :
    (fun i => (v i).re) ∈ realSection Q ∧ (fun i => (v i).im) ∈ realSection Q := by
  constructor
  · have he : lift (fun i => (v i).re) = (1/2:ℂ) • (v + star v) := by
      funext i
      simp only [lift,Pi.smul_apply,Pi.add_apply,Pi.star_apply,smul_eq_mul,
        Complex.star_def,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
      ring
    change lift _ ∈ Q
    rw [he]
    exact Q.smul_mem _ (Q.add_mem hv hs)
  have he : lift (fun i => (v i).im) = (-Complex.I/2) • (v - star v) := by
    funext i
    simp only [lift,Pi.smul_apply,Pi.sub_apply,Pi.star_apply,smul_eq_mul,
      Complex.star_def,Complex.sub_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [show -Complex.I / 2 * (2 * ((v i).im:ℂ) * Complex.I) =
        -Complex.I^2 * ((v i).im:ℂ) by ring,Complex.I_sq]
    ring
  change lift _ ∈ Q
  rw [he]
  exact Q.smul_mem _ (Q.sub_mem hv hs)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.ProductFilter
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H : Type} [Fintype H] {J : Type} [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {k b : ℕ} {M : ℝ}

lemma real_dual_bound {v : H → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ u, vnorm u ≤ 1 → |u ⬝ᵥ v| ≤ r) : vnorm v ≤ r := by
  rcases (vnorm_nn v).eq_or_lt with hz|hp
  · exact hz ▸ hr
  have hu := h ((vnorm v)⁻¹ • v) (by
    rw [vnorm_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])
  rwa [smul_dotProduct,smul_eq_mul,← vnorm_sq,sq,inv_mul_cancel_left₀ hp.ne',
    abs_of_pos hp] at hu

def productSpan (W : J → Type) (k : ℕ) :
    Submodule ℂ ((Fin k → ∀ i, W i) → ℂ) :=
  Submodule.span ℂ (Set.range fun u : ∀ i, W i → ℂ => pw k (product u))

omit [∀ j, Fintype (W j)] in
lemma mem_productSpan (w : ∀ i, W i → ℂ) (k : ℕ) :
    pw k (product w) ∈ productSpan W k := Submodule.subset_span ⟨w,rfl⟩

omit [∀ j, Fintype (W j)] in
lemma mem_star_productSpan (w : ∀ i, W i → ℂ) (k : ℕ) :
    star (pw k (product w)) ∈ productSpan W k := by
  have hs : star (product w) = product (fun i => star (w i)) := by
    funext a
    simp only [product,Pi.star_apply,Complex.star_def,map_prod]
  rw [star_pw,hs]
  exact mem_productSpan _ _

lemma productSpan_copies {x : (Fin k → ∀ i, W i) → ℂ} (hx : x ∈ productSpan W k) :
    ∃ (I : Type) (_ : Fintype I) (u : I → ∀ i, W i → ℂ) (c : I → ℂ),
      x = copies (fun i => product (u i)) c k := by
  let s := Set.range fun u : ∀ i, W i → ℂ => pw k (product u)
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ) s).mp
    (IsNoetherian.noetherian _)
  have htu : ∀ a : t, ∃ u : ∀ i, W i → ℂ, pw k (product u) = a.val :=
    fun a => ht a.property
  choose u hu using htu
  change x ∈ Submodule.span ℂ s at hx
  rw [he] at hx
  obtain ⟨c,_,hc⟩ := Submodule.mem_span_finset.mp hx
  refine ⟨t,inferInstance,u,fun a => c a.val,?_⟩
  simp only [copies,mix,hu]
  exact hc.symm.trans (sum_subtype t (p := fun a => a ∈ t) (fun _ => Iff.rfl) _)

variable {N : Gauge (∀ i, W i)}

structure ProductFilter (N : Gauge (∀ i, W i)) (M : ℝ) (k : ℕ)
    (V : Mat (Fin k → ∀ i, W i)) : Prop where
  small : Small V
  source : ∀ w, N.admC (product w) → ∃ u, cnorm u ≤ 2 ∧ opC Vᵀ u = pw k (product w)
  test : ∀ z : (∀ i, W i) → ℝ, vnorm z ≤ M-1 → Tests N (lift z) (1/64) →
    vnorm (V *ᵥ powR k z) ≤ 16^k

lemma adapted_block (T : Gauge (Fin b → H)) (k : ℕ)
    (S : Submodule ℝ ((Fin k → H) → ℝ)) :
    ∃ P, Adapted (blockRoot T k) S P :=
  adapted_exists S (block_dom T k)

theorem product_filter (h : GaugeSize (Fintype.card J) (Fintype.card N.J) M b k)
    (hN : ∀ j, Bound (N.B j) (M-1)) :
    ∃ V, ProductFilter N M k V := by
  by_cases hb : ∃ w, N.admC (product w)
  · let Q := productSpan W k
    let B := blockRoot (observations N b) k
    obtain ⟨P,hp⟩ := adapted_block (observations N b) k (realSection Q)
    refine ⟨Pᵀ,hp.small.transpose,?_,?_⟩
    · intro w hw
      have hh := realSection.parts (mem_productSpan w k) (mem_star_productSpan w k)
      refine ⟨opC B (pw k (product w)),?_,?_⟩
      · exact le_of_sq_le_sq ((filtered_small N h.step h.cards hw k).trans (by norm_num))
          (by norm_num)
      rw [transpose_transpose]
      exact hp.fix_complex hh.1 hh.2
    intro z hz ht
    apply real_dual_bound (by positivity)
    intro u hu
    rw [mv_dot,transpose_transpose,← Real.norm_eq_abs,← Complex.norm_real,
      ← dot_lift,lift_pow]
    obtain ⟨I,_,w,c,he⟩ := productSpan_copies (W := W) (k := k)
      (x := lift (P *ᵥ u)) (hp.range u)
    rw [he]
    refine filtered_power h hN hb (by rwa [cnorm_lift]) ht ?_
    rw [← he,opC_lift,cnorm_lift,mulVec_mulVec]
    exact (show vnorm ((B*P) *ᵥ u) ≤ vnorm u from sqrt_le_sqrt (hp.cap u)).trans hu
  refine ⟨0,?_,fun w hw => False.elim (hb ⟨w,hw⟩),?_⟩
  · intro v
    rw [zero_mulVec,zero_dotProduct]
    exact dot_nn _
  intro z _ _
  rw [zero_mulVec,vnorm,zero_dotProduct,sqrt_zero]
  positivity

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.PolarPair
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G X : Type} [Fintype H] [Fintype G] [Fintype X]
  {D : Set (H → ℂ)} {E : Set (G → ℂ)} {L k : ℕ}
  {v : X → H → ℂ} {c : X → ℂ} {M : ℝ}

lemma Raw.closed (h : Raw D L k v c) : Raw (closure D) L k v c := by
  intro j hj y hy
  obtain ⟨a,ha,hu⟩ := hy
  let u := y-avg a
  let T := Set.univ.pi fun _ : Fin L => D
  let S := {b : Fin L → H → ℂ | level v c k j (avg b + u) ≤ 4^k}
  have hT : T ⊆ S := by
    intro b hb
    exact h j hj _ ⟨b,Set.mem_univ_pi.mp hb,by rwa [add_sub_cancel_left]⟩
  have hS : IsClosed S := by
    apply isClosed_le _ continuous_const
    apply continuous_cnorm.comp
    exact (continuous_partial _ _ _ _).comp (by unfold avg; fun_prop)
  have ha' : a ∈ closure T := by
    rw [show T = _ from rfl,closure_pi_set]
    exact Set.mem_univ_pi.mpr ha
  have hh : level v c k j (avg a + u) ≤ 4^k := closure_minimal hT hS ha'
  unfold u at hh
  rwa [add_sub_cancel] at hh

lemma closure_bound (h : ∀ d ∈ D, cnorm d ≤ M) :
    ∀ d ∈ closure D, cnorm d ≤ M := by
  have hs : D ⊆ {d | cnorm d ≤ M} := fun _ => h _
  exact fun _ h => closure_minimal hs (isClosed_le continuous_cnorm continuous_const) h

def UnitTests (D : Set (H → ℂ)) (x : H → ℂ) : Prop :=
  ∀ d ∈ D, ‖x ⬝ᵥ d‖ ≤ 1

def HasPhases (D : Set (H → ℂ)) : Prop :=
  ∀ d ∈ D, ∀ a : ℂ, ‖a‖ = 1 → a • d ∈ D

def pairSet (D : Set (H → ℂ)) (E : Set (G → ℂ)) : Set (H × G → ℂ) :=
  {u | ∃ d ∈ D, ∃ e ∈ E, pair d e = u}

omit [Fintype H] [Fintype G] in
lemma pairSet_phases (hD : HasPhases D) : HasPhases (pairSet D E) := by
  rintro _ ⟨d,hd,e,he,rfl⟩ a ha
  refine ⟨a • d,hD _ hd _ ha,e,he,?_⟩
  funext p
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_assoc]

lemma phase_bound (hD : HasPhases D) {x : H → ℂ} (h : ∀ d ∈ D, (x ⬝ᵥ d).re ≤ M) :
    ∀ d ∈ D, ‖x ⬝ᵥ d‖ ≤ M := by
  intro d hd
  obtain ⟨a,ha,he⟩ := scale_phase (x ⬝ᵥ d)
  have hh := h _ (hD _ hd a ha)
  rwa [dotProduct_smul,smul_eq_mul,he,Complex.ofReal_re] at hh

lemma UnitTests.norm {x : H → ℂ} (h : UnitTests D x)
    (hD : ∀ d, cnorm d ≤ 1 → d ∈ D) : cnorm x ≤ 1 :=
  cnorm_dual_bound fun _ hd => h _ (hD _ hd)

theorem distribute_tests {x : H → ℂ} {y : G → ℂ}
    (hD : ∀ d, cnorm d ≤ 1 → d ∈ D) (hM : ∀ d ∈ D, cnorm d ≤ M)
    (h : ∀ d ∈ D, ∀ e ∈ E, ‖x ⬝ᵥ d‖ * ‖y ⬝ᵥ e‖ ≤ 3) :
    ∃ x' y', UnitTests D x' ∧ UnitTests E y' ∧ pair x y = (3:ℂ) • pair x' y' := by
  by_cases hx : cnorm x = 0
  · refine ⟨0,0,fun _ _ => by simp,fun _ _ => by simp,?_⟩
    rw [cnorm_eq_zero.mp hx]
    funext p
    simp [pair]
  let S := (fun d => ‖x ⬝ᵥ d‖) '' D
  let r := sSup S
  have hs : BddAbove S := by
    refine ⟨cnorm x * M,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    exact (cs _ _).trans (mul_le_mul_of_nonneg_left (hM d hd) (cnorm_nn _))
  have hdx : cnorm x ∈ S := by
    refine ⟨unitDual x,hD _ (dual_le _),?_⟩
    dsimp only
    rw [dual_pair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cnorm_nn _)]
  have hr : 0 < r := ((cnorm_nn _).lt_of_ne (Ne.symm hx)).trans_le (le_csSup hs hdx)
  refine ⟨((r⁻¹:ℝ):ℂ) • x,((r/3:ℝ):ℂ) • y,?_,?_,?_⟩
  · intro d hd
    rw [smul_dotProduct,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_mul_le_iff₀ hr,mul_one]
    exact le_csSup hs ⟨d,hd,rfl⟩
  · intro e he
    rw [smul_dotProduct,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    by_cases hy : ‖y ⬝ᵥ e‖ = 0
    · rw [hy,mul_zero]; exact zero_le_one
    have hp := (norm_nonneg _).lt_of_ne (Ne.symm hy)
    have hbound : r ≤ 3/‖y ⬝ᵥ e‖ := by
      refine csSup_le ⟨_,hdx⟩ ?_
      rintro _ ⟨d,hd,rfl⟩
      exact (le_div_iff₀ hp).mpr (h d hd e he)
    linarith only [(le_div_iff₀ hp).mp hbound]
  funext p
  simp only [pair,Pi.smul_apply,smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_div,
    Complex.ofReal_ofNat]
  have hne : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.PairPower
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G X U : Type} [Fintype H] [Fintype G] [Fintype X] [Fintype U]
  {D : Set (H → ℂ)} {E : Set (G → ℂ)} {L k t : ℕ}
  {v : X → H → ℂ} {w : X → G → ℂ} {c p : X → ℂ} {M ε C : ℝ}
  {z : H × G → ℂ} {A : X → U → ℂ}

def PairTest (D : Set (H → ℂ)) (E : Set (G → ℂ)) (z : H × G → ℂ) :=
  ∀ u v, UnitTests D u → UnitTests E v → ‖pair u v ⬝ᵥ z‖ ≤ 1/16

lemma pair_contra {x : H × G → ℂ}
    (hD : ∀ d, cnorm d ≤ 1 → d ∈ D) (hM : ∀ d ∈ D, cnorm d ≤ M)
    (hphase : HasPhases D) (hDE : ∀ d ∈ pairSet D E, cnorm d ≤ M-1)
    (hz : cnorm z ≤ M-1) (htest : PairTest D E z)
    (hlo : 1/2 ≤ (x ⬝ᵥ z).re)
    (hhi : ∀ d ∈ pairSet D E, (x ⬝ᵥ d).re ≤ 2)
    {u : H → ℂ} {y : G → ℂ} (he : M * cnorm (x-pair u y) ≤ 1/8) : False := by
  have hclose : ∀ d : H × G → ℂ, cnorm d ≤ M-1 →
      ‖x ⬝ᵥ d - pair u y ⬝ᵥ d‖ ≤ 1/8 := by
    intro d hd
    rw [← sub_dotProduct]
    refine (cs _ _).trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hd]) (cnorm_nn _)).trans he
  have h : ∀ d ∈ D, ∀ e ∈ E, ‖u ⬝ᵥ d‖ * ‖y ⬝ᵥ e‖ ≤ 3 := by
    intro d hd e he'
    have hp : pair d e ∈ pairSet D E := ⟨d,hd,e,he',rfl⟩
    rw [← norm_mul,← dot_pair]
    have h1 := phase_bound (pairSet_phases hphase) hhi _ hp
    have h2 := hclose _ (hDE _ hp)
    have h3 := norm_sub_le (x ⬝ᵥ pair d e) (x ⬝ᵥ pair d e - pair u y ⬝ᵥ pair d e)
    rw [sub_sub_cancel] at h3
    linarith only [h1,h2,h3]
  obtain ⟨u',y',hu',hy',heq⟩ := distribute_tests hD hM h
  have ht := htest _ _ hu' hy'
  have ht' : ‖pair u y ⬝ᵥ z‖ ≤ 3/16 := by
    rw [heq,smul_dotProduct,smul_eq_mul,norm_mul,Complex.norm_ofNat]
    linarith only [ht]
  have hc := (Complex.re_le_norm _).trans (hclose _ hz)
  rw [Complex.sub_re] at hc
  linarith only [hlo,ht',hc,Complex.re_le_norm (pair u y ⬝ᵥ z)]

structure PairSize (M C : ℝ) (L k : ℕ) : Prop where
  radius : 2 ≤ M
  cost : 0 ≤ C
  sample : 0 < (L:ℝ)
  sample_bound : 128*M^2 ≤ L
  absorb : C*3^k ≤ 4^k
  fit : ∃ (t : ℕ) (ε : ℝ), M^(t+2) ≤ 2^k ∧ 0 < ε ∧ 64*M^2*ε ≤ 1 ∧
    64*(1+M)^2 ≤ ε^2 * (t+1:ℝ)

theorem pair_power_unit (h : PairSize M C L k)
    (hD : ∀ d, cnorm d ≤ 1 → d ∈ D) (hM : ∀ d ∈ D, cnorm d ≤ M)
    (hphase : HasPhases D) (hDE : ∀ d ∈ pairSet D E, cnorm d ≤ M-1)
    (hz : cnorm z ≤ M-1) (htest : PairTest D E z)
    (hbase : Reads A (fun i => pw k (pair (v i) (w i))) p 1)
    (hm : Moment A (fun i => pair (v i) (w i)) p (pairSet D E) L k C)
    (hn : cnorm (mix c A) ≤ 1) :
    ‖copies (fun i => pair (v i) (w i)) (fun i => c i * p i) k ⬝ᵥ pw k z‖ ≤ 16^k := by
  have hraw := hm.raw h.sample h.cost h.absorb hn
  have hb := hbase.bound zero_le_one c
  rw [one_mul] at hb
  have hcl := closure_bound hDE
  have hcomp : IsCompact (closure (pairSet D E)) :=
    (compact_cball _ (by linarith only [h.radius] : 0 ≤ M-1)).of_isClosed_subset
      isClosed_closure (fun _ hd => hcl _ hd)
  obtain ⟨t,ε,ht,he,hs,hε⟩ := h.fit
  by_contra! htop
  obtain ⟨x,_,hlo,hhi,d,hd⟩ := first_crossing h.radius ht he.le hε h.sample h.sample_bound
    hcomp hcl hz (hb.trans hn) hraw.closed htop
  have hxlo : 1/2 ≤ cnorm x * M :=
    hlo.trans ((Complex.re_le_norm _).trans ((cs _ _).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hz]) (cnorm_nn _))))
  have hδ : 2*ε < cnorm x * (8*M*ε) := by
    linarith only [mul_le_mul_of_nonneg_right hxlo he.le,he]
  obtain ⟨u,y,huy⟩ := pair_approx hd hδ
  refine pair_contra hD hM hphase hDE hz htest hlo
    (fun _ hd => hhi _ (subset_closure hd)) (u := u) (y := y) ?_
  linarith only [mul_le_mul_of_nonneg_left huy (by linarith only [h.radius] : 0 ≤ M),hs]

lemma homogeneous_mix {F : (X → ℂ) → ℂ} (hC : 0 < C)
    (hf : ∀ (a : ℂ) c, F (fun i => a*c i) = a*F c)
    (h : ∀ c, cnorm (mix c A) ≤ 1 → ‖F c‖ ≤ C) (c : X → ℂ) :
    ‖F c‖ ≤ C * cnorm (mix c A) := by
  by_contra! hgt
  rw [mul_comm] at hgt
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between ((lt_div_iff₀ hC).mpr hgt)
  have hp := (cnorm_nn _).trans_lt hρ
  have hsmall : cnorm (mix (fun i => (ρ:ℂ)⁻¹*c i) A) ≤ 1 := by
    rw [← smul_mix,cnorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,inv_mul_le_iff₀ hp,mul_one]
    exact hρ.le
  have hb := h _ hsmall
  rw [hf,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    inv_mul_le_iff₀ hp] at hb
  exact (lt_div_iff₀ hC).mp hρ' |>.not_ge hb

theorem pair_power (h : PairSize M C L k)
    (hD : ∀ d, cnorm d ≤ 1 → d ∈ D) (hM : ∀ d ∈ D, cnorm d ≤ M)
    (hphase : HasPhases D) (hDE : ∀ d ∈ pairSet D E, cnorm d ≤ M-1)
    (hz : cnorm z ≤ M-1) (htest : PairTest D E z)
    (hbase : Reads A (fun i => pw k (pair (v i) (w i))) p 1)
    (hm : Moment A (fun i => pair (v i) (w i)) p (pairSet D E) L k C)
    (c : X → ℂ) :
    ‖∑ i, c i * p i * (pair (v i) (w i) ⬝ᵥ z)^k‖ ≤ 16^k * cnorm (mix c A) := by
  refine homogeneous_mix (F := fun d => ∑ i, d i * p i * (pair (v i) (w i) ⬝ᵥ z)^k)
    (by positivity) ?_ ?_ c
  · intro a d
    simp only [mul_sum,mul_assoc]
  intro d hd
  simpa only [copies,mix_dot,dot_pw] using pair_power_unit h hD hM hphase hDE hz htest
    hbase hm hd

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Dilution
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H : Type} [Fintype H] {p : H → ℝ} {d : H → ℂ} {g m b : ℕ}
  {L : Gauge (Fin b → H)} {M F : ℝ} {S : Set (H → ℂ)}

omit [Fintype H] in
lemma star_lift (p : H → ℝ) : star (lift p) = lift p := by
  funext i
  simp [lift]

lemma avg_dot (p : H → ℝ) (d v : H → ℂ) (g : ℕ) :
    pw (g+1) v ⬝ᵥ avg (fun i => place i d (lift p)) =
      (v ⬝ᵥ d) * (v ⬝ᵥ lift p)^g := by
  rw [avg,dotProduct_smul,smul_eq_mul,dotProduct_sum]
  simp only [dot_pw_place,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [inv_mul_cancel_left₀ (by positivity)]

lemma avg_place (hp : vnorm p = 1) (hd : d ⬝ᵥ lift p = 0)
    (hs : cnorm d ^ 2 ≤ (g+1:ℝ)) :
    cnorm (avg (fun i : Fin (g+1) => place i d (lift p))) ≤ 1 := by
  let v := fun i : Fin (g+1) => place i d (lift p)
  have he : ∀ i, ∑ j, v i ⬝ᵥ star (v j) = ((cnorm d ^ 2 : ℝ):ℂ) := by
    intro i
    rw [sum_eq_single i]
    · rw [show v i = place i d (lift p) from rfl,star_place,dot_place_same,
        cnorm_mul,cnorm_mul,cnorm_lift,hp]
      simp
    · intro j _ hj
      rw [show v i = place i d (lift p) from rfl,show v j = place j d (lift p) from rfl,
        star_place,dot_place_distinct (Ne.symm hj),star_lift,hd,zero_mul,zero_mul]
    simp
  have hn : cnorm (∑ i, v i)^2 = (g+1:ℝ) * cnorm d^2 := by
    rw [cnorm_eq,star_sum,sum_dotProduct]
    simp only [dotProduct_sum,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,
      Complex.ofReal_re,Complex.mul_re,Complex.one_re,Complex.ofReal_im,
      Complex.add_re,Complex.natCast_re,mul_zero,sub_zero]
  apply le_of_sq_le_sq _ zero_le_one
  rw [avg,cnorm_real_smul,abs_of_pos (by positivity),Nat.cast_add,Nat.cast_one,
    mul_pow,hn,inv_pow,inv_mul_le_iff₀ (by positivity),one_pow,mul_one,sq ((g:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

def localSet (p : H → ℝ) (F : ℝ) (S : Set (H → ℂ)) : Set (H → ℂ) :=
  {d | cnorm d ≤ 1 ∨ (d ⬝ᵥ lift p = 0 ∧ cnorm d ≤ F) ∨ d ∈ S}

def LocalBound (L : Gauge (Fin b → H)) (S : Set (H → ℂ)) (M : ℝ) : Prop :=
  ∀ d ∈ S, cnorm d ≤ M ∧ ∃ c, BlockAtom L d c ∧ 2^b*c ≤ 1

lemma local_unit (p : H → ℝ) (F : ℝ) (S : Set (H → ℂ)) :
    ∀ d, cnorm d ≤ 1 → d ∈ localSet p F S := fun _ hd => Or.inl hd

lemma local_phase (p : H → ℝ) (F : ℝ) (h : HasPhases S) : HasPhases (localSet p F S) := by
  intro d hd a ha
  rcases hd with hu|⟨ho,hb⟩|hd
  · exact Or.inl (by rwa [cnorm_smul,ha,one_mul])
  · exact Or.inr (Or.inl ⟨by rw [smul_dotProduct,smul_eq_mul,ho,mul_zero],
      by rwa [cnorm_smul,ha,one_mul]⟩)
  exact Or.inr (Or.inr (h d hd a ha))

lemma LocalBound.size (h : LocalBound L S M) (hM : 1 ≤ M) (hf : F ≤ M) (p : H → ℝ) :
    ∀ d ∈ localSet p F S, cnorm d ≤ M := by
  rintro d (hu|⟨_,hb⟩|hd)
  · exact hu.trans hM
  · exact hb.trans hf
  exact (h _ hd).1

lemma signal_group (L : Gauge (Fin b → H)) (hp : vnorm p = 1) (n : ℕ) :
    ReadGroup L n (fun v => (v ⬝ᵥ lift p)^n) 1 := by
  simpa only [cnorm_lift,hp,one_pow] using ReadGroup.plain L (lift p) n

lemma diluting_group (L : Gauge (Fin b → H)) (hp : vnorm p = 1)
    (hd : d ⬝ᵥ lift p = 0) (hs : cnorm d^2 ≤ (g+1:ℝ)) :
    ReadGroup L (g+1) (fun v => (v ⬝ᵥ d) * (v ⬝ᵥ lift p)^g) 1 := by
  apply ReadGroup.ordinary L zero_le_one
  intro n
  have hh := Reads.plain (id : (H → ℂ) → H → ℂ) (g+1) n
    (avg (fun i => place i d (lift p)))
  exact (hh.mono (avg_place hp hd hs)).congr fun v => avg_dot p d v _

lemma LocalBound.group (h : LocalBound L S M) (hb : 0 < b)
    (hp : vnorm p = 1) (hM : 1 ≤ M) (hg : F^2 ≤ (g+1:ℝ))
    (hd : d ∈ localSet p F S) (m : ℕ) :
    ReadGroup L (m*(g+1)) (fun v => (v ⬝ᵥ d)^m * (v ⬝ᵥ lift p)^(m*g)) (M^b) := by
  by_cases ho : d ⬝ᵥ lift p = 0 ∧ cnorm d ≤ F
  · have h2 := (pow_le_pow_left₀ (cnorm_nn _) ho.2 2).trans hg
    have hh := (diluting_group L hp ho.1 h2).pow m
    refine (hh.mono (by rw [one_pow]; exact one_le_pow₀ hM)).congr fun v => ?_
    rw [mul_pow,← pow_mul,Nat.mul_comm g]
  have hh : ReadGroup L m (fun v => (v ⬝ᵥ d)^m) (M^b) := by
    rcases hd with hu|h'|hd
    · exact (ReadGroup.plain L _ _).mono
        ((pow_le_one₀ (cnorm_nn _) hu).trans (one_le_pow₀ hM))
    · exact False.elim (ho h')
    obtain ⟨hm,c,hc,he⟩ := h d hd
    simpa only [one_pow,mul_one] using ReadGroup.repeat_atom hc hb hM hm
      (le_refl (1:ℝ)) (by rwa [one_pow]) m
  have hx := hh.mul (signal_group L hp (m*g))
  rw [mul_one] at hx
  rwa [Nat.mul_add,Nat.mul_one,Nat.add_comm]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Padded
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G X : Type} [Fintype H] [Fintype G] {N b k m g s : ℕ}
  {L : Gauge (Fin b → H)} {p : H → ℝ} {F M : ℝ} {S : Set (H → ℂ)}

structure Side (L : Gauge (Fin b → H)) (p : H → ℝ) (F M : ℝ)
    (S : Set (H → ℂ)) (g : ℕ) : Prop where
  step : 0 < b
  unit : vnorm p = 1
  radius : 2 ≤ M
  factor : F ≤ M
  group : F^2 ≤ (g+1:ℝ)
  bound : LocalBound L S M
  phases : HasPhases S

def spare (p : H → ℝ) (n : ℕ) (v : H → ℂ) := (v ⬝ᵥ lift p)^n

lemma Side.size (h : Side L p F M S g) :
    ∀ d ∈ localSet p F S, cnorm d ≤ M :=
  h.bound.size (by linarith only [h.radius]) h.factor p

lemma Side.signal (h : Side L p F M S g) (s k : ℕ) :
    Reads (filtered L (s+k)) (pw k) (spare p s) 1 :=
  (signal_group L h.unit s).read k

lemma Side.group_all (h : Side L p F M S g) (hs : m*g ≤ s)
    {d : Fin N → H → ℂ} (hd : ∀ i, d i ∈ localSet p F S)
    {r : Fin N → ℕ} (hr : ∑ i, r i = m) :
    ReadGroup L (s+m) (fun v => spare p s v * ∏ i, (v ⬝ᵥ d i)^(r i)) (M^(b*N)) := by
  have hm : 1 ≤ M := by linarith only [h.radius]
  have hh := ReadGroup.prod univ
    (fun i _ => h.bound.group h.step h.unit hm h.group (hd i) (r i))
  rw [← sum_mul,hr,prod_const,card_univ,Fintype.card_fin,← pow_mul] at hh
  have hj := hh.mul (signal_group L h.unit (s-m*g))
  rw [mul_one,show m*(g+1)+(s-m*g) = s+m by rw [Nat.mul_add,Nat.mul_one]; omega] at hj
  refine hj.congr fun v => ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,← sum_mul,hr,mul_assoc,← pow_add,
    Nat.add_sub_of_le hs,mul_comm]
  rfl

lemma Side.read (h : Side L p F M S g) (hs : k*g ≤ s) (hk : m ≤ k)
    {d : Fin N → H → ℂ} (hd : ∀ i, d i ∈ localSet p F S)
    {r : Fin N → ℕ} (hr : ∑ i, r i = m) :
    Reads (filtered L (s+k)) (pw (k-m))
      (fun v => spare p s v * ∏ i, (v ⬝ᵥ d i)^(r i)) (M^(b*N)) := by
  have hh := (h.group_all ((Nat.mul_le_mul_right g hk).trans hs) hd hr).read (k-m)
  rwa [show s+m+(k-m) = s+k by omega] at hh

variable {K : Gauge (Fin b → G)} {q : G → ℝ} {F' : ℝ} {T : Set (G → ℂ)} {g' t : ℕ}
  {v : X → H → ℂ} {w : X → G → ℂ}

def twoFilters (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (v : X → H → ℂ) (w : X → G → ℂ) (s t : ℕ) :=
  fun i => pair (filtered L s (v i)) (filtered K t (w i))

def padding (p : H → ℝ) (q : G → ℝ) (v : X → H → ℂ) (w : X → G → ℂ)
    (s t : ℕ) :=
  fun i => spare p s (v i) * spare q t (w i)

lemma padded_signal (h : Side L p F M S g) (h' : Side K q F' M T g') (s t k : ℕ) :
    Reads (twoFilters L K v w (s+k) (t+k)) (fun i => pw k (pair (v i) (w i)))
      (padding p q v w s t) 1 := by
  have hr := ((h.signal s k).pre v).tensor zero_le_one ((h'.signal t k).pre w) zero_le_one
  rw [one_mul] at hr
  exact hr.comp_one zero_le_one (Reads.paired _ _ _)

lemma padded_moment (h : Side L p F M S g) (h' : Side K q F' M T g')
    (hs : k*g ≤ s) (ht : k*g' ≤ t) (N : ℕ) :
    Moment (twoFilters L K v w (s+k) (t+k)) (fun i => pair (v i) (w i))
      (padding p q v w s t) (pairSet (localSet p F S) (localSet q F' T)) N k
      ((M^(b*N))^2) := by
  intro d hd m hm r hr
  have he : ∀ i, ∃ u ∈ localSet p F S, ∃ y ∈ localSet q F' T, pair u y = d i := hd
  choose u hu y hy heq using he
  have hM : 0 ≤ M := by linarith only [h.radius]
  have hh := ((h.read hs hm hu hr).pre v).tensor (by positivity)
    ((h'.read ht hm hy hr).pre w) (by positivity)
  rw [← sq] at hh
  have hj := hh.comp_one (sq_nonneg _) (Reads.paired _ _ _)
  refine (hj.mono (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by norm_num)))).congr ?_
  intro i
  simp only [padding,← heq,dot_pair,mul_pow,prod_mul_distrib]
  ring

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Inserted
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G X : Type} [Fintype H] [Fintype G] [Fintype X] {b k g g' s t ℓ : ℕ}
  {L : Gauge (Fin b → H)} {K : Gauge (Fin b → G)}
  {p : H → ℝ} {q : G → ℝ} {F F' M : ℝ} {S : Set (H → ℂ)} {T : Set (G → ℂ)}
  {z : H × G → ℂ} {v : X → H → ℂ} {w : X → G → ℂ}

def DivSize (M : ℝ) (b ℓ : ℕ) :=
  ∃ (N n : ℕ), (M^2+1)^n ≤ 2^ℓ ∧
    ∀ k, n ≤ k → PairSize (M^2+1) ((M^(b*N))^2) N k

lemma padded_power (h : Side L p F M S g) (h' : Side K q F' M T g')
    (hs : k*g ≤ s) (ht : k*g' ≤ t) (hsize : DivSize M b ℓ)
    (hz : cnorm z ≤ M^2)
    (htest : PairTest (localSet p F S) (localSet q F' T) z)
    (c : X → ℂ) :
    ‖∑ i, c i * padding p q v w s t i * (pair (v i) (w i) ⬝ᵥ z)^k‖ ≤
      2^ℓ * 16^k * cnorm (mix c (twoFilters L K v w (s+k) (t+k))) := by
  obtain ⟨N,n,hn,hbig⟩ := hsize
  have hb := padded_signal (v := v) (w := w) h h' s t k
  by_cases hk : n ≤ k
  · have hm := padded_moment (v := v) (w := w) h h' hs ht N
    have hM : ∀ d ∈ localSet p F S, cnorm d ≤ M^2+1 :=
      fun d hd => (h.size d hd).trans (by nlinarith only [sq_nonneg (M-1)])
    have hDE : ∀ d ∈ pairSet (localSet p F S) (localSet q F' T), cnorm d ≤ M^2+1-1 := by
      rintro _ ⟨d,hd,e,he,rfl⟩
      rw [cnorm_pair,add_sub_cancel_right,sq]
      exact mul_le_mul (h.size _ hd) (h'.size _ he) (cnorm_nn _)
        (by linarith only [h.radius])
    exact (pair_power (hbig k hk) (local_unit _ _ _) hM (local_phase _ _ h.phases)
      hDE (by rwa [add_sub_cancel_right]) htest hb hm c).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num))) (cnorm_nn _))
  have hl := hb.bound zero_le_one c
  rw [one_mul] at hl
  have he := cs (mix (fun i => c i * padding p q v w s t i)
    (fun i => pw k (pair (v i) (w i)))) (pw k z)
  simp only [mix_dot,dot_pw,cnorm_pw] at he
  refine he.trans ?_
  rw [mul_comm ((2:ℝ)^ℓ * 16^k)]
  have hc : cnorm z ^ k ≤ 2^ℓ :=
    (pow_le_pow_left₀ (cnorm_nn _) (by linarith only [hz] : cnorm z ≤ M^2+1) _).trans
      ((pow_le_pow_right₀ (by nlinarith only [sq_nonneg M]) (by omega)).trans hn)
  exact mul_le_mul hl (hc.trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num)))) (pow_nonneg (cnorm_nn _) _) (cnorm_nn _)

def boost : ℝ := 16000000

def decay : ℝ := 1/1000000

lemma boost_pos : 0 < boost := by norm_num [boost]

lemma decay_pos : 0 < decay := by norm_num [decay]

lemma decay_le : decay ≤ 1 := by norm_num [decay]

lemma insertion (h : Side L p F M S g) (h' : Side K q F' M T g')
    (hs : k*g ≤ s) (ht : k*g' ≤ t) (hsize : DivSize M b ℓ)
    (hz : cnorm ((boost:ℂ) • z) ≤ M^2)
    (htest : PairTest (localSet p F S) (localSet q F' T) ((boost:ℂ) • z))
    (c : X → ℂ) :
    ‖∑ i, c i * padding p q v w s t i * (pair (v i) (w i) ⬝ᵥ z)^k‖ ≤
      2^ℓ * decay^k * cnorm (mix c (twoFilters L K v w (s+k) (t+k))) := by
  have hh := padded_power (v := v) (w := w) h h' hs ht hsize hz htest c
  simp only [dotProduct_smul,smul_eq_mul,mul_pow,
    mul_left_comm _ ((boost:ℂ)^k),← mul_sum,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos boost_pos] at hh
  rw [← mul_le_mul_iff_right₀ (pow_pos boost_pos k),← mul_assoc,← mul_assoc,
    mul_right_comm _ _ (decay^k),← mul_pow,show boost * decay = 16 by norm_num [boost,decay],
    mul_comm ((16:ℝ)^k)]
  exact hh

end LogRank.ScaleTransfer.Coord
end
