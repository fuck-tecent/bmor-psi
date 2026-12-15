import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C040LogWeight
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C047Mellin
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C048Bipartition

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Archimedean.Estimate
/-! # Archimedean twists on a separated family of terminal intervals -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Terminal.Scene
open MarkedGraph Levels.Band

/-- The frequency is shared by all intervals. The subinterval, period
and multiplier are allowed to depend on the interval. -/
def Archimedean (D : Scene) (k : ℕ) : Prop :=
  ∀ V : Finset ℕ, Blocks D.X D.h (fun x : V => x.val) →
    ∀ t : ℝ, |t| ≤ (D.X:ℝ)^k →
    ∀ (l r q : ℕ → ℕ) (ψ : ℕ → ℕ → ℂ),
    (∀ u ∈ V, u ≤ l u ∧ r u ≤ u+D.h) →
    (∀ u ∈ V, 0 < q u ∧ (q u:ℝ) ≤ rate D.x k) →
    (∀ u ∈ V, Function.Periodic (ψ u) (q u)) →
    (∀ u ∈ V, ∀ n, ‖ψ u n‖ ≤ 1) →
    ∑ u ∈ V, ‖∑ n ∈ Ico (l u) (r u),
      (F D.S (mark D.U) D.j n : ℂ) * ψ u n * (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤
      (D.X:ℝ) / rate D.x k

end Chowla.Terminal.Scene
end
end

-- Chowla.Archimedean.Blocks
/-! # Separation and the Mellin interval budget -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.MarkedGraph.Blocks

variable {X h : ℕ} {V : Finset ℕ} {l r : ℕ → ℕ} {Q K : ℝ}
  (b : Blocks X h (fun x : V => x.val))
include b

theorem endpoints {i : ℕ} (hi : i ∈ V) : X ≤ i ∧ i < 2*X :=
  b.extent ⟨i,hi⟩

theorem separate_windows {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j) :
    Disjoint (Ico i (i+h)) (Ico j (j+h)) := by
  have hs : i+100*h ≤ j ∨ j+100*h ≤ i :=
    b.sep ⟨i,hi⟩ ⟨j,hj⟩ (fun e => hij (congrArg Subtype.val e))
  intro t ht ht' n hn
  have h₁ := mem_Ico.mp (ht hn)
  have h₂ := mem_Ico.mp (ht' hn)
  omega

theorem volume (hh : h ≤ X) : V.card*h ≤ 2*X := by
  have hd : Set.PairwiseDisjoint (↑V) (fun i => Ico i (i+h)) :=
    fun _ hi _ hj hij => b.separate_windows hi hj hij
  have hu : V.biUnion (fun i => Ico i (i+h)) ⊆ Ico X (3*X) := by
    intro n hn
    obtain ⟨i,hi,hni⟩ := mem_biUnion.mp hn
    obtain ⟨hi₁,hi₂⟩ := b.endpoints hi
    rw [mem_Ico] at hni ⊢
    omega
  have hcard := card_le_card hu
  rw [card_biUnion hd] at hcard
  simpa [Nat.card_Ico, show 3*X-X = 2*X by omega] using hcard

theorem windows (hh : h ≤ X) (hr : ∀ i ∈ V, i ≤ l i ∧ r i ≤ i+h) :
    Mellin.Windows V (fun i => Ico (l i) (r i)) X := by
  constructor
  · intro i hi j hj hij
    exact Disjoint.mono (Ico_subset_Ico (hr i hi).1 (hr i hi).2)
      (Ico_subset_Ico (hr j hj).1 (hr j hj).2) (b.separate_windows hi hj hij)
  · intro i _
    simpa only [coe_Ico] using (Set.ordConnected_Ico (a := l i) (b := r i))
  · intro i hi n hn
    have h₁ := b.endpoints hi
    have h₂ := hr i hi
    rw [mem_Ico] at hn
    exact ⟨by exact_mod_cast (show X ≤ n by omega),by exact_mod_cast (show n ≤ 3*X by omega)⟩

theorem volume_mul (hh : h ≤ X) (hq : 2 ≤ Q) (hk : K ≤ Q) (hl : Q^20 ≤ h) :
    V.card * Q^5 * K ≤ (X:ℝ) := by
  have h₁ : 2 * (Q^5 * K) ≤ (h:ℝ) := by
    have h₀ : 1 ≤ Q := by linarith
    have h₂ : Q^5*K ≤ Q^6 := by rw [pow_succ Q 5]; gcongr
    calc
      _ ≤ 2*Q^6 := by gcongr
      _ ≤ Q*Q^6 := by gcongr
      _ = Q^7 := (pow_succ' Q 6).symm
      _ ≤ Q^20 := pow_le_pow_right₀ h₀ (by decide)
      _ ≤ _ := hl
  have h₂ : (V.card:ℝ)*h ≤ 2*X := by exact_mod_cast b.volume hh
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg V.card)]

end Chowla.MarkedGraph.Blocks
end
end

-- Chowla.Archimedean.Margins
/-! # The logarithmic factors in the terminal Mellin estimate -/

noncomputable section
noncomputable section
open Real Filter

namespace Chowla.Terminal
open Ladder

/-- Every fixed power of log x is eventually below x, in logarithms. -/
theorem log_room (C : ℝ) : ∀ᶠ x : ℝ in atTop, C * R x ≤ log x := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp R_tendsto
  filter_upwards [h.eventually_ge_atTop C,R_tendsto.eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℝ)] with x hu hr hx
  change C ≤ exp (R x) / R x ^ 1 at hu
  rwa [pow_one, le_div_iff₀ hr,show exp (R x) = log x from exp_log (log_pos hx)] at hu

/-- The polynomial moment loss in the Mellin estimate. -/
theorem moment_room (j : ℕ) :
    ∀ᶠ x : ℝ in atTop,
    3*((R x)^5*(2+2*((j:ℝ)+1)))^(j+1) ≤ exp ((1/400)*R x) := by
  let c : ℝ := 3 * (2+2*((j:ℝ)+1))^(j+1)
  let d : ℕ := 5*(j+1)
  filter_upwards [R_tendsto.eventually_ge_atTop c,R_tendsto.eventually_gt_atTop 0,
    tendsto_log_R.eventually_ge_atTop ((d+1:ℕ):ℝ),rate_lt_exp 2
      (by norm_num : (0:ℝ)<1/400)] with x h₁ hr h₂ h₃
  have h₄ : 0 ≤ log (R x) := (Nat.cast_nonneg _).trans h₂
  calc
    _ = c * R x ^ d := by unfold c d; rw [pow_mul,mul_pow]; ring
    _ ≤ R x ^ (d+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ rate x 2 := by
      rw [← rate_one hr]
      exact rate_nat_pow h₂ h₄ 1
    _ ≤ _ := h₃.le

/-- Two factors of K in the periodic reduction and another K for the
desired final saving. -/
theorem period_room (k : ℕ) :
    ∀ᶠ x : ℝ in atTop,
    10^20 * rate x k ^ 3 ≤ exp ((1/400)*R x) := by
  filter_upwards [R_tendsto.eventually_ge_atTop (10^20),tendsto_log_R.eventually_ge_atTop 3,
    rate_lt_exp (max 1 (k+1) + 1) (by norm_num : (0:ℝ)<1/400)] with x h₁ h₂ h₃
  have hr : 0 < R x := lt_of_lt_of_le (by norm_num) h₁
  calc
    _ ≤ rate x 1 * rate x (k+1) := mul_le_mul
      (h₁.trans_eq (rate_one hr).symm)
      (rate_nat_pow (by simpa using h₂) (by linarith) k) (pow_nonneg (rate_pos _ _).le _) (rate_pos ..).le
    _ ≤ _ := (rate_max_mul (by linarith) _ _).trans h₃.le

structure ArchSpace (x : ℝ) (j k : ℕ) (a B C : ℝ) : Prop where
  start : 2 ≤ x
  scale : 1 ≤ R x
  power : 20*(j:ℝ)*R x ≤ log x
  upper : 10*B*R x ≤ log x
  length : C*R x ≤ log x
  period : rate x k < exp (a*R x)
  coeff : 3*((R x)^5*(2+2*((j:ℝ)+1)))^(j+1) ≤ exp ((1/400)*R x)
  saving : 10^20 * rate x k ^ 3 ≤ exp ((1/400)*R x)

theorem arch_space {a : ℝ} (ha : 0 < a) (B C : ℝ) (j k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ArchSpace x j k a B C := by
  filter_upwards [eventually_ge_atTop (2:ℝ),R_tendsto.eventually_ge_atTop 1,
    log_room (20*j),log_room (10*B),log_room C,rate_lt_exp k ha,
    moment_room j,period_room k] with x h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end Chowla.Terminal
end
end

-- Chowla.Archimedean.Scales
/-! # The input ranges after moving to the integer center -/

noncomputable section
noncomputable section
open Real

namespace Chowla.Terminal.ArchSpace
open Scene Ladder

variable {D : Scene} {a b B C : ℝ} {k : ℕ}
  (h : ArchSpace D.x D.j k a B C)
include h

theorem positive : 1 < (D.X:ℝ) :=
  lt_of_lt_of_le (by linarith [h.start] : 1 < D.x) (Nat.le_ceil _)

theorem log_lower : log D.x ≤ log (D.X:ℝ) :=
  log_le_log (by linarith [h.start]) (Nat.le_ceil _)

theorem r_lower : R D.x ≤ R D.X :=
  log_le_log (log_pos (by linarith [h.start])) h.log_lower

theorem r_upper : R D.X ≤ 2*R D.x := by
  have hx : 1 < D.x := by linarith [h.start]
  have h₁ : (D.X:ℝ) ≤ 2*D.x := by
    unfold X
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ D.x)]
  have h₂ := log_le_log (zero_lt_one.trans h.positive) h₁
  rw [log_mul (by norm_num) (by linarith)] at h₂
  have h₃ : log (D.X:ℝ) ≤ 2*log D.x := by
    linarith [log_le_log (by norm_num) h.start]
  have h₄ := log_le_log (log_pos h.positive) h₃
  rw [log_mul (by norm_num) (log_pos hx).ne'] at h₄
  change R D.X ≤ log 2 + R D.x at h₄
  linarith [h.scale,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem save :
    exp ((1/400)*R D.x) ≤ Mellin.saving D.X := by
  unfold Mellin.saving
  rw [Real.rpow_def_of_pos (log_pos h.positive)]
  exact exp_le_exp.mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h.r_lower (by norm_num))

theorem period_le : rate D.x k ≤ Mellin.saving D.X := by
  have he := rate_ge_one h.scale k
  exact (le_self_pow₀ he (by decide : 3 ≠ 0)).trans
    ((le_mul_of_one_le_left (pow_nonneg (rate_pos _ _).le _) (by norm_num)).trans
     (h.saving.trans h.save))

theorem budget :
    (D.X:ℝ)*(10^20 / Mellin.saving D.X)*rate D.x k ^ 2 ≤ D.X / rate D.x k := by
  have he : 0 < Mellin.saving D.X := (exp_pos _).trans_le h.save
  have ht := rate_pos D.x k
  field_simp
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.saving.trans h.save) (Nat.cast_nonneg _)

variable (hw : D.Window a b B C)
include hw

omit h in
theorem posP : 0 < (D.P:ℝ) := by exact_mod_cast (show 0 < D.P by have := hw.posP; omega)
omit h in
theorem posQ : 0 < (D.Q:ℝ) := by exact_mod_cast (show 0 < D.Q by have := hw.posQ; omega)

theorem small : D.h ≤ D.X := by
  have hh : 0 < D.h := lt_of_lt_of_le (by have : 0 < D.Q := Nat.cast_pos.mp (posQ hw); positivity) hw.length
  have ht : log (D.h:ℝ) ≤ log (D.X:ℝ) :=
    hw.upper.trans (h.length.trans h.log_lower)
  exact_mod_cast (log_le_log_iff (by positivity) (zero_lt_one.trans h.positive)).mp ht

theorem period_lt : rate D.x k < D.P :=
  h.period.trans_le ((exp_le_exp.mpr hw.lowerP).trans_eq (exp_log (posP hw)))

theorem q_upper : (D.Q:ℝ) ≤ (D.X:ℝ)^((1:ℝ)/10) := by
  have hp := zero_lt_one.trans h.positive
  apply (log_le_log_iff (posQ hw) (by positivity)).mp
  rw [log_rpow hp]
  linarith [hw.upperQ,h.upper,h.log_lower]

theorem p_upper : (2*(⌈(D.P:ℝ)⌉₊:ℝ))^D.j ≤ (D.X:ℝ)^((1:ℝ)/10) := by
  have hp := zero_lt_one.trans h.positive
  have hp' := posP hw
  rw [Nat.ceil_natCast]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hp,log_pow,log_mul (by positivity) hp'.ne']
  have hl : log 2 + log D.P ≤ 2*R D.x := by
    linarith [h.scale,hw.upperP,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg D.j),h.power,h.log_lower]

theorem q_lower (hb : 100 ≤ b) : (log (D.X:ℝ))^44 ≤ D.Q := by
  have hl := log_pos h.positive
  apply (log_le_log_iff (by positivity) (posQ hw)).mp
  rw [log_pow]
  norm_num
  change 44*R D.X ≤ log D.Q
  linarith [h.r_upper,hw.lowerQ,mul_le_mul_of_nonneg_right hb
    (show 0 ≤ R D.x by linarith [h.scale]),h.scale]

theorem gap (hb : 100 ≤ b) : 2*(D.P:ℝ) ≤ D.Q := by
  have hp := posP hw
  apply (log_le_log_iff (by positivity) (posQ hw)).mp
  rw [log_mul (by norm_num) hp.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),h.scale,
    hw.upperP,hw.lowerQ,mul_le_mul_of_nonneg_right hb
      (show 0 ≤ R D.x by linarith [h.scale])]

end Chowla.Terminal.ArchSpace
end
end

-- Chowla.Archimedean.Transfer
/-! # Application of the periodic Mellin estimate -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Terminal
open Ladder Levels.Band PrimeTwist MarkedArithmetic

variable {a b B C : ℝ} {D : Scene} {j k : ℕ}

theorem outer_band (D : Scene) : D.U = dyadicPrimes D.Q := by
  ext p
  rw [Scene.U,Law.mem_primes,mem_dyadicPrimes]
  exact ⟨fun ⟨⟨hl,hu⟩,hp⟩ => ⟨by exact_mod_cast hl,by exact_mod_cast hu,hp⟩,
    fun ⟨hl,hu,hp⟩ => ⟨⟨by exact_mod_cast hl,by exact_mod_cast hu⟩,hp⟩⟩

theorem dyadic_bounds {P Q : ℕ} {H : ℝ} {S : Finset ℕ}
    (hp : 2 ≤ P) (hpq : (P:ℝ) ≤ Q) (hh : 1 ≤ H)
    (hs : S ⊆ Law.primes Q) (hm : 1/H ≤ mass S) :
    BandBounds S P Q H := by
  refine ⟨fun _ hv => (Law.mem_primes.mp (hs hv)).2,?_,hm,
    by exact_mod_cast (show 1 ≤ P by omega),hpq,hh⟩
  intro p hv
  obtain ⟨hl,hu⟩ := (Law.mem_primes.mp (hs hv)).1
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem tagged_eq (D : Scene) :
    Mellin.tagged D.S (dyadicPrimes D.Q) D.j =
    fun n => (F D.S (mark D.U) D.j n : ℂ) := by
  ext1 n
  rw [← outer_band, Mellin.tagged, F, mul_right_comm]

theorem terminal_archimedean (hw : D.Window a b B C)
    (h : ArchSpace D.x D.j k a B C) (hb : 100 ≤ b)
    (ht : Mellin.Target ℕ D.X k) :
    D.Archimedean k := by
  have hpg := ArchSpace.posP hw
  have hgap := h.gap hw hb
  have hpq : (D.P:ℝ) ≤ D.Q := by linarith
  have hH : 1 ≤ (R D.x)^5 := one_le_pow₀ hw.scale
  have h₁ := dyadic_bounds hw.posP le_rfl hH hw.primes hw.massP
  have h₂ : BandBounds (dyadicPrimes D.Q) D.P D.Q ((R D.x)^5) := by
    rw [← outer_band]
    exact dyadic_bounds hw.posP hpq hH (Finset.Subset.refl _) hw.massQ
  have hd : Disjoint D.S (dyadicPrimes D.Q) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hl := (Law.mem_primes.mp (hw.primes hp)).1.2
    have hu := (mem_dyadicPrimes.mp hq).1
    exact (show (p:ℝ) < 2*D.P by exact_mod_cast hl).not_ge (hgap.trans hu)
  intro V hv t ht' l r q ψ hl hq hψ hf
  have hht := h.small hw
  have ht'' : |t| ≤ (D.X:ℝ)^(k:ℝ) := by rwa [Real.rpow_natCast]
  have hm := hv.volume_mul hht (by exact_mod_cast hw.posQ)
    ((h.period_lt hw).le.trans hpq) (by exact_mod_cast hw.length)
  have hi := ht h₁ h₂ hpq hd (h.q_lower hw hb) (h.q_upper hw)
    (h.p_upper hw) (h.coeff.trans h.save) (rate_ge_one h.scale k)
    (h.period_lt hw) h.period_le ht'' (hv.windows hht hl) hm q ψ hq hψ hf
  rw [tagged_eq D] at hi
  exact hi.trans h.budget

/-- Uniform in the two dyadic prime ranges and lengths at each fixed
depth and rate exponent. -/
theorem archimedean_of_target (ha : 0 < a) (hb : 100 ≤ b)
    (ht : ∀ᶠ X : ℝ in atTop, Mellin.Target ℕ X k) :
    ∀ᶠ D in scenes a b B C j, D.Archimedean k := by
  have hc : Tendsto (fun D => (D.X:ℝ)) (scenes a b B C j) atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_ceil _) large_x
  filter_upwards [window,large_x.eventually (arch_space ha B C j k),
    hc.eventually ht] with D hw h hu
  exact terminal_archimedean hw.1 (hw.2.symm ▸ h) hb (@hu)

end Chowla.Terminal
end
end

-- Chowla.LogWeight.Cofactor
/-! # The low-frequency estimate on the actual cofactor block -/

noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

open ErdosGRH Chowla.PrimeTwist.Spectrum

theorem eventually_cofactor (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {P D H Y : ℝ} {j q : ℕ} [NeZero q]
      (χ : DirichletCharacter ℂ q) (s : ℝ),
      MarkedArithmetic.BandBounds S P D H → (2*(⌈D⌉₊:ℝ))^j ≤ X^(1/10:ℝ) →
      X^(1/2:ℝ) ≤ Y → (q:ℝ) ≤ (Real.log X)^(1/100:ℝ) →
      |s| ≤ (Real.log X)^(1/100:ℝ) →
      ‖Mellin.cofactor S Y j χ s‖ ≤ 4*Y/(Real.log X)^(1/2:ℝ) := by
  filter_upwards [eventually_marked hGRH, eventually_ge_atTop 1]
    with X h hX S P D H Y j q hq χ s hS hj hY hq' hs
  have hY₁ := (Real.one_le_rpow hX (by norm_num : (0:ℝ) ≤ 1/2)).trans hY
  have hY₀ := zero_lt_one.trans_le hY₁
  have hfloor := Nat.lt_floor_add_one (4*Y)
  have hright : Y ≤ (⌊4*Y⌋₊:ℝ) := by linarith only [hfloor,hY₁]
  have hleft : 1 ≤ ⌈Y/4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hab : ⌈Y/4⌉₊ ≤ ⌊4*Y⌋₊ := Nat.ceil_le.mpr (by linarith only [hright,hY₀])
  have hp (p) (h : p ∈ S) : p.Prime ∧ p ≤ 2*⌈D⌉₊ := by
    have h' := (hS.span _ h).2.le.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil D)
      (by norm_num : (0:ℝ) ≤ 2))
    exact ⟨hS.prime _ h,by exact_mod_cast h'⟩
  have hw := h q χ s S ⌈D⌉₊ j _ _ hq' hs hp hj hleft hab (hY.trans hright)
  have hl := Real.log_nonneg hX
  refine le_trans ?_ (hw.trans (div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity)) (by positivity)))
  apply le_of_eq
  unfold Mellin.cofactor Mellin.block
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [Mellin.coeff, osc_log_nat s (Mellin.block_pos (C := 4) hY₀ hn).ne']

end Chowla.LogWeight
end

-- Chowla.Mellin.Archimedean
/-! # Uniform Archimedean estimate for the two marked prime bands

The preceding finite Mellin analysis gives a sum of maximal subinterval
norms, with a common polynomial-height Archimedean twist and a separately
chosen periodic multiplier on each interval.

* `Mellin.Nodes` gives an exact partition of unity by equally spaced
  Fejér kernels, with the corresponding coefficient energy identity.
* `Mellin.Localization` labels each node by a value of the interval test.
  Only sites within distance `16*Q^2` of a boundary and the kernel tails
  contribute to the smoothing error.
* `Mellin.Products` extends the coefficients outside the target windows
  by truncating only the cofactor, preserving an exact factorization on
  the finite grid.
* `Mellin.Spectrum` combines the prime and cofactor estimates at the
  threshold `saving X ^ 2`. The high frequencies use the weighted mean
  square from `Mellin.Energy` and the low frequencies use the cofactor
  estimate from `LogWeight.Cofactor`.
-/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open PrimeTwist Levels.Band MarkedArithmetic PeriodicTwists Filter

/-- Archimedean estimate with all character and period costs included. -/
theorem eventually_target (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ι : Type*) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in atTop, Target ι X C := by
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    prime_bound hGRH (C+3) (by linarith), LogWeight.eventually_cofactor hGRH]
    with X hX hL hprime hlow
  intro S P D Q H K τ j hS hT hDQ hd hQ hQ' hD hb hK hKP hKU hτ A B w hw
  have hX₁ : 1 ≤ X := by linarith
  have hq := hT.ppos.trans hT.ple
  have hq₀ := zero_lt_one.trans_le hq
  have hq' := hQ'.trans (Real.rpow_le_self_of_one_le hX₁ (by norm_num))
  have hU := saving_ge hL
  have hu := zero_lt_one.trans_le hU
  have hU₂ := saving_sq hL
  have hU₇ := saving_prime hL hQ
  have hUQ : saving X ^ 2 ≤ Q :=
    (pow_le_pow_right₀ hU (by decide : 2 ≤ 7)).trans hU₇
  have hU' : saving X ≤ saving X^2 := by nlinarith
  obtain ⟨hH,hb'⟩ := budget_lower hS.hpos hb
  have hS' : LargePrimes S K :=
    fun p hp => ⟨hS.prime p hp, hKP.trans_le (hS.ple.trans (hS.span p hp).1)⟩
  have hT' : LargePrimes (dyadicPrimes Q) K :=
    fun p hp => ⟨hT.prime p hp, hKP.trans_le (hT.ple.trans (hT.span p hp).1)⟩
  refine periodic_bound hS' hT' hK hq₀.le (by positivity :
    0 ≤ 10^20 / saving X) w hw ?_
  intro g hg hg'
  let Y := X / g / Q
  have hyx : Q*Y = X/g := mul_div_cancel₀ _ hq₀.ne'
  obtain ⟨hY₀,hY'⟩ := cofactor_scale hX₁ hq hQ' hg
    (hg'.trans (hKU.trans (hU'.trans hUQ)))
  have hY : 1 ≤ Y := (Real.one_le_rpow hX₁ (by norm_num : (0:ℝ) ≤ 1/2)).trans hY₀
  let m := ⌈Y⌉₊
  have hm : Y ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 2*Y := by
    dsimp only [m]
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hY)]
  have hν := second_nu hS hY hb'
  have hw' := second_joint hS hT hd hDQ (one_le_mul_of_one_le_of_one_le hq hY) hb
  rw [← hyx]
  intro I J win hs q _ hχ χ
  have hχ' := hχ.trans hKU
  have hχ'' : (q:ℝ) ≤ X^(C+3) :=
    ((hχ'.trans (hU'.trans hUQ)).trans hq').trans
      (Real.self_le_rpow_of_one_le hX₁ (by linarith))
  refine windowed_character hS hT hd hY hU hUQ hm hm' χ hν hw' ?_ ?_ win hs
  · exact fun z hz => hprime hT hu hH hU₇ hQ hq' hχ'' χ _
      (grid_height hX hC hτ hY' hm' hz)
  intro s hs'
  exact (hlow χ s hS hD hY₀ (hχ'.trans (hU'.trans hU₂)) (hs'.trans hU₂)).trans
    (div_le_div_of_nonneg_left (by positivity) hu (saving_low hL))

end Chowla.Mellin
end

-- Chowla.Terminal.Twist
/-! # Exclusion of a common Archimedean frequency -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

variable {a b B C : ℝ} {j : ℕ}

theorem archimedean (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 100 ≤ b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, D.Archimedean k :=
  archimedean_of_target ha hb (Mellin.eventually_target hGRH ℕ k (Nat.cast_nonneg _))

end Chowla.Terminal
end
end

-- Chowla.Subdirect.Polynomial
/-! # Polynomial algebra on the two-step quotient -/

noncomputable section

noncomputable section

open Polynomial Finset
open Chowla.PrimeTwist.Spectrum Chowla.Lift.Poly
namespace Chowla.Subdirect

variable {R ι : Type*} [CommRing R] [Fintype ι] {d : ℕ}

/-- A polynomial in the shifted cofactor variable. -/
def shifted (d : ℕ) (b : ℕ) (v : ℕ → R) : R[X] :=
  ∑ j ∈ range (d+1), C (v j) * (X - C (b:R))^j

theorem shifted_degree (d b : ℕ) (v : ℕ → R) :
    (shifted d b v).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le i
      (natDegree_X_sub_C_le (b:R))).trans ?_)
  simpa using Nat.le_of_lt_succ (mem_range.mp hi)

theorem shifted_eval (d b : ℕ) (v : ℕ → R) (ρ : R →+* ℝ) (t : ℝ) :
    (shifted d b v).eval₂ ρ t = coeffEval d (fun n => ρ (v n)) (t-b) := by
  simp only [shifted, coeffEval, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow,
    eval₂_sub, eval₂_X]
  simp only [map_natCast]

def cross (B : Bracket ι) (x y : ι → R[X]) : R[X] :=
  ∑ j, (∑ i, C (B.M i j : R) * x i) * y j

theorem cross_degree (B : Bracket ι) (x y : ι → R[X])
    (hx : ∀ i, (x i).natDegree ≤ d) (hy : ∀ i, (y i).natDegree ≤ d) :
    (cross B x y).natDegree ≤ 2*d := by
  rw [two_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hx i))
      (hy j))

theorem cross_eval (B : Bracket ι) (x y : ι → R[X]) (ρ : R →+* ℝ) (t : ℝ) :
    (cross B x y).eval₂ ρ t =
      B.apply (fun i => (x i).eval₂ ρ t) (fun i => (y i).eval₂ ρ t) := by
  simp only [cross, Bracket.apply, eval₂_finsetSum, eval₂_mul, eval₂_C]
  simp only [map_intCast]

theorem right_eval_eq {P : ℤ[X]} (hP : P.natDegree ≤ d) (t : ℝ) :
    rightEval d P.coeff t = P.eval₂ (Int.castRingHom ℝ) t :=
  (eval₂_eq_sum_range' (Int.castRingHom ℝ) (Nat.lt_succ_of_le hP) t).symm

/-- Two real errors on the left and two rational errors on the right
    are combined in opposite orders. -/
theorem central_identity (B : Bracket ι) (l l' u r r' : ι → ℝ)
    (a b c f g : ℝ) :
    (a+c+B.apply l u+f+B.apply (l+u) r) -
      (b+c+B.apply l' u+g+B.apply (l'+u) r') =
      (f-g-B.apply r' r) + (a-b-B.apply l l') +
      B.apply (l-l') (l'+u+r') + B.apply ((l-l')+(l'+u+r')) (r-r') := by
  have hl (x y z : ι → ℝ) : B.apply (x-y) z = B.apply x z - B.apply y z := by
    simp only [Bracket.apply,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_mul]
  have hr (x y z : ι → ℝ) : B.apply x (y-z) = B.apply x y - B.apply x z := by
    simp only [Bracket.apply,Pi.sub_apply,mul_sub,sum_sub_distrib]
  simp only [hl,hr,B.add_right,B.add_left,B.self]
  ring

theorem continuous_coeffEval (d : ℕ) (x : ℕ → ℝ) :
    Continuous (coeffEval d x) := by
  unfold coeffEval
  fun_prop

theorem continuous_bracket (B : Bracket ι) {x y : ℝ → ι → ℝ}
    (hx : ∀ i, Continuous (fun t => x t i)) (hy : ∀ i, Continuous (fun t => y t i)) :
    Continuous (fun t => B.apply (x t) (y t)) := by
  unfold Bracket.apply
  exact continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hx i)).mul (hy j)

/-- Polynomial horizontal and scalar coordinates in a two-step model. -/
structure Factors (ι R : Type*) [CommRing R] (d : ℕ) where
  u : ι → R[X]
  z : R[X]
  hu : ∀ i, (u i).natDegree ≤ d
  hz : z.natDegree ≤ d

namespace Factors

variable (B : Bracket ι) (X Y : Factors ι ℝ d)

/-- The real factor on the left of a comparison is first times inverse second. -/
def smooth : Factors ι ℝ (2*d) where
  u i := X.u i - Y.u i
  z := X.z - Y.z - cross B X.u Y.u
  hu i := (natDegree_sub_le _ _).trans ((max_le (X.hu i) (Y.hu i)).trans (by omega))
  hz := (natDegree_sub_le _ _).trans (max_le
    (((natDegree_sub_le _ _).trans (max_le X.hz Y.hz)).trans (by omega))
    (cross_degree B _ _ X.hu Y.hu))

def v (t : ℝ) : ι → ℝ := fun i => (X.u i).eval t
def w (t : ℝ) : ℝ := X.z.eval t

theorem smooth_v (t : ℝ) : (smooth B X Y).v t = X.v t - Y.v t := by
  funext i
  exact eval_sub _ _ _

theorem smooth_w (t : ℝ) :
    (smooth B X Y).w t = X.w t - Y.w t - B.apply (X.v t) (Y.v t) := by
  simp only [w,smooth,Polynomial.eval_sub]
  rw [show (cross B X.u Y.u).eval t = _ from
    cross_eval B X.u Y.u (RingHom.id ℝ) t]
  rfl

def SmallAt (t K : ℝ) : Prop := (∀ i, |X.v t i| ≤ K) ∧ |X.w t| ≤ K

theorem smooth_small {t K D : ℝ} (hB : B.Bounded D) (hK : 0 ≤ K)
    (hx : X.SmallAt t K) (hy : Y.SmallAt t K) :
    (smooth B X Y).SmallAt t (2*K + (Fintype.card ι:ℝ)^2 * D * K^2) := by
  have hd := hB.nonneg
  constructor
  · intro i
    rw [smooth_v,Pi.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add (hx.1 i) (hy.1 i)).trans
      (by rw [two_mul]; exact le_add_of_nonneg_right (by positivity)))
  · rw [smooth_w]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans ((add_le_add hx.2 hy.2).trans_eq (two_mul _).symm))
      (hB.eval hK hx.1 hy.1))

variable (P Q : Factors ι ℤ d) (m : ℕ)

/-- The rational factor on the right is inverse second times first. -/
def rational : Factors ι ℤ (2*d) where
  u i := C (m:ℤ) * (P.u i - Q.u i)
  z := C (m:ℤ) * (P.z - Q.z) - cross B Q.u P.u
  hu i := (natDegree_C_mul_le _ _).trans
    (((natDegree_sub_le _ _).trans (max_le (P.hu i) (Q.hu i))).trans (by omega))
  hz := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (((natDegree_sub_le _ _).trans
      (max_le P.hz Q.hz)).trans (by omega))) (cross_degree B _ _ Q.hu P.hu))

def rv (t : ℝ) : ι → ℝ := fun i => (P.u i).eval₂ (Int.castRingHom ℝ) t / m
def rwz (t : ℝ) : ℝ := P.z.eval₂ (Int.castRingHom ℝ) t / m

omit [Fintype ι] in
theorem rv_eq (t : ℝ) :
    P.rv m t = rightVector d m (fun n i => (P.u i).coeff n) t := by
  funext i
  simp only [rv, rightVector, right_eval_eq (P.hu i)]

omit [Fintype ι] in
theorem rwz_eq (t : ℝ) :
    P.rwz m t = rightEval d P.z.coeff t / m := by
  rw [rwz,right_eval_eq P.hz]

theorem rational_v (hm : 0 < m) (t : ℝ) :
    (rational B P Q m).rv (m^2) t = P.rv m t - Q.rv m t := by
  funext i
  simp only [rv, rational, eval₂_mul, eval₂_sub, eval₂_C, Int.coe_castRingHom,
    Int.cast_natCast, Pi.sub_apply, Nat.cast_pow]
  field_simp

theorem rational_w (hm : 0 < m) (t : ℝ) :
    (rational B P Q m).rwz (m^2) t =
      P.rwz m t - Q.rwz m t - B.apply (Q.rv m t) (P.rv m t) := by
  let u (A : Factors ι ℤ d) : ι → ℝ := fun i => (A.u i).eval₂ (Int.castRingHom ℝ) t
  have h (A : Factors ι ℤ d) : A.rv m t = (m:ℝ)⁻¹ • u A := by
    funext i
    simp [rv, u, div_eq_mul_inv, mul_comm]
  rw [h P,h Q,B.smul_left,B.smul_right]
  simp only [rwz,rational,eval₂_sub,eval₂_mul,eval₂_C,Int.coe_castRingHom,
    Int.cast_natCast,Nat.cast_pow,cross_eval]
  unfold u
  field_simp

end Factors

variable {m p q : ℕ} {B : Bracket ι}
  {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ} {K M R₀ : ℝ}

/-- The two projected orbits share the middle coordinates at all rational
    parameters. Continuity then suffices for a comparison at every real time. -/
def Matches (B : Bracket ι) (d m : ℕ) (vx vy : ℕ → ι → ℝ)
    (zx zy : ℕ → ℝ) (p q : ℕ) (X Y : Factors ι ℝ d) (P Q : Factors ι ℤ d) : Prop :=
  ∀ t : ℚ, ∃ (u : ι → ℝ) (a : ℝ),
    vectorEval (2*d) vx (q * (t:ℝ)) = X.v t + u + P.rv m t ∧
    vectorEval (2*d) vy (p * (t:ℝ)) = Y.v t + u + Q.rv m t ∧
    coeffEval (2*d) zx (q * (t:ℝ)) = X.w t + a + B.apply (X.v t) u + P.rwz m t +
      B.apply (X.v t + u) (P.rv m t) ∧
    coeffEval (2*d) zy (p * (t:ℝ)) = Y.w t + a + B.apply (Y.v t) u + Q.rwz m t +
      B.apply (Y.v t + u) (Q.rv m t)

theorem coeff_cont (n d : ℕ) (x : ℕ → ℝ) :
    Continuous (fun t : ℝ => coeffEval d x (n*t)) :=
  (continuous_coeffEval d x).comp (continuous_const.mul continuous_id)

omit [Fintype ι] in
theorem vector_cont (n d : ℕ) (x : ℕ → ι → ℝ) :
    Continuous (fun t : ℝ => vectorEval d x (n*t)) :=
  continuous_pi (fun i => coeff_cont n d (fun j => x j i))

omit [Fintype ι] in
theorem v_cont (X : Factors ι ℝ d) : Continuous X.v :=
  continuous_pi (fun i => (X.u i).continuous)

omit [Fintype ι] in
theorem rv_cont (P : Factors ι ℤ d) (m : ℕ) : Continuous (P.rv m) :=
  continuous_pi (fun i => ((P.u i).continuous_eval₂ (Int.castRingHom ℝ)).div_const _)

omit [Fintype ι] in
theorem rwz_cont (P : Factors ι ℤ d) (m : ℕ) : Continuous (P.rwz m) :=
  (P.z.continuous_eval₂ (Int.castRingHom ℝ)).div_const _

theorem bracket_cont {x y : ℝ → ι → ℝ} (B : Bracket ι) (hx : Continuous x)
    (hy : Continuous y) : Continuous (fun t => B.apply (x t) (y t)) :=
  continuous_bracket B (fun i => (continuous_apply i).comp hx)
    (fun i => (continuous_apply i).comp hy)

theorem Matches.raw {X Y : Factors ι ℝ d} {P Q : Factors ι ℤ d}
    (h : Matches B d m vx vy zx zy p q X Y P Q) (hm : 0 < m)
    (hS : ∀ t : ℝ, |t-M| ≤ R₀ → (Factors.smooth B X Y).SmallAt t K) :
    ∃ c D, Nonempty (RawEdge B (2*d) (m^2) vx vy zx zy p q c D K M R₀) := by
  let U := Factors.smooth B X Y
  let V := Factors.rational B P Q m
  have hr : ∀ t : ℚ, vectorEval (2*d) vx (q*(t:ℝ)) =
      U.v t + vectorEval (2*d) vy (p*(t:ℝ)) + V.rv (m^2) t := by
    intro t
    obtain ⟨u,a,hx,hy,_,_⟩ := h t
    rw [hx,hy,show U.v t = _ from Factors.smooth_v B X Y _,
      show V.rv _ t = _ from Factors.rational_v B P Q m hm _]
    abel
  have hz : ∀ t : ℚ, coeffEval (2*d) zx (q*(t:ℝ)) - coeffEval (2*d) zy (p*(t:ℝ)) =
      V.rwz (m^2) t + U.w t + B.apply (U.v t) (vectorEval (2*d) vy (p*(t:ℝ))) +
      B.apply (U.v t + vectorEval (2*d) vy (p*(t:ℝ))) (V.rv (m^2) t) := by
    intro t
    obtain ⟨u,a,_,hy,hz,hw⟩ := h t
    rw [hz,hw,hy,show U.v t = _ from Factors.smooth_v B X Y _,
      show U.w t = _ from Factors.smooth_w B X Y _,
      show V.rv _ t = _ from Factors.rational_v B P Q m hm _,
      show V.rwz _ t = _ from Factors.rational_w B P Q m hm _]
    exact central_identity B _ _ _ _ _ _ _ _ _ _
  have hv := vector_cont p (2*d) vy
  have hu := v_cont U
  have h₁ := Rat.denseRange_cast.equalizer (vector_cont q (2*d) vx)
    ((hu.add hv).add (rv_cont V (m^2))) (funext hr)
  have h₂ := Rat.denseRange_cast.equalizer
    ((coeff_cont q (2*d) zx).sub (coeff_cont p (2*d) zy))
    ((((rwz_cont V (m^2)).add U.z.continuous).add (bracket_cont B hu hv)).add
      (bracket_cont B (hu.add hv) (rv_cont V (m^2)))) (funext hz)
  refine ⟨fun n i => (V.u i).coeff n,V.z.coeff,⟨U.u,U.z,U.hu,U.hz,
    fun t ht => (hS t ht).1,fun t ht => (hS t ht).2,?_,?_⟩⟩
  · intro t
    rw [← V.rv_eq]
    exact congrFun h₁ t
  · intro t
    rw [← V.rv_eq,← V.rwz_eq]
    exact congrFun h₂ t

end Chowla.Subdirect
end
end

-- Chowla.Lift.Coordinates
/-! # Polynomial lifting in a fixed number of horizontal coordinates -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} {d b : ℕ} {Q h T : ℝ}

def intPoly (d : ℕ) (a : ℕ → ℤ) : ℤ[X] := ∑ i ∈ range (d+1), mono i (a i)

theorem intPoly_degree (d : ℕ) (a : ℕ → ℤ) : (intPoly d a).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (mono_degree i (a i)).trans (Nat.le_of_lt_succ (mem_range.mp hi))

theorem intPoly_cast (d : ℕ) (a : ℕ → ℤ) :
    integerPart (intPoly d a) = series d (fun i => (a i:ℝ)) := by
  rw [integerPart,intPoly,← coe_mapRingHom,map_sum]
  simp [coe_mapRingHom,series,mono]

theorem intPoly_eval (d : ℕ) (a : ℕ → ℤ) (t : ℝ) :
    (integerPart (intPoly d a)).eval t = rightEval d a t := by
  rw [intPoly_cast,series_eval]
  rfl

theorem rightEval_of_coeff {p : ℤ[X]} (hp : p.natDegree ≤ d) (t : ℝ) :
    rightEval d p.coeff t = (integerPart p).eval t := by
  have h : (integerPart p).natDegree ≤ d := natDegree_map_le.trans hp
  have hc : (integerPart p).coeff = fun i => (p.coeff i:ℝ) := by
    ext i
    simp [integerPart]
  rw [← eval_of_coeff h,hc]
  rfl

def component (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) :=
  series d (fun j => v a j i)

theorem component_degree (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) :
    (component d v i a).natDegree ≤ d := series_degree _ _

theorem component_eval (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) (t : ℝ) :
    (component d v i a).eval t = vectorEval d (v a) t i := series_eval _ _ _

def inputCost (d : ℕ) := interpolation d * 2^d

theorem inputCost_ge (d : ℕ) : 1 ≤ inputCost d :=
  one_le_mul_of_one_le_of_one_le (interpolation_ge d) (one_le_pow₀ (by norm_num))

theorem floor_error (t : ℝ) : |t - (⌊t⌋ : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one t]

/-- A bounded real polynomial on the common window has small translated coefficients
at the integral basepoint. The extra power of two pays for the shift. -/
theorem horizontal_near {p : ℝ[X]} {r : ℤ[X]} {u : ℝ}
    (hq : 0 < Q) (hh : 2 ≤ h/Q) (hp : p.natDegree ≤ d) (hr : r.natDegree ≤ d)
    (he : ∀ t : ℝ, |t-u| ≤ h/Q → |b*p.eval t - (integerPart r).eval t| ≤ T^2)
    {i : ℕ} (hi : i ≤ d) :
    Near ((b:ℝ) * (taylor (⌊u⌋:ℝ) p).coeff i) (inputCost d * T^2 * (Q/h)^i) := by
  let g := C (b:ℝ)*p - integerPart r
  have hd : g.natDegree ≤ d := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans hp) (natDegree_map_le.trans hr))
  have h0 : 0 < h := by linarith [(le_div_iff₀ hq).mp hh]
  have hg (t : ℝ) (ht : |t-(⌊u⌋:ℝ)| ≤ h/Q/2) : |g.eval t| ≤ T^2 := by
    have hu : |t-u| ≤ h/Q := by
      apply (abs_sub_le _ (⌊u⌋:ℝ) _).trans
      rw [abs_sub_comm (⌊u⌋:ℝ)]
      linarith [floor_error u]
    simpa only [g,Polynomial.eval_sub,eval_mul,eval_C] using he t hu
  have hm := translated_bound hd (by positivity) hg hi
  unfold g at hm
  rw [map_sub,taylor_mul,taylor_C,coeff_sub,coeff_C_mul,integer_taylor] at hm
  refine ⟨(taylor ⌊u⌋ r).coeff i,?_⟩
  calc
    _ ≤ interpolation d * T^2 / (h/Q/2)^i := (le_div_iff₀ (by positivity)).mpr hm
    _ = (interpolation d * 2^i) * T^2 * (Q/h)^i := by
      rw [div_pow,div_pow,div_pow]
      field_simp
    _ ≤ _ := by
      have := zero_lt_one.trans_le (interpolation_ge d)
      unfold inputCost
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
          (by positivity)) (by positivity)) (by positivity)

variable [Fintype ι] {B : Bracket ι} {E : Edges α} {x : α → ℝ}
  {v : α → ℕ → ι → ℝ} {z : α → ℕ → ℝ}

theorem Raw.compatible (he : Raw B d b E x v z Q h T)
    (hq : 0 < Q) (hh : 2 ≤ h/Q) (hb : 0 < b) (hbt : (b:ℝ) ≤ T) (i : ι) :
    Compatible E x (component d v i) d b Q h (inputCost d * T^2) := by
  intro a l p q hp
  obtain ⟨c,D,⟨e⟩⟩ := he hp
  let u := h*x a/q
  refine ⟨⌊u⌋,?_,?_⟩
  · rw [abs_sub_comm]
    exact (floor_error u).trans (by linarith)
  intro j _ hj
  apply horizontal_near hq hh (edge_degree (component_degree d v i) _ _ _ _)
    (intPoly_degree d (fun j => c j i)) _ hj
  intro t ht
  rw [edge_eval,component_eval,component_eval,e.horizontal,intPoly_eval]
  simp only [Pi.add_apply,rightVector]
  have hT : 0 ≤ T := (Nat.cast_nonneg b).trans hbt
  calc
    _ = |(b:ℝ)*(e.e i).eval t| := by
      congr 1
      field_simp
      ring
    _ ≤ T^2 := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg b),sq]
      exact mul_le_mul hbt (e.esmall t ht i) (abs_nonneg _) hT

end

section

open Filter ErdosGRH Chowla.PrimeTwist

variable {ι α : Type*} {I : Finset ι} {P : Finset ℕ} {d b₀ i n j : ℕ}
  {Y Q h K M T L a c N : ℝ}
  {E : Edges α} {x : α → ℝ} {v : α → ℕ → ι → ℝ} {S : Finset α}

def Coord (p : α → ℝ[X]) (x : α → ℝ) (S : Finset α) (d : ℕ) (Y h K : ℝ) : Prop :=
  ∃ (b : ℕ) (τ : ℝ), 0 < b ∧ (b:ℝ) ≤ K ∧ |τ| ≤ K * Y^(d+1) ∧
    ∀ r ∈ S, Approx (p r) d b (h*x r) h τ K

def Coordinates (E : Edges α) (x : α → ℝ) (v : α → ℕ → ι → ℝ)
    (P : Finset ℕ) (I : Finset ι) (d : ℕ) (Y h K : ℝ) : Prop :=
  ∃ S : Finset α, Y * (P.card:ℝ)^2 / K ≤ countEdges E S S ∧
    ∀ i ∈ I, Coord (component d v i) x S d Y h K

theorem Coord.restrict {p : α → ℝ[X]} {S' : Finset α}
    (hC : Coord p x S d Y h K) (hy : 0 ≤ Y) (hK : K ≤ M) (hs : S' ⊆ S) :
    Coord p x S' d Y h M := by
  obtain ⟨b,τ,hb,hb',ht,h⟩ := hC
  refine ⟨b,τ,hb,hb'.trans hK,ht.trans (mul_le_mul_of_nonneg_right hK (by positivity)),?_⟩
  intro r hr
  obtain ⟨c,R,hR,he⟩ := h r (hs hr)
  exact ⟨c,R,hR,fun t ht => (he t ht).trans hK⟩

theorem add_coordinate [DecidableEq α] [DecidableEq ι] {i : ι} {K' : ℝ}
    (hy : 0 < Y) (hm : 0 < M) (hm' : M ≤ K') (hl : M*L ≤ K') (hK : K ≤ K')
    (hI : ∀ r ∈ I, Coord (component d v r) x S d Y h K)
    (hstep : Result (induced E S) x (component d v i) P d Y h L M) :
    Coordinates E x v P (insert i I) d Y h K' := by
  obtain ⟨V,b,τ,he,hb,hb',ht,hp⟩ := hstep
  rw [count_induced] at he
  refine ⟨V ∩ S,(div_le_div_of_nonneg_left (by positivity) hm hm').trans he,?_⟩
  intro r hr
  rcases mem_insert.mp hr with rfl | hr
  · refine ⟨b,τ,hb,hb'.trans hm',ht.trans
      (mul_le_mul_of_nonneg_right hl (by positivity)),?_⟩
    intro u hu
    obtain ⟨c,R,hR,hs⟩ := hp u (mem_inter.mp hu).1
    exact ⟨c,R,hR,fun t ht => (hs t ht).trans hl⟩
  exact (hI r hr).restrict hy.le hK inter_subset_right

theorem fixed_power (A : ℝ) : ∃ j : ℕ, ∀ T : ℝ, 2 ≤ T → A ≤ T^j := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt A (by norm_num : (1:ℝ)<2)
  exact ⟨j,fun _ ht => hj.le.trans (pow_le_pow_left₀ (by norm_num) ht j)⟩

theorem inverse_gap (hN : 1 ≤ N) (hT : 0 < T) (ht : T ≤ N^c) (hc : c * (n:ℝ) ≤ a) :
    N^(-a) ≤ 1/T^n := by
  have hN' := zero_lt_one.trans_le hN
  rw [Real.rpow_neg hN'.le,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_left₀ hT.le ht n).trans (by
    rw [← Real.rpow_mul_natCast hN'.le]
    exact Real.rpow_le_rpow_of_exponent_le hN hc)

/-- Any fixed cost in T fits into a single Q by choosing a smaller exponent. -/
theorem eventually_power (hGRH : DirichletLNonvanishingRightOfHalf)
    (j : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q →
    Q ^ 3 ≤ Y → ∀ T : ℝ, 2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c → A*T^j ≤ Q := by
  obtain ⟨hc,hc'⟩ := next_margin zero_lt_one j
  refine ⟨_,hc,?_⟩
  filter_upwards [eventually_scale hGRH,eventually_counts hGRH (eventually_afford hc' hA)]
    with Y hs hy
  intro Q hlo hup T ht ht'
  have hy' := hs Q hlo hup
  have hT : 0 < T := by linarith
  have h2 := hy Q hlo hup (1/T) Q (by positivity) hy'.qpos hy'.count (by
    rw [Real.rpow_neg hy'.npos.le,← one_div]
    exact one_div_le_one_div_of_le hT ht')
  rwa [one_div,inv_pow,div_inv_eq_mul] at h2

theorem power_lower (hT : 2 ≤ T) (hn : 0 < n) : T ≤ T^n := by
  simpa using pow_le_pow_right₀ (by linarith : 1 ≤ T) hn

theorem decrease_gap (hN : 1 ≤ N) (hc : c ≤ a) (ht : T ≤ N^c) :
    T ≤ N^a := ht.trans (Real.rpow_le_rpow_of_exponent_le hN hc)

theorem transition_size {A : ℝ}
    (hT : 2 ≤ T) (hA : A * inputCost d ≤ T^j) (ha : 0 < A)
    (i n : ℕ) :
    let M := A/(1/T^(i+1))^n
    let K := T^(i+j+(i+1)*n+2)
    0 < M ∧ M ≤ K ∧ M * (inputCost d*T^2) ≤ K ∧ T^i ≤ K := by
  have ht : 1 ≤ T := by linarith
  have h0 := zero_lt_one.trans_le ht
  let M := A/(1/T^(i+1))^n
  let K := T^(i+j+(i+1)*n+2)
  have hm : 0 < M := by unfold M; positivity
  have hl : 1 ≤ inputCost d * T^2 := one_le_mul_of_one_le_of_one_le
    (inputCost_ge d) (one_le_pow₀ ht)
  have hmk : M * (inputCost d * T^2) ≤ K := by
    unfold M K
    rw [one_div,inv_pow,div_inv_eq_mul,← pow_mul,pow_add T (i+j+(i+1)*n) 2,
      pow_add T (i+j) ((i+1)*n),
      pow_add T i j]
    calc
      _ = (A * inputCost d) * T^((i+1)*n) * T^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (hA.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))) (by positivity))
        (by positivity)
  exact ⟨hm,(le_mul_of_one_le_right hm.le hl).trans hmk,hmk,
    pow_le_pow_right₀ ht (by omega)⟩

theorem induced_density [Fintype α] [DecidableEq α]
    (hp : Positions E x P Y Q) (ht : 2 ≤ T)
    (he : Y * (P.card:ℝ)^2 / T^n ≤ countEdges E S S) :
    1 / T^(n+1) * (Fintype.card α:ℝ) * (P.card:ℝ)^2 ≤
      countEdges (induced E S) univ univ := by
  have h0 : 0 < T := by linarith
  have hsize : (Fintype.card α:ℝ) ≤ 2*Y := by simpa using hp.card_bound univ
  apply le_trans _ (next_density hsize (by positivity) he)
  have hm : 2 * T^n ≤ T^(n+1) := by
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  gcongr

theorem scale_height (hq : 1 ≤ Q) (hh : Q^20 ≤ h) (hL : L ≤ Q) :
    Q^5 * L ≤ h := by
  calc
    _ ≤ Q^5 * Q := mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hq) _)
    _ = Q^6 := by ring
    _ ≤ _ := (pow_le_pow_right₀ hq (show 6 ≤ 20 by decide)).trans hh

def Family.{u,v} (r d : ℕ) : Prop :=
  ∃ (j : ℕ) (a : ℝ), 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y →
      ∀ {α : Type u} {ι : Type v} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {v : α → ℕ → ι → ℝ} {h T : ℝ} {b₀ : ℕ}
        (I : Finset ι), I.card = r → Positions E x (dyadicPrimes Q) Y Q → Balanced E →
        2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^a → Q^20 ≤ h →
        Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ T →
        (∀ i : ι, Compatible E x (component d v i) d b₀ Q h (inputCost d*T^2)) →
        Coordinates E x v (dyadicPrimes Q) I d Y h (T^j)

universe u v

theorem family_zero (d : ℕ) : Family.{u,v} 0 d := by
  refine ⟨1,1,zero_lt_one,Eventually.of_forall ?_⟩
  intro Y Q _ _ α ι inst dec ne E x v h T b₀ I hI _ _ ht _ _ he _ _ _
  rw [Finset.card_eq_zero.mp hI]
  refine ⟨univ,?_,by simp⟩
  rw [pow_one,div_le_iff₀' (by linarith : 0 < T)]
  exact he

theorem family_step (hGRH : DirichletLNonvanishingRightOfHalf)
    {r : ℕ} (ih : Family.{u,v} r d) : Family.{u,v} (r+1) d := by
  obtain ⟨l,a,ha,hI⟩ := ih
  obtain ⟨A,n,b,hA,hb,hp⟩ := uniform_result.{u} hGRH d 1
  obtain ⟨j,hj⟩ := fixed_power (A*inputCost d)
  obtain ⟨c,hc,hcost⟩ := eventually_power hGRH 2
    (zero_lt_one.trans_le (inputCost_ge d))
  let e := min densityGap (b/((l+1:ℕ)+1:ℝ))
  have hgap := next_margin hb (l+1)
  let w := min a (min c e)
  refine ⟨l+j+(l+1)*n+2,w,lt_min ha (lt_min hc hgap.1),?_⟩
  filter_upwards [hI,hp,hcost,eventually_scale hGRH] with Y hprev hstep hpow hs
  intro Q hlo hup α ι inst dec ne E x v h T b₀ I hcard hpos hsym ht hT hh he h₀ h₀' hf
  classical
  have hN : (1:ℝ) ≤ (dyadicPrimes Q).card := by linarith [(hs Q hlo hup).n16]
  have hT' : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT'
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < I.card)
  have hc' : (I.erase i).card = r := by rw [card_erase_of_mem hi,hcard,Nat.add_sub_cancel]
  obtain ⟨S,hS,hcoord⟩ := hprev Q hlo hup (I.erase i) hc' hpos hsym ht
    (decrease_gap hN (show w ≤ a from min_le_left _ _) hT) hh he h₀ h₀' hf
  have hW : w ≤ min c e := min_le_right _ _
  have hL := hpow Q hlo hup T ht (decrease_gap hN (hW.trans (min_le_left _ _)) hT)
  have hδ := inverse_gap hN hT₀ (decrease_gap hN (hW.trans (min_le_right _ _)) hT)
    hgap.2.le
  have hδ' : 1/T^(l+1) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hT') (by positivity)
  have hden : (b₀:ℝ) ≤ 1/(1/T^(l+1))^1 := by
    rw [pow_one,one_div,one_div,inv_inv]
    exact h₀'.trans (power_lower ht (Nat.succ_pos _))
  have hcomp : Compatible (induced E S) x (component d v i) d b₀ Q h (inputCost d*T^2) :=
    fun {_ _ _ _} h => hf i (mem_induced.mp h).2.2
  have hresult := hstep Q hlo hup (hpos.sub (induced_le E S)) (hsym.induced S)
    (one_le_mul_of_one_le_of_one_le (inputCost_ge d) (one_le_pow₀ hT'))
    (scale_height hpos.hQ hh hL) hδ hδ' (induced_density hpos ht hS) h₀ hden
    (component_degree d v i) hcomp
  obtain ⟨hm,hm',hL',hk⟩ := transition_size ht (hj T ht) (zero_lt_one.trans_le hA) l n
  rw [← insert_erase hi]
  exact add_coordinate hpos.ypos hm hm' hL' hk hcoord hresult

theorem family (hGRH : DirichletLNonvanishingRightOfHalf)
    (r d : ℕ) : Family.{u,v} r d := by
  induction r with
  | zero => exact family_zero d
  | succ r ih => exact family_step hGRH ih

end

section

open Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} {Y Q h Z T M K τ x₀ : ℝ} {d b b₀ n r : ℕ}
  {p : ℝ[X]} {E : Edges α} {P : Finset ℕ} {x : α → ℝ} {v : α → ℕ → ι → ℝ}

def roundedPart (b n : ℕ) (c : ℝ) (R : ℤ[X]) (j : ℕ) : ℤ :=
  (C ⌊(b:ℝ)*c⌋).coeff j + ((b/n:ℕ):ℤ)*R.coeff j

theorem rounded_eval {R : ℤ[X]} (hd : R.natDegree ≤ d) (hn : 0 < n) (hbn : n ∣ b)
    (c t : ℝ) :
    rightEval d (roundedPart b n c R) t =
      (⌊(b:ℝ)*c⌋:ℝ) + b * ((integerPart R).eval t / n) := by
  unfold roundedPart
  rw [right_add,coefficient_clear hn hbn,rightEval_of_coeff hd,
    rightEval_of_coeff (p := C ⌊(b:ℝ)*c⌋) (by simp)]
  simp [integerPart]

theorem Approx.adjust (hp : Approx p d n (h*x₀) h τ M) (hd : p.natDegree ≤ d)
    (hh : 0 < h) (hz : 1 ≤ Z) (hy : 2*Z ≤ Y) (hx : Y ≤ x₀)
    (hn : 0 < n) (hbn : n ∣ b) (hm : 0 < M) (ht : |τ| ≤ M * Y^(d+1)) :
    ∃ R : ℕ → ℤ, ∀ t : ℝ, |t-h*x₀| ≤ Z*h →
      |(b:ℝ)*p.eval t - rightEval d R t - ((b:ℝ)*τ/Y)*Y * Real.log (t/(h*x₀))| ≤
        b * (windowFactor d Z * M) + 1 := by
  obtain ⟨c,R,hR,he⟩ := hp
  have h0 : 0 < Y := by linarith
  have he' (s : ℝ) (hs : |s-h*x₀| ≤ h) :
      |deviation (resid p c R n) τ (h*x₀) s| ≤ M := by
    rw [resid_formula]
    exact he s hs
  refine ⟨roundedPart b n c R,?_⟩
  intro t hlt
  have her := enlarge_error (resid_degree c n hd hR) hh hz hy hx hm ht he' hlt
  rw [rounded_eval hR hn hbn,div_mul_cancel₀ _ h0.ne']
  have hie : (b:ℝ)*p.eval t -
      ((⌊(b:ℝ)*c⌋:ℝ) + b * ((integerPart R).eval t / n)) -
      (b:ℝ)*τ * Real.log (t/(h*x₀)) =
      b * deviation (resid p c R n) τ (h*x₀) t + ((b:ℝ)*c-⌊(b:ℝ)*c⌋) := by
    rw [resid_formula]
    ring
  rw [hie]
  refine (abs_add_le _ _).trans (add_le_add ?_ (floor_error _))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left her (Nat.cast_nonneg _)

/-- The same integral polynomial subtraction works on every retained comparison. -/
def Aligned (E : Edges α) (P : Finset ℕ) (x : α → ℝ) (v : α → ℕ → ι → ℝ)
    (d b₀ : ℕ) (Y h Z K : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (R : α → ℕ → ι → ℤ) (W : ι → ℝ),
    0 < b ∧ (b:ℝ) ≤ K ∧ b₀ ∣ b ∧ Y * (P.card:ℝ)^2 ≤ K * countEdges E S S ∧
    (∀ i, |W i| ≤ K * Y^d) ∧ ∀ a ∈ S, ∀ t : ℝ, |t-h*x a| ≤ Z*h →
    ∀ i : ι, |vectorEval (2*d) (normalVector d b (v a) (R a)) t i -
      W i * Y * Real.log (t/(h*x a))| ≤ K

theorem common_denominator [Fintype ι] {n : ι → ℕ}
    (hb₀ : 0 < b₀) (hb₀' : (b₀:ℝ) ≤ T) (hn : ∀ i, 0 < n i)
    (hn' : ∀ i, (n i:ℝ) ≤ M) :
    ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ T * M^(Fintype.card ι) ∧ b₀ ∣ b ∧ ∀ i, n i ∣ b := by
  have ht := (Nat.cast_nonneg b₀).trans hb₀'
  refine ⟨b₀ * ∏ i, n i,Nat.mul_pos hb₀ (prod_pos fun i _ => hn i),?_,
    dvd_mul_right _ _,fun i => dvd_mul_of_dvd_right (dvd_prod_of_mem n (mem_univ i)) _⟩
  rw [Nat.cast_mul,Nat.cast_prod]
  refine mul_le_mul hb₀' ?_ (by positivity) ht
  simpa only [prod_const,card_univ] using
    (prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (n i))
      (fun i _ => hn' i))

theorem align_budget (hm : 1 ≤ M) (hz : 0 < Z)
    (hb : (b:ℝ) ≤ T * M^r) (hT : 1 ≤ T)
    (hk : (windowFactor d Z + 1) * (T * M^r * M) ≤ K) :
    M ≤ K ∧ (b:ℝ) ≤ K ∧ (b:ℝ)*M ≤ K ∧ b * (windowFactor d Z * M) + 1 ≤ K := by
  have hM := zero_lt_one.trans_le hm
  have h1 := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ (n := r) hm)
  have h2 := one_le_mul_of_one_le_of_one_le h1 hm
  have hw := window_pos d hz
  have h3 : T * M^r * M ≤ K :=
    (le_mul_of_one_le_left (zero_le_one.trans h2) (by linarith : 1 ≤ windowFactor d Z + 1)).trans hk
  refine ⟨(le_mul_of_one_le_left hM.le h1).trans h3,
    hb.trans ((le_mul_of_one_le_right (zero_le_one.trans h1) hm).trans h3),
    (mul_le_mul_of_nonneg_right hb hM.le).trans h3,?_⟩
  apply le_trans _ hk
  linarith only [h2,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ windowFactor d Z * M)]

theorem Coordinates.align [Fintype ι]
    (hc : Coordinates E x v P univ d Y h M) (hp : Positions E x P Y Q)
    (hh : 0 < h) (hz : 1 ≤ Z) (hy : 2*Z ≤ Y) (hm : 1 ≤ M)
    (hb₀ : 0 < b₀) (hb₀' : (b₀:ℝ) ≤ T) (ht : 1 ≤ T)
    (hk : (windowFactor d Z + 1) * (T * M^(Fintype.card ι) * M) ≤ K) :
    Aligned E P x v d b₀ Y h Z K := by
  obtain ⟨S,hS,hcoord⟩ := hc
  have hall : ∀ i, ∃ (n : ℕ) (τ : ℝ), 0 < n ∧ (n:ℝ) ≤ M ∧ |τ| ≤ M * Y^(d+1) ∧
      ∀ a ∈ S, Approx (component d v i a) d n (h*x a) h τ M :=
    fun i => hcoord i (mem_univ i)
  choose n τ hn hn' hτ ha using hall
  obtain ⟨b,hb,hb',hd,hd'⟩ := common_denominator hb₀ hb₀' hn hn'
  obtain ⟨hmk,hbk,hbmk,hb'k⟩ := align_budget hm (zero_lt_one.trans_le hz) hb' ht hk
  have hM := zero_lt_one.trans_le hm
  have hY := hp.ypos
  have hadj (a : α) (i : ι) : ∃ r : ℕ → ℤ, a ∈ S → ∀ t : ℝ, |t-h*x a| ≤ Z*h →
      |(b:ℝ)*(component d v i a).eval t - rightEval d r t -
        (b*τ i/Y)*Y*Real.log (t/(h*x a))| ≤ K := by
    by_cases h : a ∈ S
    · obtain ⟨r,hr⟩ := (ha i a h).adjust (component_degree _ _ _ _) hh hz hy
        (hp.scale a).1 (hn i) (hd' i) hM (hτ i)
      exact ⟨r,fun _ t ht => (hr t ht).trans hb'k⟩
    exact ⟨0,fun ha => (h ha).elim⟩
  choose r hr using hadj
  refine ⟨S,b,(fun a j i => r a i j),(fun i => b*τ i/Y),hb,hbk,hd,?_,?_,?_⟩
  · rw [div_le_iff₀' hM] at hS
    exact hS.trans (mul_le_mul_of_nonneg_right hmk (Nat.cast_nonneg _))
  · intro i
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg b),abs_of_pos hY,div_le_iff₀ hY]
    have h1 := mul_le_mul_of_nonneg_left (hτ i) (Nat.cast_nonneg b : (0:ℝ) ≤ b)
    rw [← mul_assoc] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hbmk (by positivity : 0 ≤ Y^(d+1))).trans_eq
      (by rw [pow_succ,mul_assoc]))
  intro a ha' t hlt i
  have hh' := hr a i ha' t hlt
  rw [component_eval] at hh'
  rw [normalVector_eval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,rightVector,Nat.cast_one,div_one]
  exact hh'

end

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Normalize
/-! # Horizontal normalization with polynomial losses -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter ErdosGRH Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} {Y Q h Z T K m w r₀ : ℝ} {d b b₀ p q A : ℕ}
  {E : Edges α} {P : Finset ℕ} {x : α → ℝ} {v : α → ℕ → ι → ℝ}
  {z : α → ℕ → ℝ} {W : ι → ℝ} {R : α → ℕ → ι → ℤ} {a l : α}

/-- A bounded integral polynomial on the comparison window is constant, even when
the center of the range of values is an arbitrary real number. -/
theorem right_constant {f : ℕ → ℤ}
    (hf : ∀ t : ℝ, |t-m| ≤ r₀ → |rightEval d f t - w| ≤ K)
    (hr : max 1 (interpolation d * K) < r₀) :
    ∀ t : ℝ, rightEval d f t = f 0 := by
  let g := series d (fun i => (f i:ℝ)) - C w
  have hg : g.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le (series_degree _ _) (by simp))
  have hc (i : ℕ) (hi : 0 < i) (hi' : i ≤ d) : ∃ z : ℤ, g.coeff i * (1:ℝ)^i = z := by
    refine ⟨f i,?_⟩
    rw [show g = _ from rfl,coeff_sub,series_coeff hi',coeff_C,ite_eq_right hi.ne',
      sub_zero,one_pow,mul_one]
  have hsmall (t : ℝ) (ht : |t-m| ≤ r₀) : |g.eval t| ≤ K := by
    rw [show g = _ from rfl,Polynomial.eval_sub,series_eval,eval_C]
    exact hf t ht
  have hdeg := const_of_clear hg zero_lt_one hc hsmall (by rwa [one_mul])
  intro t
  have h := congrArg (fun f : ℝ[X] => f.eval t) (eq_C_of_natDegree_le_zero hdeg.le)
  dsimp only [g] at h
  rw [Polynomial.eval_sub,series_eval,eval_C,eval_C,coeff_sub,series_coeff (Nat.zero_le _),
    coeff_C_zero] at h
  exact sub_left_inj.mp h

def moved (b b₀ p q : ℕ) (c L R : ℕ → ι → ℤ) (i : ι) (j : ℕ) :=
  clearHorizontal b b₀ c j i + stretch p R j i - stretch q L j i

theorem moved_eval (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d p q : ℕ) (c L R : ℕ → ι → ℤ) (i : ι) (t : ℝ) :
    rightEval d (moved b b₀ p q c L R i) t =
      ((b:ℝ) • rightVector d b₀ c t + rightVector d 1 R (p*t) -
        rightVector d 1 L (q*t)) i := by
  rw [← horizontal_clear hb₀ hd,← stretch_eval,← stretch_eval]
  rw [show moved b b₀ p q c L R i = fun j =>
    clearHorizontal b b₀ c j i + stretch p R j i - stretch q L j i by rfl,right_sub,right_add]
  simp only [rightVector,Pi.add_apply,Pi.sub_apply,Nat.cast_one,div_one]

variable [Fintype ι] {B : Bracket ι} {c : ℕ → ι → ℤ} {D : ℕ → ℤ}

theorem moved_value (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (e : RawEdge B d b₀ (v a) (v l) (z a) (z l) p q c D T m r₀)
    (R : α → ℕ → ι → ℤ) (i : ι) (t : ℝ) :
    rightEval d (moved b b₀ p q c (R a) (R l) i) t =
      vectorEval (2*d) (normalVector d b (v a) (R a)) (q*t) i -
      vectorEval (2*d) (normalVector d b (v l) (R l)) (p*t) i -
      b * (e.e i).eval t := by
  rw [moved_eval hb₀ hd,normalVector_eval,normalVector_eval,e.horizontal]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The two charts differ by a constant after dilation. Thus the adjusted right
factor, which has integral coefficients, is exactly constant on the horizontal space. -/
theorem moved_constant (hp : Positions E x P Y Q) (he : (p,q) ∈ E a l)
    (hh : 0 < h) (hy : 12 ≤ Y) (hz : 6 ≤ Z)
    (hb₀ : 0 < b₀) (hd : b₀ ∣ b) (hb : (b:ℝ) ≤ K)
    (e : RawEdge B d b₀ (v a) (v l) (z a) (z l) p q c D T (h*x a/q) (h/Q))
    (ha : ∀ t : ℝ, |t-h*x a| ≤ Z*h → ∀ i, |vectorEval (2*d)
      (normalVector d b (v a) (R a)) t i - W i * Y * Real.log (t/(h*x a))| ≤ K)
    (hl : ∀ t : ℝ, |t-h*x l| ≤ Z*h → ∀ i, |vectorEval (2*d)
      (normalVector d b (v l) (R l)) t i - W i * Y * Real.log (t/(h*x l))| ≤ K)
    (hr : max 1 (interpolation d * (2*K+K*T)) < h/Q) :
    ∃ C : ι → ℤ, ∀ t : ℝ, (b:ℝ) • rightVector d b₀ c t + rightVector d 1 (R l) (p*t)
      - rightVector d 1 (R a) (q*t) = fun i => (C i:ℝ) := by
  let f := moved b b₀ p q c (R a) (R l)
  refine ⟨fun i => f i 0,?_⟩
  intro t
  funext i
  rw [← moved_eval hb₀ hd]
  apply right_constant (w := W i * Y * Real.log (q*x l/(p*x a))) (m := h*x a/q) _ hr
  intro u hu
  have hm : |h*x a/q - h*x a/q| ≤ h/Q := by
    rw [sub_self,abs_zero]
    exact (div_pos hh hp.qpos).le
  obtain ⟨h₁,h₂⟩ := two_centers hp he hh hm hu
  have ha' := ha _ (h₁.trans (mul_le_mul_of_nonneg_right hz hh.le)) i
  have hl' := hl _ (h₂.trans (mul_le_mul_of_nonneg_right hz hh.le)) i
  have he' : |(b:ℝ) * (e.e i).eval u| ≤ K*T := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hb (e.esmall u hu i) (abs_nonneg _) ((Nat.cast_nonneg b).trans hb)
  rw [moved_value hb₀ hd e,← dilated_logs hp he hy hh h₁,mul_sub]
  apply (le_of_eq _).trans ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans ((add_le_add ha' hl').trans_eq (two_mul K).symm)) he'))
  congr 1
  ring

theorem window_height (hq : 16 ≤ Q) (hh : Q^20 ≤ h) :
    Q^4 ≤ h/Q := by
  have h1 : 1 ≤ Q := by linarith
  rw [le_div_iff₀ (by linarith : 0 < Q),← pow_succ]
  exact (pow_le_pow_right₀ h1 (show 5 ≤ 20 by decide)).trans hh

theorem rigid_height (hq : 16 ≤ Q) (hh : Q^20 ≤ h)
    (hi : interpolation d ≤ Q) (hk : K ≤ Q) (ht : T ≤ K) (ht' : 2 ≤ T) :
    max 1 (interpolation d * (2*K+K*T)) < h/Q := by
  have hq' : 0 < Q := by linarith
  have h1 : 1 < Q := by linarith
  have h2 : 2*K+K*T ≤ 2*Q^2 := by
    have h := mul_le_mul hk (ht.trans hk) (by linarith) hq'.le
    nlinarith
  apply lt_of_lt_of_le _ (window_height hq hh)
  apply max_lt (one_lt_pow₀ h1 (by decide))
  apply lt_of_le_of_lt (mul_le_mul hi h2 (by nlinarith) hq'.le)
  have h3 : 2 * Q^3 < Q * Q^3 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith

def chartRadius (A : ℕ) : ℝ := 4 * ((A+3:ℕ):ℝ)

theorem chartRadius_ge (A : ℕ) : 6 ≤ chartRadius A := by
  unfold chartRadius
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) A]

omit [Fintype ι] in
theorem chart_control {x₀ : ℝ} {v₀ : ℕ → ι → ℝ} {M : ℝ}
    (hy : 0 < Y) (hx : Y ≤ x₀) (hx' : x₀ ≤ 2*Y) (hh : 0 < h)
    (hZ : 2*chartRadius A ≤ Y) (hk : K ≤ M)
    (he : ∀ t : ℝ, |t-h*x₀| ≤ chartRadius A * h → ∀ i,
      |vectorEval d v₀ t i - W i * Y * Real.log (t/(h*x₀))| ≤ K) :
    HorizontalControl W d A M h Y x₀ v₀ := by
  intro u hu i
  have hx₀ := hy.trans_le hx
  have hz : ((A+3:ℕ):ℝ) ≤ Y := by unfold chartRadius at hZ; linarith
  have he' := he _ (chartPoint_window hy hx₀ hx' hh hu hz) i
  have hlog : Real.log (chartPoint h x₀ Y u / (h*x₀)) = u/Y := by
    rw [chartPoint,mul_div_cancel_left₀ _ (by positivity),Real.log_exp]
  rw [hlog,show W i * Y * (u/Y) = u * W i by field_simp] at he'
  exact he'.trans hk

theorem Aligned.normalize (ha : Aligned E (dyadicPrimes Q) x v d b₀ Y h (chartRadius A) K)
    (hp : Positions E x (dyadicPrimes Q) Y Q) (hs : Scale Y Q (dyadicPrimes Q).card)
    (hb₀ : 0 < b₀) (ht : 2 ≤ T) (htk : T ≤ K) (hk : K ≤ Q)
    (hz : 2*chartRadius A ≤ Y) (hi : interpolation d ≤ Q)
    (hh : Q^20 ≤ h) (hr : Raw B d b₀ E x v z Q h T) :
    Normalized B d A b₀ E x v z Y Q h (K^2*T) := by
  obtain ⟨S,b,R,W,hb,hb',hd,hS,hW,hf⟩ := ha
  have hq := hp.qpos
  have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
  have ht₀ : 0 ≤ T := by linarith
  have hk₀ : 1 ≤ K := by linarith
  have hbig : K ≤ K^2*T := (le_self_pow₀ hk₀ (show 2 ≠ 0 by decide)).trans
    (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  refine ⟨S,b,R,W,hb,hb'.trans hbig,hd,hS.trans ?_,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right hbig (by unfold countEdges; positivity)
  · intro i
    have h : K ≤ Y^3 := (hk.trans hs.upper).trans (le_self_pow₀ hp.hY (by decide))
    rw [pow_add,mul_comm]
    exact (hW i).trans (mul_le_mul_of_nonneg_right h (pow_nonneg hp.ypos.le _))
  · intro i hi
    exact chart_control hp.ypos (hp.scale i).1 (hp.scale i).2 hh' hz hbig (hf i hi)
  intro i j p q h₁ h₂ he
  obtain ⟨c,D,⟨e⟩⟩ := hr he
  have hrigid := rigid_height hs.q16 hh hi hk htk ht
  obtain ⟨C,hC⟩ := moved_constant hp he hh' (by linarith [hs.y16]) (chartRadius_ge A)
    hb₀ hd hb' e (hf i h₁) (hf j h₂) hrigid
  obtain ⟨D',⟨e'⟩⟩ := e.normalize hb₀ hb hd ht₀ (R i) (R j) C hC
  have hle := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg b) hb' 2) ht₀
  refine ⟨C,D',⟨e'.e,e'.g,e'.edeg,e'.gdeg,?_,?_,e'.horizontal,e'.central⟩⟩
  · exact fun t ht i => (e'.esmall t ht i).trans hle
  exact fun t ht => (e'.gsmall t ht).trans hle

universe u v

/-- Horizontal normalization with a uniform cost and no replacement edges.
The exponent depends only on the horizontal dimension, degree and chart radius. -/
theorem normalization (hGRH : DirichletLNonvanishingRightOfHalf) (r d A : ℕ) :
    Normalization.{u,v} r d A := by
  obtain ⟨n,a,ha,hfamily⟩ := family.{u,v} hGRH r d
  obtain ⟨j,hj⟩ := fixed_power (windowFactor d (chartRadius A) + 1)
  let m := j + (1+n*r+n)
  have hm : 0 < m := by unfold m; omega
  obtain ⟨c,hc,hpow⟩ := eventually_power hGRH m zero_lt_one
  refine ⟨m*2+1,min a c,Nat.succ_pos _,lt_min ha hc,?_⟩
  filter_upwards [hfamily,hpow,eventually_scale hGRH,eventually_ge_atTop (2*chartRadius A),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (interpolation d))]
    with Y hf hp hs hz hi
  intro Q hlo hup α ι fin inst dec ne B b₀ E x v z h T hr hpos hsym ht hT hh he hb₀ hb₀' hraw
  have hsc := hs Q hlo hup
  have hN : (1:ℝ) ≤ (dyadicPrimes Q).card := by linarith [hsc.n16]
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT₁
  have hQ := hpos.qpos
  have h₀ : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hK : T^m ≤ Q := by
    simpa only [one_mul] using hp Q hlo hup T ht (decrease_gap hN (min_le_right _ _) hT)
  have hwidth : 2 ≤ h/Q := (show (2:ℝ) ≤ Q by linarith [hsc.q16]).trans
    ((le_self_pow₀ hpos.hQ (show 4 ≠ 0 by decide)).trans (window_height hsc.q16 hh))
  have hcoord := hf Q hlo hup univ (card_univ.trans hr) hpos hsym ht
    (decrease_gap hN (min_le_left _ _) hT) hh he hb₀ hb₀'
    (hraw.compatible hQ hwidth hb₀ hb₀')
  have hcost : (windowFactor d (chartRadius A) + 1) * (T * (T^n)^(Fintype.card ι) * T^n)
      ≤ T^m := by
    rw [hr,← pow_mul]
    unfold m
    rw [pow_add T j (1+n*r+n),pow_add T (1+n*r) n,pow_add T 1 (n*r),pow_one]
    exact mul_le_mul_of_nonneg_right (hj T ht) (by positivity)
  have halign := hcoord.align hpos h₀ (by linarith [chartRadius_ge A]) hz (one_le_pow₀ hT₁)
    hb₀ hb₀' hT₁ hcost
  rw [pow_succ,pow_mul]
  exact halign.normalize hpos hsc hb₀ ht (power_lower ht hm) hK hz (hi.trans hsc.log_q)
    hh hraw

end Poly
end
end Chowla.Lift
end
