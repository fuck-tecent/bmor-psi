import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorContrP3

namespace GoldbachAppendixC.Pure

open Finset ChowlaRMC ChowlaRUON Classical
noncomputable section
local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

variable {R C : Type*} [Fintype R] [Fintype C]

set_option maxHeartbeats 1600000 in
/-- The columns shared by two split rows; the diagonal is included. -/
def common (live : R → C → Prop) (i j : R) : ℕ :=
  (univ.filter fun c => live i c ∧ live j c).card

set_option maxHeartbeats 1600000 in
def forkCount (live : R → C → Prop) (i : R) : ℕ := ∑ j, common live i j

omit [Fintype R] in
set_option maxHeartbeats 1600000 in
private theorem common_symm (live : R → C → Prop) (i j : R) :
    common live i j = common live j i := by simp [common, and_comm]

set_option maxHeartbeats 1600000 in
private def mark (live : R → C → Prop) (i : R) (c : C) : ℝ := if live i c then 1 else 0

omit [Fintype R] in
set_option maxHeartbeats 1600000 in
private theorem mark_pair (live : R → C → Prop) (i j : R) :
    ∑ c, mark live i c * mark live j c = (common live i j : ℝ) := by
  classical
  have eq : (common live i j : ℝ) = ∑ _c ∈ univ.filter (fun c => live i c ∧ live j c), (1:ℝ) := by
    simp [common]
  rw [eq, Finset.sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases hi : live i c <;> by_cases hj : live j c <;> simp [mark, hi, hj]

set_option maxHeartbeats 1600000 in
/-- Square of the norm of the transpose on a real vector, as a quadratic form. -/
private theorem gram_energy (live : R → C → Prop) (f : R → ℝ) :
    ∑ c, (∑ i, mark live i c * f i)^2 =
    ∑ i, ∑ j, (common live i j : ℝ) * f i * f j := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mark_pair, Finset.sum_mul, Finset.sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)

set_option maxHeartbeats 1600000 in
private theorem gram_bound (live : R → C → Prop) (f : R → ℝ) {G : ℝ}
    (hf : ∀ i, (forkCount live i : ℝ) ≤ G) :
    ∑ c, (∑ i, mark live i c * f i)^2 ≤ G * ∑ i, (f i)^2 := by
  let q (i j : R) := (common live i j : ℝ)
  have hsym (i j : R) : q i j = q j i := by simp only [q, common_symm live i j]
  have hx : (∑ i, ∑ j, q i j * (f i)^2) ≤ G * ∑ i, (f i)^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [q, forkCount, Nat.cast_sum] using hf i) (sq_nonneg _)
  have hy : (∑ i, ∑ j, q i j * (f j)^2) ≤ G * ∑ i, (f i)^2 := by
    rw [sum_comm]
    simpa only [hsym] using hx
  rw [gram_energy]
  change (∑ i, ∑ j, q i j * f i * f j) ≤ _
  have h : 2 * (∑ i, ∑ j, q i j * f i * f j) ≤
      (∑ i, ∑ j, q i j * (f i)^2) + ∑ i, ∑ j, q i j * (f j)^2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hq : 0 ≤ q i j := Nat.cast_nonneg _
    nlinarith [mul_nonneg hq (sq_nonneg (f i - f j))]
  linarith

set_option maxHeartbeats 1600000 in
theorem fork_bilinear (live : R → C → Prop) (f : R → ℝ) (g : C → ℝ) {G : ℝ}
    (hG : 0 ≤ G) (hf : ∀ i, (forkCount live i : ℝ) ≤ G) :
    (∑ i, ∑ c, if live i c then f i * g c else 0) ≤
      Real.sqrt G * Real.sqrt (∑ i, (f i)^2) * Real.sqrt (∑ c, (g c)^2) := by
  have he : (∑ i, ∑ c, if live i c then f i * g c else 0) =
      ∑ c, (∑ i, mark live i c * f i) * g c := by
    rw [sum_comm]
    simp only [Finset.sum_mul]
    refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
    by_cases h : live i c <;> simp [mark, h]
  rw [he]
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul hG]
  exact Real.sqrt_le_sqrt (gram_bound live f hf)

abbrev SplitRow (P : KcThm26.CM.MomentParams) :=
  (x : P.Space) × ↥(P.cofactors x.1.val.2)

set_option maxHeartbeats 1600000 in
private def divisor (P : KcThm26.CM.MomentParams) (x y : P.Space) : ℕ :=
  x.1.val.2.gcd y.1.val.2

set_option maxHeartbeats 1600000 in
/-- A storage row is split at the actual shared divisor, independently of the memory cutoff. -/
def splitLive (P : KcThm26.CM.MomentParams) (Q : P.Space → P.Space → Prop)
    (r : SplitRow P) (y : P.Space) : Prop := Q r.1 y ∧ divisor P r.1 y = r.2.val

set_option maxHeartbeats 1600000 in
theorem storage_incidence (P : KcThm26.CM.MomentParams) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (Q : P.Space → P.Space → Prop) (ha : ∀ x y, Q x y → P.allowed x.1.val y.1.val)
    (f g : P.Space → ℝ) {G : ℝ} (hG : 0 ≤ G) (hf : ∀ r, (forkCount (splitLive P Q) r : ℝ) ≤ G) :
    (∑ x, ∑ y, if Q x y then f x * g y else 0) ≤
      Real.sqrt G * Real.sqrt (P.slotNumber : ℝ) *
      Real.sqrt (∑ x, (f x)^2) * Real.sqrt (∑ y, (g y)^2) := by
  classical
  have he : (∑ r : SplitRow P, ∑ y, if splitLive P Q r y then f r.1 * g y else 0) =
      ∑ x, ∑ y, if Q x y then f x * g y else 0 := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : Q x y
    · have hd : divisor P x y ∈ P.cofactors x.1.val.2 := (P.admissible_divisor x.1.property (ha x y h)).2
      let d : ↥(P.cofactors x.1.val.2) := ⟨divisor P x y, hd⟩
      rw [sum_eq_single d, ite_eq_left h]
      · simp [splitLive, d, h]
      · intro b _ hb
        have hne : divisor P x y ≠ b.val := fun eq => hb (Subtype.ext eq.symm)
        simp [splitLive, hne]
      · simp
    · simp [splitLive, h]
  have hrep : (∑ r : SplitRow P, f r.1 ^ 2) ≤ (P.slotNumber : ℝ) * ∑ x, f x ^ 2 := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast P.cofactors_card hH hJ x.1.property
  rw [← he]
  refine (fork_bilinear (splitLive P Q) (fun r => f r.1) g hG hf).trans ?_
  have hs := Real.sqrt_le_sqrt hrep
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hs
  rw [mul_assoc (Real.sqrt G) (Real.sqrt (P.slotNumber : ℝ))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 1600000 in
def raw (P : KcThm26.CM.MomentParams) (m : ℕ) := P.kernelMatrix (rawKernel P.ψ P.Y) m

set_option maxHeartbeats 1600000 in
/-- Store each departing prime on its source position's actual projective line. -/
def storeMemory (P : KcThm26.CM.MomentParams) (x : P.Space) (d : ℕ) : P.Memory :=
  fun q => if q.val ∣ x.1.val.2 ∧ ¬q.val ∣ d then P.flag x.1.val q else x.2 q

set_option maxHeartbeats 1600000 in
def pureMask (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (x y : P.Space) : Prop := keep x ∧ keep y ∧ P.allowed x.1.val y.1.val ∧
  P.returnIndices x.1.val x.2 y.1.val = ∅ ∧ P.returnIndices y.1.val y.2 x.1.val = P.Jp ∧
  raw P m x y ≠ 0

set_option maxHeartbeats 1600000 in
/-- In a genuine forward storage edge there are no forward returns and all reverse
returns occur. The free endpoint predicate is used for the strongly-good cutoff. -/
def liveStorage (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (x y : P.Space) : Prop := pureMask P m keep x y ∧ y.2 = storeMemory P x (divisor P x y)

set_option maxHeartbeats 1600000 in
theorem terminal_memory (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) {y : P.Space} (h : splitLive P (liveStorage P m keep) r y) :
    y.2 = storeMemory P r.1 r.2.val := by rw [← h.2]; exact h.1.2

set_option maxHeartbeats 1600000 in
private theorem raw_entry (P : KcThm26.CM.MomentParams) (m : ℕ) (x y : P.Space)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hD : 1 ≤ P.D)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hV : 0 < KcThm26.CM.VV P.lam P.H P.Jp) (ha : P.allowed x.1.val y.1.val) :
    ‖raw P m x y‖ ≤ P.scalarFactor *
      (3 ^ P.k / (P.partProd x.1.val y.1.val (P.Jp \ P.returnIndices x.1.val x.2 y.1.val) : ℝ)) := by
  have ht := (Finset.single_le_sum (f := fun t => |P.lineTransition x.1.val x.2 y.1.val t|)
    (fun t _ => abs_nonneg _) (mem_univ y.2)).trans
    (P.basic_row_weight hH hJ x.1.property y.1.property ha x.2)
  have hp := P.prefactor_norm ha hD hη hV
  have hker (u : ℤ) (a b : ℕ) : ‖rawKernel P.ψ P.Y u a b‖ ≤ 1 := by
    unfold rawKernel
    split
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ _).1]; exact (hψ _).2
    · simp
  unfold raw KcThm26.CM.MomentParams.kernelMatrix
  dsimp only
  split
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul _ ht (abs_nonneg _) (P.factor_nonneg hV)
    rw [Complex.norm_real, Real.norm_eq_abs] at hp
    simpa only [mul_one] using mul_le_mul hp (hker _ _ _) (norm_nonneg _) (P.factor_nonneg hV)
  · simp only [norm_zero]
    exact mul_nonneg (P.factor_nonneg hV) (by positivity)

set_option maxHeartbeats 1600000 in
private theorem live_normalized (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (x y : P.Space) (h : liveStorage P m keep x y) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hD : 1 ≤ P.D) (hY : 1 ≤ P.Y)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hψeven : ∀ t, P.ψ (-t) = P.ψ t) (hV : 0 < KcThm26.CM.VV P.lam P.H P.Jp) :
    P.weight x * ‖raw P m x y‖ ≤
    (P.scalarFactor * 3 ^ P.k / Real.sqrt (P.Y:ℝ)) * Real.sqrt (P.weight x) * Real.sqrt (P.weight y) := by
  obtain ⟨⟨_, _, ha, hno, hall, _⟩, _⟩ := h
  let a := KcThm26.CM.MomentParams.incoming x.1.val y.1.val
  have he : P.partProd x.1.val y.1.val P.Jp = a :=
    (KcThm26.CM.factors_spec (P.allowed_arithmetic hH x.1.property y.1.property ha).1).2.symm
  have haY : P.Y ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha.2.1).1).1
  have hy : 0 < (P.Y:ℝ) := by exact_mod_cast hY
  have hc : 0 ≤ P.scalarFactor * 3 ^ P.k := mul_nonneg (P.factor_nonneg hV) (by positivity)
  have hfor := raw_entry P m x y hH hJ hD hη hψ hV ha
  rw [hno, Finset.sdiff_empty, he, ← mul_div_assoc] at hfor
  have hfor' := hfor.trans (div_le_div_of_nonneg_left hc hy (by exact_mod_cast haY))
  have hrev := raw_entry P m y x hH hJ hD hη hψ hV (P.allowed_symm ha)
  simp only [hall, Finset.sdiff_self, KcThm26.CM.MomentParams.partProd, prod_empty, Nat.cast_one, div_one] at hrev
  have hbalance : P.weight x * ‖raw P m x y‖ = P.weight y * ‖raw P m y x‖ :=
    P.kernel_balance (raw_symmetry hψeven P.Y) m x y
  have hs : (P.weight x * ‖raw P m x y‖)^2 =
      (P.weight x * P.weight y) * (‖raw P m x y‖ * ‖raw P m y x‖) := by
    rw [sq]
    nth_rw 2 [hbalance]
    ring
  apply (sq_le_sq₀ (mul_nonneg (P.weight_nonneg _) (norm_nonneg _)) (by positivity)).mp
  rw [hs, mul_pow, mul_pow, div_pow, Real.sq_sqrt hy.le,
    Real.sq_sqrt (P.weight_nonneg _), Real.sq_sqrt (P.weight_nonneg _)]
  calc _ ≤ (P.weight x * P.weight y) *
          ((P.scalarFactor * 3 ^ P.k / (P.Y : ℝ)) * (P.scalarFactor * 3 ^ P.k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hfor' hrev (norm_nonneg _) (div_nonneg hc hy.le))
          (mul_nonneg (P.weight_nonneg _) (P.weight_nonneg _))
       _ = _ := by ring

set_option maxHeartbeats 1600000 in
private theorem dominated {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (Q : ι → ι → Prop) (K : ι → ι → ℂ) (z : ι → ι → ℂ) (hz : ∀ i j, ‖z i j‖ ≤ 1)
    {A W : ℝ} (hA : 0 ≤ A)
    (hentry : ∀ i j, Q i j → μ i * ‖K i j‖ ≤ A * Real.sqrt (μ i) * Real.sqrt (μ j))
    (hinc : ∀ f g : ι → ℝ, (∑ i, ∑ j, if Q i j then f i*g j else 0) ≤
      W * Real.sqrt (∑ i, f i^2) * Real.sqrt (∑ j, g j^2)) :
    weightedBound μ (fun i j => if Q i j then K i j * z i j else 0) (A*W) := by
  intro x y
  let lift (v : ι → ℂ) (i : ι) := Real.sqrt (μ i) * ‖v i‖
  have hs (v : ι → ℂ) : (∑ i, lift v i ^ 2) = energy μ v := by
    simp only [lift, mul_pow, Real.sq_sqrt (hμ _), energy]
  rw [pairing_double_sum]
  calc _ ≤ ∑ i, ∑ j, ‖(μ i : ℂ) * (star (x i) * (if Q i j then K i j * z i j else 0) * y j)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
       _ ≤ A * ∑ i, ∑ j, if Q i j then lift x i * lift y j else 0 := by
        simp only [Finset.mul_sum]
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases h : Q i j
        · simp only [ite_eq_left h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ i), norm_star]
          calc _ = (‖x i‖ * ‖y j‖) * ((μ i * ‖K i j‖) * ‖z i j‖) := by ring
               _ ≤ (‖x i‖ * ‖y j‖) * ((A * Real.sqrt (μ i) * Real.sqrt (μ j)) * 1) := by
                 apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                 exact mul_le_mul (hentry i j h) (hz i j) (norm_nonneg _) (by positivity)
               _ = _ := by dsimp [lift]; ring
        · simp [h]
       _ ≤ A * (W * Real.sqrt (∑ i, lift x i ^ 2) * Real.sqrt (∑ j, lift y j ^ 2)) :=
        mul_le_mul_of_nonneg_left (hinc _ _) hA
       _ = _ := by rw [hs, hs]; unfold length₂; ring

set_option maxHeartbeats 1600000 in
def store (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (z : P.Space → P.Space → ℂ) (x y : P.Space) : ℂ :=
  if liveStorage P m keep x y then raw P m x y * z x y else 0

set_option maxHeartbeats 1600000 in
def retrieve (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (z : P.Space → P.Space → ℂ) (x y : P.Space) : ℂ :=
  if liveStorage P m keep y x then raw P m x y * z x y else 0

set_option maxHeartbeats 1600000 in
/-- The project's lineStep uses a centered line indicator. Its nonzero off-line
entries are a separate error component; they are excluded from geometric fork counts. -/
def offLine (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (x y : P.Space) : Prop := pureMask P m keep x y ∧ y.2 ≠ storeMemory P x (divisor P x y)

set_option maxHeartbeats 1600000 in
theorem pure_split (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (z : P.Space → P.Space → ℂ) (x y : P.Space) :
    (if pureMask P m keep x y then raw P m x y * z x y else 0) =
      store P m keep z x y + (if offLine P m keep x y then raw P m x y * z x y else 0) ∧
    (if pureMask P m keep y x then raw P m x y * z x y else 0) =
      retrieve P m keep z x y + (if offLine P m keep y x then raw P m x y * z x y else 0) := by
  constructor
  · by_cases h : y.2 = storeMemory P x (divisor P x y) <;> simp [store, offLine, liveStorage, h]
  · by_cases h : x.2 = storeMemory P y (divisor P y x) <;> simp [retrieve, offLine, liveStorage, h]

set_option maxHeartbeats 1600000 in
/-- Equations (C.3)--(C.6) on the repo's raw kernel. The input is the number of
actual common-column forks, with strongly-good states selected by `keep`. -/
theorem pure_from_forks (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hD : 1 ≤ P.D) (hY : 1 ≤ P.Y)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hψeven : ∀ t, P.ψ (-t) = P.ψ t) (hV : 0 < KcThm26.CM.VV P.lam P.H P.Jp)
    {G : ℝ} (hG : 0 ≤ G) (hcount : ∀ r, (forkCount (splitLive P (liveStorage P m keep)) r : ℝ) ≤ G)
    (z : P.Space → P.Space → ℂ) (hz : ∀ i j, ‖z i j‖ ≤ 1) :
    let B := (P.scalarFactor * 3 ^ P.k / Real.sqrt (P.Y:ℝ)) *
      (Real.sqrt G * Real.sqrt (P.slotNumber:ℝ))
    weightedBound P.weight (store P m keep z) B ∧ weightedBound P.weight (retrieve P m keep z) B := by
  dsimp only
  have hA : 0 ≤ P.scalarFactor * 3 ^ P.k / Real.sqrt (P.Y:ℝ) :=
    div_nonneg (mul_nonneg (P.factor_nonneg hV) (by positivity)) (Real.sqrt_nonneg _)
  have hinc := storage_incidence P hH hJ (liveStorage P m keep) (fun _ _ h => h.1.2.2.1)
  have hw x y := live_normalized P m keep x y
  constructor
  · apply dominated P.weight P.weight_nonneg (liveStorage P m keep) (raw P m) z hz hA
    · exact fun i j h => hw i j h hH hJ hD hY hη hψ hψeven hV
    · exact fun f g => hinc f g hG hcount
  · apply dominated P.weight P.weight_nonneg (fun i j => liveStorage P m keep j i) (raw P m) z hz hA
    · intro i j h
      have hb : P.weight i * ‖raw P m i j‖ = P.weight j * ‖raw P m j i‖ :=
        P.kernel_balance (raw_symmetry hψeven P.Y) m i j
      rw [hb, mul_right_comm]
      exact hw j i h hH hJ hD hY hη hψ hψeven hV
    · intro f g
      rw [sum_comm, mul_right_comm]
      simpa only [mul_comm (f _) (g _)] using hinc g f hG hcount

set_option maxHeartbeats 1600000 in
theorem pure_seven (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hk : P.k = 7) (hD : 1 ≤ P.D) (hY : 1 ≤ P.Y)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hψeven : ∀ t, P.ψ (-t) = P.ψ t)
    (hv : ∀ j ∈ P.Jp, (1:ℝ)/30 ≤ KcThm26.CM.Vj P.lam P.H j)
    {L K : ℝ} (hL : 1 ≤ L) (hJlow : L ^ (98/100:ℝ) ≤ (P.Jn:ℝ)+1) (hK : 0 ≤ K)
    (hcount : ∀ r, (forkCount (splitLive P (liveStorage P m keep)) r : ℝ) ≤ K * P.Y)
    (z : P.Space → P.Space → ℂ) (hz : ∀ i j, ‖z i j‖ ≤ 1) :
    let B := 90 ^ 7 * Real.sqrt K * L ^ (-(343/100:ℝ))
    weightedBound P.weight (store P m keep z) B ∧ weightedBound P.weight (retrieve P m keep z) B := by
  have hVlow := KcThm26.CM.VV_lower (hJ.trans hk) hv
  let V := KcThm26.CM.VV P.lam P.H P.Jp
  have hV : 0 < V := lt_of_lt_of_le (by norm_num) hVlow
  have hVi : 1 / V ≤ 30^7 := by
    apply (div_le_iff₀ hV).mpr
    dsimp [V]; linarith only [hVlow]
  have hy : 0 < (P.Y:ℝ) := by exact_mod_cast hY
  have hS : 0 < (P.slotNumber:ℝ) := by
    unfold KcThm26.CM.MomentParams.slotNumber; positivity
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hslow : L ^ (343/100 : ℝ) ≤ Real.sqrt (P.slotNumber:ℝ) := by
    rw [KcThm26.CM.MomentParams.slotNumber, hk, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    calc L ^ (343/100 : ℝ) = (L ^ (98/100:ℝ)) ^ ((7:ℝ) * (1/2)) := by
           rw [← Real.rpow_mul hLpos.le]; norm_num
         _ ≤ _ := Real.rpow_le_rpow (by positivity) hJlow (by norm_num)
  have h := pure_from_forks P m keep hH hJ hD hY hη hψ hψeven hV (mul_nonneg hK hy.le) hcount z hz
  dsimp only at h ⊢
  have hb : (P.scalarFactor * 3 ^ P.k / Real.sqrt (P.Y:ℝ)) *
      (Real.sqrt (K * (P.Y:ℝ)) * Real.sqrt (P.slotNumber:ℝ)) ≤
      90 ^ 7 * Real.sqrt K * L ^ (-(343/100:ℝ)) := by
    rw [Real.sqrt_mul hK, KcThm26.CM.MomentParams.scalarFactor, hk]
    change (1 / ((P.slotNumber:ℝ) * V) * 3^7 / _) * _ ≤ _
    have hs := Real.sq_sqrt hS.le
    have hr := Real.sqrt_pos.mpr hS
    have hyr := Real.sqrt_pos.mpr hy
    have he : (1 / ((P.slotNumber:ℝ) * V) * 3^7 / Real.sqrt (P.Y:ℝ)) *
        ((Real.sqrt K * Real.sqrt (P.Y:ℝ)) * Real.sqrt (P.slotNumber:ℝ)) =
        (3^7 * Real.sqrt K) * (1 / V) / Real.sqrt (P.slotNumber:ℝ) := by
      field_simp; rw [hs]; ring
    rw [he, Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
    refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hLpos _) hslow
    calc _ ≤ (3^7 * Real.sqrt K) * 30^7 := mul_le_mul_of_nonneg_left hVi (by positivity)
         _ = _ := by ring
  exact ⟨P.weighted_bound_mono _ h.1 hb, P.weighted_bound_mono _ h.2 hb⟩

abbrev Fork (live : R → C → Prop) (r : R) :=
  (j : R) × ↥(univ.filter fun c => live r c ∧ live j c)

set_option maxHeartbeats 1600000 in
theorem card_forks (live : R → C → Prop) (r : R) :
    Fintype.card (Fork live r) = forkCount live r := by
  simp only [Fork, Fintype.card_sigma, Fintype.card_coe, common, forkCount]

set_option maxHeartbeats 1600000 in
private theorem fiber_sum_bound {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (key : α → β) (hm : ∀ a ∈ s, key a ∈ t) (B : β → ℝ)
    (hb : ∀ b ∈ t, ((s.filter fun a => key a = b).card : ℝ) ≤ B b) :
    (s.card:ℝ) ≤ ∑ b ∈ t, B b := by
  have hc := Finset.card_eq_sum_card_fiberwise hm
  rw [hc, Nat.cast_sum]
  exact Finset.sum_le_sum hb

set_option maxHeartbeats 1600000 in
/-- Reassemble (C.10), (C.14) and C.4 by the actual departing product of the second
row and by the quotient of the first shared divisor by the gcd of the shared divisors. -/
theorem fork_count_by_classes (P : KcThm26.CM.MomentParams) (Q : P.Space → P.Space → Prop)
    (r : SplitRow P) (pmax : ℕ → ℕ) (B E : Finset ℕ) {M N J lam Y K : ℝ} (hY : 0 < Y)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    let F := Fork (splitLive P Q) r
    let b := r.1.1.val.2 / r.2.val
    let b' (x : F) := x.1.1.1.val.2 / x.1.2.val
    let diff := (univ : Finset F).filter fun x => pmax (b' x) ≠ pmax b
    let e (x : F) := r.2.val / (r.2.val.gcd x.1.2.val)
    (∀ x ∈ diff, b' x ∈ B) →
    ((univ.filter fun x : F => pmax (b' x) = pmax b).card : ℝ) ≤ 1024 * Y →
    (∀ b₀ ∈ B, (((diff.filter fun x => b' x = b₀).filter fun x => x.1.2.val = r.2.val).card : ℝ) ≤
      2^40 * Y ^ (4/5:ℝ)) →
    (∀ x ∈ diff, x.1.2.val ≠ r.2.val → e x ∈ E) →
    (∀ b₀ ∈ B, ∀ e₀ ∈ E, ((((diff.filter fun x => b' x = b₀).filter fun x => x.1.2.val ≠ r.2.val).filter
      fun x => e x = e₀).card : ℝ) ≤ K * (Y ^ (199/200:ℝ) + Y / e₀)) →
    (B.card:ℝ) ≤ M → (E.card:ℝ) ≤ N → (∑ t ∈ E, 1 / (t:ℝ)) ≤ 128 * J * Real.exp (-lam) →
    M * (Y ^ (-(1/5):ℝ) + N * Y ^ (-(1/200):ℝ) + J * Real.exp (-lam)) ≤ 1 →
    (forkCount (splitLive P Q) r : ℝ) ≤ (1024 + 2^40 + 128*K) * Y := by
  intro F b b' diff e hkeys hsame hshare hE hdiff hBcard hEcard hrec hscale
  have hc (b₀ : ℕ) (hb : b₀ ∈ B) :
      ((diff.filter fun x => b' x = b₀).card : ℝ) ≤
      2^40 * Y^(4/5:ℝ) + K * (N * Y^(199/200:ℝ) + Y * (128*J*Real.exp (-lam))) := by
    let s := diff.filter fun x => b' x = b₀
    let t := s.filter fun x => x.1.2.val ≠ r.2.val
    have h := fiber_sum_bound t E e
      (fun x hx => hE x (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2)
      (fun e₀ => K * (Y^(199/200:ℝ) + Y / e₀)) (hdiff b₀ hb)
    have hr : (t.card:ℝ) ≤ K * (N * Y^(199/200:ℝ) + Y * (128*J*Real.exp (-lam))) := by
      apply h.trans
      simp_rw [div_eq_mul_inv]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hK
      exact add_le_add (mul_le_mul_of_nonneg_right hEcard (by positivity))
        (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hrec) hY.le)
    have hc' := Finset.card_filter_add_card_filter_not (s := s) (fun x : F => x.1.2.val = r.2.val)
    exact_mod_cast (show (s.card:ℝ) ≤ _ from calc
      (s.card:ℝ) = ((s.filter fun x => x.1.2.val = r.2.val).card:ℝ) + t.card := by exact_mod_cast hc'.symm
      _ ≤ _ := add_le_add (hshare b₀ hb) hr)
  have hd := fiber_sum_bound diff B b' hkeys _ hc
  rw [Finset.sum_const, nsmul_eq_mul] at hd
  have ha := hd.trans (mul_le_mul_of_nonneg_right hBcard (by positivity))
  have hpartition := Finset.card_filter_add_card_filter_not (s := univ) (fun x : F => pmax (b' x) = pmax b)
  have hcard : (forkCount (splitLive P Q) r : ℝ) =
      ((univ.filter fun x : F => pmax (b' x) = pmax b).card : ℝ) + diff.card := by
    rw [← card_forks]
    exact_mod_cast (hpartition.trans (Finset.card_univ : univ.card = Fintype.card F)).symm
  rw [hcard]
  apply (add_le_add hsame ha).trans
  have h1 : Y^(4/5:ℝ) = Y * Y^(-(1/5):ℝ) := by
    calc _ = Y^(1 + -(1/5):ℝ) := by norm_num
         _ = _ := by rw [Real.rpow_add hY, Real.rpow_one]
  have h2 : Y^(199/200:ℝ) = Y * Y^(-(1/200):ℝ) := by
    calc _ = Y^(1 + -(1/200):ℝ) := by norm_num
         _ = _ := by rw [Real.rpow_add hY, Real.rpow_one]
  rw [h1, h2]
  let a := M * Y ^ (-(1/5):ℝ)
  let c := M * N * Y ^ (-(1/200):ℝ)
  let d := M * J * Real.exp (-lam)
  have hn : 0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ d := ⟨by dsimp [a]; positivity, by dsimp [c]; positivity, by dsimp [d]; positivity⟩
  have ht : a+c+d ≤ 1 := by dsimp [a,c,d]; linarith only [hscale]
  have hh : 2^40*a + K*c + (128*K)*d ≤ 2^40 + 128*K := by
    nlinarith [mul_nonneg hK (show 0 ≤ 1-c-d by linarith [hn.1]),
      mul_nonneg hK hn.2.1, hn.1, hn.2.1, hn.2.2]
  have hh' := mul_le_mul_of_nonneg_right hh hY.le
  dsimp [a,c,d] at hh'
  linarith only [hh']

section Rotations

variable (α : Type*) [Fintype α] [Nonempty α]

private local instance rotNonzero : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩

set_option maxHeartbeats 1600000 in
/-- A family of permutations indexed by the line set itself. For fixed input its
orbit visits each line exactly once. -/
def rotate (a : α) : Equiv.Perm α :=
  (Fintype.equivFin α).trans ((Equiv.addRight ((Fintype.equivFin α) a)).trans (Fintype.equivFin α).symm)

set_option maxHeartbeats 1600000 in
theorem rotation_hit [DecidableEq α] (v l : α) :
    ∑ a : α, hit v (rotate α a l) = 1 := by
  classical
  let E := Fintype.equivFin α
  let a₀ := E.symm (E v - E l)
  have h₀ : ∀ a, v = rotate α a l ↔ a = a₀ := by
    intro a
    have hh : E (rotate α a l) = E l + E a := E.apply_symm_apply _
    change _ ↔ a = E.symm (E v - E l)
    rw [← E.injective.eq_iff (a := v) (b := rotate α a l), hh, ← E.injective.eq_iff (a := a),
      E.apply_symm_apply]
    abel_nf
    exact ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  simp [hit, h₀]

set_option maxHeartbeats 1600000 in
def rotationCoeff : Option α → ℝ
  | none => 1
  | some _ => -atom α

set_option maxHeartbeats 1600000 in
def rotationAction (a : Option α) : Equiv.Perm α := a.elim (Equiv.refl _) (rotate α)

set_option maxHeartbeats 1600000 in
/-- A centered storage factor is a signed finite combination of geometric line
matches, with total coefficient variation exactly two. -/
theorem centered_rotation [DecidableEq α] (v l : α) :
    lineStep (some v) none none (some l) =
      ∑ a : Option α, rotationCoeff α a * hit v (rotationAction α a l) := by
  rw [Fintype.sum_option]
  simp only [lineStep, rotationCoeff, rotationAction, Option.elim, Equiv.refl_apply,
    one_mul, ← Finset.mul_sum, rotation_hit, mul_one]
  ring

set_option maxHeartbeats 1600000 in
theorem rotation_mass : ∑ a : Option α, |rotationCoeff α a| = 2 := by
  rw [Fintype.sum_option]
  simp only [rotationCoeff, abs_one, abs_neg, Finset.sum_const, card_univ, nsmul_eq_mul]
  rw [abs_of_nonneg (by unfold atom; positivity), mul_comm, atom_mul_card]
  norm_num

end Rotations

set_option maxHeartbeats 1600000 in
/-- Expansion over the seven actual prime-line sets, whose sizes may differ. -/
theorem seven_centered_rotations (T : Fin 7 → Type*) [∀ j, Fintype (T j)] [∀ j, Nonempty (T j)]
    [∀ j, DecidableEq (T j)] (v l : ∀ j, T j) :
    (∏ j, lineStep (some (v j)) none none (some (l j))) =
    ∑ a : (j : Fin 7) → Option (T j), (∏ j, rotationCoeff (T j) (a j)) *
      ∏ j, hit (v j) (rotationAction (T j) (a j) (l j)) := by
  simp_rw [centered_rotation, Fintype.prod_sum, Finset.prod_mul_distrib]

set_option maxHeartbeats 1600000 in
theorem seven_rotation_mass (T : Fin 7 → Type*) [∀ j, Fintype (T j)] [∀ j, Nonempty (T j)] :
    ∑ a : (j : Fin 7) → Option (T j), |∏ j, rotationCoeff (T j) (a j)| = 128 := by
  simp only [Finset.abs_prod]
  rw [← Fintype.prod_sum (fun (i : Fin 7) (a : Option (T i)) => |rotationCoeff (T i) a|)]
  simp only [rotation_mass, Finset.prod_const, card_univ, Fintype.card_fin]
  norm_num

set_option maxHeartbeats 1600000 in
def relabel (P : KcThm26.CM.MomentParams) (σ : ∀ q : P.primes, Equiv.Perm (Option (ZMod q.val))) :
    Equiv.Perm P.Space :=
  Equiv.prodCongr (Equiv.refl P.states) (Equiv.piCongrRight (fun q => (σ q).optionCongr))

set_option maxHeartbeats 1600000 in
theorem relabel_weight (P : KcThm26.CM.MomentParams)
    (σ : ∀ q : P.primes, Equiv.Perm (Option (ZMod q.val))) (x : P.Space) :
    P.weight (relabel P σ x) = P.weight x := by
  unfold KcThm26.CM.MomentParams.weight
  congr 1
  refine prod_congr rfl fun q _ => ?_
  change lineMass _ ((σ q).optionCongr (x.2 q)) = lineMass _ (x.2 q)
  cases x.2 q <;> rfl

set_option maxHeartbeats 1600000 in
theorem relabel_support (P : KcThm26.CM.MomentParams)
    (σ : ∀ q : P.primes, Equiv.Perm (Option (ZMod q.val))) (x : P.Space) :
    P.support (relabel P σ x).2 = P.support x.2 := by
  ext q
  simp only [KcThm26.CM.MomentParams.support, mem_filter, mem_univ, true_and]
  change (σ q).optionCongr (x.2 q) ≠ none ↔ x.2 q ≠ none
  cases x.2 q <;> simp

set_option maxHeartbeats 1600000 in
theorem conjugate_bound {ι : Type*} [Fintype ι] (μ : ι → ℝ) (e : Equiv.Perm ι)
    (hμ : ∀ i, μ (e i) = μ i) (K : ι → ι → ℂ) {B : ℝ} (h : weightedBound μ K B) :
    weightedBound μ (fun i j => K (e i) (e j)) B := by
  intro x y
  have hlen (x : ι → ℂ) : length₂ μ (x ∘ e.symm) = length₂ μ x := by
    apply congrArg Real.sqrt
    unfold energy
    rw [← Equiv.sum_comp e]
    simp [hμ]
  have hh := h (x ∘ e.symm) (y ∘ e.symm)
  rw [hlen, hlen, pairing_double_sum] at hh
  rw [pairing_double_sum]
  convert hh using 2
  rw [← Equiv.sum_comp e (fun i => ∑ j, (μ i:ℂ) * (star ((x ∘ e.symm) i) * K i j * (y ∘ e.symm) j))]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e (fun j => (μ (e i):ℂ) * (star ((x ∘ e.symm) (e i)) * K (e i) j * (y ∘ e.symm) j))]
  simp [hμ]

set_option maxHeartbeats 1600000 in
theorem raw_det (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    {x y : P.Space} (hD : 1 ≤ P.D) (hl : liveStorage P m keep x y) :
    det x.1.val.1 y.1.val.1 = (y.1.val.2 : ℤ) - x.1.val.2 := by
  have ha := hl.1.2.2.1
  apply (P.raw_hit_iff ha hD).mp
  by_contra h
  apply hl.1.2.2.2.2.2
  simp only [raw, KcThm26.CM.MomentParams.kernelMatrix, rawKernel]
  split <;> simp_all

set_option maxHeartbeats 1600000 in
/-- Equations (C.8) and (C.15) for an actual pair of live moves. The determinant
orientation follows the finite-model definition. The departing products are coprime to the
column, and the four factors extracted from the column are pairwise coprime. -/
theorem fork_arithmetic (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f : Fork (splitLive P (liveStorage P m keep)) r)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) :
    let z := f.1
    let y := f.2.val
    let c := y.1.val.2
    let d := r.2.val
    let d' := z.2.val
    let g := d.gcd d'
    let e := d/g
    let e' := d'/g
    let s := c / d.lcm d'
    det r.1.1.val.1 y.1.val.1 = (c:ℤ) - r.1.1.val.2 ∧
    det z.1.1.val.1 y.1.val.1 = (c:ℤ) - z.1.1.val.2 ∧
    d = g*e ∧ d' = g*e' ∧ c = g*e*e'*s ∧ c/d = e'*s ∧ c/d' = e*s ∧
    Nat.Coprime (r.1.1.val.2/d) c ∧ Nat.Coprime (z.1.1.val.2/d') c ∧
    Nat.Coprime g e ∧ Nat.Coprime (g*e) e' ∧ Nat.Coprime (g*e*e') s := by
  intro z y c d d' g e e' s
  obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp f.2.property).2
  have hdet₁ := raw_det P m keep hD h₁.1
  have hdet₂ := raw_det P m keep hD h₂.1
  have h₁d : r.1.1.val.2.gcd c = d := h₁.2
  have h₂d : z.1.1.val.2.gcd c = d' := h₂.2
  have hcdiv : d ∣ c := h₁d ▸ Nat.gcd_dvd_right _ _
  have hcdiv' : d' ∣ c := h₂d ▸ Nat.gcd_dvd_right _ _
  have hdpos : 0 < d := hD.trans (h₁d ▸ h₁.1.1.2.2.1.2.2.1)
  have hdpos' : 0 < d' := hD.trans (h₂d ▸ h₂.1.1.2.2.1.2.2.1)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hdpos
  have hd : g*e = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hd' : g*e' = d' := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hlcm : d.lcm d' = g*e*e' := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc g * d.lcm d' = d * d' := Nat.gcd_mul_lcm _ _
         _ = _ := by rw [← hd, ← hd']; ring
  have hc : c = g*e*e'*s := by
    rw [← hlcm]
    exact (Nat.mul_div_cancel' (Nat.lcm_dvd hcdiv hcdiv')).symm
  have hsq := (KcThm26.CM.prodcard_members hH (Finset.mem_filter.mp (P.state_props y.1.property).2.2.2.1).2).1
  change Squarefree c at hsq
  rw [hc] at hsq
  obtain ⟨hc₃, hs₃, _⟩ := Nat.squarefree_mul_iff.mp hsq
  obtain ⟨hc₂, hs₂, _⟩ := Nat.squarefree_mul_iff.mp hs₃
  have hprime (x : P.Space) (h : P.allowed x.1.val y.1.val) :
      Nat.Coprime (x.1.val.2/(x.1.val.2.gcd c)) c := by
    have hh := (P.allowed_arithmetic hH y.1.property x.1.property (P.allowed_symm h)).2.2.1
    change Nat.Coprime (x.1.val.2/(c.gcd x.1.val.2)) c at hh
    rwa [Nat.gcd_comm] at hh
  refine ⟨hdet₁, hdet₂, hd.symm, hd'.symm, hc, ?_, ?_, h₁d ▸ hprime _ h₁.1.1.2.2.1,
    h₂d ▸ hprime _ h₂.1.1.2.2.1, (Nat.squarefree_mul_iff.mp hs₂).1, hc₂, hc₃⟩
  · have heq : c = e'*s*d := by rw [hc, ← hd]; ring
    rw [heq, Nat.mul_div_cancel _ hdpos]
  · have heq : c = e*s*d' := by rw [hc, ← hd']; ring
    rw [heq, Nat.mul_div_cancel _ hdpos']

set_option maxHeartbeats 1600000 in
/-- A determinant fibre has at most sixteen positions. Using the lower endpoint
of the ratio interval avoids doubling the count by comparing to an arbitrary point. -/
theorem det_fiber_sixteen {r s : ℝ} {w : Point} {j : ℤ} (hs : 0 < s)
    (hw : Int.gcd w.1 w.2 = 1) (hws : s*tau r w ∈ Set.Icc (1:ℝ) 16)
    (S : Finset Point) (hS : ∀ z ∈ S, s*tau r z ∈ Set.Icc (1:ℝ) 16 ∧ det w z = j) :
    S.card ≤ 16 := by
  let lo : ℤ := ⌈(1:ℝ)/16 - (j:ℝ)*rrel r w⌉
  let f (z : Point) := coord w z - lo
  have hm : Set.MapsTo f (S : Set Point) (Finset.Icc (0:ℤ) 15 : Set ℤ) := by
    intro z hz
    obtain ⟨hb, he⟩ := hS z hz
    have ht := tau_ratio hw hs hws.1 hws.2 hb.1 hb.2
    rw [he] at ht
    have hlo : lo ≤ coord w z := Int.ceil_le.mpr (by linarith [ht.1])
    have hhi : (coord w z : ℝ) - (lo:ℝ) < 16 := by
      have hu := Int.le_ceil ((1:ℝ)/16 - (j:ℝ)*rrel r w)
      dsimp only [lo]
      linarith [ht.2]
    have hhi' : coord w z - lo < 16 := by exact_mod_cast hhi
    exact Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
  have hi : Set.InjOn f (S : Set Point) := fun z hz y hy he =>
    coord_injective hw (sub_left_inj.mp he) ((hS z hz).2.trans (hS y hy).2.symm)
  exact (Finset.card_le_card_of_injOn f hm hi).trans (by norm_num [Int.card_Icc])

set_option maxHeartbeats 1600000 in
theorem live_column_count (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (hs : 0 < P.s) (hD : 1 ≤ P.D) (hY : 1 ≤ P.Y) :
    (univ.filter fun y => splitLive P (liveStorage P m keep) r y).card ≤ 64 * P.Y := by
  let cols := univ.filter fun y => splitLive P (liveStorage P m keep) r y
  let a (y : P.Space) := y.1.val.2 / r.2.val
  have hmap (y : P.Space) (hy : y ∈ cols) : a y ∈ Icc P.Y (4*P.Y) := by
    have h := (Finset.mem_filter.mp hy).2
    change y.1.val.2 / r.2.val ∈ _
    rw [← h.2]
    exact (Finset.mem_filter.mp h.1.1.2.2.1.2.1).1
  have h₀ (x : P.Space) : P.s * tau P.r x.1.val.1 ∈ Set.Icc (1:ℝ) 16 :=
    ⟨(Finset.mem_filter.mp (P.state_props x.1.property).2.2.1).2.2.1,
      (Finset.mem_filter.mp (P.state_props x.1.property).2.2.1).2.2.2.1⟩
  have hf (v : ℕ) : ((cols.filter fun y => a y = v).card) ≤ 16 := by
    let T := cols.filter fun y => a y = v
    have hyt {y : P.Space} (hy : y ∈ T) : splitLive P (liveStorage P m keep) r y ∧ y.1.val.2 = v*r.2.val := by
      obtain ⟨hy', hv⟩ := Finset.mem_filter.mp hy
      have hl := (Finset.mem_filter.mp hy').2
      refine ⟨hl, ?_⟩
      have hd : r.2.val ∣ y.1.val.2 := hl.2 ▸ Nat.gcd_dvd_right _ _
      rw [← hv]; exact (Nat.div_mul_cancel hd).symm
    let toPt (y : P.Space) := y.1.val.1
    have hi : Set.InjOn toPt (T : Set P.Space) := by
      intro y hy y' hy' he
      exact Prod.ext (Subtype.ext (Prod.ext he ((hyt hy).2.trans (hyt hy').2.symm)))
        ((terminal_memory P m keep r (hyt hy).1).trans (terminal_memory P m keep r (hyt hy').1).symm)
    change T.card ≤ _
    rw [← Finset.card_image_of_injOn hi]
    apply det_fiber_sixteen (j := ((v * r.2.val : ℕ):ℤ) - r.1.1.val.2)
      hs (P.state_props r.1.1.property).1 (h₀ r.1)
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    exact ⟨h₀ y, (hyt hy).2 ▸ raw_det P m keep hD (hyt hy).1.1⟩
  change cols.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine (Finset.sum_le_sum (fun i _ => hf i)).trans ?_
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [Nat.cast_id]
  omega

set_option maxHeartbeats 1600000 in
private theorem source_clear (P : KcThm26.CM.MomentParams) (m : ℕ) {x y : P.Space}
    (h : raw P m x y ≠ 0) (q : P.primes) (hd : q.val ∣ x.1.val.2) : x.2 q = none := by
  have ht : P.lineTransition x.1.val x.2 y.1.val y.2 ≠ 0 := by
    intro hz
    apply h
    simp [raw, KcThm26.CM.MomentParams.kernelMatrix, hz]
  have hq := Finset.prod_ne_zero_iff.mp ht q (Finset.mem_univ _)
  change lineStep (P.flag x.1.val q) (x.2 q) (P.flag y.1.val q) (y.2 q) ≠ 0 at hq
  cases hx : x.2 q with
  | none => rfl
  | some v =>
    have hflag : P.flag x.1.val q = some (line q.val x.1.val.1) := by
      simp [KcThm26.CM.MomentParams.flag, primeFlags, hd]
    rw [hflag, hx] at hq
    cases P.flag y.1.val q <;> cases y.2 q <;> exact (hq rfl).elim

set_option maxHeartbeats 1600000 in
theorem row_injective_at (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (y : P.Space) (T : Finset (SplitRow P)) (hT : ∀ r ∈ T, splitLive P (liveStorage P m keep) r y) :
    Set.InjOn (fun r : SplitRow P => r.1.1.val) (T : Set (SplitRow P)) := by
  intro r hr r' hr' he
  change r.1.1.val = r'.1.1.val at he
  have l := hT r hr
  have l' := hT r' hr'
  have hd : r.2.val = r'.2.val := by rw [← l.2, ← l'.2]; unfold divisor; rw [he]
  have hm : r.1.2 = r'.1.2 := by
    funext q
    by_cases hc : q.val ∣ r.1.1.val.2
    · rw [source_clear P m l.1.1.2.2.2.2.2 q hc,
        source_clear P m l'.1.1.2.2.2.2.2 q (he ▸ hc)]
    · have hc' : ¬q.val ∣ r'.1.1.val.2 := he ▸ hc
      have hy := congrFun ((terminal_memory P m keep r l).symm.trans (terminal_memory P m keep r' l')) q
      simpa only [storeMemory, hc, hc', false_and, ite_false] using hy
  have hsrc : r.1 = r'.1 := Prod.ext (Subtype.ext he) hm
  cases r with
  | mk x d =>
    cases r' with
    | mk x' d' =>
      change x = x' at hsrc
      subst x'
      exact congrArg (Sigma.mk x) (Subtype.ext hd)

set_option maxHeartbeats 1600000 in
private theorem empty_not_exceptional (P : KcThm26.CM.MomentParams) (y : P.Space)
    (hH : 4 ≤ P.H) (hn : P.Jp.Nonempty) (i : ℕ) (hi : i = P.Jp.max' hn)
    (hl : 0 < P.logScale i) :
    ¬P.exceptional y.1.val.2 (rrel P.r y.1.val.1) P.Jp i 1 := by
  intro he
  have h := ((P.state_props y.1.property).2.2.2.2.2 P.Jp (mem_powerset.mpr (by rfl)) hn)
  rw [← hi, Finset.sdiff_self] at h
  have hone : 1 ∈ P.productsOn ∅ := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, fun _ => 1, by simp, by simp⟩
  have hx := Finset.single_le_sum (f := fun T : ℕ => (1:ℝ)/((T:ℝ)*KcThm26.CM.VV P.lam P.H ∅))
    (s := (P.productsOn ∅).filter (P.exceptional y.1.val.2 (rrel P.r y.1.val.1) P.Jp i))
    (fun T _ => by simp [KcThm26.CM.VV]) (mem_filter.mpr ⟨hone, he⟩)
  have hu := hx.trans h
  simp only [KcThm26.CM.VV, prod_empty, Nat.cast_one, one_mul, div_one] at hu
  exact (not_le_of_gt (Real.exp_lt_one_iff.mpr (by linarith : -P.logScale i / 4 < 0))) hu

set_option maxHeartbeats 1600000 in
theorem same_prime_column (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (y : P.Space) (hH : 4 ≤ P.H) (hYH : 4*P.Y ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s)
    (hn : P.Jp.Nonempty) (i : ℕ) (hi : i = P.Jp.max' hn) (hl : 0 < P.logScale i)
    (p : ℕ) [Fact p.Prime] (hp : 16 ≤ p)
    (T : Finset (SplitRow P))
    (hT : ∀ r ∈ T, splitLive P (liveStorage P m keep) r y ∧ P.incomingFactor y.1.val r.1.1.val i = p) :
    T.card ≤ 1 := by
  let toV (r : SplitRow P) := r.1.1.val
  rw [← Finset.card_image_of_injOn (row_injective_at P m keep y T (fun r hr => (hT r hr).1))]
  apply P.good_return_fiber (z := y.2) (I := P.Jp) (i := i) (T := 1) hH hYH y.1.property hs
    (hi ▸ P.Jp.max'_mem hn) (by rfl) hp (empty_not_exceptional P y hH hn i hi hl)
  intro v hv
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
  obtain ⟨hx, hf⟩ := hT r hr
  have ha := hx.1.1.2.2.1
  have hrev := P.allowed_symm ha
  have hpdvd := KcThm26.CM.factor_dvd (P.allowed_arithmetic hH y.1.property r.1.1.property hrev).1
    (hi ▸ P.Jp.max'_mem hn)
  change P.incomingFactor y.1.val r.1.1.val i ∣ KcThm26.CM.MomentParams.incoming y.1.val r.1.1.val at hpdvd
  rw [hf] at hpdvd
  have hin := P.allowed_arithmetic hH y.1.property r.1.1.property hrev
  have hpr : p ∣ r.1.1.val.2 := hin.2.2.2.1 ▸ hpdvd.trans (dvd_mul_right _ _)
  have hpcol : ¬p ∣ y.1.val.2 := fun hh => (Fact.out : Nat.Prime p).not_dvd_one (hin.2.2.1 ▸ Nat.dvd_gcd hpdvd hh)
  have hpn : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  have hpin : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨r.1.1.val, r.1.1.property,
    Nat.mem_primeFactors.mpr ⟨Fact.out, hpr, (P.state_props r.1.1.property).2.1⟩⟩
  let q : P.primes := ⟨p, hpin⟩
  have hd : ¬p ∣ r.2.val := fun hz => hpcol (hz.trans (hx.2 ▸ Nat.gcd_dvd_right _ _))
  have hm := congrFun (terminal_memory P m keep r hx) q
  have hline : P.atPrime y.2 p = some (line p r.1.1.val.1) := by
    rw [KcThm26.CM.MomentParams.atPrime, dite_eq_left hpin]
    change y.2 q = _
    simpa only [storeMemory, q, hpr, hd, not_false_eq_true, and_self, ite_true,
      KcThm26.CM.MomentParams.flag, primeFlags] using hm
  refine ⟨r.1.1.property, hrev, ?_, hf, by simp [KcThm26.CM.MomentParams.partProd], hline⟩
  have hdet := raw_det P m keep hD hx.1
  unfold KcThm26.CM.MomentParams.rawDet
  unfold det at hdet ⊢
  linarith

set_option maxHeartbeats 1600000 in
def markAt (P : KcThm26.CM.MomentParams) (i b : ℕ) : ℕ :=
  KcThm26.CM.factors P.lam P.H P.Jp b i

set_option maxHeartbeats 1600000 in
/-- The entire same-largest-prime contribution to the row of the Gram matrix.
The G2 fibre estimate in the repository gives one split row per column. -/
theorem same_prime_forks (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (hH : 4 ≤ P.H) (hYH : 4*P.Y ≤ P.H) (hY : 1 ≤ P.Y)
    (hD : 1 ≤ P.D) (hs : 0 < P.s) (hn : P.Jp.Nonempty) (i : ℕ) (hi : i = P.Jp.max' hn)
    (hmark : 16 ≤ Real.exp (P.logScale i)) :
    let F := Fork (splitLive P (liveStorage P m keep)) r
    let p := markAt P i (r.1.1.val.2/r.2.val)
    (univ.filter fun f : F => markAt P i (f.1.1.1.val.2/f.1.2.val) = p).card ≤ 64 * P.Y := by
  intro F p
  let same := univ.filter fun f : F => markAt P i (f.1.1.1.val.2/f.1.2.val) = p
  let cols := univ.filter fun y => splitLive P (liveStorage P m keep) r y
  let col (f : F) := f.2.val
  have hkeys (f : F) (_hf : f ∈ same) : col f ∈ cols :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp f.2.property).2.1⟩
  have hcolumn (y : P.Space) (hy : y ∈ cols) : ((same.filter fun f => col f = y).card) ≤ 1 := by
    let S := same.filter fun f => col f = y
    have hh := (mem_filter.mp hy).2
    have ha := P.allowed_symm hh.1.1.2.2.1
    have hact := (KcThm26.CM.factors_spec (P.allowed_arithmetic hH y.1.property r.1.1.property ha).1).1
      i (hi ▸ P.Jp.max'_mem hn)
    have hf₀ : P.incomingFactor y.1.val r.1.1.val i = p := by
      change KcThm26.CM.factors _ _ _ (r.1.1.val.2/(y.1.val.2.gcd r.1.1.val.2)) _ = _
      rw [Nat.gcd_comm]
      change markAt P i (r.1.1.val.2 / divisor P r.1 y) = p
      rw [hh.2]
    change KcThm26.CM.inIntP P.lam P.H i (P.incomingFactor y.1.val r.1.1.val i) at hact
    rw [hf₀] at hact
    let : Fact p.Prime := ⟨hact.1⟩
    have hpl : 16 ≤ p := by exact_mod_cast hmark.trans hact.2.2.1.le
    have hll : 0 < P.logScale i := by
      apply (Real.one_lt_exp_iff).mp
      linarith
    let row (f : F) := f.1
    have hirow : Set.InjOn row (S : Set F) := by
      intro f hf g hg he
      have hcol : col f = col g := (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
      obtain ⟨j,c⟩ := f
      obtain ⟨j',c'⟩ := g
      change j = j' at he
      subst j'
      exact congrArg (Sigma.mk j) (Subtype.ext hcol)
    change S.card ≤ 1
    rw [← Finset.card_image_of_injOn hirow]
    apply same_prime_column P m keep y hH hYH hD hs hn i hi hll p hpl
    intro j hj
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
    obtain ⟨hfs, he⟩ := mem_filter.mp hf
    have hrow := (mem_filter.mp f.2.property).2.2
    change f.2.val = y at he
    rw [he] at hrow
    refine ⟨hrow, ?_⟩
    have hf' := (mem_filter.mp hfs).2
    change KcThm26.CM.factors _ _ _ (f.1.1.1.val.2/(y.1.val.2.gcd f.1.1.1.val.2)) _ = _
    rw [Nat.gcd_comm]
    change KcThm26.CM.factors _ _ _ (f.1.1.1.val.2 / divisor P f.1.1 y) _ = _
    rw [hrow.2]; exact hf'
  change same.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hkeys]
  exact (Finset.sum_le_sum hcolumn).trans (by simpa using live_column_count P m keep r hs hD hY)

set_option maxHeartbeats 1600000 in
/-- The determinant in the primitive frame based at `w`. -/
private theorem frame_det (w z v : Point) (hw : Int.gcd w.1 w.2 = 1) :
    det z v = coord w z * det w v - coord w v * det w z := by
  have h := COORDS_det_wstar w hw
  unfold coord det
  linear_combination (z.1*v.2-z.2*v.1)*(-h)

set_option maxHeartbeats 1600000 in
/-- The two exact determinant equations on a fork yield C.20 with the paper's
orientation, `u = -det(w,z)/g`. The project uses the opposite determinant sign. -/
theorem fork_frame (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f : Fork (splitLive P (liveStorage P m keep)) r)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) :
    let z := f.1
    let y := f.2.val
    let d := r.2.val
    let d' := z.2.val
    let g := d.gcd d'
    let e := d/g
    let e' := d'/g
    let s := y.1.val.2 / d.lcm d'
    let b := r.1.1.val.2 / d
    let b' := z.1.1.val.2 / d'
    let w := r.1.1.val.1
    let Z := z.1.1.val.1
    let V := y.1.val.1
    let x := coord w V
    let j := coord w Z
    let u := -(det w Z) / (g:ℤ)
    let α₀ := -(g:ℝ) * rrel P.r w
    (g:ℤ) * u = -det w Z ∧
    u*x = j*(e:ℤ)*b - (e':ℤ)*b' + (1-j)*(e:ℤ)*e'*s ∧
    (j:ℝ) + (u:ℝ)*α₀ ∈ Set.Icc (1/16:ℝ) 16 ∧
    (x:ℝ) + ((b:ℝ)-e'*s)*((e:ℝ)*α₀) ∈ Set.Icc (1/16:ℝ) 16 := by
  intro z y d d' g e e' s b b' w Z V x j u α₀
  obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp f.2.property).2
  obtain ⟨hwv,hzv,hd,hd',hc,_,_,_,_,_,_,_⟩ := fork_arithmetic P m keep r f hH hD
  change det w V = (y.1.val.2:ℤ) - r.1.1.val.2 at hwv
  change det Z V = (y.1.val.2:ℤ) - z.1.1.val.2 at hzv
  change d = g*e at hd
  change d' = g*e' at hd'
  change y.1.val.2 = g*e*e'*s at hc
  have hrec : r.1.1.val.2.gcd y.1.val.2 = d := h₁.2
  have hrec' : z.1.1.val.2.gcd y.1.val.2 = d' := h₂.2
  have hdpos : 0 < d := hD.trans (hrec ▸ h₁.1.1.2.2.1.2.2.1)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hdpos
  have hgI : 0 < (g:ℤ) := by exact_mod_cast hgpos
  have hw : Int.gcd w.1 w.2 = 1 := (P.state_props r.1.1.property).1
  have hv : Int.gcd V.1 V.2 = 1 := (P.state_props y.1.property).1
  have hb : r.1.1.val.2 = b*d := (Nat.div_mul_cancel (hrec ▸ Nat.gcd_dvd_left _ _)).symm
  have hb' : z.1.1.val.2 = b'*d' := (Nat.div_mul_cancel (hrec' ▸ Nat.gcd_dvd_left _ _)).symm
  have hv₁ : det w V = (g:ℤ) * (e:ℤ) * ((e':ℤ)*s-b) := by
    rw [hwv, hc, hb, hd]; push_cast; ring
  have hv₂ : det Z V = (g:ℤ) * (e':ℤ) * ((e:ℤ)*s-b') := by
    rw [hzv, hc, hb', hd']; push_cast; ring
  have hneg (a b : Point) : det a b = -det b a := by unfold det; ring
  have hg : (g:ℤ) ∣ -det w Z := by
    rw [frame_det V w Z hv, hneg V Z, hneg V w, hv₁,hv₂]
    exact ⟨coord V w * (e':ℤ) * ((e:ℤ)*s-b') - coord V Z * (e:ℤ) * ((e':ℤ)*s-b), by ring⟩
  have hu : (g:ℤ) * u = -det w Z := by
    change (g:ℤ) * (_ / _) = _
    rw [mul_comm]; exact Int.ediv_mul_cancel hg
  have hj := frame_det w Z V hw
  rw [hv₁, hv₂] at hj
  change _ = j * _ - x * _ at hj
  have hrel : u*x = j*(e:ℤ)*b - (e':ℤ)*b' + (1-j)*(e:ℤ)*e'*s := by
    apply mul_left_cancel₀ (a := (g:ℤ)) hgI.ne'
    linear_combination x*hu - hj
  have h₀ (v : P.Space) : P.s*tau P.r v.1.val.1 ∈ Set.Icc (1:ℝ) 16 :=
    ⟨(Finset.mem_filter.mp (P.state_props v.1.property).2.2.1).2.2.1,
      (Finset.mem_filter.mp (P.state_props v.1.property).2.2.1).2.2.2.1⟩
  have htz := tau_ratio hw hs (h₀ r.1).1 (h₀ r.1).2 (h₀ z.1).1 (h₀ z.1).2
  have htv := tau_ratio hw hs (h₀ r.1).1 (h₀ r.1).2 (h₀ y).1 (h₀ y).2
  have hur := congrArg (Int.cast (R := ℝ)) hu
  have hvr := congrArg (Int.cast (R := ℝ)) hv₁
  push_cast at hur hvr
  refine ⟨hu, hrel, ?_, ?_⟩
  · convert htz using 1
    dsimp only [α₀, j]; change _ = _ + (det w Z:ℝ)*_
    linear_combination -(rrel P.r w)*hur
  · convert htv using 1
    dsimp only [α₀, x]; change _ = _ + (det w V:ℝ)*_
    linear_combination -(rrel P.r w)*hvr

set_option maxHeartbeats 1600000 in
theorem departing_line (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (y : P.Space) (h : splitLive P (liveStorage P m keep) r y)
    (p : ℕ) (hp : p.Prime) (hpd : p ∣ r.1.1.val.2/r.2.val) (hH : 4 ≤ P.H) :
    P.atPrime y.2 p = some (line p r.1.1.val.1) := by
  have ha := P.allowed_arithmetic hH y.1.property r.1.1.property (P.allowed_symm h.1.1.2.2.1)
  have hd : r.1.1.val.2.gcd y.1.val.2 = r.2.val := h.2
  have hp' : p ∣ KcThm26.CM.MomentParams.incoming y.1.val r.1.1.val := by
    change p ∣ _ / (y.1.val.2.gcd r.1.1.val.2)
    rwa [Nat.gcd_comm, hd]
  have hsrc : p ∣ r.1.1.val.2 := ha.2.2.2.1 ▸ hp'.trans (dvd_mul_right _ _)
  have htgt : ¬p ∣ y.1.val.2 := fun h => hp.not_dvd_one (ha.2.2.1 ▸ Nat.dvd_gcd hp' h)
  have hd' : ¬p ∣ r.2.val := fun h => htgt (h.trans (hd ▸ Nat.gcd_dvd_right _ _))
  have hpin : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨r.1.1.val, r.1.1.property,
    Nat.mem_primeFactors.mpr ⟨hp, hsrc, (P.state_props r.1.1.property).2.1⟩⟩
  let q : P.primes := ⟨p, hpin⟩
  have hm := congrFun (terminal_memory P m keep r h) q
  rw [KcThm26.CM.MomentParams.atPrime, dite_eq_left hpin]
  change y.2 q = _
  simpa only [storeMemory, q, hsrc, hd', not_false_eq_true, and_self, ite_true,
    KcThm26.CM.MomentParams.flag, primeFlags] using hm

set_option maxHeartbeats 1600000 in
theorem second_position_determinant (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f f' : Fork (splitLive P (liveStorage P m keep)) r)
    (hH : 4 ≤ P.H) (b : ℕ) (hb : b = f.1.1.1.val.2/f.1.2.val)
    (hb' : b = f'.1.1.1.val.2/f'.1.2.val) :
    (b:ℤ) ∣ det f.1.1.1.val.1 f'.1.1.1.val.1 := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp f.2.property).2
  obtain ⟨h₁',h₂'⟩ := (mem_filter.mp f'.2.property).2
  have hm : f.2.val.2 = f'.2.val.2 := (terminal_memory P m keep r h₁).trans (terminal_memory P m keep r h₁').symm
  have hpp (p : ℕ) (hp : p ∈ b.primeFactors) : (p:ℤ) ∣ det f.1.1.1.val.1 f'.1.1.1.val.1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨hpr⟩
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hA := departing_line P m keep _ _ h₂ p hpr (hb ▸ hpd) hH
    have hB := departing_line P m keep _ _ h₂' p hpr (hb' ▸ hpd) hH
    rw [hm] at hA
    exact (line_eq_iff (P.state_props f.1.1.1.property).1 (P.state_props f'.1.1.1.property).1).mp
      (Option.some.inj (hA.symm.trans hB))
  have hd : f.1.1.1.val.2.gcd f.2.val.1.val.2 = f.1.2.val := h₂.2
  have hbdiv : b ∣ f.1.1.1.val.2 := hb ▸ Nat.div_dvd_of_dvd (hd ▸ Nat.gcd_dvd_left _ _)
  have hsqfull := (KcThm26.CM.prodcard_members hH
    (Finset.mem_filter.mp (P.state_props f.1.1.1.property).2.2.2.1).2).1
  have hsq := hsqfull.squarefree_of_dvd hbdiv
  let D := det f.1.1.1.val.1 f'.1.1.1.val.1
  by_cases hz : D = 0
  · change _ ∣ D; rw [hz]; exact dvd_zero _
  have hmD : D.natAbs ≠ 0 := by simpa using hz
  apply Int.natAbs_dvd_natAbs.mp
  simp only [Int.natAbs_natCast]
  change b ∣ D.natAbs
  rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff hmD]
  exact fun p hp => (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
    (by simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr (hpp p hp))) hmD

set_option maxHeartbeats 1600000 in
def framePoint (w Z : Point) (g : ℕ) : Point := (coord w Z, -(det w Z)/(g:ℤ))

set_option maxHeartbeats 1600000 in
theorem primitive_frame_point (w Z : Point) (g : ℕ) (hw : Int.gcd w.1 w.2 = 1)
    (hz : Int.gcd Z.1 Z.2 = 1) (hg : (g:ℤ) * (framePoint w Z g).2 = -det w Z) :
    IsCoprime (framePoint w Z g).1 (framePoint w Z g).2 := by
  obtain ⟨a,b,hz'⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hz
  obtain ⟨hx,hy⟩ := COORDS_decomp w Z (COORDS_det_wstar w hw)
  change Z.1 = coord w Z * w.1 + det w Z * (wstar w).1 at hx
  change Z.2 = coord w Z * w.2 + det w Z * (wstar w).2 at hy
  refine ⟨a*w.1+b*w.2, -(g:ℤ)*(a*(wstar w).1+b*(wstar w).2), ?_⟩
  change _ * coord w Z + _ * (framePoint w Z g).2 = 1
  linear_combination hz' - a*hx - b*hy - (a*(wstar w).1+b*(wstar w).2) * hg

set_option maxHeartbeats 1600000 in
theorem fork_frame_dvd (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f h : Fork (splitLive P (liveStorage P m keep)) r)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (b g : ℕ)
    (hb : b = f.1.1.1.val.2/f.1.2.val) (hb' : b = h.1.1.1.val.2/h.1.2.val)
    (hg : r.2.val.gcd f.1.2.val = g) (hg' : r.2.val.gcd h.1.2.val = g) :
    let A := framePoint r.1.1.val.1 f.1.1.1.val.1 g
    let B := framePoint r.1.1.val.1 h.1.1.1.val.1 g
    (b:ℤ) ∣ A.1*B.2-B.1*A.2 := by
  intro A B
  obtain ⟨_,_,_,_,hc,_,_,_,hbcol,_,_,_⟩ := fork_arithmetic P m keep r f hH hD
  let c := f.2.val.1.val.2
  have hgcol : g ∣ c := by
    dsimp only [c]
    rw [hc]
    exact dvd_trans (hg ▸ dvd_rfl) ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have hc' : Nat.Coprime b c := hb ▸ hbcol
  have hcop := hc'.coprime_dvd_right hgcol
  have hcopI : IsCoprime (b:ℤ) (g:ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop.gcd_eq_one)
  have hu := (fork_frame P m keep r f hH hD hs).1
  have hu' := (fork_frame P m keep r h hH hD hs).1
  rw [hg] at hu
  rw [hg'] at hu'
  change (g:ℤ)*A.2 = _ at hu
  change (g:ℤ)*B.2 = _ at hu'
  have hd := second_position_determinant P m keep r f h hH b hb hb'
  rw [frame_det r.1.1.val.1 _ _ (P.state_props r.1.1.property).1] at hd
  apply hcopI.dvd_of_dvd_mul_left
  convert dvd_neg.mpr hd using 1
  change (g:ℤ) * (A.1 * B.2 - B.1 * A.2) = -(A.1 * _ - B.1 * _)
  linear_combination A.1 * hu' - B.1 * hu

set_option maxHeartbeats 1600000 in
theorem changed_coordinate_ne_zero (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f : Fork (splitLive P (liveStorage P m keep)) r)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) :
    let d := r.2.val
    let d' := f.1.2.val
    let g := d.gcd d'
    let e := d/g
    1 < e → (framePoint r.1.1.val.1 f.1.1.1.val.1 g).2 ≠ 0 := by
  intro d d' g e he hz
  let A := framePoint r.1.1.val.1 f.1.1.1.val.1 g
  let e' := d'/g
  let b := r.1.1.val.2 / d
  let b' := f.1.1.1.val.2 / d'
  let c := f.2.val.1.val.2
  let s := c/d.lcm d'
  obtain ⟨hu,hrel,ht,_⟩ := fork_frame P m keep r f hH hD hs
  change A.2 = 0 at hz
  have hp := primitive_frame_point _ _ _ (P.state_props r.1.1.property).1 (P.state_props f.1.1.1.property).1 hu
  change IsCoprime A.1 A.2 at hp
  rw [hz, Int.isCoprime_iff_gcd_eq_one, Int.gcd_zero_right] at hp
  change (A.1:ℝ) + (A.2:ℝ)*_ ∈ Set.Icc (1/16:ℝ) 16 at ht
  rw [hz] at ht
  have hjpos : 0 < (A.1:ℝ) := by linarith [ht.1]
  have hji : 0 < A.1 := by exact_mod_cast hjpos
  have hj : A.1 = 1 := by rw [← Int.natAbs_of_nonneg hji.le, hp]; rfl
  change A.2*_ = A.1*(e:ℤ)*b - (e':ℤ)*b' + (1-A.1)*(e:ℤ)*e'*s at hrel
  rw [hj,hz] at hrel
  have hbeI : (e:ℤ)*b = (e':ℤ)*b' := by linarith
  have hbe : e*b = e'*b' := by exact_mod_cast hbeI
  obtain ⟨_,_,_,_,hc,_,_,_,hbc,_,hcop,_⟩ := fork_arithmetic P m keep r f hH hD
  change c = g*e*e'*s at hc
  change Nat.Coprime b' c at hbc
  change Nat.Coprime (g*e) e' at hcop
  have hec : e ∣ c := hc ▸ (dvd_mul_left e g).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hc' := hcop.coprime_dvd_left (dvd_mul_left e g)
  have hed : e ∣ b' := hc'.dvd_of_dvd_mul_left (hbe ▸ dvd_mul_right e b)
  have h1 : e ∣ 1 := hbc.gcd_eq_one ▸ Nat.dvd_gcd hed hec
  exact (not_le_of_gt he) (Nat.le_of_dvd Nat.one_pos h1)

set_option maxHeartbeats 1600000 in
def forkKey (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f : Fork (splitLive P (liveStorage P m keep)) r) : Point × ℕ × ℕ :=
  (f.1.1.1.val.1, f.1.2.val / r.2.val.gcd f.1.2.val, f.2.val.1.val.2 / r.2.val.lcm f.1.2.val)

set_option maxHeartbeats 1600000 in
/-- For fixed `b'` and `g` a changed fork is determined by `(z,e',s)`; in
particular the C.26 count may count triples without a further multiplicity. -/
theorem forkKey_inj (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (S : Finset (Fork (splitLive P (liveStorage P m keep)) r))
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (b' g : ℕ) (he : 1 < r.2.val/g)
    (hm : ∀ f ∈ S, r.2.val.gcd f.1.2.val = g ∧ b' = f.1.1.1.val.2 / f.1.2.val) :
    Set.InjOn (forkKey P m keep r) (S : Set _) := by
  intro f hf k hk eq
  have hz := congrArg Prod.fst eq
  have he' := congrArg (fun a : Point × ℕ × ℕ => a.2.1) eq
  have hsig := congrArg (fun a : Point × ℕ × ℕ => a.2.2) eq
  change f.1.1.1.val.1 = k.1.1.1.val.1 at hz
  change f.1.2.val / _ = k.1.2.val / _ at he'
  rw [(hm f hf).1, (hm k hk).1] at he'
  change f.2.val.1.val.2 / _ = k.2.val.1.val.2 / _ at hsig
  obtain ⟨_,_,_,hdf,hcf,_,_,_,_,_,_,_⟩ := fork_arithmetic P m keep r f hH hD
  obtain ⟨_,_,_,hdk,hck,_,_,_,_,_,_,_⟩ := fork_arithmetic P m keep r k hH hD
  rw [(hm f hf).1] at hdf hcf
  rw [(hm k hk).1] at hdk hck
  have hd : f.1.2.val = k.1.2.val := hdf.trans ((congrArg (g * ·) he').trans hdk.symm)
  have hc : f.2.val.1.val.2 = k.2.val.1.val.2 := hcf.trans (by rw [he', hsig]; exact hck.symm)
  obtain ⟨rf, ff⟩ := (mem_filter.mp f.2.property).2
  obtain ⟨rk, kk⟩ := (mem_filter.mp k.2.property).2
  have hnon := changed_coordinate_ne_zero P m keep r f hH hD hs
  dsimp only at hnon
  rw [(hm f hf).1] at hnon
  have hn := hnon he
  have hjf := (fork_frame P m keep r f hH hD hs).2.1
  have hjk := (fork_frame P m keep r k hH hD hs).2.1
  rw [(hm f hf).1, ← (hm f hf).2] at hjf
  rw [(hm k hk).1, ← (hm k hk).2, ← hz, ← he', ← hsig] at hjk
  have hxx := mul_left_cancel₀ hn (hjf.trans hjk.symm)
  have hw := (P.state_props r.1.1.property).1
  have hdet := (raw_det P m keep hD rf.1).trans
    ((congrArg (fun c : ℕ => (c:ℤ) - (r.1.1.val.2:ℤ)) hc).trans (raw_det P m keep hD rk.1).symm)
  have hvpt := coord_injective hw hxx hdet
  have hmem := (terminal_memory P m keep r rf).trans (terminal_memory P m keep r rk).symm
  have hy : f.2.val = k.2.val := Prod.ext (Subtype.ext (Prod.ext hvpt hc)) hmem
  have hlabel (t : Fork (splitLive P (liveStorage P m keep)) r) (ht : t ∈ S) :
      t.1.1.1.val.2 = b' * t.1.2.val := by
    have hrc := (mem_filter.mp t.2.property).2.2
    have hdiv : t.1.2.val ∣ t.1.1.1.val.2 := hrc.2 ▸ Nat.gcd_dvd_left _ _
    rw [(hm t ht).2]; exact (Nat.div_mul_cancel hdiv).symm
  have hZ : f.1.1.1.val = k.1.1.1.val := Prod.ext hz (by rw [hlabel f hf, hlabel k hk, hd])
  have hmatch (t : SplitRow P) (ht : t ∈ ({f.1,k.1} : Finset (SplitRow P))) :
      splitLive P (liveStorage P m keep) t f.2.val := by
    obtain h | h := Finset.mem_insert.mp ht
    · exact h ▸ ff
    · rw [Finset.mem_singleton.mp h, hy]; exact kk
  have hrow := row_injective_at P m keep f.2.val _ hmatch (x₁ := f.1) (by simp) (x₂ := k.1) (by simp) hZ
  obtain ⟨j,q⟩ := f
  obtain ⟨j',q'⟩ := k
  change j = j' at hrow
  subst j'
  exact congrArg (Sigma.mk j) (Subtype.ext hy)

end
end GoldbachAppendixC.Pure
