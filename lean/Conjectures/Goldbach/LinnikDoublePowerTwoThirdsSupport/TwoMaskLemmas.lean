import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod

/- TwoMask -/
section

/-! Frequency regions for the two-shift estimate.
Our period H includes 2. The mask is an inverse image under multiplication
by H, so every Fourier translate arising from a weight of period H preserves it. -/
namespace Lin2
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section

def expo : ℝ := 499999999 / 1000000000

def cutoff (N : ℕ) : ℕ := ⌊(N:ℝ)^expo⌋₊

def distZ (x : ℝ) : ℝ := ‖(x : AddCircle (1:ℝ))‖

def far (H N : ℕ) (x : ℝ) : Prop :=
  ∀ q ∈ Icc 1 (cutoff N), (H:ℝ) / Real.sqrt N < distZ ((H:ℝ)*q*x)

def minor (H N : ℕ) : Set ℝ := {x | x ∈ line ∧ far H N x}

def major (H N : ℕ) : Set ℝ := line \ minor H N

def band (L : ℕ) (r : ℝ) : Set ℝ := {x | r ≤ ‖tilt (1/50) L x‖}

end
end Lin2

end

/- TwoMaskLemmas -/
section

/-! Invariance of the frequency mask. The indicator argument for the last
lemma generalizes the #2753 team's restricted_translate in
BlueLinnikSubpowerTripleVariance.FiberTests (FiberProj). -/

namespace Lin2
open Finset MeasureTheory

private theorem measurableSet_far (H N : ℕ) : MeasurableSet {x | far H N x} := by
  simp_rw [far, Set.ofPred_forall]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
  have hc : Continuous fun x : ℝ => (H : ℝ) * q * x := continuous_const.mul continuous_id
  exact measurableSet_lt measurable_const
    (((AddCircle.continuous_mk' (1 : ℝ)).comp hc).norm.measurable)

theorem measurableSet_minor (H N : ℕ) : MeasurableSet (minor H N) :=
  measurableSet_Ioc.inter (measurableSet_far H N)

theorem measurableSet_major (H N : ℕ) : MeasurableSet (major H N) :=
  measurableSet_Ioc.diff (measurableSet_minor H N)

theorem minor_subset (H N : ℕ) : minor H N ⊆ line := fun _ hx => hx.1

theorem major_subset (H N : ℕ) : major H N ⊆ line := fun _ hx => hx.1

theorem far_shift (N : ℕ) {H : ℕ} (hH : 0 < H) (j : ℤ) (x : ℝ) :
    far H N (x + (j : ℝ) / H) ↔ far H N x := by
  have h0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hq (q : ℕ) :
      distZ ((H : ℝ) * q * (x + (j : ℝ) / H)) = distZ ((H : ℝ) * q * x) := by
    have hd : (H : ℝ) * q * (x + (j : ℝ) / H) =
        (H : ℝ) * q * x + ((q : ℤ) * j) • (1 : ℝ) := by
      rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      field_simp
    rw [hd, distZ, distZ, AddCircle.coe_add, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero, add_zero]
  simp only [far, hq]

theorem far_one (N : ℕ) {H : ℕ} (hH : 0 < H) {x : ℝ} (hf : far H N x)
    {q : ℕ} (h : q ∈ Icc 1 (cutoff N)) :
    1 / Real.sqrt N < distZ ((q : ℝ) * x) := by
  have hb : distZ ((H : ℝ) * q * x) ≤ (H : ℝ) * distZ ((q : ℝ) * x) := by
    rw [mul_assoc, ← nsmul_eq_mul, distZ, distZ, AddCircle.coe_nsmul]
    exact norm_nsmul_le
  have hpos : (0 : ℝ) < H := by exact_mod_cast hH
  apply (mul_lt_mul_iff_right₀ hpos).mp
  rw [← mul_div_assoc, mul_one]
  exact (hf q h).trans_le hb

theorem minor_shift (N : ℕ) {H : ℕ} (hH : 0 < H) (j : ℤ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) :
    (∫ x in minor H N, f (x + (j : ℝ) / H)) = ∫ x in minor H N, f x := by
  classical
  let A := {x | far H N x}
  let c : ℝ := (j : ℝ) / H
  have ha : MeasurableSet A := measurableSet_far H N
  have hp : Function.Periodic (A.indicator f) 1 := by
    intro x
    have hx : x + 1 ∈ A ↔ x ∈ A := by
      have h0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
      change far H N (x + 1) ↔ far H N x
      simpa only [Int.cast_natCast, div_self h0] using
        far_shift N hH (H : ℤ) x
    exact if_congr hx (hf x) rfl
  have hs : A.indicator (fun x => f (x + c)) = fun x => A.indicator f (x + c) := by
    funext x
    exact if_congr (far_shift N hH j x).symm rfl rfl
  change (∫ x in Set.Ioc (0:ℝ) 1 ∩ A, f (x + c)) = ∫ x in Set.Ioc (0:ℝ) 1 ∩ A, f x
  rw [← setIntegral_indicator ha, ← setIntegral_indicator ha, hs,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm 1 c] using hp.intervalIntegral_add_eq c 0

end Lin2

end
