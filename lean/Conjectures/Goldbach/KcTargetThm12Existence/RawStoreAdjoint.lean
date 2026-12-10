import Conjectures.Goldbach.KcTargetThm12Existence.StoreAllAdapter
import Conjectures.Goldbach.KcTargetThm12Existence.Incidence

-- From StoreAllGram.
section

open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def storeKernelOn (G : P.states → Prop) (m : ℕ) (x y : P.Space) : ℂ :=
  if (G x.1 ∧ G y.1) ∧ P.storeAllLive m x y then
    P.kernelMatrix (rawKernel P.ψ P.Y) m x y else 0

theorem sum_storeBlocksOn (G : P.states → Prop) (m : ℕ) (f g : P.Space → ℝ) :
    (∑ n, ∑ r : P.StoreRow, ∑ v : P.states,
      P.storeBlockOn G m n r v * (P.storeRowVector f n r * g (v, n))) =
    ∑ x : P.Space, ∑ y : P.Space,
      if (G x.1 ∧ G y.1) ∧ P.storeAllLive m x y then f x * g y else 0 := by
  let f' (x : P.Space) := if G x.1 then f x else 0
  let g' (y : P.Space) := if G y.1 then g y else 0
  calc
    _ = ∑ n, ∑ r : P.StoreRow, ∑ v : P.states,
      P.storeBlock m n r v * (P.storeRowVector f' n r * g' (v, n)) := by
        refine Finset.sum_congr rfl fun n _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases hx : G r.1.1 <;> by_cases hy : G v <;>
          simp [storeBlockOn, storeRowVector, f', g', hx, hy]
    _ = ∑ x : P.Space, ∑ y : P.Space,
      if P.storeAllLive m x y then f' x * g' y else 0 := P.sum_storeBlocks m f' g'
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : G x.1 <;> by_cases hy : G y.1 <;>
        simp [f', g', hx, hy]

/-- The C.2 Gram bound on the live blocks gives the store-all contribution to
the weighted operator norm, with the strongly good test supplied as a mask. -/
theorem storeAll_contraction_of_gram (G : P.states → Prop) (m : ℕ)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hY : 0 < P.Y) (hJ : P.Jp.card = P.k)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hV : 0 < VV P.lam P.H P.Jp) {Q : ℝ} (hQ : 0 ≤ Q)
    (hgram : ∀ n r, ∑ s, ∑ v, P.storeBlockOn G m n r v * P.storeBlockOn G m n s v ≤ Q) :
    weightedBound P.weight (P.storeKernelOn G m)
      (P.scalarFactor * Real.sqrt (1 / (P.Y : ℝ)) * Real.sqrt (Q * P.slotNumber)) := by
  intro x y
  let coeff := P.scalarFactor * Real.sqrt (1 / (P.Y : ℝ))
  let f (u : P.Space) := Real.sqrt (P.weight u) * ‖x u‖
  let g (v : P.Space) := Real.sqrt (P.weight v) * ‖y v‖
  let mass := ∑ u : P.Space, ∑ v : P.Space,
    if (G u.1 ∧ G v.1) ∧ P.storeAllLive m u v then f u * g v else 0
  have hcoeff : 0 ≤ coeff := mul_nonneg (P.factor_nonneg hV) (Real.sqrt_nonneg _)
  have hf : ∑ u, f u ^ 2 = energy P.weight x := by
    exact Finset.sum_congr rfl fun u _ => by simp only [f, mul_pow, Real.sq_sqrt (P.weight_nonneg u)]
  have hg : ∑ v, g v ^ 2 = energy P.weight y := by
    exact Finset.sum_congr rfl fun v _ => by simp only [g, mul_pow, Real.sq_sqrt (P.weight_nonneg v)]
  have hx : 0 ≤ energy P.weight x := hf ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hy : 0 ≤ energy P.weight y := hg ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ha (n : P.Memory) (r : P.StoreRow) (v : P.states) : 0 ≤ P.storeBlockOn G m n r v := by
    unfold storeBlockOn storeBlock
    split <;> positivity
  have hmassSq : mass ^ 2 ≤ (Q * (P.slotNumber : ℝ)) * energy P.weight x * energy P.weight y := by
    have hinc := KCSevenMinor.incidence_blocks_le (P.storeBlockOn G m) ha hQ hgram
      (P.storeRowVector f) (fun n v => g (v, n))
    rw [P.sum_storeBlocksOn, P.storeCols_energy] at hinc
    calc
      _ ≤ Q * (∑ n, ∑ r, P.storeRowVector f n r ^ 2) * ∑ v, g v ^ 2 := hinc
      _ ≤ Q * ((P.slotNumber : ℝ) * ∑ u, f u ^ 2) * ∑ v, g v ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P.storeRows_energy hH hJ f) hQ)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by rw [hf, hg]; ring
  have hmass : mass ≤ Real.sqrt (Q * P.slotNumber) *
      length₂ P.weight x * length₂ P.weight y := by
    apply le_of_sq_le_sq _ (by unfold length₂; positivity)
    unfold length₂
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hQ (Nat.cast_nonneg _)),
      Real.sq_sqrt hx, Real.sq_sqrt hy]
    exact hmassSq
  have hmajorize : ‖pairing P.weight x (matVec (P.storeKernelOn G m) y)‖ ≤ coeff * mass := by
    rw [pairing_double_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_)
    dsimp only [mass]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : (G u.1 ∧ G v.1) ∧ P.storeAllLive m u v
    · simp only [storeKernelOn, ite_eq_left h, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (P.weight_nonneg u)]
      calc
        _ = P.weight u * ‖P.kernelMatrix (rawKernel P.ψ P.Y) m u v‖ * (‖x u‖ * ‖y v‖) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (P.storeAll_normalized_entry hH hD hY hη hψ hV h.2)
          (by positivity)).trans_eq (by dsimp only [coeff, f, g]; ring)
    · simp only [storeKernelOn, ite_eq_right h, zero_mul, mul_zero, norm_zero, le_refl]
  exact hmajorize.trans ((mul_le_mul_of_nonneg_left hmass hcoeff).trans_eq (by
    dsimp only [coeff]
    ring))

end

end KcThm26.CM.MomentParams

end

-- From RawStoreAdjoint.
section

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical
open scoped BigOperators

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

theorem weight_pos_of_V (hV : 0 < VV P.lam P.H P.Jp) (x : P.Space) : 0 < P.weight x := by
  unfold weight
  apply mul_pos
  · unfold κ
    exact div_pos (pow_pos (by exact_mod_cast Nat.factorial_pos _) _) (pow_pos hV _)
  · refine Finset.prod_pos fun q _ => ?_
    unfold lineMass atom
    split <;> positivity

set_option maxHeartbeats 1200000 in
theorem raw_weight_adjoint (hψ : ∀ t, P.ψ (-t) = P.ψ t) (m : ℕ) (x y : P.Space) :
    (P.weight x : ℂ) * P.kernelMatrix (rawKernel P.ψ P.Y) m x y =
      (P.weight y : ℂ) * star (P.kernelMatrix (rawKernel P.ψ P.Y) m y x) := by
  have hA : P.allowed y.1.val x.1.val ↔ P.allowed x.1.val y.1.val := ⟨P.allowed_symm, P.allowed_symm⟩
  by_cases ha : P.allowed x.1.val y.1.val
  · have hfreq : frequency y.1.val x.1.val = -frequency x.1.val y.1.val := by
      unfold frequency
      rw [Nat.gcd_comm y.1.val.2 x.1.val.2,
        show det y.1.val.1 x.1.val.1 = -det x.1.val.1 y.1.val.1 by unfold det; ring,
        neg_neg, change_sign_div ha.2.2.2.2, neg_neg]
    have hpf : P.prefactor y.1.val x.1.val = P.prefactor x.1.val y.1.val := by
      unfold prefactor
      rw [Nat.gcd_comm y.1.val.2 x.1.val.2]
      ring
    have hflow :
        (P.weight x : ℂ) * (P.lineTransition x.1.val x.2 y.1.val y.2 : ℂ) =
          (P.weight y : ℂ) * (P.lineTransition y.1.val y.2 x.1.val x.2 : ℂ) := by
      exact_mod_cast P.weight_transition x y
    let K := rawKernel P.ψ P.Y
    have hr : K (frequency y.1.val x.1.val) (incoming y.1.val x.1.val) (departing y.1.val x.1.val) =
        star (K (frequency x.1.val y.1.val) (incoming x.1.val y.1.val) (departing x.1.val y.1.val)) := by
      rw [hfreq]
      have hi : incoming y.1.val x.1.val = departing x.1.val y.1.val := by simp [incoming, departing, divisor, Nat.gcd_comm]
      have hd : departing y.1.val x.1.val = incoming x.1.val y.1.val := by simp [incoming, departing, divisor, Nat.gcd_comm]
      rw [hi, hd]
      exact raw_symmetry hψ P.Y _ _ _
    by_cases hs : (P.support x.2).card ≤ m ∧ (P.support y.2).card ≤ m
    · have he₁ : P.kernelMatrix K m x y =
          (P.prefactor x.1.val y.1.val : ℂ) *
            K (frequency x.1.val y.1.val) (incoming x.1.val y.1.val) (departing x.1.val y.1.val) *
              (P.lineTransition x.1.val x.2 y.1.val y.2 : ℂ) :=
        ite_eq_left ⟨hs.1, hs.2, ha⟩
      have he₂ : P.kernelMatrix K m y x =
          (P.prefactor y.1.val x.1.val : ℂ) *
            K (frequency y.1.val x.1.val) (incoming y.1.val x.1.val) (departing y.1.val x.1.val) *
              (P.lineTransition y.1.val y.2 x.1.val x.2 : ℂ) :=
        ite_eq_left ⟨hs.2, hs.1, hA.mpr ha⟩
      change (P.weight x : ℂ) * P.kernelMatrix K m x y = (P.weight y : ℂ) * star (P.kernelMatrix K m y x)
      rw [he₁, he₂, hpf, hr]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
      linear_combination
        (P.prefactor x.1.val y.1.val : ℂ) *
          K (frequency x.1.val y.1.val) (incoming x.1.val y.1.val) (departing x.1.val y.1.val) * hflow
    · have hxy : P.kernelMatrix K m x y = 0 := ite_eq_right (fun hn => hs ⟨hn.1, hn.2.1⟩)
      have hyx : P.kernelMatrix K m y x = 0 := ite_eq_right (fun hn => hs ⟨hn.2.1, hn.1⟩)
      change (P.weight x : ℂ) * P.kernelMatrix K m x y = (P.weight y : ℂ) * star (P.kernelMatrix K m y x)
      rw [hxy, hyx, star_zero, mul_zero, mul_zero]
  · simp [kernelMatrix, ha, hA.not.mpr ha]

def storeKernelOnRev (G : P.states → Prop) (m : ℕ) (x y : P.Space) : ℂ :=
  if (G x.1 ∧ G y.1) ∧ P.storeAllLive m y x then
    P.kernelMatrix (rawKernel P.ψ P.Y) m x y else 0

theorem storeAll_pair_contraction_of_gram (G : P.states → Prop) (m : ℕ)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hY : 0 < P.Y) (hJ : P.Jp.card = P.k)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hψe : ∀ t, P.ψ (-t) = P.ψ t) (hV : 0 < VV P.lam P.H P.Jp) {Q : ℝ} (hQ : 0 ≤ Q)
    (hgram : ∀ n r, ∑ s, ∑ v, P.storeBlockOn G m n r v * P.storeBlockOn G m n s v ≤ Q) :
    weightedBound P.weight (fun x y => P.storeKernelOn G m x y + P.storeKernelOnRev G m x y)
      (2 * ((P.scalarFactor * Real.sqrt (1 / (P.Y : ℝ))) * Real.sqrt (Q * P.slotNumber))) := by
  have h := P.storeAll_contraction_of_gram G m hH hD hY hJ hη hψ hV hQ hgram
  have he (x y : P.Space) : (P.weight x : ℂ) * P.storeKernelOnRev G m x y =
      (P.weight y : ℂ) * star (P.storeKernelOn G m y x) := by
    have hc : (G x.1 ∧ G y.1) ∧ P.storeAllLive m y x ↔
        (G y.1 ∧ G x.1) ∧ P.storeAllLive m y x := and_congr and_comm Iff.rfl
    by_cases hcase : (G x.1 ∧ G y.1) ∧ P.storeAllLive m y x
    · rw [storeKernelOnRev, ite_eq_left hcase, storeKernelOn, ite_eq_left (hc.mp hcase)]
      exact P.raw_weight_adjoint hψe m x y
    · rw [storeKernelOnRev, ite_eq_right hcase, storeKernelOn, ite_eq_right (hc.not.mp hcase),
        star_zero, mul_zero, mul_zero]
  have hp := bound_sum h (bound_transpose h he)
  convert hp using 1
  ring

end

end KcThm26.CM.MomentParams

end
