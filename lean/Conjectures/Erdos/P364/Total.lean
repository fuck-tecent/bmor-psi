import Conjectures.Erdos.P364.BaseState
import Conjectures.Erdos.P364.Rebate

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- QFee.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open WindowPrice Spectral
open Real NumberField
open scoped Classical BigOperators

namespace QCalibration.State.Regular

variable {K : Type} [Field K] [NumberField K] {s : QInput K} {q : ℕ} {A : Type}
  [Fintype A] {S : State s q A} {g : Rate} {ε : ℝ}
  (hr : S.Regular g ε)
include hr

private theorem fee_marker (i : A × Letter s.m) (z : Slot K) (hlen : z.band.len = s.band.len) :
    S.κ * (S.P.marker i z S.top).fee ≤
      S.P.angle.ω * q *
        (2 * (S.κ * (S.P.angle.leaf z.band).width) *
          ((S.P.leaf i).width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) := by
  let D := S.P.angle.leaf z.band
  have hpsi : psi (D.lo / D.hi) ≤ psi (s.band.lo / s.band.hi) :=
    psi_le_of_len (hlen.ge.trans (S.P.angle.leaf_len_ge z.band))
  rw [theta_eq_psi]
  have hk := S.κ_pos
  have hw := S.P.angle.omega_pos
  have hd := D.width_pos
  refine (mul_le_mul_of_nonneg_left (S.P.fee_marker_le i z S.top (hr.shaped i)) hk.le).trans ?_
  linear_combination (S.κ * 2 * S.P.angle.ω * q * D.width) * hpsi

variable [Nonempty A]

theorem fee_old_le :
    S.κ * S.oldMarks.fee / S.denom ≤
      S.h * (Fintype.card (Letter s.m) *
        (2 * (3 / exp (g.r 49000)) *
          max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)))) := by
  rw [div_le_iff₀' hr.denom_pos, h, Finset.expect_mul, ← S.sum_eq_denom, S.oldMarks_eq_sum]
  let M := max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))
  let c := 2 * (3 / exp (g.r 49000)) * M
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ _ : S.old x, ∑ _ : Letter s.m, S.P.angle.ω * q * c := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun i _ =>
        (hr.fee_marker (x,i) z (hr.len x z Multiset.coe_mem)).trans ?_
      have hw := S.P.angle.omega_pos
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hk := S.κ_pos
      have hd := (S.P.angle.leaf z.1.band).width_pos
      apply mul_le_mul_of_nonneg _ _ (by positivity) (le_max_left ..)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (mul_le_mul_of_nonneg_left (S.P.angle.leaf_width_crude _) hk.le).trans ?_
        rw [← mul_div_assoc, mul_comm S.κ, ← div_div_eq_mul_div]
        exact div_le_div_of_nonneg_left (by norm_num) (exp_pos _)
          (hr.freq x z Multiset.coe_mem).1
      · exact le_max_of_le_right (add_le_add (hr.width_le _) le_rfl)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Multiset.card_coe, nsmul_eq_mul]
      rw [mul_left_comm _ (S.P.angle.ω * _), mul_left_comm _ (S.P.angle.ω * _)]

theorem fee_new_le [IsGalois ℚ K] :
    S.κ * S.newMarks.fee / S.denom ≤
      s.k *
        (2 * (S.P.angle.leaf s.band).width *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) := by
  set C := OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε
  rw [div_le_iff₀' hr.denom_pos, width,
    ← Finset.expect_const (s := (Finset.univ : Finset A)) Finset.univ_nonempty C,
    ← Finset.expect_add_distrib, Finset.mul_expect, Finset.mul_expect,
    ← S.sum_eq_denom, S.newMarks_eq_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm (S.P.angle.ω * _), QInput.k, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun τ _ => (hr.fee_marker _ _ (s.band.len_scale _ S.κ_pos)).trans ?_
  rw [hr.width_flat x _ (.inr 0)]
  dsimp only
  rw [band, S.P.angle.leaf_scale, Band.width_scale, mul_div_cancel₀ _ S.κ_pos.ne']

end QCalibration.State.Regular
end OAI.NumberTheory.Beal

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.State

open WindowPrice Spectral
open Real NumberField Filter

variable {K : Type} [Field K] [NumberField K] (s : QInput K)

theorem eventually_old_fee :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.oldMarks.fee / S.denom ≤ g.r (-10000000) := by
  filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
    Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.band)] with
    g hcard hdisc htheta q A _ _ S ε hr hε
  refine hr.fee_old_le.trans ?_
  exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (h_nonneg S)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (Regular.h_le hr))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (Fintype.card (Letter s.m))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (Fintype.card (Letter s.m)) (g.n 1) hcard))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 2) (Rate.Ladder.Fits.div (Rate.Ladder.Fits.lit g 3) (Rate.Ladder.Fits.exp (Rate.Ladder.Fits.home g (Int.ofNat 49000) (Eq.refl true))))) (Rate.Ladder.Fits.max (Rate.Ladder.Fits.zero g) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.home g (Int.ofNat 510000) (Eq.refl true)) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.add (Rate.Ladder.Fits.div (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hdisc) (Rate.Ladder.Fits.lit g 2)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) htheta)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε))))))) (Rate.Ladder.Fits.home g (Int.negSucc 9999999) (Eq.refl true)) (Eq.refl true)

theorem eventually_fee [IsGalois ℚ K] :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.marks.fee / S.denom ≤
          4 * s.k * s.band.width *
            (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)) +
            g.r (-9000000) := by
  filter_upwards [eventually_old_fee s, Rate.big_n (s.k),
    Rate.small s.band.pos, Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.band)] with
    g hold hrank hlo hdisc htheta q A _ _ S ε hr hε
  rw [marks, map_add, mul_add, add_div]
  refine (add_le_add (hold S hr hε) hr.fee_new_le).trans ?_
  have err : g.r (-10000000) +
      s.k *
        (2 * ((S.P.angle.leaf s.band).width - 2 * s.band.width) *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) ≤
      g.r (-9000000) := by
    exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.home g (Int.negSucc 9999999) (Eq.refl true)) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (s.k)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (s.k) (g.n 1) hrank))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 2) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (Angle.leaf_width_sub S.P.angle s.band).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.div (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 6) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.P.angle.η (g.r (-1000000000)) hr.eta)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.P.angle.η (g.r (-1000000000)) hr.eta)))) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hlo)) (Angle.leaf_width_sub S.P.angle s.band).2))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 510000) (Eq.refl true)) (Regular.avg_width_le hr)) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.add (Rate.Ladder.Fits.div (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hdisc) (Rate.Ladder.Fits.lit g 2)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) htheta)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε)))))) (Rate.Ladder.Fits.home g (Int.negSucc 8999999) (Eq.refl true)) (Eq.refl true)
  linear_combination err

end OAI.NumberTheory.Beal.QCalibration.State

end
end
end
end

/- QTotal.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QSpectralBound

open WindowPrice QCalibration Spectral Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : QInput K}
  {q : ℕ} {A : Type} [Fintype A]
  (z : Scene s) (S : State s q A)

def Scene.change (v : FinPlace K) : ℝ :=
  (2 * s.k * s.band.len * z.t + Module.finrank ℚ K * (s.flag v).w * s.S v)

theorem Scene.charge_eq [IsGalois ℚ K] (v : FinPlace K) :
    charge s v = z.gain v + 4 * z.loss v - z.change v := by
  unfold charge summand gain change
  rw [← s.two_k]
  ring

def backlog : ℝ :=
  4 * s.Δ * s.band.len * S.h

def margin (g : Rate) : ℝ :=
  6 * S.P.angle.η * (Fintype.card (Letter s.m) * S.h + s.k) +
    g.r 40000 / S.top

def Scene.penalty : ℝ :=
  (2 + 4 * s.k * s.band.width) + 1 +
    ∑ v ∈ z.small, (3 * v.place.weight + 1)

structure Balanced (g : Rate) (ε : ℝ) : Prop where
  oldFee : S.κ * S.oldMarks.fee / S.denom ≤ ε
  fee : S.κ * S.marks.fee / S.denom ≤
    4 * s.k * s.band.width *
      (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)) + ε
  low (v) : v ∈ z.small →
    margin S g * z.low - (z.low / S.top) * (z.change v + ε) ≤ ε
  solvency : ∃ P : Finset Nat.Primes, Disjoint z.small (overPrimes K P) ∧
    backlog S - ε ≤ ∑ p ∈ P, (S.rebate p - margin S g * Echo.depth s.band p)

structure Settled (g : Rate) (ε : ℝ) (m : ℕ) (C : TestPrice K)
    (W : FinPlace K → TestPrice K) : Prop where
  ready : Ready z S m (g.r 500000)
  record : Record z S m (g.r 500000) C W
  good : S.Good C z.U z.t z.small g ε m
  balanced : Balanced z S g ε

private theorem margin_identity (g : Rate) (l : ℝ) (h : 0 < S.top) :
    margin S g * l = capAt S l + l / S.top * (g.r 40000 - S.budget) := by
  unfold margin capAt State.budget
  field_simp
  ring

namespace Settled

variable {z S} {g : Rate} {ε : ℝ} {m : ℕ} {C : TestPrice K} {W : FinPlace K → TestPrice K}
  (h : Settled z S g ε m C W)
include h

private theorem recede (v : FinPlace K)
    (T : Test K S.P.env) (ht : T.Taps)
    {anchor change : ℝ}
    (moved : S.cost C (S.marks + T) ≤ anchor + change)
    (bare : S.cost C T ≤ anchor - S.budget + g.r 40000)
    {l saving : ℝ} (hn : 0 ≤ l) (hl : l ≤ S.top)
    (shallow_bound : S.cost (W v) (shallow S l) ≤ capAt S l - saving) :
    saving - change - (margin S g * l - l / S.top * change) ≤
      anchor - S.cost (W v) (S.marks + T) := by
  rw [margin_identity _ _ _ h.ready.top_pos]
  have r := h.record.recession v T ht l hn hl
  have hr0 := div_nonneg hn h.ready.top_pos.le
  have hr1 := sub_nonneg.mpr ((div_le_one h.ready.top_pos).mpr hl)
  linear_combination r + shallow_bound + (1-l/S.top)*moved + (l/S.top)*bare

theorem far_lower (v : FinPlace K) (hv : v ∉ z.small) :
    S.rebate v.resPrime - margin S g * Echo.depth s.band v.resPrime ≤
      S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.pureTest z.U z.t) := by
  simpa only [sub_zero, mul_zero] using!
    h.recede v _ (S.taps_taps _) (change := 0) (by rw [add_zero]; exact le_rfl) h.good.pureBare
      (Echo.depth_pos _ _).le ((Echo.depth_le ..).trans h.ready.far_le) (h.record.far v hv)

private theorem mixed_lower (v : FinPlace K) (hv : v ∈ z.small) :
    4 * z.loss v - z.change v - 2*ε ≤
      S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.mixTest z.U z.t v) := by
  have hm : S.cost C (S.mixTest z.U z.t v) ≤
      S.cost C (S.pureTest z.U z.t) + (z.change v + ε) := by
    rw [← add_assoc]
    exact h.good.mixed v hv
  refine le_trans ?_
    (h.recede v _ (S.taps_taps _) hm (h.good.mixedBare v hv)
      z.low_pos.le h.ready.low_le (h.record.near v hv))
  linear_combination h.balanced.low v hv

variable [IsGalois ℚ K]

theorem near_lower (v : FinPlace K) (hv : v ∈ z.small) :
    v.place.weight * charge s v - (3 * v.place.weight + 1) * ε ≤
      v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
  have reserve : S.cost C S.archive + S.resCost .idle m (g.r 500000) ≤
      S.cost C (S.archivePlus m (g.r 500000)) + ε :=
    h.good.sharp
  have plus := (h.record.archivePlus v).trans h.balanced.oldFee
  have hw := v.place.weight_pos
  rw [z.charge_eq]
  linear_combination plus + v.place.weight *
    (reserve + h.record.archive v + h.record.exchange v hv + h.mixed_lower v hv)

private theorem neutral_rhs :
    S.cost C (S.pureTest z.U (z.t - s.Δ)) -
      S.cost C (S.pureTest z.U z.t) + S.κ * S.marks.fee / S.denom ≤
    targetR s + backlog S + (2 + 4 * s.k * s.band.width) * ε := by
  have hc := h.good.pure
  unfold State.b at hc
  unfold targetR backlog
  simp only [QInput.Δ, ← s.two_k] at hc ⊢
  linear_combination hc + h.balanced.fee

theorem bound : targetL s ≤ targetR s + z.penalty * ε := by
  obtain ⟨P,hd,hb⟩ := h.balanced.solvency
  have small :
      targetL s - (∑ v ∈ z.small, (3 * v.place.weight + 1)) * ε ≤
      ∑ v ∈ z.small, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
    rw [← z.sum_charge, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum h.near_lower
  have large :
      backlog S - ε ≤
      ∑ v ∈ overPrimes K P, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.pureTest z.U z.t)) := by
    refine hb.trans ?_
    rw [← sum_overPrimes K]
    refine Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (h.far_lower v ?_) v.place.weight_pos.le
    exact fun hv' => Finset.disjoint_left.mp hd hv' hv
  have joint := (add_le_add small large).trans ((h.record.neutral _ hd).trans h.neutral_rhs)
  unfold Scene.penalty
  linear_combination joint

end Settled
end OAI.NumberTheory.Beal.QSpectralBound

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QSpectralBound

open WindowPrice Spectral QCalibration Weighted
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : QInput K} (z : Scene s)

private theorem eventually_ready :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → Tree.Tuned (pay s) g S →
        ∀ {m : ℕ}, 0 < m → z.M ∣ m → Ready z S m (g.r 500000) := by
  filter_upwards [Rate.big_r z.U, Rate.big_r z.low, Rate.big_r (2 / s.band.lo)] with
    g hU hlow hfar q A _ S ε hr ht m hm hM
  exact {
    q_pos := by exact Rate.Ladder.Helper.nOfLt 0 q (Rate.Ladder.Fits.lt (Rate.Ladder.Fits.lit g 0) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 10000000) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (g.n 10000000) q hr.q_lo)) (Eq.refl true))
    m_pos := hm
    dvd := hM
    basal x := (hr.d_bounds x).1
    top x := by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 4) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (hr.d_bounds x).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (hr.d_bounds x).2)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hU))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top))) (Eq.refl true)
    ceil x := by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (hr.d_bounds x).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (hr.d_bounds x).2)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hU)) (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true)) (Eq.refl true)
    len := hr.len
    fixed := ht.1
    low_le := by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlow) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top))) (Eq.refl true)
    far_le := by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hfar) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top))) (Eq.refl true) }

private theorem eventually_margin (s : QInput K) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε →
        margin S g ∈ Set.Icc 0 (g.r (-150000)) := by
  filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
    Rate.big_n (s.k)] with g hcard hrank q A _ _ S ε hr
  unfold margin
  constructor
  · exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.zero g) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 6) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.P.angle.η (g.r (-1000000000)) hr.eta)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.P.angle.η (g.r (-1000000000)) hr.eta)))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (Fintype.card (Letter s.m))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (Fintype.card (Letter s.m)) (g.n 1) hcard))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (State.h_nonneg S)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (State.Regular.h_le hr)))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (s.k)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (s.k) (g.n 1) hrank))))) (Rate.Ladder.Fits.div (Rate.Ladder.Fits.home g (Int.ofNat 40000) (Eq.refl true)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top))))) (Eq.refl true)
  · exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 6) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.P.angle.η (g.r (-1000000000)) hr.eta)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.P.angle.η (g.r (-1000000000)) hr.eta)))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (Fintype.card (Letter s.m))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (Fintype.card (Letter s.m)) (g.n 1) hcard))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (State.h_nonneg S)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (State.Regular.h_le hr)))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (s.k)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (s.k) (g.n 1) hrank))))) (Rate.Ladder.Fits.div (Rate.Ladder.Fits.home g (Int.ofNat 40000) (Eq.refl true)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top))))) (Rate.Ladder.Fits.home g (Int.negSucc 149999) (Eq.refl true)) (Eq.refl true)

private def rangeOf (g : Rate) :=
  Echo.primes (g.r 48000) (g.r 71000)

private theorem eventually_disjoint :
    ∀ᶠ g : Rate in atTop, Disjoint z.small (overPrimes K (rangeOf g)) := by
  simp only [Finset.disjoint_left, mem_overPrimes]
  refine z.small.eventually_all.mpr fun v _ => ?_
  filter_upwards [Rate.big_r (log v.resPrime.val)] with g h hv
  have hlo := (Echo.mem_primes.mp hv).1
  exact not_lt.mpr (hlo.trans h) (by exact Rate.Ladder.Fits.lt (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.home g (Int.ofNat 48000) (Eq.refl true)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) h) hlo)) (Eq.refl true))

private theorem eventually_clear (hp : PrimeEstimate.Result) :
    ∀ᶠ g : Rate in atTop, Echo.Clear (g.r 48000) (g.r (-1000000)) := by
  obtain ⟨c,hc,h⟩ := Echo.eventually_clear hp
  filter_upwards [(Rate.tendsto_atTop (k := 48000) (by decide)).eventually h,
    Rate.small hc] with g hg hc'
  exact hg _ (by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.exp (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.neg (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hc')) (Rate.Ladder.Fits.sqrt (Rate.Ladder.Fits.home g (Int.ofNat 48000) (Eq.refl true))))) (Rate.Ladder.Fits.home g (Int.negSucc 999999) (Eq.refl true)) (Eq.refl true))

private theorem eventually_solvent (hp : PrimeEstimate.Result) (s : QInput K) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, g.r (-1) ≤ ε → S.Regular g ε → Tree.Tuned (pay s) g S →
        backlog S - ε ≤ ∑ p ∈ rangeOf g, (S.rebate p - margin S g * Echo.depth s.band p) := by
  filter_upwards [Rate.big_r (2 * (BealWork.SplitPrimes.C + 1)), Rate.big_r (log 4),
    eventually_clear hp, eventually_margin s, Rate.both s.band.pos,
    Rate.both s.band.hi_pos, Rate.big_r s.band.len, Rate.both s.delta_pos] with
    g hC h4 hc hm hlo hhi hlen hw q A _ _ S ε hε hr ht
  have hm' := hm S hr
  have hd := hc.sum_depth s.band (w := g.r 71000) (by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.home g (Int.ofNat 48000) (Eq.refl true)) (Rate.Ladder.Fits.home g (Int.ofNat 71000) (Eq.refl true)) (Eq.refl true))
  have herr :
      4 * s.Δ * g.r (-20000) * S.h +
        margin S g * (∑ p ∈ Echo.primes (g.r 48000) (g.r 71000), Echo.depth s.band p) ≤ ε := by
    exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 4) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hw.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hw.2))) (Rate.Ladder.Fits.home g (Int.negSucc 19999) (Eq.refl true))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (State.Regular.h_le hr))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) hm'.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 149999) (Eq.refl true)) hm'.2)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.div (Rate.Ladder.Fits.lit g 2) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hlo.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlo.2))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.sub (Rate.Ladder.Fits.home g (Int.ofNat 71000) (Eq.refl true)) (Rate.Ladder.Fits.home g (Int.ofNat 48000) (Eq.refl true))) (Rate.Ladder.Fits.home g (Int.negSucc 999999) (Eq.refl true)))) hd))) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hε) (Eq.refl true)
  have hc1 : Echo.Clear (g.r 48000) 1 := by
    intro x y hx hy
    refine (hc _ _ hx hy).trans ?_
    exact g.r_zero ▸ g.r_strictMono.monotone (by decide)
  have hlog : log 4 < g.r 48000 := h4.trans_lt (g.r_strictMono (by decide))
  have hC' : 2 * (BealWork.SplitPrimes.C + 1) ≤ (g.n 30000 : ℝ) * g.r (-20000) := by
    rw [g.cast_n, ← g.r_add]
    exact hC.trans (g.r_strictMono.monotone (by decide))
  have hr' := hr.sum_rebate ht hc1 hlog hC' (by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.home g (Int.ofNat 48000) (Eq.refl true)) (Rate.Ladder.Fits.sub (Rate.Ladder.Fits.home g (Int.ofNat 49000) (Eq.refl true)) (Rate.Ladder.Fits.log (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hhi.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hhi.2)))) (Eq.refl true)) (by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.sub (Rate.Ladder.Fits.home g (Int.ofNat 70000) (Eq.refl true)) (Rate.Ladder.Fits.log (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hlo.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlo.2)))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlen)) (Rate.Ladder.Fits.home g (Int.ofNat 71000) (Eq.refl true)) (Eq.refl true))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, backlog, rangeOf]
  linear_combination hr' + herr

variable [IsGalois ℚ K]

private theorem eventually_balanced (hp : PrimeEstimate.Result) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, ε ∈ Set.Icc (g.r (-1)) 1 → S.Regular g ε → Tree.Tuned (pay s) g S →
        Balanced z S g ε := by
  have hchange : ∀ᶠ g : Rate in atTop, ∀ v ∈ z.small, |z.change v| ≤ g.r 1 :=
    z.small.eventually_all.mpr fun v _ => Rate.big_r _
  filter_upwards [State.eventually_old_fee s, State.eventually_fee s,
    eventually_margin s, Rate.both z.low_pos, hchange, eventually_disjoint z,
    eventually_solvent hp s] with g hold hfee hm hlow hc hd hs q A _ _ S ε hε hr ht
  exact {
    oldFee := (hold S hr hε.2).trans (by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.home g (Int.negSucc 9999999) (Eq.refl true)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hε.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε.2)) (Eq.refl true))
    fee := (hfee S hr hε.2).trans (by gcongr; exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.home g (Int.negSucc 8999999) (Eq.refl true)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hε.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε.2)) (Eq.refl true))
    low v hv := by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.sub (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (hm S hr).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 149999) (Eq.refl true)) (hm S hr).2)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hlow.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlow.2))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.div (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hlow.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlow.2)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top)))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.abs_back (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.abs (Rate.Ladder.Fits.any g (z.change v))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) (hc v hv)))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hε.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε.2))))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hε.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε.2)) (Eq.refl true)
    solvency := ⟨rangeOf g, hd, hs S hε.1 hr ht⟩ }

theorem bound (hp : PrimeEstimate.Result) {C : TestPrice K}
    (hwarm : Source s C) (hcold : Tree.TunedCalibration s C (pay s)) : s.Bound := by
  obtain ⟨z,hz⟩ := hwarm
  rw [bound_iff]
  have hlim : Tendsto (fun r : Rate => targetR s + z.penalty * r.r (-500))
      atTop (nhds (targetR s)) := by
    simpa using tendsto_const_nhds (x := targetR s) |>.add
      ((Rate.tendsto_zero (k := -500) (by decide)).const_mul z.penalty)
  apply ge_of_tendsto hlim
  filter_upwards [hcold z.U z.t z.width_lt z.t_lt z.flag_lt z.flag_add_lt
    z.small z.M z.M_pos] with r hr
  obtain ⟨g, ⟨q,A,_,_,S,m,hm,hM,ht,hgood⟩, hε,hrdy,hbal⟩ :=
    (hr.and ((Rate.small (r.r_pos (-500))).and
      ((eventually_ready z).and (eventually_balanced z hp)))).exists
  have hready := hrdy S hgood.toRegular ht hm hM
  obtain ⟨W,hrecord⟩ := hz S m _ hready
  have h : Settled z S g (r.r (-500)) m C W :=
    ⟨hready, hrecord, hgood, hbal S ⟨hε, by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.home r (Int.negSucc 499) (Eq.refl true)) (Rate.Ladder.Fits.one r) (Eq.refl true)⟩ hgood.toRegular ht⟩
  exact h.bound

end OAI.NumberTheory.Beal.QSpectralBound

end
end
end
end
