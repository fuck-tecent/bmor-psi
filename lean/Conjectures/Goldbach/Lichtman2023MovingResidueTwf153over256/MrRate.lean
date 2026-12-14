import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrRateDefs

/-!
Active dyadic scales for moving residues.
The scale and mixed estimates adapt BB.Pack.fit_scale from
PortWangSieveSbbSameBandPairLowerPremise/PackMedium.lean in goldbach-proofs
(Apache-2.0), itself adapted from WeakChenLi2026S2SieveLower.Packet and
RoughSemiprimeJointTenth.WeightedDistribution, af9cab63c3166acd61386b8627e2019becb05e4d.
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus
open JointTenth.Variance (Scale Mixed)
open Wang2.Pack (Weight)
namespace MR

variable {ε : ℝ} {H M N Q R A K : ℕ} {x : Shell} {B α : Weight} {q w k : ℝ}

private theorem rate_axis {n u v a b : ℝ} (he : 0 < ε) (hs : ε < 1 / 10)
    (ha : a ≤ theta ε - n + 0.00025 - (0.1964 - 0.5*ε))
    (hb : b ≤ 0.1964 - 0.5*ε) (hv : v ≤ r6ι + a + b)
    (hl : 0.499 ≤ r6ι + u + v) :
    n + v ≤ 0.598 ∧ 2*(n+v)-1+0.00015+0.60*ε ≤ b ∧
      b+(n-u)/2+0.675*ε ≤ 0.24694 := by
  unfold r6ι at hv hl
  unfold theta at ha
  rcases max_choice (0.54 : ℝ) (0.59766 - ε) with e | e <;>
    rw [e] at ha <;> refine ⟨?_, ?_, ?_⟩ <;> linarith only [he, hs, ha, hb, hv, hl]

private theorem rate_fit [R6Large H] (h : Site ε H x) (g : Rect H M N x B α)
    (cap : Capacity ε H N x q w k)
    (hQ : 0 < Q) (hR : 0 < R) (hA : 0 < A) (hK : 0 < K)
    (qmax : (Q:ℝ) ≤ q * r3Y H) (amax : (A:ℝ) ≤ w) (kmax : (K:ℝ) ≤ k)
    (ad : R ≤ 4*A*K) (da : A*K ≤ 2*R)
    (high : threshold H < 4*Q*R) : Rates.Fit ε H M N Q R A K := by
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) g.phys.short
  have hq : R6Up H q (r6Log H N - 0.00025) := ⟨zero_le_one.trans cap.qp, cap.qhi⟩
  have hu := r6_exp_le ((r6_log_eq hQ).le.trans
    (qmax.trans (hq.times (r6_exact H (1/1000000))).le))
  have ha := r6_exp_le ((r6_log_eq hA).le.trans (amax.trans cap.whi))
  have hb := r6_exp_le ((r6_log_eq hK).le.trans (kmax.trans cap.khi))
  have h4 := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hv := r6_exp_le ((r6_log_eq hR).le.trans
    ((show (R:ℝ) ≤ 4*A*K by exact_mod_cast ad).trans
      ((h4.times (r6_up hA)).times (r6_up hK)).le))
  have hl : (H:ℝ)^(0.499:ℝ) < ((4*Q*R:ℕ):ℝ) :=
    (Nat.floor_lt (by positivity)).mp high
  push_cast at hl
  have hl' := r6_exp_le (hl.le.trans ((h4.times (r6_up hQ)).times (r6_up hR)).le)
  obtain ⟨s, d, b⟩ := rate_axis h.pos h.small ha hb hv hl'
  exact ⟨hn.trans_le g.phys.order, hn, hQ, hR, hA, hK, g.ml, g.phys.upper,
    ⟨ad, da⟩, g.nlo, g.nhi, by linarith only [hu], s, d, b⟩

private theorem rate_scale [R6Large H] (h : Rates.Fit ε H M N Q R A K) :
    Scale H N Q 1 R ∧ Mixed H M Q 1 R := by
  have hq := r6_up (H := H) h.qp
  have hr := r6_up (H := H) h.rp
  have hn := h.np
  have he : Real.log N / Real.log H < 4399/10000 := by
    change r6Log H N < _
    linarith only [h.nhi]
  have he' : r4ZeroE H N = 1 := ite_eq_left he
  have h₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₈ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have hc : (10000000:ℝ) ≤ (H:ℝ)^(r6ι*(4:ℕ)) :=
    (by norm_num : (10000000:ℝ) ≤ 64^4).trans
      ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4).le
  have hm : (H:ℝ)^(1-r6Log H N-r6ι*(4:ℕ)) ≤ M := by
    rw [Real.rpow_sub r6_pos, Real.rpow_sub r6_pos, Real.rpow_one, r6_log_eq hn]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)).mpr
    apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    have hml : (H:ℝ) ≤ 10000000*M*N := by exact_mod_cast h.ml
    rw [mul_comm 10000000] at hml
    exact hml.trans (by gcongr)
  refine ⟨⟨h.qp, one_pos, h.rp, rfl, ?_, ?_, he, ?_⟩, ?_⟩
  · exact_mod_cast ((h₂.times hr).raise (b := 1)
      (by unfold r6ι; linarith only [h.nlo, h.total])).le.trans_eq (Real.rpow_one _)
  · exact_mod_cast ((h₂.times hq).raise (b := r6Log H N)
      (by unfold r6ι; linarith only [h.qhi])).le.trans_eq (r6_log_eq h.np)
  · rw [he', mul_one, mul_one]
    exact ((hq.times (r6_exact H (1/1000000))).raise (b := r6Log H N)
      (by linarith only [h.qhi])).le.trans_eq (r6_log_eq h.np)
  · have hx := (r6_exact H (2*r6η)).times ((h₈.times hq).times hr)
    unfold Mixed
    rw [mul_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact (hx.raise (b := 1-r6Log H N-r6ι*(4:ℕ))
      (by unfold r6η r6ι; push_cast; linarith only [h.qhi, h.total, h.nhi])).le.trans hm

theorem params (hh : RateReady H) (h : Site ε H x) (g : Rect H M N x B α)
    (cap : Capacity ε H N x q w k)
    (hQ : 0 < Q) (hR : 0 < R) (hA : 0 < A) (hK : 0 < K)
    (qmax : (Q:ℝ) ≤ q * r3Y H) (amax : (A:ℝ) ≤ w) (kmax : (K:ℝ) ≤ k)
    (ad : R ≤ 4*A*K) (da : A*K ≤ 2*R)
    (high : threshold H < 4*Q*R) (total : ((Q*R:ℕ):ℝ) ≤ x.D) :
    Params ε H M N Q R A K := by
  let _ : R6Large H := hh
  have hf := rate_fit h g cap hQ hR hA hK qmax amax kmax ad da high
  obtain ⟨hs, hm⟩ := rate_scale hf
  exact ⟨hf, hs, hm, total.trans h.cap⟩

end MR
end
