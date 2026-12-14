import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitPrices

/-! The complete spectral estimate on one pair of congruence classes. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


namespace Frame

private theorem budget {x Q w X C U J : ℝ}
    (hw : 100 ≤ w) (hwx : w^20000 ≤ x) (hq : 1 ≤ Q) (hj : 1 ≤ J)
    (hx₂ : X ≤ x^2) (hc : 0 < C) (hc' : C ≤ x^2)
    (hu : 0 < U) (hu' : U ≤ Q) :
    2*X*(3*C)*(1/x^22) + U/J*(13*Q*(1/w^20000)) ≤ Q^2/w^19000 := by
  have hw₁ : 1 ≤ w := by linarith
  have hw₂ : w ≤ x := (le_self_pow₀ hw₁ (by decide)).trans hwx
  have hx : 1 ≤ x := hw₁.trans hw₂
  have hq₁ : 1 ≤ Q^2 := one_le_pow₀ hq
  have ha : 2*X*(3*C)*(1/x^22) ≤ Q^2/w^20000 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ 2*x^2*(3*x^2)*x := by gcongr
      _ = 6*x^5 := by ring
      _ ≤ x*x^5 := by gcongr; linarith
      _ = 1*x^6 := by ring
      _ ≤ _ := by gcongr; norm_num
  calc
    _ ≤ Q^2/w^20000 + Q*(13*Q*(1/w^20000)) := by
      exact add_le_add ha (mul_le_mul_of_nonneg_right ((div_le_self hu.le hj).trans hu') (by positivity))
    _ = 14*(Q^2/w^20000) := by ring
    _ ≤ w^1000*(Q^2/w^20000) := by
      exact mul_le_mul_of_nonneg_right
        ((by linarith : 14 ≤ w).trans (le_self_pow₀ hw₁ (by decide))) (by positivity)
    _ = _ := by field_simp

variable (p : Frame x M N Q c a n m g e f d s Δ)
include p

theorem w_le {k : ℕ} (hk : k ≤ 1000000) : W x^k ≤ (x:ℝ) :=
  (pow_le_pow_right₀ p.wone (by simpa using hk : k ≤ 1000000*1)).trans_eq
    ((wpow x 1).trans (pow_one _))

theorem nprice {k : ℕ} (hk : k ≤ 1000000) : (N:ℝ)*W x^k ≤ (x:ℝ)^2 :=
  (mul_le_mul p.nn (p.w_le hk) (pow_nonneg p.wzero _) (Nat.cast_nonneg _)).trans_eq
    (sq _).symm

theorem c_le : C s Q g ≤ (x:ℝ)^2 := by
  have hs : s ≤ N := (Nat.le_mul_of_pos_left s p.pos.2.2.1).trans (p.split.ge.trans p.nhi)
  exact (div_le_self (by positivity) (by exact_mod_cast p.glo : (1:ℝ) ≤ g)).trans
    ((mul_le_mul ((Nat.cast_le.mpr hs).trans p.nn) p.qx (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq
      (sq _).symm)

theorem k_cut : W x*(P x*((J c d:ℝ)*(3*C s Q g))/U Q g e) ≤ K x N := by
  refine (mul_le_mul_of_nonneg_left p.bounds.1 p.wzero).trans ?_
  rw [mul_left_comm,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.wone (by decide)) (by positivity)

omit p in
theorem estimate : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c n m g e f d s : ℕ} {a Δ : ℤ},
    Frame x M N Q c a n m g e f d s Δ →
    ∀ {S r : ℝ}, 1 ≤ S → S ≤ P x → r ≤ 2 →
    ∀ (A : ZMod (f*J c d) → Prop) (u v : ZMod (J c d)) (θ : ℤ → ℂ),
    (∀ t ∈ window (J c d*D d m e) s A (C s Q g), (t:ZMod (J c d)) = v) →
    (∀ h, ‖θ h‖ ≤ 1) →
    ‖subtotal A s (J c d) (D d m e) (C s Q g) (U Q g e) S r (F x N) u
      (alpha M Q g) (beta a n Q g) (a*Δ) θ‖ ≤ (Q:ℝ)^2/W x^19000 := by
  filter_upwards [subtotal_bound] with x hx
  intro M N Q c n m g e f d s a Δ p S r hs hp hr A u v θ hv hθ
  let : NeZero (J c d) := ⟨p.jpos.ne'⟩
  have hU := p.u_le.trans (p.qx.trans (le_self_pow₀ p.xone (by decide : 5 ≠ 0)))
  refine (hx (K:=K x N) (F:=F x N) p.data le_rfl (Nat.floor_mono p.f_le) hs hp
    (pow_le_pow_right₀ p.wone (by decide)) hr p.upos hU (p.bounds.1.trans (p.nprice (by decide)))
    p.k_cut (d:=a*Δ) rfl A u v _ _ θ hv (fun _ hh => p.first hh)
    (fun _ hk => p.second hk) hθ).trans ?_
  exact budget p.tall (p.w_le (by decide)) (by exact_mod_cast p.qpos)
    (by exact_mod_cast p.jpos) (p.xhi.trans (p.nprice (by decide)))
    p.cpos p.c_le p.upos p.u_le

end Frame

end TDAP.Complete
end
