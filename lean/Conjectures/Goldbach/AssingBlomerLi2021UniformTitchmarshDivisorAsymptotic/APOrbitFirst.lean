import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitCentered

/-! Effective first completion for the product of the two unprojected indicators. -/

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


private theorem first_bound {x w q Q M N : ℝ}
    (hw : 100 ≤ w) (hm : 0 < M)
    (hQ : Q^2 ≤ x*w^2) (hlo : x ≤ M*N*w) (hqx : q ≤ (2*Q)*(2*Q)) :
    w*(q/M) ≤ N*w^5 := by
  have hw₁ : 1 ≤ w := by linarith
  rw [← mul_div_assoc,div_le_iff₀ hm]
  calc
    _ ≤ w*((2*Q)*(2*Q)) := by gcongr
    _ = 4*w*Q^2 := by ring
    _ ≤ w*w*(M*N*w*w^2) := by
      have hq := hQ.trans (mul_le_mul_of_nonneg_right hlo (sq_nonneg w))
      gcongr
      linarith
    _ = _ := by ring

variable (p : Frame x M N Q c a n m g e f d s Δ)
include p

theorem mx : (M:ℝ) ≤ x :=
  Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _ p.box.hn).trans p.box.hi)

theorem low : (x:ℝ) ≤ (M:ℝ)*N*W x := by
  have hl := one_le_L (x:=x) (by have := p.box.hx; omega)
  refine ((div_le_iff₀ (by positivity)).mp p.box.lo).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 5000 ≤ 10000))
    (by positivity)

theorem first_period {q w : ℕ} (hp : 0 < q) (hu : 0 < w) (hq : q ≤ 2*Q) (hw : w ≤ 2*Q) :
    W x*(((q.lcm w:ℕ):ℝ)/M) ≤ F x N := by
  have hm : (0:ℝ) < M := by exact_mod_cast p.box.hm
  refine first_bound p.tall hm p.square_hi p.low ?_
  exact_mod_cast (Nat.lcm_le_mul hp hu).trans (Nat.mul_le_mul hq hw)

omit p in
theorem truncate : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c n m g e f d s : ℕ} {a Δ : ℤ},
    Frame x M N Q c a n m g e f d s Δ →
    ∀ {q w : ℕ}, 0 < q → 0 < w → q ≤ 2*Q → w ≤ 2*Q →
    q.gcd w = g → n.Coprime q → m.Coprime w →
    ∃ z : ℤ, (q:ℤ) ∣ z*n-a ∧ (w:ℤ) ∣ z*m-a ∧
      ‖cross M a n m q w -
        (((M:ℝ)/(q.lcm w):ℝ):ℂ) * ∑ h ∈ live (F x N), term1 M (q.lcm w) z h‖ ≤
         1 / (x:ℝ)^22 := by
  filter_upwards [truncate_one] with x hx
  intro M N Q c n m g e f d s a Δ p q w hq hw hq' hw' hg hn hm
  have hd : ((q.gcd w):ℤ) ∣ (n:ℤ) - m := by rw [hg]; exact ⟨_,p.diff⟩
  obtain ⟨z,h₁,h₂,he⟩ := cross_eq M a hq hw hn hm hd
  let : NeZero (q.lcm w) := ⟨(Nat.lcm_pos hq hw).ne'⟩
  have hu := p.first_period hq hw hq' hw'
  have hb : ((q.lcm w:ℕ):ℝ)/M ≤ (x:ℝ)^2 := calc
    _ ≤ W x*(((q.lcm w:ℕ):ℝ)/M) := le_mul_of_one_le_left (by positivity) p.wone
    _ ≤ F x N := hu
    _ ≤ _ := p.nprice (by decide : 5 ≤ 1000000)
  refine ⟨z,h₁,h₂,?_⟩
  rw [he]
  exact hx (by exact_mod_cast p.box.hm)
    (p.mx.trans (le_self_pow₀ p.xone (by decide))) hb hu z

end Frame

end TDAP.Complete
end
