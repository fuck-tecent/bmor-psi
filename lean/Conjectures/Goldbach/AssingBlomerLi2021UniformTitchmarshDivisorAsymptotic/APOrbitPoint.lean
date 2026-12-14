import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitSpin

/-! Pointwise conversion to the second sum, including periods outside the support. -/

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


variable {y z : ℕ} {S r : ℝ}

theorem supported_band {q : ℕ} (hq : 0 < Q) (hs : 0 < S) (hr : r ≤ 2)
    (h : band Q S r q ≠ 0) : Q < q ∧ q < 2*Q := by
  have hv := cut_mem (x:=(q:ℝ)/Q) (r:=r) hs (fun he => h (by rw [band,cutC,he]; simp))
  have h₀ : (0:ℝ) < Q := by exact_mod_cast hq
  exact ⟨by exact_mod_cast (one_lt_div h₀).mp hv.1,
    by exact_mod_cast (div_lt_iff₀ h₀).mp (hv.2.trans_le hr)⟩

variable (p : Frame x M N Q c a n m g e f d s Δ)
include p


theorem weighted_zero {y z : ℕ} (θ : ℤ → ℂ) (hs : 0 < S) (hr : r ≤ 2)
    (ho : band Q S r (g*(e*z)) = 0 ∨ band Q S r (g*y) = 0) :
    weighted M Q S r a n m (g*(e*z)) (g*y) = 0 ∧
    ∑ h ∈ live (F x N), wavelet M Q n d m e g s a Δ S r θ h (s*y) z = 0 := by
  have ho' : cutC S r ((z:ℝ)/U Q g e) = 0 ∨ cutC S r ((↑(s*y:ℕ):ℝ)/C s Q g) = 0 := by
    rw [p.u_eq,p.v_eq]
    exact ho
  constructor
  · unfold weighted
    rcases ho with h|h <;> rw [h] <;> ring
  · refine sum_eq_zero fun h _ => ?_
    rw [wavelet,slice_eq hs hr]
    rcases ho' with h'|h' <;> simp only [h',zero_mul,mul_zero,zero_div]

omit p in
theorem point : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c n m g e f d s : ℕ} {a Δ : ℤ},
    Frame x M N Q c a n m g e f d s Δ →
    ∀ {S r : ℝ}, 0 < S → r ≤ 2 → ∀ {y z i j : ℕ},
    0 < z → 0 < y → z ≡ i [MOD J c d] → s*y ≡ j [MOD J c d] →
    n.Coprime (g*(e*z)) → m.Coprime (g*y) → (e*z).Coprime y → d.Coprime y →
    ‖weighted M Q S r a n m (g*(e*z)) (g*y) - gain M Q g *
      ∑ h ∈ live (F x N), wavelet M Q n d m e g s a Δ S r (spin a g e d i j) h (s*y) z‖
      ≤ 1/(x:ℝ)^22 := by
  filter_upwards [truncate] with x hx
  intro M N Q c n m g e f d s a Δ p S r hs hr y z i j hz hy hi hj hn hm hzy hdy
  by_cases ho : band Q S r (g*(e*z)) = 0 ∨ band Q S r (g*y) = 0
  · obtain ⟨hw,hv⟩ := p.weighted_zero (spin a g e d i j) hs hr ho
    rw [hw,hv,mul_zero,sub_zero,norm_zero]
    positivity
  have hq := (supported_band p.qpos hs hr (not_or.mp ho).1).2
  have hw := (supported_band p.qpos hs hr (not_or.mp ho).2).2
  have hg : (g*(e*z)).gcd (g*y) = g := by rw [Nat.gcd_mul_left,hzy.gcd_eq_one,mul_one]
  have hl : (g*(e*z)).lcm (g*y) = g*(e*z)*y := by
    rw [Nat.lcm_mul_left,hzy.lcm_eq_mul,← mul_assoc]
  obtain ⟨l,h₁,h₂,he⟩ := hx p (mul_pos p.glo (mul_pos p.elo hz)) (mul_pos p.glo hy)
    hq.le hw.le hg hn hm
  have hdt := p.pure.symm.mul_right hdy
  have hh : (g*(e*z)).Coprime d ∧ (g*(e*z)).Coprime s := by
    rw [← Nat.coprime_mul_iff_right,← p.split]; exact hn.symm
  have ht' : (m*(e*z)).Coprime (s*y) :=
    (p.disj.symm.mul_right hm.coprime_mul_left_right).mul_left
      (hh.2.coprime_mul_left.mul_right hzy)
  rw [hl] at he
  let b := band Q S r (g*(e*z))*band Q S r (g*y)
  have hb : ‖b‖ ≤ 1 := by
    unfold b
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_norm _ _ _)).trans (cut_norm _ _ _)
  have heq : gain M Q g *
      (∑ h ∈ live (F x N), wavelet M Q n d m e g s a Δ S r (spin a g e d i j) h (s*y) z) =
      b * ((((M:ℝ)/(g*(e*z)*y:ℕ)):ℝ):ℂ) * ∑ h ∈ live (F x N), term1 M (g*(e*z)*y) l h := by
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun h _ => (p.turn h hs hr hz hy rfl hi hj hdt hh.1 ht' h₁ h₂).symm
  rw [heq,weighted, mul_assoc b,← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans he

end Frame

end TDAP.Complete
end
