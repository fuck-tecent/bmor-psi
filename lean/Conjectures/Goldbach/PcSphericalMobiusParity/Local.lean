import Mathlib
import Conjectures.Goldbach.PcSingleStepSpectralGap

open Finset CarryGap
noncomputable section
namespace CarryGap.Params

variable (s : Params)

def proj (f : Pt → ℝ) (z : Pt) : ℝ :=
  (∑ u ∈ s.chain z, s.mass u)⁻¹ * ∑ u ∈ s.chain z, s.mass u * f u

theorem self_chain {z : Pt} (hz : z ∈ s.sqr 0) : z ∈ s.chain z :=
  (s.mem_chain z z).mpr ⟨hz,rfl⟩

theorem proj_const {u z : Pt} (hu : u ∈ s.chain z) (f : Pt → ℝ) :
    s.proj f u = s.proj f z := by
  unfold proj
  rw [s.chain_same hu]

theorem cancel {z : Pt} (hz : z ∈ s.sqr 0) (f : Pt → ℝ) :
    ∑ u ∈ s.chain z, s.mass u * (f u - s.proj f u) = 0 := by
  have hp : 0 < ∑ u ∈ s.chain z, s.mass u :=
    sum_pos' (fun u _ => s.mass_nn u) ⟨z,s.self_chain hz,s.mass_pos hz⟩
  simp only [mul_sub,sum_sub_distrib]
  rw [sum_congr (s₁ := s.chain z) (f := fun u => s.mass u * s.proj f u)
    (g := fun u => s.mass u * s.proj f z) rfl (fun u hu => by rw [s.proj_const hu f]),
    ← sum_mul,proj,mul_inv_cancel_left₀ hp.ne',sub_self]

theorem perp (f g : Pt → ℝ) (hg : ∀ z ∈ s.sqr 0, ∀ u ∈ s.chain z, g u = g z) :
    ∑ z ∈ s.sqr 0, s.mass z * ((f z - s.proj f z) * g z) = 0 := by
  have h (z) (hz : z ∈ s.sqr 0) :
      ∑ u ∈ s.chain z, s.mass u * ((f u - s.proj f u) * g u) = ∑ _u ∈ s.chain z, (0:ℝ) := by
    rw [sum_congr (s₁ := s.chain z)
      (g := fun u => s.mass u * (f u - s.proj f u) * g z) rfl
      (fun u hu => by rw [hg z hz u hu,mul_assoc]),← sum_mul,s.cancel hz f,zero_mul,sum_const_zero]
  have h' := le_antisymm (s.by_chain _ _ fun z hz => (h z hz).le)
    (s.by_chain _ _ fun z hz => (h z hz).ge)
  exact h'.trans sum_const_zero

theorem perp_proj (f g : Pt → ℝ) :
    ∑ z ∈ s.sqr 0, s.mass z * ((f z - s.proj f z) * s.proj g z) = 0 :=
  s.perp f _ (fun _ _ _ hu => s.proj_const hu g)

theorem split_norm (f : Pt → ℝ) :
    s.norm2 (fun z => f z - s.proj f z) = s.norm2 f - s.norm2 (s.proj f) := by
  unfold norm2
  rw [← sub_zero (∑ z ∈ s.sqr 0, s.mass z * f z ^ 2),
    ← show 2 * (∑ z ∈ s.sqr 0, s.mass z * ((f z - s.proj f z) * s.proj f z)) = 0 by
      rw [s.perp_proj,mul_zero],mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by ring

theorem proj_dual (f g : Pt → ℝ) :
    (∑ z ∈ s.sqr 0, s.mass z * (2*s.proj f z*g z - g z^2)) ≤
      ∑ z ∈ s.sqr 0, s.mass z * (2*f z*s.proj g z - (s.proj g z)^2) := by
  have h : 0 ≤ s.norm2 (fun z => g z - s.proj g z) := s.norm2_nn _
  have e1 := s.perp_proj f g
  have e2 := s.perp_proj g f
  rw [s.split_norm] at h
  unfold norm2 at h
  simp only [sub_mul,mul_sub,sum_sub_distrib] at e1 e2 ⊢
  simp only [mul_left_comm (s.mass _) 2, mul_assoc, ← mul_sum, mul_comm (g _) (s.proj f _),
    mul_comm (s.proj g _) (s.proj f _)] at e1 e2 ⊢
  linarith

theorem flip_mem {z : Pt} {r : ℕ} (hz : z ∈ s.sqr r) : s.flip r z ∈ s.sqr r := by
  rw [s.mem_sqr,ok] at hz
  rw [s.mem_sqr,ok,flip]
  dsimp
  omega

theorem flip_twice {z : Pt} {r : ℕ} (hz : z ∈ s.sqr r) :
    s.flip r (s.flip r z) = z := by
  rw [s.mem_sqr,ok] at hz
  apply Prod.ext <;> simp only [flip] <;> omega

theorem flip_chain {z : Pt} {r : ℕ} (hr : r ≤ s.K) (hz : z ∈ s.sqr r) :
    s.flip r z ∈ s.chain (s.flip 0 z) := by
  refine mem_filter.mpr ⟨s.sqr_subset r (s.flip_mem hz),?_⟩
  have h0 := s.sqr_subset r hz
  rw [s.mem_sqr,ok] at hz h0
  have he := s.rel hr
  simp only [show Nat.mod = (fun a b : ℕ => a % b) from rfl]
  rcases s.hd with hd|hd <;> simp only [flip,hd,one_mul] at * <;> omega

theorem trans_sub {z : Pt} (hz : z ∈ s.sqr 0) (f : Pt → ℝ) :
    s.trans (fun u => f u - s.proj f u) z = s.trans f z - s.proj f (s.flip 0 z) := by
  apply mul_left_cancel₀ (s.mass_pos hz).ne'
  rw [mul_sub,← s.mixed _ hz,← s.mixed _ hz]
  conv_rhs => rhs; lhs; unfold mass
  rw [sum_mul,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro r hr
  by_cases ho : s.ok r z
  · rw [ite_eq_left ho,ite_eq_left ho,ite_eq_left ho,mul_sub,
      s.proj_const (s.flip_chain (Nat.le_of_lt_succ (mem_range.mp hr))
        ((s.mem_sqr _ _).mpr ho)) f]
  · simp [ho]

theorem step (f : Pt → ℝ) :
    let q := Real.exp (-2 * rate s.b * s.p)
    s.norm2 (s.trans f) ≤ q * s.norm2 f + (1-q) * s.norm2 (s.proj f) := by
  intro q
  let g := fun z => f z - s.proj f z
  have hg : s.norm2 (s.trans g) ≤ q * s.norm2 g := s.fixed g (fun _ hz => s.cancel hz f)
  have he : s.norm2 f - s.norm2 (s.trans f) = s.norm2 g - s.norm2 (s.trans g) := by
    rw [← s.identity,← s.identity]
    refine sum_congr rfl fun z _ => sum_congr rfl fun r hr => ?_
    by_cases ho : s.ok r z
    · have hz := (s.mem_sqr _ _).mpr ho
      have hw := s.flip_mem hz
      have hc := s.proj_const (s.flip_chain (Nat.le_of_lt_succ (mem_range.mp hr)) hw) f
      rw [s.flip_twice hz] at hc
      rw [ite_eq_left ho,ite_eq_left ho]
      dsimp only [g]
      rw [s.trans_sub (s.sqr_subset _ hw),← hc,sub_sub_sub_cancel_right]
    · simp [ho]
  have h := s.split_norm f
  change s.norm2 g = _ at h
  rw [h] at he hg
  linarith

end CarryGap.Params
