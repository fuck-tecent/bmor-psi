import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitHat

/-! A second completion on a single progression. Its phase is constant among the admissible classes of the new modulus. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {M N Q R s x H X D J t : ℕ} {C U S r P K T F : ℝ}

def freq (U C : ℝ) (J : ℕ) (k : ℤ) : ℝ := (k:ℝ)*U/(J*C)

def phase2 (u v : ZMod J) (θ : ℤ → ℂ) (k h : ℤ) : ℂ :=
  θ h * ch ((k:ZMod J)*u*v⁻¹)

def packet (U C S r : ℝ) (J D : ℕ) (u v : ZMod J)
    (a b : ℤ → ℝ) (d : ℤ) (θ : ℤ → ℂ) (h k : ℤ) (t : ℕ) : ℂ :=
  Geo.K (J*D) k (d*h) t *
    hat S r (a h) (b h) (freq U C J k) (phase2 u v θ k h) (t / C) / (t:ℂ)

theorem packet_eq (hc : 0 < C) (u : ZMod J) (a b : ℤ → ℝ)
    (d : ℤ) (θ : ℤ → ℂ) (h k : ℤ) (t D : ℕ) :
    ((U/J:ℝ):ℂ) * packet U C S r J D u t a b d θ h k t =
      θ h * (((U/(J*t):ℝ):ℂ) * term2 S r (a h) (b h) (t / C) U t D (d*h) u k) := by
  have hz : freq U C J k / (t / C) = (k:ℝ)*U/(J*t) := by
    rw [freq,div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
    rw [mul_right_comm (J:ℝ) C, mul_div_mul_right _ _ hc.ne']
  rw [packet,hat,hz,phase2,term2]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem piece_zero (hs : 0 < S) (hr : r ≤ 2) (u : ZMod J)
    (a b : ℤ → ℝ) (d : ℤ) (h : ℤ) (t D : ℕ)
    (hv : (t:ℝ)/C ∉ Set.Icc (1/2:ℝ) 3) :
    piece S r (a h) (b h) (t/C) U t D (d*h) u = 0 ∧
    ∀ k : ℤ, term2 S r (a h) (b h) (t/C) U t D (d*h) u k = 0 := by
  have hz : slice S r (a h) (b h) (t/C) = 0 := by
    funext ξ
    rw [slice_comm]
    by_contra he
    exact hv (slice_support hs hr _ _ _ he)
  simp [piece,term2,hz,Real.fourier_real_eq_integral_exp_smul]

theorem packet_error :
    ∀ᶠ x : ℕ in atTop, ∀ {S r P C U K : ℝ} {J t D : ℕ} [NeZero J],
    1 ≤ S → r ≤ 2 → S ≤ P → 0 < C → 0 < U → U ≤ (x:ℝ)^5 →
    0 < t → (J*D).Coprime t →
    P*((J:ℝ)*t)/U ≤ (x:ℝ)^2 → W x*(P*((J:ℝ)*t)/U) ≤ K →
    ∀ (u : ZMod J) (a b : ℤ → ℝ) (d : ℤ) (θ : ℤ → ℂ) (h : ℤ),
    |a h| * 2 ≤ P → |b h| * 2 ≤ P → ‖θ h‖ ≤ 1 →
    ‖θ h * piece S r (a h) (b h) (t/C) U t D (d*h) u -
      ((U/J:ℝ):ℂ) * ∑ k ∈ modes K, packet U C S r J D u t a b d θ h k t‖ ≤ 1/(x:ℝ)^22 := by
  filter_upwards [truncate_two] with x hx
  intro S r P C U K J t D inst hs hr hp hc hu hU ht hcop hdim hcnt u a b d θ h ha hb hθ
  let : NeZero t := ⟨ht.ne'⟩
  simp_rw [mul_sum,packet_eq hc]
  conv_lhs =>
    arg 1
    rhs
    rw [← mul_sum,← mul_sum]
  rw [← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hθ).trans ?_
  by_cases hv : (t:ℝ)/C ∈ Set.Icc (1/2:ℝ) 3
  · obtain ⟨hj,hd⟩ := Nat.coprime_mul_iff_left.mp hcop
    exact hx hs hr hp ha hb hv hu hU hj hd hdim hcnt _ _
  obtain ⟨h₀,h₁⟩ := piece_zero (U:=U) (zero_lt_one.trans_le hs) hr u a b d h t D hv
  rw [h₀,sum_eq_zero (fun k _ => h₁ k),mul_zero,sub_zero,norm_zero]
  positivity

end TDAP.Complete
end
