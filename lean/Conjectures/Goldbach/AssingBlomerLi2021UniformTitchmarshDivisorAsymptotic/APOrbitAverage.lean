import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitPiece

/-! Summation in the modulus and in the first frequency, keeping the error in absolute value. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter Fold

variable {x M N Q s H l X J D : ℕ} {C T K F S r P U : ℝ}

def subtotal (A : ZMod H → Prop) (s J D : ℕ) (C U S r F : ℝ)
    (u : ZMod J) (a b : ℤ → ℝ) (d : ℤ) (θ : ℤ → ℂ) : ℂ :=
  ∑ h ∈ live F, ∑ t ∈ window (J*D) s A C,
    θ h * piece S r (a h) (b h) (t/C) U t D (d*h) u

theorem win_card (R s : ℕ) (A : ZMod H → Prop) (hc : 0 < C) :
    ((window R s A C).card : ℝ) ≤ 3*C := by
  refine (Nat.cast_le.mpr (card_filter_le (Icc 1 ⌊3*C⌋₊) _)).trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

theorem norm_grid {α β : Type} (I : Finset α) (J : Finset β) (f g : α → β → ℂ) {D : ℝ}
    (h : ∀ i ∈ I, ∀ j ∈ J, ‖f i j - g i j‖ ≤ D) :
    ‖(∑ i ∈ I, ∑ j ∈ J, f i j) - ∑ i ∈ I, ∑ j ∈ J, g i j‖ ≤
      (I.card:ℝ)*J.card*D := by
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ I, ∑ _j ∈ J, D :=
      (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
        (norm_sum_le _ _).trans (sum_le_sum fun j hj => h i hi j hj))
    _ = _ := by simp [mul_assoc]

theorem subtotal_bound :
    ∀ᶠ x : ℕ in atTop, ∀ {M N Q s H l X J D : ℕ} [NeZero J] {C T K F S r P U : ℝ},
    Data x M N Q (J*D) s H l X C T → ⌊K⌋₊ ≤ X → ⌊F⌋₊ ≤ X →
    1 ≤ S → S ≤ P → P ≤ W x ^ 50 → r ≤ 2 → 0 < U → U ≤ (x:ℝ)^5 →
    P*((J:ℝ)*(3*C))/U ≤ (x:ℝ)^2 → W x*(P*((J:ℝ)*(3*C))/U) ≤ K →
    ∀ {d : ℤ}, d.natAbs = l → ∀ (A : ZMod H → Prop) (u v : ZMod J)
      (a b : ℤ → ℝ) (θ : ℤ → ℂ),
    (∀ t ∈ window (J*D) s A C, (t:ZMod J) = v) →
    (∀ h ∈ live F, 2*|a h| ≤ P ∧ 2*|b h| ≤ P) →
    (∀ k ∈ modes K, 3*|freq U C J k| ≤ W x ^ 50) → (∀ h, ‖θ h‖ ≤ 1) →
    ‖subtotal A s J D C U S r F u a b d θ‖ ≤
      2*(X:ℝ)*(3*C)*(1/(x:ℝ)^22) + (U/J)*(13 * Q * (1 / W x ^ 20000)) := by
  filter_upwards [packet_error,hat_bound,tall.eventually_ge_atTop 1] with x he hh hw
  intro M N Q s H l X J D inst C T K F S r P U p hk hf hs hp hP hr hu hU
    he₁ he₂ d hd A u v a b θ hv hab hz hθ
  have hJ : 0 < J := NeZero.pos J
  have hc := p.cpos
  have hp₀ : 1 ≤ P := hs.trans hp
  let G h k t := packet U C S r J D u v a b d θ h k t
  let I := window (J*D) s A C
  have hwin : ∀ t ∈ I, (t:ℝ) ≤ 3*C := fun t ht =>
    (Nat.cast_le.mpr (window_prop ht).2.2).trans (Nat.floor_le (by positivity))
  have hc₀ : ∀ h k, ‖phase2 u v θ k h‖ ≤ 1 := by
    intro h k
    rw [phase2,norm_mul,ch_norm,mul_one]
    exact hθ _
  have hd₁ := hh p hk hf hs (hp.trans hP) hr hd A a b (freq U C J) (phase2 u v θ)
    (fun h hh' => ⟨(hab h hh').1.trans hP,(hab h hh').2.trans hP⟩) hz (fun k h => hc₀ h k)
  let Z : ℂ := ((U/J:ℝ):ℂ) * ∑ h ∈ live F, ∑ t ∈ I, ∑ k ∈ modes K, G h k t
  have hm : ‖Z‖ ≤ (U/J)*(13 * Q * (1 / W x ^ 20000)) := by
    rw [show Z = ((U/J:ℝ):ℂ) * ∑ h ∈ live F, ∑ k ∈ modes K, ∑ t ∈ I, G h k t by
      unfold Z
      congr 1
      exact sum_congr rfl fun h _ => sum_comm]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < U/J)]
    exact mul_le_mul_of_nonneg_left hd₁ (by positivity)
  refine (norm_le_norm_sub_add _ Z).trans (add_le_add ?_ hm)
  unfold subtotal Z
  rw [mul_sum]
  simp_rw [mul_sum]
  have hi : ((live F).card:ℝ) ≤ 2*(X:ℝ) := by
    exact_mod_cast (live_card F).trans (Nat.mul_le_mul_left _ hf)
  refine (norm_grid (live F) I _ _ (D:=1/(x:ℝ)^22) ?_).trans ?_
  · intro h h₁ t h₂
    obtain ⟨ht,hcop,_⟩ := window_prop h₂
    have hl : P * ((J:ℝ)*t) / U ≤ P * ((J:ℝ)*(3*C)) / U := by
      have h := hwin t h₂
      gcongr
    have hg := he hs hr hp hc hu hU ht hcop (hl.trans he₁)
      ((mul_le_mul_of_nonneg_left hl (zero_le_one.trans hw)).trans he₂) u a b d θ h
      ((mul_comm _ _).le.trans (hab h h₁).1) ((mul_comm _ _).le.trans (hab h h₁).2) (hθ h)
    rw [hv t h₂,mul_sum] at hg
    exact hg
  · have hj : (I.card:ℝ) ≤ 3*C := win_card _ _ _ hc
    gcongr

end TDAP.Complete
end
