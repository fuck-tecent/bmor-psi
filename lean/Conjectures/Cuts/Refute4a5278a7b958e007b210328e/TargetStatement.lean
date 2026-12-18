import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.TargetTrace
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.TargetScale
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.TargetRaw

open Filter MeasureTheory Set
open scoped Classical
noncomputable section
namespace Shift18

def Target : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
  let l := 2*Real.sqrt t

  (∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
  ∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
  (∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
  let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
    - z*(Real.log Real.pi:ℂ)/2
  let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
  let a := l/(K:ℝ)
  let ν := a*v (t+l/2)/Real.pi
  let R : ℂ → ℂ := fun z =>
    let y := z/(2*(Real.pi:ℂ))
    let p := y^(1/2:ℂ)-(K:ℂ)
    let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
      Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
    (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
    ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
      (n.factorization p.val:ℝ)*(2*Real.pi*x p)) * (n:ℂ)^(-1/2-Complex.I*z)
  let Y : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
    let u := θ z+(2*(Real.pi:ℂ)*(x 0:ℂ))
    R z + Complex.exp (Complex.I*u)*F x z + Complex.exp (-Complex.I*u)*star (F x (star z))
  let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
  let L := 2*v (t+l/2)+11/5
  let J := Finset.Icc 1 (K-2)
  let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
  let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2*|y|-1))
  let w : ℕ → ℂ → ℂ := fun j z => ((g ((z.re-c j)/a)*h (L*z.im):ℝ):ℂ)*e (L*z.re)
  let W : (ℂ → ℂ) → ℕ → ℂ := fun f j =>
    ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
      (analyticOrderNatAt f z : ℂ)*w j z else 0
  ∀ x : (Fin (K+1) → ℝ), x 0 = 0 →
  let NR : Set ℕ := {j | ∃ m ∈ Finset.Icc (2:ℕ) 4,
    let U : ℝ → ℂ := fun y => e ((v (c j)-L/(2*(m:ℝ)))*y)*F x y
    let M : ℝ := ∫ y in Set.Icc t (t+l), g ((y-c j)/a)*‖U y‖^2
    0 < M ∧ 9*M ≤ 10*‖∫ y in Set.Icc t (t+l), (g ((y-c j)/a):ℂ)*(U y)^2‖}
  letI : DecidablePred (fun j => j ∈ NR) := Classical.decPred _
  (∑ j ∈ J, if j ∈ NR then 0 else ‖W (Y x) j‖^2) ≤ C*(K:ℝ)*ν

private def resonant (G : ℂ → ℂ) (K : ℕ) (d : ℝ) : Set ℕ :=
  {j | ∃ m ∈ Finset.Icc (2:ℕ) 4,
    let U := fun y : ℝ => e ((V G (center K j)-l G K/(2*(m:ℝ)))*y)*F K ((y:ℂ)-(d:ℂ))
    let m₀ := ∫ y in Icc (base K) (base K+a*K), g (y-center K j)*‖U y‖^2
    0 < m₀ ∧ 9*m₀ ≤ 10*‖∫ y in Icc (base K) (base K+a*K),
      (g (y-center K j):ℂ)*(U y)^2‖}

private theorem away (G : ℂ → ℂ) {K j : ℕ} (hj : j ∈ Finset.Icc 1 (K-2)) (d : ℝ)
    (hc : clear G K (center K j) (center K j - d)) : j ∉ resonant G K d := by
  rintro ⟨m,hm,hm'⟩
  dsimp only at hm'
  obtain ⟨h₁,h₂⟩ := target_raw K j hj d (V G (center K j)-l G K/(2*m))
  dsimp only at h₁ h₂
  rw [h₁,h₂] at hm'
  linarith [hc m hm]

private def term (G : ℂ → ℂ) (K : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  if j ∈ resonant G K d then 0 else
    ‖Mesh12.W (base K) (a*K) a (center K j) (l G K) (moved G K d)‖^2

set_option maxHeartbeats 1200000 in
private theorem instantiate (h : Target) (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop, ∀ d : ℝ,
      ∑ j ∈ Finset.Icc 1 (K-2), term G K d j ≤ 10*C*K*Real.log K := by
  obtain ⟨C,hC,K₀,_,hs⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop K₀,large_scale G hG] with K hK hscale
  obtain ⟨h100,hpos,hsz,hfl,_,_,hν⟩ := hscale
  intro d
  have ht := hs K (base K) hK hpos
  dsimp only at ht
  rw [hsz] at ht
  specialize ht hfl G hG.1 hG.2
  have hk : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel_right₀ a hk] at ht
  specialize ht (translation K d) (translation_zero K d)
  have he (z : ℂ) : (∑ n ∈ Finset.Icc 1 K, Complex.exp (Complex.I * ((∑ p : Fin (K+1),
      (n.factorization p.val:ℝ)*(2*Real.pi*translation K d p):ℝ):ℂ)) *
        (n:ℂ)^(-1/2-Complex.I*z)) = F K (z-(d:ℂ)) := twist K d z
  simp only [translation_zero,Complex.ofReal_zero,mul_zero,add_zero,he] at ht
  refine le_trans ?_ (show C*K*(a*V G (base K+a*K/2)/Real.pi) ≤ 10*C*K*Real.log K from ?_)
  · convert ht using 1
    apply Finset.sum_congr rfl
    intro j hj
    unfold term
    congr 1
    rfl
  · convert mul_le_mul_of_nonneg_left hν (show 0 ≤ C*(K:ℝ) by positivity) using 1
    ring

theorem trace_cap (h : Target) (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop, ∀ (S : Finset ℕ) (r : ℝ),
      (∀ j ∈ S, j ∈ Finset.Icc 1 (K-2) ∧ okay G K (center K j) (r+(j:ℝ)*a)) →
      ∀ σ ∈ seg, (∑ j ∈ S,
        ‖T (l G K) (σ/Real.log K) (actual G K (center K j) (r+(j:ℝ)*a) σ)‖^2)
          ≤ 10*C*K*Real.log K := by
  obtain ⟨C,hC,ht⟩ := instantiate h G hG
  refine ⟨C,hC,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht,large_scale G hG,hlog.eventually (eventually_ge_atTop 8)]
    with K hK hsc h8
  change 8 ≤ Real.log K at h8
  intro S r hS σ hσ
  have hl : 0 < Real.log K := by linarith
  have hL := hl.trans_le hsc.2.2.2.2.1
  have hh : |σ/Real.log K| ≤ 1 := by
    rw [abs_div,abs_of_nonneg hσ.1,abs_of_pos hl,div_le_iff₀ hl]
    linarith [show σ ≤ 2*Real.pi from hσ.2,Real.pi_lt_four]
  apply le_trans _ (hK (common K r σ))
  calc
    _ = ∑ j ∈ S, term G K (common K r σ) j := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hj',ho⟩ := hS j hj
      have hc : clear G K (center K j) (center K j - common K r σ) := by
        rw [common_sub]
        exact ho.1 σ hσ
      rw [term,ite_eq_right (away G hj' _ hc),trace_translation G hj' r σ hL hh]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => (hS j hj).1)
      intro i _ _
      unfold term
      split <;> positivity

end Shift18
