import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.FarDyadic
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.NearEstimate

open Filter Real MeasureTheory
open scoped Topology

namespace KcSqrtLogFar

open KcSqrtLogArcs

private theorem reduce_psi (H x : ℝ) (hH : 0 ≤ H) (a q : ℕ) (hq : 1 ≤ q) (ha : a ≤ 2*q) :
    ∃ a' q' : ℕ, 1 ≤ q' ∧ a' ≤ 2*q' ∧ a'.Coprime q' ∧ psi H x a' q' ≤ psi H x a q := by
  let g := a.gcd q
  let A := a/g
  let Q := q/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have hqa : Q*g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have haa : A*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hQ : 0 < Q := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hqa; omega
  have hAQ : A ≤ 2*Q := Nat.le_of_mul_le_mul_right (a:=A) (b:=2*Q) (c:=g) (by simpa [Nat.mul_assoc,hqa,haa] using ha) hg
  refine ⟨A,Q,hQ,hAQ,Nat.coprime_div_gcd_div_gcd hg,?_⟩
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hdq : (Q : ℝ)*g = q := by exact_mod_cast hqa
  have hda : (A : ℝ)*g = a := by exact_mod_cast haa
  have hpsi : psi H x a q = psi H x A Q * g := by
    dsimp only [psi]
    rw [← hdq,← hda,
      show (Q : ℝ)*g*(2*x)-(A : ℝ)*g=((Q : ℝ)*(2*x)-A)*g by ring,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) g)]
    ring
  have hp : 0 ≤ psi H x A Q := add_nonneg (by positivity) (mul_nonneg hH (abs_nonneg _))
  rw [hpsi]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hgR hp

theorem full_minor_moment {d : ℕ} (hd : 2 ≤ d)
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2)
    (hblocks : ∀ α : ℝ, 0 < α → α ≤ 1 → BlockEstimate d ((1/8)/2) α) :
    ∃ c θ K : ℝ, 0 < c ∧ 0 < θ ∧ 0 < K ∧ ∀ᶠ Y : ℝ in atTop, ∀ (P : ℝ) (s : ℕ),
      0 < P → 3 ≤ θ*s →
      (∫ x in Set.Icc (0:ℝ) 1 \ major (Y^d) P, ‖primeSum Y d x‖^s) ≤
        (2*K*(Y/log Y))^s * ((Y^(-c))^s + 512*P^(2-θ*s)/Y^d) := by
  obtain ⟨c,hc,hc8,Hfar⟩ := prime_sum_far hd (ρ:=(1/8:ℝ)) (by norm_num) (by norm_num) hblocks
  obtain ⟨θ,J,hθ,hJ,Hnear⟩ := KcCriticalNear.near_field d hd hGRH
  let K := max 8 J
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left 8 J)
  refine ⟨c,θ,K,hc,hθ,hK,?_⟩
  filter_upwards [Hfar,Hnear,eventually_ge_atTop (2:ℝ)] with Y hfar hnear hY P s hP hs
  have hY0 : 0 < Y := by linarith
  have hL : 0 < log Y := log_pos (by linarith)
  have hA : 0 ≤ K*(Y/log Y) := by positivity
  have hδ : 0 < Y^(-c) := by positivity
  have h := prime_minor_moment (d:=d) (Z:=Y^((1:ℝ)/8)) hY0 hP hA hδ.le hs
  have hb : (∫ x in Set.Icc (0:ℝ) 1 \ major (Y^d) P, ‖primeSum Y d x‖^s) ≤
      (2*(K*(Y/log Y))*Y^(-c))^s + 512*(2*(K*(Y/log Y)))^s*P^(2-θ*s)/Y^d := by
    apply h
    intro x hx
    by_cases hn : ∃ a q : ℕ, 1 ≤ q ∧ a ≤ 2*q ∧ psi (Y^d) x a q ≤ Y^((1:ℝ)/8)
    · obtain ⟨a,q,hq,ha,hsmall⟩ := hn
      obtain ⟨a',q',hq',ha',hcop,hred⟩ := reduce_psi (Y^d) x (by positivity) a q hq ha
      have hsm := hred.trans hsmall
      refine ⟨a',q',hq',ha',fun ht => False.elim (not_lt_of_ge hsm ht),fun _ => ?_⟩
      have h₁ := hnear x a' q' hq' hcop hsm
      apply h₁.trans
      have hψ : 0 ≤ psi (Y^d) x a' q' := by unfold psi; positivity
      apply mul_le_mul _ _ (add_nonneg (rpow_nonneg hψ _) (by positivity)) hA
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · apply add_le_add le_rfl
        exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    · have halt : ∀ a q : ℕ, 1 ≤ q → a ≤ 2*q → Y^((1:ℝ)/8) < psi (Y^d) x a q :=
        fun a q hq ha => lt_of_not_ge fun h => hn ⟨a,q,hq,ha,h⟩
      refine ⟨0,1,by omega,by omega,fun _ => ?_,fun h => False.elim (not_lt_of_ge h (halt 0 1 (by omega) (by omega)))⟩
      exact (hfar x hx halt).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hδ.le)
  apply hb.trans_eq
  rw [mul_pow]
  ring

end KcSqrtLogFar
