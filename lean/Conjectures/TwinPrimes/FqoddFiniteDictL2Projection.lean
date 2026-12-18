import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped ComplexConjugate
namespace Dictionary
noncomputable section
variable {Ω : Type} [Fintype Ω]

def cost (f : Ω → ℂ) := ∑ x, ‖f x‖^2

lemma cost_le (f : Ω → ℂ) (h : ∀ x, ‖f x‖ ≤ 1) :
    cost f ≤ Fintype.card Ω := by
  have he (x : Ω) (_ : x ∈ univ) : ‖f x‖^2 ≤ (1:ℝ) := by
    simpa using pow_le_pow_left₀ (norm_nonneg (f x)) (h x) 2
  simpa [cost] using sum_le_sum he

lemma decr (f g : Ω → ℂ) {d : ℝ} (hd : 0 < d) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hu : d * Fintype.card Ω < ‖∑ x, f x * conj (g x)‖) :
    ∃ c : ℂ, ‖c‖ = d ∧ cost (fun x => f x - c * g x) ≤ cost f - d^2 * Fintype.card Ω := by
  let z := ∑ x, f x * conj (g x)
  have hz : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hu
  let c := (↑(d/‖z‖):ℂ) * z
  have hc : ‖c‖ = d := by
    unfold c
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hz.ne']
  have hcz : (conj c * z).re = d * ‖z‖ := by
    unfold c
    rw [map_mul,Complex.conj_ofReal,mul_assoc,mul_comm (conj z),Complex.mul_conj',
      ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
    field_simp
  refine ⟨c,hc,?_⟩
  have he : cost (fun x => f x - c*g x) = cost f + d^2 * cost g - 2*(conj c * z).re := by
    simp only [cost,z,mul_sum,Complex.re_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← hc,← mul_pow,← norm_mul]
    have hv : conj c * (f x * conj (g x)) = f x * conj (c*g x) := by rw [map_mul _ c (g x)]; ring
    rw [hv]
    generalize f x = a
    generalize c * g x = b
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [he,hcz]
  change d * Fintype.card Ω < ‖z‖ at hu
  linarith [mul_le_mul_of_nonneg_left (cost_le g hg) (sq_nonneg d),mul_lt_mul_of_pos_left hu hd]

end
end Dictionary
open Dictionary

theorem Conjectures.TwinPrimes.FqoddFiniteDictL2Projection : (
by
  classical
  exact (
  (∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (Φ : Finset (Ω → ℂ)) (n : ℕ) (T₁ : ℝ) (v : Ω → ℂ),
    2 ≤ n → 0 < T₁ →
    (∀ φ ∈ Φ, ∀ x : Ω, ‖φ x‖ ≤ 1) →
    (∀ x : Ω, ‖v x‖ ≤ 1) →
    ∃ (J : ℕ) (ζ : Fin J → ℂ) (φs : Fin J → (Ω → ℂ)) (v' : Ω → ℂ),
      (∀ k : Fin J, φs k ∈ Φ) ∧
      ((J : ℝ) ≤ (n : ℝ) ^ (2 * T₁)) ∧
      (∑ k : Fin J, ‖ζ k‖ ≤ (n : ℝ) ^ T₁) ∧
      (∀ x : Ω, v x = (∑ k : Fin J, ζ k * φs k x) + v' x) ∧
      ((∑ x : Ω, ‖v' x‖ ^ 2) / (Fintype.card Ω : ℝ) ≤ 1) ∧
      (∀ x : Ω, ‖v' x‖ ≤ 1 + (n : ℝ) ^ T₁) ∧
      (∀ φ ∈ Φ, ‖(∑ x : Ω, v' x * star (φ x)) / (Fintype.card Ω : ℝ)‖ ≤ (n : ℝ) ^ (-T₁)))
)) := by
  intro Ω _ _ Φ n T v hn _ hΦ hv
  let D := (n:ℝ)^T
  let d := D⁻¹
  let N : ℝ := Fintype.card Ω
  have hn' : 0 < n := by omega
  have hD : 0 < D := by unfold D; positivity
  have hd : 0 < d := by unfold d; positivity
  have hN : 0 < N := by unfold N; positivity
  have he : (n:ℝ)^(2*T) = D^2 := by
    rw [mul_comm, Real.rpow_mul (by positivity : 0 ≤ (n:ℝ)),Real.rpow_two]
  let S : Set ℕ := {J | ∃ (c : Fin J → ℂ) (g : Fin J → Ω → ℂ) (r : Ω → ℂ),
    (∀ k, g k ∈ Φ) ∧ (∀ k, ‖c k‖ = d) ∧
    (∀ x, v x = (∑ k, c k*g k x) + r x) ∧ cost r ≤ N - J*d^2*N}
  have h0 : S.Nonempty := by
    refine ⟨0,Fin.elim0,Fin.elim0,v,fun k => k.elim0,fun k => k.elim0,by simp,?_⟩
    simpa [N] using cost_le v hv
  have hle (J : ℕ) (h : J ∈ S) : (J:ℝ) ≤ D^2 := by
    obtain ⟨c,g,r,_,_,_,hr⟩ := h
    have hnn : 0 ≤ cost r := sum_nonneg fun _ _ => sq_nonneg _
    have hs : (J:ℝ) * d^2 ≤ 1 := by
      apply le_of_mul_le_mul_right _ hN
      linarith
    unfold d at hs
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at hs
    exact hs
  have hb : BddAbove S := by
    obtain ⟨m,hm⟩ := exists_nat_gt (D^2)
    refine ⟨m,fun J hJ => ?_⟩
    exact_mod_cast (hle J hJ).trans hm.le
  let J := sSup S
  have hJ : J ∈ S := Nat.sSup_mem h0 hb
  have h1 := hle J hJ
  obtain ⟨c,g,r,hg,hc,hr,ha⟩ := hJ
  have hl : ∑ k, ‖c k‖ ≤ D := by
    simp only [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold d
    rw [← div_eq_mul_inv,div_le_iff₀ hD,← sq]
    exact h1
  refine ⟨J,c,g,r,hg,he.symm ▸ h1,hl,hr,?_,?_,?_⟩
  · change cost r / N ≤ 1
    rw [div_le_iff₀ hN,one_mul]
    exact ha.trans (sub_le_self _ (by positivity))
  · intro x
    have hu : ‖∑ k, c k*g k x‖ ≤ D := by
      apply (norm_sum_le _ _).trans
      apply le_trans _ hl
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hΦ _ (hg k) x)
    rw [show r x = v x - ∑ k, c k*g k x from eq_sub_of_add_eq' (hr x).symm]
    exact (norm_sub_le _ _).trans (add_le_add (hv x) hu)
  · intro φ hφ
    rw [Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)),norm_div,Complex.ofReal_natCast,Complex.norm_natCast]
    change ‖∑ x, r x * conj (φ x)‖ / N ≤ d
    rw [div_le_iff₀ hN]
    by_contra! hu
    obtain ⟨a,ha',hcost⟩ := decr r φ hd (hΦ _ hφ) hu
    have hs : J+1 ∈ S := by
      refine ⟨Fin.cons a c, Fin.cons φ g,fun x => r x - a*φ x,?_,?_,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hφ
        | succ i => simpa using hg i
      · intro i
        cases i using Fin.cases with
        | zero => simpa using ha'
        | succ i => simpa using hc i
      · intro x
        rw [hr x,Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        ring
      · rw [Nat.cast_succ]
        change _ ≤ cost r - d^2*N at hcost
        linarith
    exact (Nat.not_succ_le_self J) (le_csSup hb hs)
