import Conjectures.BenGreen.U4Quadratic.Inverse
import Mathlib.Tactic.FinCases

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset

lemma cost_bound {p : ℕ} (hp : 5 ≤ p) :
    0 ≤ 360965*(Nat.clog 2 p:ℝ)-138093 ∧
    360965*(Nat.clog 2 p:ℝ)-138093 ≤ 1500000 * Real.log p := by
  have hc : 1 ≤ Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (by simpa using (show 1 < p by omega))
  have hh := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
    (show Nat.clog 2 p - 1 < Nat.clog 2 p by omega)
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^(Nat.clog 2 p - 1))
    (by exact_mod_cast hh.le : (2:ℝ)^(Nat.clog 2 p - 1) ≤ p)
  rw [Real.log_pow,Nat.cast_sub hc,Nat.cast_one] at hlog
  have hl : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hc' : (1:ℝ) ≤ Nat.clog 2 p := by exact_mod_cast hc
  have hp' := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ p by exact_mod_cast (show 2 ≤ p by omega))
  constructor
  · linarith
  · nlinarith only [hlog,hl,hp',mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hc')]

variable {p n : ℕ} [Fact p.Prime]

def raw (f : V p n → ℂ) (h : Fin 3 → V p n) :=
  (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f

lemma raw_eq (f : V p n → ℂ) (h k a x : V p n) :
    raw f ![a,k,h] x = conj (deriv (deriv (deriv f h) k) a x) := by
  simp only [raw,List.ofFn_succ,List.ofFn_zero,List.foldr_cons,List.foldr_nil,
    Matrix.cons_val_zero,Matrix.cons_val_succ,deriv,Complex.star_def,map_mul,starRingEnd_self_apply]
  ring

lemma unpack (f : V p n → ℂ) :
    (((p:ℂ)^n)^4)⁻¹ * ∑ x, ∑ t : Fin 3 → V p n, raw f t x =
      conj (𝔼 h, 𝔼 k, 𝔼 a, 𝔼 x, deriv (deriv (deriv f h) k) a x) := by
  let e : V p n × V p n × V p n ≃ (Fin 3 → V p n) :=
    { toFun := fun z => ![z.2.2,z.2.1,z.1]
      invFun := fun t => (t 2,t 1,t 0)
      left_inv := by intro z; rfl
      right_inv := by intro t; funext i; fin_cases i <;> rfl }
  rw [sum_comm,← e.sum_comp (fun t => ∑ x, raw f t x)]
  simp only [Fintype.sum_prod_type,show ∀ z, e z = ![z.2.2,z.2.1,z.1] from fun _ => rfl,
    raw_eq,Fintype.expect_eq_sum_div_card,← sum_div,← map_sum,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,Nat.cast_pow,map_div₀,map_pow,map_natCast]
  simp only [div_eq_mul_inv]
  ring

end
end PFRLogM.Inverse

open PFRLogM.Inverse
open scoped BigOperators ComplexConjugate

theorem Conjectures.BenGreen.U4Quadratic : (
by
  classical
  exact
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let _N := (p : ℝ)^n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (2+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(2+1) : ℕ) ≤ ((((p : ℂ)^(n))^(2+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (2+1) → V, D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
    (δ / 2)^(K * Real.log p) ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  refine ⟨1500000, by norm_num, ?_⟩
  intro p _ hp n V N f hf δ hδ hδ' D hu
  let η := min δ (1/2)
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hhalf : η ≤ 1/2 := min_le_right _ _
  have he : δ/2 ≤ η := le_min (by linarith) (by linarith)
  have hb : η^8 ≤ cube f := by
    change δ^8 ≤ ((((p:ℂ)^n)^4)⁻¹ * ∑ x, ∑ t, raw f t x).re at hu
    rw [unpack,← cube_eq,Complex.conj_re,Complex.ofReal_re] at hu
    exact (pow_le_pow_left₀ hη.le (min_le_left _ _) 8).trans hu
  obtain ⟨q,hq,hcorr⟩ := inverse_log (by omega) hη hhalf hf hb
  refine ⟨q,hq,?_⟩
  rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul] at hcorr
  simp only [V,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,expc] at hcorr
  obtain ⟨hc,hk⟩ := cost_bound hp
  exact (Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < δ/2) (by linarith) hk).trans
    ((Real.rpow_le_rpow (by positivity) he hc).trans hcorr)
