import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
open Finset ArithmeticFunction
namespace MidrangeBTCountTransfer
noncomputable def primes (X q a : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 X).filter (fun p => p.Prime ∧ (Nat.mod p q)=(Nat.mod a q))
noncomputable def psi (X q a : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ (range (X+1)).filter (fun n => (Nat.mod n q)=(Nat.mod a q)), vonMangoldt n
lemma count_le_psi (X q a : ℕ) (hX : 4≤X) :
    ((primes X q a).card:ℝ) ≤ 2*Real.sqrt X+2/Real.log X*psi X q a := by
  classical
  have hx : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hl : 0<Real.log (X:ℝ) := Real.log_pos hx
  let P := primes X q a
  let S := P.filter (fun p => p^2<X)
  have hsmall : (S.card:ℝ) ≤ 2*Real.sqrt X := by
    have hs : S ⊆ range (X.sqrt+1) := by
      intro p hp
      have h := (mem_filter.mp hp).2
      have hn : p≤X.sqrt := Nat.le_sqrt'.mpr (by omega)
      exact mem_range.mpr (by omega)
    have hc : S.card ≤ X.sqrt+1 := (card_le_card hs).trans_eq (card_range _)
    have hr : (X.sqrt:ℝ) ≤ Real.sqrt X :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' X)
    have h1 : (1:ℝ)≤Real.sqrt X := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    have hc' : (S.card:ℝ) ≤ (X.sqrt:ℝ)+1 := by exact_mod_cast hc
    linarith
  have hlarge (p : ℕ) (hp : p ∈ P) (hs : ¬p^2<X) : 1 ≤ 2/Real.log X*vonMangoldt p := by
    have hprime := (mem_filter.mp hp).2.1
    rw [vonMangoldt_apply_prime hprime]
    have hpp : (0:ℝ)<p := by exact_mod_cast hprime.pos
    have hxp : (X:ℝ)≤(p:ℝ)^2 := by exact_mod_cast (le_of_not_gt hs)
    have hlog := Real.log_le_log (by linarith : (0:ℝ)<X) hxp
    rw [Real.log_pow] at hlog
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hl).mpr
    simpa [div_mul_eq_mul_div] using hlog
  have hsum : (P.card:ℝ) ≤ (S.card:ℝ)+2/Real.log X*∑ p ∈ P, vonMangoldt p := by
    calc
      _ = ∑ _p ∈ P, (1:ℝ) := by simp
      _ ≤ ∑ p ∈ P, ((if p^2<X then (1:ℝ) else 0)+2/Real.log X*vonMangoldt p) := by
        apply sum_le_sum
        intro p hp
        split_ifs with hs
        · have hn : 0≤2/Real.log (X:ℝ)*vonMangoldt p := mul_nonneg (by positivity) vonMangoldt_nonneg
          linarith
        · simpa using hlarge p hp hs
      _ = _ := by simp only [sum_add_distrib, ← mul_sum]; simp [S, sum_boole]
  have hpsi : (∑ p ∈ P, vonMangoldt p) ≤ psi X q a := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpX,hp,hmod⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hpX).2; omega),hmod⟩
    · intro p _ _; exact vonMangoldt_nonneg
  exact hsum.trans (add_le_add hsmall (mul_le_mul_of_nonneg_left hpsi (by positivity)))
end MidrangeBTCountTransfer
namespace MidrangeBTAnalytic
lemma comparison (x q φ P Ψ C ε θ : ℝ) (hx : 16≤x) (hq : 2≤q)
    (hφ : 0<φ) (hφq : φ≤q) (hqx : q≤x^θ) (hθ : θ<1/2) (hC : 0≤C)
    (hP : P≤2*Real.sqrt x+2/Real.log x*Ψ)
    (hΨ : Ψ≤x/φ+C*Real.sqrt x*(Real.log (2*q*x))^2)
    (hsmall : (Real.log x)^2≤ε/(18*C+2)*x^(1/2-θ)) :
    P≤(2+ε)*x/(φ*Real.log x) := by
  have xp : 0<x := by linarith
  have x1 : 1≤x := by linarith
  have lp : 0<Real.log x := Real.log_pos (by linarith)
  have l1 : 1≤Real.log x := (Real.le_log_iff_exp_le xp).mpr
    (by linarith [Real.exp_one_lt_d9])
  have qp : 0<q := by linarith
  have qx : q≤x := hqx.trans (by
    convert Real.rpow_le_rpow_of_exponent_le x1 (show θ≤1 by linarith) using 1 <;> simp)
  have logb : Real.log (2*q*x)≤3*Real.log x := by
    rw [Real.log_mul (by positivity) xp.ne',Real.log_mul (by norm_num) qp.ne']
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2≤x by linarith)
    have hq' := Real.log_le_log qp qx
    linarith
  have logn : 0≤Real.log (2*q*x) := Real.log_nonneg (by nlinarith)
  have hslog := pow_le_pow_left₀ logn logb 2
  have hbound : P≤2*x/(φ*Real.log x)+(18*C+2)*Real.sqrt x*Real.log x := by
    apply hP.trans
    calc
      _ ≤ 2*Real.sqrt x+2/Real.log x*(x/φ+C*Real.sqrt x*(3*Real.log x)^2) := by
        gcongr
        exact hΨ.trans (by gcongr)
      _ = 2*x/(φ*Real.log x)+18*C*Real.sqrt x*Real.log x+2*Real.sqrt x := by field_simp <;> ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left l1 (Real.sqrt_nonneg x)]
  have kp : 0<18*C+2 := by linarith
  have identity : (18*C+2)*Real.sqrt x*(ε/(18*C+2)*x^(1/2-θ))*x^θ = ε*x := by
    rw [Real.sqrt_eq_rpow]
    have hr : x^(1/2:ℝ)*x^(1/2-θ)*x^θ=x := by
      rw [←Real.rpow_add xp, ←Real.rpow_add xp]
      convert Real.rpow_one x using 1 <;> ring
    calc
      _ = ε*(x^(1/2:ℝ)*x^(1/2-θ)*x^θ) := by field_simp <;> ring
      _ = _ := by rw [hr]
  have herr : (18*C+2)*Real.sqrt x*Real.log x ≤ ε*x/(φ*Real.log x) := by
    apply (le_div_iff₀ (mul_pos hφ lp)).mpr
    calc
      _ = (18*C+2)*Real.sqrt x*(Real.log x)^2*φ := by ring
      _ ≤ (18*C+2)*Real.sqrt x*(Real.log x)^2*x^θ := by gcongr; exact hφq.trans hqx
      _ ≤ (18*C+2)*Real.sqrt x*(ε/(18*C+2)*x^(1/2-θ))*x^θ := by gcongr
      _ = _ := identity
  calc
    P ≤ 2*x/(φ*Real.log x)+(18*C+2)*Real.sqrt x*Real.log x := hbound
    _ ≤ 2*x/(φ*Real.log x)+ε*x/(φ*Real.log x) := add_le_add le_rfl herr
    _ = _ := by ring
end MidrangeBTAnalytic

namespace MidrangeBTCountTransfer
lemma uniform
    (H : ∃ C : ℝ, 0<C ∧ ∀ q a X : ℕ, 0<q → Nat.Coprime a q → 2≤X →
      |psi X q a-(X:ℝ)/(q.totient:ℝ)| ≤ C*Real.sqrt X*(Real.log (2*(q:ℝ)*X))^2)
    (ε θ : ℝ) (hε : 0<ε) (hθ : θ<1/2) :
    ∃ X₀ : ℕ, 16≤X₀ ∧ ∀ X q a : ℕ, X₀≤X → 2≤q → Nat.Coprime a q →
      (q:ℝ)≤(X:ℝ)^θ →
      ((primes X q a).card:ℝ) ≤ (2+ε)*(X:ℝ)/((q.totient:ℝ)*Real.log X) := by
  obtain ⟨C,hC,H⟩ := H
  have he : 0<ε/(18*C+2) := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by linarith : 0<1/2-θ)).def he
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp ho
  refine ⟨max 16 ⌈T⌉₊, le_max_left _ _, ?_⟩
  intro X q a hX hq ha hqx
  have hX16 : 16≤X := (le_max_left _ _).trans hX
  have hx : (16:ℝ)≤X := by exact_mod_cast hX16
  have hxT : T≤(X:ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast (le_max_right _ _).trans hX)
  have hsmall : Real.log (X:ℝ)^2 ≤ ε/(18*C+2)*(X:ℝ)^(1/2-θ) := by
    have h := hT (X:ℝ) hxT
    simpa only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (X:ℝ))),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] using h
  have hΨ : psi X q a ≤ (X:ℝ)/(q.totient:ℝ)+C*Real.sqrt X*(Real.log (2*(q:ℝ)*X))^2 := by
    have h := (abs_le.mp (H q a X (by omega) ha (by omega))).2
    linarith
  exact MidrangeBTAnalytic.comparison X q q.totient (primes X q a).card (psi X q a) C ε θ hx
    (by exact_mod_cast hq) (by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega))
    (by exact_mod_cast Nat.totient_le q) hqx hθ hC.le (count_le_psi X q a (by omega)) hΨ hsmall
end MidrangeBTCountTransfer

private theorem midrange (HH : ∃ C : ℝ, 0<C ∧ ∀ q a X : ℕ, 0<q → Nat.Coprime a q → 2≤X →
      |(∑ n ∈ ((Finset.range (X+1)).filter (fun n => (Nat.mod n q)=(Nat.mod a q))), ArithmeticFunction.vonMangoldt n)-(X:ℝ)/(q.totient:ℝ)|
        ≤ C*Real.sqrt X*(Real.log (2*(q:ℝ)*X))^2) : (letI := Classical.propDecidable;
∀ (ε θ : ℝ), 0 < ε → ((9 : ℝ) / 20) ≤ θ → θ < (1 : ℝ) / 2 →
  ∃ (X₀ : ℕ), 16 ≤ X₀ ∧
    ∀ (X q a : ℕ), X₀ ≤ X → 2 ≤ q → Nat.Coprime a q →
      (q : ℝ) ≤ ((X : ℝ) ^ θ) →
      (((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.mod p q) = (Nat.mod a q))).card : ℝ) ≤
        ((4 / (2 - θ)) + ε) * (X : ℝ) / ((Nat.totient q : ℝ) * Real.log (X : ℝ))) := by
  classical
  intro ε θ hε hθ0 hθ1
  have H : ∃ C : ℝ, 0<C ∧ ∀ q a X : ℕ, 0<q → Nat.Coprime a q → 2≤X →
      |MidrangeBTCountTransfer.psi X q a-(X:ℝ)/(q.totient:ℝ)| ≤ C*Real.sqrt X*(Real.log (2*(q:ℝ)*X))^2 := by
    simpa only [MidrangeBTCountTransfer.psi] using HH
  obtain ⟨N,hN,h⟩ := MidrangeBTCountTransfer.uniform H ε θ hε (by linarith)
  refine ⟨N,hN,?_⟩
  intro X q a hX hq ha hqx
  have hX16 : 16≤X := hN.trans hX
  have hc : (2:ℝ)≤4/(2-θ) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hp : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have hl : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  calc
    _ ≤ (2+ε)*(X:ℝ)/((q.totient:ℝ)*Real.log X) := by
      convert h X q a hX hq ha hqx using 1
      congr 1
      congr 1
      ext p
      simp [MidrangeBTCountTransfer.primes]
    _ ≤ _ := by gcongr




theorem Conjectures.Goldbach.Iwaniec1982BrunTitchmarshMidrange4over2minustheta : (letI := Classical.propDecidable;
∀ (ε θ : ℝ), 0 < ε → ((9 : ℝ) / 20) ≤ θ → θ < (1 : ℝ) / 2 →
  ∃ (X₀ : ℕ), 16 ≤ X₀ ∧
    ∀ (X q a : ℕ), X₀ ≤ X → 2 ≤ q → Nat.Coprime a q →
      (q : ℝ) ≤ ((X : ℝ) ^ θ) →
      (((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.mod p q) = (Nat.mod a q))).card : ℝ) ≤
        ((4 / (2 - θ)) + ε) * (X : ℝ) / ((Nat.totient q : ℝ) * Real.log (X : ℝ))) := by
  exact midrange (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
