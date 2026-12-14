import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenLargeConductors
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenHyperbolaCutoff
open Finset
open scoped Classical
namespace ChenMoving
open Cutoff

private theorem energy_le_card {S : Finset ℕ} {a:ℕ→ℂ} (ha : ∀m∈S, ‖a m‖ ≤ 1) :
    coefficientEnergy S a ≤ S.card := by
  unfold coefficientEnergy
  calc
    _ ≤ ∑ _m∈S,(1:ℝ) := sum_le_sum fun m hm => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (ha m hm) 2
    _ = _ := by simp

private theorem root_expansion (M K R : ℝ) (hm : 0 ≤ M) (hk : 0 ≤ K) (hr : 0 ≤ R) :
    (Real.sqrt (4*M+R^2)*Real.sqrt (4*K+R^2))*(Real.sqrt M*Real.sqrt K) ≤
     4*M*K + 2*R*M*Real.sqrt K + 2*R*Real.sqrt M*K + R^2*Real.sqrt (M*K) := by
  have aux (u:ℝ) (hu:0≤u) : Real.sqrt (4*u+R^2) ≤ 2*Real.sqrt u+R := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith only [Real.sq_sqrt hu,mul_nonneg (Real.sqrt_nonneg u) hr]⟩
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (aux M hm) (aux K hk)
    (Real.sqrt_nonneg _) (by positivity)) (by positivity)).trans_eq
  rw [Real.sqrt_mul hm]
  ring_nf
  simp [Real.sq_sqrt hm,Real.sq_sqrt hk]
  ring

theorem hyperbola_large_conductors {X τ:ℝ} (Q R₀ M A B k:ℕ)
    (S T : Finset ℕ) (a b : ℕ → ℂ) (c : ℕ → ℕ)
    (hM : 1 ≤ M) (hS : S ⊆ Ioc A (A+M)) (hT : T ⊆ Ioc B (B+2^k))
    (ha : ∀m∈S,‖a m‖ ≤ 1) (hb : ∀m∈T,‖b m‖ ≤ 1)
    (hx : 0 ≤ X) (ht : 0 < τ) (hvol : (M:ℝ)*(2^k:ℕ) ≤ X)
    (hsmall : 2 ≤ τ*R₀) (hmlo : 1 ≤ τ*Real.sqrt M)
    (hklo : 1 ≤ τ*Real.sqrt (2^k:ℕ)) (hlarge : (Q:ℝ) ≤ τ*Real.sqrt X) :
    ∑ r ∈ Ioc R₀ Q, (1/(r.totient:ℝ)) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ=>χ.IsPrimitive ∧ χ≠1),
        ‖cutoffCharacterBilinear S T a b c r χ‖ ≤
      ((k:ℝ)+1)*(Nat.log 2 Q+1:ℕ)*(16*τ*X) := by
  classical
  let K := 2^k
  let f := cutoffCharacterBilinear S T a b c
  let C := (k:ℝ)+1
  have cp : 0<C := by dsimp [C]; positivity
  let F (r:ℕ) := (r:ℝ)/r.totient * ∑χ∈(univ : Finset (DirichletCharacter ℂ r)).filter
    (fun χ=>χ.IsPrimitive),‖f r χ‖
  have fn (r:ℕ) : 0≤F r := by dsimp [F]; positivity
  have eM : coefficientEnergy S a ≤ M := (energy_le_card ha).trans (by
    exact_mod_cast (card_le_card hS).trans_eq (by simp))
  have eK : coefficientEnergy T b ≤ (K:ℝ) := (energy_le_card hb).trans (by
    exact_mod_cast (card_le_card hT).trans_eq (by simp [K]))
  have sieve (L:ℕ) : ∑r∈Icc 1 L, F r / C ≤ 4*(M:ℝ)*K+2*(L:ℝ)*M*Real.sqrt K+
       2*(L:ℝ)*Real.sqrt M*K+(L:ℝ)^2*Real.sqrt ((M:ℝ)*K) := by
    by_cases hL : 1 ≤ L
    · have H := primitiveCharacterMean_cutoff_pow_two hL hM k B hS hT a b c
      have conv : primitiveCharacterMean L f = ∑r∈Icc 1 L,F r := by
        simp only [primitiveCharacterMean,primitiveCharacterFamily,sum_sigma,F,mul_sum]
      change primitiveCharacterMean L f ≤ _ at H
      rw [conv] at H
      rw [←sum_div]
      apply (div_le_iff₀ cp).mpr
      apply H.trans
      rw [mul_comm _ C]
      have eng := mul_le_mul (Real.sqrt_le_sqrt eM) (Real.sqrt_le_sqrt eK)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc
        _ ≤ C*((Real.sqrt (4*(M:ℝ)+(L:ℝ)^2)*Real.sqrt (4*(K:ℝ)+(L:ℝ)^2))*
            (Real.sqrt (M:ℝ)*Real.sqrt (K:ℝ))) := by
              conv_rhs => rw [←mul_assoc]
              exact mul_le_mul_of_nonneg_left eng (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (root_expansion M K L (by positivity) (by positivity) (by positivity)) cp.le
    · have : L=0 := by omega
      subst L
      simp
      positivity
  have bound := large_conductors Q R₀ (fun r=>F r/C) (fun r=>div_nonneg (fn r) cp.le)
    hx (Nat.cast_nonneg M) (Nat.cast_nonneg K) ht hvol hsmall hmlo hklo hlarge sieve
  have aggregate : ∑r∈Ioc R₀ Q,F r/(r:ℝ) ≤ C*((Nat.log 2 Q+1:ℕ)*(16*τ*X)) := by
    rw [mul_comm,←div_le_iff₀ cp, sum_div]
    convert bound using 1
    apply sum_congr rfl; intro r _
    ring
  rw [mul_assoc]
  apply le_trans _ aggregate
  apply sum_le_sum
  intro r hr
  have rp : (r:ℝ) ≠ 0 := by
    have := (mem_Ioc.mp hr).1
    exact_mod_cast (by omega : r ≠ 0)
  have sub : (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ=>χ.IsPrimitive ∧ χ≠1) ⊆
      univ.filter (fun χ=>χ.IsPrimitive) := by
    intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hχ).2.1⟩
  calc
    _ ≤ (1/(r.totient:ℝ))*∑χ∈univ.filter (fun χ:DirichletCharacter ℂ r=>χ.IsPrimitive),‖f r χ‖ :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun χ _ _ => norm_nonneg _)) (by positivity)
    _ = _ := by dsimp only [F]; field_simp

end ChenMoving
