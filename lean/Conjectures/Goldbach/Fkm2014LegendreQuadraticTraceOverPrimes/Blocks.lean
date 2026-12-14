import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.VaughanTools
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.BilinearCutoff
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Exponents
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Common
import Conjectures.Goldbach.VinogradovThreePrimes
import Conjectures.Cuts.Taskaff37cc2582121318628cf4b

/- The dyadic restriction uses the cutoff argument of team109, revision 7d940ecc8. -/

namespace Fkm2014
open Finset OAI.Problem337

def RectangleBound (D δ : ℝ) : Prop :=
  ∀ (p X K L A B : ℕ) [Fact p.Prime], 3 ≤ p → 0 < X → X ≤ p →
    0 < K → 0 < L → A+K < p → B+L < p → K*L ≤ X →
    (p:ℝ)^(1/8:ℝ) ≤ 4*K → (p:ℝ)^(1/8:ℝ) ≤ 4*L →
    ∀ a : ℤ, a.natAbs.Coprime p → ∀ α β : ℕ → ℂ,
    (∀ m, ‖α m‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) →
    ‖∑ i ∈ Ioc A (A+K), ∑ j ∈ Ioc B (B+L), α i*β j*weight p a (i*j)‖ ≤
      D*(p:ℝ)^δ*scale p X

def BlockBound (C δ : ℝ) : Prop :=
  ∀ (p X U : ℕ) [Fact p.Prime], 3 ≤ p → 1 < X → X ≤ p → 2 ≤ U →
    (p:ℝ)^(1/8:ℝ) ≤ 2*U →
    ∀ (a : ℤ), a.natAbs.Coprime p → ∀ j : ℕ,
    ‖Vaughan.typeIIBlock X U U j (weight p a)‖ ≤
      (3+2*Real.log (X+1:ℕ))*(C*(p:ℝ)^δ*(Real.log X))*((p:ℝ)^δ*scale p X)

lemma block_budget_of (δ : ℝ) (hδ : 0 < δ) {D : ℝ} (hD : 0 < D) (hr : RectangleBound D δ) :
    ∃ C : ℝ, 0 < C ∧ BlockBound C δ := by
  classical
  obtain ⟨A,hA,hd⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow hδ
  refine ⟨A*D,by positivity,?_⟩
  intro p X U hp hp3 hx hxp hU hroot a ha j
  let K := 2^j
  let L := X/K
  let I := VaughanDyadic.shell U X j
  let J := Ioc U L
  let k := fun i n : ℕ => weight p a (i*n)
  let f := fun i => (Vaughan.typeIICoefficient U i : ℂ)
  let g := fun j => (ArithmeticFunction.vonMangoldt j : ℂ)
  let Z := fun i n => f i*g n*weight p a (i*n)
  change ‖∑ i ∈ I, ∑ n ∈ J, if i*n ≤ X then Z i n else 0‖ ≤ _
  have logpos : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hscl := scale_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg X)
  have lognon : 0 ≤ Real.log (X+1:ℕ) := Real.log_natCast_nonneg _
  by_cases hI : I.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hI]; simp only [sum_empty,norm_zero]; positivity
  by_cases hJ : J.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hJ]; simp only [sum_empty,sum_const_zero,norm_zero]; positivity
  obtain ⟨m,hm⟩ := hI
  have hmem := VaughanDyadic.mem_shell.mp hm
  obtain ⟨n,hn⟩ := hJ
  have hJL := mem_Ioc.mp hn
  have hK : 0 < K := by dsimp [K]; positivity
  have hKL : K*L ≤ X := Nat.mul_div_le X K
  have hm2 : m < 2*K := by simpa only [K,pow_succ,mul_comm] using hmem.2.2.2
  have hK2 : 2 ≤ K := by omega
  have hL2 : 2 < L := by omega
  have hak : K-1+K < p := by
    have hh : K*2 ≤ K*L := Nat.mul_le_mul_left K (by omega)
    omega
  have hbl : 0+L < p := by
    have hh : 2*L ≤ K*L := Nat.mul_le_mul_right L hK2
    omega
  have hIs : I ⊆ Ioc (K-1) (K-1+K) := by
    intro i hi
    have hm' := VaughanDyadic.mem_shell.mp hi
    have hlt : i < 2*K := by simpa only [K,pow_succ,mul_comm] using hm'.2.2.2
    have hle : K ≤ i := hm'.2.2.1
    exact mem_Ioc.mpr (by omega)
  have hJs : J ⊆ Ioc 0 (0+L) := by intro i hi; have := mem_Ioc.mp hi; exact mem_Ioc.mpr (by omega)
  have hKr : (p:ℝ)^(1/8:ℝ) ≤ 4*K := hroot.trans (by exact_mod_cast (show 2*U ≤ 4*K by omega))
  have hLr : (p:ℝ)^(1/8:ℝ) ≤ 4*L := hroot.trans (by exact_mod_cast (show 2*U ≤ 4*L by omega))
  let W := D*(p:ℝ)^δ*scale p X
  have rect := hr p X K L (K-1) 0 hp3 (by omega) hxp hK (by omega) hak hbl hKL hKr hLr a ha
  let A' := A*(p:ℝ)^δ
  have hA' : 0 < A' := by dsimp [A']; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have fi (i) (hi : i ∈ I) : ‖f i‖ ≤ A' := by
    have h := VaughanDyadic.mem_shell.mp hi
    rw [show ‖f i‖ = |Vaughan.typeIICoefficient U i| from Complex.norm_real _]
    refine (Vaughan.abs_typeIICoefficient_le_divisors_card U i).trans ((hd i (by omega)).trans ?_)
    dsimp [A']; gcongr; exact_mod_cast (h.2.1.trans hxp)
  have gj (j) (hj : j ∈ J) : ‖g j‖ ≤ Real.log X := by
    have hj' := mem_Ioc.mp hj
    have hj0 : 0 < j := by omega
    have hjX : j ≤ X := hj'.2.trans (Nat.div_le_self ..)
    rw [show ‖g j‖ = |ArithmeticFunction.vonMangoldt j| from Complex.norm_real _, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hjX))
  have cut := Cutoff.cutoff_le_rectangles I J (q := X+1)
    (fun n hn => Nat.lt_succ_of_le ((mem_Ioc.mp hn).2.trans (Nat.div_le_self ..)))
    (fun i => X/i+1) (fun i _ => Nat.succ_le_succ (Nat.div_le_self ..)) Z
    (A'*Real.log X*W) (by positivity) (by
      intro u v hu hv
      have hh  := FM.restricted_bound _ _ I J hIs hJs k (fun i => u i*f i) (fun n => v n*g n)
        A' (Real.log X) W hA' logpos
        (fun i hi => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hu i hi) |>.trans (fi i hi))
        (fun n hn => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hv n hn) |>.trans (gj n hn))
        rect
      refine le_trans (le_of_eq (congrArg norm ?_)) hh
      simp only [mul_sum]
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro n hn
      dsimp only [Z,k]
      ring)
  refine le_trans (le_of_eq (congrArg norm ?_)) (cut.trans_eq (by dsimp [A',W]; ring))
  apply sum_congr rfl; intro i hi
  apply sum_congr rfl; intro n _
  have hi0 : 0 < i := lt_of_le_of_lt (Nat.zero_le _) (VaughanDyadic.mem_shell.mp hi).1
  have eqp : i*n ≤ X ↔ n < X/i+1 := by rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hi0, mul_comm]
  simp only [eqp]
end Fkm2014
