import Mathlib
import Conjectures.Goldbach.GouPrimitiveConductorProjection
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.DirichletCoefficients
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.SelectorInversion
open scoped Topology Classical
open Complex Set Filter ArithmeticFunction
open GouDirichletCoefficients GouRamanujanCoefficient GouSingularSeries GouSingularNormalization GouSelectorInversion
namespace GouConductorProjection
noncomputable section

def count (q:ℕ) : ℕ := if h:q=0 then 0 else
  letI : NeZero q:=⟨h⟩
  if q=1 then 1 else (Finset.univ.filter (fun χ:DirichletCharacter ℂ q=>χ.IsPrimitive)).card

def SS (h:ℕ) : ℝ := 2*(∏'p:ℕ,if p.Prime ∧ 2<p then 1-1/((p:ℝ)-1)^2 else 1)*
  ∏p∈h.primeFactors.filter (fun p=>2<p),((p:ℝ)-1)/((p:ℝ)-2)

def coefficient (N h:ℕ) : ℂ := ∑q∈N.divisors,(count q:ℂ)*K q h

theorem coefficient_zero (N:ℕ) : coefficient N 0=0 := by simp [coefficient,K]

theorem projection (N h:ℕ) (hN:0<N) (hh:0<h) :
    coefficient N h=if N∣h ∧ Even h then (N.totient:ℂ)*(SS h:ℂ) else 0 := by
  have hr:=Conjectures.Goldbach.GouPrimitiveConductorProjection N h hN hh
  dsimp only at hr
  by_cases hd:N∣h ∧ Even h
  all_goals
    simp only [hd,and_self,ite_true,ite_false] at hr ⊢
    have hc:=congrArg (fun x:ℝ=>(x:ℂ)) hr
    push_cast at hc
    simp only [coefficient,count,K,ramanujan,scoeff,ArithmeticFunction.coe_mk,hh.ne',ite_false,
      Sq,localFactor,sigmaLocal,SS]
    push_cast
    simpa only [and_self,ite_true,ite_false] using hc

theorem weighted_selector (N:ℕ) (hN:0<N) (he:Even N) (h:ℕ) :
    (if h=0 then 0 else coefficient N h*F ((h:ℝ)/N))=
      if h=N then (N.totient:ℂ)*(SS N:ℂ) else 0 := by
  by_cases hh:h=0
  · subst h
    simp [hN.ne,hN.ne']
  rw [if_neg hh,projection N h hN (Nat.pos_of_ne_zero hh)]
  by_cases hd:N∣h
  · obtain ⟨k,hk⟩:=hd
    subst h
    have hNC:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
    rw [Nat.cast_mul,mul_div_cancel_left₀ _ hNC,F_nat]
    by_cases hk:k=1
    · simp [hk,he]
    · have hne:N*k≠N:=by intro hn; exact hk ((mul_eq_left₀ hN.ne').mp hn)
      simp [hk,hne]
  · have hne:h≠N:=fun heq=>hd (heq ▸ dvd_refl N)
    simp [hd,hne]

end
end GouConductorProjection
