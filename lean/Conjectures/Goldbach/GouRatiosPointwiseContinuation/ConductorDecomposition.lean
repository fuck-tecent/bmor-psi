import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ConductorProjection
open scoped Classical
open Finset
namespace GouConductorDecomposition
noncomputable section

def inducedSum (N:ℕ) [NeZero N] (F:DirichletCharacter ℂ N→ℂ) (d:ℕ) : ℂ :=
  if hd:d∣N then
    ∑ψ∈Finset.univ.filter (fun ψ:DirichletCharacter ℂ d=>ψ.IsPrimitive),F (ψ.changeLevel hd)
  else 0

theorem conductor_fiber (N d:ℕ) [NeZero N] (hd:d∣N) (F:DirichletCharacter ℂ N→ℂ) :
    (∑χ∈Finset.univ.filter (fun χ:DirichletCharacter ℂ N=>χ.conductor=d),F χ)=inducedSum N F d := by
  rw [inducedSum, dif_pos hd]
  symm
  apply Finset.sum_bij (fun ψ _=>ψ.changeLevel hd)
  · intro ψ hψ
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hψ ⊢
    rw [DirichletCharacter.conductor_changeLevel]
    exact hψ
  · intro a _ b _ hab
    exact DirichletCharacter.changeLevel_injective hd hab
  · intro χ hχ
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hχ
    have hm:d∈χ.conductorSet:=by rw [DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hd,hχ]
    obtain ⟨_,ψ,hψ⟩:=hm
    refine ⟨ψ,?_,hψ.symm⟩
    rw [hψ,DirichletCharacter.conductor_changeLevel] at hχ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hχ⟩
  · intros; rfl

theorem sum_induced (N:ℕ) [NeZero N] (F:DirichletCharacter ℂ N→ℂ) :
    ∑d∈N.divisors,inducedSum N F d=∑χ:DirichletCharacter ℂ N,F χ := by
  calc
    _ = ∑d∈N.divisors,∑χ∈Finset.univ.filter (fun χ:DirichletCharacter ℂ N=>χ.conductor=d),F χ := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (conductor_fiber N d (Nat.dvd_of_mem_divisors hd) F).symm
    _ = _ := by
      apply Finset.sum_fiberwise_of_maps_to
      intro χ _
      exact Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne N⟩

theorem count_eq (q:ℕ) [NeZero q] : GouConductorProjection.count q=
    (Finset.univ.filter (fun ψ:DirichletCharacter ℂ q=>ψ.IsPrimitive)).card := by
  unfold GouConductorProjection.count
  rw [dif_neg (NeZero.ne q)]
  split_ifs with hq
  · subst q
    have hp (χ:DirichletCharacter ℂ 1):χ.IsPrimitive:=Nat.dvd_one.mp χ.conductor_dvd_level
    simp only [hp,Finset.filter_true,Finset.card_univ]
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    norm_num
  · rfl

theorem count_sum (N:ℕ) [NeZero N] : (∑q∈N.divisors,(GouConductorProjection.count q:ℂ))=(N.totient:ℂ) := by
  have hh:=sum_induced N (fun _=>1)
  have he (q:ℕ) (hq:q∈N.divisors):inducedSum N (fun _=>1) q=(GouConductorProjection.count q:ℂ):=by
    letI:NeZero q:=⟨(Nat.pos_of_mem_divisors hq).ne'⟩
    rw [inducedSum,dif_pos (Nat.dvd_of_mem_divisors hq),count_eq]
    simp
  rw [Finset.sum_congr rfl he] at hh
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using hh

end
end GouConductorDecomposition
