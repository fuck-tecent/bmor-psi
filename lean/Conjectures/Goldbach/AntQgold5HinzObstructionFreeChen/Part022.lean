import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part021

section
namespace GoldbachDot.GoldenDirectSieve
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

def sf (i : Id) : Prop := (normalizedFactors i).Nodup
noncomputable def omegaI (i : Id) : ℕ := (normalizedFactors i).card
noncomputable def weight (m : ℕ) (i : Id) : ℝ := (m:ℝ)^(omegaI i)
noncomputable def sfBounded (X : ℝ) : Finset Id := (bounded X).filter sf

private theorem sf_of_dvd {i a : Id} (hi : i≠⊥) (hs : sf i) (ha : a∣i) :
    a≠⊥ ∧ sf a := by
  have ha0 : a≠0 := fun ee => hi (zero_dvd_iff.mp (ee ▸ ha))
  exact ⟨ha0,Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors ha0 hi).mp ha) hs⟩

 

theorem sf_weight_succ {i : Id} (hi : i≠⊥) (hs : sf i) (m : ℕ) :
    ∑ a ∈ divs i, weight m a = weight (m+1) i := by
  let T := (normalizedFactors i).toFinset
  let F (U : Finset Id) : Id := U.val.prod
  have spec (U : Finset Id) (hU : U∈T.powerset) : normalizedFactors (F U) = U.val := by
    apply normalizedFactors_prod_eq_self_of_subset (a:=i)
    intro p hp
    exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hU (show p∈U from hp))
  have hinj : Set.InjOn F (T.powerset : Finset (Finset Id)) := by
    intro U hu V hv he
    apply Finset.val_inj.mp
    rw [←spec U hu,←spec V hv,he]
  have himage : T.powerset.image F = divs i := by
    ext a
    rw [Finset.mem_image,mem_divs hi]
    constructor
    · rintro ⟨U,hu,rfl⟩
      have hnon : F U ≠ 0 := by
        unfold F
        apply Multiset.prod_ne_zero
        intro hp
        have h' : (0:Id)∈normalizedFactors i := Multiset.mem_toFinset.mp
           (Finset.mem_powerset.mp hu (show (0:Id)∈U from hp))
        exact (prime_of_normalized_factor _ h').ne_zero rfl
      rw [dvd_iff_normalizedFactors_le_normalizedFactors hnon hi, spec U hu]
      apply (Multiset.le_iff_subset U.nodup).mpr
      intro p hp
      exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hu (show p∈U from hp))
    · intro h
      obtain ⟨ha,hn⟩ := sf_of_dvd hi hs h
      have hall := (dvd_iff_normalizedFactors_le_normalizedFactors ha hi).mp h
      let U := (normalizedFactors a).toFinset
      have hU : U⊆T := by
        intro p hp
        exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le hall (Multiset.mem_toFinset.mp hp))
      refine ⟨U,Finset.mem_powerset.mpr hU,?_⟩
      dsimp [F,U]
      simpa [(show (normalizedFactors a).Nodup from hn).dedup] using Ideal.prod_normalizedFactors_eq_self ha
  rw [←himage,Finset.sum_image hinj]
  calc
    _ = ∑ U ∈ T.powerset, (m:ℝ)^U.card := by
      refine Finset.sum_congr rfl (fun U hU => ?_)
      simp only [weight,omegaI,spec U hU,Finset.card_def]
    _ = _ := by
      have h := Finset.prod_add_one (f:=fun _ : Id => (m:ℝ)) T
      simp only [Finset.prod_const] at h
      rw [←h,weight,omegaI,show T.card = (normalizedFactors i).card from
        Multiset.toFinset_card_of_nodup hs]
      push_cast
      rfl

end GoldbachDot.GoldenDirectSieve

end
