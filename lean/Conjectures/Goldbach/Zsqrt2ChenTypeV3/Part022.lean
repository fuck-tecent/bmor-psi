import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part006

section
namespace RootTwoDot.HinzBadPrimePowers
open HinzVaughan

theorem two_le_prime_norm {p : Ideal GI} (hp : Prime p) : 2≤normI p := by
  have h0 : Ideal.absNorm p ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have h1 : Ideal.absNorm p ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (fun h=>hp.not_isUnit (Ideal.isUnit_iff.mpr h))
  simp only [normI,←Ideal.absNorm_eq_natCard]
  exact_mod_cast (show 2≤Ideal.absNorm p by omega)

end RootTwoDot.HinzBadPrimePowers
end

section
namespace RootTwoDot.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce)
open scoped Classical BigOperators




theorem residue_box_count {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d≠0) (a : GMod d) :
    fiberCount (cellPoints htr hnm L V hW hH) a ≤
      ⌊W*H/(Nat.card (GMod d) : ℝ)⌋₊+1 := by
  obtain ⟨q,hq,hrq,hsq⟩ := positive_modulus_associate htr hnm hd
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I:=Ideal.span {d}) a
  rw [fiber_count_cell htr hnm hW hH hq hrq hsq p]
  have hp : (Nat.card (GMod d) : ℝ) = σ r q*σ s q := by
    have ha : Nat.card (GMod d) = Nat.card (GMod q) := by unfold GMod; rw [hq]
    rw [ha,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,σ_norm htr hnm,
      abs_of_pos (mul_pos hrq hsq)]
  have he : W/σ r q*(H/σ s q) = W*H/(Nat.card (GMod d) : ℝ) := by rw [hp]; ring
  rw [←he]
  apply rectangle_pack htr hnm (div_pos hW hrq).le (div_pos hH hsq)
  intro n hn
  obtain ⟨x0,x1,y0,y1⟩ := (mem_cellPoints ..).mp hn
  exact ⟨x0.le,x1,y0.le,y1⟩

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenDirectSieve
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

end RootTwoDot.GoldenDirectSieve

end
