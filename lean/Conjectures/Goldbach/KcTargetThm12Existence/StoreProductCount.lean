import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.StoreAllCounts

open scoped BigOperators
open ChowlaRUON ChowlaRMC Classical

noncomputable section

namespace KcThm26.CM.MomentParams

variable (P : MomentParams)

def storedProducts (n : P.Memory) : Finset ℕ :=
  (P.Jp.pi (fun _ => P.stored n)).image (fun f => ∏ i : P.Jp, f i.val i.property)

theorem storedProducts_card (n : P.Memory) (m : ℕ) (hJ : P.Jp.card = P.k)
    (hn : (P.support n).card ≤ m) : (P.storedProducts n).card ≤ m ^ P.k := by
  unfold storedProducts
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_pi, Finset.prod_const, P.stored_card, hJ]
  exact Nat.pow_le_pow_left hn _

theorem departing_mem_storedProducts (hH : 4 ≤ P.H) {m : ℕ} {n : P.Memory}
    {r : P.StoreRow} {v : P.states} (h : P.liveInBlock m n r v) :
    departing r.1.1.val v.val ∈ P.storedProducts n := by
  let u := r.1.1.val
  let b := departing u v.val
  have hActive := (Finset.mem_filter.mp h.2.1.1).2
  let f := factors P.lam P.H P.Jp b
  have hf := factors_spec hActive
  refine Finset.mem_image.mpr ⟨fun i _ => f i, Finset.mem_pi.mpr (fun i hi => ?_), ?_⟩
  · have hdiv : f i ∣ b := factor_dvd hActive hi
    have hprime : (f i).Prime := (hf.1 i hi).1
    have hfu : f i ∣ u.2 := hdiv.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    have hp : f i ∈ P.primes := Finset.mem_biUnion.mpr ⟨u, r.1.1.property,
      Nat.mem_primeFactors.mpr ⟨hprime, hfu, (P.state_props r.1.1.property).2.1⟩⟩
    have he : n ⟨f i, hp⟩ = some (line (f i) u.1) :=
      P.storeAllLive_departing_line hH h.2 ⟨f i, hp⟩ hdiv
    apply (P.stored_iff n (f i)).mpr
    unfold atPrime
    simp [hp, he]
  · exact (Finset.prod_coe_sort P.Jp f).trans hf.2.symm

end KcThm26.CM.MomentParams
