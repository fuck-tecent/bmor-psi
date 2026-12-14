import Conjectures.Goldbach.Ogp12SieveQuarter.SqPDisc
import Conjectures.Goldbach.Ogp12SieveQuarter.SqPEvent

/-!
SPDX-License-Identifier: Apache-2.0
The mod-eight version of the switched penalty in equation (1.16) of
OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, paper/main.tex,
commit c2efbcab55bc9a58e7d257318d7dfa0e8a12113e.
The odd local events and density formulas use the Goldbach-Proofs
Ogp12SieveShift modules SsPCount and SsPRays.
-/

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open SRay Finset GaussianChen Filter
open scoped Classical
noncomputable section
namespace QRay
variable {p q m : ℕ}

lemma even_rep (hp : p.Prime) (ho : p ≠ 2) : Even ((p:ℤ)+1) :=
  ((Int.odd_natCast _).mpr (hp.odd_of_ne_two ho)).add_one

lemma rep_law (p : ℕ) : ssG ((p:ℤ)+1) p = ssG 1 p := by
  have e : ssRes ((p:ℤ)+1) p = ssRes 1 p := by
    unfold ssRes
    simp
  rw [ssG,ssG,e]

lemma rep_level (p : ℕ) (x : Pair p) : level ((p:ℤ)+1) x ↔ level 1 x := by
  simp [level]

lemma away_frac (hp : p.Prime) (ho : p ≠ 2) :
    frac (@away p 1) = (1-ssH0 p)*ssG 1 p := by
  have h := local_away hp _ (even_rep hp ho)
  have he : @away p ((p:ℤ)+1) = @away p 1 := by
    funext x; simp only [away,rep_level]
  rwa [he,rep_law] at h

lemma event_odd (hp : p.Prime) (ho : p ≠ 2) (hpq : p ≠ q) (z : ℝ) :
    frac (events q z 1 p) = ssRisk z 1 p := by
  have h := event_risk hp hpq z _ (even_rep hp ho)
  have he : events q z ((p:ℤ)+1) p = events q z 1 p := by
    rw [events,events,ite_eq_right hpq,ite_eq_right hpq]
    split
    · funext x; simp only [inc,rep_level]
    · rfl
  have hr : ssRisk z ((p:ℤ)+1) p = ssRisk z 1 p := by
    unfold ssRisk ssGate
    rw [rep_law]
  rwa [he,hr] at h

lemma frac_odd (hq : q.Prime) (ho : q ≠ 2) (hqm : ¬q ∣ m) (hm2 : ¬2 ∣ m) (z : ℝ) :
    (∏ p ∈ insert q m.primeFactors, frac (events q z 1 p)) =
      ((1-ssH0 q)*ssG 1 q) * ∏ p ∈ m.primeFactors, ssRisk z 1 p := by
  have hq' : q ∉ m.primeFactors := fun h => hqm (Nat.mem_primeFactors.mp h).2.1
  have h₂ : 2 ∉ m.primeFactors := fun h => hm2 (Nat.mem_primeFactors.mp h).2.1
  rw [prod_insert hq']
  congr 1
  · simpa only [events,ite_true] using away_frac hq ho
  · apply prod_congr rfl
    intro p hp
    exact event_odd (Nat.prime_of_mem_primeFactors hp)
      (by rintro rfl; contradiction) (by rintro rfl; contradiction) z

lemma mass_odd (hq : q.Prime) (hqm : ¬ q ∣ m) (z : ℝ) (X : ℕ) :
    mass8 X (insert q m.primeFactors) (events q z 1) =
      ssSelbergCount (sqPrimeB X q) (fun w => Real.log (gnorm w : ℝ)) (ssBad z 1) m := by
  rw [mass8_eq,quarter,ssSelbergCount,sqPrimeB,ssPrimeB,filter_filter,filter_filter,filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro w _
  have hpq (p : ℕ) (hp : p ∈ m.primeFactors) : p ≠ q :=
    fun h => hqm (h ▸ (Nat.mem_primeFactors.mp hp).2.1)
  have hqc : ¬ (q:ℤ) ∣ 1 := by
    exact_mod_cast (show ¬q ∣ 1 from fun h => hq.ne_one (Nat.dvd_one.mp h))
  constructor
  · rintro ⟨hb,h⟩
    exact ⟨(good_q 1 hqc z w).mp (h q (mem_insert_self _ _)),hb,
      fun p hp => (event_r (hpq p hp) 1 z w).mp (h p (mem_insert_of_mem hp))⟩
  · rintro ⟨h,hb,hr⟩
    refine ⟨hb,?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact (good_q 1 hqc z w).mpr h
    · exact (event_r (hpq p hp) 1 z w).mpr (hr p hp)

end QRay
open QRay

theorem sqCountRay (hray : SsRay) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ q m : ℕ, q.Prime → q ≠ 2 → Squarefree m → ¬ q ∣ m →
      ¬ 2 ∣ m → 8*q*m ≤ X → ∀ z : ℝ,
      |ssSelbergCount (sqPrimeB X q) (fun w => Real.log (gnorm w : ℝ)) (ssBad z 1) m -
        (gTheta X*((1-ssH0 q)*ssG 1 q)) * (∏ p ∈ m.primeFactors, ssRisk z 1 p)| ≤
          (3:ℝ)^(m.primeFactors.card+1)*(X:ℝ)^(1/2+ε) := by
  filter_upwards [hray ε he] with X hX
  intro q m hq ho hm hqm hm2 hX' z
  let S := insert q m.primeFactors
  have hq' : q ∉ m.primeFactors := fun h => hqm (Nat.mem_primeFactors.mp h).2.1
  have hs : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact hq
    · exact Nat.prime_of_mem_primeFactors h
  have hS : (∏ p ∈ S,p) = q*m := by
    rw [prod_insert hq',Nat.prod_primeFactors_of_squarefree hm]
  have hcop : Nat.Coprime 8 (∏ p ∈ S,p) := by
    rw [hS,show 8 = 2^3 by decide]
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm ho))
      (Nat.prime_two.coprime_iff_not_dvd.mpr hm2)
  have hsize : (gnorm (mod8G S) : ℝ) ≤ (X:ℝ)^2 := by
    rw [mod8G,gnorm_natCast,hS,← mul_assoc]
    exact_mod_cast Nat.pow_le_pow_left hX' 2
  have hdisc (f : Tests) (hf : ∀ p ∈ S, Simple (f p)) :
      |disc8 X S f| ≤ (X:ℝ)^(1/2+ε) := by
    have h := hX (mod8G S) (mod8G_ne hs) hsize (joint S f)
      (joint_unit hs hcop f) (joint_mul hs f hf)
    rw [joint_mass hs,joint_ratio hs hcop] at h
    exact h
  have h := disc8_mix hs hdisc (events q z 1) (fun p hp => event_mix (hs p hp) q z 1)
  unfold disc8 S at h
  rw [mass_odd hq hqm z X, frac_odd hq ho hqm hm2 z, card_insert_of_notMem hq',
    ← mul_assoc (gTheta X)] at h
  exact h

end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
