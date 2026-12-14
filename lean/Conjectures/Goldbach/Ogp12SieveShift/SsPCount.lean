import Conjectures.Goldbach.Ogp12SieveShift.SsPRays
import Conjectures.Goldbach.Ogp12SieveShift.SsPEvent
import Conjectures.Goldbach.Ogp12SieveShift.SsPSieve
import Conjectures.Goldbach.Ogp12SieveShift.SsAInterface

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open GaussianChen Finset Filter
open scoped Classical
noncomputable section
namespace SRay

variable {p q m X : ℕ} {S : Finset ℕ}

def inc (c : ℤ) (x : Pair p) := axis x ∨ level c x

def events (q : ℕ) (z : ℝ) (c : ℤ) : Tests := fun p =>
  if p = q then away c else if (p:ℝ) < z then inc c else axis

lemma inc_sel (c : ℤ) (x : Pair p) :
    select (inc c) x = select axis x + select (away c) x := by
  by_cases hu : nrm x ≠ 0
  · by_cases ha : axis x <;> simp [select,inc,away,ha,hu]
  · simp [select,hu]

lemma inc_frac (hp : p.Prime) (c : ℤ) (hc : Even c) :
    frac (@inc p c) = ssH0 p + (1 - ssH0 p) * ssG c p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have h : num (@inc p c) = num (@axis p) + num (@away p c) := by
    simp only [num_sum,inc_sel,sum_add_distrib]
  rw [← local_away hp c hc,← local_axis hp,frac,frac,frac,h,add_div]

lemma away_mix (hp : p.Prime) (c : ℤ) : Mix (@away p c) := by
  refine ⟨level c, fun _ => False, both c, simple_level hp c,
    fun _ _ _ _ _ h _ _ _ => h, simple_both hp c,?_⟩
  intro x
  by_cases hu : nrm x ≠ 0
  · by_cases ha : axis x <;> simp [select,away,both,ha,hu]
  · simp [select,hu]

lemma inc_mix (hp : p.Prime) (c : ℤ) : Mix (@inc p c) := by
  refine ⟨axis,level c,both c,simple_axis hp,simple_level hp c,simple_both hp c,?_⟩
  intro x
  by_cases hu : nrm x ≠ 0
  · by_cases ha : axis x <;> simp [select,inc,both,ha,hu]
  · simp [select,hu]

lemma event_mix (hp : p.Prime) (q : ℕ) (z : ℝ) (c : ℤ) : Mix (events q z c p) := by
  unfold events
  split
  · exact away_mix hp c
  split
  · exact inc_mix hp c
  · exact ⟨axis,axis,axis,simple_axis hp,simple_axis hp,simple_axis hp,
      fun x => (add_sub_cancel_right _ _).symm⟩

lemma event_risk (hp : p.Prime) (hpq : p ≠ q) (z : ℝ) (c : ℤ) (hc : Even c) :
    frac (events q z c p) = ssRisk z c p := by
  rw [events,ite_eq_right hpq,ssRisk,ssGate]
  by_cases hz : (p:ℝ) < z
  · simp only [hz,ite_true,inc_frac hp c hc]
  · simp only [hz,ite_false,local_axis hp,mul_zero,add_zero]

lemma event_frac (hq : q.Prime) (hqm : ¬q ∣ m) (z : ℝ) (c : ℤ) (hc : Even c) :
    (∏ p ∈ insert q m.primeFactors, frac (events q z c p)) =
      ((1-ssH0 q)*ssG c q) * ∏ p ∈ m.primeFactors, ssRisk z c p := by
  have hq' : q ∉ m.primeFactors := fun h => hqm (Nat.mem_primeFactors.mp h).2.1
  rw [prod_insert hq']
  congr 1
  · simpa only [events,ite_true] using local_away hq c hc
  · exact prod_congr rfl (fun p hp => event_risk (Nat.prime_of_mem_primeFactors hp)
      (by rintro rfl; contradiction) z c hc)

lemma axis_pt (p : ℕ) (w : GaussianInt) : axis (pt p w) ↔ (p:ℤ) ∣ w.re :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

lemma level_pt (p : ℕ) (c : ℤ) (w : GaussianInt) :
    level c (pt p w) ↔ ((gnorm w:ℤ) ≡ c [ZMOD (p:ℤ)]) := by
  rw [level,pt_norm,← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]

lemma good_q (c : ℤ) (hqc : ¬ (q:ℤ) ∣ c) (z : ℝ) (w : GaussianInt) :
    (nrm (pt q w) ≠ 0 ∧ events q z c q (pt q w)) ↔
      (¬ (q:ℤ) ∣ w.re ∧ ((gnorm w:ℤ) ≡ c [ZMOD (q:ℤ)])) := by
  simp only [events,ite_true,away,axis_pt,level_pt]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have h' : nrm (pt q w) = (c:ZMod q) := (level_pt q c w).mpr h.2
  rw [h',ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hqc

lemma event_r (hpq : p ≠ q) (c : ℤ) (z : ℝ) (w : GaussianInt) :
    (nrm (pt p w) ≠ 0 ∧ events q z c p (pt p w)) ↔ ssBad z c w p := by
  by_cases h : (p:ℝ) < z <;>
    simp only [events,hpq,ite_false,h,ite_true,inc,axis_pt,level_pt,pt_norm,ne_eq,
      ZMod.natCast_eq_zero_iff,ssBad,true_and,false_and,or_false]

lemma mass_ss (hqm : ¬ q ∣ m) (c : ℤ) (hqc : ¬ (q:ℤ) ∣ c) (z : ℝ) (X : ℕ) :
    mass X (insert q m.primeFactors) (events q z c) =
      ssSelbergCount (ssPrimeB X q c) (fun w => Real.log (gnorm w : ℝ)) (ssBad z c) m := by
  rw [mass_eq,ssSelbergCount,ssPrimeB,filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro w _
  have hpq (p : ℕ) (hp : p ∈ m.primeFactors) : p ≠ q :=
    fun h => hqm (h ▸ (Nat.mem_primeFactors.mp hp).2.1)
  constructor
  · intro h
    exact ⟨(good_q c hqc z w).mp (h q (mem_insert_self _ _)),
      fun p hp => (event_r (hpq p hp) c z w).mp (h p (mem_insert_of_mem hp))⟩
  · intro h p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact (good_q c hqc z w).mpr h.1
    · exact (event_r (hpq p hp) c z w).mpr (h.2 p hp)

end SRay
open SRay

theorem ssCountRay (hray : SsRay) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ q m : ℕ, q.Prime → Squarefree m → ¬ q ∣ m → q*m ≤ X →
      ∀ (z : ℝ) (c : ℤ), Even c → ¬ (q:ℤ) ∣ c →
      |ssSelbergCount (ssPrimeB X q c) (fun w => Real.log (gnorm w : ℝ)) (ssBad z c) m -
        (4*gTheta X*((1-ssH0 q)*ssG c q)) * (∏ p ∈ m.primeFactors, ssRisk z c p)| ≤
          (3:ℝ)^(m.primeFactors.card+1)*(X:ℝ)^(1/2+ε) := by
  filter_upwards [hray ε he] with X hX
  intro q m hq hm hqm hX' z c hc hqc
  let S := insert q m.primeFactors
  have hq' : q ∉ m.primeFactors := fun h => hqm (Nat.mem_primeFactors.mp h).2.1
  have hs : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact hq
    · exact Nat.prime_of_mem_primeFactors h
  have hsize : (gnorm (modG S) : ℝ) ≤ (X:ℝ)^2 := by
    rw [modG,gnorm_natCast,prod_insert hq',Nat.prod_primeFactors_of_squarefree hm]
    exact_mod_cast Nat.pow_le_pow_left hX' 2
  have hdisc (f : Tests) (hf : ∀ p ∈ S, Simple (f p)) :
      |disc X S f| ≤ (X:ℝ)^(1/2+ε) := by
    have h := hX (modG S) (modG_ne hs) hsize (condition S f)
      (cond_unit hs f) (cond_mul hs f hf)
    rw [cond_mass hs,cond_card hs,all_card hs,mul_div_assoc,← prod_div_distrib] at h
    exact h
  have h := disc_mix hs hdisc (events q z c) (fun p hp => event_mix (hs p hp) q z c)
  unfold disc S at h
  rw [mass_ss hqm c hqc z X, event_frac hq hqm z c hc, card_insert_of_notMem hq',
    ← mul_assoc (4*gTheta X)] at h
  exact h

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
