import Conjectures.Goldbach.KcTargetThm12Existence.StoreAllAdapter

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

theorem lineTransition_coherent {u v : Vertex} {z t : P.Memory}
    (h : P.lineTransition u z v t ≠ 0) : P.coherent u z ∧ P.coherent v t := by
  constructor
  · intro q hu
    by_contra hh
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hh
    have hq := Finset.prod_ne_zero_iff.mp h q (Finset.mem_univ _)
    change lineStep (P.flag u q) (z q) (P.flag v q) (t q) ≠ 0 at hq
    by_cases hv : q.val ∣ v.2 <;> cases ht : t q <;>
      simp [flag, primeFlags, hu, hv, ha, ht, lineStep] at hq
  · intro q hv
    by_contra hh
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hh
    have hq := Finset.prod_ne_zero_iff.mp h q (Finset.mem_univ _)
    change lineStep (P.flag u q) (z q) (P.flag v q) (t q) ≠ 0 at hq
    by_cases hu : q.val ∣ u.2 <;> cases hz : z q <;>
      simp [flag, primeFlags, hu, hv, ha, hz, lineStep] at hq

theorem mem_primes_of_dvd {u : Vertex} (hu : u ∈ P.states)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ u.2) : p ∈ P.primes :=
  Finset.mem_biUnion.mpr ⟨u, hu, Nat.mem_primeFactors.mpr ⟨hp, hd, (P.state_props hu).2.1⟩⟩

private theorem incoming_dvd_iff (hH : 4 ≤ P.H) {u v : Vertex} (hu : u ∈ P.states)
    (hv : v ∈ P.states) (ha : P.allowed u v) {p : ℕ} (hp : p.Prime) :
    p ∣ incoming u v ↔ ¬ p ∣ u.2 ∧ p ∣ v.2 := by
  have har := P.allowed_arithmetic hH hu hv ha
  constructor
  · intro hpa
    exact ⟨fun hpu => hp.not_dvd_one (har.2.2.1 ▸ Nat.dvd_gcd hpa hpu),
      har.2.2.2.1 ▸ hpa.trans (dvd_mul_right _ _)⟩
  · rintro ⟨hpu, hpv⟩
    rw [har.2.2.2.1] at hpv
    exact (hp.dvd_mul.mp hpv).resolve_right (fun hpd => hpu (hpd.trans (Nat.gcd_dvd_left _ _)))

private theorem incoming_nonzero {u v : Vertex} (ha : P.allowed u v) : incoming u v ≠ 0 := by
  have hA : IsActiveProd P.lam P.H P.Jp (incoming u v) := (Finset.mem_filter.mp ha.2.1).2
  have hs := factors_spec hA
  rw [hs.2]
  exact (Finset.prod_pos (fun i hi => (hs.1 i hi).1.pos)).ne'

private theorem incoming_index_of_dvd (hH : 4 ≤ P.H) {u v : Vertex}
    (ha : P.allowed u v) {p : ℕ} (hp : p.Prime) (hpa : p ∣ incoming u v) :
    ∃ i ∈ P.Jp, P.incomingFactor u v i = p := by
  have hmem : p ∈ (incoming u v).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpa, P.incoming_nonzero ha⟩
  have hA : IsActiveProd P.lam P.H P.Jp (incoming u v) := (Finset.mem_filter.mp ha.2.1).2
  rw [factors_image hH hA] at hmem
  exact Finset.mem_image.mp hmem

private theorem incoming_reverse_eq_departing (u v : Vertex) :
    incoming v u = departing u v := by
  simp [incoming, departing, divisor, Nat.gcd_comm]

theorem returnIndices_empty_of_mem_none {u v : Vertex} (z : P.Memory)
    (h : ∀ i ∈ P.Jp, P.atPrime z (P.incomingFactor u v i) = none) :
    P.returnIndices u z v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact (Finset.mem_filter.mp hi).2 (h i (Finset.mem_filter.mp hi).1)

theorem coherent_returns_empty (hH : 4 ≤ P.H) {x y : P.Space} (hA : P.allowed x.1.val y.1.val)
    (hc : P.coherent y.1.val y.2) (hm : x.2 = y.2) :
    P.returnIndices x.1.val x.2 y.1.val = ∅ := by
  apply P.returnIndices_empty_of_mem_none
  intro i hi
  let p := P.incomingFactor x.1.val y.1.val i
  have hactive := (Finset.mem_filter.mp hA.2.1).2
  have hp : p.Prime := ((factors_spec hactive).1 i hi).1
  have hpa : p ∣ incoming x.1.val y.1.val := factor_dvd hactive hi
  have hpv := ((P.incoming_dvd_iff hH x.1.property y.1.property hA hp).mp hpa).2
  have hq := P.mem_primes_of_dvd y.1.property hp hpv
  change P.atPrime x.2 p = none
  rw [hm, atPrime, dite_eq_left hq]
  exact hc ⟨p, hq⟩ hpv

theorem storeAllLive_returnSets (hH : 4 ≤ P.H) {m : ℕ} {x y : P.Space}
    (h : P.storeAllLive m x y) :
    P.returnIndices x.1.val x.2 y.1.val = ∅ ∧ P.returnIndices y.1.val y.2 x.1.val = P.Jp ∧
      ∀ i ∈ P.Jp, P.matchesLine y.1.val y.2 x.1.val i := by
  have hr : ∀ i ∈ P.Jp, P.matchesLine y.1.val y.2 x.1.val i := by
    intro i hi
    let p := P.incomingFactor y.1.val x.1.val i
    have hArev := P.allowed_symm h.1
    have hactive := (Finset.mem_filter.mp hArev.2.1).2
    have hp : p.Prime := ((factors_spec hactive).1 i hi).1
    have hpa : p ∣ incoming y.1.val x.1.val := factor_dvd hactive hi
    have hpx := ((P.incoming_dvd_iff hH y.1.property x.1.property hArev hp).mp hpa).2
    have hq := P.mem_primes_of_dvd x.1.property hp hpx
    have hl := P.storeAllLive_departing_line hH h ⟨p, hq⟩
      (incoming_reverse_eq_departing x.1.val y.1.val ▸ hpa)
    change P.atPrime y.2 p = some (line p x.1.val.1)
    rw [atPrime, dite_eq_left hq]
    exact hl
  refine ⟨?_, Finset.Subset.antisymm (Finset.filter_subset _ _) (fun i hi => ?_), hr⟩
  · apply P.returnIndices_empty_of_mem_none
    intro i hi
    let p := P.incomingFactor x.1.val y.1.val i
    have hactive := (Finset.mem_filter.mp h.1.2.1).2
    have hp : p.Prime := ((factors_spec hactive).1 i hi).1
    have hpa : p ∣ incoming x.1.val y.1.val := factor_dvd hactive hi
    obtain ⟨hpx, hpy⟩ := (P.incoming_dvd_iff hH x.1.property y.1.property h.1 hp).mp hpa
    have hq := P.mem_primes_of_dvd y.1.property hp hpy
    let q : P.primes := ⟨p, hq⟩
    have hc : y.2 q = none := h.2.2.2.2.2.1 q hpy
    have he : y.2 q = x.2 q := by
      rw [h.2.2.2.2.2.2]
      exact ite_eq_right (fun hh => hpx hh.1)
    change P.atPrime x.2 p = none
    rw [atPrime, dite_eq_left hq]
    exact he.symm.trans hc
  · apply Finset.mem_filter.mpr
    exact ⟨hi, fun hnone => Option.some_ne_none _ ((hr i hi).symm.trans hnone)⟩

theorem storeAllMatched_of_returnSets (hH : 4 ≤ P.H) {x y : P.Space}
    (ha : P.allowed x.1.val y.1.val) (hstep : P.lineTransition x.1.val x.2 y.1.val y.2 ≠ 0)
    (hno : P.returnIndices x.1.val x.2 y.1.val = ∅)
    (hmatch : ∀ i ∈ P.Jp, P.matchesLine y.1.val y.2 x.1.val i) :
    P.storeAllMatched x y := by
  obtain ⟨hx, hy⟩ := P.lineTransition_coherent hstep
  refine ⟨hx, hy, ?_⟩
  funext q
  let u := x.1.val
  let v := y.1.val
  have hp := (P.primeFact q).out
  by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2
  · have hd : q.val ∣ divisor u v := Nat.dvd_gcd hu hv
    rw [show P.storeAfter x (divisor u v) q = x.2 q from ite_eq_right (fun h => h.2 hd)]
    exact (hy q hv).trans (hx q hu).symm
  · have hd : ¬ q.val ∣ divisor u v := fun h => hv (h.trans (Nat.gcd_dvd_right _ _))
    have hrev := P.allowed_symm ha
    have hqinc := (P.incoming_dvd_iff hH y.1.property x.1.property hrev hp).mpr ⟨hv, hu⟩
    obtain ⟨i, hi, hiq⟩ := P.incoming_index_of_dvd hH hrev hp hqinc
    have hm : P.atPrime y.2 q.val = some (line q.val u.1) := hiq ▸ hmatch i hi
    rw [atPrime, dite_eq_left q.property] at hm
    exact hm.trans (ite_eq_left ⟨hu, hd⟩).symm
  · have hqinc := (P.incoming_dvd_iff hH x.1.property y.1.property ha hp).mpr ⟨hu, hv⟩
    obtain ⟨i, hi, hiq⟩ := P.incoming_index_of_dvd hH ha hp hqinc
    have hnot : P.atPrime x.2 (P.incomingFactor u v i) = none := by
      by_contra hn
      have hm : i ∈ P.returnIndices u x.2 v := Finset.mem_filter.mpr ⟨hi, hn⟩
      rw [hno] at hm
      exact Finset.notMem_empty i hm
    rw [hiq, atPrime, dite_eq_left q.property] at hnot
    rw [show P.storeAfter x (divisor u v) q = x.2 q from ite_eq_right (fun h => hu h.1)]
    exact (hy q hv).trans hnot.symm
  · have hq := Finset.prod_ne_zero_iff.mp hstep q (Finset.mem_univ _)
    change lineStep (P.flag u q) (x.2 q) (P.flag v q) (y.2 q) ≠ 0 at hq
    rw [show P.storeAfter x (divisor u v) q = x.2 q from ite_eq_right (fun h => hu h.1)]
    by_contra hne
    simp only [flag, primeFlags, ite_eq_right hu, ite_eq_right hv, lineStep, ite_eq_right (Ne.symm hne),
      ne_eq, not_true_eq_false] at hq

theorem raw_entry_data (hD : 1 ≤ P.D) {m : ℕ} {x y : P.Space}
    (h : P.kernelMatrix (rawKernel P.ψ P.Y) m x y ≠ 0) :
    P.allowed x.1.val y.1.val ∧ rawDet x.1.val y.1.val ∧
      (P.support x.2).card ≤ m ∧ (P.support y.2).card ≤ m ∧
      P.lineTransition x.1.val x.2 y.1.val y.2 ≠ 0 := by
  have hsupport : (P.support x.2).card ≤ m ∧ (P.support y.2).card ≤ m ∧
      P.allowed x.1.val y.1.val := by
    by_contra hn
    exact h (by simp only [kernelMatrix, ite_eq_right hn])
  have hraw : rawDet x.1.val y.1.val := by
    by_contra hn
    have hne := (P.raw_hit_iff hsupport.2.2 hD).not.mpr hn
    exact h (by simp only [kernelMatrix, ite_eq_left hsupport, rawKernel, ite_eq_right hne, mul_zero, zero_mul])
  have hstep : P.lineTransition x.1.val x.2 y.1.val y.2 ≠ 0 := by
    intro he
    exact h (by simp [kernelMatrix, he])
  exact ⟨hsupport.2.2, hraw, hsupport.1, hsupport.2.1, hstep⟩

end

end KcThm26.CM.MomentParams
