import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart064
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart065
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart066

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowMotherPairMass

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem fourthRowMother_pair_mass (N d : ℕ) (a u v w : ℝ) :
    fourthRowMotherPair N d (d * N) a u v w =
      ∑ ell ∈ sieveCarrier N d (d * N) a,
        ((((divisorsIn (primeWindow (d * N) a u) ((N - ell) / d)) ×ˢ
          (divisorsIn (primeWindow (d * N) v w) ((N - ell) / d))).filter
            (fun pq => pq.1 < pq.2)).card : ℝ) := by
  have hs (p : ℕ) (hp : p ∈ primeWindow (d * N) a u)
      (q : ℕ) (hq : q ∈ primeWindow (d * N) v w) :
      (if p < q then (sourceSieveCount N (d * p * q) (d * N) a : ℝ) else 0) =
        ∑ ell ∈ sieveCarrier N d (d * N) a,
          if p ∣ (N - ell) / d ∧ q ∣ (N - ell) / d ∧ p < q then (1 : ℝ) else 0 := by
    by_cases hpq : p < q
    · have hprod (n : ℕ) : p * q ∣ n ↔ p ∣ n ∧ q ∣ n := by
        constructor
        · intro h
          exact ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩
        · rintro ⟨hp', hq'⟩
          exact ((Nat.coprime_primes (mem_primeWindow.mp hp).1 (mem_primeWindow.mp hq).1).mpr
            (ne_of_lt hpq)).mul_dvd_of_dvd_of_dvd hp' hq'
      simp only [hpq, ite_true, and_true, sourceSieveCount, Int.cast_natCast, mul_assoc]
      simp only [← fourthRowMother_fixed_carrier N d (p * q) (d * N) a (dvd_mul_right d N),
        ← sum_boole, hprod]
    · simp only [hpq, ite_false, and_false, sum_const_zero]
  unfold fourthRowMotherPair
  calc
    _ = ∑ q ∈ primeWindow (d * N) v w, ∑ p ∈ primeWindow (d * N) a u,
        ∑ ell ∈ sieveCarrier N d (d * N) a,
          if p ∣ (N - ell) / d ∧ q ∣ (N - ell) / d ∧ p < q then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro q hq
      exact sum_congr rfl fun p hp => hs p hp q hq
    _ = ∑ q ∈ primeWindow (d * N) v w, ∑ ell ∈ sieveCarrier N d (d * N) a,
        ∑ p ∈ primeWindow (d * N) a u,
          if p ∣ (N - ell) / d ∧ q ∣ (N - ell) / d ∧ p < q then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
    _ = ∑ ell ∈ sieveCarrier N d (d * N) a, ∑ q ∈ primeWindow (d * N) v w,
        ∑ p ∈ primeWindow (d * N) a u,
          if p ∣ (N - ell) / d ∧ q ∣ (N - ell) / d ∧ p < q then (1 : ℝ) else 0 := by
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro ell _
      rw [sum_comm]
      simp only [← sum_boole, sum_product, divisorsIn, sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : p ∣ (N - ell) / d
      · simp only [hp, true_and, ite_true]
        apply sum_congr rfl
        intro q _
        by_cases hq : q ∣ (N - ell) / d <;> simp [hq]
      · simp only [hp, false_and, ite_false, sum_const_zero]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowMotherOriginalWindows

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem fourthRowMother_window_subset (N d : ℕ) (a f : ℝ) :
    primeWindow (d * N) a f ⊆ primeWindow N a f := by
  rw [primeWindow_mul_eq_filter]
  exact filter_subset _ _

theorem fourthRowMother_pair_mono (N d : ℕ) (a u v w : ℝ) :
    fourthRowMotherPair N d (d * N) a u v w ≤ fourthRowMotherPair N d N a u v w := by
  have hn (p q : ℕ) :
      0 ≤ (if p < q then (sourceSieveCount N (d * p * q) (d * N) a : ℝ) else 0) := by
    split_ifs
    · simp only [sourceSieveCount, Int.cast_natCast]
      positivity
    · norm_num
  unfold fourthRowMotherPair
  calc
    _ ≤ ∑ q ∈ primeWindow (d * N) v w, ∑ p ∈ primeWindow N a u,
        if p < q then (sourceSieveCount N (d * p * q) (d * N) a : ℝ) else 0 := by
      apply sum_le_sum
      intro q _
      exact sum_le_sum_of_subset_of_nonneg (fourthRowMother_window_subset N d a u)
        (fun p _ _ => hn p q)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fourthRowMother_window_subset N d v w)
      (fun q _ _ => sum_nonneg fun p _ => hn p q)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherPrefixBridge

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem secondFunctionalMother_prefix_all {s : Finset ℕ} {l : List ℕ}
    (hl : l ∈ fourthRowMotherPrefixes s l.length) :
    l.Pairwise (· < ·) ∧ ∀ p ∈ l, p ∈ s := by
  induction l using List.twoStepInduction generalizing s with
  | nil => simp
  | singleton p =>
      have hp : p ∈ s := by simpa [fourthRowMotherPrefixes] using hl
      simp [hp]
  | cons_cons p q l _ ih =>
      have hl' : p::q::l ∈ fourthRowMotherPrefixes s (l.length+2) := by simpa using hl
      obtain ⟨hp, hm, ht⟩ := fourthRowMother_mem_cons.mp hl'
      have ht' : q::l ∈ fourthRowMotherPrefixes (s.erase p) (q::l).length := ht
      obtain ⟨hord, hall⟩ := ih q ht'
      refine ⟨List.pairwise_cons.mpr ⟨?_, hord⟩, ?_⟩
      · intro t ht
        obtain ⟨hne, hs⟩ := mem_erase.mp (hall t ht)
        exact lt_of_le_of_ne (hm t hs) hne.symm
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hp
        · exact (mem_erase.mp (hall t ht)).2

theorem secondFunctionalMother_prefix_lower {s : Finset ℕ} {l : List ℕ}
    (hl : l ∈ fourthRowMotherPrefixes s l.length) (hlen : 2 ≤ l.length) :
    ∀ q ∈ s, q < l.getD (l.length-2) 0 → q ∈ l.take (l.length-2) := by
  induction l using List.twoStepInduction generalizing s with
  | nil => simp at hlen
  | singleton p => simp at hlen
  | cons_cons p q l _ ih =>
      have hl' : p::q::l ∈ fourthRowMotherPrefixes s (l.length+2) := by simpa using hl
      obtain ⟨hp, hm, ht⟩ := fourthRowMother_mem_cons.mp hl'
      cases l with
      | nil =>
          intro t ht hlt
          simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
            Nat.sub_self, List.getD_cons_zero] at hlt
          exact False.elim (not_lt_of_ge (hm t ht) hlt)
      | cons r l =>
          intro t hts hlt
          by_cases he : t = p
          · subst t
            simp
          · have hh := ih q ht (by simp) t (mem_erase.mpr ⟨he, hts⟩)
            have hlt' : t < (q::r::l).getD ((q::r::l).length-2) 0 := by
              simpa [List.length_cons, Nat.add_sub_cancel, List.getD] using hlt
            have hh' := hh hlt'
            simpa [List.length_cons, Nat.add_sub_cancel, List.take] using
              (List.mem_cons_of_mem p hh')

theorem secondFunctionalMother_prefix_in_tuples {P : Finset ℕ} {n r : ℕ} {l : List ℕ}
    (hl : l ∈ fourthRowMotherPrefixes (divisorsIn P n) r) :
    l ∈ secondFunctionalMotherTuples P r := by
  have hlen := fourthRowMother_prefix_length hl
  have hh := secondFunctionalMother_prefix_all (hlen ▸ hl)
  exact (secondFunctionalMother_tuple_mem P r l).mpr
    ⟨hlen, hh.1, fun p hp => (mem_filter.mp (hh.2 p hp)).1⟩

theorem secondFunctionalMother_coprime_prod (p : ℕ) (l : List ℕ)
    (h : ∀ q ∈ l, p.Coprime q) : p.Coprime l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
      exact (h q (by simp)).mul_right (ih (fun t ht => h t (by simp [ht])))

theorem secondFunctionalMother_prod_dvd (l : List ℕ) (n : ℕ)
    (hord : l.Pairwise (· < ·)) (hp : ∀ p ∈ l, p.Prime)
    (hd : ∀ p ∈ l, p ∣ n) : l.prod ∣ n := by
  induction l with
  | nil => simp
  | cons p l ih =>
      obtain ⟨hmin, hord⟩ := List.pairwise_cons.mp hord
      have hp' := hp p (by simp)
      have hcop : p.Coprime l.prod := secondFunctionalMother_coprime_prod p l
        (fun q hq => (Nat.coprime_primes hp' (hp q (by simp [hq]))).mpr
          (ne_of_lt (hmin q hq)))
      exact hcop.mul_dvd_of_dvd_of_dvd (hd p (by simp))
        (ih hord (fun q hq => hp q (by simp [hq])) (fun q hq => hd q (by simp [hq])))

theorem secondFunctionalMother_prefix_source_subset (N d : ℕ) {a f : ℝ}
    {l : List ℕ} (hlen : 2 ≤ l.length) :
    (sieveCarrier N d (d*N) a).filter
      (fun ell => l ∈ fourthRowMotherPrefixes
        (divisorsIn (primeWindow (d*N) a f) ((N-ell)/d)) l.length) ⊆
      secondFunctionalMotherPrefixCarrier N d l := by
  intro ell hell
  obtain ⟨hbase, hl⟩ := mem_filter.mp hell
  obtain ⟨hrange, hprime, hd, hs⟩ := mem_filter.mp hbase
  have hh := secondFunctionalMother_prefix_all hl
  have hmem (p : ℕ) (hp : p ∈ l) := mem_filter.mp (hh.2 p hp)
  have hprod : l.prod ∣ (N-ell)/d := secondFunctionalMother_prod_dvd l _ hh.1
    (fun p hp => (mem_primeWindow.mp (hmem p hp).1).1) (fun p hp => (hmem p hp).2)
  have hcutmem : l.getD (l.length-2) 0 ∈ l := by
    have hi : l.length-2 < l.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hcut := mem_primeWindow.mp (hmem _ hcutmem).1
  change ell ∈ sourceSieveCarrier N (d*l.prod) (d*(l.take (l.length-2)).prod*N)
    (l.getD (l.length-2) 0)
  apply mem_filter.mpr
  refine ⟨hrange, hprime, (Nat.dvd_div_iff_mul_dvd hd).mp hprod, ?_⟩
  apply (sifted_quotient_iff hd (fun q _ hq _ =>
    hq.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right d _) N))).mp
  intro q hq hqM hqlt hqn
  have hqbase : q.Coprime (d*N) := hqM.of_dvd_right
    (by exact ⟨(l.take (l.length-2)).prod, by ring⟩)
  by_cases hqa : (q : ℝ) < a
  · exact hs q hq hqbase hqa hqn
  · have hqw : q ∈ primeWindow (d*N) a f := mem_primeWindow.mpr
      ⟨hq, hqbase, le_of_not_gt hqa, hqlt.trans hcut.2.2.2⟩
    have hqp := secondFunctionalMother_prefix_lower hl hlen q
      (mem_filter.mpr ⟨hqw, hqn⟩) (by exact_mod_cast hqlt)
    have hqd : q ∣ (l.take (l.length-2)).prod := List.dvd_prod hqp
    have hself : q.Coprime q := hqM.of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqd d) N)
    exact hq.ne_one (by simpa [Nat.Coprime] using hself)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherPrefixMass

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem secondFunctionalMother_prefix_mass_le (N d : ℕ) (a b c e f : ℝ)
    (cs : List ℕ) (hcs : 2 ≤ cs.length) :
    (∑ ell ∈ sieveCarrier N d (d*N) a,
      ((fourthRowMotherColoured
        (divisorsIn (primeWindow (d*N) a f) ((N-ell)/d))
        (secondFunctionalMotherColour b c e) cs).card : ℝ)) ≤
      secondFunctionalMotherPrefixTerm N d (d*N) a b c e f cs := by
  let P := primeWindow (d*N) a f
  let A := sieveCarrier N d (d*N) a
  let χ := secondFunctionalMotherColour b c e
  have hf (ell : ℕ) :
      fourthRowMotherColoured (divisorsIn P ((N-ell)/d)) χ cs =
      (secondFunctionalMotherTuples P cs.length).filter
        (fun l => l.map χ = cs ∧
          l ∈ fourthRowMotherPrefixes (divisorsIn P ((N-ell)/d)) cs.length) := by
    ext l
    simp only [fourthRowMotherColoured, mem_filter]
    constructor
    · rintro ⟨hl, hc⟩
      exact ⟨secondFunctionalMother_prefix_in_tuples hl, hc, hl⟩
    · rintro ⟨_, hc, hl⟩
      exact ⟨hl, hc⟩
  have he : (∑ ell ∈ A, ((fourthRowMotherColoured (divisorsIn P ((N-ell)/d)) χ cs).card : ℝ)) =
      ∑ l ∈ secondFunctionalMotherTuples P cs.length,
        if l.map χ = cs then ((A.filter fun ell =>
          l ∈ fourthRowMotherPrefixes (divisorsIn P ((N-ell)/d)) cs.length).card : ℝ) else 0 := by
    simp only [hf, ← sum_boole]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    by_cases hc : l.map χ = cs
    · simp only [hc, ite_true, true_and]
    · simp only [hc, ite_false, false_and, sum_const_zero]
  change (∑ ell ∈ A, ((fourthRowMotherColoured (divisorsIn P ((N-ell)/d)) χ cs).card : ℝ)) ≤ _
  rw [he]
  apply sum_le_sum
  intro l hl
  have hlen := ((secondFunctionalMother_tuple_mem P cs.length l).mp hl).1
  dsimp only [χ]
  by_cases hc : l.map (secondFunctionalMotherColour b c e) = cs
  · simp only [ite_eq_left hc]
    have hsub := secondFunctionalMother_prefix_source_subset N d
      (a := a) (f := f) (l := l) (by omega)
    rw [hlen] at hsub
    exact_mod_cast card_le_card hsub
  · simp only [ite_eq_right hc, le_refl]

theorem secondFunctionalMother_actual_weight_sum (N d : ℕ) {a b c e f : ℝ}
    (haf : a ≤ f) :
    5 * (sourceSieveCount N d (d*N) f : ℝ) ≤
      ∑ ell ∈ sieveCarrier N d (d*N) a,
        secondFunctionalMotherLabelWeight
          (divisorsIn (primeWindow (d*N) a f) ((N-ell)/d))
          (secondFunctionalMotherColour b c e) := by
  rw [fourthRowMother_cutoff_card N d haf, mul_sum]
  apply sum_le_sum
  intro ell _
  simpa only [mul_ite, mul_one, mul_zero] using
    secondFunctionalMother_label_weight
      (divisorsIn (primeWindow (d*N) a f) ((N-ell)/d))
      (secondFunctionalMotherColour b c e)
      (secondFunctionalMother_colour_monotone b c e)
      (fun p _ => secondFunctionalMother_colour_le_three b c e p)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherSourceBands

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem secondFunctionalMother_colour_zero (b c e : ℝ) (p : ℕ) :
    secondFunctionalMotherColour b c e p = 0 ↔ (p : ℝ) < b := by
  unfold secondFunctionalMotherColour
  split_ifs <;> simp_all

theorem secondFunctionalMother_colour_low {b c : ℝ} (hbc : b ≤ c) (e : ℝ) (p : ℕ) :
    secondFunctionalMotherColour b c e p ≤ 1 ↔ (p : ℝ) < c := by
  unfold secondFunctionalMotherColour
  split_ifs <;> simp_all
  linarith

theorem secondFunctionalMother_colour_mid {b c e : ℝ} (hbc : b ≤ c) (hce : c ≤ e) (p : ℕ) :
    secondFunctionalMotherColour b c e p ≤ 2 ↔ (p : ℝ) < e := by
  unfold secondFunctionalMotherColour
  split_ifs <;> simp_all <;> linarith

theorem secondFunctionalMother_colour_two {b c e : ℝ} (hbc : b ≤ c) (p : ℕ) :
    secondFunctionalMotherColour b c e p = 2 ↔ c ≤ (p : ℝ) ∧ (p : ℝ) < e := by
  constructor
  · intro h
    unfold secondFunctionalMotherColour at h
    split_ifs at h with hb hc he <;> norm_num at h
    exact ⟨le_of_not_gt hc, he⟩
  · rintro ⟨hc, he⟩
    have hb : ¬(p : ℝ) < b := by linarith
    simp [secondFunctionalMotherColour, hb, not_lt.mpr hc, he]

theorem secondFunctionalMother_window_filter (M n : ℕ) {a u f : ℝ} (huf : u ≤ f) :
    (divisorsIn (primeWindow M a f) n).filter (fun p : ℕ => (p : ℝ) < u) =
      divisorsIn (primeWindow M a u) n := by
  ext p
  simp only [divisorsIn, mem_filter, mem_primeWindow]
  constructor
  · rintro ⟨⟨⟨hp, hM, ha, _⟩, hd⟩, hu⟩
    exact ⟨⟨hp, hM, ha, hu⟩, hd⟩
  · rintro ⟨⟨hp, hM, ha, hu⟩, hd⟩
    exact ⟨⟨⟨hp, hM, ha, hu.trans_le huf⟩, hd⟩, hu⟩

theorem secondFunctionalMother_band_zero (M n : ℕ) {a b c e f : ℝ} (hbf : b ≤ f) :
    (divisorsIn (primeWindow M a f) n).filter
      (fun p => secondFunctionalMotherColour b c e p = 0) =
      divisorsIn (primeWindow M a b) n := by
  simp only [secondFunctionalMother_colour_zero]
  exact secondFunctionalMother_window_filter M n hbf

theorem secondFunctionalMother_band_low (M n : ℕ) {a b c e f : ℝ}
    (hbc : b ≤ c) (hcf : c ≤ f) :
    (divisorsIn (primeWindow M a f) n).filter
      (fun p => secondFunctionalMotherColour b c e p ≤ 1) =
      divisorsIn (primeWindow M a c) n := by
  simp only [secondFunctionalMother_colour_low hbc]
  exact secondFunctionalMother_window_filter M n hcf

theorem secondFunctionalMother_band_mid (M n : ℕ) {a b c e f : ℝ}
    (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f) :
    (divisorsIn (primeWindow M a f) n).filter
      (fun p => secondFunctionalMotherColour b c e p ≤ 2) =
      divisorsIn (primeWindow M a e) n := by
  simp only [secondFunctionalMother_colour_mid hbc hce]
  exact secondFunctionalMother_window_filter M n hef

theorem secondFunctionalMother_band_two (M n : ℕ) {a b c e f : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hef : e ≤ f) :
    (divisorsIn (primeWindow M a f) n).filter
      (fun p => secondFunctionalMotherColour b c e p = 2) =
      divisorsIn (primeWindow M c e) n := by
  ext p
  simp only [divisorsIn, mem_filter, mem_primeWindow, secondFunctionalMother_colour_two hbc]
  constructor
  · rintro ⟨⟨⟨hp, hM, _, _⟩, hd⟩, hc, he⟩
    exact ⟨⟨hp, hM, hc, he⟩, hd⟩
  · rintro ⟨⟨hp, hM, hc, he⟩, hd⟩
    exact ⟨⟨⟨hp, hM, hab.trans (hbc.trans hc), he.trans_le hef⟩, hd⟩, hc, he⟩

theorem secondFunctionalMother_gamma5_mass (N d : ℕ) {a b c e f : ℝ}
    (hbc : b ≤ c) (hcf : c ≤ f) :
    fourthRowMotherPair N d (d*N) a c a c =
      ∑ ell ∈ sieveCarrier N d (d*N) a,
        ((fourthRowMotherLowPairs (divisorsIn (primeWindow (d*N) a f) ((N-ell)/d))
          (secondFunctionalMotherColour b c e)).card : ℝ) := by
  rw [fourthRowMother_pair_mass]
  simp only [fourthRowMotherLowPairs, secondFunctionalMother_band_low _ _ hbc hcf]

theorem secondFunctionalMother_gamma6_mass (N d : ℕ) {a b c e f : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f) :
    fourthRowMotherPair N d (d*N) a b c e =
      ∑ ell ∈ sieveCarrier N d (d*N) a,
        ((fourthRowMotherCrossPairs (divisorsIn (primeWindow (d*N) a f) ((N-ell)/d))
          (secondFunctionalMotherColour b c e)).card : ℝ) := by
  rw [fourthRowMother_pair_mass]
  apply sum_congr rfl
  intro ell _
  simp only [fourthRowMotherCrossPairs,
    secondFunctionalMother_band_zero _ _ (hbc.trans (hce.trans hef)),
    secondFunctionalMother_band_two _ _ hab hbc hef]
  congr 1
  apply congrArg Finset.card
  apply filter_eq_self.mpr
  rintro ⟨p,q⟩ hpq
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  have hp' := (mem_primeWindow.mp (mem_filter.mp hp).1).2.2.2
  have hq' := (mem_primeWindow.mp (mem_filter.mp hq).1).2.2.1
  exact_mod_cast hp'.trans_le (hbc.trans hq')

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherFinite

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem secondFunctionalMother_prefix_lengths (i : ℕ)
    (hi : i ∈ secondFunctionalMotherPrefixIndices) (cs : List ℕ)
    (hcs : cs ∈ secondFunctionalMotherGammaWords i) : 2 ≤ cs.length := by
  simp only [secondFunctionalMotherPrefixIndices, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [secondFunctionalMotherGammaWords, List.mem_cons, List.not_mem_nil, or_false] at hcs <;>
    aesop

theorem secondFunctionalMother_local_expand (N d M : ℕ) (a b c e f : ℝ) :
    secondFunctionalMotherLocal N d M a b c e f =
      4 * (sourceSieveCount N d (d*N) a : ℝ) + (sourceSieveCount N d (d*N) b : ℝ) -
      fourthRowMotherSingle N d M a f - fourthRowMotherSingle N d M a c -
      fourthRowMotherSingle N d M a e + fourthRowMotherPair N d M a c a c +
      fourthRowMotherPair N d M a b c e +
      (secondFunctionalMotherPrefixIndices.map fun i =>
        ((secondFunctionalMotherGammaWords i).map
          (secondFunctionalMotherPrefixTerm N d M a b c e f)).sum).sum := by
  norm_num [secondFunctionalMotherLocal, secondFunctionalMotherGamma,
    secondFunctionalMotherPrefixIndices, secondFunctionalMotherGammaWords, sum_Icc_succ_top]
  ring

theorem secondFunctionalMother_words_mass_le (N d : ℕ) (a b c e f : ℝ)
    (css : List (List ℕ)) (hcss : ∀ cs ∈ css, 2 ≤ cs.length) :
    (∑ ell ∈ sieveCarrier N d (d*N) a,
      (((css.map fun cs => (fourthRowMotherColoured
        (divisorsIn (primeWindow (d*N) a f) ((N-ell)/d))
        (secondFunctionalMotherColour b c e) cs).card).sum : ℕ) : ℝ)) ≤
      (css.map (secondFunctionalMotherPrefixTerm N d (d*N) a b c e f)).sum := by
  induction css with
  | nil => simp
  | cons cs css ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, sum_add_distrib]
      exact add_le_add (secondFunctionalMother_prefix_mass_le N d a b c e f cs
        (hcss cs (by simp))) (ih (fun t ht => hcss t (by simp [ht])))

theorem secondFunctionalMother_package_mass_le (N d : ℕ) (a b c e f : ℝ)
    (is : List ℕ) (his : ∀ i ∈ is, ∀ cs ∈ secondFunctionalMotherGammaWords i, 2 ≤ cs.length) :
    (∑ ell ∈ sieveCarrier N d (d*N) a,
      (is.map fun i => (secondFunctionalMotherGammaLabels
        (divisorsIn (primeWindow (d*N) a f) ((N-ell)/d))
        (secondFunctionalMotherColour b c e) i : ℝ)).sum) ≤
      (is.map fun i => ((secondFunctionalMotherGammaWords i).map
        (secondFunctionalMotherPrefixTerm N d (d*N) a b c e f)).sum).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, sum_add_distrib]
      exact add_le_add (secondFunctionalMother_words_mass_le N d a b c e f _
        (his i (by simp))) (ih (fun j hj => his j (by simp [hj])))

theorem secondFunctionalMother_masked (N d : ℕ) {a b c e f : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f) :
    5 * (sourceSieveCount N d (d*N) f : ℝ) ≤ secondFunctionalMotherLocal N d (d*N) a b c e f := by
  have hw := secondFunctionalMother_actual_weight_sum (N := N) (d := d)
    (b := b) (c := c) (e := e) (hab.trans (hbc.trans (hce.trans hef)))
  have hp := secondFunctionalMother_package_mass_le N d a b c e f
    secondFunctionalMotherPrefixIndices secondFunctionalMother_prefix_lengths
  rw [secondFunctionalMother_local_expand,
    fourthRowMother_single_mass, fourthRowMother_single_mass, fourthRowMother_single_mass,
    secondFunctionalMother_gamma5_mass N d hbc (hce.trans hef),
    secondFunctionalMother_gamma6_mass N d hab hbc hce hef,
    fourthRowMother_cutoff_card N d hab]
  simp only [secondFunctionalMotherLabelWeight,
    secondFunctionalMother_band_zero _ _ (hbc.trans (hce.trans hef)),
    secondFunctionalMother_band_low _ _ hbc (hce.trans hef),
    secondFunctionalMother_band_mid _ _ hbc hce hef,
    sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at hw
  simp only [sourceSieveCount, source_double_sieve_carriers, Int.cast_natCast] at hw ⊢
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherOriginalWindows

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem secondFunctionalMother_tuples_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q) (r : ℕ) :
    secondFunctionalMotherTuples P r ⊆ secondFunctionalMotherTuples Q r := by
  intro l hl
  obtain ⟨hlen, hord, hm⟩ := (secondFunctionalMother_tuple_mem P r l).mp hl
  exact (secondFunctionalMother_tuple_mem Q r l).mpr ⟨hlen, hord, fun p hp => hPQ (hm p hp)⟩

theorem secondFunctionalMother_prefix_mono (N d : ℕ) (a b c e f : ℝ) (cs : List ℕ) :
    secondFunctionalMotherPrefixTerm N d (d*N) a b c e f cs ≤
      secondFunctionalMotherPrefixTerm N d N a b c e f cs := by
  apply sum_le_sum_of_subset_of_nonneg
    (secondFunctionalMother_tuples_mono (fourthRowMother_window_subset N d a f) cs.length)
  intro l _ _
  split_ifs <;> positivity

theorem secondFunctionalMother_list_sum_mono {α : Type*} (L : List α) (F G : α → ℝ)
    (h : ∀ x ∈ L, F x ≤ G x) : (L.map F).sum ≤ (L.map G).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem secondFunctionalMother_restore_windows (N d : ℕ) (a b c e f : ℝ) :
    secondFunctionalMotherLocal N d (d*N) a b c e f ≤
      secondFunctionalMotherLocal N d N a b c e f +
        fourthRowMotherBadPrime N d a f + fourthRowMotherBadPrime N d a c +
        fourthRowMotherBadPrime N d a e := by
  have h5 := fourthRowMother_pair_mono N d a c a c
  have h6 := fourthRowMother_pair_mono N d a b c e
  have hp := secondFunctionalMother_list_sum_mono secondFunctionalMotherPrefixIndices
    (fun i => ((secondFunctionalMotherGammaWords i).map
      (secondFunctionalMotherPrefixTerm N d (d*N) a b c e f)).sum)
    (fun i => ((secondFunctionalMotherGammaWords i).map
      (secondFunctionalMotherPrefixTerm N d N a b c e f)).sum)
    (fun i _ => secondFunctionalMother_list_sum_mono (secondFunctionalMotherGammaWords i)
      _ _ (fun cs _ => secondFunctionalMother_prefix_mono N d a b c e f cs))
  have hf := fourthRowMother_negative_split N d a f
  have hc := fourthRowMother_negative_split N d a c
  have he := fourthRowMother_negative_split N d a e
  rw [secondFunctionalMother_local_expand, secondFunctionalMother_local_expand]
  linarith

theorem secondFunctionalMother_original_windows (N d : ℕ) {a b c e f : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f) :
    5 * (sourceSieveCount N d (d*N) f : ℝ) ≤
      secondFunctionalMotherLocal N d N a b c e f +
        fourthRowMotherBadPrime N d a f + fourthRowMotherBadPrime N d a c +
        fourthRowMotherBadPrime N d a e :=
  (secondFunctionalMother_masked N d hab hbc hce hef).trans
    (secondFunctionalMother_restore_windows N d a b c e f)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherSource

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def secondFunctionalMotherGammaSum (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) (j : ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    secondFunctionalMotherGamma N d N (wuLocalCutoff N δ d p.S)
      (wuLocalCutoff N δ d p.kappa1) (wuLocalCutoff N δ d p.kappa2)
      (wuLocalCutoff N δ d p.kappa3) (wuLocalCutoff N δ d p.s) j

noncomputable def secondFunctionalMotherRHS (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) : ℝ :=
  4 * wuBoxPhi N δ W p.S + wuBoxPhi N δ W p.kappa1 -
    wuOmega2Sum N δ p.s p.S W - wuOmega2Sum N δ p.kappa2 p.S W -
    wuOmega2Sum N δ p.kappa3 p.S W +
    ∑ j ∈ Icc 5 21, secondFunctionalMotherGammaSum p N δ W j

theorem secondFunctionalMother_weighted_identity (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) :
    (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
      secondFunctionalMotherLocal N d N (wuLocalCutoff N δ d p.S)
        (wuLocalCutoff N δ d p.kappa1) (wuLocalCutoff N δ d p.kappa2)
        (wuLocalCutoff N δ d p.kappa3) (wuLocalCutoff N δ d p.s)) =
      secondFunctionalMotherRHS p N δ W := by
  simp only [secondFunctionalMotherLocal, secondFunctionalMotherGamma,
    mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  simp only [secondFunctionalMotherRHS, wuBoxPhi, convolutionSieveCount,
    wuOmega2Sum, wuOmega2, fourthRowMotherSingle, secondFunctionalMotherGammaSum,
    mul_sum, mul_left_comm]
  rw [sum_comm]
  rfl

theorem secondFunctionalMother_source_finite
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) :
    5 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
      secondFunctionalMotherRHS p N δ (convolutionWuWindows N Δ V) +
        secondFunctionalMotherError p N δ (convolutionWuWindows N Δ V) := by
  rw [← secondFunctionalMother_weighted_identity]
  unfold secondFunctionalMotherError wuBoxPhi convolutionSieveCount
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  obtain ⟨_, _, hab, hbc, hce, hef⟩ := secondFunctionalMother_source_cutoffs p hp
    hN hδ hδhi hb hd
  have h := mul_le_mul_of_nonneg_left
    (secondFunctionalMother_original_windows N d hab hbc hce hef)
    (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d) : (0 : ℝ) ≤ _)
  convert h using 1 <;> ring

theorem secondFunctionalMother_source
    (k : ℕ) (p : SecondFunctionalParameters) (hp : p.MotherAdmissible) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        5 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
          secondFunctionalMotherRHS p N δ (convolutionWuWindows N Δ V) +
            ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T, hT4, hT⟩ := secondFunctionalMother_error_relative k p hp hδ hδhi hε
  refine ⟨T, hT4, ?_⟩
  intro N hN he i Δ V hb
  exact (secondFunctionalMother_source_finite p hp (by omega) hδ hδhi hb).trans
    (add_le_add le_rfl (hT N hN he i Δ V hb))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalJoinedSource

namespace Wu2008DoubleSieve

open Finset FourthRowPhiOmega2

open scoped Classical

theorem secondFunctional_joined_source
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (hS : 3 ≤ p.S) (hS5 : p.S ≤ 5)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        5 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
          (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 -
            4 * wuImprovementLimit true δ p.S - wuImprovementLimit true δ p.kappa1 -
            J δ p.s p.S - J δ p.kappa2 p.S - J δ p.kappa3 p.S + ε) *
              boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) +
          ∑ j ∈ Icc 5 21,
            secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) j := by
  have hδhalf : δ < 1 / 2 := by linarith
  have heps : 0 < ε / 2 := by positivity
  obtain ⟨A, hA4, hA⟩ := secondFunctionalMother_source k p hp hδ hδhalf heps
  obtain ⟨B, _, hB⟩ := SecondFunctionalPhiOmega2.actual_limit_block p hp hs hS hS5
    k hk hδ hδhi heps
  refine ⟨max A B, hA4.trans (le_max_left _ _), ?_⟩
  intro N hN he i Δ V hb
  have ha := hA N ((le_max_left _ _).trans hN) he i Δ V hb
  have hb' := hB N ((le_max_right _ _).trans hN) he i Δ V hb
  simp only [secondFunctionalMotherRHS] at ha
  nlinarith only [ha, hb']

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalGamma9OrderedSource

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

namespace Gamma9OrderedSource

theorem tuples_three (P : Finset ℕ) :
    secondFunctionalMotherTuples P 3 =
      (orderedTriples P).image (fun t => [t.1, t.2.1, t.2.2]) := by
  ext l
  constructor
  · intro hl
    obtain ⟨hlen, hord, hmem⟩ := (secondFunctionalMother_tuple_mem P 3 l).mp hl
    obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.mp hlen
    refine mem_image.mpr ⟨(p,q,r), ?_, rfl⟩
    simp only [orderedTriples, mem_filter, mem_product]
    have hpq : p < q := (List.pairwise_cons.mp hord).1 q (by simp)
    have hqr : q < r := (List.pairwise_cons.mp (List.pairwise_cons.mp hord).2).1 r (by simp)
    exact ⟨⟨hmem p (by simp), hmem q (by simp), hmem r (by simp)⟩, hpq, hqr⟩
  · rintro hl
    obtain ⟨⟨p,q,r⟩, ht, rfl⟩ := mem_image.mp hl
    obtain ⟨⟨hp,hq,hr⟩, hpq,hqr⟩ := (show
      (p ∈ P ∧ q ∈ P ∧ r ∈ P) ∧ p < q ∧ q < r from by
        simpa only [orderedTriples, mem_filter, mem_product] using ht)
    rw [secondFunctionalMother_tuple_mem]
    simp [hp, hq, hr, hpq, hqr, hpq.trans hqr]

theorem sum_tuples_three (P : Finset ℕ) (F : List ℕ → ℝ) :
    (∑ l ∈ secondFunctionalMotherTuples P 3, F l) =
      ∑ t ∈ orderedTriples P, F [t.1, t.2.1, t.2.2] := by
  rw [tuples_three, sum_image]
  intro x _ y _ h
  obtain ⟨p,q,r⟩ := x
  obtain ⟨u,v,w⟩ := y
  simpa only [List.cons.injEq, and_true, Prod.mk.injEq] using h

theorem prefix_three (N d p q r : ℕ) :
    ((secondFunctionalMotherPrefixCarrier N d [p,q,r]).card : ℝ) =
      (sourceSieveCount N (d*p*q*r) (d*p*N) q : ℝ) := by
  simp [fourthRowMotherPrefixCarrier, sourceSieveCount, mul_assoc]

theorem colour_partition (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) (v : ℝ) :
    (if [x,y,z] = [1,1,1] then v else 0) +
    (if [x,y,z] = [1,1,2] then v else 0) +
    (if [x,y,z] = [1,2,2] then v else 0) +
    (if [x,y,z] = [2,2,2] then v else 0) =
      if 1 ≤ x ∧ z ≤ 2 then v else 0 := by
  simp only [List.cons.injEq, and_true]
  split_ifs <;> first | omega | ring

theorem triples_window (M : ℕ) {a b c e f : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f) :
    orderedTriples (primeWindow M b e) =
      (orderedTriples (primeWindow M a f)).filter (fun t =>
        1 ≤ secondFunctionalMotherColour b c e t.1 ∧
          secondFunctionalMotherColour b c e t.2.2 ≤ 2) := by
  ext ⟨p,q,r⟩
  have hc1 : 1 ≤ secondFunctionalMotherColour b c e p ↔ b ≤ (p : ℝ) := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, secondFunctionalMother_colour_zero, not_lt]
  simp only [mem_filter, orderedTriples, mem_product, mem_primeWindow, hc1,
    secondFunctionalMother_colour_mid hbc hce]
  have hpq : p < q → (p : ℝ) < q := fun h => by exact_mod_cast h
  have hqr : q < r → (q : ℝ) < r := fun h => by exact_mod_cast h
  constructor
  · rintro ⟨⟨⟨hp,hpM,hpb,hpe⟩, ⟨hq,hqM,hqb,hqe⟩, hr,hrM,hrb,hre⟩, hpq',hqr'⟩
    exact ⟨⟨⟨⟨hp,hpM,hab.trans hpb,hpe.trans_le hef⟩,
      ⟨hq,hqM,hab.trans hqb,hqe.trans_le hef⟩,
      hr,hrM,hab.trans hrb,hre.trans_le hef⟩,hpq',hqr'⟩,hpb,hre⟩
  · rintro ⟨⟨⟨⟨hp,hpM,_,_⟩,⟨hq,hqM,_,_⟩,hr,hrM,_,_⟩,hpq',hqr'⟩,hpb,hre⟩
    exact ⟨⟨⟨hp,hpM,hpb,(hpq hpq').trans ((hqr hqr').trans hre)⟩,
      ⟨hq,hqM,hpb.trans (hpq hpq').le,(hqr hqr').trans hre⟩,
      hr,hrM,hpb.trans ((hpq hpq').trans (hqr hqr')).le,hre⟩,hpq',hqr'⟩

end Gamma9OrderedSource

theorem secondFunctionalMother_gamma9_ordered_source (N d M : ℕ) {a b c e f : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f) :
    secondFunctionalMotherGamma N d M a b c e f 9 =
      ∑ t ∈ orderedTriples (primeWindow M b e),
        (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  simp only [secondFunctionalMotherGamma, secondFunctionalMotherGammaWords,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    secondFunctionalMotherPrefixTerm, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp only [Gamma9OrderedSource.sum_tuples_three, ← sum_add_distrib]
  rw [Gamma9OrderedSource.triples_window M hab hbc hce hef, sum_filter]
  apply sum_congr rfl
  intro t ht
  obtain ⟨⟨_,_,_⟩, hpq,hqr⟩ := (show
    (t.1 ∈ primeWindow M a f ∧ t.2.1 ∈ primeWindow M a f ∧
      t.2.2 ∈ primeWindow M a f) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 from by
        simpa only [orderedTriples, mem_filter, mem_product] using ht)
  simp only [List.map_cons, List.map_nil, Gamma9OrderedSource.prefix_three]
  simpa only [add_assoc] using Gamma9OrderedSource.colour_partition
    (secondFunctionalMotherColour b c e t.1)
    (secondFunctionalMotherColour b c e t.2.1)
    (secondFunctionalMotherColour b c e t.2.2)
    (secondFunctionalMother_colour_monotone b c e hpq.le)
    (secondFunctionalMother_colour_monotone b c e hqr.le)
    (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ)

end Wu2008DoubleSieve

end

section

-- Source: SecondFunctionalUnitKernelOscillation

open scoped BigOperators Classical

namespace SecondFunctionalUnitKernel

open Set Wu2008DoubleSieve SecondFunctionalUnitFiniteKernel

theorem lower_change_face {m : ℕ} (phi : ℝ) (x y : Fin (m+1) → ℝ) {d : ℝ}
    (hxy : ∀ i, |x i-y i| ≤ d)
    (hc : ¬ (x (Fin.last m) < phi - ∑ i, x i ↔
      y (Fin.last m) < phi - ∑ i, y i)) :
    x ∈ continuousLowerFace phi ((m+2 : ℝ)*d) := by
  have hv : |((∑ i, x i)+x (Fin.last m)) - ((∑ i, y i)+y (Fin.last m))| ≤
      (m+2 : ℝ)*d := by
    convert lower_variation phi x y hxy using 1
    rw [show (phi - ∑ i, x i - x (Fin.last m)) -
      (phi - ∑ i, y i - y (Fin.last m)) =
      -(((∑ i, x i)+x (Fin.last m)) - ((∑ i, y i)+y (Fin.last m))) by ring, abs_neg]
  have hc' : ¬ (row true ((∑ i, x i)+x (Fin.last m)) phi ↔
      row true ((∑ i, y i)+y (Fin.last m)) phi) := by
    simp only [row, ↓reduceIte]
    intro he
    apply hc
    constructor <;> intro h
    · have hh := he.mp (by linarith)
      linarith
    · have hh := he.mpr (by linarith)
      linarith
  have hh := row_change_band true hv hc'
  change |phi - ∑ i, x i - x (Fin.last m)| ≤ _
  rwa [show phi - ∑ i, x i - x (Fin.last m) = -(((∑ i, x i)+x (Fin.last m))-phi) by ring, abs_neg]

theorem cap_change_face {n : ℕ} (phi b : ℝ) (x y : Fin n → ℝ) {d : ℝ}
    (hxy : ∀ i, |x i-y i| ≤ d)
    (hc : ¬ (phi - ∑ i, x i < b ↔ phi - ∑ i, y i < b)) :
    x ∈ continuousCapFace phi b ((n : ℝ)*d) := by
  have hv : |(phi - ∑ i, x i) - (phi - ∑ i, y i)| ≤ (n : ℝ)*d := by
    simpa using cap_variation phi 0 x y hxy
  exact row_change_band true hv hc

theorem U_shared_active {m : ℕ} (phi b : ℝ) (x y : Fin (m+1) → ℝ) {d : ℝ}
    (hx : x ∈ continuousCube (m+1)) (hy : y ∈ continuousCube (m+1))
    (hxy : ∀ i, |x i-y i| ≤ d)
    (hax : x (Fin.last m) < phi - ∑ i, x i ∧ phi - ∑ i, x i < b)
    (hay : y (Fin.last m) < phi - ∑ i, y i ∧ phi - ∑ i, y i < b) :
    |U phi b x - U phi b y| ≤ 100*(m+1 : ℝ)*d := by
  rw [U_literal, U_literal, ite_eq_left hax, ite_eq_left hay]
  have hv := reciprocal_variation
    ((hx (Fin.last m) (mem_univ _)).1.trans hax.1.le)
    ((hy (Fin.last m) (mem_univ _)).1.trans hay.1.le)
  have hs := cap_variation phi 0 x y hxy
  simp only [sub_zero] at hs
  push_cast at hs
  nlinarith

theorem G_jump_bound {m r : ℕ} (phi b : ℝ) (C : Fin r → Fin (m+1) → ℝ)
    (gamma : Fin r → ℝ) (strict : Fin r → Bool) (x y : Fin (m+1) → ℝ)
    (hx : x ∈ continuousCube (m+1)) (hy : y ∈ continuousCube (m+1)) :
    |G phi b C gamma strict x - G phi b C gamma strict y| ≤ 10 := by
  have h1 := G_range phi b C gamma strict hx
  have h2 := G_range phi b C gamma strict hy
  apply abs_le.mpr
  constructor <;> linarith

theorem G_oscillation {m r : ℕ} (phi b : ℝ) (C : Fin r → Fin (m+1) → ℝ)
    (gamma : Fin r → ℝ) (strict : Fin r → Bool) (x y : Fin (m+1) → ℝ) {d : ℝ}
    (hd : 0 ≤ d) (hx : x ∈ continuousCube (m+1)) (hy : y ∈ continuousCube (m+1))
    (hxy : ∀ i, |x i-y i| ≤ d) :
    |G phi b C gamma strict x - G phi b C gamma strict y| ≤
      100*(m+1 : ℝ)*d +
      (if |phi - ∑ i, x i - x (Fin.last m)| ≤ (m+2 : ℝ)*d then 10 else 0) +
      (if |phi - ∑ i, x i - b| ≤ (m+1 : ℝ)*d then 10 else 0) +
      ∑ q, (if |dot (C q) x - gamma q| ≤ (∑ i, |C q i|)*d then 10 else 0) := by
  have hbase : 0 ≤ 100*(m+1 : ℝ)*d := by positivity
  have hl0 : 0 ≤ (if |phi - ∑ i, x i - x (Fin.last m)| ≤ (m+2 : ℝ)*d then (10 : ℝ) else 0) := by split_ifs <;> norm_num
  have hb0 : 0 ≤ (if |phi - ∑ i, x i - b| ≤ (m+1 : ℝ)*d then (10 : ℝ) else 0) := by split_ifs <;> norm_num
  have hrow0 (q : Fin r) : 0 ≤ (if |dot (C q) x - gamma q| ≤ (∑ i, |C q i|)*d then (10 : ℝ) else 0) := by split_ifs <;> norm_num
  have hsum0 := Finset.sum_nonneg (fun q (_ : q ∈ Finset.univ) => hrow0 q)
  have hj := G_jump_bound phi b C gamma strict x y hx hy
  by_cases hl : |phi - ∑ i, x i - x (Fin.last m)| ≤ (m+2 : ℝ)*d
  · rw [ite_eq_left hl]
    linarith
  by_cases hb : |phi - ∑ i, x i - b| ≤ (m+1 : ℝ)*d
  · rw [ite_eq_left hb]
    linarith
  by_cases hr : ∃ q, |dot (C q) x - gamma q| ≤ (∑ i, |C q i|)*d
  · obtain ⟨q,hq⟩ := hr
    have hh := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => hrow0 q) (Finset.mem_univ q)
    rw [ite_eq_left hq] at hh
    linarith
  have hs : ∀ q, ¬ |dot (C q) x - gamma q| ≤ (∑ i, |C q i|)*d := by simpa using hr
  rw [ite_eq_right hl, ite_eq_right hb]
  simp only [ite_eq_right (hs _), Finset.sum_const_zero, add_zero]
  have hlEq : x (Fin.last m) < phi - ∑ i, x i ↔ y (Fin.last m) < phi - ∑ i, y i := by
    by_contra hc
    exact hl (lower_change_face phi x y hxy hc)
  have hbEq : phi - ∑ i, x i < b ↔ phi - ∑ i, y i < b := by
    by_contra hc
    have hh := cap_change_face phi b x y hxy hc
    exact hb (by simpa [continuousCapFace, Nat.cast_add, Nat.cast_one] using hh)
  have hmEq : mask C gamma strict x ↔ mask C gamma strict y := by
    apply forall_congr'
    intro q
    by_contra hc
    exact hs q (affine_change_band (strict q) (C q) x y (gamma q) hxy hc)
  unfold G
  by_cases hm : mask C gamma strict x
  · rw [ite_eq_left hm, ite_eq_left (hmEq.mp hm)]
    by_cases ha : x (Fin.last m) < phi - ∑ i, x i ∧ phi - ∑ i, x i < b
    · exact U_shared_active phi b x y hx hy hxy ha ⟨hlEq.mp ha.1, hbEq.mp ha.2⟩
    · have hay : ¬ (y (Fin.last m) < phi - ∑ i, y i ∧ phi - ∑ i, y i < b) :=
        fun hh => ha ⟨hlEq.mpr hh.1, hbEq.mpr hh.2⟩
      rw [U_literal, U_literal, ite_eq_right ha, ite_eq_right hay, sub_self, abs_zero]
      exact hbase
  · rw [ite_eq_right hm, ite_eq_right (fun hh => hm (hmEq.mpr hh)), sub_self, abs_zero]
    exact hbase

end SecondFunctionalUnitKernel

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighDictionary

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnit

open Set MeasureTheory SecondFunctionalUnitKernel SecondFunctionalUnitPrimeFibre

def D20 (a2 a3 b : ℝ) (x : Fin 5 → ℝ) : Prop :=
  a2 ≤ x 0 ∧ x 0 ≤ a3 ∧ a3 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4 ∧ x 4 ≤ b

def D21 (a3 b : ℝ) (x : Fin 6 → ℝ) : Prop :=
  a3 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4 ∧ x 4 ≤ x 5 ∧ x 5 ≤ b

def Q20 (a2 a3 b : ℝ) (t : Fin 4 → ℝ) : Prop :=
  a2 ≤ t 0 ∧ t 0 < a3 ∧ a3 ≤ t 1 ∧ t 1 < t 2 ∧ t 2 < t 3 ∧ t 3 < b

def Q21 (a3 b : ℝ) (t : Fin 5 → ℝ) : Prop :=
  a3 ≤ t 0 ∧ t 0 < t 1 ∧ t 1 < t 2 ∧ t 2 < t 3 ∧ t 3 < t 4 ∧ t 4 < b

def C20 : Fin 6 → Fin 4 → ℝ :=
  ![![-1,0,0,0], ![1,0,0,0], ![0,-1,0,0], ![0,1,-1,0], ![0,0,1,-1], ![0,0,0,1]]

def C21 : Fin 6 → Fin 5 → ℝ :=
  ![![-1,0,0,0,0], ![1,-1,0,0,0], ![0,1,-1,0,0], ![0,0,1,-1,0],
    ![0,0,0,1,-1], ![0,0,0,0,1]]

def gamma20 (a2 a3 b : ℝ) : Fin 6 → ℝ := ![-a2,a3,-a3,0,0,b]

def gamma21 (a3 b : ℝ) : Fin 6 → ℝ := ![-a3,0,0,0,0,b]

def flags20 : Fin 6 → Bool := ![false,true,false,true,true,true]

def flags21 : Fin 6 → Bool := ![false,true,true,true,true,true]

theorem dictionary20 (a2 a3 b : ℝ) (t : Fin 4 → ℝ) :
    mask C20 (gamma20 a2 a3 b) flags20 t ↔ Q20 a2 a3 b t := by
  simp [mask, row, dot, C20, gamma20, flags20, Q20, Fin.forall_fin_succ,
    Fin.sum_univ_succ, ← sub_eq_add_neg]

theorem dictionary21 (a3 b : ℝ) (t : Fin 5 → ℝ) :
    mask C21 (gamma21 a3 b) flags21 t ↔ Q21 a3 b t := by
  simp [mask, row, dot, C21, gamma21, flags21, Q21, Fin.forall_fin_succ,
    Fin.sum_univ_succ, ← sub_eq_add_neg]

def witness20 : Fin 6 → Fin 4 := ![0,0,1,1,2,3]

def witness21 : Fin 6 → Fin 5 := ![0,0,1,2,3,4]

theorem witness20_spec : ∀ q, 1 ≤ |C20 q (witness20 q)| := by
  norm_num [Fin.forall_fin_succ, C20, witness20]

theorem witness21_spec : ∀ q, 1 ≤ |C21 q (witness21 q)| := by
  norm_num [Fin.forall_fin_succ, C21, witness21]

theorem normalized20 : ∀ q, ∃ j, 1 ≤ |C20 q j| := fun q => ⟨witness20 q, witness20_spec q⟩

theorem normalized21 : ∀ q, ∃ j, 1 ≤ |C21 q j| := fun q => ⟨witness21 q, witness21_spec q⟩

noncomputable def primePrefix20 (R a2 a3 b : ℝ) : Finset (Fin 4 → primeSlabPrimes R) :=
  Finset.univ.filter fun f =>
    R ^ a2 ≤ ((f 0).val : ℝ) ∧ ((f 0).val : ℝ) < R ^ a3 ∧
    R ^ a3 ≤ ((f 1).val : ℝ) ∧ (f 1).val < (f 2).val ∧
    (f 2).val < (f 3).val ∧ ((f 3).val : ℝ) < R ^ b

noncomputable def primePrefix21 (R a3 b : ℝ) : Finset (Fin 5 → primeSlabPrimes R) :=
  Finset.univ.filter fun f =>
    R ^ a3 ≤ ((f 0).val : ℝ) ∧ (f 0).val < (f 1).val ∧
    (f 1).val < (f 2).val ∧ (f 2).val < (f 3).val ∧
    (f 3).val < (f 4).val ∧ ((f 4).val : ℝ) < R ^ b

theorem power_le_coordinate {n : ℕ} {R : ℝ} (hR : 1 < R)
    (f : Fin n → primeSlabPrimes R) (j : Fin n) (a : ℝ) :
    R ^ a ≤ ((f j).val : ℝ) ↔ a ≤ coordinate f j := by
  rw [← coordinate_power hR f j, Real.rpow_le_rpow_left_iff hR]

theorem coordinate_lt_power {n : ℕ} {R : ℝ} (hR : 1 < R)
    (f : Fin n → primeSlabPrimes R) (j : Fin n) (a : ℝ) :
    ((f j).val : ℝ) < R ^ a ↔ coordinate f j < a := by
  rw [← coordinate_power hR f j, Real.rpow_lt_rpow_left_iff hR]

theorem prime_lt_coordinate {n : ℕ} {R : ℝ} (hR : 1 < R)
    (f : Fin n → primeSlabPrimes R) (i j : Fin n) :
    (f i).val < (f j).val ↔ coordinate f i < coordinate f j := by
  have h : ((f i).val : ℝ) < ((f j).val : ℝ) ↔ coordinate f i < coordinate f j := by
    rw [← coordinate_power hR f i, ← coordinate_power hR f j, Real.rpow_lt_rpow_left_iff hR]
  exact (Nat.cast_lt (α := ℝ)).symm.trans h

theorem mem_primePrefix20 {R : ℝ} (hR : 1 < R) (a2 a3 b : ℝ)
    (f : Fin 4 → primeSlabPrimes R) :
    f ∈ primePrefix20 R a2 a3 b ↔ Q20 a2 a3 b (coordinate f) := by
  simp only [primePrefix20, Finset.mem_filter, Finset.mem_univ, true_and, Q20,
    power_le_coordinate hR, coordinate_lt_power hR, prime_lt_coordinate hR]

theorem mem_primePrefix21 {R : ℝ} (hR : 1 < R) (a3 b : ℝ)
    (f : Fin 5 → primeSlabPrimes R) :
    f ∈ primePrefix21 R a3 b ↔ Q21 a3 b (coordinate f) := by
  simp only [primePrefix21, Finset.mem_filter, Finset.mem_univ, true_and, Q21,
    power_le_coordinate hR, coordinate_lt_power hR, prime_lt_coordinate hR]

theorem primePrefix20_exact {R : ℝ} (hR : 1 < R) (a2 a3 b : ℝ) :
    primePrefix20 R a2 a3 b = Finset.univ.filter
      (fun f => mask C20 (gamma20 a2 a3 b) flags20 (coordinate f)) := by
  ext f; simp [mem_primePrefix20 hR, dictionary20]

theorem primePrefix21_exact {R : ℝ} (hR : 1 < R) (a3 b : ℝ) :
    primePrefix21 R a3 b = Finset.univ.filter
      (fun f => mask C21 (gamma21 a3 b) flags21 (coordinate f)) := by
  ext f; simp [mem_primePrefix21 hR, dictionary21]

end Wu2008DoubleSieve.HighUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitMaskedSample

open scoped BigOperators Classical

namespace SecondFunctionalUnitMasked

open Set MeasureTheory Wu2008DoubleSieve SecondFunctionalUnitKernel

noncomputable def sample {m r : ℕ} (k : ℕ) (phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (strict : Fin r → Bool)
    (a : GridIndex (m+1) k) : ℝ := G phi b C gamma strict (gridCenter a)

noncomputable def primeSum {m r : ℕ} (R phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (strict : Fin r → Bool) : ℝ :=
  ∑ f : Fin (m+1) → primeSlabPrimes R,
    primeSlabWeight R f * G phi b C gamma strict (gridCoordinates R f)

noncomputable def integral {m r : ℕ} (phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (strict : Fin r → Bool) : ℝ :=
  ∫ t in continuousCube (m+1), G phi b C gamma strict t * continuousDensity t

noncomputable def envelope {m r : ℕ} (h phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (t : Fin (m+1) → ℝ) : ℝ :=
  100*(m+1 : ℝ)*h +
  (if |phi - ∑ i, t i - t (Fin.last m)| ≤ (m+2 : ℝ)*h then 10 else 0) +
  (if |phi - ∑ i, t i - b| ≤ (m+1 : ℝ)*h then 10 else 0) +
  ∑ q, (if |dot (C q) t - gamma q| ≤ (∑ i, |C q i|)*h then 10 else 0)

theorem sample_bound {m r : ℕ} (k : ℕ) (phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (strict : Fin r → Bool)
    (a : GridIndex (m+1) k) : |sample k phi b C gamma strict a| ≤ 10 := by
  have hr := G_range phi b C gamma strict
    (gridClosed_subset_cube a (gridCell_subset_closed a (gridCenter_mem a)))
  exact (abs_of_nonneg hr.1).trans_le hr.2

theorem sampling_pointwise {m r : ℕ} (k : ℕ) (phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (strict : Fin r → Bool)
    {t : Fin (m+1) → ℝ} (ht : t ∈ continuousCube (m+1)) :
    |G phi b C gamma strict t - gridStep (sample k phi b C gamma strict) t| ≤
      envelope (gridWidth k) phi b C gamma t := by
  obtain ⟨a, ha, _⟩ := (gridCell_partition (k := k)).mp ht
  rw [gridStep_on_cell _ a ha]
  exact G_oscillation phi b C gamma strict t (gridCenter a) (gridWidth_pos k).le ht
    (gridClosed_subset_cube a (gridCell_subset_closed a (gridCenter_mem a)))
    (gridCell_oscillation ha (gridCenter_mem a))

end SecondFunctionalUnitMasked

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighSections

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnit

open Set MeasureTheory SecondFunctionalUnitKernel SecondFunctionalUnitFiniteKernel

noncomputable def append {n : ℕ} (phi : ℝ) (t : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc t (phi - ∑ i, t i)

noncomputable def section20 (a2 a3 b phi : ℝ) (t : Fin 4 → ℝ) : ℝ :=
  if D20 a2 a3 b (append phi t) then 1 / ((∏ i, t i) * (phi - ∑ i, t i)) else 0

noncomputable def section21 (a3 b phi : ℝ) (t : Fin 5 → ℝ) : ℝ :=
  if D21 a3 b (append phi t) then 1 / ((∏ i, t i) * (phi - ∑ i, t i)) else 0

noncomputable def J20 (a2 a3 b phi : ℝ) : ℝ := ∫ t, section20 a2 a3 b phi t

noncomputable def J21 (a3 b phi : ℝ) : ℝ := ∫ t, section21 a3 b phi t

def closedMask {n r : ℕ} (C : Fin r → Fin n → ℝ) (gamma : Fin r → ℝ)
    (t : Fin n → ℝ) : Prop := ∀ q, dot (C q) t ≤ gamma q

theorem D20_append (a2 a3 b phi : ℝ) (t : Fin 4 → ℝ) :
    D20 a2 a3 b (append phi t) ↔
      a2 ≤ t 0 ∧ t 0 ≤ a3 ∧ a3 ≤ t 1 ∧ t 1 ≤ t 2 ∧ t 2 ≤ t 3 ∧
      t 3 ≤ phi - ∑ i, t i ∧ phi - ∑ i, t i ≤ b := by
  rfl

theorem D21_append (a3 b phi : ℝ) (t : Fin 5 → ℝ) :
    D21 a3 b (append phi t) ↔
      a3 ≤ t 0 ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2 ∧ t 2 ≤ t 3 ∧ t 3 ≤ t 4 ∧
      t 4 ≤ phi - ∑ i, t i ∧ phi - ∑ i, t i ≤ b := by
  rfl

theorem D20_closed_dictionary (a2 a3 b phi : ℝ) (t : Fin 4 → ℝ) :
    D20 a2 a3 b (append phi t) ↔ closedMask C20 (gamma20 a2 a3 b) t ∧
      t (Fin.last 3) ≤ phi - ∑ i, t i ∧ phi - ∑ i, t i ≤ b := by
  rw [D20_append]
  generalize hv : phi - ∑ i, t i = v
  simp only [closedMask, C20, gamma20, dot, Fin.forall_fin_succ, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, Fin.forall_fin_zero,
    and_true, zero_mul, one_mul, neg_one_mul, add_zero, zero_add]
  change (a2 ≤ t 0 ∧ t 0 ≤ a3 ∧ a3 ≤ t 1 ∧ t 1 ≤ t 2 ∧ t 2 ≤ t 3 ∧
    t 3 ≤ v ∧ v ≤ b) ↔
    (-t 0 ≤ -a2 ∧ t 0 ≤ a3 ∧ -t 1 ≤ -a3 ∧ t 1 + -t 2 ≤ 0 ∧
      t 2 + -t 3 ≤ 0 ∧ t 3 ≤ b) ∧ t 3 ≤ v ∧ v ≤ b
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
    refine ⟨⟨?_,h1,?_,?_,?_,?_⟩,h5,h6⟩ <;> linarith
  · rintro ⟨⟨h0,h1,h2,h3,h4,_⟩,h5,h6⟩
    refine ⟨?_,h1,?_,?_,?_,h5,h6⟩ <;> linarith

theorem D21_closed_dictionary (a3 b phi : ℝ) (t : Fin 5 → ℝ) :
    D21 a3 b (append phi t) ↔ closedMask C21 (gamma21 a3 b) t ∧
      t (Fin.last 4) ≤ phi - ∑ i, t i ∧ phi - ∑ i, t i ≤ b := by
  rw [D21_append]
  generalize hv : phi - ∑ i, t i = v
  simp only [closedMask, C21, gamma21, dot, Fin.forall_fin_succ, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, Fin.forall_fin_zero,
    and_true, zero_mul, one_mul, neg_one_mul, add_zero, zero_add]
  change (a3 ≤ t 0 ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2 ∧ t 2 ≤ t 3 ∧ t 3 ≤ t 4 ∧
    t 4 ≤ v ∧ v ≤ b) ↔
    (-t 0 ≤ -a3 ∧ t 0 + -t 1 ≤ 0 ∧ t 1 + -t 2 ≤ 0 ∧ t 2 + -t 3 ≤ 0 ∧
      t 3 + -t 4 ≤ 0 ∧ t 4 ≤ b) ∧ t 4 ≤ v ∧ v ≤ b
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,h5,h6⟩ <;> linarith
  · rintro ⟨⟨h0,h1,h2,h3,h4,_⟩,h5,h6⟩
    refine ⟨?_,?_,?_,?_,?_,h5,h6⟩ <;> linarith

theorem D20_cube {a2 a3 b phi : ℝ} (ha : 1/10 ≤ a2) (hb : b ≤ 1/2)
    {t : Fin 4 → ℝ} (ht : D20 a2 a3 b (append phi t)) : t ∈ continuousCube 4 := by
  rcases (D20_append a2 a3 b phi t).mp ht with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  simp only [continuousCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc,
    Fin.forall_fin_succ]
  change (1/10 ≤ t 0 ∧ t 0 ≤ 1/2) ∧ (1/10 ≤ t 1 ∧ t 1 ≤ 1/2) ∧ (1/10 ≤ t 2 ∧ t 2 ≤ 1/2) ∧ (1/10 ≤ t 3 ∧ t 3 ≤ 1/2) ∧ (∀ i : Fin 0, _)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩, fun i => Fin.elim0 i⟩ <;> linarith

theorem D21_cube {a3 b phi : ℝ} (ha : 1/10 ≤ a3) (hb : b ≤ 1/2)
    {t : Fin 5 → ℝ} (ht : D21 a3 b (append phi t)) : t ∈ continuousCube 5 := by
  rcases (D21_append a3 b phi t).mp ht with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  simp only [continuousCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc,
    Fin.forall_fin_succ]
  change (1/10 ≤ t 0 ∧ t 0 ≤ 1/2) ∧ (1/10 ≤ t 1 ∧ t 1 ≤ 1/2) ∧ (1/10 ≤ t 2 ∧ t 2 ≤ 1/2) ∧ (1/10 ≤ t 3 ∧ t 3 ≤ 1/2) ∧ (1/10 ≤ t 4 ∧ t 4 ≤ 1/2) ∧ (∀ i : Fin 0, _)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩, fun i => Fin.elim0 i⟩ <;> linarith

theorem density_reciprocal {n : ℕ} (t : Fin n → ℝ) (v : ℝ) :
    1 / ((∏ i, t i) * v) = (1/v) * continuousDensity t := by
  simp [continuousDensity, mul_comm]

theorem rows_ae {n r : ℕ} (C : Fin r → Fin n → ℝ) (gamma : Fin r → ℝ)
    (hC : ∀ q, ∃ j, 1 ≤ |C q j|) :
    ∀ᵐ t ∂volume, t ∈ continuousCube n → ∀ q, dot (C q) t ≠ gamma q := by
  have hh : ∀ q, ∀ᵐ t ∂volume, t ∈ continuousCube n → dot (C q) t ≠ gamma q := by
    intro q
    obtain ⟨j,hj⟩ := hC q
    have hz := continuousHyperplane_null j (C q) (gamma q) hj
    have he := (measure_eq_zero_iff_ae_notMem).mp hz
    filter_upwards [he] with t ht hcube heq
    exact ht ⟨hcube, heq⟩
  filter_upwards [ae_all_iff.mpr hh] with t ht hcube q
  exact ht q hcube

theorem lower_ae {m : ℕ} (phi : ℝ) :
    ∀ᵐ t ∂volume, t ∈ continuousCube (m+1) →
      t (Fin.last m) ≠ phi - ∑ i, t i := by
  have he := (measure_eq_zero_iff_ae_notMem).mp (continuousLowerFace_null (n := m) phi)
  filter_upwards [he] with t ht hc heq
  apply ht
  refine ⟨hc,?_⟩
  simp [continuousLowerFace, ← heq]

theorem cap_ae {n : ℕ} (j : Fin n) (phi b : ℝ) :
    ∀ᵐ t ∂volume, t ∈ continuousCube n → phi - ∑ i, t i ≠ b := by
  have he := (measure_eq_zero_iff_ae_notMem).mp (continuousCapFace_null j phi b)
  filter_upwards [he] with t ht hc heq
  apply ht
  refine ⟨hc,?_⟩
  simp [continuousCapFace, heq]

theorem closedMask_iff {n r : ℕ} (C : Fin r → Fin n → ℝ) (gamma : Fin r → ℝ)
    (flags : Fin r → Bool) (t : Fin n → ℝ) (ht : ∀ q, dot (C q) t ≠ gamma q) :
    closedMask C gamma t ↔ mask C gamma flags t := by
  unfold closedMask mask
  apply forall_congr'
  intro q
  unfold row
  cases flags q <;> simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h => lt_of_le_of_ne h (ht q), le_of_lt⟩

theorem closed_section_ae {m r : ℕ} (phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (flags : Fin r → Bool)
    (hC : ∀ q, ∃ j, 1 ≤ |C q j|)
    (D : (Fin (m+1) → ℝ) → Prop)
    (hD : ∀ t, D t ↔ closedMask C gamma t ∧
      t (Fin.last m) ≤ phi - ∑ i, t i ∧ phi - ∑ i, t i ≤ b)
    (hS : ∀ t, D t → t ∈ continuousCube (m+1)) :
    (fun t => if D t then 1 / ((∏ i, t i) * (phi - ∑ i, t i)) else 0) =ᵐ[volume]
      (continuousCube (m+1)).indicator (fun t => G phi b C gamma flags t * continuousDensity t) := by
  filter_upwards [rows_ae C gamma hC, lower_ae (m := m) phi,
    cap_ae (Fin.last m) phi b] with t hr hl hu
  by_cases hc : t ∈ continuousCube (m+1)
  · rw [Set.indicator_of_mem hc]
    have hd : D t ↔ mask C gamma flags t ∧
        t (Fin.last m) < phi - ∑ i, t i ∧ phi - ∑ i, t i < b := by
      rw [hD t, closedMask_iff C gamma flags t (hr hc)]
      exact and_congr_right (fun _ => and_congr
        ⟨fun h => lt_of_le_of_ne h (hl hc), le_of_lt⟩
        ⟨fun h => lt_of_le_of_ne h (hu hc), le_of_lt⟩)
    simp only [hd, G, U, F, density_reciprocal]
    split_ifs <;> simp_all
  · rw [Set.indicator_of_notMem hc, ite_eq_right (fun h => hc (hS t h))]

theorem closed_section_integrable {m r : ℕ} (phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (flags : Fin r → Bool)
    (hC : ∀ q, ∃ j, 1 ≤ |C q j|)
    (D : (Fin (m+1) → ℝ) → Prop)
    (hD : ∀ t, D t ↔ closedMask C gamma t ∧
      t (Fin.last m) ≤ phi - ∑ i, t i ∧ phi - ∑ i, t i ≤ b)
    (hS : ∀ t, D t → t ∈ continuousCube (m+1)) :
    Integrable (fun t => if D t then 1 / ((∏ i, t i) * (phi - ∑ i, t i)) else 0) := by
  have hi := (integrable_indicator_iff (continuousCube_measurable (m+1))).mpr
    (G_weighted_integrable phi b C gamma flags)
  exact hi.congr (closed_section_ae phi b C gamma flags hC D hD hS).symm

end Wu2008DoubleSieve.HighUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitMaskedPayment

open scoped BigOperators Classical Topology

namespace SecondFunctionalUnitMasked

open Set MeasureTheory Filter Wu2008DoubleSieve SecondFunctionalUnitKernel

noncomputable def budget {m r : ℕ} (C : Fin r → Fin (m+1) → ℝ) (a h e : ℝ) : ℝ :=
  100*(m+1 : ℝ)*h*a^(m+1) +
  10*(a^m*(20*((m+2 : ℝ)*h)+e)) +
  10*(a^m*(20*((m+1 : ℝ)*h)+e)) +
  ∑ q, 10*(a^m*(20*((∑ i, |C q i|)*h)+e))

theorem prime_envelope_identity {m r : ℕ} (R h phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) :
    (∑ f : Fin (m+1) → primeSlabPrimes R,
      primeSlabWeight R f * envelope h phi b C gamma (gridCoordinates R f)) =
    100*(m+1 : ℝ)*h*(∑ f : Fin (m+1) → primeSlabPrimes R, primeSlabWeight R f) +
    10*primeSlabUnitLowerMass m R phi ((m+2 : ℝ)*h) +
    10*primeSlabUnitCapMass m R phi b ((m+1 : ℝ)*h) +
    ∑ q, 10*primeSlabMass R (C q) (gamma q) ((∑ i, |C q i|)*h) := by
  simp only [envelope, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      · rw [← Finset.sum_mul, mul_comm, Finset.mul_sum]
      · simp only [primeSlabUnitLowerMass, Finset.mul_sum, gridCoordinates, mul_ite,
          zero_mul, mul_comm]
    · simp only [primeSlabUnitCapMass, Finset.mul_sum, gridCoordinates, mul_ite,
        zero_mul, mul_comm]
  · rw [Finset.sum_comm]
    simp only [primeSlabMass, Finset.mul_sum, dot, gridCoordinates, mul_ite,
      zero_mul, mul_comm]

theorem prime_sampling_eventually {m r : ℕ} (C : Fin r → Fin (m+1) → ℝ)
    (hC : ∀ q, ∃ j, 1 ≤ |C q j|) :
    ∀ᶠ R : ℝ in atTop, ∀ (k : ℕ) (phi b : ℝ) (gamma : Fin r → ℝ)
      (strict : Fin r → Bool),
      |primeSum R phi b C gamma strict - gridPrimeSum R (sample k phi b C gamma strict)| ≤
        budget C 5 (gridWidth k) (primeOrderedDiscrepancy R) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), SecondFunctionalUnitFiniteKernel.mass_eventually,
    primeSlab_unit_eventually_uniform, primeSlab_eventually_uniform] with R hR hm hu hs
  intro k phi b gamma strict
  have hh := (gridWidth_pos k).le
  have hl := (hu m phi b ((m+2 : ℝ)*gridWidth k) (by positivity)).1
  have hb := (hu m phi b ((m+1 : ℝ)*gridWidth k) (by positivity)).2
  have hq (q : Fin r) : primeSlabMass R (C q) (gamma q) ((∑ i, |C q i|)*gridWidth k) ≤
      5^m*(20*((∑ i, |C q i|)*gridWidth k)+primeOrderedDiscrepancy R) := by
    obtain ⟨j,hj⟩ := hC q
    simpa only [Nat.add_sub_cancel] using
      hs (m+1) (C q) (gamma q) ((∑ i, |C q i|)*gridWidth k) (by positivity) j hj
  calc
    _ ≤ ∑ f : Fin (m+1) → primeSlabPrimes R,
        primeSlabWeight R f * envelope (gridWidth k) phi b C gamma (gridCoordinates R f) := by
      unfold primeSum gridPrimeSum
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro f _
      rw [← mul_sub, abs_mul, abs_of_nonneg (gridWeight_nonneg R f)]
      exact mul_le_mul_of_nonneg_left
        (sampling_pointwise k phi b C gamma strict (gridCoordinates_mem hR f)) (gridWeight_nonneg R f)
    _ ≤ _ := by
      rw [prime_envelope_identity]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hm (m+1) Finset.univ) (by positivity))
        (mul_le_mul_of_nonneg_left hl (by norm_num)))
        (mul_le_mul_of_nonneg_left hb (by norm_num)))
        (Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hq q) (by norm_num)))

noncomputable def jumpDensity {n : ℕ} (s : Set (Fin n → ℝ)) (t : Fin n → ℝ) : ℝ :=
  (if t ∈ s then 10 else 0) * continuousDensity t

theorem jumpDensity_eq {n : ℕ} (s : Set (Fin n → ℝ)) (t : Fin n → ℝ) :
    jumpDensity s t = 10 * s.indicator continuousDensity t := by
  simp only [jumpDensity, Set.indicator_apply]
  split_ifs <;> ring

theorem jumpDensity_integrable {n : ℕ} {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    IntegrableOn (jumpDensity s) (continuousCube n) := by
  change IntegrableOn (fun t => jumpDensity s t) (continuousCube n)
  simp_rw [jumpDensity_eq]
  exact ((continuousDensity_integrable n).indicator hs).const_mul 10

theorem jumpDensity_integral {n : ℕ} {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    (∫ t in continuousCube n, jumpDensity s t) =
      10*(∫ t in continuousCube n ∩ s, continuousDensity t) := by
  simp_rw [jumpDensity_eq]
  rw [integral_const_mul, setIntegral_indicator hs]

theorem envelope_density_identity {m r : ℕ} (h phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (t : Fin (m+1) → ℝ) :
    envelope h phi b C gamma t * continuousDensity t =
    100*(m+1 : ℝ)*h*continuousDensity t +
    jumpDensity (continuousLowerFace phi ((m+2 : ℝ)*h)) t +
    jumpDensity (continuousCapFace phi b ((m+1 : ℝ)*h)) t +
    ∑ q, jumpDensity (continuousBand (C q) (gamma q) ((∑ i, |C q i|)*h)) t := by
  simp only [envelope, add_mul, Finset.sum_mul, jumpDensity,
    continuousLowerFace, continuousCapFace, continuousBand, Set.mem_ofPred_eq, dot]

theorem envelope_integrable {m r : ℕ} (h phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) :
    IntegrableOn (fun t => envelope h phi b C gamma t * continuousDensity t)
      (continuousCube (m+1)) := by
  simp_rw [envelope_density_identity]
  apply Integrable.add
  · apply Integrable.add
    · exact ((continuousDensity_integrable (m+1)).const_mul _).add
        (jumpDensity_integrable (by rw [continuousLowerFace_eq]; apply continuousBand_measurable))
    · exact jumpDensity_integrable (by rw [continuousCapFace_eq]; apply continuousBand_measurable)
  · exact integrable_finsetSum Finset.univ fun q _ =>
      jumpDensity_integrable (continuousBand_measurable (C q) (gamma q) ((∑ i, |C q i|) * h))

theorem continuous_envelope_bound {m r : ℕ} (C : Fin r → Fin (m+1) → ℝ)
    (hC : ∀ q, ∃ j, 1 ≤ |C q j|) (h phi b : ℝ) (hh : 0 ≤ h) (gamma : Fin r → ℝ) :
    (∫ t in continuousCube (m+1), envelope h phi b C gamma t * continuousDensity t) ≤
      budget C 4 h 0 := by
  have hL : MeasurableSet (continuousLowerFace (n := m) phi ((m+2 : ℝ)*h)) := by
    rw [continuousLowerFace_eq]; apply continuousBand_measurable
  have hB : MeasurableSet (continuousCapFace (n := m+1) phi b ((m+1 : ℝ)*h)) := by
    rw [continuousCapFace_eq]; apply continuousBand_measurable
  have hQ (q : Fin r) := continuousBand_measurable (C q) (gamma q) ((∑ i, |C q i|)*h)
  have h0 : IntegrableOn (fun t : Fin (m+1) → ℝ => 100*(m+1 : ℝ)*h*continuousDensity t)
      (continuousCube (m+1)) := (continuousDensity_integrable (m+1)).const_mul _
  have h1 := jumpDensity_integrable hL
  have h2 := jumpDensity_integrable hB
  have h3 : IntegrableOn
      (fun t => ∑ q, jumpDensity (continuousBand (C q) (gamma q) ((∑ i, |C q i|)*h)) t)
      (continuousCube (m+1)) :=
    integrable_finsetSum _ (fun q _ => jumpDensity_integrable (hQ q))
  simp_rw [envelope_density_identity]
  have hi3 := integral_add ((h0.add h1).add h2) h3
  have hi2 := integral_add (h0.add h1) h2
  have hi1 := integral_add h0 h1
  simp only [Pi.add_apply] at hi3 hi2 hi1
  rw [hi3, hi2, hi1, integral_const_mul, jumpDensity_integral hL, jumpDensity_integral hB,
    integral_finsetSum Finset.univ (fun q _ => jumpDensity_integrable (hQ q))]
  simp_rw [jumpDensity_integral (hQ _)]
  unfold budget
  simp only [add_zero]
  apply add_le_add
  · apply add_le_add
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (continuousCube_integral_bounds (m+1)).2 (by positivity))
        (mul_le_mul_of_nonneg_left (continuousLowerFace_bounds phi _ (by positivity)).2 (by norm_num))
    · exact mul_le_mul_of_nonneg_left
        (by simpa only [Nat.add_sub_cancel] using
          (continuousCapFace_bounds (Fin.last m) phi b _ (by positivity)).2) (by norm_num)
  · apply Finset.sum_le_sum
    intro q _
    obtain ⟨j,hj⟩ := hC q
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Nat.add_sub_cancel] using
        (continuousSlab_bounds j (C q) (gamma q) _ hj (by positivity)).2) (by norm_num)

theorem continuous_sampling_bound {m r : ℕ} (C : Fin r → Fin (m+1) → ℝ)
    (hC : ∀ q, ∃ j, 1 ≤ |C q j|) (k : ℕ) (phi b : ℝ) (gamma : Fin r → ℝ)
    (strict : Fin r → Bool) :
    |integral phi b C gamma strict - gridIntegral (sample k phi b C gamma strict)| ≤
      budget C 4 (gridWidth k) 0 := by
  have hG := G_weighted_integrable phi b C gamma strict
  have hS := gridStep_integrable (sample k phi b C gamma strict)
  have hE := envelope_integrable (gridWidth k) phi b C gamma
  unfold integral gridIntegral
  rw [← integral_sub hG hS]
  apply (abs_integral_le_integral_abs).trans
  apply le_trans _ (continuous_envelope_bound C hC (gridWidth k) phi b (gridWidth_pos k).le gamma)
  apply integral_mono_ae (hG.sub hS).abs hE
  filter_upwards [ae_restrict_mem (continuousCube_measurable (m+1))] with t ht
  dsimp only [Pi.sub_apply]
  rw [← sub_mul, abs_mul, abs_of_nonneg (continuousDensity_nonneg ht)]
  exact mul_le_mul_of_nonneg_right (sampling_pointwise k phi b C gamma strict ht)
    (continuousDensity_nonneg ht)

end SecondFunctionalUnitMasked

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitMaskedUniform

open scoped BigOperators Classical Topology

namespace SecondFunctionalUnitMasked

open Set MeasureTheory Filter Wu2008DoubleSieve SecondFunctionalUnitKernel

noncomputable def widthCost {m r : ℕ} (C : Fin r → Fin (m+1) → ℝ) (a : ℝ) : ℝ :=
  100*(m+1 : ℝ)*a^(m+1) + 200*a^m*(m+2 : ℝ) + 200*a^m*(m+1 : ℝ) +
    ∑ q, 200*a^m*(∑ i, |C q i|)

noncomputable def atomCost (m r : ℕ) (a : ℝ) : ℝ := 10*a^m*(2+r : ℝ)

theorem budget_linear {m r : ℕ} (C : Fin r → Fin (m+1) → ℝ) (a h e : ℝ) :
    budget C a h e = widthCost C a*h + atomCost m r a*e := by
  have hq : (∑ q, 10*(a^m*(20*((∑ i, |C q i|)*h)+e))) =
      (∑ q, 200*a^m*(∑ i, |C q i|))*h + (r : ℝ)*(10*a^m*e) := by
    have hc : (r : ℝ)*(10*a^m*e) = ∑ _q : Fin r, 10*a^m*e := by simp
    rw [Finset.sum_mul, hc]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  unfold budget widthCost atomCost
  rw [hq]
  ring

theorem widthCost_nonneg {m r : ℕ} (C : Fin r → Fin (m+1) → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ widthCost C a := by
  unfold widthCost
  positivity

theorem uniform (m r : ℕ) (C : Fin r → Fin (m+1) → ℝ)
    (hC : ∀ q, ∃ j, 1 ≤ |C q j|) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ (phi b : ℝ)
      (gamma : Fin r → ℝ) (strict : Fin r → Bool),
      |primeSum R phi b C gamma strict - integral phi b C gamma strict| < epsilon := by
  let D := widthCost C 5 + widthCost C 4
  let E := atomCost m r 5
  have hD : 0 ≤ D := add_nonneg (widthCost_nonneg C (by norm_num)) (widthCost_nonneg C (by norm_num))
  obtain ⟨k,hk⟩ := gridWidth_arbitrarily_small (div_pos he (show 0 < 4*(D+1) by positivity))
  have hmesh : D*gridWidth k < epsilon/4 := by
    have hh := (lt_div_iff₀ (show 0 < 4*(D+1) by positivity)).mp hk
    have hw := gridWidth_pos k
    nlinarith
  obtain ⟨Tg,hTg,hgrid⟩ := gridStep_uniform_epsilon (m+1) k 10 (epsilon/2) (by norm_num) (by positivity)
  have hlim : Tendsto (fun R : ℝ => E*primeOrderedDiscrepancy R) atTop (nhds 0) := by
    simpa only [mul_zero] using primeOrderedDiscrepancy_tendsto.const_mul E
  have hall : ∀ᶠ R : ℝ in atTop, ∀ (phi b : ℝ) (gamma : Fin r → ℝ) (strict : Fin r → Bool),
      |primeSum R phi b C gamma strict - integral phi b C gamma strict| < epsilon := by
    filter_upwards [prime_sampling_eventually C hC,
      hlim.eventually (gt_mem_nhds (show (0 : ℝ) < epsilon/4 by positivity)),
      eventually_ge_atTop Tg] with R hp ha hR
    intro phi b gamma strict
    have h1 := hp k phi b gamma strict
    have h2 := hgrid R hR (sample k phi b C gamma strict) (sample_bound k phi b C gamma strict)
    have h3 := continuous_sampling_bound C hC k phi b gamma strict
    rw [budget_linear] at h1 h3
    simp only [mul_zero, add_zero] at h3
    have ht := abs_sub_le (primeSum R phi b C gamma strict)
      (gridPrimeSum R (sample k phi b C gamma strict)) (integral phi b C gamma strict)
    have ht' := abs_sub_le (gridPrimeSum R (sample k phi b C gamma strict))
      (gridIntegral (sample k phi b C gamma strict)) (integral phi b C gamma strict)
    rw [abs_sub_comm (gridIntegral _)] at ht'
    dsimp only [D, E] at hmesh ha
    nlinarith
  obtain ⟨T,hT⟩ := eventually_atTop.mp hall
  refine ⟨max T 2, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _), ?_⟩
  intro R hR
  exact hT R ((le_max_left _ _).trans hR)

end SecondFunctionalUnitMasked

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitMaskedPhysical

open scoped BigOperators Classical

namespace SecondFunctionalUnitMasked

open Set MeasureTheory Wu2008DoubleSieve SecondFunctionalUnitKernel SecondFunctionalUnitPrimeFibre

theorem coordinates_eq {n : ℕ} {R : ℝ} (f : Fin n → primeSlabPrimes R) :
    gridCoordinates R f = coordinate f := rfl

noncomputable def selected {m r : ℕ} (R : ℝ) (C : Fin r → Fin (m+1) → ℝ)
    (gamma : Fin r → ℝ) (strict : Fin r → Bool) : Finset (Fin (m+1) → primeSlabPrimes R) :=
  Finset.univ.filter (fun f => mask C gamma strict (coordinate f))

theorem filter_identity {m r : ℕ} (R phi b : ℝ) (C : Fin r → Fin (m+1) → ℝ)
    (gamma : Fin r → ℝ) (strict : Fin r → Bool) :
    (∑ f ∈ selected R C gamma strict, primeSlabWeight R f *
      SecondFunctionalUnitFiniteKernel.F (phi - ∑ i, coordinate f i)
        (coordinate f (Fin.last m)) b) = primeSum R phi b C gamma strict := by
  unfold selected primeSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  rw [coordinates_eq]
  by_cases hm : mask C gamma strict (coordinate f)
  · simp only [hm, ite_true, G, U]
  · simp only [hm, ite_false, G, mul_zero]

theorem physical_uniform (m r : ℕ) (C : Fin r → Fin (m+1) → ℝ)
    (hC : ∀ q, ∃ j, 1 ≤ |C q j|) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ (phi b : ℝ)
      (gamma : Fin r → ℝ) (strict : Fin r → Bool),
      |Real.log R / R^phi *
        (∑ f ∈ selected R C gamma strict,
          ((physical (prefixProduct f) (R^phi) (f (Fin.last m)).val (R^b)).card : ℝ)) -
        (∫ t in continuousCube (m+1), G phi b C gamma strict t * continuousDensity t)| < epsilon := by
  obtain ⟨Tp,hTp,hp⟩ := SecondFunctionalUnitFiniteKernel.physical_uniform m (epsilon/2) (by positivity)
  obtain ⟨Tq,_,hq⟩ := uniform m r C hC (epsilon/2) (by positivity)
  refine ⟨max Tp Tq, hTp.trans_le (le_max_left _ _), ?_⟩
  intro R hR phi b gamma strict
  have hp' := (hp R ((le_max_left _ _).trans hR) (selected R C gamma strict) phi b).2
  rw [filter_identity] at hp'
  have hq' := hq R ((le_max_right _ _).trans hR) phi b gamma strict
  have ht := abs_sub_le
    (Real.log R / R^phi * (∑ f ∈ selected R C gamma strict,
      ((physical (prefixProduct f) (R^phi) (f (Fin.last m)).val (R^b)).card : ℝ)))
    (primeSum R phi b C gamma strict) (integral phi b C gamma strict)
  change |_ - integral phi b C gamma strict| < epsilon
  linarith

end SecondFunctionalUnitMasked

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighIdentification

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnit

open Set MeasureTheory SecondFunctionalUnitKernel

theorem section20_ae {a2 a3 b : ℝ} (ha : 1/10 ≤ a2) (hb : b ≤ 1/2) (phi : ℝ) :
    section20 a2 a3 b phi =ᵐ[volume] (continuousCube 4).indicator
      (fun t => G phi b C20 (gamma20 a2 a3 b) flags20 t * continuousDensity t) :=
  closed_section_ae phi b C20 (gamma20 a2 a3 b) flags20 normalized20
    (fun t => D20 a2 a3 b (append phi t)) (D20_closed_dictionary a2 a3 b phi)
    (fun _ ht => D20_cube ha hb ht)

theorem section21_ae {a3 b : ℝ} (ha : 1/10 ≤ a3) (hb : b ≤ 1/2) (phi : ℝ) :
    section21 a3 b phi =ᵐ[volume] (continuousCube 5).indicator
      (fun t => G phi b C21 (gamma21 a3 b) flags21 t * continuousDensity t) :=
  closed_section_ae phi b C21 (gamma21 a3 b) flags21 normalized21
    (fun t => D21 a3 b (append phi t)) (D21_closed_dictionary a3 b phi)
    (fun _ ht => D21_cube ha hb ht)

theorem section20_integrable {a2 a3 b : ℝ} (ha : 1/10 ≤ a2) (hb : b ≤ 1/2) (phi : ℝ) :
    Integrable (section20 a2 a3 b phi) :=
  closed_section_integrable phi b C20 (gamma20 a2 a3 b) flags20 normalized20
    (fun t => D20 a2 a3 b (append phi t)) (D20_closed_dictionary a2 a3 b phi)
    (fun _ ht => D20_cube ha hb ht)

theorem section21_integrable {a3 b : ℝ} (ha : 1/10 ≤ a3) (hb : b ≤ 1/2) (phi : ℝ) :
    Integrable (section21 a3 b phi) :=
  closed_section_integrable phi b C21 (gamma21 a3 b) flags21 normalized21
    (fun t => D21 a3 b (append phi t)) (D21_closed_dictionary a3 b phi)
    (fun _ ht => D21_cube ha hb ht)

theorem J20_identification {a2 a3 b : ℝ} (ha : 1/10 ≤ a2) (hb : b ≤ 1/2) (phi : ℝ) :
    J20 a2 a3 b phi = ∫ t in continuousCube 4,
      G phi b C20 (gamma20 a2 a3 b) flags20 t * continuousDensity t := by
  unfold J20
  rw [integral_congr_ae (section20_ae ha hb phi), integral_indicator (continuousCube_measurable 4)]

theorem J21_identification {a3 b : ℝ} (ha : 1/10 ≤ a3) (hb : b ≤ 1/2) (phi : ℝ) :
    J21 a3 b phi = ∫ t in continuousCube 5,
      G phi b C21 (gamma21 a3 b) flags21 t * continuousDensity t := by
  unfold J21
  rw [integral_congr_ae (section21_ae ha hb phi), integral_indicator (continuousCube_measurable 5)]

end Wu2008DoubleSieve.HighUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitLimit

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnit

open SecondFunctionalUnitPrimeFibre

theorem physical20_uniform (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ (a2 a3 b phi : ℝ),
      1/10 ≤ a2 → b ≤ 1/2 →
      |Real.log R / R^phi *
        (∑ f ∈ primePrefix20 R a2 a3 b,
          ((physical (prefixProduct f) (R^phi) (f (Fin.last 3)).val (R^b)).card : ℝ)) -
        J20 a2 a3 b phi| < epsilon := by
  obtain ⟨T,hT,h⟩ := SecondFunctionalUnitMasked.physical_uniform 3 6 C20 normalized20 epsilon he
  refine ⟨T,hT,?_⟩
  intro R hR a2 a3 b phi ha hb
  have h' := h R hR phi b (gamma20 a2 a3 b) flags20
  simpa only [SecondFunctionalUnitMasked.selected,
    ← primePrefix20_exact (hT.trans_le hR) a2 a3 b,
    ← J20_identification ha hb phi] using h'

theorem physical21_uniform (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ (a3 b phi : ℝ),
      1/10 ≤ a3 → b ≤ 1/2 →
      |Real.log R / R^phi *
        (∑ f ∈ primePrefix21 R a3 b,
          ((physical (prefixProduct f) (R^phi) (f (Fin.last 4)).val (R^b)).card : ℝ)) -
        J21 a3 b phi| < epsilon := by
  obtain ⟨T,hT,h⟩ := SecondFunctionalUnitMasked.physical_uniform 4 6 C21 normalized21 epsilon he
  refine ⟨T,hT,?_⟩
  intro R hR a3 b phi ha hb
  have h' := h R hR phi b (gamma21 a3 b) flags21
  simpa only [SecondFunctionalUnitMasked.selected,
    ← primePrefix21_exact (hT.trans_le hR) a3 b,
    ← J21_identification ha hb phi] using h'

theorem physical_pair_uniform (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ (a2 a3 b phi : ℝ),
      1/10 ≤ a2 → 1/10 ≤ a3 → b ≤ 1/2 →
      (|Real.log R / R^phi *
        (∑ f ∈ primePrefix20 R a2 a3 b,
          ((physical (prefixProduct f) (R^phi) (f (Fin.last 3)).val (R^b)).card : ℝ)) -
        J20 a2 a3 b phi| < epsilon) ∧
      (|Real.log R / R^phi *
        (∑ f ∈ primePrefix21 R a3 b,
          ((physical (prefixProduct f) (R^phi) (f (Fin.last 4)).val (R^b)).card : ℝ)) -
        J21 a3 b phi| < epsilon) := by
  obtain ⟨T20,h20,p20⟩ := physical20_uniform epsilon he
  obtain ⟨T21,_,p21⟩ := physical21_uniform epsilon he
  refine ⟨max T20 T21, h20.trans_le (le_max_left _ _), ?_⟩
  intro R hR a2 a3 b phi ha2 ha3 hb
  exact ⟨p20 R ((le_max_left _ _).trans hR) a2 a3 b phi ha2 hb,
    p21 R ((le_max_right _ _).trans hR) a3 b phi ha3 hb⟩

end Wu2008DoubleSieve.HighUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleOrderedSource

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

namespace LowerTripleOrderedSource

theorem colour_one {b c e : ℝ} (hbc : b ≤ c) (p : ℕ) :
    secondFunctionalMotherColour b c e p = 1 ↔ b ≤ (p : ℝ) ∧ (p : ℝ) < c := by
  have h0 := secondFunctionalMother_colour_zero b c e p
  have h1 := secondFunctionalMother_colour_low hbc e p
  constructor
  · intro h
    exact ⟨not_lt.mp (fun hn => by have := h0.mpr hn; omega), h1.mp (by omega)⟩
  · rintro ⟨hb, hc⟩
    have := h1.mpr hc
    have hn : secondFunctionalMotherColour b c e p ≠ 0 := fun h => (not_lt.mpr hb) (h0.mp h)
    omega

theorem colour_le_three (b c e : ℝ) (p : ℕ) :
    secondFunctionalMotherColour b c e p ≤ 3 := by
  unfold secondFunctionalMotherColour
  split_ifs <;> omega

theorem colour_three {b c e : ℝ} (hbc : b ≤ c) (hce : c ≤ e) (p : ℕ) :
    secondFunctionalMotherColour b c e p = 3 ↔ e ≤ (p : ℝ) := by
  rw [← not_lt, ← secondFunctionalMother_colour_mid hbc hce p]
  have := colour_le_three b c e p
  omega

theorem colour_high {b c e : ℝ} (hbc : b ≤ c) (p : ℕ) :
    2 ≤ secondFunctionalMotherColour b c e p ↔ c ≤ (p : ℝ) := by
  have h := not_congr (secondFunctionalMother_colour_low hbc e p)
  simpa only [not_le, Nat.lt_iff_add_one_le, not_lt] using h

theorem partition10 (x y z : ℕ) (_hyz : y ≤ z) (_hz : z ≤ 3) (v : ℝ) :
    (if [x,y,z] = [1,1,2] then v else 0) +
    (if [x,y,z] = [1,1,3] then v else 0) = if x = 1 ∧ y = 1 ∧ 2 ≤ z then v else 0 := by
  simp only [List.cons.injEq, and_true]
  split_ifs <;> first | omega | ring

theorem partition11 (x y z : ℕ) (_hyz : y ≤ z) (_hz : z ≤ 3) (v : ℝ) :
    (if [x,y,z] = [1,2,2] then v else 0) = if x = 1 ∧ y = 2 ∧ z = 2 then v else 0 := by
  simp only [List.cons.injEq, and_true]

theorem partition12 (x y z : ℕ) (_hyz : y ≤ z) (_hz : z ≤ 3) (v : ℝ) :
    (if [x,y,z] = [0,0,3] then v else 0) = if x = 0 ∧ y = 0 ∧ z = 3 then v else 0 := by
  simp only [List.cons.injEq, and_true]

theorem partition13 (x y z : ℕ) (_hyz : y ≤ z) (_hz : z ≤ 3) (v : ℝ) :
    (if [x,y,z] = [0,1,2] then v else 0) +
    (if [x,y,z] = [0,1,3] then v else 0) = if x = 0 ∧ y = 1 ∧ 2 ≤ z then v else 0 := by
  simp only [List.cons.injEq, and_true]
  split_ifs <;> first | omega | ring

theorem partition14 (x y z : ℕ) (_hyz : y ≤ z) (_hz : z ≤ 3) (v : ℝ) :
    (if [x,y,z] = [0,2,2] then v else 0) +
    (if [x,y,z] = [0,2,3] then v else 0) +
    (if [x,y,z] = [0,3,3] then v else 0) = if x = 0 ∧ 2 ≤ y ∧ 2 ≤ z then v else 0 := by
  simp only [List.cons.injEq, and_true]
  split_ifs <;> first | omega | ring

theorem partition15 (x y z : ℕ) (_hyz : y ≤ z) (_hz : z ≤ 3) (v : ℝ) :
    (if [x,y,z] = [1,2,3] then v else 0) = if x = 1 ∧ y = 2 ∧ z = 3 then v else 0 := by
  simp only [List.cons.injEq, and_true]

end LowerTripleOrderedSource

theorem secondFunctionalMother_gamma10_ordered_source (N d M : ℕ) {a b c e f : ℝ}
    (_hab : a ≤ b) (hbc : b ≤ c) (_hce : c ≤ e) (_hef : e ≤ f) :
    secondFunctionalMotherGamma N d M a b c e f 10 =
      ∑ t ∈ (orderedTriples (primeWindow M a f)).filter (fun t =>
          b ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < c ∧
          b ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < c ∧
          c ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < f),
        (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  simp only [secondFunctionalMotherGamma, secondFunctionalMotherGammaWords,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    secondFunctionalMotherPrefixTerm, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp only [Gamma9OrderedSource.sum_tuples_three, ← sum_add_distrib]
  rw [sum_filter]
  apply sum_congr rfl
  intro t ht
  obtain ⟨⟨hp,hq,hr⟩, hpq,hqr⟩ := (show
    (t.1 ∈ primeWindow M a f ∧ t.2.1 ∈ primeWindow M a f ∧
      t.2.2 ∈ primeWindow M a f) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 from by
        simpa only [orderedTriples, mem_filter, mem_product] using ht)
  obtain ⟨_,_,hpa,hpf⟩ := mem_primeWindow.mp hp
  obtain ⟨_,_,hqa,hqf⟩ := mem_primeWindow.mp hq
  obtain ⟨_,_,hra,hrf⟩ := mem_primeWindow.mp hr
  simp only [List.map_cons, List.map_nil, Gamma9OrderedSource.prefix_three]
  rw [LowerTripleOrderedSource.partition10 _ _ _
    (secondFunctionalMother_colour_monotone b c e hqr.le)
    (LowerTripleOrderedSource.colour_le_three b c e t.2.2)]
  simp only [LowerTripleOrderedSource.colour_one hbc,
    LowerTripleOrderedSource.colour_high hbc,
    hrf,
    and_true,
    and_assoc]

theorem secondFunctionalMother_gamma11_ordered_source (N d M : ℕ) {a b c e f : ℝ}
    (_hab : a ≤ b) (hbc : b ≤ c) (_hce : c ≤ e) (_hef : e ≤ f) :
    secondFunctionalMotherGamma N d M a b c e f 11 =
      ∑ t ∈ (orderedTriples (primeWindow M a f)).filter (fun t =>
          b ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < c ∧
          c ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < e ∧
          c ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < e),
        (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  simp only [secondFunctionalMotherGamma, secondFunctionalMotherGammaWords,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    secondFunctionalMotherPrefixTerm, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp only [Gamma9OrderedSource.sum_tuples_three]
  rw [sum_filter]
  apply sum_congr rfl
  intro t ht
  obtain ⟨⟨hp,hq,hr⟩, hpq,hqr⟩ := (show
    (t.1 ∈ primeWindow M a f ∧ t.2.1 ∈ primeWindow M a f ∧
      t.2.2 ∈ primeWindow M a f) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 from by
        simpa only [orderedTriples, mem_filter, mem_product] using ht)
  obtain ⟨_,_,hpa,hpf⟩ := mem_primeWindow.mp hp
  obtain ⟨_,_,hqa,hqf⟩ := mem_primeWindow.mp hq
  obtain ⟨_,_,hra,hrf⟩ := mem_primeWindow.mp hr
  simp only [List.map_cons, List.map_nil, Gamma9OrderedSource.prefix_three]
  rw [LowerTripleOrderedSource.partition11 _ _ _
    (secondFunctionalMother_colour_monotone b c e hqr.le)
    (LowerTripleOrderedSource.colour_le_three b c e t.2.2)]
  simp only [LowerTripleOrderedSource.colour_one hbc,
    secondFunctionalMother_colour_two hbc,
    and_assoc]

theorem secondFunctionalMother_gamma12_ordered_source (N d M : ℕ) {a b c e f : ℝ}
    (_hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (_hef : e ≤ f) :
    secondFunctionalMotherGamma N d M a b c e f 12 =
      ∑ t ∈ (orderedTriples (primeWindow M a f)).filter (fun t =>
          a ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < b ∧
          a ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < b ∧
          e ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < f),
        (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  simp only [secondFunctionalMotherGamma, secondFunctionalMotherGammaWords,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    secondFunctionalMotherPrefixTerm, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp only [Gamma9OrderedSource.sum_tuples_three]
  rw [sum_filter]
  apply sum_congr rfl
  intro t ht
  obtain ⟨⟨hp,hq,hr⟩, hpq,hqr⟩ := (show
    (t.1 ∈ primeWindow M a f ∧ t.2.1 ∈ primeWindow M a f ∧
      t.2.2 ∈ primeWindow M a f) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 from by
        simpa only [orderedTriples, mem_filter, mem_product] using ht)
  obtain ⟨_,_,hpa,hpf⟩ := mem_primeWindow.mp hp
  obtain ⟨_,_,hqa,hqf⟩ := mem_primeWindow.mp hq
  obtain ⟨_,_,hra,hrf⟩ := mem_primeWindow.mp hr
  simp only [List.map_cons, List.map_nil, Gamma9OrderedSource.prefix_three]
  rw [LowerTripleOrderedSource.partition12 _ _ _
    (secondFunctionalMother_colour_monotone b c e hqr.le)
    (LowerTripleOrderedSource.colour_le_three b c e t.2.2)]
  simp only [secondFunctionalMother_colour_zero,
    LowerTripleOrderedSource.colour_three hbc hce,
    hpa,
    hqa,
    hrf,
    true_and,
    and_true]

theorem secondFunctionalMother_gamma13_ordered_source (N d M : ℕ) {a b c e f : ℝ}
    (_hab : a ≤ b) (hbc : b ≤ c) (_hce : c ≤ e) (_hef : e ≤ f) :
    secondFunctionalMotherGamma N d M a b c e f 13 =
      ∑ t ∈ (orderedTriples (primeWindow M a f)).filter (fun t =>
          a ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < b ∧
          b ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < c ∧
          c ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < f),
        (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  simp only [secondFunctionalMotherGamma, secondFunctionalMotherGammaWords,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    secondFunctionalMotherPrefixTerm, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp only [Gamma9OrderedSource.sum_tuples_three, ← sum_add_distrib]
  rw [sum_filter]
  apply sum_congr rfl
  intro t ht
  obtain ⟨⟨hp,hq,hr⟩, hpq,hqr⟩ := (show
    (t.1 ∈ primeWindow M a f ∧ t.2.1 ∈ primeWindow M a f ∧
      t.2.2 ∈ primeWindow M a f) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 from by
        simpa only [orderedTriples, mem_filter, mem_product] using ht)
  obtain ⟨_,_,hpa,hpf⟩ := mem_primeWindow.mp hp
  obtain ⟨_,_,hqa,hqf⟩ := mem_primeWindow.mp hq
  obtain ⟨_,_,hra,hrf⟩ := mem_primeWindow.mp hr
  simp only [List.map_cons, List.map_nil, Gamma9OrderedSource.prefix_three]
  rw [LowerTripleOrderedSource.partition13 _ _ _
    (secondFunctionalMother_colour_monotone b c e hqr.le)
    (LowerTripleOrderedSource.colour_le_three b c e t.2.2)]
  simp only [secondFunctionalMother_colour_zero,
    LowerTripleOrderedSource.colour_one hbc,
    LowerTripleOrderedSource.colour_high hbc,
    hpa,
    hrf,
    true_and,
    and_true,
    and_assoc]

theorem secondFunctionalMother_gamma14_ordered_source (N d M : ℕ) {a b c e f : ℝ}
    (_hab : a ≤ b) (hbc : b ≤ c) (_hce : c ≤ e) (_hef : e ≤ f) :
    secondFunctionalMotherGamma N d M a b c e f 14 =
      ∑ t ∈ (orderedTriples (primeWindow M a f)).filter (fun t =>
          a ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < b ∧
          c ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < f ∧
          c ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < f),
        (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  simp only [secondFunctionalMotherGamma, secondFunctionalMotherGammaWords,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    secondFunctionalMotherPrefixTerm, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp only [Gamma9OrderedSource.sum_tuples_three, ← sum_add_distrib]
  rw [sum_filter]
  apply sum_congr rfl
  intro t ht
  obtain ⟨⟨hp,hq,hr⟩, hpq,hqr⟩ := (show
    (t.1 ∈ primeWindow M a f ∧ t.2.1 ∈ primeWindow M a f ∧
      t.2.2 ∈ primeWindow M a f) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 from by
        simpa only [orderedTriples, mem_filter, mem_product] using ht)
  obtain ⟨_,_,hpa,hpf⟩ := mem_primeWindow.mp hp
  obtain ⟨_,_,hqa,hqf⟩ := mem_primeWindow.mp hq
  obtain ⟨_,_,hra,hrf⟩ := mem_primeWindow.mp hr
  simp only [List.map_cons, List.map_nil, Gamma9OrderedSource.prefix_three]
  rw [← add_assoc, LowerTripleOrderedSource.partition14 _ _ _
    (secondFunctionalMother_colour_monotone b c e hqr.le)
    (LowerTripleOrderedSource.colour_le_three b c e t.2.2)]
  simp only [secondFunctionalMother_colour_zero,
    LowerTripleOrderedSource.colour_high hbc,
    hpa,
    hqf,
    hrf,
    true_and,
    and_true]

theorem secondFunctionalMother_gamma15_ordered_source (N d M : ℕ) {a b c e f : ℝ}
    (_hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (_hef : e ≤ f) :
    secondFunctionalMotherGamma N d M a b c e f 15 =
      ∑ t ∈ (orderedTriples (primeWindow M a f)).filter (fun t =>
          b ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < c ∧
          c ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < e ∧
          e ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < f),
        (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  simp only [secondFunctionalMotherGamma, secondFunctionalMotherGammaWords,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    secondFunctionalMotherPrefixTerm, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp only [Gamma9OrderedSource.sum_tuples_three]
  rw [sum_filter]
  apply sum_congr rfl
  intro t ht
  obtain ⟨⟨hp,hq,hr⟩, hpq,hqr⟩ := (show
    (t.1 ∈ primeWindow M a f ∧ t.2.1 ∈ primeWindow M a f ∧
      t.2.2 ∈ primeWindow M a f) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 from by
        simpa only [orderedTriples, mem_filter, mem_product] using ht)
  obtain ⟨_,_,hpa,hpf⟩ := mem_primeWindow.mp hp
  obtain ⟨_,_,hqa,hqf⟩ := mem_primeWindow.mp hq
  obtain ⟨_,_,hra,hrf⟩ := mem_primeWindow.mp hr
  simp only [List.map_cons, List.map_nil, Gamma9OrderedSource.prefix_three]
  rw [LowerTripleOrderedSource.partition15 _ _ _
    (secondFunctionalMother_colour_monotone b c e hqr.le)
    (LowerTripleOrderedSource.colour_le_three b c e t.2.2)]
  simp only [LowerTripleOrderedSource.colour_one hbc,
    secondFunctionalMother_colour_two hbc,
    LowerTripleOrderedSource.colour_three hbc hce,
    hrf,
    and_true,
    and_assoc]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleWeightedSource

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem secondFunctionalMother_gamma10_weighted_ordered_source
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) :
    secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 10 =
      ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
          ∑ t ∈ (orderedTriples (primeWindow N (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.s))).filter (fun t =>
              (wuLocalCutoff N δ d p.kappa1) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < (wuLocalCutoff N δ d p.kappa2) ∧
              (wuLocalCutoff N δ d p.kappa1) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < (wuLocalCutoff N δ d p.kappa2) ∧
              (wuLocalCutoff N δ d p.kappa2) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < (wuLocalCutoff N δ d p.s)),
            (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  unfold secondFunctionalMotherGammaSum
  apply sum_congr rfl
  intro d hd
  obtain ⟨_, _, hab, hbc, hce, hef⟩ :=
    secondFunctionalMother_source_cutoffs p hp hN hδ hδhi hb hd
  rw [secondFunctionalMother_gamma10_ordered_source N d N hab hbc hce hef]

theorem secondFunctionalMother_gamma11_weighted_ordered_source
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) :
    secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 11 =
      ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
          ∑ t ∈ (orderedTriples (primeWindow N (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.s))).filter (fun t =>
              (wuLocalCutoff N δ d p.kappa1) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < (wuLocalCutoff N δ d p.kappa2) ∧
              (wuLocalCutoff N δ d p.kappa2) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < (wuLocalCutoff N δ d p.kappa3) ∧
              (wuLocalCutoff N δ d p.kappa2) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < (wuLocalCutoff N δ d p.kappa3)),
            (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  unfold secondFunctionalMotherGammaSum
  apply sum_congr rfl
  intro d hd
  obtain ⟨_, _, hab, hbc, hce, hef⟩ :=
    secondFunctionalMother_source_cutoffs p hp hN hδ hδhi hb hd
  rw [secondFunctionalMother_gamma11_ordered_source N d N hab hbc hce hef]

theorem secondFunctionalMother_gamma12_weighted_ordered_source
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) :
    secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 12 =
      ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
          ∑ t ∈ (orderedTriples (primeWindow N (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.s))).filter (fun t =>
              (wuLocalCutoff N δ d p.S) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < (wuLocalCutoff N δ d p.kappa1) ∧
              (wuLocalCutoff N δ d p.S) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < (wuLocalCutoff N δ d p.kappa1) ∧
              (wuLocalCutoff N δ d p.kappa3) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < (wuLocalCutoff N δ d p.s)),
            (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  unfold secondFunctionalMotherGammaSum
  apply sum_congr rfl
  intro d hd
  obtain ⟨_, _, hab, hbc, hce, hef⟩ :=
    secondFunctionalMother_source_cutoffs p hp hN hδ hδhi hb hd
  rw [secondFunctionalMother_gamma12_ordered_source N d N hab hbc hce hef]

theorem secondFunctionalMother_gamma13_weighted_ordered_source
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) :
    secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 13 =
      ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
          ∑ t ∈ (orderedTriples (primeWindow N (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.s))).filter (fun t =>
              (wuLocalCutoff N δ d p.S) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < (wuLocalCutoff N δ d p.kappa1) ∧
              (wuLocalCutoff N δ d p.kappa1) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < (wuLocalCutoff N δ d p.kappa2) ∧
              (wuLocalCutoff N δ d p.kappa2) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < (wuLocalCutoff N δ d p.s)),
            (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  unfold secondFunctionalMotherGammaSum
  apply sum_congr rfl
  intro d hd
  obtain ⟨_, _, hab, hbc, hce, hef⟩ :=
    secondFunctionalMother_source_cutoffs p hp hN hδ hδhi hb hd
  rw [secondFunctionalMother_gamma13_ordered_source N d N hab hbc hce hef]

theorem secondFunctionalMother_gamma14_weighted_ordered_source
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) :
    secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 14 =
      ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
          ∑ t ∈ (orderedTriples (primeWindow N (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.s))).filter (fun t =>
              (wuLocalCutoff N δ d p.S) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < (wuLocalCutoff N δ d p.kappa1) ∧
              (wuLocalCutoff N δ d p.kappa2) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < (wuLocalCutoff N δ d p.s) ∧
              (wuLocalCutoff N δ d p.kappa2) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < (wuLocalCutoff N δ d p.s)),
            (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  unfold secondFunctionalMotherGammaSum
  apply sum_congr rfl
  intro d hd
  obtain ⟨_, _, hab, hbc, hce, hef⟩ :=
    secondFunctionalMother_source_cutoffs p hp hN hδ hδhi hb hd
  rw [secondFunctionalMother_gamma14_ordered_source N d N hab hbc hce hef]

theorem secondFunctionalMother_gamma15_weighted_ordered_source
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) :
    secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 15 =
      ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
          ∑ t ∈ (orderedTriples (primeWindow N (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.s))).filter (fun t =>
              (wuLocalCutoff N δ d p.kappa1) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < (wuLocalCutoff N δ d p.kappa2) ∧
              (wuLocalCutoff N δ d p.kappa2) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < (wuLocalCutoff N δ d p.kappa3) ∧
              (wuLocalCutoff N δ d p.kappa3) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < (wuLocalCutoff N δ d p.s)),
            (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  unfold secondFunctionalMotherGammaSum
  apply sum_congr rfl
  intro d hd
  obtain ⟨_, _, hab, hbc, hce, hef⟩ :=
    secondFunctionalMother_source_cutoffs p hp hN hδ hδhi hb hd
  rw [secondFunctionalMother_gamma15_ordered_source N d N hab hbc hce hef]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitGraphSymmetry

open scoped BigOperators Classical

open MeasureTheory

namespace Wu2008DoubleSieve.HighUnit

theorem append_sum {n : ℕ} (phi : ℝ) (t : Fin n → ℝ) :
    ∑ i, append phi t i = phi := by
  simp [append, Fin.sum_univ_castSucc]

theorem append_init {n : ℕ} (phi : ℝ) (x : Fin (n+1) → ℝ)
    (hx : ∑ i, x i = phi) : append phi (fun i => x i.castSucc) = x := by
  have hs := Fin.sum_univ_castSucc x
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [append, Fin.snoc_last]
    linarith
  · simp [append]

noncomputable def graphPerm {n : ℕ} (phi : ℝ) (p : Equiv.Perm (Fin (n+1)))
    (t : Fin n → ℝ) : Fin n → ℝ := fun i => append phi t (p i.castSucc)

theorem append_graphPerm {n : ℕ} (phi : ℝ) (p : Equiv.Perm (Fin (n+1)))
    (t : Fin n → ℝ) : append phi (graphPerm phi p t) = fun i => append phi t (p i) := by
  apply append_init phi (fun i => append phi t (p i))
  rw [Equiv.sum_comp p]
  exact append_sum phi t

theorem graphPerm_mul {n : ℕ} (phi : ℝ) (p q : Equiv.Perm (Fin (n+1)))
    (t : Fin n → ℝ) : graphPerm phi (p * q) t = graphPerm phi q (graphPerm phi p t) := by
  ext i
  exact (congrFun (append_graphPerm phi p t) (q i.castSucc)).symm

theorem graphPerm_one {n : ℕ} (phi : ℝ) (t : Fin n → ℝ) :
    graphPerm phi 1 t = t := by
  ext i
  simp [graphPerm, append]

noncomputable def graphLinear {n : ℕ} (p : Equiv.Perm (Fin (n+1))) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := graphPerm 0 p
  map_add' x y := by
    funext i
    change graphPerm 0 p (x+y) i = graphPerm 0 p x i + graphPerm 0 p y i
    unfold graphPerm append
    generalize p i.castSucc = j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [Finset.sum_add_distrib]; ring
    · simp
  map_smul' c x := by
    funext i
    change graphPerm 0 p (c • x) i = c * graphPerm 0 p x i
    unfold graphPerm append
    generalize p i.castSucc = j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [Finset.mul_sum]
    · simp

theorem graphLinear_one {n : ℕ} : graphLinear (1 : Equiv.Perm (Fin (n+1))) = 1 := by
  apply LinearMap.ext
  intro t
  exact graphPerm_one 0 t

theorem graphLinear_mul {n : ℕ} (p q : Equiv.Perm (Fin (n+1))) :
    graphLinear (p*q) = graphLinear q * graphLinear p := by
  apply LinearMap.ext
  intro t
  exact graphPerm_mul 0 p q t

theorem graphLinear_pow {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (k : ℕ) :
    graphLinear (p^k) = graphLinear p ^ k := by
  induction k with
  | zero => simp [graphLinear_one]
  | succ k ih => rw [pow_succ', graphLinear_mul, ih, pow_succ]

theorem graphLinear_abs_det {n : ℕ} (p : Equiv.Perm (Fin (n+1))) :
    |LinearMap.det (graphLinear p)| = 1 := by
  have hp : graphLinear p ^ Fintype.card (Equiv.Perm (Fin (n+1))) = 1 := by
    rw [← graphLinear_pow, pow_card_eq_one, graphLinear_one]
  have hd := congrArg LinearMap.det hp
  rw [map_pow, map_one] at hd
  apply (abs_pow_eq_one _ (ne_of_gt (Fintype.card_pos (α := Equiv.Perm (Fin (n+1)))))).mp
  rw [hd, abs_one]

theorem graphLinear_measurePreserving {n : ℕ} (p : Equiv.Perm (Fin (n+1))) :
    MeasurePreserving (graphLinear p) volume volume := by
  have hd := graphLinear_abs_det p
  refine ⟨(graphLinear p).continuous_on_pi.measurable, ?_⟩
  have hn : LinearMap.det (graphLinear p) ≠ 0 := by
    intro h
    rw [h, abs_zero] at hd
    exact zero_ne_one hd
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hn, abs_inv, hd]
  simp

theorem graphPerm_affine {n : ℕ} (phi : ℝ) (p : Equiv.Perm (Fin (n+1)))
    (t : Fin n → ℝ) : graphPerm phi p t = graphLinear p t + graphPerm phi p 0 := by
  funext i
  change append phi t (p i.castSucc) =
    append 0 t (p i.castSucc) + append phi 0 (p i.castSucc)
  unfold append
  generalize p i.castSucc = j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp; ring
  · simp

theorem graphPerm_measurePreserving {n : ℕ} (phi : ℝ) (p : Equiv.Perm (Fin (n+1))) :
    MeasurePreserving (graphPerm phi p) volume volume := by
  have h := (measurePreserving_add_right volume (graphPerm phi p 0)).comp
    (graphLinear_measurePreserving p)
  convert h using 1
  funext t
  exact graphPerm_affine phi p t

theorem graphPerm_continuous {n : ℕ} (phi : ℝ) (p : Equiv.Perm (Fin (n+1))) :
    Continuous (graphPerm phi p) := by
  have he : graphPerm phi p = fun t => graphLinear p t + graphPerm phi p 0 := by
    funext t
    exact graphPerm_affine phi p t
  rw [he]
  exact (graphLinear p).continuous_on_pi.add continuous_const

noncomputable def graphHomeomorph {n : ℕ} (phi : ℝ) (p : Equiv.Perm (Fin (n+1))) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun := graphPerm phi p
  invFun := graphPerm phi p⁻¹
  left_inv t := by rw [← graphPerm_mul, mul_inv_cancel, graphPerm_one]
  right_inv t := by rw [← graphPerm_mul, inv_mul_cancel, graphPerm_one]
  continuous_toFun := graphPerm_continuous phi p
  continuous_invFun := graphPerm_continuous phi p⁻¹

theorem integral_graphPerm {n : ℕ} (phi : ℝ) (p : Equiv.Perm (Fin (n+1)))
    (f : (Fin n → ℝ) → ℝ) :
    (∫ t, f (graphPerm phi p t)) = ∫ t, f t := by
  exact (graphPerm_measurePreserving phi p).integral_comp
    (graphHomeomorph phi p).toMeasurableEquiv.measurableEmbedding f

theorem graphPerm_reciprocal {n : ℕ} (phi : ℝ) (p : Equiv.Perm (Fin (n+1)))
    (t : Fin n → ℝ) :
    1 / (∏ i, append phi (graphPerm phi p t) i) = 1 / (∏ i, append phi t i) := by
  rw [append_graphPerm, Equiv.prod_comp p]

def graphBox {n : ℕ} (A B : Fin (n+1) → ℝ) (phi : ℝ) (t : Fin n → ℝ) : Prop :=
  ∀ i, A i ≤ append phi t i ∧ append phi t i ≤ B i

noncomputable def graphWeight {n : ℕ} (A B : Fin (n+1) → ℝ) (phi : ℝ)
    (t : Fin n → ℝ) : ℝ :=
  if graphBox A B phi t then 1 / (∏ i, append phi t i) else 0

theorem graphBox_perm {n : ℕ} (A B : Fin (n+1) → ℝ) (phi : ℝ)
    (p : Equiv.Perm (Fin (n+1))) (hA : ∀ i, A (p i) = A i) (hB : ∀ i, B (p i) = B i)
    (t : Fin n → ℝ) : graphBox A B phi (graphPerm phi p t) ↔ graphBox A B phi t := by
  unfold graphBox
  rw [append_graphPerm]
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := p.surjective i
    simpa only [hA, hB] using h j
  · intro h i
    simpa only [hA, hB] using h (p i)

theorem graphWeight_perm {n : ℕ} (A B : Fin (n+1) → ℝ) (phi : ℝ)
    (p : Equiv.Perm (Fin (n+1))) (hA : ∀ i, A (p i) = A i) (hB : ∀ i, B (p i) = B i)
    (t : Fin n → ℝ) : graphWeight A B phi (graphPerm phi p t) = graphWeight A B phi t := by
  unfold graphWeight
  rw [graphBox_perm A B phi p hA hB, graphPerm_reciprocal]

theorem graphWeight21_perm (a b phi : ℝ) (p : Equiv.Perm (Fin 6)) (t : Fin 5 → ℝ) :
    graphWeight (fun _ => a) (fun _ => b) phi (graphPerm phi p t) =
      graphWeight (fun _ => a) (fun _ => b) phi t :=
  graphWeight_perm _ _ phi p (fun _ => rfl) (fun _ => rfl) t

def fixLow {r : ℕ} (p : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r+1)) where
  toFun := Fin.cases 0 (fun j => (p j).succ)
  invFun := Fin.cases 0 (fun j => (p⁻¹ j).succ)
  left_inv i := by refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv i := by refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] theorem fixLow_succ {r : ℕ} (p : Equiv.Perm (Fin r)) (j : Fin r) :
    fixLow p j.succ = (p j).succ := rfl

theorem graphWeight20_perm (a2 a b phi : ℝ) (p : Equiv.Perm (Fin 4)) (t : Fin 4 → ℝ) :
    graphWeight (Fin.cons a2 (fun _ => a)) (Fin.cons a (fun _ => b)) phi
      (graphPerm phi (fixLow p) t) =
    graphWeight (Fin.cons a2 (fun _ => a)) (Fin.cons a (fun _ => b)) phi t := by
  apply graphWeight_perm
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> rfl
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> rfl

end Wu2008DoubleSieve.HighUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherPairData

namespace Wu2008DoubleSieve.MotherPair

open Finset Real

open scoped Classical Interval

inductive Term where
  | gammaFive | gammaSix | gammaSeven | gammaEight
  deriving DecidableEq

instance termFintype : Fintype Term where
  elems := {.gammaFive, .gammaSix, .gammaSeven, .gammaEight}
  complete := by intro j; cases j <;> simp

def Term.index : Term → ℕ
  | .gammaFive => 5 | .gammaSix => 6 | .gammaSeven => 7 | .gammaEight => 8

structure AnalyticParameters (p : SecondFunctionalParameters) : Prop where
  mother : p.MotherAdmissible
  two_lt_s : 2 < p.s
  s_le_three : p.s ≤ 3
  three_le_S : 3 ≤ p.S
  S_le_five : p.S ≤ 5

structure FullHParameters (p : SecondFunctionalParameters) : Prop
    extends AnalyticParameters p where
  insertion_gap : 2/p.kappa1 + 1/p.kappa3 < 1

structure CapAdmissible (S U : ℝ) : Prop where
  three_le_S : 3 ≤ S
  S_le_five : S ≤ 5
  lower_le_cap : 1/S ≤ U
  cap_lt_half : U < 1/2

noncomputable def capLabels {i : ℕ} (S U : ℝ) (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) : Finset Gamma5ClassicalLabel :=
  (boxConvolutionSupport W ×ˢ (range (N+1) ×ˢ range (N+1))).filter fun x =>
    x.2.1.Prime ∧ x.2.2.Prime ∧ x.2.1.Coprime N ∧ x.2.2.Coprime N ∧
    wuLocalCutoff N δ x.1 S ≤ (x.2.1:ℝ) ∧ x.2.1 < x.2.2 ∧
    (x.2.2:ℝ) < ((N:ℝ)^(1/2-δ)/x.1)^U

noncomputable def fixedCount {i : ℕ} (S : ℝ) (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (X : Finset Gamma5ClassicalLabel) : ℝ :=
  ∑ x ∈ X, (convolutionCoeff W x.1:ℝ) *
    (sourceSieveCount N (gamma5ClassicalProduct x) (x.1*N)
      (wuLocalCutoff N δ x.1 S) : ℝ)

noncomputable def rectLabels {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (A B C D : ℝ) : Finset Gamma5ClassicalLabel :=
  (boxConvolutionSupport W ×ˢ (range (N+1) ×ˢ range (N+1))).filter fun x =>
    x.2.1.Prime ∧ x.2.2.Prime ∧ x.2.1.Coprime N ∧ x.2.2.Coprime N ∧
    ((N:ℝ)^(1/2-δ)/x.1)^A ≤ (x.2.1:ℝ) ∧
    (x.2.1:ℝ) < ((N:ℝ)^(1/2-δ)/x.1)^B ∧
    ((N:ℝ)^(1/2-δ)/x.1)^C ≤ (x.2.2:ℝ) ∧
    (x.2.2:ℝ) < ((N:ℝ)^(1/2-δ)/x.1)^D ∧ x.2.1 < x.2.2

noncomputable def termLabels {i : ℕ} (p : SecondFunctionalParameters)
    (j : Term) (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) : Finset Gamma5ClassicalLabel :=
  match j with
  | .gammaFive => rectLabels N δ W (1/p.S) (1/p.kappa2) (1/p.S) (1/p.kappa2)
  | .gammaSix => rectLabels N δ W (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3)
  | .gammaSeven => rectLabels N δ W (1/p.S) (1/p.kappa1) (1/p.S) (1/p.kappa1)
  | .gammaEight => rectLabels N δ W (1/p.S) (1/p.kappa1) (1/p.kappa1) (1/p.kappa2)

noncomputable def termCount {i : ℕ} (p : SecondFunctionalParameters)
    (j : Term) (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ)
    (X : Finset Gamma5ClassicalLabel) : ℝ :=
  match j with
  | .gammaFive => fixedCount p.S N δ W X
  | .gammaSix => fixedCount p.S N δ W X
  | .gammaSeven => ∑ x ∈ X, (convolutionCoeff W x.1:ℝ) *
      (sourceSieveCount N (gamma5ClassicalProduct x) (x.1*N) (x.2.1:ℝ) : ℝ)
  | .gammaEight => ∑ x ∈ X, (convolutionCoeff W x.1:ℝ) *
      (sourceSieveCount N (gamma5ClassicalProduct x) (x.1*N) (x.2.1:ℝ) : ℝ)

noncomputable def rectIntegral (A B C D : ℝ) : ℝ :=
  ∫ t in A..B, ∫ u in min D (max C t)..D, 1/(t*u*(1-t-u))

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalGamma9WeightedSource

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem secondFunctionalMother_gamma9_weighted_ordered_source
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) :
    secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 9 =
      ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
          ∑ t ∈ orderedTriples (primeWindow N
            (wuLocalCutoff N δ d p.kappa1) (wuLocalCutoff N δ d p.kappa3)),
            (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ) := by
  unfold secondFunctionalMotherGammaSum
  apply sum_congr rfl
  intro d hd
  obtain ⟨_, _, hab, hbc, hce, hef⟩ :=
    secondFunctionalMother_source_cutoffs p hp hN hδ hδhi hb hd
  rw [secondFunctionalMother_gamma9_ordered_source N d N hab hbc hce hef]

end Wu2008DoubleSieve

end
