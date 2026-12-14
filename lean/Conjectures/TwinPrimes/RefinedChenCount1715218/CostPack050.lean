import Mathlib
import Conjectures.TwinPrimes.RefinedChenCount1715218.CostPack049

section PartCostSubsets

open Finset
open scoped Classical

namespace Chen1715.Cost

private theorem first_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    b^(n+1) + ((n:ℝ)+1)*a*b^n ≤ (a+b)^(n+1) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_left ih (add_nonneg ha hb)
    rw [← pow_succ' (a+b)] at hmul
    push_cast
    rw [pow_succ b (n+1)]
    rw [pow_succ b n] at hmul ⊢
    have h₀ : 0 ≤ ((n:ℝ)+1)*a*a*b^n := by positivity
    nlinarith only [hmul,h₀]

set_option maxHeartbeats 1000000 in
theorem powersetCard_weight_le {ι : Type*} {S : Finset ι} {g : ι → ℝ}
    (hg : ∀ i ∈ S, 0 ≤ g i) (n : ℕ) :
    (∑ U ∈ S.powersetCard n, ∏ i ∈ U, g i) ≤ (∑ i ∈ S, g i)^n/(n.factorial:ℝ) := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n =>
      have he : (∅ : Finset ι).powersetCard (n+1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [he]
  | insert a S ha ih =>
    cases n with
    | zero => simp
    | succ k =>
      have ha₀ := hg a (mem_insert_self ..)
      have hS : ∀ i ∈ S, 0 ≤ g i := fun i hi => hg i (mem_insert_of_mem hi)
      have hdis : Disjoint (S.powersetCard (k+1)) ((S.powersetCard k).image (insert a)) := by
        rw [disjoint_left]
        intro U hU hU'
        obtain ⟨V,hV,hVU⟩ := mem_image.mp hU'
        exact ha ((mem_powersetCard.mp hU).1 (hVU ▸ mem_insert_self ..))
      have hinj : Set.InjOn (insert a) (S.powersetCard k : Set (Finset ι)) := by
        intro U hU V hV he
        have hUa : a ∉ U := fun hn => ha ((mem_powersetCard.mp hU).1 hn)
        have hVa : a ∉ V := fun hn => ha ((mem_powersetCard.mp hV).1 hn)
        have hEr := congrArg (fun T : Finset ι => T.erase a) he
        simpa only [erase_insert hUa, erase_insert hVa] using hEr
      rw [powersetCard_succ_insert ha, sum_union hdis, sum_image hinj, sum_insert ha]
      have heq (U : Finset ι) (hU : U ∈ S.powersetCard k) :
          ∏ i ∈ insert a U, g i = g a * ∏ i ∈ U, g i :=
        prod_insert (fun hn => ha ((mem_powersetCard.mp hU).1 hn))
      simp_rw [sum_congr rfl heq, ← mul_sum]
      let G := ∑ i ∈ S, g i
      have hG : 0 ≤ G := sum_nonneg hS
      have h₁ := ih hS (k+1)
      have h₂ := mul_le_mul_of_nonneg_left (ih hS k) ha₀
      have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hf' : 0 < (((k+1).factorial:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hh := div_le_div_of_nonneg_right (first_two_pow ha₀ hG k) hf'.le
      have he : (G^(k+1) + ((k:ℝ)+1)*g a*G^k)/((k+1).factorial:ℝ) =
          G^(k+1)/((k+1).factorial:ℝ) + g a*(G^k/(k.factorial:ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hk : 0 < (k:ℝ)+1 := by positivity
        field_simp [hf.ne',hk.ne']
      rw [he] at hh
      exact (add_le_add h₁ h₂).trans hh

private theorem even_factorial_term {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    a^(2*k+4)/((2*k+4).factorial:ℝ) ≤ (a^4/24)*(a^2/30)^k := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    let n := 2*k+4
    have h₁ : 2*(k+1)+4 = (n+1)+1 := by dsimp [n]; omega
    have h₂ : 30 ≤ ((n:ℝ)+2)*((n:ℝ)+1) := by
      have hn : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by dsimp [n]; omega)
      nlinarith [sq_nonneg ((n:ℝ)-4)]
    have hf : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [h₁, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hf' : 0 < ((n:ℝ)+1+1)*(((n:ℝ)+1)*(n.factorial:ℝ)) := by positivity
    calc
      _ ≤ a^n/(n.factorial:ℝ)*(a^2/30) := by
        rw [div_le_iff₀ hf']
        rw [pow_succ, pow_succ]
        have hEq : a^n/(n.factorial:ℝ)*(a^2/30)*
            (((n:ℝ)+1+1)*(((n:ℝ)+1)*(n.factorial:ℝ))) =
            (a^n*(a^2/30))*(((n:ℝ)+2)*((n:ℝ)+1)) := by field_simp [hf.ne']; ring
        rw [hEq]
        have h := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ a^n*(a^2/30))
        linarith only [h, show a^n*a*a = a^n*(a^2/30)*30 by ring]
      _ ≤ (a^4/24)*(a^2/30)^k*(a^2/30) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

set_option maxHeartbeats 1000000 in
theorem evenTail_weight_le {ι : Type*} {S : Finset ι} {g : ι → ℝ} {a : ℝ}
    (hg : ∀ i ∈ S, 0 ≤ g i) (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hS : (∑ i ∈ S, g i) ≤ a) :
    (∑ U ∈ S.powerset.filter (fun U => Even U.card ∧ 4 ≤ U.card), ∏ i ∈ U, g i) ≤
      a^4/(24*(1-a^2/30)) := by
  let Q := S.powerset.filter (fun U => Even U.card ∧ 4 ≤ U.card)
  let f := fun U : Finset ι => U.card / 2 - 2
  have hmap : ∀ U ∈ Q, f U ∈ range (S.card+1) := by
    intro U hU
    have hc := card_le_card (mem_powerset.mp (mem_filter.mp hU).1)
    exact mem_range.mpr (by dsimp [f]; omega)
  have hfiber (k : ℕ) :
      Q.filter (fun U => f U = k) ⊆ S.powersetCard (2*k+4) := by
    intro U hU
    obtain ⟨hQ,hf⟩ := mem_filter.mp hU
    obtain ⟨hsub,⟨m,hm⟩,hk⟩ := mem_filter.mp hQ
    apply mem_powersetCard.mpr
    refine ⟨mem_powerset.mp hsub,?_⟩
    dsimp [f] at hf
    omega
  have hq : 0 ≤ a^2/30 := by positivity
  have hq' : a^2/30 < 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  calc
    _ = ∑ k ∈ range (S.card+1), ∑ U ∈ Q.filter (fun U => f U = k), ∏ i ∈ U, g i :=
      (sum_fiberwise_of_maps_to hmap (fun U => ∏ i ∈ U, g i)).symm
    _ ≤ ∑ k ∈ range (S.card+1), (a^4/24)*(a^2/30)^k := by
      apply sum_le_sum
      intro k _
      have hpos (U : Finset ι) (hU : U ∈ S.powersetCard (2*k+4)) :
          0 ≤ ∏ i ∈ U, g i := prod_nonneg fun i hi => hg i ((mem_powersetCard.mp hU).1 hi)
      exact ((sum_le_sum_of_subset_of_nonneg (hfiber k) (fun U hU _ => hpos U hU)).trans
        ((powersetCard_weight_le hg _).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hg) hS _)
            (Nat.cast_nonneg _)))).trans (even_factorial_term ha k)
    _ ≤ _ := by
      rw [← mul_sum, show a^4/(24*(1-a^2/30)) = (a^4/24)*(1-a^2/30)⁻¹ by field_simp [(sub_pos.mpr hq').ne']]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← tsum_geometric_of_lt_one hq hq']
      exact Summable.sum_le_tsum _ (fun k _ => pow_nonneg hq k)
        (summable_geometric_of_lt_one hq hq')

end Chen1715.Cost

end PartCostSubsets

section PartCostCharge

namespace Chen1715.Cost

open Finset Set Real ChenCore BuchstabSwitching
open scoped Classical

noncomputable section

def above (P : Finset ℕ) (p : ℕ) : Finset ℕ := P.filter (fun q => p < q)

def primeWeight (S : Finset ℕ) : ℝ := ∏ p ∈ S, chenG p

def markWeight (X : ℕ) (p : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ r ∈ Base.marks X, if Base.costGate X r S p then chenG r * slack X r S p else 0

def pairWeight (X : ℕ) (p : ℕ) (Q : Finset ℕ) : ℝ :=
  ∑ S ∈ Q.powersetCard 2, primeWeight S * markWeight X p S

def tailWeight (X : ℕ) (p : ℕ) (Q : Finset ℕ) : ℝ :=
  ∑ S ∈ Q.powerset.filter (fun S => Even S.card ∧ 4 ≤ S.card),
    primeWeight S * markWeight X p S

theorem marks_odd (X : ℕ) : LargeOdd (Base.marks X) :=
  fun _ hp => ⟨(large_mem_iff.mp hp).1, (large_mem_iff.mp hp).2.1⟩

theorem marks_coord {X p : ℕ} (hX : 1 < (X:ℝ)) (hp : p ∈ Base.marks X) :
    Base.size X p ∈ Icc Base.z Base.b := by
  obtain ⟨hPrime, _, hlo,hhi⟩ := large_mem_iff.mp hp
  exact ⟨(pow_le_iff_le_size hX hPrime.pos).mp hlo,
    ((lt_pow_iff_size_lt hX hPrime.pos).mp hhi).le⟩

theorem large_odd (X : ℕ) (u : ℝ) : LargeOdd (Base.large X u) :=
  fun _ hp => ⟨(large_mem_iff.mp hp).1, (large_mem_iff.mp hp).2.1⟩

theorem above_coord {X p q : ℕ} {u : ℝ} (hX : 1 < (X:ℝ))
    (hp : p ∈ Base.large X u) (hq : q ∈ above (Base.large X u) p) :
    Base.size X q ∈ Icc (Base.size X p) Base.z := by
  obtain ⟨hQ,hlt⟩ := mem_filter.mp hq
  obtain ⟨hP,_,_,hhi⟩ := large_mem_iff.mp hQ
  exact ⟨size_mono hX (large_mem_iff.mp hp).1.pos hlt.le,
    ((lt_pow_iff_size_lt hX hP.pos).mp hhi).le⟩

theorem above_odd {X p : ℕ} {u : ℝ} : LargeOdd (above (Base.large X u) p) :=
  fun _ hp => large_odd X u _ (mem_filter.mp hp).1

theorem eps_pos : 0 < Base.epsCost := by norm_num [Base.epsCost]
theorem eps_lt_z : Base.epsCost < Base.z := by norm_num [Base.epsCost,Base.z]

theorem gate_of_pair {X p x y r : ℕ} (hxy : y < x) :
    Base.costGate X r {x,y} p ↔
      0 ≤ slack X r {x,y} p ∧
        slack X r {x,y} p < capSlack (Base.size X p) ∧
        Base.stripe (Base.size X p) (capSlack (Base.size X p) - slack X r {x,y} p)
          (Base.size X x - Base.size X y) := by
  have hcard : ({x,y} : Finset ℕ).card = 2 := by
    rw [card_insert_of_notMem (by simpa using hxy.ne'), Finset.card_singleton]
  simp only [Base.costGate, Base.gate, hcard, descPrimes_pair hxy, List.getD_cons_zero,
    List.getD_cons_succ, even_two, le_refl, true_and, forall_true_left, slack, capSlack,
    sub_pos]

theorem markWeight_le_cap {X p : ℕ} {S : Finset ℕ} {e : ℝ}
    (hX : 1 < (X:ℝ)) (hI : PrimeIntervals X Base.epsCost e) (he : 0 ≤ e)
    (hw : Base.epsCost ≤ Base.size X p) :
    markWeight X p S ≤ (capSlack (Base.size X p))^2/(2*Base.z) +
      e*capSlack (Base.size X p) := by
  let A := Base.dMark - (∑ q ∈ S, Base.size X q) - 3*Base.size X p
  let R := (Base.marks X).filter (fun r => Base.costGate X r S p)
  have hEq (r : ℕ) : slack X r S p = A-Base.size X r := by dsimp [slack,A]; ring
  have hR : LargeOdd R := fun _ hp => marks_odd X _ (mem_filter.mp hp).1
  unfold markWeight
  rw [← sum_filter]
  simp_rw [hEq]
  exact mark_moment hI eps_pos he eps_lt_z.le hR
    (div_nonneg (sub_nonneg.mpr hw) (by norm_num)) (fun r hr => by
      obtain ⟨hr,hg⟩ := mem_filter.mp hr
      refine ⟨(marks_coord hX hr).1,?_⟩
      rw [← hEq]
      exact ⟨hg.1, (sub_pos.mp hg.2.2.2.1).le⟩)

theorem tailWeight_le {X p : ℕ} {u a e : ℝ} (hX : 1 < (X:ℝ))
    (hI : PrimeIntervals X Base.epsCost e) (he : 0 ≤ e)
    (hw : Base.epsCost ≤ Base.size X p)
    (hp : p ∈ Base.large X u) (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hq : (∑ q ∈ above (Base.large X u) p, chenG q) ≤ a) :
    tailWeight X p (above (Base.large X u) p) ≤
      oddTail a * ((capSlack (Base.size X p))^2/(2*Base.z) + e*capSlack (Base.size X p)) := by
  let Q := above (Base.large X u) p
  let H := capSlack (Base.size X p)
  have hH : 0 ≤ H := div_nonneg (sub_nonneg.mpr hw) (by norm_num)
  have hz : 0 < Base.z := eps_pos.trans eps_lt_z
  unfold tailWeight
  calc
    _ ≤ ∑ S ∈ Q.powerset.filter (fun S => Even S.card ∧ 4 ≤ S.card),
        primeWeight S * (H^2/(2*Base.z)+e*H) := by
      apply sum_le_sum
      intro S hS
      refine mul_le_mul_of_nonneg_left (markWeight_le_cap hX hI he hw) ?_
      unfold primeWeight
      exact prod_nonneg fun q hq => above_odd.weight_nonneg q
        (mem_powerset.mp (mem_filter.mp hS).1 hq)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (evenTail_weight_le above_odd.weight_nonneg ha ha' hq)
        (by positivity)

theorem pair_mark_lower {X p S₀ x y : ℕ} {ρ : ℝ} (hX : 1 < (X:ℝ)) (hr : S₀ ∈ Base.marks X)
    (hx : Base.size X x ≤ Base.z) (hy : Base.size X y ≤ Base.z)
    (hwr : Base.size X p ≤ ρ) (hxy : y < x)
    (hh : slack X S₀ {x,y} p ≤ capSlack (Base.size X p)) :
    markFloor ρ ≤ Base.size X S₀ := by
  apply max_le (marks_coord hX hr).1
  have hNe : x ≠ y := hxy.ne'
  unfold slack at hh
  rw [sum_insert (by simpa using hNe),sum_singleton] at hh
  unfold capSlack at hh
  linarith only [hh,hx,hy,hwr]

theorem pair_stripe_mark_le {X p x y : ℕ} {e ρ c : ℝ}
    (hX : 1 < (X:ℝ)) (hI : PrimeIntervals X Base.epsCost e) (he : 0 ≤ e)
    (hx : Base.size X x ≤ Base.z) (hy : Base.size X y ≤ Base.z)
    (hwρ : Base.size X p ≤ ρ) (hxy : y < x)
    (hd : |Base.size X x-c| ≤ capSlack (Base.size X p)) :
    (∑ r ∈ ((Base.marks X).filter (fun r =>
      0 ≤ slack X r {x,y} p ∧ slack X r {x,y} p ≤
        capSlack (Base.size X p)-|Base.size X x-c|)), chenG r * slack X r {x,y} p) ≤
      (capSlack (Base.size X p)-|Base.size X x-c|)^2/(2*markFloor ρ) +
        e*(capSlack (Base.size X p)-|Base.size X x-c|) := by
  let A := Base.dMark - (∑ q ∈ ({x,y} : Finset ℕ), Base.size X q) - 3*Base.size X p
  let H := capSlack (Base.size X p)-|Base.size X x-c|
  let R := (Base.marks X).filter (fun r =>
      0 ≤ slack X r {x,y} p ∧ slack X r {x,y} p ≤ H)
  have hEq (r : ℕ) : slack X r {x,y} p = A-Base.size X r := by dsimp [slack,A]; ring
  have hR : LargeOdd R := fun _ hp => marks_odd X _ (mem_filter.mp hp).1
  change (∑ r ∈ R, chenG r * slack X r {x,y} p) ≤ _
  simp_rw [hEq]
  refine mark_moment hI eps_pos he (eps_lt_z.le.trans (le_max_left _ _)) hR
    (sub_nonneg.mpr hd) (fun r hr => ?_)
  obtain ⟨hr,hg⟩ := mem_filter.mp hr
  rw [← hEq]
  have hCap : slack X r {x,y} p ≤ capSlack (Base.size X p) :=
    hg.2.trans (sub_le_self _ (abs_nonneg _))
  exact ⟨pair_mark_lower hX hr hx hy hwρ hxy hCap,hg.1,hg.2⟩

end
end Chen1715.Cost

end PartCostCharge

section PartCostModel

namespace Chen1715.Cost

open Finset Set Real Filter ChenCore BuchstabSwitching
open scoped Classical

noncomputable section

def livePrimes (X : ℕ) (u : ℝ) : Finset ℕ :=
  (Base.large X u).filter (fun p => Base.epsCost ≤ Base.size X p)

def modelTerm (X : ℕ) (u : ℝ) (p : ℕ) : ℝ :=
  (pairWeight X p (above (Base.large X u) p) + tailWeight X p (above (Base.large X u) p)) /
    (Base.size X p)^2

def costModel (X : ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ livePrimes X u, chenG p * modelTerm X u p

theorem large_size_lt {X p : ℕ} {u : ℝ} (hX : 1 < (X:ℝ)) (hp : p ∈ Base.large X u) :
    Base.size X p < Base.z := by
  obtain ⟨hPrime,_,_,hpz⟩ := large_mem_iff.mp hp
  exact (lt_pow_iff_size_lt hX hPrime.pos).mp hpz

theorem markWeight_nonneg {X p : ℕ} {S : Finset ℕ} :
    0 ≤ markWeight X p S := by
  unfold markWeight
  apply sum_nonneg
  intro r hr
  split_ifs with h
  · exact mul_nonneg ((marks_odd X).weight_nonneg r hr) h.1
  · exact le_rfl

theorem modelTerm_nonneg {X p : ℕ} {u : ℝ} :
    0 ≤ modelTerm X u p := by
  unfold modelTerm pairWeight tailWeight
  apply div_nonneg _ (sq_nonneg _)
  apply add_nonneg
  · exact sum_nonneg fun S hS => mul_nonneg (prod_nonneg fun q hq =>
      above_odd.weight_nonneg q ((mem_powersetCard.mp hS).1 hq)) markWeight_nonneg
  · exact sum_nonneg fun S hS => mul_nonneg (prod_nonneg fun q hq =>
      above_odd.weight_nonneg q (mem_powerset.mp (mem_filter.mp hS).1 hq)) markWeight_nonneg

private theorem markWeight_even_or_zero {X p : ℕ} {S : Finset ℕ}
    (h : S.card = 2 ∨ Even S.card ∧ 4 ≤ S.card → False) :
    markWeight X p S = 0 := by
  unfold markWeight
  apply sum_eq_zero
  intro r _
  apply ite_eq_right
  intro hg
  have h₂ := hg.2.2.1
  obtain ⟨k,hk⟩ := hg.2.1
  apply h
  by_cases hh : S.card=2
  · exact Or.inl hh
  · exact Or.inr ⟨⟨k,hk⟩,by omega⟩

theorem markWeight_pair_tail (X p : ℕ) (Q : Finset ℕ) :
    (∑ S ∈ Q.powerset, primeWeight S * markWeight X p S) =
      pairWeight X p Q + tailWeight X p Q := by
  unfold pairWeight tailWeight
  rw [powersetCard_eq_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases h₂ : S.card = 2
  · simp [h₂]
  · by_cases hh : Even S.card ∧ 4 ≤ S.card
    · simp [h₂,hh]
    · simp [h₂,hh,markWeight_even_or_zero (not_or.mpr ⟨h₂,hh⟩)]

theorem above_mass {X p : ℕ} {u e : ℝ} (hX : 1 < (X:ℝ))
    (hI : PrimeIntervals X Base.epsCost e) (he : e ≤ 1/2)
    (hp : p ∈ livePrimes X u) :
    (∑ q ∈ above (Base.large X u) p, chenG q) ≤ 5 := by
  have hw := (mem_filter.mp hp).2
  have hz := large_size_lt hX (mem_filter.mp hp).1
  have hB := hI.mass_le eps_pos above_odd hw hz.le (fun q hq => above_coord hX (mem_filter.mp hp).1 hq)
  have hh : Base.z/Base.size X p ≤ 9/2 := by
    apply (div_le_iff₀ (eps_pos.trans_le hw)).mpr
    norm_num [Base.z,Base.epsCost] at hw ⊢
    linarith
  have hf : (Base.z-Base.size X p)/Base.size X p = Base.z/Base.size X p-1 := by
    rw [sub_div,div_self (eps_pos.trans_le hw).ne']
  linarith only [hB,hh,he,hf]

theorem live_mass {X : ℕ} {u e : ℝ} (hX : 1 < (X:ℝ))
    (hI : PrimeIntervals X Base.epsCost e) (he : e ≤ 1/2) :
    (∑ p ∈ livePrimes X u, chenG p) ≤ 5 := by
  have hodd : LargeOdd (livePrimes X u) :=
    fun p hp => large_odd X u p (mem_filter.mp hp).1
  have hh : ∀ p ∈ livePrimes X u, Base.size X p ∈ Icc Base.epsCost Base.z :=
    fun p hp => ⟨(mem_filter.mp hp).2,(large_size_lt hX (mem_filter.mp hp).1).le⟩
  have h := hI.mass_le eps_pos hodd le_rfl eps_lt_z.le hh
  have h' : (Base.z-Base.epsCost)/Base.epsCost ≤ 9/2 := by norm_num [Base.z,Base.epsCost]
  linarith only [h,h',he]

theorem marks_mass {X : ℕ} {e : ℝ} (hX : 1 < (X:ℝ))
    (hI : PrimeIntervals X Base.epsCost e) (he : e ≤ 1/2) :
    (∑ q ∈ Base.marks X, chenG q) ≤ 4 := by
  have hb : Base.z ≤ Base.b := by norm_num [Base.z,Base.b]
  have h := hI.mass_le eps_pos (marks_odd X) eps_lt_z.le hb (fun _ h => marks_coord hX h)
  have h' : (Base.b-Base.z)/Base.z ≤ 7/2 := by norm_num [Base.z,Base.b]
  linarith only [h,h',he]

private theorem all_subsets_le {X p : ℕ} {u e : ℝ} (hX : 1 < (X:ℝ))
    (hI : PrimeIntervals X Base.epsCost e) (he : e ≤ 1/2)
    (hp : p ∈ livePrimes X u) :
    (∑ S ∈ (above (Base.large X u) p).powerset, primeWeight S) ≤ exp 5 := by
  unfold primeWeight
  rw [← Finset.prod_one_add]
  have hG (q : ℕ) : 0 ≤ chenG q := by
    unfold chenG
    split_ifs with h
    · exact (chen_density_range h).1.trans_eq (by simp [chenG,h])
    · exact le_rfl
  exact (Real.prod_one_add_le_exp_sum _ hG).trans
    (Real.exp_le_exp.mpr (above_mass hX hI he hp))

set_option maxHeartbeats 2000000 in
theorem branchSwap (X : ℕ) (u : ℝ) :
      Base.totalCost X u =
      ∑ p ∈ livePrimes X u, chenG p * ∑ S ∈ (above (Base.large X u) p).powerset,
        primeWeight S * ∑ r ∈ Base.marks X,
          if Base.costGate X r S p ∧ 2 ≤ log (Base.residual X r S p) / log (p:ℝ) then
            chenG r * max 0 (WMinus chenG (Base.residual X r S p) ((Base.large X u).filter (· < p))) else 0 := by
    unfold Base.totalCost Base.branchCost
    simp_rw [mul_sum]
    rw [sum_comm]
    rw [livePrimes,sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hw : Base.epsCost ≤ Base.size X p
    · rw [ite_eq_left hw, Finset.sum_comm]
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro r hr
      by_cases hg : Base.costGate X r S p ∧ 2 ≤ log (Base.residual X r S p) / log (p:ℝ)
      · simp only [hg,true_and,ite_true,primeWeight]
        ring
      · simp only [hg,ite_false,mul_zero]
    · rw [ite_eq_right hw]
      apply sum_eq_zero
      intro r _
      apply sum_eq_zero
      intro S _
      have hg : ¬(Base.costGate X r S p ∧ 2 ≤ log (Base.residual X r S p) / log (p:ℝ)) := by
        intro h
        have h₁ : 0 ≤ slack X r S p := h.1.1
        have h₂ : 0 < (Base.size X p-Base.epsCost)/3 - slack X r S p := h.1.2.2.2.1
        exact hw (by linarith only [h₁,h₂])
      simp only [hg,ite_false,mul_zero]

set_option maxHeartbeats 4000000 in
theorem normalize_totalCost {X : ℕ} {u e : ℝ} (hX : 1 < (X:ℝ))
    (hI : PrimeIntervals X Base.epsCost e) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hBranch : ∀ r ∈ Base.marks X, ∀ p ∈ Base.large X u, ∀ S ⊆ Base.large X u,
      Base.costGate X r S p →
      2 ≤ log (Base.residual X r S p) / log (p:ℝ) →
      max 0 (WMinus chenG (Base.residual X r S p) ((Base.large X u).filter (· < p))) ≤
        Base.z * exp eulerMascheroniConstant *
          (slack X r S p / (Base.size X p)^2 + e) * sieveV chenG (Base.large X u)) :
    Base.totalCost X u ≤ (Base.z*exp eulerMascheroniConstant) *
      (costModel X u + 20*exp 5*e) * sieveV chenG (Base.large X u) := by
  let P := Base.large X u
  let R := Base.marks X
  let Q := fun p => above P p
  let zV := Base.z * exp eulerMascheroniConstant * sieveV chenG P
  have hz := eps_pos.trans eps_lt_z
  have hV := sieveV_nonneg (g := chenG) (P := P)
    (fun p hp => (chen_density_range (large_mem_iff.mp hp).2.1).2.le)
  have hzV : 0 ≤ zV := by dsimp [zV]; positivity
  have hP : LargeOdd P := large_odd X u
  have hR : LargeOdd R := marks_odd X
  have hMark (p : ℕ) (hp : p ∈ livePrimes X u) (S : Finset ℕ) (hS : S ∈ (Q p).powerset) :
      (∑ r ∈ R, if Base.costGate X r S p ∧ 2 ≤ log (Base.residual X r S p) / log (p:ℝ) then
            chenG r * max 0 (WMinus chenG (Base.residual X r S p) (P.filter (· < p))) else 0) ≤
      zV * (markWeight X p S/(Base.size X p)^2 + e*4) := by
    let w := Base.size X p
    have hsub : S ⊆ P := (mem_powerset.mp hS).trans (filter_subset _ _)
    have hpp : p ∈ P := (mem_filter.mp hp).1
    calc
      _ ≤ ∑ r ∈ R, zV * ((if Base.costGate X r S p then chenG r*slack X r S p else 0)/w^2 + e*chenG r) := by
        apply sum_le_sum
        intro r hr
        by_cases hg : Base.costGate X r S p ∧ 2 ≤ log (Base.residual X r S p) / log (p:ℝ)
        · rw [ite_eq_left hg, ite_eq_left hg.1]
          refine (mul_le_mul_of_nonneg_left (hBranch r hr p hpp S hsub hg.1 hg.2)
            (hR.weight_nonneg r hr)).trans_eq ?_
          dsimp [zV,w]
          ring
        · rw [ite_eq_right hg]
          apply mul_nonneg hzV
          apply add_nonneg _ (mul_nonneg he (hR.weight_nonneg r hr))
          apply div_nonneg _ (sq_nonneg w)
          split_ifs with h
          · exact mul_nonneg (hR.weight_nonneg r hr) h.1
          · exact le_rfl
      _ = zV * (markWeight X p S/w^2 + e*(∑ r ∈ R, chenG r)) := by
        rw [markWeight, Finset.sum_div, mul_sum, ← sum_add_distrib, mul_sum]
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (marks_mass hX hI he') he)) hzV
  have hEach (p : ℕ) (hp : p ∈ livePrimes X u) :
      (∑ S ∈ (Q p).powerset, primeWeight S * ∑ r ∈ R,
        if Base.costGate X r S p ∧ 2 ≤ log (Base.residual X r S p) / log (p:ℝ) then
          chenG r * max 0 (WMinus chenG (Base.residual X r S p) (P.filter (· < p))) else 0) ≤
      zV * (modelTerm X u p + e*4*exp 5) := by
    calc
      _ ≤ ∑ S ∈ (Q p).powerset, primeWeight S * (zV *
           (markWeight X p S/(Base.size X p)^2 + e*4)) := by
        apply sum_le_sum
        intro S hS
        exact mul_le_mul_of_nonneg_left (hMark p hp S hS)
          (prod_nonneg fun q hq => above_odd.weight_nonneg q (mem_powerset.mp hS hq))
      _ = zV * (modelTerm X u p + e*4*(∑ S ∈ (Q p).powerset, primeWeight S)) := by
        rw [modelTerm, ← markWeight_pair_tail X p (Q p), Finset.sum_div, mul_sum, ← sum_add_distrib, mul_sum]
        apply sum_congr rfl
        intro S _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (all_subsets_le hX hI he' hp) (by positivity))) hzV
  rw [branchSwap X u]
  calc
    _ ≤ ∑ p ∈ livePrimes X u, chenG p * (zV * (modelTerm X u p+e*4*exp 5)) :=
      sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hEach p hp)
        (hP.weight_nonneg p (mem_filter.mp hp).1)
    _ = zV * (costModel X u + (e*4*exp 5)*(∑ p ∈ livePrimes X u, chenG p)) := by
      rw [costModel,mul_sum, ← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ zV * (costModel X u + (e*4*exp 5)*5) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (live_mass hX hI he') (by positivity))) hzV
    _ = _ := by dsimp [zV]; ring

end
end Chen1715.Cost

end PartCostModel

section PartCostStripes

namespace Chen1715.Cost

open Finset Set Real ChenCore
open scoped Classical

noncomputable section

def stripeCenter (far : Bool) (y w : ℝ) : ℝ := if far then y+w else y
def stripeWidth (far : Bool) : ℝ := if far then 2 else 1

def stripeMarks (X p x y : ℕ) (far : Bool) : ℝ :=
  ∑ r ∈ (Base.marks X).filter (fun r =>
    0 ≤ slack X r {x,y} p ∧ slack X r {x,y} p ≤
      capSlack (Base.size X p) -
        |Base.size X x - stripeCenter far (Base.size X y) (Base.size X p)|),
      chenG r * slack X r {x,y} p

def stripeIndices (X p y : ℕ) (Q : Finset ℕ) (far : Bool) : Finset ℕ :=
  Q.filter (fun x => y < x ∧ |Base.size X x -
    stripeCenter far (Base.size X y) (Base.size X p)| ≤ capSlack (Base.size X p))

def stripeWeight (X p : ℕ) (Q : Finset ℕ) (far : Bool) : ℝ :=
  ∑ y ∈ Q, chenG y * ∑ x ∈ stripeIndices X p y Q far, chenG x * stripeMarks X p x y far

theorem markWeight_split {X p x y : ℕ} (hX : 1 < (X:ℝ)) (hy₀ : 0 < y) (hxy : y < x) :
    markWeight X p {x,y} ≤ stripeMarks X p x y false + stripeMarks X p x y true := by
  let U (far : Bool) (r : ℕ) : Prop :=
    0 ≤ slack X r {x,y} p ∧ slack X r {x,y} p ≤ capSlack (Base.size X p) -
      |Base.size X x-stripeCenter far (Base.size X y) (Base.size X p)|
  let F (far : Bool) (r : ℕ) : ℝ := if U far r then chenG r * slack X r {x,y} p else 0
  have heq (far : Bool) : stripeMarks X p x y far = ∑ r ∈ Base.marks X, F far r := by
    unfold stripeMarks F U
    rw [sum_filter]
  rw [markWeight,heq,heq,← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  have hf (far : Bool) : 0 ≤ F far r := by
    unfold F
    split_ifs with h
    · exact mul_nonneg ((marks_odd X).weight_nonneg r hr) h.1
    · exact le_rfl
  by_cases hg : Base.costGate X r {x,y} p
  · rw [ite_eq_left hg]
    obtain ⟨h₀,_,hS⟩ := (gate_of_pair hxy).mp hg
    rcases hS with hS|hS
    · have hmono := sub_nonneg.mpr (size_mono hX hy₀ hxy.le)
      have hd : |Base.size X x-stripeCenter false (Base.size X y) (Base.size X p)| ≤
          capSlack (Base.size X p)-slack X r {x,y} p := by
        simpa [stripeCenter, abs_of_nonneg hmono] using hS
      have hm : U false r := ⟨h₀,by linarith only [hd]⟩
      have he : F false r = _ := ite_eq_left hm
      linarith only [he,hf true]
    · have hd : |Base.size X x-stripeCenter true (Base.size X y) (Base.size X p)| ≤
          capSlack (Base.size X p)-slack X r {x,y} p := by
        unfold stripeCenter
        simp only [ite_true]
        rwa [show Base.size X x-(Base.size X y+Base.size X p) =
          Base.size X x-Base.size X y-Base.size X p by ring]
      have hm : U true r := ⟨h₀,by linarith only [hd]⟩
      have he : F true r = _ := ite_eq_left hm
      linarith only [he,hf false]
  · rw [ite_eq_right hg]
    exact add_nonneg (hf false) (hf true)

theorem stripeMarks_eq_zero {X p x y : ℕ} {far : Bool}
    (hd : capSlack (Base.size X p) <
      |Base.size X x-stripeCenter far (Base.size X y) (Base.size X p)|) :
    stripeMarks X p x y far = 0 := by
  unfold stripeMarks
  exact sum_eq_zero (fun r hr => False.elim (by have h := (mem_filter.mp hr).2; linarith only [h.1,h.2,hd]))

set_option maxHeartbeats 1500000 in
theorem pairWeight_le_stripes {X p : ℕ} {Q : Finset ℕ} (hX : 1 < (X:ℝ)) (hQ : LargeOdd Q) :
    pairWeight X p Q ≤ stripeWeight X p Q false + stripeWeight X p Q true := by
  rw [pairWeight,sum_pairs,stripeWeight,stripeWeight,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  rw [← mul_add]
  let Y := Q.filter (fun x => y < x)
  let F (x : ℕ) : ℝ := chenG x *
    (stripeMarks X p x y false + stripeMarks X p x y true)
  have hsum :
      (∑ x ∈ Y, primeWeight {x,y} * markWeight X p {x,y}) ≤
        chenG y * ∑ x ∈ Y, F x := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    have hxy := (mem_filter.mp hx).2
    rw [primeWeight,prod_insert (fun h => hxy.ne' (mem_singleton.mp h)),Finset.prod_singleton,
      mul_comm (chenG x),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hQ.weight_nonneg y hy)
    apply mul_le_mul_of_nonneg_left _ (hQ.weight_nonneg x (mem_filter.mp hx).1)
    exact markWeight_split hX (hQ y hy).1.pos hxy
  refine hsum.trans_eq (congrArg (fun v : ℝ => chenG y*v) ?_)
  unfold F Y
  symm
  have hIndex (far : Bool) :
      stripeIndices X p y Q far =
        (Q.filter (fun x => y < x)).filter
          (fun x => x ∈ stripeIndices X p y {x} far) := by
    ext x
    simp only [stripeIndices,mem_filter,mem_singleton_self,true_and]
    tauto
  have hfilter (far : Bool) : (∑ x ∈ stripeIndices X p y Q far, chenG x * stripeMarks X p x y far) =
        ∑ x ∈ Q.filter (fun x => y < x),
          if x ∈ stripeIndices X p y {x} far then chenG x * stripeMarks X p x y far else 0 := by
    rw [hIndex,Finset.sum_filter]
  rw [hfilter false,hfilter true,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have hf (far : Bool) : chenG x * stripeMarks X p x y far =
      if x ∈ stripeIndices X p y {x} far then chenG x * stripeMarks X p x y far else 0 := by
    have hxy := (mem_filter.mp hx).2
    by_cases h : x ∈ stripeIndices X p y {x} far
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, stripeMarks_eq_zero, mul_zero]
      apply lt_of_not_ge
      intro hd
      exact h (mem_filter.mpr ⟨mem_singleton_self _,hxy,hd⟩)
  rw [mul_add,← hf false,← hf true]

def stripeUpper (far : Bool) (l : ℝ) := if far then max l (stripeTop l) else Base.z

theorem stripe_y_range {X p y : ℕ} {Q : Finset ℕ} {l : ℝ} {far : Bool}
    (hy : Base.size X y ∈ Icc (Base.size X p) Base.z)
    (hXtop : ∀ x ∈ Q, Base.size X x ≤ Base.z)
    (hl : l ≤ Base.size X p) (hne : (stripeIndices X p y Q far).Nonempty) :
    Base.size X y ∈ Icc l (stripeUpper far l) := by
  refine ⟨hl.trans hy.1,?_⟩
  cases far
  · simpa [stripeUpper] using hy.2
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨hxQ,_,hd⟩ := mem_filter.mp hx
    have hlow := (abs_le.mp hd).1
    simp only [stripeCenter, ite_true] at hlow
    apply le_trans _ (le_max_right l (stripeTop l))
    have hb := hXtop x hxQ
    unfold stripeTop capSlack at *
    linarith only [hl,hlow,hb]

set_option maxHeartbeats 2000000 in
theorem stripeWeight_le {X p : ℕ} {u l ρ a e : ℝ} {far : Bool}
    (hX : 1 < (X:ℝ)) (hp : p ∈ Base.large X u)
    (hI : PrimeIntervals X Base.epsCost e) (he : 0 ≤ e)
    (hE : Base.epsCost ≤ l) (hl : l ≤ Base.size X p) (hρ : Base.size X p ≤ ρ)
    (ha : (∑ q ∈ above (Base.large X u) p, chenG q) ≤ a)
    (hweighted : ∀ T : Finset ℕ, LargeOdd T →
      (∀ y ∈ T, Base.size X y ∈ Icc l (stripeUpper far l)) →
      (∑ y ∈ T, chenG y / Base.size X y) ≤ 1/l-1/stripeUpper far l+e) :
    let H := capSlack (Base.size X p)
    let m := markFloor ρ
    stripeWeight X p (above (Base.large X u) p) far ≤
      stripeWidth far * H^3/(6*m) * (1/l-1/stripeUpper far l+e) +
        e*(H^2/(2*m)+H*a)*a := by
  intro H m
  let Q := above (Base.large X u) p
  let Y := Q.filter (fun y => (stripeIndices X p y Q far).Nonempty)
  have hQ : LargeOdd Q := above_odd
  have hY : LargeOdd Y := fun q hq => hQ q (mem_filter.mp hq).1
  have hH : 0 ≤ H := div_nonneg (sub_nonneg.mpr (hE.trans hl)) (by norm_num)
  have hm : 0 < m := (eps_pos.trans eps_lt_z).trans_le (le_max_left _ _)
  have hw : 0 < Base.size X p := eps_pos.trans_le (hE.trans hl)
  have hC : 0 ≤ stripeWidth far := by cases far <;> norm_num [stripeWidth]
  have ha₀ : 0 ≤ a := (sum_nonneg hQ.weight_nonneg).trans ha
  have hYle : (∑ y ∈ Y, chenG y) ≤ a :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q hq _ => hQ.weight_nonneg q hq)).trans ha
  have hYrange (y : ℕ) (hy : y ∈ Y) : Base.size X y ∈ Icc l (stripeUpper far l) :=
    stripe_y_range (above_coord hX hp (mem_filter.mp hy).1)
      (fun x hx => (above_coord hX hp hx).2) hl (mem_filter.mp hy).2
  have hinner (y : ℕ) (hy : y ∈ Y) :
      (∑ x ∈ stripeIndices X p y Q far, chenG x * stripeMarks X p x y far) ≤
      stripeWidth far * H^3/(6*m) / Base.size X y + e*(H^2/(2*m)+H*a) := by
    let R := stripeIndices X p y Q far
    let c := stripeCenter far (Base.size X y) (Base.size X p)
    let d := fun x : ℕ => H-|Base.size X x-c|
    have hQy := (mem_filter.mp hy).1
    have hy₀ := (hQ y hQy).1.pos
    have hyCut : Base.epsCost ≤ Base.size X y := hE.trans (hYrange y hy).1
    have hypos := eps_pos.trans_le hyCut
    have hR : LargeOdd R := fun x hx => hQ x (mem_filter.mp hx).1
    have hd (x : ℕ) (hx : x ∈ R) : d x ∈ Icc 0 H :=
      ⟨sub_nonneg.mpr (mem_filter.mp hx).2.2,sub_le_self _ (abs_nonneg _)⟩
    have hsumR : (∑ x ∈ R, chenG x) ≤ a :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hQ.weight_nonneg x hx)).trans ha
    have hMoment := stripe_moment (c := c) hI eps_pos he hR hH hyCut
      (fun x hx => ⟨size_mono hX hy₀ (mem_filter.mp hx).2.1.le,(mem_filter.mp hx).2.2⟩)
      (stripeWidth far) hC (by
        intro t ht _
        cases far
        · have h₁ := le_max_left (Base.size X y) (c-(H-t))
          dsimp [c,stripeCenter,stripeWidth] at *
          linarith only [h₁]
        · have h₂ := le_max_right (Base.size X y) (c-(H-t))
          dsimp [stripeWidth]
          linarith only [h₂])
    have hE1 : (∑ x ∈ R, chenG x*d x) ≤ H*a := by
      calc
        _ ≤ ∑ x ∈ R, chenG x*H :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hd x hx).2 (hR.weight_nonneg x hx)
        _ ≤ _ := by rw [← sum_mul, mul_comm H]; exact mul_le_mul_of_nonneg_right hsumR hH
    have hmark (x : ℕ) (hx : x ∈ R) :
        stripeMarks X p x y far ≤ (d x)^2/(2*m)+e*d x := by
      obtain ⟨hxQ,hxy,hcx⟩ := mem_filter.mp hx
      exact pair_stripe_mark_le hX hI he (above_coord hX hp hxQ).2 (above_coord hX hp hQy).2 hρ hxy hcx
    calc
      _ ≤ ∑ x ∈ R, chenG x*((d x)^2/(2*m)+e*d x) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hmark x hx) (hR.weight_nonneg x hx)
      _ = (∑ x ∈ R, chenG x*(d x)^2)/(2*m)+e*(∑ x ∈ R, chenG x*d x) := by
        rw [mul_sum, Finset.sum_div, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        ring
      _ ≤ _ := by
        have h₁ := div_le_div_of_nonneg_right hMoment (show 0 ≤ 2*m by positivity)
        have h₂ := mul_le_mul_of_nonneg_left hE1 he
        have heq : ((stripeWidth far/Base.size X y)*H^3/3+e*H^2)/(2*m) =
            stripeWidth far * H^3/(6*m) / Base.size X y +e*(H^2/(2*m)) := by ring
        rw [heq] at h₁
        linarith only [h₁,h₂]
  have heq : stripeWeight X p Q far =
      ∑ y ∈ Y, chenG y * ∑ x ∈ stripeIndices X p y Q far, chenG x * stripeMarks X p x y far := by
    unfold stripeWeight Y
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases h : (stripeIndices X p y Q far).Nonempty
    · simp [h]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  rw [heq]
  calc
    _ ≤ ∑ y ∈ Y, chenG y *
        (stripeWidth far * H^3/(6*m) / Base.size X y + e*(H^2/(2*m)+H*a)) :=
      sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hinner y hy) (hY.weight_nonneg y hy)
    _ = (stripeWidth far * H^3/(6*m)) * (∑ y ∈ Y, chenG y/Base.size X y) +
        e*(H^2/(2*m)+H*a)*(∑ y ∈ Y, chenG y) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (hweighted Y hY hYrange) (by positivity))
      (mul_le_mul_of_nonneg_left hYle (by positivity))

end
end Chen1715.Cost

end PartCostStripes

section PartCostMesh

namespace Chen1715.Cost

open Finset Set Real Filter ChenCore
open scoped Classical Topology

noncomputable section

private theorem mesh_eps_le (i : ℕ) : Base.epsCost ≤ edge i := by
  unfold edge
  have h : 0 ≤ Base.z - Base.epsCost := by norm_num [Base.z,Base.epsCost]
  exact le_add_of_nonneg_right (by positivity)

theorem edge_zero : edge 0 = Base.epsCost := by simp [edge]

theorem edge_last : edge 48 = Base.z := by unfold edge; norm_num

theorem edge_mono : Monotone edge := by
  intro i j hij
  have h : 0 ≤ Base.z - Base.epsCost := by norm_num [Base.z,Base.epsCost]
  unfold edge
  have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) h)
    (show (0:ℝ) ≤ 48 by norm_num)
  linarith only [hm]

theorem edge_pos (i : ℕ) : 0 < edge i := (by norm_num [Base.epsCost] : 0<Base.epsCost).trans_le (mesh_eps_le i)

theorem edge_le_top (i : ℕ) (hi : i ≤ 48) : edge i ≤ Base.z := edge_last ▸ edge_mono hi

theorem stripeTop_pos {l : ℝ} (hl : l ≤ Base.z) : 0 < stripeTop l := by
  have hev : Base.epsCost < Base.z := by norm_num [Base.epsCost,Base.z]
  unfold stripeTop
  linarith only [hl,hev]

theorem stripeBound_eq {l : ℝ} (hl₀ : 0 < l) (hl : l ≤ Base.z) :
    stripeBound l = (1/l-1/Base.z)+2*(1/l-1/(max l (stripeTop l))) := by
  unfold stripeBound
  congr 2
  rcases le_or_gt (stripeTop l) l with h|h
  · rw [max_eq_left h,sub_self]
    exact max_eq_left (sub_nonpos.mpr (one_div_le_one_div_of_le (stripeTop_pos hl) h))
  · rw [max_eq_right h.le]
    exact max_eq_right (sub_nonneg.mpr (one_div_le_one_div_of_le hl₀ h.le))

theorem stripeBound_nonneg {l : ℝ} (hl₀ : 0 < l) (hl : l ≤ Base.z) :
    0 ≤ stripeBound l := by
  unfold stripeBound
  exact add_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hl₀ hl))
    (mul_nonneg (by norm_num) (le_max_left _ _))

def cell (w : ℝ) : ℕ := ⌊(w-Base.epsCost)*48/(Base.z-Base.epsCost)⌋₊

theorem cell_bounds {w : ℝ} (hw : Base.epsCost ≤ w) (hz : w < Base.z) :
    cell w < 48 ∧ w ∈ Icc (edge (cell w)) (edge (cell w+1)) := by
  let d := Base.z - Base.epsCost
  let t := (w-Base.epsCost)*48/d
  have hd : 0 < d := by norm_num [d,Base.z,Base.epsCost]
  have ht : 0 ≤ t := by dsimp [t]; positivity [sub_nonneg.mpr hw]
  have ht' : t < 48 := by
    dsimp [t]
    rw [div_lt_iff₀ hd]
    dsimp [d]
    linarith
  have hfloor : cell w = Nat.floor t := rfl
  have ha := Nat.floor_le ht
  have hb := Nat.lt_floor_add_one t
  have hidx : cell w < 48 := by
    rw [hfloor]
    exact Nat.floor_lt ht |>.mpr (by simpa using ht')
  refine ⟨hidx,?_⟩
  rw [edge,edge,hfloor]
  push_cast
  have ha' := (le_div_iff₀ hd).mp ha
  have hb' := (div_lt_iff₀ hd).mp hb
  change ((Nat.floor t : ℝ) * d ≤ (w-Base.epsCost)*48) at ha'
  change ((w-Base.epsCost)*48 < ((Nat.floor t : ℝ)+1)*d) at hb'
  change Base.epsCost+d*(Nat.floor t:ℝ)/48 ≤ w ∧ w ≤ Base.epsCost+d*((Nat.floor t:ℝ)+1)/48
  constructor <;> linarith only [ha',hb']

def envelope (i : Fin 48) (e : ℝ) : ℝ :=
  let l := edge i
  let r := edge (i.val+1)
  let a := logCap i + e
  let H := capSlack r
  let m := markFloor r
  ((r-l)/l+e) *
    (r*(H/r)^3/(6*m)*(stripeBound l+3*e) +
      2*e*(H^2/(2*m)+H*a)*a/l^2 +
      oddTail a*((H/r)^2/(2*Base.z)+e*H/l^2))

theorem envelope_zero (i : Fin 48) :
    envelope i 0 = 2*boxBudget (edge i) (edge (i.val+1)) (logCap i) := by
  unfold envelope boxBudget
  simp only [add_zero, mul_zero, zero_mul, zero_div]
  ring

theorem envelope_cont (i : Fin 48) : ContinuousAt (envelope i) 0 := by
  let t := fun e : ℝ => logCap i + e
  have ht : Continuous t := continuous_const.add continuous_id
  have hn : 24*(1-t 0^2/30) ≠ 0 := by
    have hb := logCap_bounds i
    have he : t 0 = logCap i := by simp [t]
    rw [he]
    have hp : (logCap i)^2 ≤ (3/2:ℝ)^2 := pow_le_pow_left₀ hb.1 hb.2 _
    have hp' : 0 < 24*(1-(logCap i)^2/30) := by linarith only [hp]
    exact hp'.ne'
  have htail : ContinuousAt (fun e => oddTail (t e)) 0 :=
    (ht.pow 4).continuousAt.div
      (continuousAt_const.mul (continuousAt_const.sub ((ht.pow 2).div_const _).continuousAt)) hn
  let l := edge i
  let r := edge (i.val+1)
  let H := capSlack r
  let m := markFloor r
  have h₁ : ContinuousAt (fun e => (r-l)/l+e) 0 := continuousAt_const.add continuousAt_id
  have h₂ : ContinuousAt (fun e => r*(H/r)^3/(6*m)*(stripeBound l+3*e)) 0 :=
    continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  have h₃ : ContinuousAt (fun e => 2*e*(H^2/(2*m)+H*t e)*t e/l^2) 0 :=
    ((((continuousAt_const.mul continuousAt_id).mul
      (continuousAt_const.add (continuousAt_const.mul ht.continuousAt))).mul ht.continuousAt).div_const _)
  have h₄ : ContinuousAt (fun e => (H/r)^2/(2*Base.z)+e*H/l^2) 0 :=
    continuousAt_const.add ((continuousAt_id.mul continuousAt_const).div_const _)
  exact h₁.mul ((h₂.add h₃).add (htail.mul h₄))

theorem totalEnvelope_cont :
    ContinuousAt (fun e : ℝ => (∑ i : Fin 48, envelope i e) + (20*exp 5)*e) 0 := by
  apply ContinuousAt.add
  · have h (S : Finset (Fin 48)) : ContinuousAt (fun e : ℝ => ∑ i ∈ S, envelope i e) 0 := by
      induction S using Finset.induction_on with
      | empty => simpa using (continuousAt_const (x := (0:ℝ)) (y := (0:ℝ)))
      | insert i S hi ih =>
        simp only [sum_insert hi]
        exact (envelope_cont i).add ih
    exact h Finset.univ
  · exact continuousAt_const.mul continuousAt_id

theorem choose_precision :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/2 ∧
      (∑ i : Fin 48, envelope i e) + (20*exp 5)*e < 2*(312/100000:ℝ) := by
  let f := fun e : ℝ => (∑ i : Fin 48, envelope i e) + (20*exp 5)*e
  have h₀ : f 0 < 2*(312/100000:ℝ) := by
    have h := sum_le_sum (s := (Finset.univ : Finset (Fin 48)))
      (fun i _ => mul_le_mul_of_nonneg_left (boxBudget_le i) (by norm_num : (0:ℝ) ≤ 2))
    have h₁ := boxCaps_sum
    unfold f
    simp only [envelope_zero, mul_zero, add_zero, ← mul_sum] at h ⊢
    linarith only [h,h₁]
  have h := totalEnvelope_cont.continuousWithinAt (s := Set.Ioi (0:ℝ))
  have he := h.tendsto.eventually (eventually_lt_nhds h₀)
  have hsmall := (eventually_le_nhds (show (0:ℝ)<1/2 by norm_num)).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨e,⟨he₁,he₂⟩,he₃⟩ := ((eventually_mem_nhdsWithin.and hsmall).and he).exists
  exact ⟨e,he₁,he₂,he₃⟩

end
end Chen1715.Cost

end PartCostMesh
