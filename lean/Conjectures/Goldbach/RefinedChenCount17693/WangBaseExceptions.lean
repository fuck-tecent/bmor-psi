import Conjectures.Goldbach.RefinedChenCount17693.WangBaseAllocation
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseDensity
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseTermination

/- SPDX-License-Identifier: Apache-2.0
Adapted by Tazocin from nnzphy, Goldbach-Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/acd786e73c02e7cfeba4e7cda998230a839c7413/lean/Conjectures/Goldbach/PortWangSieveS1BaseCountLowerPremise/Exceptions.lean
Use the compatible Suzuki lemmas alongside the required Chen G3 proof.
-/


section

/-!
The four repair prefixes retain only their last even test. We recover the
weaker square bound at earlier positions from their length and lower cutoff.
-/

noncomputable section
namespace WangS1.Split
open WangSieve

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {i : Fin 4}

def tailBudget (i : Fin 4) : ℝ := (3*repairExp i + 1/10000) + 1/100000

theorem total_budget (i : Fin 4) :
    markExp i + tailBudget i + 1/100000 ≤ 5299/10000 := by
  fin_cases i <;> norm_num [markExp,tailBudget,repairExp]

theorem Room.append {A : ℝ} (h : Room v A xs) (hy : Room v (A - mass v xs) ys) :
    Room v A (xs ++ ys) := by
  induction xs generalizing A with
  | nil => simpa using hy
  | cons x xs ih =>
    rw [Room] at h
    rw [List.cons_append,Room]
    exact ⟨h.1,ih h.2 (hy.mono (by rw [mass_cons]; linarith))⟩

theorem Room.total {A : ℝ} (h : Room v A ys) (ha : 0 ≤ A) : mass v ys ≤ A := by
  induction ys generalizing A with
  | nil => simpa
  | cons x ys ih =>
    rw [Room] at h
    rw [mass_cons]
    linarith [ih h.2 (by linarith [h.1])]

theorem perm_mass (h : xs.Perm ys) : mass v xs = mass v ys := (h.map v).sum_eq

structure Head (v : α → ℝ) (xs : List α) (i : Fin 4) : Prop where
  len : xs.length = badDepth i
  bottom : ∀ j, j < xs.length → 27/1000 ≤ term v xs j
  cap : ∀ j, term v xs j ≤ 9/100
  mono : Antitone (term v xs)
  cost : mass v xs ≤ markExp i
  cut : ∀ j, j+2 = xs.length →
    acc v xs (j+1) + 2*term v xs j ≤ 54633/100000
  large : i = 0 → 5815/100000 ≤ term v xs 5
  east : 2 ≤ i.val → rightBand (27/1000) (term v xs 6) ∧ term v xs 7 ≤ 351/10000

namespace Head
variable (h : Head v xs i)
include h

theorem len_ge : 7 ≤ xs.length := by
  rw [h.len]
  fin_cases i <;> decide

theorem pos (j : ℕ) : 0 ≤ term v xs j := by
  by_cases hj : j < xs.length
  · linarith [h.bottom j hj]
  rw [term_nil (le_of_not_gt hj)]

theorem acc_mono : Monotone (acc v xs) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [acc_succ]
  exact le_add_of_nonneg_right (h.pos j)

theorem acc_cap (j : ℕ) : acc v xs j ≤ j * (9/100 : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [h.cap j]

theorem acc_min {j t : ℕ} (hj : j ≤ t) : (j : ℝ) * term v xs t ≤ acc v xs j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [h.mono (show j ≤ t by omega),ih (by omega)]

theorem square (j : ℕ) : acc v xs j + 2*term v xs j ≤ 54633/100000 := by
  have hlen := h.len_ge
  let n := xs.length - 2
  have he : n+2 = xs.length := by unfold n; omega
  have hc := h.cut _ he
  have hp := h.bottom n (by omega)
  by_cases hj : j < n
  · by_cases hs : j ≤ 4
    · have h4 := h.acc_cap 4
      norm_num at h4
      linarith [h.acc_mono hs,h.cap j]
    have h6 := h.acc_min (t := j) (show 5 ≤ j by omega)
    norm_num at h6
    have hb := h.acc_mono (show j+1 ≤ n by omega)
    rw [acc_succ] at hb hc
    linarith [h.acc_mono (show 5 ≤ j by omega)]
  by_cases ht : j = n
  · subst j
    rw [acc_succ] at hc
    linarith
  by_cases hr : j = n+1
  · subst j
    linarith [h.mono (show n ≤ n+1 by omega)]
  rw [term_nil (by omega : xs.length ≤ j),acc,
    List.take_of_length_le (by omega : xs.length ≤ j)]
  have heq : acc v xs (n+2) = mass v xs := by rw [he,acc,List.take_length]
  rw [acc_succ] at heq
  linarith [h.mono (show n ≤ n+1 by omega)]

theorem room (ys : List α) (hy : Room v (tailBudget i) ys) (ν : ℝ) :
    Room v (left ν + span ν) (xs ++ ys) := by
  apply Room.append
  · exact (room_of_prefix h.square).mono (by rw [level_cost]; norm_num)
  exact hy.mono (by rw [level_cost]; linarith [h.cost,total_budget i])

theorem sixth : term v xs 5 ≤ 8/100 := by
  have he := h.acc_min (j := 5) (t := 5) le_rfl
  norm_num at he
  linarith [h.square 5]

theorem total (hy : Room v (tailBudget i) ys) :
    mass v (xs ++ ys) + 1/100000 ≤ 5299/10000 := by
  have hh : 0 ≤ tailBudget i := by
    unfold tailBudget; linarith [(repairExp_bounds i).1]
  rw [mass_append]
  linarith [hy.total hh,h.cost,total_budget i]

end Head
end WangS1.Split

end
end

section

/-!
The smaller total exponent of a repair allows a second option with only
two factors. In this option the left length plus five times the right
length is also bounded.
-/

noncomputable section
namespace WangS1.Split

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {i : Fin 4} {ν y : ℝ}

def Slender (v : α → ℝ) (ν : ℝ) (xs : List α) : Prop :=
  4399/10000 ≤ ν ∧ ∃ l r : List α, xs.Perm (l++r) ∧
    mass v l ≤ left ν ∧ mass v r ≤ span ν ∧
    mass v l + 1/100000 + 5*mass v r ≤ 19998/10000 - 5*ν/2

def Flexible (v : α → ℝ) (ν : ℝ) (xs : List α) : Prop :=
  Packed v ν xs ∨ Slender v ν xs

def Fits (i : Fin 4) (ν S y : ℝ) : Prop :=
  S - y ≤ left ν ∧ y ≤ span ν ∧
    S + tailBudget i + 1/100000 + 4*y ≤ 19998/10000 - 5*ν/2

theorem cut_two (xs : List α) (j : ℕ) :
    xs.take j ++ ((xs.drop j).take 1 ++ (xs.drop (j+1)).take 1) ++ xs.drop (j+2) = xs := by
  rw [List.append_assoc,List.append_assoc,← List.drop_drop (i := 1) (j := j+1),
    List.take_append_drop,← List.drop_drop,List.take_append_drop,List.take_append_drop]

namespace Head

variable (h : Head v xs i) (hy : Room v (tailBudget i) ys)
    (hn : 453325/1000000 ≤ ν) (hn' : ν ≤ 4785/10000)
include h hy hn hn'

omit hn' in
theorem place {l r : List α} (hp : xs.Perm (l ++ r))
    (hf : Fits i ν (mass v xs) (mass v r)) : Flexible v ν (xs ++ ys) := by
  let U := (19998/10000 - 5*ν/2 - (mass v xs + tailBudget i + 1/100000))/4
  let B := min (span ν) U
  have ha := perm_mass (v := v) hp
  rw [mass_append] at ha
  have hc : mass v xs + tailBudget i + 1/100000 ≤ 5299/10000 :=
    by linarith [h.cost,total_budget i]
  have hL : mass v l ≤ left ν := by linarith [hf.1]
  have hR : mass v r ≤ B := le_min hf.2.1 (by unfold U; linarith [hf.2.2])
  have ht : tailBudget i ≤ (left ν - mass v l) + (B - mass v r) := by
    have he := (long_values hn).1
    have hb : tailBudget i + mass v xs - left ν ≤ B := by
      apply le_min
      · linarith [level_cost ν]
      unfold U
      linarith
    linarith
  obtain ⟨a,b,he,hl,hr⟩ := (hy.mono ht).pack (sub_nonneg.mpr hL) (sub_nonneg.mpr hR)
  have hp' : (xs ++ ys).Perm ((l++a) ++ (r++b)) := by
    refine (hp.append he).trans ?_
    simpa only [List.append_assoc] using (List.perm_append_comm_assoc r a b).append_left l
  right
  refine ⟨by linarith,l++a,r++b,hp',by rw [mass_append]; linarith,?_,?_⟩
  · rw [mass_append]
    linarith [show B ≤ span ν from min_le_left _ _]
  have hb : mass v r + mass v b ≤ U :=
    (show mass v r + mass v b ≤ B by linarith).trans (min_le_right _ _)
  have hb' : 0 ≤ tailBudget i := by
    unfold tailBudget; linarith [(WangSieve.repairExp_bounds i).1]
  have ht' := hy.total hb'
  have he' := perm_mass (v := v) he
  rw [mass_append] at he'
  rw [mass_append,mass_append]
  unfold U at hb
  linarith

omit hn' in
theorem place_middle {l r t : List α} (hx : l++r++t = xs)
    (hf : Fits i ν (mass v xs) (mass v r)) : Flexible v ν (xs ++ ys) := by
  apply h.place hy hn (l := l++t) _ hf
  rw [← hx]
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := r) (l₂ := t)).append_left l

omit hn' in
theorem place_one (j : ℕ) (hf : Fits i ν (mass v xs) (term v xs j)) :
    Flexible v ν (xs ++ ys) :=
  h.place_middle hy hn (cut_one xs j) (by rwa [weight_one])

omit hn' in
theorem place_two (j : ℕ) (hf : Fits i ν (mass v xs) (term v xs j + term v xs (j+1))) :
    Flexible v ν (xs ++ ys) :=
  h.place_middle hy hn (cut_two xs j) (by rwa [mass_append,weight_one,weight_one])

omit hy hn in
theorem fit_small (hl : mass v xs - y ≤ left ν) (hspan : y ≤ span ν)
    (hs : y ≤ 683/10000) : Fits i ν (mass v xs) y :=
  ⟨hl,hspan,by linarith [h.cost,total_budget i]⟩

theorem place_all (hm : mass v xs ≤ left ν) : Flexible v ν (xs ++ ys) := by
  apply h.place hy hn (l := xs) (r := []) (by simp)
  rw [mass_nil]
  exact h.fit_small hn' (by simpa) (span_nonneg (by linarith)) (by norm_num)

end Head

theorem late_binary (h : Head v xs i) (hy : Room v (tailBudget i) ys)
    (hn : 4785/10000 ≤ ν) (hn' : ν ≤ 1/2) :
    Flexible v ν (xs ++ ys) := by
  have he := long_values (show 453325/1000000 ≤ ν by linarith)
  obtain ⟨l,r,hp,hl,hr⟩ := (h.room ys hy ν).pack (by linarith [he.1]) (span_nonneg hn')
  have hh := h.total hy
  rw [perm_mass hp,mass_append] at hh
  exact Or.inr ⟨by linarith,l,r,hp,hl,hr,by linarith [he.2.1]⟩

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
variable {α : Type*} {v : α → ℝ} {xs ys : List α} {i : Fin 4} {ν : ℝ}

namespace Head

variable (h : Head v xs i) (hy : Room v (tailBudget i) ys)
include h hy

theorem early {j : ℕ} (hn : 333/1000 ≤ ν) (hn' : ν ≤ 363/1000)
    (hl : 39/1000 ≤ acc v xs j) (hu : acc v xs j ≤ 9/100) :
    Packed v ν (xs ++ ys) := by
  have ha : 0 ≤ left ν := by unfold left; linarith [(split_cost ν).1]
  have hb : 9/100 ≤ span ν := by unfold span level; linarith [(split_cost ν).2]
  have hroom := h.room ys hy ν
  have he : [] ++ [] ++ xs.take j ++ (xs.drop j ++ ys) = xs ++ ys := by
    simp [←List.append_assoc]
  rw [← he] at hroom ⊢
  have hh := reserve (ν := ν) (y := acc v xs j) hroom (by simpa)
    (by rw [mass_nil]; linarith) le_rfl (Or.inl le_rfl)
  exact hh.hidden (shortPlan hn (by linarith) (Or.inl ⟨hn',hl,hu⟩))

theorem short (hn : 333/1000 ≤ ν) (hn' : ν ≤ 372/1000) :
    Packed v ν (xs ++ ys) := by
  have hlen := h.len_ge
  rcases le_total ν (363/1000) with he | he
  · by_cases h₀ : 39/1000 ≤ term v xs 0
    · exact h.early hy (j := 1) hn he (by simpa [acc_succ])
        (by simpa [acc_succ] using h.cap 0)
    apply h.early hy (j := 2) hn he
    · rw [acc_succ,acc_succ,acc_zero]
      linarith [h.bottom 0 (by omega),h.bottom 1 (by omega)]
    rw [acc_succ,acc_succ,acc_zero]
    linarith [h.mono (show 0 ≤ (1:ℕ) by decide)]
  have ha : mass v (xs.take 4) ≤ left ν := by
    change acc v xs 4 ≤ _
    unfold left
    linarith [h.acc_cap 4,(split_cost ν).1]
  have hb : mass v ((xs.drop 4).take 1) ≤ span ν - term v xs 5 := by
    rw [weight_one]
    unfold span level
    linarith [(split_cost ν).2,h.cap 4,h.sixth]
  have hroom := h.room ys hy ν
  have heq : xs.take 4 ++ (xs.drop 4).take 1 ++ (xs.drop 5).take 1 ++
      (xs.drop 6 ++ ys) = xs ++ ys := by
    rw [← List.append_assoc,List.append_assoc (xs.take 4 ++ _),← List.drop_drop
      (i := 1) (j := 5),List.take_append_drop,cut_one xs 4]
  rw [← heq] at hroom ⊢
  have hh := reserve hroom ha hb (weight_one (v := v) (xs := xs) 5).le
    (Or.inl (weight_one _).ge)
  exact hh.hidden (shortPlan hn hn' (Or.inr
    ⟨he,by linarith [h.bottom 5 (by omega)],h.sixth⟩))

end Head
end WangS1.Split

end
end

section

/-! Only the six largest entries of the second seven-prime region require
a choice between the two tests. -/

noncomputable section
namespace WangS1.Split
open WangSieve
variable {α : Type*} {v : α → ℝ} {xs ys : List α} {i : Fin 4} {ν : ℝ}

theorem acc_last {n : ℕ} (hn : xs.length = n) : acc v xs n = mass v xs := by
  rw [← hn,acc,List.take_length]

namespace Head

variable (h : Head v xs i) (hy : Room v (tailBudget i) ys)
    (hn : 453325/1000000 ≤ ν) (hn' : ν ≤ 4785/10000)
include h hy hn hn'

theorem seven (h7 : xs.length = 7) (h6 : acc v xs 6 ≤ left ν) :
    Flexible v ν (xs ++ ys) := by
  by_cases hS : mass v xs ≤ left ν
  · exact h.place_all hy hn hn' hS
  have hm := h.acc_min (t := 6) (j := 6) le_rfl
  norm_num at hm
  have ht := h.square 6
  have hx := acc_last (v := v) h7
  rw [acc_succ] at hx
  exact h.place_one hy hn 6 (h.fit_small hn' (by linarith)
    (by linarith [level_cost ν]) (by linarith))

theorem west (hi : i = 1) (h6 : left ν < acc v xs 6) :
    Flexible v ν (xs ++ ys) := by
  have h7 : xs.length = 7 := h.len.trans (by rw [hi]; rfl)
  have hx := (long_values hn).1
  have hs := (long_values hn).2.1
  have hc := h.cut 5 h7.symm
  have h5 := h.bottom 5 (by omega)
  by_cases he : term v xs 5 ≤ ν/2 - 185975/1000000
  · have hd := directT hn (h.pos 5) (by linarith) (by linarith) he
    have hm : mass v (xs.take 5) ≤ left ν := by
      change acc v xs 5 ≤ _
      linarith [h.acc_cap 5]
    have hr := h.room ys hy ν
    rw [← cut_one xs 5,List.append_assoc (xs.take 5 ++ _)] at hr ⊢
    left
    exact reserve_sub hr hm (by rwa [weight_one])
  have h4 := h.acc_cap 4
  have hM := h.acc_min (t := 4) (j := 4) le_rfl
  norm_num at h4 hM
  have hm := h.mono (show 5 ≤ (6:ℕ) by decide)
  have hδ : tailBudget i = 1421/100000 := by rw [hi]; norm_num [tailBudget,repairExp]
  have ht := acc_last (v := v) h7
  rw [acc_succ] at ht
  have ha := acc_succ (v := v) (xs := xs) 4
  have hb := acc_succ (v := v) (xs := xs) 5
  apply h.place_one hy hn 4
  refine ⟨?_,?_,?_⟩
  · linarith only [hn,h6,hx,ht,hc,ha,hb,h4,hm]
  · linarith only [hs,hx,hc,ha,hb,h6,hM,h5,he]
  linarith only [hδ,hx,hc,h6,he,hM,ha,hb,hm,ht]

omit hn hn' in
theorem direct_at {j : ℕ} (hm : acc v xs j ≤ left ν)
    (hd : Direct ν (term v xs j)) : Flexible v ν (xs ++ ys) := by
  have hr := h.room ys hy ν
  rw [← cut_one xs j,List.append_assoc (xs.take j ++ _)] at hr ⊢
  left
  exact reserve_sub hr hm (by rwa [weight_one])

theorem east_place (hi : 2 ≤ i.val) : Flexible v ν (xs ++ ys) := by
  have hlen : 9 ≤ xs.length := by
    rw [h.len]
    unfold badDepth
    split_ifs <;> omega
  let j := xs.length - 2
  have hj : j+2 = xs.length := by unfold j; omega
  have hc := h.cut j hj
  rw [acc_succ] at hc
  have hj' := h.bottom j (by omega)
  have h7 : acc v xs 7 ≤ 46533/100000 := by
    linarith [h.acc_mono (show 7 ≤ j by omega)]
  have h6 := h.bottom 6 (by omega)
  have ht := acc_succ (v := v) (xs := xs) 6
  have hx := (long_values hn).1
  have hs := (long_values hn).2.1
  obtain ⟨hr,h8⟩ := h.east hi
  by_cases he : acc v xs 7 ≤ left ν
  · have hh := h.bottom 7 (by omega)
    exact h.direct_at hy he (directT hn (h.pos 7) (by linarith)
      (by linarith) (by linarith))
  refine h.direct_at hy (j := 6) (by linarith) ?_
  rcases hr with ⟨_,hb⟩ | ⟨hb,_⟩
  · exact directT hn (h.pos 6) (by linarith) (by linarith) (by linarith)
  have hm := h.acc_min (t := 6) (j := 6) le_rfl
  norm_num at hm
  exact directW hn (h.pos 6) (by linarith) (by linarith) (by linarith)

end Head

theorem repair_pack (h : Head v xs i) (hy : Room v (tailBudget i) ys)
    (hn : 333/1000 ≤ ν) (hn' : ν ≤ 1/2) :
    Flexible v ν (xs ++ ys) := by
  rcases le_total ν (372/1000) with ha | ha
  · exact Or.inl (h.short hy hn ha)
  rcases le_total ν (453325/1000000) with hb | hb
  · exact Or.inl (reserve_zero (h.room ys hy ν)
      (by unfold left; linarith [(split_cost ν).1]) (mediumPlan ha hb))
  rcases le_total ν (4785/10000) with hc | hc
  · fin_cases i
    · have h7 : xs.length = 7 := h.len
      exact h.seven hy hb hc h7 (by
        linarith [h.cut 5 h7.symm,h.large rfl,(long_values hb).1])
    · rcases le_or_gt (acc v xs 6) (left ν) with hs | hs
      · exact h.seven hy hb hc h.len hs
      exact h.west hy hb hc rfl hs
    · exact h.east_place hy hb hc (by decide)
    exact h.east_place hy hb hc (by decide)
  exact late_binary h hy hc hn'

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
open Finset WangSieve Dyadic2k.RI

section Map
variable {α β : Type*} {v : α → ℝ} {g : β → ℝ} {f : α → β} {xs : List α}
  {i : Fin 4} {A : ℝ}

theorem term_map (he : g ∘ f = v) (j : ℕ) :
    term g (xs.map f) j = term v xs j := by
  subst v
  simp [term]

theorem Head.map (h : Head v xs i) (he : g ∘ f = v) :
    Head g (xs.map f) i := by
  refine ⟨by simpa using h.len,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [term_map he]
    exact h.bottom _ (by simpa using hj)
  · simp only [term_map he]; exact h.cap
  · intro a b hab
    rw [term_map he,term_map he]
    exact h.mono hab
  · simpa [mass,he] using h.cost
  · intro j hj
    rw [term_map he]
    simpa [acc,mass,he] using h.cut j (by simpa using hj)
  · simp only [term_map he]; exact h.large
  simp only [term_map he]; exact h.east

theorem Room.map (h : Room v A xs) (he : g ∘ f = v) :
    Room g A (xs.map f) := by
  subst v
  induction xs generalizing A with
  | nil => trivial
  | cons x xs ih =>
    rw [Room] at h
    rw [List.map_cons,Room]
    exact ⟨h.1,ih h.2⟩
end Map

variable {r k : ℕ} {x : Fin r → ℕ} {i : Fin 4}

theorem full_set (x : Fin r → ℕ) : topSet x r = tuplePrimes x := by
  have he : initial r r = univ := by ext j; simp [mem_initial]
  rw [topSet,he,tuplePrimes]

theorem top_cut (hx : StrictAnti x) {j : ℕ} (hj : j+1 < r)
    (hc : evenCut k (topSet x (j+2))) :
    acc (fun t => bin k (x t)) (List.finRange r) (j+1) +
      2*term (fun t => bin k (x t)) (List.finRange r) j ≤ 54633/100000 := by
  obtain ⟨p,q,hp,hh⟩ := hc
  obtain ⟨rfl,rfl⟩ := finalPair_unique (top_pair hx hj) hp
  rw [top_erase hx hj,top_sum hx hj.le] at hh
  rw [term_fin (show j < r by omega)]
  exact hh

theorem head_of_bad (hx : StrictAnti x) (hb : bad k i (tuplePrimes x)) :
    Head (fun t => bin k (x t)) (List.finRange r) i := by
  let v (t : Fin r) := bin k (x t)
  let F := List.finRange r
  have hl : r = badDepth i := by
    have hh := hb.1
    rw [← full_set,top_card hx le_rfl] at hh
    exact hh
  have hm (j : Fin r) : x j ∈ tuplePrimes x := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have hp (j : ℕ) (hj : j < r) : 27/1000 ≤ term v F j := by
    rw [term_fin hj]
    exact bad_bin_min hb (hm _)
  have hn (j : ℕ) : 0 ≤ term v F j := by
    by_cases hj : j < r
    · linarith [hp j hj]
    rw [term_out (le_of_not_gt hj)]
  have hc (j : ℕ) (hj : j+2 = r) : acc v F (j+1) + 2*term v F j ≤ 54633/100000 :=
    top_cut hx (by omega) (by rw [hj,full_set]; exact hb.2.2.1)
  refine ⟨by simpa using hl,fun j hj => hp j (by simpa using hj),?_,?_,?_,
    fun j hj => hc j (by simpa using hj),?_,?_⟩
  · intro j
    by_cases hj : j < r
    · rw [term_fin hj]; exact bin_le _ _
    rw [term_out (le_of_not_gt hj)]; norm_num
  · intro a b hab
    by_cases hj : b < r
    · rw [term_fin hj,term_fin (hab.trans_lt hj)]
      exact Split.bin_mono _ (hx.antitone hab)
    rw [term_out (le_of_not_gt hj)]
    exact hn a
  · have h := bad_bin_le hb
    rw [← full_set,top_sum hx le_rfl,acc,List.take_of_length_le (by simp)] at h
    exact h
  · intro hi
    subst i
    change r = 7 at hl
    rw [term_fin (by omega : 5 < r)]
    exact (show largeSeven k (tuplePrimes x) from hb.2.2.2) _ (hm _) |>.1
  intro hi
  have he := hb.2.2.2
  rw [← full_set] at he
  rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
  · change r = 9 at hl
    rw [show topSet x r = topSet x 9 from congrArg (topSet x) hl] at he
    change rightNine k (topSet x 9) at he
    obtain ⟨p,q,hpair,_,hall,_,hu,_⟩ := he
    have h8 : 8 < r := by omega
    have h7 : 7 < r := by omega
    obtain ⟨rfl,rfl⟩ := finalPair_unique (top_pair (i := 7) hx h8) hpair
    rw [top_erase hx h8,top_erase hx h7] at hall
    refine ⟨?_,?_⟩
    · rcases (forall_top h7.le).mp hall 6 (by decide) with hh | hh
      · exact Or.inl ⟨by linarith [hh.1],hh.2⟩
      exact Or.inr hh
    rw [term_fin h7]
    linarith
  change r = 11 at hl
  have hs := (forall_top (P := rightBand (27/1000)) (x := x) (k := k)
    (show r ≤ r from le_rfl)).mp he
  refine ⟨hs 6 (by omega),?_⟩
  rcases hs 7 (by omega) with hh | hh
  · exact hh.2
  have h7 : 581/10000 ≤ term v F 7 := hh.1
  have ha (j : ℕ) (hj : j ≤ 7) : (j:ℝ) * (581/10000) ≤ acc v F j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht : term v F 7 ≤ term v F j := by
        rw [term_fin (show 7 < r by omega),term_fin (show j < r by omega)]
        exact Split.bin_mono _ (hx.antitone (show j ≤ 7 by omega))
      rw [acc_succ,Nat.cast_succ]
      linarith [ih (by omega)]
  have hc' := hc 9 hl.symm
  rw [acc_succ,acc_succ,acc_succ] at hc'
  have h₀ := ha 7 le_rfl
  norm_num at h₀
  change term v F 7 ≤ _
  linarith [hp 8 (by omega),hp 9 (by omega)]

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
open Finset Dyadic2k.RI WangSieve
open scoped Classical

variable {r k D : ℕ} {v : Fin r → ℝ} {x j : Fin r → ℕ} {i : Fin 4} {P : Finset ℕ}

theorem upper_room {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ j, 0 ≤ term v (List.finRange r) j)
    (hm : Antitone (term v (List.finRange r)))
    (hc : ∀ j, j < r → Even j →
      acc v (List.finRange r) j + 3*term v (List.finRange r) j ≤ A) :
    Room v A (List.finRange r) := by
  apply room_of_prefix
  intro j
  induction j with
  | zero =>
    rw [acc_zero]
    by_cases h : 0 < r
    · have hh := hc 0 h (by decide)
      rw [acc_zero] at hh
      linarith [hp 0]
    rw [term_out (le_of_not_gt h)]
    simpa
  | succ j ih =>
    by_cases hj : j+1 < r
    · by_cases h : Even (j+1)
      · linarith [hc _ hj h,hp (j+1)]
      have he : Even j := by rw [Nat.even_add_one] at h; exact of_not_not h
      rw [acc_succ]
      linarith [hc _ (by omega) he,hm (Nat.le_succ j)]
    rw [term_out (le_of_not_gt hj),acc_succ]
    linarith [hp j]

theorem repair_room (hk : (r+2)*100000 ≤ k) (hp : ∀ t, 0 < x t)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(3*repairExp i + 1/10000))
    (h : tupleRosserCut D true x) :
    Room (fun t => bin k (x t)) (tailBudget i) (List.finRange r) := by
  have hpos (a : ℕ) : 0 ≤ term (fun t => bin k (x t)) (List.finRange r) a := by
    by_cases ha : a < r
    · rw [term_fin ha]; exact bin_nonneg _ _
    rw [term_out (le_of_not_gt ha)]
  refine upper_room (by unfold tailBudget; linarith [(repairExp_bounds i).1]) hpos ?_ ?_
  · intro a b hab
    by_cases hb : b < r
    · rw [term_fin hb,term_fin (hab.trans_lt hb)]
      exact Split.bin_mono k (h.1.antitone hab)
    rw [term_out (le_of_not_gt hb)]
    exact hpos a
  intro a ha he
  let t : Fin r := ⟨a,ha⟩
  have ht := h.2.2 t (by simpa [t,Nat.even_add_one])
  have hs : Iic t = initial r (a+1) := by
    ext s
    rw [mem_Iic,mem_initial]
    exact (Nat.lt_succ_iff (m := s.val) (n := a)).symm
  rw [hs] at ht
  have hh := prefix_log_bound hk hp hD _ _ ht
  rw [← acc_fin (show a+1 ≤ r by omega),acc_succ,term_fin ha] at hh
  rw [term_fin ha]
  change acc _ _ _ + 3 * bin k (x t) ≤ _
  unfold tailBudget
  linarith

theorem room_box (hk : (r+2)*100000 ≤ k) (hP : ∀ p ∈ P, p.Prime)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(3*repairExp i + 1/10000))
    (hj : j ∈ boxProfiles P (2^k) r D true) :
    Room (fun t => tagWeight k (j t)) (tailBudget i) (List.finRange r) := by
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hj).2
  rw [← weight_eq hx]
  exact repair_room hk (fun t => (hP _ (mem_filter.mp (Fintype.mem_piFinset.mp hx t)).1).pos)
    hD ht

end WangS1.Split

end
end
