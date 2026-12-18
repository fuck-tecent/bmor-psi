import Conjectures.MathEncyclopedia.SumnerTournament.Part033

section
namespace SumnerNeighbour

open Finset

variable {α β : Type*} [DecidableEq β]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def diff (F : α → Finset β) (i j : α) : ℤ := ((F i \ F j).card : ℤ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem diff_sum (U : Finset β) (F : α → Finset β)
    {i : α} (sub : F i ⊆ U) (j : α) :
    diff F i j =
      ∑ x ∈ U, if x ∈ F i then (if x ∈ F j then 0 else (1:ℤ)) else 0 := by
  have h : {x ∈ U | x ∈ F i ∧ x ∉ F j} = F i \ F j := by
    ext x
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => h.2, fun h => ⟨sub h.1, h⟩⟩
  calc
    _ = ∑ x ∈ U, if x ∈ F i ∧ x ∉ F j then (1:ℤ) else 0 := by
      rw [sum_boole, h]
      rfl
    _ = _ := by
      refine sum_congr rfl (fun x _ => ?_)
      by_cases hi : x ∈ F i <;> by_cases hj : x ∈ F j <;> simp [hi,hj]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem point_bound (I : Finset α) (F : α → Finset β) (x : β) :
    4*(∑ i ∈ I, ∑ j ∈ I,
      if x ∈ F i then (if x ∈ F j then 0 else (1:ℤ)) else 0)
      ≤ (I.card : ℤ)*I.card := by
  have h : (∑ j ∈ I, if x ∈ F j then 0 else (1:ℤ)) =
      ((I.filter fun j => x ∉ F j).card : ℤ) := by
    simp_rw [← ite_not (x ∈ F _)]
    rw [sum_boole]
  have c := card_filter_add_card_filter_not (s := I) (fun i => x ∈ F i)
  simp_rw [sum_ite_irrel, h, sum_const_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : (I.card : ℤ) = (I.filter (fun i => x ∈ F i)).card +
      ((I.filter fun i => x ∉ F i).card : ℤ) := by omega
  rw [hc]
  nlinarith [sq_nonneg (((I.filter (fun i => x ∈ F i)).card : ℤ)
    - ((I.filter fun i => x ∉ F i).card : ℤ))]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sum_diff (I : Finset α) (U : Finset β) (F : α → Finset β)
    (sub : ∀ i ∈ I, F i ⊆ U) :
    4*(∑ i ∈ I, ∑ j ∈ I, diff F i j)
      ≤ (U.card:ℤ) * ((I.card:ℤ)*I.card) := by
  have hs : (∑ i ∈ I, ∑ j ∈ I, diff F i j) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ U,
      if x ∈ F i then (if x ∈ F j then 0 else (1:ℤ)) else 0 := by
    refine sum_congr rfl (fun i hi => ?_)
    exact sum_congr rfl (fun j _ => diff_sum U F (sub i hi) j)
  rw [hs, sum_comm_cycle, mul_sum]
  calc
    _ ≤ ∑ _ ∈ U, ((I.card:ℤ)*I.card) :=
      sum_le_sum (fun x _ => point_bound I F x)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair (I : Finset α) (U : Finset β) (F : α → Finset β)
    (sub : ∀ i ∈ I, F i ⊆ U) (size : 2 ≤ I.card) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧
      2*((I.card:ℤ)-1)*(diff F i j + diff F j i) ≤ (U.card:ℤ)*I.card := by
  classical
  by_contra! bad
  have hpos : 0 < (I.card:ℤ)-1 := by omega
  have row (i : α) (hi : i ∈ I) :
      (U.card:ℤ)*I.card < 2*(∑ j ∈ I, (diff F i j + diff F j i)) := by
    have hn : (I.erase i).Nonempty := by
      rw [← card_pos, card_erase_of_mem hi]
      omega
    have hlt : (∑ _ ∈ I.erase i, (U.card:ℤ)*I.card) <
        ∑ j ∈ I.erase i, 2*((I.card:ℤ)-1)*(diff F i j + diff F j i) :=
      sum_lt_sum_of_nonempty hn (fun j hj =>
        bad i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
    have heq := sum_erase_add I (fun j => diff F i j + diff F j i) hi
    have did : diff F i i = 0 := by simp [diff]
    rw [did, zero_add, add_zero] at heq
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, Int.natCast_sub (by omega),
      Int.natCast_one, ← mul_sum, heq] at hlt
    apply (mul_lt_mul_iff_right₀ hpos).mp
    nlinarith only [hlt]
  have hlt : (∑ _ ∈ I, (U.card:ℤ)*I.card) <
      ∑ i ∈ I, 2*(∑ j ∈ I, (diff F i j + diff F j i)) :=
    sum_lt_sum_of_nonempty (card_pos.mp (by omega)) row
  simp_rw [sum_add_distrib] at hlt
  rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib,
    sum_comm (f := fun i j => diff F j i)] at hlt
  nlinarith only [hlt, sum_diff I U F sub]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem split (F : α → Finset β) (i j : α) :
    diff F i j + ((F i ∩ F j).card:ℤ) = (F i).card ∧
    diff F j i + ((F i ∩ F j).card:ℤ) = (F j).card := by
  have hi := card_sdiff_add_card_inter (F i) (F j)
  have hj := card_sdiff_add_card_inter (F j) (F i)
  rw [inter_comm] at hj
  unfold diff
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem overlap (I : Finset α) (U : Finset β) (F : α → Finset β)
    (sub : ∀ i ∈ I, F i ⊆ U) (size : 2 ≤ I.card)
    (D C : ℤ) (lower : ∀ i ∈ I, D ≤ ((F i).card:ℤ))
    (avg : (U.card:ℤ)*I.card < 4*(D-C)*((I.card:ℤ)-1)) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ C < ((F i ∩ F j).card:ℤ) := by
  obtain ⟨i, hi, j, hj, ne, bd⟩ := pair I U F sub size
  refine ⟨i, hi, j, hj, ne, ?_⟩
  by_contra! fail
  have bound : 2*(D-C) ≤ diff F i j + diff F j i := by
    have := split F i j
    have := lower i hi
    have := lower j hj
    omega
  have prod := mul_le_mul_of_nonneg_left bound (show 0 ≤ (I.card:ℤ)-1 by omega)
  nlinarith only [prod, bd, avg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close (I : Finset α) (U : Finset β) (F : α → Finset β)
    (sub : ∀ i ∈ I, F i ⊆ U) (size : 2 ≤ I.card)
    (l m A : ℤ) (width : ∀ i ∈ I, l ≤ ((F i).card:ℤ) ∧ ((F i).card:ℤ) ≤ l+m)
    (avg : (U.card:ℤ)*I.card < (4*A-2*m)*((I.card:ℤ)-1)) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧
      ((F i \ F j).card:ℤ) < A ∧ ((F j \ F i).card:ℤ) < A := by
  obtain ⟨i, hi, j, hj, ne, bd⟩ := pair I U F sub size
  refine ⟨i, hi, j, hj, ne, ?_⟩
  have bound : diff F i j + diff F j i < 2*A-m := by
    by_contra! fail
    have prod := mul_le_mul_of_nonneg_left fail (show 0 ≤ (I.card:ℤ)-1 by omega)
    nlinarith only [prod, bd, avg]
  have hi' := width i hi
  have hj' := width j hj
  have hs := split F i j
  unfold diff at bound hs
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem score_split (R C W : Finset β) (u : β) (hu : u ∈ C)
    (free : u ∉ W) :
    ((W ∩ R).card : ℤ) ≤ C.card-1 + ((W ∩ (R \ C)).card : ℤ) := by
  have hs : W ∩ R ⊆ C.erase u ∪ (W ∩ (R \ C)) := by
    intro x hx
    obtain ⟨hw, hr⟩ := mem_inter.mp hx
    by_cases hc : x ∈ C
    · have hne : x ≠ u := by
        intro he
        exact free (he ▸ hw)
      exact mem_union.mpr (.inl (mem_erase.mpr ⟨hne,hc⟩))
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨hr,hc⟩⟩))
  have le := (card_le_card hs).trans (card_union_le _ _)
  have : 0 < C.card := card_pos.mpr ⟨u,hu⟩
  rw [card_erase_of_mem hu] at le
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem threshold (K M s S h q f A m r : ℤ)
    (sizes : S = K+s) (lo : 3 ≤ K) (major : K ≤ M)
    (rel : 4*S < 5*M) (host : h = 2*S+M) (budget : q ≤ s-2)
    (out : 0 ≤ f) (req : A = M+2*f+3) (width : m = K+q-1-A)
    (pos : 0 ≤ m) (count : S-1 ≤ 2*(r-1+2*f)) :
    2 ≤ r ∧ h*r < (4*A-2*m)*(r-1) := by
  have nr : M+12 ≤ 3*r := by omega
  have margin : 24+12*f ≤ 4*A-h-2*m := by omega
  have n : 2 ≤ r := by omega
  refine ⟨n, ?_⟩
  have t := mul_le_mul_of_nonneg_left margin (show 0 ≤ r by omega)
  nlinarith [mul_nonneg out (show 0 ≤ r-1 by omega)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem complementary
    (R U : Finset β) (F : β → Finset β) (u : β)
    (K M s S h i f P q e J : ℤ)
    (sizes : S = K+s) (lo : 3 ≤ K) (major : K ≤ M) (minor : 2*s < K)
    (rel : 4*S < 5*M) (host : h = 2*S+M) (cardU : (U.card:ℤ) = h)
    (out : 0 ≤ f) (groups : i+f = K-1)
    (basic : P ≤ K-2) (last : q ≤ P) (first : q ≤ max 0 (max (P-s) (s-2)))
    (exceptional : M-q < e) (cap : e ≤ i-2)
    (charge : P+e ≤ K-i+2*J-2)
    (sub : ∀ x ∈ R, F x ⊆ U)
    (orient : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      (y ∈ F x ∧ x ∉ F y) ∨ (x ∈ F y ∧ y ∉ F x))
    (hu : u ∈ R) (free : u ∉ F u)
    (forward : S-1 ≤ 2*((F u ∩ R).card : ℤ))
    (scores : ∀ x ∈ R, ((F x).card : ℤ) < S+q) :
    2*S-2*J ≤ S+1 ∨
    S+e ≤ h-1-(F u).card ∨
    (2*f ≤ ((F u).card:ℤ)-s ∧ i+e ≤ h-2-(F u).card-s) ∨
    (∃ x ∈ R, ∃ W : Finset β, W ⊆ F x ∩ R ∧ 2*f+1 ≤ (W.card:ℤ) ∧
      2*s ≤ ((F x).card:ℤ)-f-1 ∧
      ∀ y ∈ W, i+e ≤ h-2-(F y).card-s-f ∨
        (2*f ≤ ((F y).card:ℤ)-s ∧ i+e ≤ h-2-(F y).card-s)) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ x ∉ F y ∧ ∃ δ : ℤ,
      1 ≤ δ ∧ δ ≤ s ∧ 2*s ≤ ((F x).card:ℤ)-1 ∧
      s+δ ≤ ((F x ∩ F y).card:ℤ) ∧ 2*f ≤ ((F y).card:ℤ)-s ∧
      i+e ≤ h-2-(F y).card-(s-δ)) := by
  let A := M+2*f+3
  let C := R.filter (fun x => s+A ≤ ((F x).card:ℤ))
  have positive : 0 < q := by omega
  have slack : s ≤ M-q := by omega
  by_cases few : 2*S-2*J ≤ S+1
  · exact Or.inl few
  right
  by_cases restore : S+e ≤ h-1-(F u).card
  · exact Or.inl restore
  right
  have su := scores u hu
  have fu : 2*f ≤ ((F u).card:ℤ)-s := by omega
  by_cases replace : i+e ≤ h-2-(F u).card-s
  · exact Or.inl ⟨fu,replace⟩
  right
  have budget : q ≤ s-2 := by omega
  have uc : u ∈ C := by
    apply mem_filter.mpr
    exact ⟨hu, by dsimp [A]; omega⟩
  by_cases many : 2*f+1 ≤ ((F u ∩ (R \ C)).card:ℤ)
  · left
    refine ⟨u, hu, F u ∩ (R \ C), ?_, many, ?_, ?_⟩
    · exact inter_subset_inter (by exact Subset.rfl) sdiff_subset
    · have hc := (mem_filter.mp uc).2
      dsimp [A] at hc
      omega
    · intro y hy
      have hy' := mem_sdiff.mp (mem_inter.mp hy).2
      have low : ((F y).card:ℤ) < s+A := by
        by_contra! high
        exact hy'.2 (mem_filter.mpr ⟨hy'.1,high⟩)
      dsimp [A] at low
      omega
  right
  have rcount : S-1 ≤ 2*((C.card:ℤ)-1+2*f) := by
    have := score_split R C (F u) u uc free
    omega
  let m := K+q-1-A
  have width (x : β) (hx : x ∈ C) :
      s+A ≤ ((F x).card:ℤ) ∧ ((F x).card:ℤ) ≤ s+A+m := by
    obtain ⟨hr, lower⟩ := mem_filter.mp hx
    refine ⟨lower, ?_⟩
    have := scores x hr
    dsimp [m]
    omega
  have nm : 0 ≤ m := by
    have := width u uc
    omega
  obtain ⟨nr, avg⟩ := threshold K M s S h q f A m C.card sizes lo major
    rel host budget out rfl rfl nm rcount
  rw [← cardU] at avg
  have csub (x : β) (hx : x ∈ C) := sub x (mem_filter.mp hx).1
  obtain ⟨x, hx, y, hy, ne, dx, dy⟩ :=
    close C U F csub (by omega) (s+A) m A width avg
  have usePair (a b : β) (ha : a ∈ C) (hb : b ∈ C)
      (db : ((F b \ F a).card:ℤ) < A) :
      ∃ δ : ℤ, 1 ≤ δ ∧ δ ≤ s ∧ 2*s ≤ ((F a).card:ℤ)-1 ∧
        s+δ ≤ ((F a ∩ F b).card:ℤ) ∧ 2*f ≤ ((F b).card:ℤ)-s ∧
        i+e ≤ h-2-(F b).card-(s-δ) := by
    obtain ⟨_, da⟩ := mem_filter.mp ha
    obtain ⟨hr, eb⟩ := mem_filter.mp hb
    have sb := scores b hr
    have common := card_sdiff_add_card_inter (F b) (F a)
    rw [inter_comm] at common
    refine ⟨((F b).card:ℤ)-s-A+1, ?_⟩
    dsimp [A] at da eb db ⊢
    omega
  have xr := (mem_filter.mp hx).1
  have yr := (mem_filter.mp hy).1
  rcases orient x xr y yr ne with edge | edge
  · exact ⟨x, xr, y, yr, edge.1, edge.2, usePair x y hx hy dy⟩
  · exact ⟨y, yr, x, xr, edge.1, edge.2, usePair y x hy hx dx⟩

end SumnerNeighbour
end
