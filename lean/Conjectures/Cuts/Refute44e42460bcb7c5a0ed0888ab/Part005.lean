import Mathlib
import Conjectures.Cuts.Refute44e42460bcb7c5a0ed0888ab.Part004

/- Vendored from the open-math-agents registry (Apache-2.0): github.com/lefttosolve2/open-math-agents
   file proofs/Erdos713.erdos_713.parts.i.lean, PR 266490 by jsk1004ha (head 894b82023a149da3f5fe50ded2ecc17828eb83ea,
   merged into main as 349cb6593b810f34beb1ed69f1a1ff8c1073db11 on 2026-12-12). Mathematics: Wang and Zhao,
   A Turan number with no asymptotic leading coefficient, hexagonmath 2612.00389; Janzer and Sudakov, Forum Math Sigma 12 (2024).
   Changes: comments removed, the final wrapper over the upstream statement removed, a few identifiers renamed for the
   static guard, split into parts. -/

section

open SimpleGraph Finset Function
open scoped Classical BigOperators
noncomputable section
namespace Long713

variable {V : Type*} {S : RevRows V} {G : SimpleGraph V} (D : RevDecoration S G)

set_option maxRecDepth 100000 in
lemma revPair_equal (hf : H.Free G) (p : RevIndex V) (x y : V)
    (hx : revEncoded S (revClean D) p x) (hy : revEncoded S (revClean D) p y)
    (hxy : revApart D (revVertex S p x) (revVertex S p y))
    (hyx : revApart D (revVertex S p y) (revVertex S p x)) :
    revLabel S (revVertex S p x) 255 = revLabel S (revVertex S p y) 255 := by
  by_contra hne
  let a : Fin 2 → Fin 256 → V := ![revVertex S p x, revVertex S p y]
  let f (j : Fin 2) := revLabel S (a j)
  let u (j : Fin 2) := revWits D (a j)
  have hc (j : Fin 2) : revClean D (a j) := by
    fin_cases j
    · exact hx.1
    · exact hy.1
  have hi : RingInjective a f u := by
    apply ringInjective_of_symbols
    · exact fun j => (hc j).2
    · intro j j' hj i r i' r' hr
      fin_cases j <;> fin_cases j'
      · exact False.elim (hj rfl)
      · exact hxy ((i,r),(i',r')) hr
      · exact hyx ((i,r),(i',r')) hr
      · exact False.elim (hj rfl)
    · intro i
      constructor
      · intro he
        by_contra hh
        have hi : i = 255 := Fin.ext (by change i.val = 255; omega)
        subst i
        exact hne he
      · intro hi
        exact (hx.2 i hi).trans (hy.2 i hi).symm
  exact hf (rings_copy G a f u hi fun j i k => D.adj _ _ ((hc j).1 i) k)

set_option maxRecDepth 100000 in
lemma revPair_hit (hf : H.Free G) (p : RevIndex V) (x y : V)
    (hx : revEncoded S (revClean D) p x) (hy : revEncoded S (revClean D) p y)
    (hxy : revApart D (revVertex S p x) (revVertex S p y))
    (hyx : revApart D (revVertex S p y) (revVertex S p x)) :
    revHit S (revPath S p 255) (S.M x (revPath S p 255 x)) y := by
  obtain ⟨_,ex⟩ := revClosing S p x hx.1.1
  obtain ⟨hv,ey⟩ := revClosing S p y hy.1.1
  exact ⟨hv, ey.trans ((revPair_equal D hf p x y hx hy hxy hyx).symm.trans ex.symm)⟩

variable [Fintype V] [DecidableEq V] [Nonempty V]

omit [DecidableEq V] [Nonempty V] in
set_option maxRecDepth 100000 in
lemma revTwoStarts_prod (P : Equiv.Perm V) :
    revTwoStarts S P = 𝔼 t : V × V, revFail (revHit S P (S.M t.1 (P t.1)) t.2) := by
  rw [revMean_prod]
  rfl

set_option maxRecDepth 100000 in
lemma revTwoStarts_bound (hf : H.Free G) (d : ℕ) (hd : ∀ t, G.degree t ≤ d)
    (p : RevIndex V) :
    revTwoStarts S (revPath S p 255) ≤
      2 * (𝔼 x, revFail (revEncoded S (revClean D) p x)) + 2097152 * revCrowd V d := by
  let ok := revEncoded S (revClean D) p
  let safe (x y : V) := revValid S (revVertex S p y) →
    revApart D (revVertex S p x) (revVertex S p y)
  have alone : (𝔼 t : V × V, revFail (ok t.1 ∧ ok t.2)) ≤ 2 * (𝔼 x, revFail (ok x)) := by
    apply (revMean_union (p := fun t : V × V => ok t.1) (q := fun t => ok t.2)
      (fun _ => And.intro)).trans
    simp only [revMean_prod, Fintype.expect_const, two_mul]
    exact le_rfl
  have side : (𝔼 x, 𝔼 y, revFail (safe x y)) ≤ 1048576 * revCrowd V d :=
    expect_le univ_nonempty fun x _ => revApart_bound D d hd p (revVertex S p x)
  have both : (𝔼 t : V × V, revFail (safe t.1 t.2 ∧ safe t.2 t.1)) ≤
      2097152 * revCrowd V d := by
    apply (revMean_union (p := fun t : V × V => safe t.1 t.2)
      (q := fun t => safe t.2 t.1) (fun _ => And.intro)).trans
    rw [revMean_prod, revMean_prod, expect_comm _ _ (fun x y => revFail (safe y x))]
    linarith only [side]
  rw [revTwoStarts_prod]
  refine (revMean_union (p := fun t : V × V => ok t.1 ∧ ok t.2)
    (q := fun t => safe t.1 t.2 ∧ safe t.2 t.1) (fun t ht hu => ?_)).trans
    (add_le_add alone both)
  exact revPair_hit D hf p _ _ ht.1 ht.2 (hu.1 ht.2.1.1) (hu.2 ht.1.1.1)

omit [DecidableEq V] [Nonempty V] in
set_option maxRecDepth 100000 in
lemma revMean_paths :
    revConcentration S (revInternal S) = 𝔼 p, revTwoStarts S (revPath S p 255) := by
  unfold revConcentration
  rw [revMean_prod]
  apply expect_congr rfl
  intro w _
  rw [revMean_prod]
  apply expect_congr rfl
  intro c _
  apply expect_congr rfl
  intro b _
  rw [revPath_end]

include D in
set_option maxRecDepth 100000 in
theorem revDecoration_bound (hf : H.Free G) (d : ℕ) (hd : ∀ t, G.degree t ≤ d) :
    revConcentration S (revInternal S) ≤
      512 * revMissing S + 4194304 * revCrowd V d := by
  have hc := (revPath_transfer S (revClean D) (fun _ ha => ha.1)).trans
    (revClean_bound D d hd)
  rw [revMean_paths]
  apply (expect_le_expect (s := univ) (fun p _ => revTwoStarts_bound D hf d hd p)).trans
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  linarith only [hc]

section Graph
variable {X : Type} [Fintype X] [DecidableEq X] (F : SimpleGraph X)

set_option maxRecDepth 100000 in
lemma revWitness_exists (x y : X) :
    ∃ w : Fin 2 → X, (steinerRows F).good x y →
      w 0 ≠ w 1 ∧ ∀ k, F.Adj x (w k) ∧ F.Adj y (w k) ∧
        F.Adj ((steinerRows F).M x y) (w k) := by
  by_cases h : (steinerRows F).good x y
  · have hg := (steinerRows_good F).mp h
    obtain ⟨u,v,ho⟩ := hg.allowed.first.exists_opposite
    refine ⟨![u,v], fun _ => ⟨ho.uv, ?_⟩⟩
    intro k
    have he : (![u,v] : Fin 2 → X) k ∈ common F x y := by
      fin_cases k
      · exact ho.left
      · exact ho.right
    obtain ⟨hx,hy⟩ := mem_common.mp he
    exact ⟨hx,hy,hg.sees hx hy⟩
  · exact ⟨fun _ => x, fun e => False.elim (h e)⟩

set_option maxRecDepth 100000 in
def revSteinerDecoration : RevDecoration (steinerRows F) F := by
  choose w hw using revWitness_exists F
  exact ⟨w, fun _ _ h => ((steinerRows_good F).mp h).xy,
    fun x y h => (hw x y h).1, fun x y h => (hw x y h).2⟩

set_option maxRecDepth 100000 in
theorem revConcentration_bound [Nonempty X] (hf : H.Free F)
    (d : ℕ) (hd : ∀ t, F.degree t ≤ d) :
    revConcentration (steinerRows F) (revInternal (steinerRows F)) ≤
      512 * revMissing (steinerRows F) + 4194304 * revCrowd X d :=
  revDecoration_bound (revSteinerDecoration F) hf d hd

end Graph
end Long713
end

end

section

namespace Long713
open Finset
open scoped Classical

section
variable {A : Type*} [DecidableEq A]

set_option maxRecDepth 100000 in
private def cosetLoss (X Y : Finset A) (f : A → A) : ℕ :=
  (X.filter fun x => f x ∉ Y).card

set_option maxRecDepth 100000 in
private lemma cosetLoss_comp (X Y Z : Finset A) (f g : A → A)
    (hf : Function.Injective f) :
    cosetLoss X Z (fun x => g (f x)) ≤ cosetLoss X Y f + cosetLoss Y Z g := by
  let W := X.filter fun x => g (f x) ∉ Z
  have h₁ : (W.filter fun x => f x ∈ Y).card ≤ cosetLoss Y Z g := by
    apply card_le_card_of_injOn f _ hf.injOn
    intro x hx
    obtain ⟨hw, hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy, (mem_filter.mp hw).2⟩
  have h₂ : (W.filter fun x => f x ∉ Y).card ≤ cosetLoss X Y f :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have h₃ := card_filter_add_card_filter_not (s := W) (fun x => f x ∈ Y)
  change W.card ≤ _
  omega

set_option maxRecDepth 100000 in
private lemma cosetLoss_id (X Y : Finset A) :
    cosetLoss X Y id = (X \ Y).card := by
  rw [sdiff_eq_filter]
  rfl

variable [AddCommGroup A]

set_option maxRecDepth 100000 in
private lemma cosetLoss_rows (B : Finset A) (g : A) :
    ((B ×ˢ B).filter fun p => g - p.1 - p.2 ∉ B).card =
      ∑ a ∈ B, cosetLoss B B (fun x => g - a - x) := by
  simp only [cosetLoss, card_filter, sum_product]

set_option maxRecDepth 100000 in
private lemma coset_good_rows (B : Finset A) (g : A) (k : ℕ) (hB : B.Nonempty)
    (hbad : k^2 * ((B ×ˢ B).filter fun p => g - p.1 - p.2 ∉ B).card ≤ B.card^2) :
    ∃ T : Finset A, T ⊆ B ∧ k * (B \ T).card ≤ B.card ∧
      ∀ a ∈ T, k * cosetLoss B B (fun x => g - a - x) ≤ B.card := by
  let r := fun a => cosetLoss B B (fun x => g - a - x)
  let T := B.filter fun a => k * r a ≤ B.card
  refine ⟨T, filter_subset _ _, ?_, fun _ ha => (mem_filter.mp ha).2⟩
  have hs : (B \ T).card * B.card ≤ k * ∑ a ∈ B, r a := by
    calc
      _ = ∑ _a ∈ B \ T, B.card := by simp
      _ ≤ ∑ a ∈ B \ T, k * r a := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hb, ht⟩ := mem_sdiff.mp ha
        exact le_of_not_ge fun he => ht (mem_filter.mpr ⟨hb, he⟩)
      _ ≤ ∑ a ∈ B, k * r a := sum_le_sum_of_subset sdiff_subset
      _ = _ := (mul_sum _ _ _).symm
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hB)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left k hs).trans
  rw [cosetLoss_rows, pow_two, pow_two, mul_assoc] at hbad
  exact hbad

set_option maxRecDepth 100000 in
private lemma coset_difference_loss (B T : Finset A) (g : A) (k : ℕ)
    (good : ∀ a ∈ T, k * cosetLoss B B (fun x => g - a - x) ≤ B.card)
    {a b : A} (ha : a ∈ T) (hb : b ∈ T) :
    k * cosetLoss B B (fun x => x + (a - b)) ≤ 2 * B.card := by
  have h := cosetLoss_comp B B B (fun x => g - a - x) (fun x => g - b - x)
    sub_right_injective
  rw [show (fun x => g - b - (g - a - x)) = fun x => x + (a - b) by
    funext x; abel] at h
  apply (Nat.mul_le_mul_left k h).trans
  rw [mul_add, two_mul]
  exact Nat.add_le_add (good _ ha) (good _ hb)

set_option maxRecDepth 100000 in
private lemma coset_shift_difference (B T : Finset A) (k : ℕ)
    (hB : B.Nonempty) (hk : 7 ≤ k) (hT : T ⊆ B)
    (loss : k * (B \ T).card ≤ B.card) (j : A)
    (hj : k * cosetLoss B B (fun x => x + j) ≤ 4 * B.card) :
    ∃ a ∈ T, ∃ b ∈ T, j = a - b := by
  have h := cosetLoss_comp B B T (fun x => x + j) id (add_left_injective _)
  rw [cosetLoss_id] at h
  have hh := Nat.mul_le_mul_left k h
  rw [mul_add] at hh
  by_contra! hn
  have ht : T.card ≤ cosetLoss B T (fun x => id (x + j)) := by
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨hT hx, fun hy => ?_⟩
    exact hn (x + j) hy x hx (by abel)
  have he := congrArg (fun m : ℕ => k * m) (card_sdiff_add_card_eq_card hT)
  simp only [mul_add] at he
  have := Nat.mul_le_mul_left k ht
  have := Nat.mul_le_mul_right B.card hk
  have := card_pos.mpr hB
  omega

set_option maxRecDepth 100000 in
private lemma coset_differences (B T : Finset A) (g : A) (k : ℕ)
    (hB : B.Nonempty) (hk : 7 ≤ k) (hT : T ⊆ B)
    (loss : k * (B \ T).card ≤ B.card)
    (good : ∀ a ∈ T, k * cosetLoss B B (fun x => g - a - x) ≤ B.card)
    {a₀ : A} (h₀ : a₀ ∈ T) :
    ∃ (J : AddSubgroup A) (U : Finset A), (∀ j, j ∈ U ↔ j ∈ J) ∧
      Nat.card J = U.card ∧ (∀ a ∈ T, a - a₀ ∈ U) ∧
      ∀ j ∈ U, k * cosetLoss B B (fun x => x + j) ≤ 2 * B.card := by
  let U := (T ×ˢ T).image fun p => p.1 - p.2
  have mem (j : A) : j ∈ U ↔ ∃ a ∈ T, ∃ b ∈ T, j = a - b := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩, ht, he⟩ := mem_image.mp h
      exact ⟨a, (mem_product.mp ht).1, b, (mem_product.mp ht).2, he.symm⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩
  have small (i : A) (hi : i ∈ U) :
      k * cosetLoss B B (fun x => x + i) ≤ 2 * B.card := by
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem i).mp hi
    exact coset_difference_loss B T g k good ha hb
  have closed (i j : A) (hi : i ∈ U) (hj : j ∈ U) : i+j ∈ U := by
    apply (mem _).mpr
    apply coset_shift_difference B T k hB hk hT loss
    have h := cosetLoss_comp B B B (fun x => x + i) (fun x => x + j)
      (add_left_injective i)
    simp only [add_assoc] at h
    apply (Nat.mul_le_mul_left k h).trans
    rw [mul_add]
    have := small i hi
    have := small j hj
    omega
  let J : AddSubgroup A :=
    { carrier := ↑U
      zero_mem' := (mem 0).mpr ⟨a₀,h₀,a₀,h₀,(sub_self a₀).symm⟩, add_mem' := fun {i j} hi hj => closed i j hi hj
      neg_mem' := by
        intro i hi
        obtain ⟨a, ha, b, hb, rfl⟩ := (mem i).mp hi
        exact (mem _).mpr ⟨b,hb,a,ha,by abel⟩ }
  exact ⟨J, U, fun _ => Iff.rfl, Nat.card_eq_finsetCard U,
    fun a ha => (mem _).mpr ⟨a,ha,a₀,h₀,rfl⟩, small⟩

set_option maxRecDepth 100000 in
private lemma coset_shifts_upper (B U : Finset A) (k : ℕ) (hB : B.Nonempty)
    (small : ∀ j ∈ U, k * cosetLoss B B (fun x => x + j) ≤ 2 * B.card) :
    (k-2) * U.card ≤ k * B.card := by
  let P := (U ×ˢ B).filter fun p => p.2 + p.1 ∈ B
  have hP : P.card ≤ (B ×ˢ B).card := by
    apply card_le_card_of_injOn (fun p => (p.2 + p.1, p.2))
    · intro p hp
      obtain ⟨h, hh⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨hh, (mem_product.mp h).2⟩
    · rintro ⟨a,x⟩ _ ⟨b,y⟩ _ he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      change x = y at h₂
      subst y
      exact Prod.ext (add_left_cancel h₁) rfl
  have hq : P.card = ∑ j ∈ U, (B.filter fun x => x + j ∈ B).card := by
    simp only [P, card_filter, sum_product]
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hB)
  calc
    _ = ∑ _j ∈ U, (k-2) * B.card := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ ∑ j ∈ U, k * (B.filter fun x => x + j ∈ B).card := by
      apply sum_le_sum
      intro j hj
      have h := small j hj
      simp only [cosetLoss] at h
      have he := congrArg (fun m => k * m)
        (card_filter_add_card_filter_not (s := B) (fun x => x + j ∈ B))
      simp only [mul_add] at he
      rw [Nat.sub_mul]
      omega
    _ = k * P.card := by rw [← mul_sum, hq]
    _ ≤ k * (B ×ˢ B).card := Nat.mul_le_mul_left _ hP
    _ = _ := by rw [card_product, mul_assoc]

omit [AddCommGroup A] in
set_option maxRecDepth 100000 in
private lemma coset_sdiff_bound (B C : Finset A) (k : ℕ) (hk : 7 ≤ k)
    (out : k * (B \ C).card ≤ B.card) (upper : (k-2) * C.card ≤ k * B.card) :
    k * ((B \ C).card + (C \ B).card) ≤ 5 * B.card := by
  have he (n : ℕ) : (k-2) * n + 2*n = k*n := by
    rw [← add_mul, Nat.sub_add_cancel (show 2 ≤ k by omega)]
  have hu : 2 * C.card ≤ 3 * B.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k-2 by omega)
    calc
      _ = 2 * ((k-2) * C.card) := by ring
      _ ≤ 2 * (k * B.card) := Nat.mul_le_mul_left 2 upper
      _ ≤ 3 * ((k-2) * B.card) := by
        have := Nat.mul_le_mul_right B.card hk
        have := he B.card
        omega
      _ = _ := by ring
  have hbc : (B \ C).card + C.card = (C \ B).card + B.card := by
    rw [card_sdiff_add_card, card_sdiff_add_card, union_comm]
  have h := congrArg (fun n => k * n) hbc
  simp only [mul_add] at h
  have := he C.card
  rw [mul_add]
  omega

set_option maxRecDepth 100000 in
theorem coset_approximation (B : Finset A) (g : A) (k : ℕ)
    (hB : B.Nonempty) (hk : 7 ≤ k)
    (hbad : k^2 * ((B ×ˢ B).filter fun p => g - p.1 - p.2 ∉ B).card ≤ B.card^2) :
    ∃ (J : AddSubgroup A) (a : A) (C : Finset A), (∀ x, x ∈ C ↔ x - a ∈ J) ∧
      C.card = Nat.card J ∧
      (k-1) * B.card ≤ k * Nat.card J ∧ (k-2) * Nat.card J ≤ k * B.card ∧
      k * (B \ C).card ≤ B.card ∧
      k * ((B \ C).card + (C \ B).card) ≤ 5 * B.card := by
  obtain ⟨T,hT,loss,good⟩ := coset_good_rows B g k hB hbad
  have nonempty : T.Nonempty := by
    rw [← card_pos]
    by_contra! hn
    have he := card_sdiff_add_card_eq_card hT
    rw [show T.card = 0 by omega, add_zero] at he
    rw [he] at loss
    have := Nat.mul_le_mul_right B.card hk
    have := card_pos.mpr hB
    omega
  obtain ⟨a, ha⟩ := nonempty
  obtain ⟨J,U,hU,hJ,sub,small⟩ := coset_differences B T g k hB hk hT loss good ha
  let C := U.image (fun x => x + a)
  have card : C.card = Nat.card J := (card_image_of_injective U
    (add_left_injective a)).trans hJ.symm
  have mem (x : A) : x ∈ C ↔ x - a ∈ J := by
    rw [← hU]
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      simpa using hj
    · intro hx
      exact mem_image.mpr ⟨x-a,hx,sub_add_cancel x a⟩
  have out : k * (B \ C).card ≤ B.card := by
    apply le_trans _ loss
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨hb,hc⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hb, fun ht => hc ((mem x).mpr ((hU _).mp (sub _ ht)))⟩
  have upper : (k-2) * C.card ≤ k * B.card := by
    rw [card,hJ]
    exact coset_shifts_upper B U k hB small
  have lower : (k-1) * B.card ≤ k * C.card := by
    have hs : B.card ≤ (B \ C).card + C.card := by
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have hh := Nat.mul_le_mul_left k hs
    rw [mul_add] at hh
    rw [Nat.sub_mul, one_mul]
    omega
  exact ⟨J,a,C,mem,card,card ▸ lower,card ▸ upper,out,coset_sdiff_bound B C k hk out upper⟩

set_option maxRecDepth 100000 in
private lemma coset_reflection_row (B C : Finset A) (J : AddSubgroup A) (a y : A)
    (mem : ∀ x, x ∈ C ↔ x - a ∈ J) (hy : y ∈ C) :
    cosetLoss B B (fun x => (2 : ℕ) • y - x) ≤ (B \ C).card + (C \ B).card := by
  let f := fun x => (2 : ℕ) • y - x
  have hm : cosetLoss C B f ≤ (C \ B).card := by
    apply card_le_card_of_injOn f _ sub_right_injective.injOn
    intro x hx
    obtain ⟨hc, hb⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨(mem _).mpr ?_, hb⟩
    have uy := (mem y).mp hy
    have ux := (mem x).mp hc
    change (2 : ℕ) • y - x - a ∈ J
    rw [two_nsmul, show y + y - x - a = ((y-a)+(y-a))-(x-a) by abel]
    exact J.sub_mem (J.add_mem uy uy) ux
  have h := cosetLoss_comp B C B id f Function.injective_id
  rw [cosetLoss_id] at h
  exact h.trans (Nat.add_le_add_left hm _)

set_option maxRecDepth 100000 in
theorem coset_reflections (B C : Finset A) (J : AddSubgroup A) (a : A) (k : ℕ)
    (mem : ∀ x, x ∈ C ↔ x - a ∈ J)
    (out : k * (B \ C).card ≤ B.card)
    (close : k * ((B \ C).card + (C \ B).card) ≤ 5 * B.card) :
    k * ((B ×ˢ B).filter fun p => (2 : ℕ) • p.2 - p.1 ∉ B).card ≤ 6 * B.card^2 := by
  let r := fun y => cosetLoss B B (fun x => (2 : ℕ) • y - x)
  have rows : ((B ×ˢ B).filter fun p => (2 : ℕ) • p.2 - p.1 ∉ B).card =
      ∑ y ∈ B, r y := by
    simp only [r, cosetLoss, card_filter, sum_product_right]
  rw [rows,mul_sum]
  calc
    _ ≤ ∑ y ∈ B, (5 * B.card + if y ∉ C then k * B.card else 0) := by
      apply sum_le_sum
      intro y _
      by_cases hy : y ∈ C
      · rw [if_neg (not_not.mpr hy), add_zero]
        exact (Nat.mul_le_mul_left _ (coset_reflection_row B C J a y mem hy)).trans close
      · rw [if_pos hy]
        have h : r y ≤ B.card := card_filter_le _ _
        exact (Nat.mul_le_mul_left k h).trans (Nat.le_add_left _ _)
    _ = 5 * B.card^2 + (k * (B \ C).card) * B.card := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
        smul_eq_mul, sdiff_eq_filter]
      ring
    _ ≤ 5 * B.card^2 + B.card * B.card := Nat.add_le_add_left
      (Nat.mul_le_mul_right B.card out) _
    _ = _ := by ring

set_option maxRecDepth 100000 in
theorem coset_recovery (B : Finset A) (g : A) (k : ℕ) (hB : B.Nonempty) (hk : 7 ≤ k)
    (hbad : k^2 * ((B ×ˢ B).filter fun p => g - p.1 - p.2 ∉ B).card ≤ B.card^2) :
    ∃ J : AddSubgroup A, (k-1) * B.card ≤ k * Nat.card J ∧
      (k-2) * Nat.card J ≤ k * B.card ∧
      k * ((B ×ˢ B).filter fun p => (2 : ℕ) • p.2 - p.1 ∉ B).card ≤ 6 * B.card^2 := by
  obtain ⟨J,a,C,mem,_,low,high,out,close⟩ := coset_approximation B g k hB hk hbad
  exact ⟨J, low, high, coset_reflections B C J a k mem out close⟩

end
end Long713

end

section

namespace Long713
open Finset
open scoped Classical
variable {A V : Type} [AddCommGroup A] [Fintype A] [Fintype V]

set_option maxRecDepth 100000 in
noncomputable def missSum (B : Finset A) (g : A) : ℕ :=
  ((B ×ˢ B).filter fun p => g - p.1 - p.2 ∉ B).card

set_option maxRecDepth 100000 in
noncomputable def missedReflection (B : Finset A) : Finset (A × A) :=
  (B ×ˢ B).filter fun p => (2 : ℕ) • p.2 - p.1 ∉ B

set_option maxRecDepth 100000 in
def sqDeviation (B : Finset A) : ℕ :=
  (B.card ^ 2 - 3 * Fintype.card A) + (3 * Fintype.card A - B.card ^ 2)

set_option maxRecDepth 100000 in
def typicalSet (B : Finset A) (g : A) : Prop :=
  (11 * Fintype.card A ≤ 4 * B.card ^ 2) ∧
  (4 * B.card ^ 2 ≤ 13 * Fintype.card A) ∧
  1000000 * missSum B g ≤ B.card ^ 2

set_option maxRecDepth 100000 in
def exactTriple (B : V → Finset A) (g x y : A) : Prop :=
  ∀ t : A, (∀ w, x ∈ B w → y ∈ B w → t ∈ B w) →
      t = x ∨ t = y ∨ t = g - x - y

set_option maxRecDepth 100000 in
noncomputable def failures (B : V → Finset A) (g : A) :=
  (univ : Finset (A × A)).filter fun p => ¬ exactTriple B g p.1 p.2

set_option maxRecDepth 100000 in
lemma exception_cover (B : V → Finset A) (g : A) :
    univ.filter (OrderException g) ⊆
    failures B g ∪ univ.biUnion (fun w => missedReflection (B w)) := by
  intro p hp
  obtain ⟨_,h2,h3⟩ := mem_filter.mp hp
  by_cases he : exactTriple B g p.1 p.2
  · apply mem_union_right
    by_contra h
    have hcov : ∀ w, p.1 ∈ B w → p.2 ∈ B w → (2:ℕ) • p.2 - p.1 ∈ B w := by
      intro w hx hy
      by_contra ht
      exact h <| mem_biUnion.mpr ⟨w, mem_univ _, mem_filter.mpr
        ⟨mem_product.mpr ⟨hx, hy⟩,ht⟩⟩
    rcases he _ hcov with hr|hr|hr
    · apply h2
      rw [smul_sub, sub_eq_iff_eq_add.mp hr, two_nsmul, sub_self]
    · apply h2
      have hs := sub_eq_iff_eq_add.mp hr
      rw [two_nsmul] at hs
      rw [add_left_cancel hs, sub_self, smul_zero]
    · apply h3
      have hs := sub_eq_iff_eq_add.mp hr
      calc
        (3:ℕ) • p.2 = (2:ℕ) • p.2 + p.2 := by rw [show 3 = 2 + 1 from rfl, add_smul, one_smul]
        _ = g := by rw [hs]; abel
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)

set_option maxRecDepth 100000 in
lemma orderException_count (B : V → Finset A) (g : A) :
    Nat.card {xy : A × A // OrderException g xy} ≤
        (failures B g).card + ∑ w, (missedReflection (B w)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (card_le_card (exception_cover B g)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

set_option maxRecDepth 100000 in
lemma notTypical_bound (B : Finset A) (g : A) (h : ¬typicalSet B g) :
    3 * Fintype.card A + B.card ^ 2 ≤
       26 * sqDeviation B + 2000000 * missSum B g := by
  unfold typicalSet at h
  unfold sqDeviation
  omega

set_option maxRecDepth 100000 in
lemma some_typical (B : V → Finset A) (g : A)
    (hs : Fintype.card A ≤ 2 * Fintype.card V)
    (he : 1000 * (∑ w, sqDeviation (B w)) ≤ Fintype.card A ^ 2)
    (hm : 100000000 * (∑ w, missSum (B w) g) ≤ Fintype.card A ^ 2) :
    ∃ w, typicalSet (B w) g := by
  by_contra! h
  have hx := Finset.sum_le_sum (s := univ) (fun w _ => notTypical_bound (B w) g (h w))
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hx
  have ha := Nat.mul_le_mul_left (Fintype.card A) hs
  rw [← sq, mul_left_comm, mul_comm (Fintype.card A)] at ha
  have hpos := pow_pos (Fintype.card_pos (α := A)) 2
  rw [mul_left_comm (Fintype.card V)] at hx
  omega

set_option maxRecDepth 100000 in
lemma coset_ratio {B : Finset A} {g : A} (ht : typicalSet B g)
    (J : AddSubgroup A)
    (lo : 999 * B.card ≤ 1000 * Nat.card J)
    (hi : 998 * Nat.card J ≤ 1000 * B.card) :
    5 * Nat.card A < 2 * Nat.card J ^ 2 ∧ 2 * Nat.card J ^ 2 < 7 * Nat.card A := by
  have hl := Nat.pow_le_pow_left lo 2
  have hh := Nat.pow_le_pow_left hi 2
  simp only [mul_pow] at hl hh
  obtain ⟨ha,hb,_⟩ := ht
  have := Fintype.card_pos (α := A)
  rw [Nat.card_eq_fintype_card (α := A)]
  omega

end Long713

end

section

namespace Long713
open Finset SimpleGraph
open scoped Classical
variable {A V : Type} [AddCommGroup A] [Fintype A] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (U : Finset V) (φ : V → A) (g : A)

set_option maxRecDepth 100000 in
noncomputable def labelN (w : V) : Finset A :=
  (U ∩ G.neighborFinset w).image φ

set_option maxRecDepth 100000 in
def coherent (x y : V) : Prop :=
  x ∈ U ∧ y ∈ U ∧ ∃ z ∈ U, Genuine G x y z ∧ φ z = g - φ x - φ y

set_option maxRecDepth 100000 in
noncomputable def defects :=
  (univ : Finset (V × V)).filter fun p => ¬ coherent G U φ g p.1 p.2

set_option maxRecDepth 100000 in
noncomputable def excessMass :=
  ∑ p : V × V, ((common G p.1 p.2).card - 3)

omit [AddCommGroup A] [Fintype A] in
set_option maxRecDepth 100000 in
lemma mem_labelN {w : V} {t : A} : t ∈ labelN G U φ w ↔ ∃ x ∈ U, G.Adj x w ∧ φ x = t := by
  simp only [labelN, mem_image,mem_inter, mem_neighborFinset, SimpleGraph.adj_comm (u := w),
    and_assoc]

omit [AddCommGroup A] [Fintype A] in
set_option maxRecDepth 100000 in
lemma labelN_iff (hi : Set.InjOn φ (U : Set V)) {w x : V} (hx : x ∈ U) :
    φ x ∈ labelN G U φ w ↔ G.Adj x w := by
  rw [mem_labelN]
  constructor
  · rintro ⟨x',hx',hw,hp⟩
    exact (hi hx' hx hp) ▸ hw
  · exact fun h => ⟨x,hx,h,rfl⟩

omit [Fintype A] in
set_option maxRecDepth 100000 in
lemma coherent.exactTriple (hi : Set.InjOn φ (U : Set V))
    {x y : V} (hc : coherent G U φ g x y) :
    Long713.exactTriple (labelN G U φ) g (φ x) (φ y) := by
  obtain ⟨hx,hy,z,_,hz,he⟩ := hc
  intro t ht
  obtain ⟨u,v,ho⟩ := hz.allowed.first.exists_opposite
  have hu := mem_common.mp ho.left
  obtain ⟨a,ha,_,eq⟩ := (mem_labelN _ _ _).mp
    (ht u ((labelN_iff G U φ hi hx).mpr hu.1) ((labelN_iff G U φ hi hy).mpr hu.2))
  subst t
  have hh : ∀ w, G.Adj x w → G.Adj y w → G.Adj a w := fun w h₁ h₂ =>
    (labelN_iff G U φ hi ha).mp (ht w ((labelN_iff G U φ hi hx).mpr h₁)
      ((labelN_iff G U φ hi hy).mpr h₂))
  rcases hz.closure hh with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr he)

set_option maxRecDepth 100000 in
lemma failures_le (hi : Set.InjOn φ (U : Set V)) :
    (failures (labelN G U φ) g).card + (Fintype.card V)^2 ≤
      (Fintype.card A)^2 + (defects G U φ g).card := by
  let D := defects G U φ g
  let S := (univ : Finset (V × V)) \ D
  let f := fun p : V × V => (φ p.1, φ p.2)
  have hc : ∀ p ∈ S, coherent G U φ g p.1 p.2 := by
    intro p hp
    by_contra h
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hin : Set.InjOn f S := by
    intro p hp q hq e
    have p' := hc p hp
    have q' := hc q hq
    exact Prod.ext (hi p'.1 q'.1 (congrArg Prod.fst e)) (hi p'.2.1 q'.2.1 (congrArg Prod.snd e))
  have hdis : Disjoint (failures (labelN G U φ) g) (S.image f) := by
    apply Finset.disjoint_left.mpr
    intro p hp hs
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hp).2 (coherent.exactTriple G U φ g hi (hc q hq))
  have hk := card_le_univ ((failures (labelN G U φ) g) ∪ S.image f)
  rw [card_union_of_disjoint hdis, card_image_of_injOn hin, Fintype.card_prod, ← sq] at hk
  have he : S.card + (defects G U φ g).card = Fintype.card V ^ 2 := by
    simpa only [card_univ, Fintype.card_prod, sq] using
      card_sdiff_add_card_eq_card (subset_univ D)
  omega

omit [Fintype A] in
set_option maxRecDepth 100000 in
lemma missSum_le (w : V) :
    missSum (labelN G U φ w) g ≤
       ((defects G U φ g).filter fun p => w ∈ common G p.1 p.2).card := by
  let F := (defects G U φ g).filter fun p => w ∈ common G p.1 p.2
  let f := fun p : V × V => (φ p.1, φ p.2)
  unfold missSum
  refine le_trans (b := (F.image f).card) (card_le_card ?_) card_image_le
  rintro ⟨s,t⟩ hp
  obtain ⟨hm,hbad⟩ := mem_filter.mp hp
  obtain ⟨hs,ht⟩ := mem_product.mp hm
  obtain ⟨x,hx,hxw,xe⟩ := (mem_labelN _ _ _).mp hs
  obtain ⟨y,hy,hyw,ye⟩ := (mem_labelN _ _ _).mp ht
  change φ x = s at xe
  change φ y = t at ye
  subst s t
  refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
    mem_common.mpr ⟨hxw,hyw⟩⟩,rfl⟩
  rintro ⟨_,_,z,hz,hxyz,he⟩
  exact hbad ((mem_labelN G U φ).mpr ⟨z,hz,hxyz.sees hxw hyw,he⟩)

omit [Fintype A] in
set_option maxRecDepth 100000 in
lemma sum_missSum_le :
    ∑ w, missSum (labelN G U φ w) g ≤ 3 * (defects G U φ g).card + excessMass G := by
  let F := defects G U φ g
  calc
    _ ≤ ∑ w, (F.filter fun p => w ∈ common G p.1 p.2).card := by
      exact sum_le_sum fun w _ => missSum_le G U φ g w
    _ = ∑ p ∈ F, (common G p.1 p.2).card := by
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => by simp only [← card_filter, filter_mem_eq_inter, univ_inter]
    _ ≤ ∑ p ∈ F, (3 + ((common G p.1 p.2).card - 3)) := by
      exact sum_le_sum fun _ _ => by omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
      exact Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ F)) _

end Long713

end

section

namespace Long713
open Finset SimpleGraph
open scoped Classical
variable {A V : Type} [AddCommGroup A] [Fintype A] [Fintype V]

set_option maxRecDepth 100000 in
lemma typical_coset {B : Finset A} {g : A} (ht : typicalSet B g) :
    ∃ J : AddSubgroup A,
      (5 * Nat.card A < 2 * Nat.card J ^ 2 ∧ 2 * Nat.card J ^ 2 < 7 * Nat.card A) ∧
      1000 * (missedReflection B).card ≤ 6 * B.card^2 := by
  have hn : B.Nonempty := by
    apply card_pos.mp
    have h := ht.1
    have hp := Fintype.card_pos (α := A)
    by_contra! he
    rw [show B.card = 0 by omega] at h
    omega
  obtain ⟨J,h₁,h₂,h₃⟩ := coset_recovery B g 1000 hn (by decide) ht.2.2
  exact ⟨J,coset_ratio ht J h₁ h₂,h₃⟩

set_option maxRecDepth 100000 in
lemma missed_bound (B : Finset A) (g : A) :
    1000 * (missedReflection B).card ≤
      18 * Fintype.card A + 26000 * sqDeviation B + 2000000000 * missSum B g := by
  by_cases ht : typicalSet B g
  · obtain ⟨J,_,hr⟩ := typical_coset ht
    unfold sqDeviation
    omega
  · have ht' := notTypical_bound B g ht
    have hm : (missedReflection B).card ≤ B.card^2 := by
      unfold missedReflection
      exact (card_filter_le _ _).trans (by rw [card_product, sq])
    omega

set_option maxRecDepth 100000 in
theorem certificate_of_blocks (B : V → Finset A) (g : A)
    (ha : Fintype.card A ≤ 2 * Fintype.card V) (hv : Fintype.card V ≤ 2 * Fintype.card A)
    (he : 1000 * (∑ w, sqDeviation (B w)) ≤ Fintype.card A ^ 2)
    (hm : 100000000 * (∑ w, missSum (B w) g) ≤ Fintype.card A ^ 2)
    (hf : 100 * (failures B g).card ≤ Fintype.card A ^ 2) :
    GroupCertificate (Fintype.card V) := by
  obtain ⟨w,hw⟩ := some_typical B g ha he hm
  obtain ⟨J,⟨hl,hu⟩,_⟩ := typical_coset hw
  refine ⟨A,inferInstance,inferInstance,J,g,?_,?_,hl,hu,?_⟩
  · exact (Nat.card_eq_fintype_card (α := A)).symm ▸ ha
  · simpa only [Nat.card_eq_fintype_card] using hv
  have ho := orderException_count B g
  have hr := sum_le_sum (s := univ) fun w _ => missed_bound (B w) g
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hr
  rw [mul_left_comm (Fintype.card V)] at hr
  have hv' := Nat.mul_le_mul_right (Fintype.card A) hv
  rw [mul_assoc, ← sq] at hv'
  have hp := pow_pos (Fintype.card_pos (α := A)) 2
  rw [Nat.card_eq_fintype_card (α := A)]
  omega

set_option maxRecDepth 100000 in
theorem certificate_of_coherence [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (φ : V → A) (g : A) (hi : Set.InjOn φ (U : Set V))
    (ha : Fintype.card A ≤ 2 * Fintype.card V) (hv : Fintype.card V ≤ 2 * Fintype.card A)
    (hsize : 1000 * Fintype.card A ≤ 1001 * Fintype.card V)
    (he : 1000 * (∑ w, sqDeviation (labelN G U φ w)) ≤ Fintype.card A ^ 2)
    (hm : 10000000000 * excessMass G ≤ Fintype.card V ^ 2)
    (hf : 10000000000 * (defects G U φ g).card ≤ Fintype.card V ^ 2) :
    GroupCertificate (Fintype.card V) := by
  have hv' := Nat.pow_le_pow_left hv 2
  rw [mul_pow] at hv'
  apply certificate_of_blocks (labelN G U φ) g ha hv he
  · have h := sum_missSum_le G U φ g
    omega
  · have h := failures_le G U φ g hi
    have h' := Nat.pow_le_pow_left hsize 2
    rw [mul_pow, mul_pow] at h'
    omega

end Long713

end

section

namespace Long713
open Finset SimpleGraph
open scoped Classical

set_option maxRecDepth 100000 in
lemma recovered_order_bounds {a n s : ℕ}
    (hs : 0 < s) (hsmall : 10^23 * s ≤ n)
    (hlo : n ≤ a + s) (hhi : (n - 8*s)*a ≤ n^2) :
    10^20 * Nat.dist a n ≤ n ∧ 1000 * a ≤ 1001 * n ∧ a ≤ 2*n ∧ n ≤ 2*a := by
  have hn : 0 < n := by omega
  have h1 : 10^20 * a ≤ (10^20+1)*n := by
    apply le_of_mul_le_mul_left _ (show 0 < n - 8*s by omega)
    rw [mul_left_comm, mul_left_comm (n-8*s), ← mul_assoc (10^20+1)]
    have ha : 10^20*n ≤ (10^20+1)*(n-8*s) := by omega
    calc
      _ ≤ 10^20 * n^2 := Nat.mul_le_mul_left _ hhi
      _ = 10^20 * n * n := by rw [sq, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right n ha
  unfold Nat.dist
  omega

set_option maxRecDepth 100000 in
lemma recovered_defect_bound {n s : ℕ} (h : 10^23*s ≤ n) :
    10000000000 * (18*s*n) ≤ n^2 := by
  rw [← mul_assoc, sq]
  exact Nat.mul_le_mul_right n (by omega)

variable {V : Type} [Fintype V] [DecidableEq V] {A : Type} [AddCommGroup A] [Fintype A]

set_option maxRecDepth 100000 in
theorem label_model_certificate (G : SimpleGraph V) (U : Finset V) (φ : V → A) (g : A)
    (s : ℕ) (hs : 0 < s) (hsmall : 10^23 * s ≤ Fintype.card V)
    (hi : Set.InjOn φ (U : Set V))
    (hU : #{x | x ∉ U} ≤ s)
    (hA : (Fintype.card V - 8*s)*Fintype.card A ≤ Fintype.card V ^ 2)
    (hbad : (∑ x, #{y | ¬coherent G U φ g x y}) ≤ 18 * s * Fintype.card V)
    (hE : 10^20 * excessMass G ≤ Fintype.card V ^ 2)
    (hvar : 10^20 * Nat.dist (Fintype.card A) (Fintype.card V) ≤ Fintype.card V →
      10^20 * (Fintype.card V - U.card) ≤ Fintype.card V →
      1000 * (∑ w, sqDeviation (labelN G U φ w)) ≤ Fintype.card A ^ 2) :
    GroupCertificate (Fintype.card V) := by
  have hcard := card_image_of_injOn hi
  have hx := card_le_univ (U.image φ)
  rw [hcard] at hx
  have he : #{x | x ∉ U} = Fintype.card V - U.card := by
    rw [← sdiff_eq_filter, card_sdiff_of_subset (subset_univ _), card_univ]
  rw [he] at hU
  obtain ⟨h₀,h₁,h₂,h₃⟩ := recovered_order_bounds hs hsmall (by omega) hA
  apply certificate_of_coherence G U φ g hi h₂ h₃ h₁ (hvar h₀ (by omega)) (by omega)
  have hq : (defects G U φ g).card = ∑ x, #{y | ¬coherent G U φ g x y} := by
    unfold defects
    simp only [card_filter, Fintype.sum_prod_type]
  rw [hq]
  exact (Nat.mul_le_mul_left _ hbad).trans (recovered_defect_bound hsmall)

omit [DecidableEq V] in
set_option maxRecDepth 100000 in
lemma recovery_input_budget {S : RevRows V} {W : Type} [Fintype W] {T : W → Equiv.Perm V}
    (hn : 10^23 ≤ Fintype.card V)
    (he : 10^75 * (revConcentration S T + revMissing S) ≤ 1) :
    5 * revConcentration S T + 11 * revMissing S ≤
      (((Fintype.card V / 10^23 : ℕ) : ℝ) / Fintype.card V)^3 := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have h₁ : 1 / (2 * 10^23 : ℝ) ≤
      ((Fintype.card V / 10^23 : ℕ) : ℝ) / Fintype.card V := by
    rw [div_le_div_iff₀ (by positivity) hpos, one_mul, mul_comm]
    exact_mod_cast (show Fintype.card V ≤ 2 * 10^23 * (Fintype.card V / 10^23) by omega)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₁ 3)
  linarith only [revConcentration_nn S T,revMissing_nn S,he]

end Long713

end

section

namespace Long713
open Finset SimpleGraph
open scoped Classical

variable {A V : Type} [Fintype V]

section
variable [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (φ : V → A)

set_option maxRecDepth 100000 in
lemma degree_sq_eq_codegrees :
    (∑ v, G.degree v ^ 2) = ∑ p : V × V, (common G p.1 p.2).card := by
  let R := fun (w : V) (p : V × V) => G.Adj p.1 w ∧ G.Adj p.2 w
  have row (w : V) : univ.bipartiteAbove R w = G.neighborFinset w ×ˢ G.neighborFinset w := by
    ext p
    simp only [mem_bipartiteAbove,mem_product,mem_univ,true_and,mem_neighborFinset,R,
      SimpleGraph.adj_comm G w]
  have col (p : V × V) : univ.bipartiteBelow R p = common G p.1 p.2 := by
    ext w
    simp [R]
  simpa only [row,col,card_product,card_neighborFinset_eq_degree,pow_two] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := univ) (t := univ))

set_option maxRecDepth 100000 in
lemma degree_sq_le_excess :
    (∑ v, G.degree v ^ 2) ≤ 3 * Fintype.card V ^ 2 + excessMass G := by
  rw [degree_sq_eq_codegrees]
  calc
    _ ≤ ∑ p : V × V, (3 + ((common G p.1 p.2).card - 3)) := by
      exact sum_le_sum fun _ _ => by omega
    _ = _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_prod,
        ← pow_two, mul_comm]
      rfl

set_option maxRecDepth 100000 in
lemma labelN_sum_eq (hi : Set.InjOn φ (U : Set V)) :
    (∑ w, (labelN G U φ w).card) = ∑ v ∈ U, G.degree v := by
  let R := fun (w v : V) => G.Adj w v
  have row (w : V) : (labelN G U φ w).card = (U.bipartiteAbove R w).card := by
    have inj : Set.InjOn φ ↑(U ∩ G.neighborFinset w) :=
      hi.mono (Finset.coe_subset.mpr inter_subset_left)
    unfold labelN
    rw [card_image_of_injOn inj]
    congr 1
    ext x
    simp [R]
  have col (x : V) : univ.bipartiteBelow R x = G.neighborFinset x := by
    ext w
    simp [R,SimpleGraph.adj_comm G w]
  simp_rw [row]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
  simp_rw [col,card_neighborFinset_eq_degree]

set_option maxRecDepth 100000 in
lemma labelN_sq_le_degree_sq :
    (∑ w, (labelN G U φ w).card ^ 2) ≤ ∑ v, G.degree v ^ 2 := by
  apply sum_le_sum
  intro w _
  apply Nat.pow_le_pow_left
  calc
    _ ≤ (U ∩ G.neighborFinset w).card := card_image_le
    _ ≤ (G.neighborFinset w).card := card_le_card inter_subset_right
    _ = _ := card_neighborFinset_eq_degree _ _

end

set_option maxRecDepth 100000 in
private lemma variance_mass_lower (n D X R S m : ℕ)
    (hD : R + X = D) (hsize : 10^20 * m ≤ n)
    (hm : 10^20 * S ≤ (3 * 10^20 + 1) * n^2)
    (hd : (3 * 10^20 - 1) * n^3 ≤ 10^20 * D^2)
    (hcs : D^2 ≤ n * S) (hcs' : R^2 ≤ m * S) :
    29999999991 * n^3 ≤ 10000000000 * X^2 := by
  have hS : S ≤ 4 * n^2 := by omega
  have hnS : n * S ≤ 4 * n^3 := by
    calc
      _ ≤ n * (4 * n^2) := Nat.mul_le_mul_left _ hS
      _ = _ := by ring
  have hD2 := hcs.trans hnS
  have hR : 100000000000000000000 * R^2 ≤ 4 * n^3 := by
    calc
      _ ≤ 10^20 * (m * S) := Nat.mul_le_mul_left _ hcs'
      _ = (10^20 * m) * S := (mul_assoc _ _ _).symm
      _ ≤ n * S := Nat.mul_le_mul_right _ hsize
      _ ≤ _ := hnS
  have he : 10000000000 * D^2 ≤
      10000000000 * X^2 + D^2 + 100000000000000000000 * R^2 := by
    rw [← hD]
    linarith only [two_mul_le_add_sq (R+X) (10000000000 * R), Nat.zero_le (R^2)]
  omega

set_option maxRecDepth 100000 in
private lemma variance_weight (x y : ℕ) :
    200000 * Nat.dist (x^2) (y^2) + 19999999998 * (x*y) ≤ 10000000001 * (x^2 + y^2) := by
  have h₁ := two_mul_le_add_sq (99999 * x) (100001 * y)
  have h₂ := two_mul_le_add_sq (100001 * x) (99999 * y)
  rw [show 2 * (99999 * x) * (100001 * y) = 19999999998 * (x*y) by ring,
    mul_pow, mul_pow] at h₁
  rw [show 2 * (100001 * x) * (99999 * y) = 19999999998 * (x*y) by ring,
    mul_pow, mul_pow] at h₂
  unfold Nat.dist
  omega

set_option maxRecDepth 100000 in
private lemma variance_scaled (b : V → ℕ) (a n X : ℕ) (hn : Fintype.card V = n)
    (hX : (∑ v, b v) = X) :
    200000 * (n^2 * ∑ v, Nat.dist ((b v)^2) (3*a)) + 19999999998 * (n * X^2) ≤
      10000000001 * (n^2 * (∑ v, b v ^ 2) + n * X^2) +
      n * (200000 * Nat.dist (X^2) (n^2 * (3*a))) := by
  have row (v : V) :
      200000 * (n^2 * Nat.dist ((b v)^2) (3*a)) + 19999999998 * (n * (b v * X)) ≤
        10000000001 * (n^2 * (b v)^2 + X^2) +
        200000 * Nat.dist (X^2) (n^2 * (3*a)) := by
    have h := variance_weight (n*b v) X
    rw [mul_pow,mul_assoc n] at h
    rw [← Nat.dist_mul_left]
    have := Nat.dist.triangle_inequality (n^2 * (b v)^2) (X^2) (n^2 * (3*a))
    omega
  have h := sum_le_sum (s := univ) (fun v _ => row v)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, smul_eq_mul,
    card_univ, hn, hX] at h
  rw [mul_left_comm n 200000]
  simpa only [pow_two] using h

set_option maxRecDepth 100000 in
private lemma variance_finish (n a X S P : ℕ) (hp : 0 < n)
    (ha : 10^20 * Nat.dist a n ≤ n)
    (lower : 29999999991 * n^3 ≤ 10000000000 * X^2)
    (upper : 10^20 * (n * S) ≤ (3 * 10^20 + 1) * n^3)
    (cs : X^2 ≤ n * S)
    (weight : 200000 * (n^2 * P) + 19999999998 * (n * X^2) ≤
      10000000001 * (n^2 * S + n * X^2) + n * (200000 * Nat.dist (X^2) (n^2 * (3*a)))) :
    1000 * P ≤ a^2 := by
  have hd : 10^20 * Nat.dist (n^2 * (3*a)) (3 * n^3) ≤ 3 * n^3 := by
    calc
      _ = 3 * n^2 * (10^20 * Nat.dist a n) := by
        rw [show n^2 * (3*a) = 3*n^2*a by ring, show 3*n^3 = 3*n^2*n by ring,
          Nat.dist_mul_left]
        ring
      _ ≤ 3 * n^2 * n := Nat.mul_le_mul_left _ ha
      _ = _ := by ring
  have scalar : 10000000001 * (n * S + X^2) + 200000 * Nat.dist (X^2) (n^2 * (3*a)) ≤
      19999999998 * X^2 + 30 * n^3 := by
    unfold Nat.dist at hd ⊢
    omega
  have hp' : 200000 * P ≤ 30 * n^2 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 2)
    linarith only [Nat.mul_le_mul_left n scalar, weight]
  have hn : n ≤ 2 * a := by unfold Nat.dist at ha; omega
  have hsq := Nat.pow_le_pow_left hn 2
  rw [mul_pow] at hsq
  omega

set_option maxRecDepth 100000 in
theorem label_variance [AddCommGroup A] [Fintype A] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (φ : V → A) (hi : Set.InjOn φ (U : Set V))
    (ha : 10^20 * Nat.dist (Fintype.card A) (Fintype.card V) ≤ Fintype.card V)
    (hu : 10^20 * (Fintype.card V - U.card) ≤ Fintype.card V)
    (hm : 10^20 * excessMass G ≤ Fintype.card V ^ 2)
    (hd : (3 * 10^20 - 1) * Fintype.card V ^ 3 ≤ 10^20 * (∑ v, G.degree v)^2) :
    1000 * (∑ w, sqDeviation (labelN G U φ w)) ≤ Fintype.card A ^ 2 := by
  let n := Fintype.card V
  let b := fun w => (labelN G U φ w).card
  let D := ∑ v, G.degree v
  let S := ∑ v, G.degree v ^ 2
  let R := ∑ v ∈ univ \ U, G.degree v
  let X := ∑ v, b v
  have hp : 0 < n := by
    have := Fintype.card_pos (α := A)
    unfold n
    unfold Nat.dist at ha
    omega
  have hS : 10^20 * S ≤ (3 * 10^20 + 1) * n^2 := by
    have h : S ≤ 3 * n^2 + excessMass G := degree_sq_le_excess G
    change 10^20 * excessMass G ≤ n^2 at hm
    omega
  have hcs : D^2 ≤ n * S := by
    simpa only [card_univ, Nat.cast_id] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v : V => G.degree v))
  have hcs' : R^2 ≤ (n - U.card) * S := by
    have h := sq_sum_le_card_mul_sum_sq (s := univ \ U) (f := fun v : V => G.degree v)
    rw [Nat.cast_id, card_sdiff_of_subset (subset_univ U), card_univ] at h
    exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))
  have hD : R + X = D := by
    have hx : X = ∑ v ∈ U, G.degree v := labelN_sum_eq G U φ hi
    rw [hx]
    exact sum_sdiff (subset_univ U)
  have lower := variance_mass_lower n D X R S (n - U.card) hD hu hS hd hcs hcs'
  have upper : 10^20 * (n * ∑ v, b v ^ 2) ≤ (3 * 10^20 + 1) * n^3 := by
    calc
      _ = n * (10^20 * ∑ v, b v ^ 2) := by ring
      _ ≤ n * (10^20 * S) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (labelN_sq_le_degree_sq G U φ))
      _ ≤ n * ((3 * 10^20 + 1) * n^2) := Nat.mul_le_mul_left _ hS
      _ = _ := by ring
  have cs : X^2 ≤ n * ∑ v, b v ^ 2 := by
    simpa only [card_univ, Nat.cast_id] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := b))
  exact variance_finish n (Fintype.card A) X _ _ hp ha lower upper cs
    (variance_scaled b _ n X rfl rfl)

end Long713

end
