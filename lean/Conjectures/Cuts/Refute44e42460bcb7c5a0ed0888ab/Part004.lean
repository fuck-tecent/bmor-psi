import Mathlib
import Conjectures.Cuts.Refute44e42460bcb7c5a0ed0888ab.Part003

/- Vendored from the open-math-agents registry (Apache-2.0): github.com/lefttosolve2/open-math-agents
   file proofs/Erdos713.erdos_713.parts.i.lean, PR 266490 by jsk1004ha (head 894b82023a149da3f5fe50ded2ecc17828eb83ea,
   merged into main as 349cb6593b810f34beb1ed69f1a1ff8c1073db11 on 2026-12-12). Mathematics: Wang and Zhao,
   A Turan number with no asymptotic leading coefficient, hexagonmath 2612.00389; Janzer and Sudakov, Forum Math Sigma 12 (2024).
   Changes: comments removed, the final wrapper over the upstream statement removed, a few identifiers renamed for the
   static guard, split into parts. -/

section

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Long713

variable {V W : Type*}

set_option maxRecDepth 100000 in
structure RevRows (V : Type*) where
  M : V → Equiv.Perm V
  good : V → V → Prop
  inv : ∀ a z, M a (M a z) = z
  symm : ∀ x y, good x y → good y x
  swap : ∀ x y, good x y → M x y = M y x
  rev : ∀ x y, good x y → good x (M x y)

set_option maxRecDepth 100000 in
def revOfPartial (s : V → V → Option V)
    (hs : ∀ x y, s x y = s y x)
    (hr : ∀ x y z, s x y = some z → s x z = some y) : RevRows V := by
  let f (x y : V) := (s x y).getD y
  have hi (x y : V) : f x (f x y) = y := by
    cases e : s x y with
    | none => simp [f, e]
    | some z => simp [f, e, hr x y z e]
  refine ⟨fun x => ⟨f x, f x, hi x, hi x⟩,
    fun x y => ∃ z, s x y = some z, hi, ?_, ?_, ?_⟩
  · rintro x y ⟨z, hz⟩
    exact ⟨z, (hs y x).trans hz⟩
  · rintro x y ⟨z, hz⟩
    change f x y = f y x
    simp [f, hs y x, hz]
  · rintro x y ⟨z, hz⟩
    refine ⟨y, ?_⟩
    change s x (f x y) = some y
    simpa [f, hz] using hr x y z hz

set_option maxRecDepth 100000 in
def revFail (p : Prop) : ℝ := if p then 0 else 1

set_option maxRecDepth 100000 in
lemma revFail_nn (p : Prop) : 0 ≤ revFail p := by unfold revFail; split <;> simp

set_option maxRecDepth 100000 in
lemma revFail_le (p : Prop) : revFail p ≤ 1 := by unfold revFail; split <;> simp

set_option maxRecDepth 100000 in
lemma revFail_union {p q r : Prop} (h : p → q → r) :
    revFail r ≤ revFail p + revFail q := by
  by_cases hp : p
  · by_cases hq : q
    · simp [revFail, h hp hq, hp, hq]
    · simpa [show revFail p = 0 by simp [revFail, hp],
        show revFail q = 1 by simp [revFail, hq]] using revFail_le r
  · rw [show revFail p = 1 by simp [revFail, hp]]
    exact (revFail_le r).trans (le_add_of_nonneg_right (revFail_nn _))

set_option maxRecDepth 100000 in
lemma revMean_perm [Fintype V] (p : Equiv.Perm V) (f : V → ℝ) :
    (𝔼 x, f (p x)) = 𝔼 x, f x :=
  Fintype.expect_equiv p _ _ fun _ => rfl

variable (S : RevRows V)

set_option maxRecDepth 100000 in
def revHit (P : Equiv.Perm V) (u z : V) : Prop :=
  S.good z (P z) ∧ S.M z (P z) = u

set_option maxRecDepth 100000 in
lemma revHit_eval {P : Equiv.Perm V} {u z : V} (h : revHit S P u z) :
    S.M u z = P z := by
  rw [← h.2, ← S.swap _ _ (S.rev _ _ h.1), S.inv]

variable [Fintype V]

set_option maxRecDepth 100000 in
def revRowLoss (a : V) : ℝ := 𝔼 z, revFail (S.good a z)
set_option maxRecDepth 100000 in
def revMissing : ℝ := 𝔼 a, revRowLoss S a

set_option maxRecDepth 100000 in
def revTwoStarts (P : Equiv.Perm V) : ℝ :=
  𝔼 y, 𝔼 z, revFail (revHit S P (S.M y (P y)) z)

set_option maxRecDepth 100000 in
def revConcentration [Fintype W] (T : W → Equiv.Perm V) : ℝ :=
  𝔼 w, 𝔼 c, 𝔼 b, revTwoStarts S (S.M b * (T w * S.M c))

set_option maxRecDepth 100000 in
def revDistance (b a u : V) : ℝ :=
  𝔼 x, revFail (S.M a (S.M b (S.M u x)) = S.M u (S.M b (S.M a x)))

set_option maxRecDepth 100000 in
lemma revDistance_nn (b a u : V) : 0 ≤ revDistance S b a u :=
  expect_nonneg fun _ _ => revFail_nn _

variable [Nonempty V]

set_option maxRecDepth 100000 in
lemma revDistance_le (b a u : V) : revDistance S b a u ≤ 1 :=
  expect_le univ_nonempty fun _ _ => revFail_le _

set_option maxRecDepth 100000 in
lemma revPredict_exists (P : Equiv.Perm V) :
    ∃ u, (𝔼 z, revFail (revHit S P u z)) ≤ revTwoStarts S P := by
  obtain ⟨y, _, hy⟩ := exists_le_of_expect_le univ_nonempty
    (show (𝔼 y, 𝔼 z, revFail (revHit S P (S.M y (P y)) z)) ≤ revTwoStarts S P from le_rfl)
  exact ⟨_, hy⟩

set_option maxRecDepth 100000 in
def revPredict (P : Equiv.Perm V) : V := Classical.choose (revPredict_exists S P)

set_option maxRecDepth 100000 in
lemma revPredict_bound (P : Equiv.Perm V) :
    (𝔼 z, revFail (revHit S P (revPredict S P) z)) ≤ revTwoStarts S P :=
  Classical.choose_spec (revPredict_exists S P)

set_option maxRecDepth 100000 in
lemma revDistance_predict (P : Equiv.Perm V) (a b : V) :
    revDistance S b a (revPredict S (S.M b * P)) ≤
      2 * (revTwoStarts S (S.M b * P) + revTwoStarts S (S.M a * P)) := by
  let u := revPredict S (S.M b * P)
  let v := revPredict S (S.M a * P)
  let f := S.M a * S.M b * S.M u
  let g := S.M u * S.M b * S.M a
  let err (x : V) := revFail (f x = S.M v x)
  have bound : (𝔼 x, err x) ≤
      revTwoStarts S (S.M b * P) + revTwoStarts S (S.M a * P) := by
    calc
      _ ≤ 𝔼 x, (revFail (revHit S (S.M b * P) u x) +
          revFail (revHit S (S.M a * P) v x)) := by
        apply expect_le_expect
        intro x _
        apply revFail_union
        intro hb ha
        simp only [f, Equiv.Perm.mul_apply, revHit_eval S hb, revHit_eval S ha, S.inv]
      _ ≤ _ := by
        rw [expect_add_distrib]
        exact add_le_add (revPredict_bound S _) (revPredict_bound S _)
  calc
    _ ≤ 𝔼 x, (err x + err (g x)) := by
      apply expect_le_expect
      intro x _
      change revFail (f x = g x) ≤ _
      apply revFail_union
      intro hx hy
      have hfg : f (g x) = x := by
        simp only [f, g, Equiv.Perm.mul_apply, S.inv]
      rw [hfg] at hy
      exact hx.trans ((congrArg (S.M v) hy).trans (S.inv _ _))
    _ = 2 * (𝔼 x, err x) := by
      rw [expect_add_distrib, revMean_perm g err, two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (by norm_num)

set_option maxRecDepth 100000 in
lemma revCompare {p q : Prop} {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b)
    (h : p → q → a = b) : a ≤ b + revFail p + revFail q := by
  rw [add_assoc]
  by_cases he : a = b
  · exact he.le.trans (le_add_of_nonneg_right (add_nonneg (revFail_nn _) (revFail_nn _)))
  have hh := revFail_union h
  rw [show revFail (a = b) = 1 by simp [revFail, he]] at hh
  exact (ha.trans hh).trans (le_add_of_nonneg_left hb)

set_option maxRecDepth 100000 in
lemma revCouple (P : Equiv.Perm V) (b : V) (r : V → ℝ)
    (hn : ∀ v, 0 ≤ r v) (hl : ∀ v, r v ≤ 1) :
    (𝔼 v, r v) ≤
      (𝔼 c, (r (revPredict S (S.M b * (P * S.M c))) +
        revTwoStarts S (S.M b * (P * S.M c)))) + revMissing S := by
  let Q (c : V) := S.M b * (P * S.M c)
  let u (c : V) := revPredict S (Q c)
  let D (z : V) := S.M z * (S.M b * (P * S.M z))
  let loss (c z : V) := r (u c) + revFail (revHit S (Q c) (u c) z) +
    revFail (S.good c z)
  have pointwise (z c : V) : r (D z c) ≤ loss c z := by
    apply revCompare (hl _) (hn _)
    intro hh hg
    apply congrArg r
    change S.M z (S.M b (P (S.M z c))) = u c
    rw [← S.swap c z hg]
    exact hh.2
  calc
    _ ≤ 𝔼 z, 𝔼 c, loss c z := by
      apply le_expect univ_nonempty
      intro z _
      rw [← revMean_perm (D z) r]
      exact expect_le_expect fun c _ => pointwise z c
    _ = 𝔼 c, 𝔼 z, loss c z := expect_comm _ _ _
    _ ≤ 𝔼 c, (r (u c) + revTwoStarts S (Q c) + revRowLoss S c) := by
      apply expect_le_expect
      intro c _
      unfold loss
      rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const]
      exact add_le_add_left (add_le_add_right (revPredict_bound S (Q c)) _) _
    _ = _ := by rw [expect_add_distrib]; rfl

set_option maxRecDepth 100000 in
def revAt (b : V) : ℝ := 𝔼 u, 𝔼 a, revDistance S b a u

set_option maxRecDepth 100000 in
lemma revPredict_mean (P : Equiv.Perm V) :
    (𝔼 b, ((𝔼 a, revDistance S b a (revPredict S (S.M b * P))) +
      revTwoStarts S (S.M b * P))) ≤ 5 * (𝔼 b, revTwoStarts S (S.M b * P)) := by
  calc
    _ ≤ 𝔼 b, ((𝔼 a, 2 * (revTwoStarts S (S.M b * P) +
        revTwoStarts S (S.M a * P))) + revTwoStarts S (S.M b * P)) := by
      apply expect_le_expect
      intro b _
      exact add_le_add (expect_le_expect fun a _ => revDistance_predict S P a b) le_rfl
    _ = _ := by
      simp only [← mul_expect, expect_add_distrib, Fintype.expect_const]
      ring

set_option maxRecDepth 100000 in
lemma revOuter_bound (P : Equiv.Perm V) :
    (𝔼 b, revAt S b) ≤
      5 * (𝔼 c, 𝔼 b, revTwoStarts S (S.M b * (P * S.M c))) + revMissing S := by
  let loss (b c : V) := (𝔼 a, revDistance S b a (revPredict S (S.M b * (P * S.M c)))) +
    revTwoStarts S (S.M b * (P * S.M c))
  calc
    _ ≤ 𝔼 b, ((𝔼 c, loss b c) + revMissing S) := by
      apply expect_le_expect
      intro b _
      exact revCouple S P b (fun u => 𝔼 a, revDistance S b a u)
        (fun _ => expect_nonneg fun _ _ => revDistance_nn S _ _ _)
        (fun _ => expect_le univ_nonempty fun _ _ => revDistance_le S _ _ _)
    _ = (𝔼 c, 𝔼 b, loss b c) + revMissing S := by
      rw [expect_add_distrib, Fintype.expect_const, expect_comm]
    _ ≤ _ := by
      rw [mul_expect]
      exact add_le_add (expect_le_expect fun c _ => revPredict_mean S (P * S.M c)) le_rfl

set_option maxRecDepth 100000 in
theorem rev_triple_bound [Fintype W] [Nonempty W] (T : W → Equiv.Perm V) :
    (𝔼 b, revAt S b) ≤ 5 * revConcentration S T + revMissing S := by
  calc
    _ ≤ 𝔼 w, (5 * (𝔼 c, 𝔼 b, revTwoStarts S (S.M b * (T w * S.M c))) +
        revMissing S) := le_expect univ_nonempty fun w _ => revOuter_bound S (T w)
    _ = _ := by
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      rfl

omit [Fintype V] [Nonempty V] in
set_option maxRecDepth 100000 in
def revTwist (h a x : V) : V := S.M h (S.M a x)

omit [Fintype V] [Nonempty V] in
set_option maxRecDepth 100000 in
def revTwistGood (h a x : V) : Prop :=
  S.good a x ∧ S.good h (S.M a x)

omit [Fintype V] [Nonempty V] in
set_option maxRecDepth 100000 in
lemma revTwist_symm (h a x : V) (hg : revTwistGood S h a x) :
    revTwistGood S h x a ∧ revTwist S h a x = revTwist S h x a := by
  have hs := S.swap a x hg.1
  exact ⟨⟨S.symm _ _ hg.1, hs ▸ hg.2⟩, congrArg (S.M h) hs⟩

omit [Fintype V] [Nonempty V] in
set_option maxRecDepth 100000 in
lemma revTwist_inj (h a : V) : Function.Injective (revTwist S h a) :=
  fun _ _ he => (S.M a).injective ((S.M h).injective he)

omit [Fintype V] [Nonempty V] in
set_option maxRecDepth 100000 in
def revChain (h a x c : V) : Prop :=
  revTwistGood S h a x ∧ revTwistGood S h c (revTwist S h a x)

omit [Fintype V] [Nonempty V] in

set_option maxRecDepth 100000 in
def revAssoc (h a x c : V) : Prop :=
  revTwistGood S h a x ∧ revTwistGood S h (revTwist S h a x) c ∧
  revTwistGood S h x c ∧ revTwistGood S h a (revTwist S h x c) ∧
  revTwist S h (revTwist S h a x) c = revTwist S h a (revTwist S h x c)

omit [Fintype V] [Nonempty V] in
set_option maxRecDepth 100000 in
lemma revAssoc_of_chains (h a x c : V) (h₁ : revChain S h a x c)
    (h₂ : revChain S h c x a)
    (he : S.M a (S.M h (S.M c x)) = S.M c (S.M h (S.M a x))) :
    revAssoc S h a x c := by
  obtain ⟨hl, el⟩ := revTwist_symm S _ _ _ h₁.2
  obtain ⟨hr, er⟩ := revTwist_symm S _ _ _ h₂.1
  refine ⟨h₁.1, hl, hr, ?_, ?_⟩
  · rw [← er]
    exact h₂.2
  · rw [← el, ← er]
    exact congrArg (S.M h) he.symm

set_option maxRecDepth 100000 in
def revTwistLoss (h : V) : ℝ :=
  𝔼 a, 𝔼 x, revFail (revTwistGood S h a x)

set_option maxRecDepth 100000 in
def revAssocLoss (h : V) : ℝ :=
  𝔼 c, 𝔼 a, 𝔼 x, revFail (revAssoc S h a x c)

omit [Nonempty V] in
set_option maxRecDepth 100000 in
lemma revTwist_row (h a : V) :
    (𝔼 x, revFail (revTwistGood S h a x)) ≤ revRowLoss S a + revRowLoss S h := by
  calc
    _ ≤ 𝔼 x, (revFail (S.good a x) + revFail (S.good h (S.M a x))) :=
      expect_le_expect fun _ _ => revFail_union fun h₁ h₂ => ⟨h₁, h₂⟩
    _ = _ := by
      rw [expect_add_distrib, revMean_perm (S.M a) (fun x => revFail (S.good h x))]
      rfl

set_option maxRecDepth 100000 in
lemma revTwist_loss (h : V) : revTwistLoss S h ≤ revMissing S + revRowLoss S h := by
  calc
    _ ≤ 𝔼 a, (revRowLoss S a + revRowLoss S h) :=
      expect_le_expect fun a _ => revTwist_row S h a
    _ = _ := by rw [expect_add_distrib, Fintype.expect_const]; rfl

omit [Nonempty V] in
set_option maxRecDepth 100000 in
lemma revChain_loss (h a c : V) :
    (𝔼 x, revFail (revChain S h a x c)) ≤
      revRowLoss S a + revRowLoss S h + (revRowLoss S c + revRowLoss S h) := by
  calc
    _ ≤ 𝔼 x, (revFail (revTwistGood S h a x) +
        revFail (revTwistGood S h c ((S.M h * S.M a) x))) :=
      expect_le_expect fun _ _ => revFail_union fun h₁ h₂ => ⟨h₁,h₂⟩
    _ ≤ _ := by
      rw [expect_add_distrib, revMean_perm (S.M h * S.M a) (fun x =>
        revFail (revTwistGood S h c x))]
      exact add_le_add (revTwist_row S h a) (revTwist_row S h c)

omit [Nonempty V] in
set_option maxRecDepth 100000 in
lemma revAssoc_row (h a c : V) :
    (𝔼 x, revFail (revAssoc S h a x c)) ≤
      (revRowLoss S a + revRowLoss S h + (revRowLoss S c + revRowLoss S h)) +
      (revRowLoss S c + revRowLoss S h + (revRowLoss S a + revRowLoss S h)) +
      revDistance S h a c := by
  calc
    _ ≤ 𝔼 x, (revFail (revChain S h a x c) + revFail (revChain S h c x a) +
        revFail (S.M a (S.M h (S.M c x)) = S.M c (S.M h (S.M a x)))) := by
      apply expect_le_expect
      intro x _
      refine (revFail_union (p := revChain S h a x c ∧ revChain S h c x a)
        (q := S.M a (S.M h (S.M c x)) = S.M c (S.M h (S.M a x)))
        (fun hc => revAssoc_of_chains S _ _ _ _ hc.1 hc.2)).trans ?_
      exact add_le_add (revFail_union And.intro) le_rfl
    _ ≤ _ := by
      rw [expect_add_distrib, expect_add_distrib]
      exact add_le_add (add_le_add (revChain_loss S h a c) (revChain_loss S h c a)) le_rfl

set_option maxRecDepth 100000 in
lemma revAssoc_loss (h : V) :
    revAssocLoss S h ≤ 4 * revMissing S + 4 * revRowLoss S h + revAt S h := by
  apply (expect_le_expect (s := univ) (fun c _ =>
    expect_le_expect (s := univ) fun a _ => revAssoc_row S h a c)).trans
  simp only [expect_add_distrib, Fintype.expect_const, revMissing, revAt]
  exact le_of_eq (by ring)

set_option maxRecDepth 100000 in
theorem rev_twist_bound [Fintype W] [Nonempty W] (T : W → Equiv.Perm V) :
    ∃ h : V, revTwistLoss S h + revAssocLoss S h ≤
      5 * revConcentration S T + 11 * revMissing S := by
  have avg : (𝔼 h, (revTwistLoss S h + revAssocLoss S h)) ≤
      5 * revConcentration S T + 11 * revMissing S := by
    calc
      _ ≤ 𝔼 h, (revMissing S + revRowLoss S h +
          (4 * revMissing S + 4 * revRowLoss S h + revAt S h)) :=
        expect_le_expect fun h _ => add_le_add (revTwist_loss S h) (revAssoc_loss S h)
      _ ≤ _ := by
        simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect]
        have hh : (𝔼 h, revRowLoss S h) = revMissing S := rfl
        rw [hh]
        linarith only [rev_triple_bound S T]
  obtain ⟨h, _, hh⟩ := exists_le_of_expect_le univ_nonempty avg
  exact ⟨h, hh⟩

end Long713
end

namespace Long713

variable {V W : Type*} [Fintype V]

set_option maxRecDepth 100000 in
lemma revFail_sum (p : V → Prop) :
    (∑ a, revFail (p a)) = (↑(#{a | ¬ p a}) : ℝ) := by
  rw [natCast_card_filter]
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [revFail, h]

set_option maxRecDepth 100000 in
lemma revMean₂_sum (p : V → V → Prop) :
    (𝔼 a, 𝔼 b, revFail (p a b)) =
      (↑(∑ a, #{b | ¬ p a b}) : ℝ) / (Fintype.card V : ℝ)^2 := by
  simp only [Fintype.expect_eq_sum_div_card, revFail_sum, ← sum_div, div_div,
    Nat.cast_sum, pow_two]

set_option maxRecDepth 100000 in
lemma revMean₂_card (p : V → V → Prop) :
    (𝔼 a, 𝔼 b, revFail (p a b)) =
      (↑(Nat.card {z : V × V // ¬ p z.1 z.2}) : ℝ) / (Fintype.card V : ℝ)^2 := by
  rw [revMean₂_sum, Nat.card_eq_fintype_card, Fintype.card_subtype,
    natCast_card_filter, Fintype.sum_prod_type]
  simp only [Nat.cast_sum, natCast_card_filter]

set_option maxRecDepth 100000 in
lemma revMean₃_sum (p : V → V → V → Prop) :
    (𝔼 c, 𝔼 a, 𝔼 b, revFail (p a b c)) =
      (↑(∑ a, ∑ b, #{c | ¬ p a b c}) : ℝ) / (Fintype.card V : ℝ)^3 := by
  rw [expect_comm]
  have inner (a : V) : (𝔼 c, 𝔼 b, revFail (p a b c)) =
      (↑(∑ b, #{c | ¬ p a b c}) : ℝ) / (Fintype.card V : ℝ)^2 := by
    rw [expect_comm, revMean₂_sum]
  simp_rw [inner, Fintype.expect_eq_sum_div_card, ← sum_div, div_div]
  rw [← pow_succ, Nat.cast_sum]

set_option maxRecDepth 100000 in
lemma revMissing_nn (S : RevRows V) : 0 ≤ revMissing S :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => revFail_nn _

set_option maxRecDepth 100000 in
lemma revConcentration_nn (S : RevRows V) [Fintype W] (T : W → Equiv.Perm V) :
    0 ≤ revConcentration S T :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => revFail_nn _

set_option maxRecDepth 100000 in
theorem rev_recovery_input (S : RevRows V) [Nonempty V] [Fintype W] [Nonempty W]
    (T : W → Equiv.Perm V) (s : ℕ) (hs : 0 < s) (hsmall : 400 * s < Fintype.card V)
    (herror : 5 * revConcentration S T + 11 * revMissing S ≤
      ((s : ℝ) / Fintype.card V)^3) :
    ∃ h, (∑ a, ∑ b, #{x | ¬ revAssoc S h a b x}) ≤ s^3 ∧
      (∑ a, #{b | ¬ S.good a b}) ≤ s * Fintype.card V := by
  obtain ⟨h, hh⟩ := rev_twist_bound S T
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  refine ⟨h, ?_, ?_⟩
  · have hg : 0 ≤ revTwistLoss S h :=
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => revFail_nn _
    have ha := (le_add_of_nonneg_left hg).trans (hh.trans herror)
    unfold revAssocLoss at ha
    rw [revMean₃_sum (revAssoc S h), div_pow] at ha
    exact_mod_cast (div_le_div_iff_of_pos_right (pow_pos hn 3)).mp ha
  · have hlo : 0 ≤ (s : ℝ) / Fintype.card V := by positivity
    have hhi : (s : ℝ) / Fintype.card V ≤ 1 := by
      rw [div_le_iff₀ hn, one_mul]
      exact_mod_cast (show s ≤ Fintype.card V by omega)
    have hpow : ((s : ℝ) / Fintype.card V)^3 ≤ (s : ℝ) / Fintype.card V := by
      rw [pow_succ, pow_two]
      exact mul_le_of_le_one_left hlo ((mul_le_of_le_one_left hlo hhi).trans hhi)
    have hm : revMissing S ≤ (s : ℝ) / Fintype.card V := by
      linarith only [herror, hpow, revMissing_nn S, revConcentration_nn S T]
    unfold revMissing revRowLoss at hm
    rw [revMean₂_sum, div_le_iff₀ (pow_pos hn 2)] at hm
    rw [show (s : ℝ) / Fintype.card V * (Fintype.card V : ℝ)^2 =
      (s : ℝ) * Fintype.card V by field_simp] at hm
    exact_mod_cast hm

end Long713

end

section

open Finset Function
open scoped Classical BigOperators
noncomputable section
namespace Long713

variable {V W I : Type*}

set_option maxRecDepth 100000 in
lemma revMean_prod [Fintype V] [Fintype W] (f : V × W → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) :=
  expect_product univ univ f

set_option maxRecDepth 100000 in
lemma revMean_mono [Fintype V] {p q : V → Prop} (h : ∀ x, p x → q x) :
    (𝔼 x, revFail (q x)) ≤ 𝔼 x, revFail (p x) := by
  apply expect_le_expect
  intro x _
  by_cases hp : p x
  · simp [revFail, hp, h _ hp]
  · rw [show revFail (p x) = 1 by simp [revFail, hp]]
    exact revFail_le _

set_option maxRecDepth 100000 in
lemma revMean_union [Fintype V] {p q r : V → Prop} (h : ∀ x, p x → q x → r x) :
    (𝔼 x, revFail (r x)) ≤ (𝔼 x, revFail (p x)) + (𝔼 x, revFail (q x)) := by
  rw [← expect_add_distrib]
  exact expect_le_expect fun x _ => revFail_union (h x)

set_option maxRecDepth 100000 in
lemma revMean_forall [Fintype I] [Fintype V] {p : I → V → Prop} {k : ℝ}
    (h : ∀ i, (𝔼 x, revFail (p i x)) ≤ k) :
    (𝔼 x, revFail (∀ i, p i x)) ≤ (Fintype.card I : ℝ) * k := by
  calc
    _ ≤ 𝔼 x, ∑ i, revFail (p i x) := by
      apply expect_le_expect
      intro x _
      by_cases hp : ∀ i, p i x
      · rw [show revFail (∀ i, p i x) = 0 by simp [revFail, hp]]
        exact sum_nonneg fun _ _ => revFail_nn _
      · obtain ⟨i,hi⟩ := not_forall.mp hp
        apply (revFail_le _).trans
        rw [← show revFail (p i x) = 1 by simp [revFail, hi]]
        exact single_le_sum (f := fun j => revFail (p j x))
          (fun j _ => revFail_nn _) (mem_univ i)
    _ ≤ ∑ _ : I, k := by
      rw [expect_sum_comm]
      exact sum_le_sum fun i _ => h i
    _ = _ := by simp

set_option maxRecDepth 100000 in
lemma revMean_count [Fintype V] (p : V → Prop) :
    (𝔼 x, revFail (p x)) = (↑(#{x | ¬ p x}) : ℝ) / Fintype.card V := by
  rw [Fintype.expect_eq_sum_div_card, revFail_sum]

set_option maxRecDepth 100000 in
lemma revMean_update [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (i : I) (f : (I → V) → ℝ) :
    (𝔼 a, f a) = 𝔼 a, 𝔼 x, f (update a i x) := by
  let swap : ((I → V) × V) → ((I → V) × V) := fun p => (update p.1 i p.2, p.1 i)
  have hi : Involutive swap := by
    rintro ⟨a,x⟩
    simp [swap, update_idem]
  have h := revMean_perm hi.toPerm (fun p => f p.1)
  rw [revMean_prod, revMean_prod] at h
  simp only [Fintype.expect_const] at h
  exact h.symm

set_option maxRecDepth 100000 in
lemma revMean_pair [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (i j : I) (hij : i ≠ j) (f : V → V → ℝ) :
    (𝔼 a : I → V, f (a i) (a j)) = 𝔼 x, 𝔼 y, f x y := by
  rw [revMean_update i, revMean_update j]
  simp only [update_self, update_of_ne hij.symm, Fintype.expect_const]
  exact expect_comm _ _ _

set_option maxRecDepth 100000 in
lemma revMean_transfer [Fintype V] [Fintype W] (p : V → Prop) (q : W → Prop)
    (hc : Fintype.card V = Fintype.card W)
    (f : V → W) (g : W → V) (hinv : ∀ x, p x → g (f x) = x)
    (hgood : ∀ x, p x → q (f x)) :
    (𝔼 y, revFail (q y)) ≤ 𝔼 x, revFail (p x) := by
  have good : (univ.filter p).card ≤ (univ.filter q).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _, hgood x (mem_filter.mp hx).2⟩
    · intro x hx y hy he
      rw [← hinv x (mem_filter.mp hx).2, ← hinv y (mem_filter.mp hy).2, he]
  have bad : #{y | ¬ q y} ≤ #{x | ¬ p x} := by
    have hp := card_filter_add_card_filter_not (s := univ) p
    have hq := card_filter_add_card_filter_not (s := univ) q
    rw [card_univ] at hp hq
    omega
  rw [revMean_count, revMean_count, hc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bad) (by positivity)

set_option maxRecDepth 100000 in
abbrev RevIndex (V : Type*) := (Fin 253 → V) × V × V

set_option maxRecDepth 100000 in
def revPack (f : Fin 256 → V) : RevIndex V :=
  (fun i => f ⟨i.val+1,by omega⟩, f 0, f 254)

set_option maxRecDepth 100000 in
def revUnpack (p : RevIndex V) (i : Fin 256) : V :=
  if i.val = 0 then p.2.1 else
  if h : i.val < 254 then p.1 ⟨i.val-1,by omega⟩ else p.2.2

set_option maxRecDepth 100000 in
lemma revUnpack_pack (f : Fin 256 → V) (i : Fin 256) (hi : i.val < 255) :
    revUnpack (revPack f) i = f i := by
  unfold revUnpack revPack
  split
  · apply congrArg f; apply Fin.ext; simp; omega
  · split <;> apply congrArg f <;> apply Fin.ext <;> simp <;> omega

variable (S : RevRows V)

set_option maxRecDepth 100000 in
def revSteps (w : Fin 253 → V) : ℕ → Equiv.Perm V
  | 0 => 1
  | n+1 =>
    if h : n < 253 then S.M (w ⟨n,h⟩) * revSteps w n else revSteps w n

set_option maxRecDepth 100000 in
def revInternal (w : Fin 253 → V) : Equiv.Perm V := revSteps S w 253

set_option maxRecDepth 100000 in
def revPath (p : RevIndex V) (i : Fin 256) : Equiv.Perm V :=
  if i.val = 0 then 1 else
  if i.val = 255 then S.M p.2.2 * (revInternal S p.1 * S.M p.2.1) else
    revSteps S p.1 (i.val-1) * S.M p.2.1

set_option maxRecDepth 100000 in
lemma revPath_start (p : RevIndex V) : revPath S p 0 = 1 := by simp [revPath]

set_option maxRecDepth 100000 in
lemma revPath_end (p : RevIndex V) :
    revPath S p 255 = S.M p.2.2 * (revInternal S p.1 * S.M p.2.1) := by simp [revPath]

set_option maxRecDepth 100000 in
lemma revPath_step (p : RevIndex V) (i : Fin 256) (hi : i.val < 255) :
    revPath S p (i+1) = S.M (revUnpack p i) * revPath S p i := by
  have hi' : (i+1).val = i.val+1 := by
    rw [Fin.val_add, Nat.mod_eq_of_lt (by simp; omega)]
    rfl
  unfold revPath revUnpack
  rw [hi', if_neg (by omega : i.val+1 ≠ 0)]
  by_cases h : i.val = 0
  · simp [h, revSteps]
  by_cases ht : i.val < 254
  · rw [if_neg (by omega : i.val + 1 ≠ 255), if_neg h, dif_pos ht, if_neg h,
      if_neg (by omega : i.val ≠ 255), Nat.add_sub_cancel]
    have e := revSteps.eq_2 S p.1 (i.val-1)
    rw [dif_pos (by omega : i.val-1 < 253), show (i.val - 1).succ = i.val by omega] at e
    rw [e, mul_assoc]
  · rw [if_pos (by omega : i.val+1 = 255), if_neg h, dif_neg ht, if_neg h,
      if_neg (by omega : i.val ≠ 255), show i.val-1 = 253 by omega]
    rfl

set_option maxRecDepth 100000 in
def revVertex (p : RevIndex V) (x : V) (i : Fin 256) : V := revPath S p i x
set_option maxRecDepth 100000 in
def revLabel (a : Fin 256 → V) (i : Fin 256) : V := S.M (a i) (a (i+1))
set_option maxRecDepth 100000 in
def revValid (a : Fin 256 → V) : Prop := ∀ i, S.good (a i) (a (i+1))

set_option maxRecDepth 100000 in
lemma revPath_inverse (a : Fin 256 → V) (ha : revValid S a) :
    revVertex S (revPack (revLabel S a)) (a 0) = a := by
  funext i
  induction i using Fin.induction with
  | zero => simp [revVertex, revPath_start]
  | succ i ih =>
    have hi : i.castSucc.val < 255 := i.isLt
    have he : i.succ = i.castSucc + 1 := by
      ext
      rw [Fin.val_add, Nat.mod_eq_of_lt (by simp; omega)]
      rfl
    unfold revVertex at *
    rw [he, revPath_step S _ _ hi, Equiv.Perm.mul_apply, ih, revUnpack_pack _ _ hi,
      revLabel, ← S.swap _ _ (S.rev _ _ (ha i.castSucc)), S.inv]

set_option maxRecDepth 100000 in
def revEncoded (ok : (Fin 256 → V) → Prop) (p : RevIndex V) (x : V) : Prop :=
  ok (revVertex S p x) ∧
  ∀ i : Fin 256, i.val < 255 → revLabel S (revVertex S p x) i = revUnpack p i

set_option maxRecDepth 100000 in
lemma revPath_transfer [Fintype V] (ok : (Fin 256 → V) → Prop)
    (hok : ∀ a, ok a → revValid S a) :
    (𝔼 p, 𝔼 x, revFail (revEncoded S ok p x)) ≤ 𝔼 a, revFail (ok a) := by
  rw [← revMean_prod (fun t : RevIndex V × V => revFail (revEncoded S ok t.1 t.2))]
  apply revMean_transfer ok (fun t : RevIndex V × V => revEncoded S ok t.1 t.2) _
    (fun a => (revPack (revLabel S a), a 0)) (fun t => revVertex S t.1 t.2)
  · exact fun a ha => revPath_inverse S a (hok _ ha)
  · intro a ha
    change revEncoded S ok (revPack (revLabel S a)) (a 0)
    unfold revEncoded
    rw [revPath_inverse S a (hok _ ha)]
    exact ⟨ha, fun i hi => (revUnpack_pack _ _ hi).symm⟩
  · simp only [RevIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [show 256 = 253+1+1+1 by decide, pow_succ, pow_succ, pow_succ]
    simp only [mul_assoc]

set_option maxRecDepth 100000 in
lemma revClosing (p : RevIndex V) (x : V) (ha : revValid S (revVertex S p x)) :
    S.good x (revPath S p 255 x) ∧
      S.M x (revPath S p 255 x) = revLabel S (revVertex S p x) 255 := by
  have e : (255 : Fin 256) + 1 = 0 := by decide
  have h := ha 255
  simp only [revVertex, e, revPath_start, Equiv.Perm.one_apply] at h
  simp only [revLabel, revVertex, e, revPath_start, Equiv.Perm.one_apply]
  exact ⟨S.symm _ _ h, (S.swap _ _ h).symm⟩

end Long713
end

end

section

open SimpleGraph Finset
open scoped Classical
namespace Long713

variable {V : Type*}

set_option maxRecDepth 100000 in
def sideSymbol (x p : Fin 256 → V) (u : Fin 256 → Fin 2 → V)
    (i : Fin 256) (r : Fin 4) : V :=
  ![x i, p i, u i 0, u i 1] r

set_option maxRecDepth 100000 in
structure RingInjective (x p : Fin 2 → Fin 256 → V) (u : Fin 2 → Fin 256 → Fin 2 → V) : Prop where
  points : ∀ j i j' i', x j i = x j' i' → j = j' ∧ i = i'
  labels : ∀ j i j' i', p j i = p j' i' ↔ i = i' ∧ (i.val < 255 ∨ j = j')
  witnesses : ∀ j i k j' i' k', u j i k = u j' i' k' → j = j' ∧ i = i' ∧ k = k'
  point_label : ∀ j i j' i', x j i ≠ p j' i'
  point_wit : ∀ j i j' i' k', x j i ≠ u j' i' k'
  label_wit : ∀ j i j' i' k', p j i ≠ u j' i' k'

set_option maxRecDepth 100000 in
inductive RingSlot where
  | vertex (j : Fin 2) (i : Fin 256)
  | tag (j : Fin 2) (i : Fin 256)
  | witness (j : Fin 2) (i : Fin 256) (k : Fin 2)

set_option maxRecDepth 100000 in
def ringEval (x p : Fin 2 → Fin 256 → V) (u : Fin 2 → Fin 256 → Fin 2 → V) :
    RingSlot → V
  | .vertex j i => x j i
  | .tag j i => p j i
  | .witness j i k => u j i k

set_option maxRecDepth 100000 in
lemma RingInjective.transfer {W : Type*}
    {x p : Fin 2 → Fin 256 → V} {u : Fin 2 → Fin 256 → Fin 2 → V}
    {a b : Fin 2 → Fin 256 → W} {c : Fin 2 → Fin 256 → Fin 2 → W}
    (h : RingInjective x p u) (h' : RingInjective a b c) {s t : RingSlot}
    (e : ringEval x p u s = ringEval x p u t) : ringEval a b c s = ringEval a b c t := by
  cases s <;> cases t <;> simp only [ringEval] at e ⊢
  · obtain ⟨rfl,rfl⟩ := h.points _ _ _ _ e
    rfl
  · exact False.elim (h.point_label _ _ _ _ e)
  · exact False.elim (h.point_wit _ _ _ _ _ e)
  · exact False.elim (h.point_label _ _ _ _ e.symm)
  · exact (h'.labels _ _ _ _).mpr ((h.labels _ _ _ _).mp e)
  · exact False.elim (h.label_wit _ _ _ _ _ e)
  · exact False.elim (h.point_wit _ _ _ _ _ e.symm)
  · exact False.elim (h.label_wit _ _ _ _ _ e.symm)
  · obtain ⟨rfl,rfl,rfl⟩ := h.witnesses _ _ _ _ _ _ e
    rfl

set_option maxRecDepth 100000 in
def ringPoint (j : Fin 2) (i : Fin 256) := point j i.val
set_option maxRecDepth 100000 in
def ringLabel (j : Fin 2) (i : Fin 256) := label j i.val
set_option maxRecDepth 100000 in
def ringIndex := ringEval ringPoint ringLabel wit

set_option maxRecDepth 100000 in
lemma ringIndex_injective : RingInjective ringPoint ringLabel wit := by
  constructor
  · intro j i j' i' e
    have h := congrArg Fin.val e
    simp only [ringPoint,point,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt i'.isLt] at h
    omega
  · intro j i j' i'
    simp only [Fin.ext_iff,ringLabel,label,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt i'.isLt]
    split_ifs <;> omega
  · intro j i k j' i' k' e
    have h := congrArg Fin.val e
    simp only [wit] at h
    omega
  · intro j i jj ii e
    have h := point_lt j i.val
    change (ringPoint j i).val < 512 at h
    rw [e] at h
    simp only [ringLabel,label] at h
    omega
  · intro j i j' i' k' e
    have h := point_lt j i.val
    rw [← show ringPoint j i = point j i.val from rfl,e] at h
    exact wit_ge _ _ _ (lt_trans h (by decide))
  · intro j i j' i' k' e
    have h := triple_lt (j := j) (i := i) (v := ringLabel j i) (Or.inr (Or.inr rfl))
    rw [e] at h
    exact wit_ge _ _ _ h

set_option maxRecDepth 100000 in
lemma ringIndex_surjective : Function.Surjective ringIndex := by
  intro v
  by_cases h : v.val < 512
  · let j : Fin 2 := ⟨v.val / 256, by omega⟩
    let i : Fin 256 := ⟨v.val % 256, by omega⟩
    refine ⟨.vertex j i, ?_⟩
    apply Fin.ext
    simp only [ringIndex,ringEval,ringPoint,point,Nat.mod_eq_of_lt i.isLt,j,i]
    omega
  by_cases hl : v.val < 768
  · let i : Fin 256 := ⟨v.val - 512, by omega⟩
    refine ⟨.tag 0 i, ?_⟩
    apply Fin.ext
    simp only [ringIndex,ringEval,ringLabel,label,Nat.mod_eq_of_lt i.isLt,i,Fin.val_zero,ite_self]
    omega
  by_cases hl' : v.val = 768
  · exact ⟨.tag 1 255,Fin.ext (show 768 = v.val from hl'.symm)⟩
  let j : Fin 2 := ⟨(v.val - 769) / 512, by omega⟩
  let i : Fin 256 := ⟨(v.val - 769) % 512 / 2, by omega⟩
  let k : Fin 2 := ⟨(v.val - 769) % 2, by omega⟩
  refine ⟨.witness j i k, ?_⟩
  apply Fin.ext
  simp only [ringIndex,ringEval,wit,j,i,k]
  omega

set_option maxRecDepth 100000 in
lemma point_succ_ring (j : Fin 2) (i : Fin 256) :
    point j (i.val + 1) = ringPoint j (i + 1) := by
  apply Fin.ext
  simp [ringPoint, point, Fin.val_add]

set_option maxRecDepth 100000 in
theorem rings_copy (G : SimpleGraph V) (x p : Fin 2 → Fin 256 → V)
    (u : Fin 2 → Fin 256 → Fin 2 → V) (h : RingInjective x p u)
    (hadj : ∀ j i k, G.Adj (x j i) (u j i k) ∧ G.Adj (x j (i+1)) (u j i k) ∧
      G.Adj (p j i) (u j i k)) : Nonempty (H.Copy G) := by
  let f : Fin 1793 → V := ringEval x p u ∘ Function.surjInv ringIndex_surjective
  have hf (s : RingSlot) : f (ringIndex s) = ringEval x p u s :=
    ringIndex_injective.transfer h (Function.surjInv_eq ringIndex_surjective _)
  have hi : Function.Injective f := by
    intro a b e
    have he := h.transfer ringIndex_injective
      (s := Function.surjInv ringIndex_surjective a)
      (t := Function.surjInv ringIndex_surjective b) e
    exact (Function.surjInv_eq ringIndex_surjective a).symm.trans
      (he.trans (Function.surjInv_eq ringIndex_surjective b))
  have ha {v : Fin 1793} {j : Fin 2} {i : Fin 256} {k : Fin 2} (hv : InTriple j i v) :
      G.Adj (f v) (f (wit j i k)) := by
    have hx (i : Fin 256) : f (point j i.val) = x j i := hf (.vertex j i)
    have hp : f (label j i.val) = p j i := hf (.tag j i)
    have hw : f (wit j i k) = u j i k := hf (.witness j i k)
    rw [hw]
    rcases hv with rfl | rfl | rfl
    · rw [hx]
      exact (hadj j i k).1
    · rw [point_succ_ring,ringPoint,hx]
      exact (hadj j i k).2.1
    · rw [hp]
      exact (hadj j i k).2.2
  refine ⟨⟨⟨f,?_⟩,hi⟩⟩
  intro v w hvw
  rcases ((fromRel_adj _ _ _).mp hvw).2 with
    ⟨j,i,k,hv,rfl⟩ | ⟨j,i,k,hw,rfl⟩
  · exact ha hv
  · exact (ha hw).symm

set_option maxRecDepth 100000 in
lemma label_matches (p : Fin 2 → Fin 256 → V) (inj : ∀ j, Function.Injective (p j))
    (share : ∀ i, p 0 i = p 1 i ↔ i.val < 255) (j : Fin 2) (i : Fin 256)
    (j' : Fin 2) (i' : Fin 256) :
    p j i = p j' i' ↔ i = i' ∧ (i.val < 255 ∨ j = j') := by
  have he (a b : Fin 2) (k : Fin 256) : p a k = p b k ↔ k.val < 255 ∨ a = b := by
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · simpa using share k
    · simpa [eq_comm] using share k
    · simp
  constructor
  · intro e
    have eq : i = i' := by
      by_cases hi : i.val < 255
      · exact inj j' (((he j j' i).mpr (Or.inl hi)).symm.trans e)
      by_cases hi' : i'.val < 255
      · exact inj j (e.trans ((he j' j i').mpr (Or.inl hi')))
      omega
    subst i'
    exact ⟨rfl, (he j j' i).mp e⟩
  · rintro ⟨rfl,hh⟩
    exact (he j j' i).mpr hh

set_option maxRecDepth 100000 in
def witSlot (k : Fin 2) : Fin 4 := ⟨k.val + 2, by omega⟩

set_option maxRecDepth 100000 in
lemma sideSymbol_wit (x p : Fin 256 → V) (u : Fin 256 → Fin 2 → V)
    (i : Fin 256) (k : Fin 2) : sideSymbol x p u i (witSlot k) = u i k := by
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;> rfl

set_option maxRecDepth 100000 in
lemma ringInjective_of_symbols (x p : Fin 2 → Fin 256 → V) (u : Fin 2 → Fin 256 → Fin 2 → V)
    (inside : ∀ j, Function.Injective
      (fun t : Fin 256 × Fin 4 => sideSymbol (x j) (p j) (u j) t.1 t.2))
    (apart : ∀ j j', j ≠ j' → ∀ i r i' r', r' ≠ 1 →
      sideSymbol (x j) (p j) (u j) i r ≠ sideSymbol (x j') (p j') (u j') i' r')
    (share : ∀ i, p 0 i = p 1 i ↔ i.val < 255) : RingInjective x p u := by
  have matchSlots (j j' : Fin 2) (i : Fin 256) (r : Fin 4) (i' : Fin 256) (r' : Fin 4)
      (hr : r' ≠ 1) (e : sideSymbol (x j) (p j) (u j) i r =
        sideSymbol (x j') (p j') (u j') i' r') : j = j' ∧ i = i' ∧ r = r' := by
    by_cases hj : j = j'
    · subst j'
      exact ⟨rfl, Prod.mk.inj (inside j (a₁ := (i,r)) (a₂ := (i',r')) e)⟩
    · exact False.elim (apart j j' hj i r i' r' hr e)
  have hs (k : Fin 2) : witSlot k ≠ 1 := by simp only [ne_eq, Fin.ext_iff, witSlot, Fin.val_one]; omega
  have h0 (k : Fin 2) : (0 : Fin 4) ≠ witSlot k := by simp only [ne_eq, Fin.ext_iff, witSlot, Fin.val_zero]; omega
  constructor
  · intro j i j' i' e
    have hh := matchSlots j j' i 0 i' 0 (by decide) e
    exact ⟨hh.1,hh.2.1⟩
  · apply label_matches p _ share
    intro j i i' e
    exact (Prod.mk.inj (inside j (a₁ := (i,1)) (a₂ := (i',1)) e)).1
  · intro j i k j' i' k' e
    obtain ⟨hj,hi,hk⟩ := matchSlots j j' i (witSlot k) i' (witSlot k') (hs k')
      (by rw [sideSymbol_wit,sideSymbol_wit]; exact e)
    refine ⟨hj,hi,?_⟩
    exact Fin.ext (Nat.add_right_cancel (show k.val + 2 = k'.val + 2 from congrArg Fin.val hk))
  · intro j i j' i' e
    exact (show (1:Fin 4) ≠ 0 by decide) (matchSlots j' j i' 1 i 0 (by decide) e.symm).2.2
  · intro j i j' i' k' e
    exact h0 k' (matchSlots j j' i 0 i' (witSlot k') (hs k')
      (by rw [sideSymbol_wit]; exact e)).2.2
  · intro j i j' i' k' e
    exact hs k' (matchSlots j j' i 1 i' (witSlot k') (hs k')
      (by rw [sideSymbol_wit]; exact e)).2.2.symm

set_option maxRecDepth 100000 in
lemma ringInjective_of_marks (x p : Fin 2 → Fin 256 → V) (u : Fin 2 → Fin 256 → Fin 2 → V)
    {σ : Type*} (w : Fin 256 → σ) (edgeMark stateMark : V → σ → Prop)
    (ec : ∀ i j, i ≠ j → ∀ v, edgeMark v (w i) → ¬ edgeMark v (w j))
    (sc : ∀ i j, i ≠ j → ∀ v, stateMark v (w i) → ¬ stateMark v (w j))
    (cross : ∀ v s t, edgeMark v s → ¬ stateMark v t)
    (hx : ∀ j i, stateMark (x j i) (w i)) (hp : ∀ j i, edgeMark (p j i) (w i))
    (hu : ∀ j i k, edgeMark (u j i k) (w i))
    (xi : ∀ i, Function.Injective (fun j => x j i))
    (ui : ∀ i, Function.Injective (fun t : Fin 2 × Fin 2 => u t.1 i t.2))
    (pu : ∀ i j j' k, p j i ≠ u j' i k)
    (share : ∀ i, p 0 i = p 1 i ↔ i.val < 255) : RingInjective x p u := by
  have detect {i i' : Fin 256} {a b : V} (ha : edgeMark a (w i))
      (hb : edgeMark b (w i')) (e : a = b) : i = i' :=
    Classical.byContradiction fun h => ec i i' h _ ha (e.symm ▸ hb)
  constructor
  · intro j i j' i' e
    have eq : i = i' := Classical.byContradiction fun h => sc i i' h _ (hx j i) (e.symm ▸ hx j' i')
    subst i'
    exact ⟨xi i e,rfl⟩
  · exact label_matches p (fun j _ _ e => detect (hp j _) (hp j _) e) share
  · intro j i k j' i' k' e
    have eq := detect (hu j i k) (hu j' i' k') e
    subst i'
    obtain ⟨hj,hk⟩ := Prod.mk.inj (ui i (a₁ := (j,k)) (a₂ := (j',k')) e)
    exact ⟨hj,rfl,hk⟩
  · intro j i j' i' e
    exact cross _ (w i') (w i) (hp j' i') (e ▸ hx j i)
  · intro j i j' i' k' e
    exact cross _ (w i') (w i) (hu j' i' k') (e ▸ hx j i)
  · intro j i j' i' k' e
    have eq := detect (hp j i) (hu j' i' k') e
    subst i'
    exact pu i j j' k' e

end Long713

end

section

open SimpleGraph Finset Function
open scoped Classical BigOperators
noncomputable section
namespace Long713

variable {V : Type*} {S : RevRows V} {G : SimpleGraph V}

set_option maxRecDepth 100000 in
structure RevDecoration (S : RevRows V) (G : SimpleGraph V) where
  wit : V → V → Fin 2 → V
  ne : ∀ x y, S.good x y → x ≠ y
  sep : ∀ x y, S.good x y → wit x y 0 ≠ wit x y 1
  adj : ∀ x y, S.good x y → ∀ k, G.Adj x (wit x y k) ∧ G.Adj y (wit x y k) ∧
    G.Adj (S.M x y) (wit x y k)

variable (D : RevDecoration S G)

set_option maxRecDepth 100000 in
abbrev RevSlot := Fin 256 × Fin 4

set_option maxRecDepth 100000 in
def revWits (a : Fin 256 → V) (i : Fin 256) : Fin 2 → V := D.wit (a i) (a (i+1))

set_option maxRecDepth 100000 in
def revSymb (a : Fin 256 → V) (t : RevSlot) : V :=
  sideSymbol a (revLabel S a) (revWits D a) t.1 t.2

set_option maxRecDepth 100000 in
def revSlot (x y : V) (k : Fin 4) : V :=
  ![x, S.M x y, D.wit x y 0, D.wit x y 1] k

set_option maxRecDepth 100000 in
lemma revSymb_eq (a : Fin 256 → V) (i : Fin 256) (k : Fin 4) :
    revSymb D a (i,k) = revSlot D (a i) (a (i+1)) k := rfl

set_option maxRecDepth 100000 in
def revClean (a : Fin 256 → V) : Prop := revValid S a ∧ Injective (revSymb D a)

set_option maxRecDepth 100000 in
lemma revSlot_inj (x y : V) (h : S.good x y) : Injective (revSlot D x y) := by
  have h₁ := D.ne _ _ (S.rev _ _ h)
  have h₂ := (D.adj _ _ h 0).1.ne
  have h₃ := (D.adj _ _ h 1).1.ne
  have h₄ := (D.adj _ _ h 0).2.2.ne
  have h₅ := (D.adj _ _ h 1).2.2.ne
  have h₆ := D.sep _ _ h
  intro r s
  fin_cases r <;> fin_cases s <;>
    simp [revSlot,h₁,h₂,h₃,h₄,h₅,h₆,h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm,h₆.symm]

set_option maxRecDepth 100000 in
lemma revSlot_ne_end (x y : V) (h : S.good x y) (r : Fin 4) : revSlot D x y r ≠ y := by
  have he : S.good y (S.M x y) := by
    rw [S.swap _ _ h]
    exact S.rev _ _ (S.symm _ _ h)
  fin_cases r
  · exact D.ne _ _ h
  · exact (D.ne _ _ he).symm
  · exact (D.adj _ _ h 0).2.1.ne.symm
  · exact (D.adj _ _ h 1).2.1.ne.symm

variable [Fintype V] [DecidableEq V]

set_option maxRecDepth 100000 in
def revCandidates (S : RevRows V) (G : SimpleGraph V) (y t : V) : Finset V :=
  insert t (insert (S.M y t) (G.neighborFinset t))

set_option maxRecDepth 100000 in
lemma revCandidate_left (x y : V) (h : S.good x y) (r : Fin 4) :
    x ∈ revCandidates S G y (revSlot D x y r) := by
  fin_cases r
  · exact mem_insert_self _ _
  · change x ∈ revCandidates S G y (S.M x y)
    rw [revCandidates, S.swap _ _ h, S.inv]
    exact mem_insert_of_mem (mem_insert_self _ _)
  · exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
      (D.adj _ _ h 0).1.symm))
  · exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
      (D.adj _ _ h 1).1.symm))

set_option maxRecDepth 100000 in
lemma revCandidate_right (x y : V) (h : S.good x y) (r : Fin 4) (hr : r ≠ 0) :
    y ∈ revCandidates S G x (revSlot D x y r) := by
  fin_cases r
  · exact False.elim (hr rfl)
  · change y ∈ revCandidates S G x (S.M x y)
    rw [revCandidates, S.inv]
    exact mem_insert_of_mem (mem_insert_self _ _)
  · exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
      (D.adj _ _ h 0).2.1.symm))
  · exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
      (D.adj _ _ h 1).2.1.symm))

set_option maxRecDepth 100000 in
def revCrowd (V : Type*) [Fintype V] (d : ℕ) : ℝ :=
  ((d:ℝ) + 2) / Fintype.card V

set_option maxRecDepth 100000 in
lemma revCandidate_bound (S : RevRows V) (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ t, G.degree t ≤ d) (y t : V) (p : V → Prop)
    (hp : ∀ x, ¬ p x → x ∈ revCandidates S G y t) :
    (𝔼 x, revFail (p x)) ≤ revCrowd V d := by
  have hc : (revCandidates S G y t).card ≤ d+2 := by
    unfold revCandidates
    have h₁ := card_insert_le t (insert (S.M y t) (G.neighborFinset t))
    have h₂ := card_insert_le (S.M y t) (G.neighborFinset t)
    have h₃ := hd t
    rw [← card_neighborFinset_eq_degree] at h₃
    omega
  have hh : #{x | ¬ p x} ≤ d+2 :=
    (card_le_card (show (univ.filter fun x => ¬p x) ⊆ revCandidates S G y t from
      fun x hx => hp x (mem_filter.mp hx).2)).trans hc
  rw [revMean_count, revCrowd]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 100000 in
lemma revSymb_update (a : Fin 256 → V) (i j : Fin 256) (r : Fin 4)
    (x : V) (hi : i ≠ j) (hi' : i+1 ≠ j) :
    revSymb D (update a j x) (i,r) = revSymb D a (i,r) := by
  rw [revSymb_eq, update_of_ne hi, update_of_ne hi', revSymb_eq]

variable [Nonempty V]

set_option maxRecDepth 100000 in
lemma revPair_collision (d : ℕ) (hd : ∀ t, G.degree t ≤ d) (u v : RevSlot) :
    (𝔼 a, revFail (revValid S a → revSymb D a u = revSymb D a v → u = v)) ≤
      revCrowd V d := by
  have hp : 0 ≤ revCrowd V d := by unfold revCrowd; positivity
  obtain ⟨i,r⟩ := u
  obtain ⟨j,s⟩ := v
  by_cases hij : i = j
  · subst j
    apply expect_le univ_nonempty
    intro a _
    have he : revValid S a → revSymb D a (i,r) = revSymb D a (i,s) → (i,r) = (i,s) := by
      intro h eq
      exact Prod.ext rfl (revSlot_inj D _ _ (h i) eq)
    simpa only [revFail, if_pos he] using hp
  have hnext (k : Fin 256) : k+1 ≠ k := by
    intro he
    have := add_right_inj (a := k) |>.mp (he.trans (add_zero k).symm)
    exact (by decide : (1 : Fin 256) ≠ 0) this
  by_cases h : i+1 = j
  · subst j
    by_cases hs : s = 0
    · subst s
      apply expect_le univ_nonempty
      intro a _
      have he : revValid S a → revSymb D a (i,r) = revSymb D a (i+1,0) →
          (i,r) = (i+1,(0 : Fin 4)) := by
        intro hv eq
        exact False.elim (revSlot_ne_end D _ _ (hv i) r eq)
      simpa only [revFail, if_pos he] using hp
    have hi' : i ≠ i+1+1 := by
      intro he
      have e : i + (0 : Fin 256) = i + (1+1) := by rw [add_zero, ← add_assoc]; exact he
      exact (by decide : (0 : Fin 256) ≠ 1+1) (add_left_cancel e)
    rw [revMean_update (i+1+1)]
    apply expect_le univ_nonempty
    intro a _
    apply revCandidate_bound S G d hd (a (i+1)) (revSymb D a (i,r))
    intro x hx
    simp only [Classical.not_imp] at hx
    obtain ⟨hv,eq,_⟩ := hx
    rw [revSymb_update D a i _ r x hi' (hnext _).symm] at eq
    rw [eq, revSymb_eq]
    have hc := revCandidate_right D _ _ (hv (i+1)) s hs
    rw [update_of_ne (hnext _).symm, update_self] at hc
    rw [update_of_ne (hnext _).symm, update_self]
    exact hc
  · rw [revMean_update j]
    apply expect_le univ_nonempty
    intro a _
    apply revCandidate_bound S G d hd (a (j+1)) (revSymb D a (i,r))
    intro x hx
    simp only [Classical.not_imp] at hx
    obtain ⟨hv,eq,_⟩ := hx
    rw [revSymb_update D a i _ r x hij h] at eq
    rw [eq, revSymb_eq, update_self, update_of_ne (hnext j)]
    have hc := revCandidate_left D _ _ (hv j) s
    rw [update_self, update_of_ne (hnext j)] at hc
    exact hc

omit [DecidableEq V] in
set_option maxRecDepth 100000 in
lemma revValid_bound (S : RevRows V) :
    (𝔼 a, revFail (revValid S a)) ≤ 256 * revMissing S := by
  have h (i : Fin 256) : (𝔼 a : Fin 256 → V, revFail (S.good (a i) (a (i+1)))) ≤
      revMissing S := by
    have hi : i ≠ i+1 := by
      intro he
      exact (by decide : (0 : Fin 256) ≠ 1)
        (add_left_cancel ((add_zero i).trans he))
    rw [revMean_pair i (i+1) hi (fun x y => revFail (S.good x y))]
    exact le_rfl
  simpa [revValid] using revMean_forall (p := fun (i : Fin 256) (a : Fin 256 → V) =>
    S.good (a i) (a (i+1))) h

set_option maxRecDepth 100000 in
lemma revClean_bound (d : ℕ) (hd : ∀ t, G.degree t ≤ d) :
    (𝔼 a, revFail (revClean D a)) ≤
      256 * revMissing S + 1048576 * revCrowd V d := by
  let p (t : RevSlot × RevSlot) (a : Fin 256 → V) :=
    revValid S a → revSymb D a t.1 = revSymb D a t.2 → t.1 = t.2
  have hc := revMean_forall (p := p) (k := revCrowd V d)
    fun t => revPair_collision D d hd t.1 t.2
  rw [show (Fintype.card (RevSlot × RevSlot) : ℝ) = 1048576 by norm_num [RevSlot]] at hc
  refine (revMean_union (p := revValid S) (q := fun a => ∀ t, p t a)
    (fun a ha hx => ?_)).trans (add_le_add (revValid_bound S) hc)
  exact ⟨ha, fun u v => hx (u,v) ha⟩

set_option maxRecDepth 100000 in
def revApart (a b : Fin 256 → V) : Prop :=
  ∀ t : RevSlot × RevSlot, t.2.2 ≠ 1 → revSymb D a t.1 ≠ revSymb D b t.2

omit [Nonempty V] in
set_option maxRecDepth 100000 in
lemma revOther_collision (d : ℕ) (hd : ∀ t, G.degree t ≤ d) (p : RevIndex V)
    (t : V) (j : Fin 256) (s : Fin 4) :
    (𝔼 y, revFail (revValid S (revVertex S p y) → s ≠ 1 →
      t ≠ revSymb D (revVertex S p y) (j,s))) ≤ revCrowd V d := by
  let Q (y : V) := revValid S (revVertex S p y) → s ≠ 1 →
    t ≠ revSymb D (revVertex S p y) (j,s)
  have hc : ∀ y, ¬Q y → revPath S p j y ∈ revCandidates S G t t := by
    intro y hy
    simp only [Q, Classical.not_imp, not_not, ne_eq] at hy
    obtain ⟨hv,hs,he⟩ := hy
    have hc : revVertex S p y j ∈ revCandidates S G t t := by
      fin_cases s
      · exact mem_insert.mpr (Or.inl he.symm)
      · exact False.elim (hs rfl)
      · rw [he]
        exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
          (D.adj _ _ (hv j) 0).1.symm))
      · rw [he]
        exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
          (D.adj _ _ (hv j) 1).1.symm))
    exact hc
  change (𝔼 y, revFail (Q y)) ≤ _
  rw [← revMean_perm (revPath S p j).symm (fun y => revFail (Q y))]
  apply revCandidate_bound S G d hd t t
  intro x hx
  simpa using hc ((revPath S p j).symm x) hx

omit [Nonempty V] in
set_option maxRecDepth 100000 in
lemma revApart_bound (d : ℕ) (hd : ∀ t, G.degree t ≤ d) (p : RevIndex V) (a : Fin 256 → V) :
    (𝔼 y, revFail (revValid S (revVertex S p y) → revApart D a (revVertex S p y))) ≤
      1048576 * revCrowd V d := by
  let q (t : RevSlot × RevSlot) (y : V) :=
    revValid S (revVertex S p y) → t.2.2 ≠ 1 →
      revSymb D a t.1 ≠ revSymb D (revVertex S p y) t.2
  have hc := revMean_forall (p := q) (k := revCrowd V d)
    fun t => revOther_collision D d hd p (revSymb D a t.1) t.2.1 t.2.2
  rw [show (Fintype.card (RevSlot × RevSlot) : ℝ) = 1048576 by norm_num [RevSlot]] at hc
  exact (revMean_mono (p := fun y => ∀ t, q t y)
    fun _ h hv t => h t hv).trans hc

end Long713
end

end

section

open SimpleGraph Finset
open scoped Classical
namespace Long713

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

set_option maxRecDepth 100000 in
def steinerRows : RevRows V where
  M := steinerRow G
  good x y := ∃ z, Genuine G x y z
  inv := steinerRow_involutive G
  symm := by
    rintro x y ⟨z,h⟩
    exact ⟨z,h.symm⟩
  swap := by
    rintro x y ⟨z,h⟩
    exact h.row.trans h.symm.row.symm
  rev := by
    rintro x y ⟨z,h⟩
    rw [h.row]
    exact ⟨y,h.rev⟩

set_option maxRecDepth 100000 in
lemma steinerRows_good {x y : V} :
    (steinerRows G).good x y ↔ Genuine G x y ((steinerRows G).M x y) := by
  constructor
  · rintro ⟨z,h⟩
    change Genuine G x y (steinerRow G x y)
    rwa [h.row]
  · exact fun h => ⟨_,h⟩

set_option maxRecDepth 100000 in
lemma steinerRows_missing :
    revMissing (steinerRows G) = ((holes G).card : ℝ) / (Fintype.card V : ℝ)^2 := by
  unfold revMissing revRowLoss
  rw [revMean₂_card (steinerRows G).good, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : (univ.filter (fun p : V × V => ¬ (steinerRows G).good p.1 p.2)) = holes G := by
    ext p
    simp [holes,steinerRows]
  rw [he]

set_option maxRecDepth 100000 in
theorem steinerRows_missing_bound (m : ℕ) (hm : 3 < m) :
    revMissing (steinerRows G) ≤
      ((Fintype.card V + 10 * (5 * pairError G + lowOppositeMass G m + mediumMass G m) +
        (ambiguous G).card : ℕ) : ℝ) / (Fintype.card V : ℝ)^2 := by
  rw [steinerRows_missing]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (holes_bound G m hm)) (sq_nonneg _)

end
end Long713

end
