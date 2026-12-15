import Mathlib

namespace Starter
open scoped Classical
variable {p : ℕ} [NeZero p]

noncomputable def D (j : ZMod p) (x : Option (ZMod p)) : Option (ZMod p) :=
  match x with
  | none => some j
  | some z => if z = j then none else
      if Odd (z - j).val then some (z + 1) else some (z - 1)

theorem D_props (hp : 7 ≤ p) (odd : Odd p) (c : ZMod p) :
    Function.Involutive (D c) ∧ ∀ x, D c x ≠ x := by
  have : Fact (1 < p) := ⟨by omega⟩
  have h1 := ZMod.val_one p
  constructor
  · intro x
    cases x with
    | none => simp [D]
    | some z =>
      by_cases e : z = c
      · simp [D, e]
      have hx : 0 < (z-c).val := ZMod.val_pos.mpr (sub_ne_zero.mpr e)
      have hl := ZMod.val_lt (z-c)
      rw [D, ite_eq_right e]
      by_cases h : Odd (z-c).val
      · have lt : (z-c).val + (1 : ZMod p).val < p := by
          rw [Nat.odd_iff] at h odd
          omega
        have hv : (z+1-c).val = (z-c).val+1 := by
          rw [show z+1-c = z-c+1 by abel, ZMod.val_add_of_lt lt, h1]
        have ne : z+1 ≠ c := sub_ne_zero.mp (ZMod.val_pos.mp (by omega))
        have he : ¬Odd (z+1-c).val := by
          rw [Nat.odd_iff] at h ⊢
          omega
        rw [ite_eq_left h, D, ite_eq_right ne, ite_eq_right he, add_sub_cancel_right]
      · have hv : (z-1-c).val = (z-c).val-1 := by
          rw [show z-1-c = z-c-1 by abel, ZMod.val_sub (by omega), h1]
        rw [Nat.odd_iff] at h
        have ne : z-1 ≠ c := sub_ne_zero.mp (ZMod.val_pos.mp (by omega))
        have ho : Odd (z-1-c).val := by rw [Nat.odd_iff]; omega
        rw [ite_eq_right (mt Nat.odd_iff.mp h), D, ite_eq_right ne, ite_eq_left ho,
          sub_add_cancel]
  · rintro (_|z)
    · simp [D]
    · by_cases e : z = c
      · simp [D, e]
      rw [D, ite_eq_right e]
      split <;> simp

private theorem D_forward (hp : 7 ≤ p) (odd : Odd p) (c j : ZMod p)
    (h : j.val + 2 = c.val) :
    ∃ d : ZMod p, D c (some j) = some d ∧ D j (some c) = some d ∧
      ∀ z : ZMod p, z ≠ c → z ≠ j → z ≠ d → D j (some z) = D c (some z) := by
  have ne : c ≠ j := by intro e; rw [e] at h; omega
  have tv : (2 : ZMod p).val = 2 := by
    rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega)]
  have hv : (c-j).val = 2 := by rw [ZMod.val_sub (by omega)]; omega
  have eq : c-j = 2 := ZMod.val_injective p (hv.trans tv.symm)
  have odd' : Odd (j-c).val := by
    rw [← neg_sub, ZMod.neg_val, ite_eq_right (sub_ne_zero.mpr ne), hv, Nat.odd_iff]
    rw [Nat.odd_iff] at odd
    omega
  have even' : ¬Odd (c-j).val := by rw [hv]; decide
  refine ⟨j+1, ?_, ?_, ?_⟩
  · rw [D, ite_eq_right ne.symm, ite_eq_left odd']
  · have he : c-1 = j+1 := by
      rw [show c = 2 + j from sub_eq_iff_eq_add.mp eq]
      ring
    rw [D, ite_eq_right ne, ite_eq_right even', he]
  · intro z zc zj zd
    have lo : 2 ≤ (z-j).val := by
      have hn : 0 < (z-j).val := ZMod.val_pos.mpr (sub_ne_zero.mpr zj)
      have no : (z-j).val ≠ 1 := by
        intro e
        have hs := (ZMod.val_eq_one (by omega : 1 < p) (z-j)).mp e
        exact zd ((sub_eq_iff_eq_add.mp hs).trans (add_comm _ _))
      omega
    have he : (z-c).val = (z-j).val - 2 := by
      rw [show z-c = z-j-(c-j) by abel, eq, ZMod.val_sub (by omega), tv]
    have iff : Odd (z-j).val ↔ Odd (z-c).val := by
      rw [Nat.odd_iff, Nat.odd_iff]; omega
    simp only [D, ite_eq_right zj, ite_eq_right zc, iff]

theorem D_switch (hp : 7 ≤ p) (odd : Odd p) (c j : ZMod p)
    (h : j.val + 2 = c.val ∨ c.val + 2 = j.val) :
    ∃ d : ZMod p, D c (some j) = some d ∧ D j (some c) = some d ∧
      ∀ z : ZMod p, z ≠ c → z ≠ j → z ≠ d → D j (some z) = D c (some z) := by
  rcases h with h|h
  · exact D_forward hp odd c j h
  obtain ⟨d, a, b, f⟩ := D_forward hp odd j c h
  exact ⟨d, b, a, fun z zc zj zd => (f z zj zc zd).symm⟩

end Starter

namespace Starter

theorem isolated {p : ℕ} [NeZero p] (hp : 7 ≤ p) (odd : Odd p) {c : ZMod p}
    (hc : 2 ≤ c.val) (ec : ¬ Odd c.val) {A : Option (ZMod p) → Option (ZMod p)}
    (ha : Function.Involutive A) (a0 : A none = some 0) (a1 : A (some 1) = some c) :
    ∃ f : Option (ZMod p) → Bool, (∀ x, f (A x) = f x) ∧
      (∀ x, f (D c x) = f x) ∧ ¬(∀ x y, f x = f y) := by
  classical
  have hd := (D_props hp odd c).1
  have cn : c ≠ 0 := ZMod.val_pos.mp (by omega)
  have lc := c.val_lt
  have ho : Odd ((0 : ZMod p)-c).val := by
    rw [zero_sub, ZMod.neg_val, ite_eq_right cn]
    rw [Nat.odd_iff] at odd ec ⊢
    omega
  have d0 : D c (some 0) = some 1 := by
    rw [D, ite_eq_right cn.symm, ite_eq_left ho, zero_add]
  have dn : D c none = some c := rfl
  let s (x : Option (ZMod p)) := x = none ∨ x = some 0 ∨ x = some 1 ∨ x = some c
  let f (x : Option (ZMod p)) := decide (s x)
  have inv (g : Option (ZMod p) → Option (ZMod p)) (hg : Function.Involutive g)
      (cl : ∀ x, s x → s (g x)) (x) : f (g x) = f x := by
    have e : s (g x) ↔ s x := ⟨fun h => by simpa only [hg x] using cl _ h, cl x⟩
    simp only [f, e]
  refine ⟨f, inv A ha ?_, inv (D c) hd ?_, ?_⟩
  · intro x hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inl a0)
    · exact Or.inl (by rw [← a0, ha])
    · exact Or.inr (Or.inr (Or.inr a1))
    · exact Or.inr (Or.inr (Or.inl (by rw [← a1, ha])))
  · intro x hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inr (Or.inr dn))
    · exact Or.inr (Or.inr (Or.inl d0))
    · exact Or.inr (Or.inl (by rw [← d0, hd]))
    · exact Or.inl (by rw [← dn, hd])
  · intro h
    let z : ZMod p := ((3 : ℕ) : ZMod p)
    have vz : z.val = 3 := by rw [show z = ((3 : ℕ) : ZMod p) from rfl,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have z0 : z ≠ 0 := ZMod.val_pos.mp (by omega)
    have z1 : z ≠ 1 := (ZMod.val_eq_one (by omega : 1 < p) z).not.mp (by omega)
    have zc : z ≠ c := by
      intro e
      rw [e] at vz
      rw [Nat.odd_iff] at ec
      omega
    have e := h none (some z)
    simp [f, s, z0, z1, zc] at e

end Starter

namespace Starter

theorem cut {X : Type} [Fintype X] {A D : X → X} {w c j d : X}
    (ha : Function.Involutive A) (hd : Function.Involutive D)
    (na : ∀ x, A x ≠ x) (nd : ∀ x, D x ≠ x)
    (wc : D w = c) (jd : D j = d) (wj : w ≠ j) (wd : w ≠ d) :
    ∃ f : X → Bool, (∀ x, f (A x) = f x) ∧
      (∀ x, x ≠ w → x ≠ c → x ≠ j → x ≠ d → f (D x) = f x) ∧
      ¬ (∀ x y, f x = f y) := by
  classical
  let e := Fintype.equivFin X
  let S := fun (M : X → X) => Finset.univ.filter (fun x => e x < e (M x))
  let lo := fun (M : X → X) (x : X) => if e x < e (M x) then x else M x
  have half (M : X → X) (h : Function.Involutive M) (hn : ∀ x, M x ≠ x) :
      (S M).card + (S M).card = Fintype.card X := by
    have he : (S M).card = (Finset.univ.filter (fun x => ¬ e x < e (M x))).card := by
      refine Finset.card_bij' (fun x _ => M x) (fun x _ => M x) ?_ ?_
        (fun x _ => h x) (fun x _ => h x)
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; exact not_lt.mpr hx'.le⟩
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [h]
          exact lt_of_le_of_ne (not_lt.mp hx') (e.injective.ne (hn x))⟩
    calc
      _ = (S M).card + (Finset.univ.filter (fun x => ¬ e x < e (M x))).card := by rw [he]
      _ = _ := (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => e x < e (M x))).trans Finset.card_univ
  have mem (M : X → X) (h : Function.Involutive M) (hn : ∀ x, M x ≠ x) (x : X) :
      lo M x ∈ S M := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [lo]
    split
    · assumption
    · rename_i hn'
      rw [h]
      exact lt_of_le_of_ne (not_lt.mp hn') (e.injective.ne (hn x))
  have sep (x y : X) (hxy : x ≠ y) (hy : x ≠ D y) : lo D x ≠ lo D y := by
    unfold lo
    split_ifs
    · exact hxy
    · exact hy
    · exact fun eq => hy (by rw [← eq,hd])
    · exact hd.injective.ne hxy
  let T := ((S D).erase (lo D w)).erase (lo D j)
  have hj : lo D j ∈ (S D).erase (lo D w) := by
    exact Finset.mem_erase.mpr ⟨(sep w j wj (jd ▸ wd)).symm, mem D hd nd _⟩
  have size : 1 + ((S A).card + T.card) < Fintype.card X := by
    have hpos : 0 < ((S D).erase (lo D w)).card := Finset.card_pos.mpr ⟨_,hj⟩
    have h1 := Finset.card_erase_of_mem (mem D hd nd w)
    have h2 : T.card = ((S D).erase (lo D w)).card - 1 := Finset.card_erase_of_mem hj
    have h3 := half A ha na
    have h4 := half D hd nd
    omega
  let key : (X → Bool) → Bool × (S A → Bool) × (T → Bool) :=
    fun f => (f w, (fun x => f x == f (A x)), fun x => f x == f (D x))
  have small : Fintype.card (Bool × (S A → Bool) × (T → Bool)) < Fintype.card (X → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    simpa only [pow_add,pow_one] using (pow_lt_pow_right₀ (show 1 < (2:ℕ) by decide) size)
  obtain ⟨f,g,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt key small
  let u := fun x => f x == g x
  have match_bits (a b c d : Bool) : (a == b) = (c == d) → (b == d) = (a == c) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have inv (M : X → X) (hm : Function.Involutive M) (x : X)
      (h : (f (lo M x) == f (M (lo M x))) = (g (lo M x) == g (M (lo M x)))) :
      u (M x) = u x := by
    have eq : u (M (lo M x)) = u (lo M x) := match_bits _ _ _ _ h
    unfold lo at eq
    split at eq
    · exact eq
    · rw [hm] at eq
      exact eq.symm
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x
    exact inv A ha x (congrFun (congrArg (fun z => z.2.1) he) ⟨_,mem A ha na x⟩)
  · intro x xw xc xj xd
    have hx : lo D x ∈ T := Finset.mem_erase.mpr
      ⟨sep x j xj (by rw [jd]; exact xd), Finset.mem_erase.mpr
        ⟨sep x w xw (by rw [wc]; exact xc), mem D hd nd _⟩⟩
    exact inv D hd x (congrFun (congrArg (fun z => z.2.2) he) ⟨_,hx⟩)
  · intro h
    apply hne
    funext x
    have eq : f w = g w := congrArg Prod.fst he
    have hh := h x w
    simpa [u,eq] using hh

end Starter

namespace Starter

open Finset
open scoped Classical

variable {X : Type} {A B D E : X → X} {w c j d : X}

def Linked (A D : X → X) : Prop :=
  ∀ f : X → Bool, (∀ x, f (A x) = f x) → (∀ x, f (D x) = f x) → ∀ x y, f x = f y

def spin (f : X → Bool) (x : X) : ℤ := if f x then -1 else 1

lemma paired (h : Function.Involutive A) (na : ∀ x, A x ≠ x)
    (s : Finset X) (keep : ∀ x ∈ s, A x ∈ s)
    (f : X → Bool) (ca : ∀ x ∈ s, f (A x) = f x) :
    ∏ i ∈ s, spin f i = 1 := by
  refine prod_involution (fun x _ => A x) ?_ (fun x _ _ => na x) keep (fun x _ => h x)
  intro i hi
  simp only [spin,ca i hi]
  split <;> norm_num

/- In a union of two perfect matchings, a coloring cannot break exactly one edge. -/
lemma close [Fintype X] (ha : Function.Involutive A) (hd : Function.Involutive D)
    (na : ∀ x, A x ≠ x) (nd : ∀ x, D x ≠ x) (wc : D w = c)
    (f : X → Bool) (ca : ∀ x, f (A x) = f x)
    (cd : ∀ x, x ≠ w → x ≠ c → f (D x) = f x) :
    ∀ x, f (D x) = f x := by
  have cw : D c = w := wc ▸ hd w
  have ne : c ≠ w := wc ▸ nd w
  have h₁ := paired ha na univ (fun x _ => mem_univ _) f (fun x _ => ca x)
  have h₂ : ∏ i ∈ (univ.erase w).erase c, spin f i = 1 := by
    apply paired hd nd
    · intro i hi
      simp only [mem_erase,mem_univ,and_true] at hi ⊢
      exact ⟨fun h => hi.2 (hd.injective (h.trans wc.symm)),
        fun h => hi.1 (hd.injective (h.trans cw.symm))⟩
    · intro i hi
      simp only [mem_erase,mem_univ,and_true] at hi
      exact cd i hi.2 hi.1
  rw [← mul_prod_erase _ _ (mem_univ w), ← mul_prod_erase _ _ (mem_erase.mpr ⟨ne,mem_univ _⟩),
    h₂,mul_one] at h₁
  have eq : f w = f c := by
    cases a : f w <;> cases b : f c <;> (first | rfl | norm_num [spin,a,b] at h₁)
  intro x
  by_cases hx : x = w
  · rw [hx,wc,eq]
  by_cases hc : x = c
  · rw [hc,cw,eq]
  exact cd x hx hc

lemma crossed [Fintype X] [DecidableEq X] (ha : Function.Involutive A) (hb : Function.Involutive B)
    (hd : Function.Involutive D) (he : Function.Involutive E)
    (na : ∀ x, A x ≠ x) (nb : ∀ x, B x ≠ x) (nd : ∀ x, D x ≠ x) (ne : ∀ x, E x ≠ x)
    (wc : D w = c) (jd : D j = d) (wj : E w = j) (cd : E c = d) (jc : j ≠ c)
    (same : ∀ x, x ≠ w → x ≠ c → x ≠ j → x ≠ d → E x = D x)
    (conj : ∀ x, Equiv.swap w c (B x) = A (Equiv.swap w c x))
    (h : Linked A D) (f : X → Bool)
    (fa : ∀ x, f (A x) = f x)
    (fd : ∀ x, x ≠ w → x ≠ c → x ≠ j → x ≠ d → f (D x) = f x)
    (diff : ¬ ∀ x y, f x = f y) : ¬ Linked A E ∨ ¬ Linked B E := by
  have cw : D c = w := wc ▸ hd w
  have jw : E j = w := wj ▸ he w
  have jw' : j ≠ w := wj ▸ ne w
  have split : f w ≠ f c := by
    intro eq
    apply diff
    apply h f fa
    apply close ha hd na nd jd f fa
    intro x xj xd
    by_cases xw : x = w
    · rw [xw,wc,eq]
    by_cases xc : x = c
    · rw [xc,cw,eq]
    exact fd x xw xc xj xd
  by_cases eq : f j = f w
  · left
    intro g
    apply diff
    apply g f fa
    apply close ha he na ne cd f fa
    intro x xc xd
    by_cases xw : x = w
    · rw [xw,wj,eq]
    by_cases xj : x = j
    · rw [xj,jw,eq]
    rw [same x xw xc xj xd]
    exact fd x xw xc xj xd
  right
  intro g
  let τ := Equiv.swap w c
  have eq' : f j = f c := by
    cases a : f w <;> cases b : f c <;> cases z : f j <;> simp [a,b,z] at eq split ⊢
  have base : ∀ x, (f ∘ τ) (B x) = (f ∘ τ) x := by
    intro x
    simp only [Function.comp_apply,τ,conj,fa]
  have pair : (f ∘ τ) j = (f ∘ τ) w := by
    simp only [Function.comp_apply,τ,Equiv.swap_apply_of_ne_of_ne jw' jc,
      Equiv.swap_apply_left,eq']
  have both : ∀ x, (f ∘ τ) (E x) = (f ∘ τ) x := by
    apply close hb he nb ne cd _ base
    intro x xc xd
    by_cases xw : x = w
    · rw [xw,wj,pair]
    by_cases xj : x = j
    · rw [xj,jw,pair]
    have dw : D x ≠ w := fun e => xc (hd.injective (e.trans cw.symm))
    have dc : D x ≠ c := fun e => xw (hd.injective (e.trans wc.symm))
    simp only [Function.comp_apply,τ,same x xw xc xj xd,Equiv.swap_apply_of_ne_of_ne dw dc,
      Equiv.swap_apply_of_ne_of_ne xw xc,fd x xw xc xj xd]
  apply diff
  intro x y
  simpa only [Function.comp_apply,τ,Equiv.swap_apply_self] using g _ base both (τ x) (τ y)

end Starter

namespace Starter
open scoped Classical
variable {p : ℕ} {c : ZMod p}
  {A B : Option (ZMod p) → Option (ZMod p)}

lemma conjugate (c0 : c ≠ 0) (c1 : c ≠ 1)
    (ha : Function.Involutive A) (hb : Function.Involutive B)
    (a0 : A none = some 0) (a1 : A (some 1) = some c)
    (b1 : B none = some 1) (b0 : B (some 0) = some c)
    (same : ∀ z, z ≠ 0 → z ≠ 1 → z ≠ c → A (some z) = B (some z)) :
    ∀ x, Equiv.swap none (some c) (B x) = A (Equiv.swap none (some c) x) := by
  have ac : A (some c) = some 1 := by rw [← a1, ha]
  have bc : B (some c) = some 0 := by rw [← b0, hb]
  have fixed (z : ZMod p) (h : z ≠ c) : Equiv.swap none (some c) (some z) = some z :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa)
  rintro (_|z)
  · rw [b1, fixed 1 c1.symm, Equiv.swap_apply_left, ac]
  by_cases zc : z = c
  · rw [zc, bc, fixed 0 c0.symm, Equiv.swap_apply_right, a0]
  rw [fixed z zc]
  by_cases z0 : z = 0
  · rw [z0, b0, Equiv.swap_apply_right, show A (some 0) = none by rw [← a0, ha]]
  by_cases z1 : z = 1
  · rw [z1, show B (some 1) = none by rw [← b1, hb], Equiv.swap_apply_left, a1]
  rw [same z z0 z1 zc]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    exact z1 (Option.some.inj (hb.injective (h.trans (by rw [← b1, hb]))))
  · intro h
    exact z0 (Option.some.inj (hb.injective (h.trans b0.symm)))

variable [NeZero p]

lemma choose_index (hp : 7 ≤ p) (hc : 2 ≤ c.val) (oc : Odd c.val) :
    ∃ j : ZMod p, 3 ≤ j.val ∧ j.val + 2 ≤ p ∧ Odd j.val ∧
      (j.val + 2 = c.val ∨ c.val + 2 = j.val) := by
  rw [Nat.odd_iff] at oc
  have lt := c.val_lt
  by_cases hc5 : 5 ≤ c.val
  · refine ⟨↑(c.val-2),?_⟩
    rw [ZMod.val_natCast_of_lt (by omega),Nat.odd_iff]
    omega
  · refine ⟨↑(5:ℕ),?_⟩
    rw [ZMod.val_natCast_of_lt (by omega),Nat.odd_iff]
    omega

lemma odd_case (hp : 7 ≤ p) (odd : Odd p) (hc : 2 ≤ c.val) (oc : Odd c.val)
    (ha : Function.Involutive A) (hb : Function.Involutive B)
    (na : ∀ x, A x ≠ x) (nb : ∀ x, B x ≠ x)
    (a0 : A none = some 0) (a1 : A (some 1) = some c)
    (b1 : B none = some 1) (b0 : B (some 0) = some c)
    (same : ∀ z, z ≠ 0 → z ≠ 1 → z ≠ c → A (some z) = B (some z))
    (h : Linked A (D c)) :
    ∃ j : ZMod p, 3 ≤ j.val ∧ j.val + 2 ≤ p ∧ Odd j.val ∧
      (j.val + 2 = c.val ∨ c.val + 2 = j.val) ∧
      (¬ Linked A (D j) ∨ ¬ Linked B (D j)) := by
  obtain ⟨j,lo,hi,oj,near⟩ := choose_index hp hc oc
  refine ⟨j,lo,hi,oj,near,?_⟩
  obtain ⟨hd,nd⟩ := D_props hp odd c
  obtain ⟨he,ne⟩ := D_props hp odd j
  obtain ⟨d,jd,cd,outside⟩ := D_switch hp odd c j near
  have jc : j ≠ c := by rintro rfl; omega
  have c0 : c ≠ 0 := by rintro rfl; simp at hc
  have c1 : c ≠ 1 := by
    rintro rfl
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)] at hc
    omega
  have wc : D c none = some c := rfl
  have wj : D j none = some j := rfl
  obtain ⟨f,fa,fd,diff⟩ := cut ha hd na nd wc jd (by simp) (by simp)
  refine crossed ha hb hd he na nb nd ne wc jd wj cd (by simpa) ?_
    (conjugate c0 c1 ha hb a0 a1 b1 b0 same) h f fa fd diff
  rintro (_|z) hn hz hj hd'
  · exact (hn rfl).elim
  exact outside z (by simpa using hz) (by simpa using hj) (by simpa using hd')

end Starter

open Starter

theorem Conjectures.PerfectFactorsSixtyFour.CompressedStarterSwitch : (by
    classical
    exact ∀ (p : ℕ) [NeZero p], 7 ≤ p → Odd p →
      ∀ (c : ZMod p) (A B : Option (ZMod p) → Option (ZMod p)),
      2 ≤ c.val →
      Function.Involutive A → Function.Involutive B →
      (∀ x, A x ≠ x) → (∀ x, B x ≠ x) →
      A none = some 0 → A (some 1) = some c →
      B none = some 1 → B (some 0) = some c →
      (∀ z, z ≠ 0 → z ≠ 1 → z ≠ c → A (some z) = B (some z)) →
      (let D := fun (j : ZMod p) (x : Option (ZMod p)) =>
         match x with
         | none => some j
         | some z => if z = j then none else
             if Odd (z - j).val then some (z + 1) else some (z - 1)
       let conn := fun (M : Option (ZMod p) → Option (ZMod p)) (j : ZMod p) =>
         ∀ f : Option (ZMod p) → Bool,
           (∀ x, f (M x) = f x) → (∀ x, f (D j x) = f x) → ∀ x y, f x = f y
       ¬ conn A c ∨ (Odd c.val ∧ ∃ j : ZMod p, 3 ≤ j.val ∧ j.val + 2 ≤ p ∧
         Odd j.val ∧ (j.val + 2 = c.val ∨ c.val + 2 = j.val) ∧
         (¬ conn A j ∨ ¬ conn B j)))) := by
  classical
  intro p _ hp odd c A B hc ha hb na nb a0 a1 b1 b0 same
  change ¬ Linked A (Starter.D c) ∨ (Odd c.val ∧ ∃ j : ZMod p,
    3 ≤ j.val ∧ j.val + 2 ≤ p ∧ Odd j.val ∧
    (j.val + 2 = c.val ∨ c.val + 2 = j.val) ∧
    (¬ Linked A (Starter.D j) ∨ ¬ Linked B (Starter.D j)))
  by_cases h : Linked A (Starter.D c)
  · have oc : Odd c.val := by
      by_contra ec
      obtain ⟨f,fa,fd,diff⟩ := isolated hp odd hc ec ha a0 a1
      exact diff (h f fa fd)
    exact Or.inr ⟨oc,odd_case hp odd hc oc ha hb na nb a0 a1 b1 b0 same h⟩
  exact Or.inl h
