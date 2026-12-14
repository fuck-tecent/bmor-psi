import Mathlib

namespace Cross
open Finset Equiv Equiv.Perm
abbrev I := Fin 5
abbrev S := Fin 10
abbrev T := Fin 100
abbrev Bits := I → Bool

def test (j k : I) (v : Bits) : ℕ := if v j = v k then 1 else 0

theorem total (j k : I) (hjk : j ≠ k) : ∑ v, test j k v = 16 := by
  let f : Bits → Bits := fun v i => if i = j then !(v i) else v i
  have hf : Function.Involutive f := by
    intro v
    funext i
    by_cases hi : i = j <;> simp [f,hi]
  have he := Fintype.sum_equiv (Equiv.ofBijective f hf.bijective) (fun v => test j k (f v))
    (test j k) (fun _ => rfl)
  have ht : ∑ v, (test j k (f v) + test j k v) = 32 := by
    trans ∑ _ : Bits, (1 : ℕ)
    · refine sum_congr rfl fun v _ => ?_
      simp only [test, f, ite_true, ite_eq_right hjk.symm]
      cases v j <;> cases v k <;> decide
    · simp [Bits, I]
  rw [sum_add_distrib, he] at ht
  omega

def extend (i : I) (s : Bits) (u : Bool × Bool) : Bits :=
  fun k => if k = i then u.1 else s k ^^ u.2

theorem count (i j k : I) (hjk : j ≠ k) (s : Bits) :
    ∃ n : ℕ, ∑ u, test j k (extend i s u) =
      (if i = j then 2 else 0) + (if i = k then 2 else 0) + 4 * n := by
  rw [Fintype.sum_prod_type]
  by_cases h : i = j
  · subst i
    refine ⟨0, ?_⟩
    simp only [Fintype.sum_bool, test, extend, ite_true, ite_eq_right hjk, ite_eq_right hjk.symm]
    cases s k <;> decide
  by_cases g : i = k
  · subst i
    refine ⟨0, ?_⟩
    simp only [Fintype.sum_bool, test, extend, ite_true, ite_eq_right hjk, ite_eq_right hjk.symm]
    cases s j <;> decide
  refine ⟨if s j = s k then 1 else 0, ?_⟩
  simp only [Fintype.sum_bool, test, extend, ite_eq_right h, ite_eq_right g, ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm g)]
  cases s j <;> cases s k <;> decide

def agree (i j : I) (s t : Bits) : Prop :=
  ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → (s k = s l ↔ t k = t l)

theorem align (i j : I) (s t : Bits) (u v : Bool × Bool)
    (h : extend i s u = extend j t v) : agree i j s t := by
  intro k l hki hkj hli hlj
  have e := congrArg (fun w : Bits => w k = w l) h
  simpa only [extend, ite_eq_right hki, ite_eq_right hkj, ite_eq_right hli, ite_eq_right hlj,
    Bool.xor_left_inj] using Iff.of_eq e

theorem pack {α : Type} [Fintype α] (D : α → I) (R : α → Bits)
    (hc : Fintype.card α = 8)
    (hi : ∀ a b, agree (D a) (D b) (R a) (R b) → a = b)
    (j k : I) (hjk : j ≠ k) :
    ∃ n : ℕ, 16 = (∑ a, if D a = j then 2 else 0) +
      (∑ a, if D a = k then 2 else 0) + 4 * n := by
  let f : α × (Bool × Bool) → Bits := fun p => extend (D p.1) (R p.1) p.2
  have hin : Function.Injective f := by
    rintro ⟨a, u, v⟩ ⟨b, x, y⟩ h
    change extend (D a) (R a) (u,v) = extend (D b) (R b) (x,y) at h
    obtain rfl := hi a b (align _ _ _ _ _ _ h)
    have h1 := congrFun h (D a)
    simp [extend] at h1
    obtain ⟨l, hl⟩ := exists_ne (D a)
    have h2 := congrFun h l
    simp only [extend, ite_eq_right hl, Bool.xor_right_inj] at h2
    rw [h1,h2]
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hin, by simp [hc, Bits, I]⟩
  have ht := Fintype.sum_equiv (Equiv.ofBijective f hb) (fun p => test j k (f p))
    (test j k) (fun _ => rfl)
  rw [total j k hjk, Fintype.sum_prod_type] at ht
  choose n hn using fun a => count (D a) j k hjk (R a)
  refine ⟨∑ a, n a, ?_⟩
  simp only [f, hn, sum_add_distrib, ← mul_sum] at ht
  exact ht.symm

def fixed (s : I → S → Bits) (i : I) := ∀ a, agree i i (s i 0) (s i a)

theorem compat (s : I → S → Bits)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ (fixed s i ∧ fixed s j ∧ fixed s k)) :
    ∃ i j a b, i ≠ j ∧ agree i j (s i a) (s j b) := by
  classical
  let W := univ.filter (fixed s)
  have hw : W.card ≤ 2 := by
    by_contra! ht
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := two_lt_card.mp ht
    exact h i j k hij hik hjk ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2, (mem_filter.mp hk).2⟩
  have hc : 2 < Wᶜ.card := by rw [card_compl]; simp [I]; omega
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := two_lt_card.mp hc
  let V : Finset I := {i,j,l}
  have hv : V.card = 3 := by simp [V, hij, hil, hjl]
  have hsub : V ⊆ Wᶜ := by
    intro x hx
    simp only [V, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hex : ∀ x : V, ∃ a, ¬ agree x x (s x 0) (s x a) := by
    intro x
    exact not_forall.mp (fun hx => mem_compl.mp (hsub x.property) (mem_filter.mpr ⟨mem_univ _, hx⟩))
  choose alt halt using hex
  let D : I ⊕ ↥V → I := Sum.elim id Subtype.val
  let A : I ⊕ ↥V → S := Sum.elim (fun _ => 0) alt
  let R := fun a => s (D a) (A a)
  by_contra bad
  have hin : ∀ a b, agree (D a) (D b) (R a) (R b) → a = b := by
    intro a b hab
    have e : D a = D b := by
      by_contra ne
      exact bad ⟨D a,D b,A a,A b,ne,hab⟩
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl e
    · change a = b.val at e
      subst a
      exact (halt b hab).elim
    · change a.val = b at e
      subst b
      exact (halt a (fun x y a b c d => (hab x y a b c d).symm)).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < Vᶜ.card by simp [card_compl, I, hv])
  have hiv : i ∈ V := by simp [V]
  have hkv := mem_compl.mp hk
  have hik : i ≠ k := fun e => hkv (e ▸ hiv)
  obtain ⟨n, hn⟩ := pack D R (by simp [I,hv]) hin i k hik
  have aux (x : I) : (∑ a, if D a = x then 2 else 0 : ℕ) = 2 + if x ∈ V then 2 else 0 := by
    rw [Fintype.sum_sum_type]
    change (∑ a : I, if a = x then 2 else 0) + (∑ a : V, if a.val = x then 2 else 0) = _
    rw [← sum_subtype V (fun _ => Iff.rfl) (fun a => if a = x then 2 else 0)]
    simp
  rw [aux,aux,ite_eq_left hiv,ite_eq_right hkv] at hn
  omega

open Equiv Equiv.Perm Finset
abbrev ArrayOK (X : T → I → S) :=
  ∀ i j, i ≠ j → Function.Bijective (fun t => (X t i, X t j))

abbrev Line := I → S → I → Perm S

def Fits (X : T → I → S) (E : Line) :=
  ∀ (t : T) (i j k : I), j ≠ i → k ≠ i →
    (E i (X t i) k) ((E i (X t i) j).symm (X t j)) = X t k

theorem lines (X : T → I → S) (hX : ArrayOK X) : ∃ E, Fits X E := by
  classical
  choose q hq using fun i : I => exists_ne i
  let e := fun i => Equiv.ofBijective _ (hX i (q i) (hq i).symm)
  have ex : ∀ (i : I) (a : S) (k : I), ∃ p : Perm S,
      k ≠ i → ∀ t, X t i = a → p (X t (q i)) = X t k := by
    intro i a k
    by_cases h : k = i
    · exact ⟨1, fun g => (g h).elim⟩
    let f := fun b : S => X ((e i).symm (a,b)) k
    have h1 (b : S) : X ((e i).symm (a,b)) i = a :=
      congrArg Prod.fst ((e i).apply_symm_apply (a,b))
    have hf : Function.Injective f := by
      intro b c hbc
      have ht := (hX i k (Ne.symm h)).1 (Prod.ext ((h1 b).trans (h1 c).symm) hbc)
      exact congrArg Prod.snd ((e i).symm.injective ht)
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ t ht => ?_⟩
    subst a
    change X ((e i).symm (e i t)) k = _
    rw [Equiv.symm_apply_apply]
  choose E hE using ex
  refine ⟨E, fun t i j k hj hk => ?_⟩
  rw [← hE i (X t i) j hj t rfl, Equiv.symm_apply_apply]
  exact hE i (X t i) k hk t rfl

theorem transposeSign : sign (prodComm S S) = -1 := by
  have h2 : (prodComm S S : Perm (S × S)) ^ 2 = 1 := by
    rw [pow_two]
    ext x <;> rfl
  let e : S ≃ Function.fixedPoints (prodComm S S) :=
    { toFun := fun a => ⟨(a,a), rfl⟩
      invFun := fun x => x.val.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨x,y⟩,h⟩
        change (y,x) = (x,y) at h
        cases h
        rfl }
  rw [sign_of_pow_two_eq_one h2, ← Fintype.card_congr e]
  simp [S]
  decide

def state (E : Line) (i : I) (a : S) : Bits := fun k => decide (sign (E i a k) = 1)

theorem eq_bit (x y : ℤˣ) : (decide (x = 1) = decide (y = 1)) ↔ x = y := by
  rcases Int.units_eq_one_or x with rfl|rfl <;> rcases Int.units_eq_one_or y with rfl|rfl <;> decide

def changeLine (E : Line) (i j k : I) (a : S) : Perm S :=
  (E i a j).symm.trans (E i a k)

theorem same_sign (x y z w : ℤˣ) (h : x = y ↔ z = w) : y * x = w * z := by
  rcases Int.units_eq_one_or x with rfl|rfl <;> rcases Int.units_eq_one_or y with rfl|rfl <;>
    rcases Int.units_eq_one_or z with rfl|rfl <;> rcases Int.units_eq_one_or w with rfl|rfl <;>
      first | rfl | exact (absurd h (by decide))

theorem evenGrid (E : Line) (i j k : I) (hj : j ≠ i) (hk : k ≠ i)
    (h : fixed (state E) i) : sign (prodCongrRight (changeLine E i j k)) = 1 := by
  have hc (a : S) : sign (changeLine E i j k a) = sign (changeLine E i j k 0) := by
    have ht := h a j k hj hj hk hk
    simp only [state, eq_bit] at ht
    simp only [changeLine, sign_trans, sign_symm]
    exact same_sign _ _ _ _ ht.symm
  rw [sign_prodCongrRight]
  simp only [hc, prod_const, card_univ, S, Fintype.card_fin]
  rw [pow_mul _ 2 5, pow_two, Int.units_mul_self, one_pow]

theorem triple (X : T → I → S) (hX : ArrayOK X) (E : Line) (fit : Fits X E)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ (fixed (state E) i ∧ fixed (state E) j ∧ fixed (state E) k) := by
  rintro ⟨hi,hj,hk⟩
  have step (t : T) (x y z : I) (hy : y ≠ x) (hz : z ≠ x) :
      prodCongrRight (changeLine E x y z) (X t x, X t y) = (X t x, X t z) :=
    Prod.ext rfl (fit t x y z hy hz)
  have eq : ((prodCongrRight (changeLine E i j k)).trans (prodComm S S) |>.trans
      (prodCongrRight (changeLine E k i j)) |>.trans (prodComm S S) |>.trans
      (prodCongrRight (changeLine E j k i))) = prodComm S S := by
    apply Equiv.ext
    intro p
    obtain ⟨t,rfl⟩ := (hX i j hij).2 p
    simp only [Equiv.trans_apply]
    rw [step t i j k hij.symm hik.symm]
    change prodCongrRight _ (prodComm S S (prodCongrRight _ (X t k,X t i))) = (X t j,X t i)
    rw [step t k i j hik hjk]
    exact step t j k i hjk.symm hij
  have es := congrArg sign eq
  simp only [sign_trans, transposeSign, evenGrid E i j k hij.symm hik.symm hi,
    evenGrid E k i j hik hjk hk, evenGrid E j k i hjk.symm hij hj] at es
  exact absurd es (by decide)

theorem reorder (i j : I) (hij : i ≠ j) : ∃ σ : Perm I, σ 0 = i ∧ σ 1 = j := by
  let f := swap (0 : I) i
  have h : f.symm j ≠ 0 := by
    intro he
    have he' := congrArg f he
    rw [apply_symm_apply, show f 0 = i from swap_apply_left _ _] at he'
    exact hij he'.symm
  refine ⟨(swap 1 (f.symm j)).trans f, ?_, ?_⟩
  · rw [trans_apply, swap_apply_of_ne_of_ne (by decide) h.symm]
    exact swap_apply_left _ _
  · rw [trans_apply, swap_apply_left, apply_symm_apply]

theorem product_agree (x y z w : ℤˣ) (h : x = y ↔ z = w) : x * z = y * w := by
  rcases Int.units_eq_one_or x with rfl|rfl <;> rcases Int.units_eq_one_or y with rfl|rfl <;>
    rcases Int.units_eq_one_or z with rfl|rfl <;> rcases Int.units_eq_one_or w with rfl|rfl <;>
      first | rfl | exact (absurd h (by decide))

end Cross
open Cross Equiv Equiv.Perm


theorem Conjectures.Goldbach.MolsTenEvenCrossNormalization : (by
  classical
  exact
    ∀ X : Fin 100 → Fin 5 → Fin 10,
    (∀ i j, i ≠ j → Function.Bijective (fun t => (X t i, X t j))) →
    ∃ (σ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 10))
      (b c : Equiv.Perm (Fin 10)),
      let Y := fun (t : Fin 100) (i : Fin 5) => π i (X t (σ i))
      Equiv.Perm.sign b = 1 ∧ Equiv.Perm.sign c = 1 ∧
      (∀ t, Y t 0 = 0 → Y t 2 = Y t 1 ∧ Y t 3 = Y t 1 ∧ Y t 4 = Y t 1) ∧
      (∀ t, Y t 1 = 0 → Y t 2 = Y t 0 ∧ Y t 3 = b (Y t 0) ∧ Y t 4 = c (Y t 0))) := by
  intro X hX
  obtain ⟨E, hE⟩ := lines X hX
  obtain ⟨i, j, a, b, hij, hab⟩ := compat (state E) (triple X hX E hE)
  obtain ⟨σ, hi, hj⟩ := reorder i j hij
  let u : Perm S := swap ((E i a j).symm b) 0
  let P := fun k => (E i a k).symm.trans u
  let Q := fun k => (changeLine E j i k b).trans (P k)
  let r := Q (σ 2)
  let π : I → Perm S := fun k => if k = 0 then r else P (σ k)
  have pi0 : π 0 = r := by simp [π]
  have pi1 : π 1 = P j := by simp [π,hj]
  have pi2 : π 2 = P (σ 2) := by simp [π]
  have pi3 : π 3 = P (σ 3) := by simp [π]
  have pi4 : π 4 = P (σ 4) := by simp [π]
  have left (k : I) (h : k ≠ 0) : σ k ≠ i := hi ▸ σ.injective.ne h
  have right (k : I) (h : k ≠ 1) : σ k ≠ j := hj ▸ σ.injective.ne h
  have first (t : T) (ht : X t i = a) (k : I) (h : k ≠ 0) :
      P (σ k) (X t (σ k)) = P j (X t j) := by
    have he := hE t i j (σ k) hij.symm (left k h)
    rw [ht] at he
    simp only [P, trans_apply, ← he, symm_apply_apply]
  have second (t : T) (ht : X t j = b) (k : I) (h : k ≠ 1) :
      Q (σ k) (X t i) = P (σ k) (X t (σ k)) := by
    have he := hE t j i (σ k) hij (right k h)
    rw [ht] at he
    simp only [Q, changeLine, trans_apply, he]
  have hp : P j b = 0 := swap_apply_left _ _
  have hr : r a = 0 := by
    obtain ⟨t, ht⟩ := (hX i j hij).2 (a,b)
    have hti : X t i = a := congrArg Prod.fst ht
    have htj : X t j = b := congrArg Prod.snd ht
    change Q (σ 2) a = _
    rw [← hti, second t htj 2 (by decide), first t hti 2 (by decide), htj, hp]
  have even (k : I) (h0 : k ≠ 0) (h1 : k ≠ 1) :
      sign (r.symm.trans (Q (σ k))) = 1 := by
    have hc := hab (σ 2) (σ k) (left 2 (by decide)) (right 2 (by decide))
      (left k h0) (right k h1)
    simp only [state, eq_bit] at hc
    have he : sign r = sign (Q (σ k)) := by
      simp only [r, Q, P, changeLine, sign_trans, sign_symm]
      rw [mul_assoc, ← mul_assoc (sign (E i a (σ 2))), product_agree _ _ _ _ hc,
        mul_assoc (sign (E i a (σ k))), ← mul_assoc]
    rw [sign_trans, sign_symm, he, Int.units_mul_self]
  refine ⟨σ, π, r.symm.trans (Q (σ 3)), r.symm.trans (Q (σ 4)),
    even 3 (by decide) (by decide), even 4 (by decide) (by decide), ?_, ?_⟩
  · intro t ht
    simp only [pi0, hi] at ht
    have hti := r.injective (ht.trans hr.symm)
    simp only [pi1, hj, pi2, pi3, pi4]
    exact ⟨first t hti 2 (by decide),first t hti 3 (by decide),first t hti 4 (by decide)⟩
  · intro t ht
    simp only [pi1, hj] at ht
    have htj := (P j).injective (ht.trans hp.symm)
    simp only [pi0, hi, pi2, pi3, pi4, trans_apply, symm_apply_apply]
    exact ⟨(second t htj 2 (by decide)).symm, (second t htj 3 (by decide)).symm,
      (second t htj 4 (by decide)).symm⟩
