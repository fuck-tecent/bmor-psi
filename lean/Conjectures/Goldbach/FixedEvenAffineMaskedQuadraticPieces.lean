import Mathlib
open Finset

namespace AffineFixedLocal

lemma jumpCount (Q : ℕ) (hQ : 1 ≤ Q) (f : ℕ → ℕ × ℕ) (hm : Monotone f) :
    let R := Finset.Ico Q (2*Q)
    let S := R.image f
    let J := R.filter (fun q => Q < q ∧ f (q-1) ≠ f q)
    S.card = J.card + 1 ∧ J.card + ((f Q).1 + (f Q).2) ≤ (f (2*Q)).1 + (f (2*Q)).2 := by
  classical
  intro R S J
  let T := insert Q J
  let F := fun q => (f q).1 + (f q).2
  have sub : T ⊆ R := by
    intro i hi
    rcases mem_insert.mp hi with h|h
    · subst i; exact mem_Ico.mpr ⟨le_rfl,by omega⟩
    exact (mem_filter.mp h).1
  have strict : StrictMonoOn F (T : Set ℕ) := by
    intro i hi j hj hij
    have qi := (mem_Ico.mp (sub hi)).1
    have jJ : j ∈ J := (mem_insert.mp hj).resolve_left (by omega)
    obtain ⟨_,_,hne⟩ := mem_filter.mp jJ
    have le1 := (hm (show i ≤ j-1 by omega)).1
    have le2 := (hm (show i ≤ j-1 by omega)).2
    have hu := (hm (Nat.sub_le j 1)).1
    have hv := (hm (Nat.sub_le j 1)).2
    have neq : (f (j-1)).1 ≠ (f j).1 ∨ (f (j-1)).2 ≠ (f j).2 := by
      by_contra! h; exact hne (Prod.ext h.1 h.2)
    unfold F; omega
  have im : T.image f = S := by
    apply le_antisymm (image_mono f sub)
    intro y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    have ex : ∃ j, j ∈ R ∧ f j = f q := ⟨q,hq,rfl⟩
    let i := Nat.find ex
    have hi : i ∈ R ∧ f i = f q := Nat.find_spec ex
    refine mem_image.mpr ⟨i,?_,hi.2⟩
    by_cases he : i = Q
    · exact mem_insert.mpr (.inl he)
    obtain ⟨hl,hh⟩ := mem_Ico.mp hi.1
    refine mem_insert.mpr (.inr (mem_filter.mpr ⟨hi.1,by omega,?_⟩))
    intro heq
    have hle : i ≤ i-1 := Nat.find_min' ex ⟨mem_Ico.mpr ⟨by omega,by omega⟩,heq.trans hi.2⟩
    omega
  have ct : T.card = J.card + 1 := card_insert_of_notMem (by simp [J])
  constructor
  · rw [← im,card_image_of_injOn,ct]
    intro i hi j hj h
    exact strict.injOn hi hj (by unfold F; rw [h])
  have sz : T.card ≤ (Icc (F Q) (F (2*Q))).card := by
    apply card_le_card_of_injOn F _ strict.injOn
    intro i hi
    have h := mem_Ico.mp (sub hi)
    exact mem_Icc.mpr ⟨Nat.add_le_add (hm h.1).1 (hm h.1).2,Nat.add_le_add (hm h.2.le).1 (hm h.2.le).2⟩
  rw [ct,Nat.card_Icc] at sz
  unfold F at sz
  omega

end AffineFixedLocal
theorem Conjectures.Goldbach.FixedEvenAffineMaskedQuadraticPieces : (by
  classical
  exact ∀ (Q p N A B C D : ℕ) (σ : ℝ)
    (valid : ℕ → ℕ → Prop) (c : ℕ → ℕ → ℝ) (Y : ℤ → ℝ),
    1 ≤ Q → 0 < p → 0 < σ → σ < 1/2 → B < p → D < p →
    A < Nat.floor ((p : ℝ) * Real.rpow Q (-1/2+σ)) →
    C < Nat.floor ((p : ℝ) * Real.rpow Q (-1/2+σ)) →
    let R := Finset.Ico Q (2*Q)
    let f := fun q : ℕ => ((A*q+B)/p, (C*q+D)/p)
    let S := R.image f
    let k := fun q : ℕ => (A*q+B) % p
    let j := fun q : ℕ => (C*q+D) % p
    let P := fun (a b m q : ℕ) =>
      (N : ℤ) - (a : ℤ)*q^2 - ((b : ℤ) - (m : ℤ)*p)*q
    let jump := R.filter (fun q => Q < q ∧ f (q-1) ≠ f q)
    (jump.card : ℝ) ≤ 2 + (Q : ℝ)*(A+C : ℝ)/p ∧
    S.card = jump.card+1 ∧
    (S.card : ℝ) ≤ 3 + 2*Real.rpow Q (1/2+σ) ∧
    Real.rpow Q (1/2-σ) / 5 ≤ (Q : ℝ)/S.card ∧
    (∀ i ∈ R, ∀ l ∈ R, f i = f l → ∀ q : ℕ, i ≤ q → q ≤ l → f q = f i) ∧
    (∀ m ∈ S, ∀ q ∈ R, f q = m →
      (N : ℤ) - (q : ℤ)*k q = P A B m.1 q ∧
      (N : ℤ) - (q : ℤ)*j q = P C D m.2 q ∧
      (if valid q (k q) ∧ valid q (j q) ∧ k q ≠ j q then
        c q (k q)*Y ((N : ℤ)-(q : ℤ)*k q)*c q (j q)*Y ((N : ℤ)-(q : ℤ)*j q) else 0) =
      (if valid q (k q) ∧ valid q (j q) ∧ k q ≠ j q then
        c q (k q)*c q (j q)*Y (P A B m.1 q)*Y (P C D m.2 q) else 0))) := by
  classical
  intro Q p N A B C D σ valid c Y hQ hp hσ _ _ _ hA hC R f S k j P jump
  have hm : Monotone f := by
    intro x y h
    exact ⟨Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _),
      Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)⟩
  obtain ⟨hcard,hjmp⟩ := AffineFixedLocal.jumpCount Q hQ f hm
  change S.card = jump.card + 1 at hcard
  change jump.card + ((A*Q+B)/p + (C*Q+D)/p) ≤ (A*(2*Q)+B)/p + (C*(2*Q)+D)/p at hjmp
  have hl (x : ℕ) : x ≤ p*(x/p)+p := by
    have := Nat.mod_lt x hp
    have := Nat.div_add_mod x p
    omega
  have jumpNat : jump.card*p ≤ 2*p + Q*(A+C) := by
    have hh := Nat.mul_le_mul_left p hjmp
    simp only [Nat.mul_add] at hh
    nlinarith only [hh,hl (A*Q+B),hl (C*Q+D),Nat.mul_div_le (A*(2*Q)+B) p,Nat.mul_div_le (C*(2*Q)+D) p]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq : (0 : ℝ) < Q := by linarith
  have jumpR : (jump.card : ℝ) ≤ 2 + (Q : ℝ)*(A+C : ℝ)/p := by
    have h : (jump.card : ℝ)*p ≤ 2*p + (Q:ℝ)*((A:ℝ)+C) := by exact_mod_cast jumpNat
    field_simp
    <;> linarith
  have ha : (A:ℝ) < p * (Q:ℝ)^(-1/2+σ) :=
    lt_of_lt_of_le (Nat.cast_lt.mpr hA) (Nat.floor_le (mul_nonneg hp'.le (Real.rpow_nonneg hq.le (-1/2+σ))))
  have hc : (C:ℝ) < p * (Q:ℝ)^(-1/2+σ) :=
    lt_of_lt_of_le (Nat.cast_lt.mpr hC) (Nat.floor_le (mul_nonneg hp'.le (Real.rpow_nonneg hq.le (-1/2+σ))))
  have hqσ : (Q:ℝ) * (Q:ℝ)^(-1/2+σ) = (Q:ℝ)^(1/2+σ) := by
    rw [show (1/2+σ : ℝ) = -1/2+σ+1 by ring, Real.rpow_add hq (-1/2+σ) 1, Real.rpow_one, mul_comm]
  have hs : (S.card:ℝ) ≤ 3 + 2*(Q:ℝ)^(1/2+σ) := by
    have hh : (Q:ℝ)*(A+C : ℝ)/p ≤ 2*(Q:ℝ)^(1/2+σ) := by
      rw [div_le_iff₀ hp', ← hqσ]
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add ha.le hc.le) hq.le]
    rw [hcard,Nat.cast_add,Nat.cast_one]
    linarith
  refine ⟨jumpR,hcard,hs,?_,?_,?_⟩
  · have hs0 : (0:ℝ) < S.card := by rw [hcard]; positivity
    have h1 := Real.one_le_rpow hQ' (show (0:ℝ) ≤ 1/2+σ by linarith)
    have h2 : (Q:ℝ)^(1/2-σ) * (Q:ℝ)^(1/2+σ) = Q := by
      rw [← Real.rpow_add hq,show (1/2-σ+(1/2+σ):ℝ)=1 by ring, Real.rpow_one]
    change (Q:ℝ)^(1/2-σ) / 5 ≤ (Q : ℝ)/S.card
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ)<5) hs0]
    nlinarith only [h2,mul_le_mul_of_nonneg_left (show (S.card:ℝ) ≤ 5*(Q:ℝ)^(1/2+σ) by linarith) (Real.rpow_nonneg hq.le (1/2-σ))]
  · intro i _ l _ he q hi hl'
    exact le_antisymm ((hm hl').trans he.ge) (hm hi)
  intro m _ q _ he
  subst m
  have eq (X Y' : ℕ) : (N:ℤ) - (q:ℤ) * ((X*q+Y') % p : ℕ) = P X Y' ((X*q+Y')/p) q := by
    have hz : (p:ℤ) * (((X*q+Y')/p:ℕ):ℤ) + (((X*q+Y') % p:ℕ):ℤ) = X*(q:ℤ)+Y' := by
      exact_mod_cast Nat.div_add_mod (X*q+Y') p
    unfold P
    linear_combination -(q:ℤ) * hz
  refine ⟨eq A B,eq C D,?_⟩
  split
  · have e1 : (N:ℤ) - (q:ℤ)*k q = P A B (f q).1 q := eq A B
    have e2 : (N:ℤ) - (q:ℤ)*j q = P C D (f q).2 q := eq C D
    rw [e1,e2]; ring
  · rfl
