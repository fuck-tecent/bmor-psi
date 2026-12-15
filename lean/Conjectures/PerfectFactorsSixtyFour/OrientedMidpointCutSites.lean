import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.PerfectFactorsSixtyFour.OrientedMidpointCutSites : (by
    classical
    exact ∀ (p : ℕ) [Fact p.Prime], Odd p →
      ∀ i j : ZMod p, i ≠ j →
        (let mate := fun (h : ZMod p) (x : Option (ZMod p)) =>
           if x = none then some h else
           if x = some h then none else some (h + h - x.getD h)
         let res := fun (h d : ZMod p) (x : Option (ZMod p)) =>
           ((x.getD h - h) / d).val
         let rankAt := fun (h d : ZMod p) (x : Option (ZMod p)) =>
           let r := res h d x
           if x = none then 0 else if r = 0 then 1 else
           if Even r then r else p + 1 - r
         let evenSite := fun (h d : ZMod p) (x : Option (ZMod p)) =>
           let r := res h d x
           if Even r then r else p - r
         let posFirst := fun (h d : ZMod p) (x : Option (ZMod p)) =>
           x = none ∨ (x ≠ some h ∧ Even (res h d x))
         let rho := rankAt i (j - i)
         let nxt := fun k : ℕ => if k = p then 0 else k + 1
         let placed := fun (h : ZMod p) (x : Option (ZMod p)) (k : ℕ) (flag : Prop) =>
           k ≤ p ∧
           (if flag then rho x = k ∧ rho (mate h x) = nxt k
            else rho x = nxt k ∧ rho (mate h x) = k)
         Function.Injective rho ∧
         (∀ x, rho x ≤ p) ∧
         (∀ k : ℕ, k ≤ p → ∃ x, rho x = k) ∧
         (∀ x, rankAt j (i - j) x = (if rho x = 0 then 0 else p + 1 - rho x)) ∧
         (∀ x, Even (rho x) → rho (mate i x) = nxt (rho x)) ∧
         (∀ x, Odd (rho x) → rho (mate j x) = nxt (rho x)) ∧
         (∀ x, Even (evenSite i (j - i) x) ∧
           placed i x (evenSite i (j - i) x) (posFirst i (j - i) x)) ∧
         (∀ x, Odd (p - evenSite j (i - j) x) ∧
           placed j x (p - evenSite j (i - j) x) (¬ posFirst j (i - j) x)))) := by
  classical
  intro p hp ho i j hij mate res rankAt evenSite posFirst rho nxt placed
  have hp2 : 1 < p := hp.out.one_lt
  have hodd := Nat.odd_iff.mp ho
  have hd : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
  have hd' : i - j ≠ 0 := sub_ne_zero.mpr hij
  let idx (r : ℕ) := if r = 0 then 1 else if Even r then r else p+1-r
  have some_rank (h d z : ZMod p) : rankAt h d (some z) = idx ((z-h)/d).val := by
    simp [rankAt, res, idx]
  have idxb (r : ℕ) (hr : r < p) : 0 < idx r ∧ idx r ≤ p := by
    simp only [idx, Nat.even_iff]
    split_ifs <;> omega
  have idxi (r s : ℕ) (hr : r < p) (hs : s < p) (e : idx r = idx s) : r = s := by
    simp only [idx, Nat.even_iff] at e
    split_ifs at e <;> omega
  have nr : rho none = 0 := by simp [rho,rankAt]
  have sr (z : ZMod p) : rho (some z) = idx ((z-i)/(j-i)).val := some_rank _ _ _
  have inj : Function.Injective rho := by
    rintro (_ | x) (_ | y) h
    · rfl
    · rw [nr, sr] at h
      exact False.elim ((idxb _ (ZMod.val_lt _)).1.ne h)
    · rw [nr, sr] at h
      exact False.elim ((idxb _ (ZMod.val_lt _)).1.ne' h)
    · rw [sr, sr] at h
      have he := ZMod.val_injective p (idxi _ _ (ZMod.val_lt _) (ZMod.val_lt _) h)
      have hx := (div_left_inj₀ hd).mp he
      exact congrArg some (sub_left_inj.mp hx)
  have bound : ∀ x, rho x ≤ p := by
    rintro (_ | z)
    · rw [nr]; omega
    · rw [sr]; exact (idxb _ (ZMod.val_lt _)).2
  have surj (k : ℕ) (hk : k ≤ p) : ∃ x, rho x = k := by
    let f (x : Option (ZMod p)) : Fin (p+1) := ⟨rho x, Nat.lt_succ_of_le (bound x)⟩
    have hf : Function.Bijective f := by
      apply (Fintype.bijective_iff_injective_and_card f).mpr
      exact ⟨fun _ _ h => inj (congrArg Fin.val h), by simp [ZMod.card]⟩
    obtain ⟨x,hx⟩ := hf.2 ⟨k, Nat.lt_succ_of_le hk⟩
    exact ⟨x, congrArg Fin.val hx⟩
  have reverse_val (z : ZMod p) : idx (1-z).val = p+1-idx z.val := by
    have hone : (1 : ZMod p).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp2]
    by_cases h : z.val ≤ 1
    · rw [ZMod.val_sub (by omega : z.val ≤ (1:ZMod p).val), hone]
      simp only [idx, Nat.even_iff]
      split_ifs <;> omega
    · have hne : z - 1 ≠ 0 := sub_ne_zero.mpr (fun he => h (by rw [he,hone]))
      have hl := ZMod.val_lt z
      rw [← neg_sub, ZMod.neg_val, ite_eq_right hne,
        ZMod.val_sub (by omega : (1:ZMod p).val ≤ z.val), hone]
      simp only [idx, Nat.even_iff]
      split_ifs <;> omega
  have rev (x : Option (ZMod p)) :
      rankAt j (i-j) x = if rho x = 0 then 0 else p+1-rho x := by
    cases x with
    | none => simp [nr,rankAt]
    | some z =>
      rw [some_rank, sr, ite_eq_right (idxb _ (ZMod.val_lt _)).1.ne']
      have he : (z-j)/(i-j) = 1 - (z-i)/(j-i) := by
        field_simp
        ring
      rw [he, reverse_val]
  have site (h d : ZMod p) (hD : d ≠ 0) (x : Option (ZMod p)) :
      let k := evenSite h d x
      k < p ∧ Even k ∧
      (if posFirst h d x then rankAt h d x = k ∧ rankAt h d (mate h x) = k + 1
       else rankAt h d x = k+1 ∧ rankAt h d (mate h x) = k) := by
    cases x with
    | none => simp [mate, posFirst, evenSite, rankAt, res, Nat.zero_lt_of_lt hp2]
    | some z =>
      by_cases he : z = h
      · subst z
        simp [mate, posFirst, evenSite, rankAt, res, Nat.zero_lt_of_lt hp2]
      have hw : (z-h)/d ≠ 0 := div_ne_zero (sub_ne_zero.mpr he) hD
      have hv := ZMod.val_pos.mpr hw
      have hu := ZMod.val_lt ((z-h)/d)
      have hm : mate h (some z) = some (h+h-z) := by simp [mate, he]
      have hs : (h+h-z-h)/d = -((z-h)/d) := by ring
      dsimp only
      rw [hm, some_rank, some_rank, hs, ZMod.neg_val, ite_eq_right hw]
      simp [evenSite, res, posFirst, he, idx, Nat.even_iff, hD, sub_ne_zero.mpr he]
      split_ifs <;> omega
  have left (x : Option (ZMod p)) :
      Even (evenSite i (j-i) x) ∧ placed i x (evenSite i (j-i) x) (posFirst i (j-i) x) := by
    obtain ⟨hk,he,hs⟩ := site i (j-i) hd x
    refine ⟨he,hk.le, ?_⟩
    simp only [nxt, ite_eq_right hk.ne]
    exact hs
  have right (x : Option (ZMod p)) :
      Odd (p - evenSite j (i-j) x) ∧ placed j x (p - evenSite j (i-j) x)
        (¬ posFirst j (i-j) x) := by
    obtain ⟨hk,he,hs⟩ := site j (i-j) hd' x
    rw [Nat.even_iff] at he
    refine ⟨Nat.odd_iff.mpr (by omega), Nat.sub_le _ _, ?_⟩
    have hb := bound x
    have hb' := bound (mate j x)
    rw [rev, rev] at hs
    unfold nxt
    by_cases hf : posFirst j (i-j) x
    · rw [ite_eq_left hf] at hs
      rw [ite_eq_right (not_not.mpr hf)]
      split_ifs at hs ⊢ <;> rcases hs with ⟨h₁, h₂⟩ <;> first | contradiction | omega
    · rw [ite_eq_right hf] at hs
      rw [ite_eq_left hf]
      split_ifs at hs ⊢ <;> rcases hs with ⟨h₁, h₂⟩ <;> first | contradiction | omega
  refine ⟨inj, bound, surj, rev, ?_, ?_, left, right⟩
  · intro x h
    obtain ⟨hk,_,hs⟩ := left x
    split at hs
    · rw [hs.1, hs.2]
    · rw [Nat.even_iff] at h hk
      unfold nxt at hs
      split_ifs at hs <;> omega
  · intro x h
    obtain ⟨hk,_,hs⟩ := right x
    split at hs
    · rw [hs.1, hs.2]
    · rw [Nat.odd_iff] at h hk
      unfold nxt at hs
      split_ifs at hs <;> omega
