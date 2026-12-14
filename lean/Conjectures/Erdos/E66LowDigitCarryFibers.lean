import Mathlib

private def carryBit (a b q : ℕ) : Fin 2 :=
  ⟨(a + b) / q - (a / q + b / q), by
    have h := Nat.add_div_le_div_add_div_add_one a b q
    omega⟩

private theorem carrySub {n a : ℕ} (ha : a ≤ n) (p q : ℕ) :
    ((n / q : ℕ) : ZMod p) - ((carryBit a (n - a) q).val : ZMod p) -
        ((a / q : ℕ) : ZMod p) = (((n - a) / q : ℕ) : ZMod p) := by
  have h : a / q + (n - a) / q ≤ (a + (n - a)) / q := Nat.div_add_div_le_add_div
  have he : n / q = a / q + (n - a) / q + (carryBit a (n - a) q).val := by
    change n / q = a / q + (n - a) / q + ((a + (n - a)) / q - (a / q + (n - a) / q))
    rw [Nat.add_sub_of_le h, Nat.add_sub_of_le ha]
  rw [he, Nat.cast_add, Nat.cast_add]
  abel

private theorem carryRestore {a b m : ℕ} (hr : Nat.mod a m = Nat.mod b m)
    (hq : a / m = b / m) : a = b := by
  calc
    a = Nat.mod a m + m * (a / m) := (Nat.mod_add_div a m).symm
    _ = Nat.mod b m + m * (b / m) := by rw [hr, hq]
    _ = b := Nat.mod_add_div b m

private theorem carryUnique {a b p h : ℕ} (d : ℕ)
    (ht : a / (p * h) ^ d = b / (p * h) ^ d)
    (hm : ∀ i : ℕ, i < d → Nat.mod (a / (p * h) ^ i / p) h = Nat.mod (b / (p * h) ^ i / p) h)
    (hl : ∀ i : ℕ, i < d → ((a / (p * h) ^ i : ℕ) : ZMod p) =
      ((b / (p * h) ^ i : ℕ) : ZMod p)) : a = b := by
  induction d with
  | zero => simpa using ht
  | succ d ih =>
    refine ih ?_ (fun i hi => hm i (Nat.lt_succ_of_lt hi)) (fun i hi => hl i (Nat.lt_succ_of_lt hi))
    refine carryRestore ((ZMod.natCast_eq_natCast_iff' _ _ _).mp (hl d (Nat.lt_succ_self d))) ?_
    refine carryRestore (hm d (Nat.lt_succ_self d)) ?_
    simpa only [pow_succ, Nat.div_div_eq_div_mul, Nat.mul_assoc] using ht

private theorem carryCount {α β γ : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (g : α → γ) (U : β → Finset γ) (K : ℕ)
    (hf : ∀ a ∈ s, f a ∈ t) (hg : ∀ a ∈ s, g a ∈ U (f a))
    (hinj : ∀ a b, f a = f b → g a = g b → a = b)
    (hU : ∀ b, (U b).card ≤ K) : s.card ≤ t.card * K := by
  calc
    s.card = ∑ b ∈ t, (s.filter fun a => f a = b).card :=
      Finset.card_eq_sum_card_fiberwise fun a ha => hf a ha
    _ ≤ ∑ _b ∈ t, K := by
      refine Finset.sum_le_sum ?_
      intro b _
      refine le_trans (Finset.card_le_card_of_injOn g ?_ ?_) (hU b)
      · intro a ha
        obtain ⟨hs, he⟩ := Finset.mem_filter.mp ha
        rw [← he]
        exact hg a hs
      · intro a ha c hc e
        exact hinj a c ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm) e
    _ = t.card * K := by rw [Finset.sum_const, smul_eq_mul]

theorem Conjectures.Erdos.E66LowDigitCarryFibers : (by
  classical
  exact ∀ (p h d L K : ℕ), 2 ≤ p → 0 < h →
    ∀ (P : Finset ℕ) (C : Finset (Fin d → ZMod p)),
      (∀ a ∈ P, a ≤ L) →
      let low := fun (a : ℕ) (i : Fin d) => ((a / (p * h) ^ i.val : ℕ) : ZMod p)
      (∀ v : Fin d → ZMod p,
        ((P.image low).filter (fun x => v - x ∈ C)).card ≤ K) →
      ∀ n : ℕ, (P.filter (fun a => a ≤ n ∧ low (n - a) ∈ C)).card ≤
        2 ^ d * h ^ d * (L / (p * h) ^ d + 1) * K) := by
  classical
  intro p h d L K _hp hh P C hP low hK n
  let t := ((Finset.univ : Finset (Fin d → Fin 2)) ×ˢ
    (Finset.univ : Finset (Fin d → Fin h))) ×ˢ Finset.range (L / (p * h) ^ d + 1)
  let bits (a : ℕ) (i : Fin d) := carryBit a (n - a) ((p * h) ^ i.val)
  let mid (a : ℕ) (i : Fin d) : Fin h :=
    ⟨Nat.mod (a / (p * h) ^ i.val / p) h, Nat.mod_lt _ hh⟩
  let code (a : ℕ) := ((bits a, mid a), a / (p * h) ^ d)
  let v (u : Fin d → Fin 2) (i : Fin d) : ZMod p := low n i - (u i).val
  let U (z : ((Fin d → Fin 2) × (Fin d → Fin h)) × ℕ) :=
    (P.image low).filter (fun x => v z.1.1 - x ∈ C)
  calc
    _ ≤ t.card * K := by
      refine carryCount _ t code low U K ?_ ?_ ?_ (fun z => hK (v z.1.1))
      · intro a ha
        have hL := hP a (Finset.mem_filter.mp ha).1
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hL))⟩
      · intro a ha
        obtain ⟨haP, han, haC⟩ := Finset.mem_filter.mp ha
        have he : v (bits a) - low a = low (n - a) := by
          funext i
          exact carrySub han p ((p * h) ^ i.val)
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem low haP, ?_⟩
        change v (bits a) - low a ∈ C
        rw [he]
        exact haC
      · intro a b he hl
        have hm : mid a = mid b := congrArg Prod.snd (congrArg Prod.fst he)
        exact carryUnique (p := p) (h := h) d (congrArg Prod.snd he)
          (fun i hi => congrArg Fin.val (congrFun hm ⟨i, hi⟩))
          (fun i hi => congrFun hl ⟨i, hi⟩)
    _ = _ := by
      simp only [t, Finset.card_product, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Finset.card_range]
