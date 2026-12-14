import Mathlib

private theorem short_residues (p L : ℕ) (hp : 0 < p) (A z : ℤ)
    (X : Finset ℤ) (S : Finset (ZMod p))
    (hX : ∀ x ∈ X, A ≤ x ∧ x < A + (L : ℤ) ∧ ((z - x : ℤ) : ZMod p) ∈ S) :
    X.card ≤ (L + p - 1) / p * S.card := by
  classical
  let f := fun x : ℤ => ((x - A).toNat / p, ((z - x : ℤ) : ZMod p))
  let Y := (Finset.range ((L + p - 1) / p)).product S
  have hm : Set.MapsTo f ↑X ↑Y := by
    intro x hx
    obtain ⟨ha, hb, hs⟩ := hX x hx
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, hs⟩
    change (x - A).toNat / p < (L + p - 1) / p
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (x - A).toNat p
    omega
  have hi : Set.InjOn f ↑X := by
    intro x hx y hy he
    have ha := (hX x hx).1
    have hb := (hX y hy).1
    have h₁ : (x - A).toNat / p = (y - A).toNat / p := congrArg Prod.fst he
    have h₂ : ((z - x : ℤ) : ZMod p) = ((z - y : ℤ) : ZMod p) := congrArg Prod.snd he
    have h₃ : ((x - A).toNat : ZMod p) = ((y - A).toNat : ZMod p) := by
      rw [← Int.cast_natCast (R := ZMod p) (x - A).toNat, ← Int.cast_natCast (R := ZMod p) (y - A).toNat, Int.toNat_of_nonneg (by omega : 0 ≤ x - A),
        Int.toNat_of_nonneg (by omega : 0 ≤ y - A)]
      simp only [Int.cast_sub] at h₂ ⊢
      rw [sub_right_inj.mp h₂]
    have hm' : (x - A).toNat % p = (y - A).toNat % p :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp h₃
    have e := Nat.mod_add_div (x - A).toNat p
    rw [h₁, hm', Nat.mod_add_div] at e
    omega
  simpa only [Y, Finset.product_eq_sprod, Finset.card_product, Finset.card_range] using
    Finset.card_le_card_of_injOn f hm hi

private theorem root_count (p k : ℕ) [Fact (Nat.Prime p)] (u : Fin k → ZMod p)
    (hu : ∀ i, u i ≠ 0) (w : ZMod p) :
    ((Finset.univ : Finset (ZMod p)).filter (fun x => ∃ i, w = u i * x ^ 2)).card ≤ 2 * k := by
  classical
  let F := fun i : Fin k => (Finset.univ : Finset (ZMod p)).filter (fun x => w = u i * x ^ 2)
  have h (i : Fin k) : (F i).card ≤ 2 := by
    by_cases hn : (F i).Nonempty
    · obtain ⟨x, hx⟩ := hn
      have hs : F i ⊆ {x, -x} := by
        intro y hy
        have he : u i * y ^ 2 = u i * x ^ 2 :=
          (Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hx).2
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (hu i) he))
      exact (Finset.card_le_card hs).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp
  have hs : (Finset.univ : Finset (ZMod p)).filter (fun x => ∃ i, w = u i * x ^ 2) ⊆
      Finset.univ.biUnion F := by
    intro x hx
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

private theorem layer_charge (p W k ℓ : ℕ) (hp : 0 < p) (hW : 0 < W)
    (a z : ℤ) (X : Finset ℤ) (S : ℤ → Finset (ZMod p))
    (hs : ∀ i, (S i).card ≤ 2 * k)
    (hx : ∀ x ∈ X, x ∈ Finset.Ico a (a + (ℓ : ℤ)) ∧
      ((z - x : ℤ) : ZMod p) ∈ S ((z - x) / W)) :
    (X.card : ℝ) ≤ 2 * (k : ℝ) * ((ℓ : ℝ) / p + (ℓ : ℝ) / W + 2) := by
  classical
  have hWz : 0 < (W : ℤ) := by exact_mod_cast hW
  have hWr : 0 < (W : ℝ) := by exact_mod_cast hW
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  let lo := (z - a - ℓ) / W
  let hi := (z - a) / W
  let J := Finset.Icc lo hi
  let I := Finset.Ico a (a + (ℓ : ℤ))
  let layer := fun x : ℤ => (z - x) / W
  have hm : Set.MapsTo layer ↑I ↑J := by
    intro x h
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp h
    exact Finset.mem_Icc.mpr ⟨Int.ediv_le_ediv hWz (by omega), Int.ediv_le_ediv hWz (by omega)⟩
  have hJ : (J.card : ℝ) ≤ (ℓ : ℝ) / W + 2 := by
    have hle : lo ≤ hi := Int.ediv_le_ediv hWz (by omega)
    have h₁ : hi * (W : ℤ) ≤ z - a := Int.ediv_mul_le _ hWz.ne'
    have h₂ : z - a - ℓ < (lo + 1) * (W : ℤ) := Int.lt_ediv_add_one_mul_self _ hWz
    have h : (J.card : ℤ) * W ≤ (ℓ : ℤ) + 2 * W := by
      rw [show J = Finset.Icc lo hi by rfl, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      linarith
    have h' : (J.card : ℝ) * W ≤ (ℓ : ℝ) + 2 * W := by exact_mod_cast h
    rw [← sub_le_iff_le_add, le_div_iff₀ hWr]
    linarith
  have hpiece (i : ℤ) :
      (((X.filter fun x => layer x = i).card : ℕ) : ℝ) ≤
        2 * (k : ℝ) * (((I.filter fun x => layer x = i).card : ℝ) / p + 1) := by
    let A := max a (z - (i * W + W) + 1)
    let B := min (a + ℓ) (z - i * W + 1)
    have hf : I.filter (fun x => layer x = i) = Finset.Ico A B := by
      ext x
      simp only [Finset.mem_filter, I, Finset.mem_Ico, A, B, layer, Int.ediv_eq_iff_of_pos hWz]
      omega
    rw [hf, Int.card_Ico]
    let L := (B - A).toNat
    have hbound : (X.filter fun x => layer x = i).card ≤ (L + p - 1) / p * (S i).card := by
      apply short_residues p L hp A z
      intro x h
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp h
      obtain ⟨ha, hb⟩ := hx x hx₁
      have hi' : x ∈ Finset.Ico A B := hf ▸ Finset.mem_filter.mpr ⟨ha, hx₂⟩
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hi'
      exact ⟨h₁, by unfold L; omega, hx₂ ▸ (show ((z - x : ℤ) : ZMod p) ∈ S (layer x) from hb)⟩
    have h₁ : (((L + p - 1) / p : ℕ) : ℝ) ≤ (L : ℝ) / p + 1 := by
      have h : (L + p - 1) / p * p ≤ L + p :=
        (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
      have h' : (((L + p - 1) / p : ℕ) : ℝ) * p ≤ (L : ℝ) + p := by exact_mod_cast h
      rw [← sub_le_iff_le_add, le_div_iff₀ hpr]
      linarith
    rw [mul_comm (2 * (k : ℝ))]
    exact le_trans (Nat.cast_le.mpr hbound)
      (by rw [Nat.cast_mul]; exact mul_le_mul h₁ (by exact_mod_cast hs i) (by positivity) (by positivity))
  have hX : Set.MapsTo layer ↑X ↑J := fun x h => hm (hx x h).1
  rw [Finset.card_eq_sum_card_fiberwise hX, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _ => hpiece i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise hm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hI : I.card = ℓ := by unfold I; rw [Int.card_Ico]; omega
  rw [hI]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem phase_count (q : ℕ) (old : Finset (ZMod (q + 1))) (X : Finset (ZMod (q + 1))) :
    (∑ t : ZMod (q + 1), ((X.filter (fun x => x - t ∈ old)).card : ℝ)) =
      (old.card : ℝ) * (X.card : ℝ) := by
  classical
  have h (x : ZMod (q + 1)) : (Finset.univ.filter (fun t : ZMod (q + 1) => (x : ZMod (q + 1)) - t ∈ old)).card = old.card := by
    apply Finset.card_bij (fun t _ => (x : ZMod (q + 1)) - t)
    · exact fun t ht => (Finset.mem_filter.mp ht).2
    · exact fun _ _ _ _ h => sub_right_inj.mp h
    · intro t ht
      refine ⟨(x : ZMod (q + 1)) - t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using ht
      · simp
  have e : (∑ t : ZMod (q + 1), (X.filter (fun x => x - t ∈ old)).card) =
      old.card * X.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, h]
    simp [mul_comm]
  exact_mod_cast e

theorem Conjectures.Erdos.E66QuadraticLayerPhaseTrial : (by
  classical
  exact ∀ (p W k q ℓ : ℕ) [Fact (Nat.Prime p)]
    (u : Fin k → ZMod p) (repair : Finset (ZMod p × ZMod p))
    (old : Finset (ZMod (q + 1))) (a z : ℤ),
    let s := W / p
    let Q := p * W
    let curves := (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun v => ∃ i : Fin k, v.2 = u i * v.1 ^ 2)
    let mask := ((curves ∪ repair).product (Finset.range s)).image
      (fun v => v.1.1.val + p * v.2 + W * v.1.2.val)
    let target := (Finset.Ico a (a + (ℓ : ℤ))).filter
      (fun x => ((z - x) % (Q : ℤ)).toNat ∈ mask)
    let bound := 2 * (k : ℝ) * ((ℓ : ℝ) / (p : ℝ) + (ℓ : ℝ) / (W : ℝ) + 2) +
      (((ℓ + Q - 1) / Q : ℕ) : ℝ) * (s : ℝ) * (repair.card : ℝ)
    p ≤ W → (∀ i, u i ≠ 0) →
    (target.card : ℝ) ≤ bound ∧
      (∑ t : ZMod (q + 1), ((target.filter (fun x => (x : ZMod (q + 1)) - t ∈ old)).card : ℝ)) ≤
        (old.card : ℝ) * bound) := by
  classical
  intro p W k q ℓ hp u repair old a z s Q curves mask target bound hW hu
  have hpos : 0 < p := hp.out.pos
  have hw := hpos.trans_le hW
  have hQ : 0 < Q := Nat.mul_pos hpos hw
  have hQz : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hwz : 0 < (W : ℤ) := by exact_mod_cast hw
  let code := fun v : (ZMod p × ZMod p) × ℕ =>
    v.1.1.val + p * v.2 + W * v.1.2.val
  let S := fun i : ℤ =>
    ((Finset.univ : Finset (ZMod p)).filter (fun x => ∃ j, (i : ZMod p) = u j * x ^ 2)).image
      (fun r => r + (W : ZMod p) * i)
  let I := Finset.Ico a (a + (ℓ : ℤ))
  let X := I.filter (fun x => ((z - x : ℤ) : ZMod p) ∈ S ((z - x) / W))
  let B := ((repair.product (Finset.range s)).image (fun v => (code v : ZMod Q)))
  let Y := I.filter (fun x => ((z - x : ℤ) : ZMod Q) ∈ B)
  have hmain : (X.card : ℝ) ≤ 2 * (k : ℝ) * ((ℓ : ℝ) / p + (ℓ : ℝ) / W + 2) := by
    exact layer_charge p W k ℓ hpos hw a z X S (fun i => Finset.card_image_le.trans (root_count p k u hu i))
      (fun x hx => Finset.mem_filter.mp hx)
  have hrepair : Y.card ≤ (ℓ + Q - 1) / Q * (s * repair.card) := by
    have hB : B.card ≤ s * repair.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range, mul_comm]
    apply le_trans _ (Nat.mul_le_mul_left _ hB)
    apply short_residues Q ℓ hQ a z
    intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2, hb⟩
  have hsub : target ⊆ X ∪ Y := by
    intro x hx
    obtain ⟨ha, hm⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨⟨r,v⟩,j⟩, hj, hcode⟩ := Finset.mem_image.mp hm
    obtain ⟨hr, hj'⟩ := Finset.mem_product.mp hj
    have ec : (code ((r,v),j) : ℤ) = (z - x) % (Q : ℤ) :=
      (congrArg Nat.cast hcode).trans (Int.toNat_of_nonneg (Int.emod_nonneg _ hQz.ne'))
    rcases Finset.mem_union.mp hr with hc | hb
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨ha, Finset.mem_image.mpr ?_⟩
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hc).2
      change v = u i * r ^ 2 at hi
      have hjlt : j < W / p := Finset.mem_range.mp hj'
      have hl : r.val + p * j < W := by
        have hmul := (Nat.le_div_iff_mul_le hpos).mp (Nat.succ_le_of_lt hjlt)
        rw [Nat.succ_mul, mul_comm j p] at hmul
        have hrlt := ZMod.val_lt r
        omega
      let m := (z - x) / (Q : ℤ)
      have he : z - x = (r.val : ℤ) + (p : ℤ) * j +
          (W : ℤ) * ((v.val : ℤ) + (p : ℤ) * m) := by
        have h := Int.emod_add_mul_ediv (z - x) (Q : ℤ)
        rw [← ec] at h
        change (code ((r,v),j) : ℤ) + (Q : ℤ) * m = z - x at h
        dsimp only [code, Q] at h
        push_cast at h
        linear_combination -h
      have hd : (z - x) / (W : ℤ) = (v.val : ℤ) + (p : ℤ) * m := by
        have hl' : (r.val : ℤ) + (p : ℤ) * j < W := by exact_mod_cast hl
        rw [Int.ediv_eq_iff_of_pos hwz, he, mul_comm (W : ℤ)]
        constructor
        · exact le_add_of_nonneg_left (by positivity)
        · linarith
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_⟩, ?_⟩
      · rw [hd]
        simpa using hi
      rw [hd, he]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul, add_zero, ZMod.natCast_zmod_val]
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨ha, Finset.mem_image.mpr
        ⟨((r,v),j), Finset.mem_product.mpr ⟨hb, hj'⟩, ?_⟩⟩
      rw [← Int.cast_natCast (R := ZMod Q), ec, ZMod.intCast_mod]
  have htarget : (target.card : ℝ) ≤ bound := by
    have hn := (Finset.card_le_card hsub).trans (Finset.card_union_le X Y)
    have h : (target.card : ℝ) ≤ (X.card : ℝ) + Y.card := by exact_mod_cast hn
    apply h.trans
    unfold bound
    refine add_le_add hmain ?_
    rw [mul_assoc]
    exact_mod_cast hrepair
  refine ⟨htarget, ?_⟩
  rw [phase_count]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ htarget
  apply Nat.cast_le.mpr
  let : DecidableEq (ZMod (q + 1)) := fun a b => Classical.propDecidable (a = b)
  simpa using (Finset.card_image_le (s := target) (f := fun x : ℤ => (x : ZMod (q + 1))))
