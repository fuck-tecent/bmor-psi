import Mathlib

open scoped Pointwise

namespace GoldbachSumfree

section Boundary

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def good (B X : Finset G) : Prop :=
  X.Nonempty ∧ X + B ≠ Finset.univ

private def tr (t : G) (X : Finset G) : Finset G := X.image (t + ·)

omit [Fintype G] in
private theorem card_tr (t : G) (X : Finset G) : (tr t X).card = X.card :=
  Finset.card_image_of_injective _ (add_right_injective t)

omit [Fintype G] in
private theorem tr_add (t : G) (X B : Finset G) : tr t X + B = tr t (X + B) := by
  ext g
  constructor
  · rintro hg
    obtain ⟨x, hx, b, hb, rfl⟩ := Finset.mem_add.mp hg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨y + b, Finset.mem_add.mpr ⟨y, hy, b, hb, rfl⟩,
      (add_assoc t y b).symm⟩
  · rintro hg
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨y, hy, b, hb, rfl⟩ := Finset.mem_add.mp hv
    rw [← add_assoc]
    exact Finset.mem_add.mpr ⟨t + y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, b, hb, rfl⟩

private theorem good_tr {B X : Finset G} (h : good B X) (t : G) : good B (tr t X) := by
  refine ⟨h.1.image _, ?_⟩
  rw [tr_add, ← Finset.card_lt_iff_ne_univ, card_tr, Finset.card_lt_iff_ne_univ]
  exact h.2

private theorem opposite {B X : Finset G} (h : good B X) :
    good (-B) (X + B)ᶜ ∧ (X + B)ᶜ + (-B) ⊆ Xᶜ := by
  have hs : (X + B)ᶜ + (-B) ⊆ Xᶜ := by
    intro z hz
    obtain ⟨y, hy, b, hb, rfl⟩ := Finset.mem_add.mp hz
    rw [Finset.mem_compl] at hy ⊢
    intro hx
    exact hy <| Finset.mem_add.mpr ⟨y + b, hx, -b, Finset.mem_neg'.mp hb, by simp⟩
  refine ⟨⟨?_, ?_⟩, hs⟩
  · exact Finset.nonempty_iff_ne_empty.mpr (fun he => h.2 ((Finset.compl_eq_empty_iff _).mp he))
  · intro he
    obtain ⟨x, hx⟩ := h.1
    exact Finset.mem_compl.mp (hs (he ▸ Finset.mem_univ x)) hx

/-- The 1-atom argument: minimize the additive boundary, allowing either orientation.
    Complementation reverses the orientation, making a smallest minimizer disjoint
    from every distinct translate of itself. A translate through zero is a subgroup. -/
private theorem small_boundary_subgroup (B : Finset G) (hB : B.Nonempty)
    (hgood : ∃ X, good B X) :
    ∃ H : AddSubgroup G, H ≠ ⊤ ∧
      ∀ S : Finset G, good B S → S.card + B.card ≤ (S + B).card + Nat.card H := by
  classical
  let P (k : ℕ) := ∃ (D X : Finset G), (D = B ∨ D = -B) ∧ good D X ∧
    (X + D).card - X.card = k
  have hP : ∃ k, P k := by
    obtain ⟨X, hX⟩ := hgood
    exact ⟨_, B, X, Or.inl rfl, hX, rfl⟩
  let k := Nat.find hP
  have under {D X : Finset G} (hD : D = B ∨ D = -B) (hX : good D X) :
      X.card + k ≤ (X + D).card := by
    have hn : D.Nonempty := by rcases hD with rfl | rfl <;> simpa using hB
    have hc := Finset.card_le_card_add_right (s := X) hn
    have hm : k ≤ (X + D).card - X.card := Nat.find_min' hP ⟨D, X, hD, hX, rfl⟩
    omega
  let Q (m : ℕ) := ∃ (D X : Finset G), (D = B ∨ D = -B) ∧ good D X ∧
    (X + D).card = X.card + k ∧ X.card = m
  have hQ : ∃ m, Q m := by
    obtain ⟨D, X, hD, hX, hk⟩ := Nat.find_spec hP
    have hm := under hD hX
    exact ⟨X.card, D, X, hD, hX, by omega, rfl⟩
  obtain ⟨D, X₀, hD, hX₀, he₀, hm₀⟩ := Nat.find_spec hQ
  obtain ⟨x₀, hx₀⟩ := hX₀.1
  let X := tr (-x₀) X₀
  have hz : (0 : G) ∈ X := Finset.mem_image.mpr ⟨x₀, hx₀, neg_add_cancel x₀⟩
  have hX : good D X := good_tr hX₀ _
  have he : (X + D).card = X.card + k := by simp only [X, tr_add, card_tr, he₀]
  have hm : X.card = Nat.find hQ := by simpa only [X, card_tr] using hm₀
  have minSize {E Z : Finset G} (hE : E = B ∨ E = -B) (hZ : good E Z)
      (hZeq : (Z + E).card = Z.card + k) : X.card ≤ Z.card := by
    rw [hm]
    exact Nat.find_min' hQ ⟨E, Z, hE, hZ, hZeq, rfl⟩
  have hDn : -D = B ∨ -D = -B := by
    rcases hD with rfl | rfl <;> simp
  let W := (X + D)ᶜ
  have hW : good (-D) W := (opposite hX).1
  have hWle := Finset.card_le_card (opposite hX).2
  have hWmin := under hDn hW
  have hWpart : W.card + (X + D).card = Fintype.card G := Finset.card_compl_add_card _
  have hXpart := Finset.card_add_card_compl X
  have hWeq : (W + -D).card = W.card + k := by change (W + -D).card ≤ Xᶜ.card at hWle; omega
  have hXW := minSize hDn hW hWeq
  have stable (t : G) (ht : t ∈ X) : tr t X = X := by
    let Y := tr t X
    have hY := good_tr hX t
    have hYc : Y.card = X.card := card_tr _ _
    have hYe : (Y + D).card = X.card + k := by simp only [Y, tr_add, card_tr, he]
    have hI : (X ∩ Y).Nonempty :=
      ⟨t, Finset.mem_inter.mpr ⟨ht, Finset.mem_image.mpr ⟨0, hz, add_zero t⟩⟩⟩
    have hIs : (X ∩ Y) + D ⊆ (X + D) ∩ (Y + D) := by
      intro g hg
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hg
      obtain ⟨huX, huY⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_inter.mpr ⟨Finset.mem_add.mpr ⟨u, huX, v, hv, rfl⟩,
        Finset.mem_add.mpr ⟨u, huY, v, hv, rfl⟩⟩
    have hIG : good D (X ∩ Y) := by
      refine ⟨hI, ?_⟩
      intro hu
      exact hX.2 (Finset.univ_subset_iff.mp (hu ▸ hIs.trans Finset.inter_subset_left))
    have hIL := under hD hIG
    have hIU := Finset.card_le_card hIs
    have hId := Finset.card_union_add_card_inter (X + D) (Y + D)
    have hUneq : (X + D) ∪ (Y + D) ≠ Finset.univ := by
      intro hU
      rw [hU, Finset.card_univ] at hId
      have hp := Finset.card_pos.mpr hI
      omega
    have hUeq : (X ∪ Y) + D = (X + D) ∪ (Y + D) := Finset.union_add
    have hUG : good D (X ∪ Y) := ⟨hX.1.mono Finset.subset_union_left, hUeq ▸ hUneq⟩
    have hUL := under hD hUG
    rw [hUeq] at hUL
    have hUId := Finset.card_union_add_card_inter X Y
    have hIeq : ((X ∩ Y) + D).card = (X ∩ Y).card + k := by omega
    have hIC := minSize hD hIG hIeq
    have heq : X ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hYc ▸ hIC)
    change Y = X
    apply Finset.eq_of_subset_of_card_le _ hYc.ge
    rw [← heq]
    exact Finset.inter_subset_left
  have hclosed {u v : G} (hu : u ∈ X) (hv : v ∈ X) : u + v ∈ X := by
    rw [← stable u hu]
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hneg {u : G} (hu : u ∈ X) : -u ∈ X := by
    have hu0 : (0 : G) ∈ tr u X := (stable u hu).symm ▸ hz
    obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hu0
    have : v = -u := eq_neg_of_add_eq_zero_right hvu
    exact this ▸ hv
  let H : AddSubgroup G :=
    { carrier := (X : Set G), add_mem' := hclosed, zero_mem' := hz, neg_mem' := hneg }
  have hH : H ≠ ⊤ := by
    intro ht
    have hXu : X = Finset.univ := by
      refine Finset.univ_subset_iff.mp ?_
      intro g _
      change g ∈ H
      simp [ht]
    have hDN : D.Nonempty := by rcases hD with rfl | rfl <;> simpa using hB
    obtain ⟨d, hd⟩ := hDN
    apply hX.2
    refine Finset.univ_subset_iff.mp ?_
    intro g _
    exact Finset.mem_add.mpr ⟨g - d, hXu.symm ▸ Finset.mem_univ _, d, hd, sub_add_cancel _ _⟩
  have hHc : Nat.card H = X.card := by
    rw [Nat.card_congr (show H ≃ ↥X from Equiv.refl _), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  refine ⟨H, hH, ?_⟩
  intro S hS
  have hSl := under (Or.inl rfl : B = B ∨ B = -B) hS
  have hBD : D.card = B.card := by rcases hD with rfl | rfl <;> simp
  have hBin : D.card ≤ (X + D).card := Finset.card_le_card_add_left hX.1
  omega

end Boundary

private theorem card_space (p n : ℕ) [NeZero p] : Nat.card (Fin n → ZMod p) = p ^ n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private theorem subgroup_bound {p n : ℕ} [NeZero p] (hp : p.Prime)
    (H : AddSubgroup (Fin n → ZMod p)) (hH : H ≠ ⊤) :
    Nat.card H ≤ p ^ (n - 1) := by
  have hD := H.card_addSubgroup_dvd_card
  rw [card_space] at hD
  obtain ⟨m, hm, he⟩ := (Nat.dvd_prime_pow hp).mp hD
  have hne : m ≠ n := by
    intro h
    apply hH
    apply AddSubgroup.eq_top_of_card_eq
    rw [he, h, card_space]
  rw [he]
  exact Nat.pow_le_pow_right hp.pos (by omega)

private theorem max_le {p n : ℕ} [NeZero p] (hp : p.Prime) (hp3 : p % 3 = 2)
    (hn : 1 ≤ n) (A : Finset (Fin n → ZMod p))
    (ha : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) :
    A.card ≤ (p + 1) / 3 * p ^ (n - 1) := by
  classical
  by_cases hA : A.Nonempty
  · have hd : Disjoint A (A + A) := by
      rw [Finset.disjoint_left]
      intro z hz hsum
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hsum
      exact ha x hx y hy hz
    have hG : good A A := ⟨hA, by
      intro hu
      obtain ⟨a, hm⟩ := hA
      exact (Finset.disjoint_left.mp hd) hm (hu.symm ▸ Finset.mem_univ a)⟩
    obtain ⟨H, hH, hb⟩ := small_boundary_subgroup A hA ⟨A, hG⟩
    have hu := Finset.card_le_univ (A ∪ (A + A))
    rw [Finset.card_union_of_disjoint hd, ← Nat.card_eq_fintype_card, card_space] at hu
    have hbA := hb A hG
    have hc := subgroup_bound hp H hH
    have hn' : n - 1 + 1 = n := by omega
    have hN : p ^ n = p ^ (n - 1) * p := by
      conv_lhs => rw [← hn', pow_succ]
    have hq : 3 * ((p + 1) / 3) = p + 1 := by omega
    have hh : 3 * (((p + 1) / 3) * p ^ (n - 1)) = p ^ n + p ^ (n - 1) := by
      rw [← mul_assoc, hq, hN]
      ring
    omega
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [he]

private theorem extremizer {p n : ℕ} [NeZero p] (hp3 : p % 3 = 2) (hn : 1 ≤ n) :
    ∃ A : Finset (Fin n → ZMod p), (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) ∧
      A.card = (p + 1) / 3 * p ^ (n - 1) := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    let k := p / 3
    have hp : p = 3 * k + 2 := by dsimp [k]; omega
    let I := Finset.Icc (k + 1) (2 * k + 1)
    let J := I.image (fun u : ℕ => (u : ZMod p))
    have jmem {z : ZMod p} (hz : z ∈ J) : z.val ∈ I := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      have hia := Finset.mem_Icc.mp ha
      rw [ZMod.val_natCast_of_lt (by omega)]
      exact ha
    have hJ : ∀ x ∈ J, ∀ y ∈ J, x + y ∉ J := by
      intro x hx y hy hxy
      have hx' := Finset.mem_Icc.mp (jmem hx)
      have hy' := Finset.mem_Icc.mp (jmem hy)
      have hxy' := Finset.mem_Icc.mp (jmem hxy)
      rw [ZMod.val_add] at hxy'
      by_cases his : x.val + y.val < p
      · rw [Nat.mod_eq_of_lt his] at hxy'
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ x.val + y.val),
          Nat.mod_eq_of_lt (by omega : x.val + y.val - p < p)] at hxy'
        omega
    have hJc : J.card = (p + 1) / 3 := by
      have hi : Set.InjOn (fun u : ℕ => (u : ZMod p)) I := by
        intro x hx y hy hxy
        have hix := Finset.mem_Icc.mp (Finset.mem_coe.mp hx)
        have hiy := Finset.mem_Icc.mp (Finset.mem_coe.mp hy)
        have hv := congrArg (fun v : ZMod p => v.val) hxy
        rw [ZMod.val_natCast_of_lt (by omega : x < p),
          ZMod.val_natCast_of_lt (by omega : y < p)] at hv
        exact hv
      change (I.image _).card = _
      rw [Finset.card_image_of_injOn hi]
      dsimp [I]
      rw [Nat.card_Icc]
      omega
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => ZMod p)
    let A := (J ×ˢ (Finset.univ : Finset (Fin m → ZMod p))).map e.toEmbedding
    have head {f : Fin (m + 1) → ZMod p} (hf : f ∈ A) : f 0 ∈ J := by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hf
      simpa only [e, Equiv.toEmbedding_apply, Fin.consEquiv_apply, Fin.cons_zero] using
        (Finset.mem_product.mp hv).1
    refine ⟨A, ?_, ?_⟩
    · intro x hx y hy hxy
      exact hJ (x 0) (head hx) (y 0) (head hy) (head hxy)
    · simp [A, hJc, ZMod.card]

end GoldbachSumfree

theorem Conjectures.Goldbach.R32SumfreeZ5n : (by
    classical
    exact (∀ (p : ℕ) [NeZero p], p.Prime → p % 3 = 2 → ∀ (n : ℕ), 1 ≤ n →
        (∀ A : Finset (Fin n → ZMod p), (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) →
          A.card ≤ (p + 1) / 3 * p ^ (n - 1)) ∧
        (∃ A : Finset (Fin n → ZMod p), (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) ∧
          A.card = (p + 1) / 3 * p ^ (n - 1))) ∧
      (∀ (n : ℕ), 1 ≤ n →
        (∀ A : Finset (Fin n → ZMod 5), (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) →
          A.card ≤ 2 * 5 ^ (n - 1)) ∧
        (∃ A : Finset (Fin n → ZMod 5), (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) ∧
          A.card = 2 * 5 ^ (n - 1)) ∧
        (∀ A : Finset (Fin n → ZMod 5), (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) →
          2 * 5 ^ (n - 1) < A.card →
          ∃ (H : Finset (Fin n → ZMod 5)) (e : Fin n → ZMod 5),
            (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) ∧ (0 : Fin n → ZMod 5) ∈ H ∧
            (∀ x ∈ H, -x ∈ H) ∧ H.card = 5 ^ (n - 1) ∧ e ∉ H ∧
            A ⊆ ((H.image (fun h : Fin n → ZMod 5 => e + h)) ∪
                 (H.image (fun h : Fin n → ZMod 5 => -e + h)))))) := by
  constructor
  · intro p inst hp hp3 n hn
    exact ⟨fun A hA => GoldbachSumfree.max_le hp hp3 hn A hA,
      GoldbachSumfree.extremizer hp3 hn⟩
  · intro n hn
    have hp : Nat.Prime 5 := by norm_num
    have hp3 : 5 % 3 = 2 := by norm_num
    have hhi : ∀ A : Finset (Fin n → ZMod 5),
        (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) → A.card ≤ 2 * 5 ^ (n - 1) := by
      intro A hA
      simpa using GoldbachSumfree.max_le hp hp3 hn A hA
    refine ⟨hhi, ?_, ?_⟩
    · simpa using (GoldbachSumfree.extremizer hp3 hn)
    · intro A hA hbig
      exact False.elim (not_lt_of_ge (hhi A hA) hbig)
