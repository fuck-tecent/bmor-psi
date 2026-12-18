import Conjectures.BenGreen.U4Separated.SubspaceProj

namespace BenGreenU4SeparatedAux

noncomputable section

open Finset BigOperators
open scoped Matrix

/-! ### Part 4: Mean-rank stability on arbitrary finite abelian groups (`U4Rank`) -/

section MeanRankStability

variable {p : ℕ} [Fact p.Prime]

lemma two_ne_zero_zmod (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  omega

private lemma four_ne_zero_zmod (hp : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  intro h
  have hdiv : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h)
  have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdiv
  omega

def cob {H : Type*} [AddCommGroup H] {i j : ℕ}
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) (x y : H) :
    Matrix (Fin i) (Fin j) (ZMod p) :=
  F x + F y - F (x + y)

private lemma cob_odd_sym_perm1 {H : Type*} [AddCommGroup H] {m : ℕ}
    {F : H → Mat (ZMod p) m} (hodd : ∀ x, F (-x) = -F x) (x y : H) :
    cob F x y = F x + F y + F (-x - y) := by
  unfold cob
  have h : -x - y = -(x + y) := by abel
  rw [h, hodd, sub_eq_add_neg]

private lemma cob_odd_comm {H : Type*} [AddCommGroup H] {m : ℕ}
    {F : H → Mat (ZMod p) m} (x y : H) :
    cob F x y = cob F y x := by
  unfold cob
  rw [add_comm (F x), add_comm x y]

private lemma cob_odd_rot {H : Type*} [AddCommGroup H] {m : ℕ}
    {F : H → Mat (ZMod p) m} (hodd : ∀ x, F (-x) = -F x) (x y : H) :
    cob F x (-x - y) = cob F x y := by
  rw [cob_odd_sym_perm1 hodd, cob_odd_sym_perm1 hodd]
  have h1 : -x - (-x - y) = y := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, neg_add_cancel_left]
  rw [h1]
  abel

private lemma cob_odd_neg {H : Type*} [AddCommGroup H] {m : ℕ}
    {F : H → Mat (ZMod p) m} (hodd : ∀ x, F (-x) = -F x) (x y : H) :
    cob F (-x) (-y) = -cob F x y := by
  unfold cob
  have h1 : -x + -y = -(x + y) := by abel
  rw [h1, hodd, hodd, hodd]
  abel

private lemma cob_cocycle {H : Type*} [AddCommGroup H] {m : ℕ}
    (F : H → Mat (ZMod p) m) (x y t : H) :
    cob F x y + cob F (x + y) (t - y) = cob F x t + cob F y (t - y) := by
  unfold cob
  have h1 : x + y + (t - y) = x + t := by abel
  have h2 : y + (t - y) = t := by abel
  rw [h1, h2]
  abel

private lemma cob_shift_diff {H : Type*} [AddCommGroup H] {m : ℕ}
    {F : H → Mat (ZMod p) m} (hodd : ∀ x, F (-x) = -F x) (x y k : H) :
    cob F x y - cob F (x + k) (y - k) =
      (F (-y + k) - F (-y)) - (F (x + k) - F x) := by
  unfold cob
  have h1 : x + k + (y - k) = x + y := by abel
  have h2 : y - k = -(-y + k) := by abel
  have h3 : y = -(-y) := by abel
  rw [h1, h2, hodd (-y + k)]
  conv_lhs => rw [h3, hodd (-y)]
  abel_nf

private lemma sum_bijective_eq {α β : Type*} [Fintype α] [Fintype β] {M : Type*}
    [AddCommMonoid M] (e : α ≃ β) (f : β → M) :
    ∑ a : α, f (e a) = ∑ b : β, f b :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma exists_min_pair_weighted {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 ≤ g a)
    (hf : ∑ a : α, f a ≤ A * (Fintype.card α : ℝ))
    (hg : ∑ a : α, g a ≤ B * (Fintype.card α : ℝ)) :
    ∃ a : α, f a ≤ 2 * A ∧ g a ≤ 2 * B := by
  classical
  have hsum : ∑ a : α, (f a / A + g a / B) ≤ 2 * (Fintype.card α : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have h1 : (∑ a : α, f a) / A ≤ (Fintype.card α : ℝ) := (div_le_iff₀ hA).mpr (by linarith)
    have h2 : (∑ a : α, g a) / B ≤ (Fintype.card α : ℝ) := (div_le_iff₀ hB).mpr (by linarith)
    linarith
  have hle : ∃ a ∈ (Finset.univ : Finset α), f a / A + g a / B ≤ 2 := by
    by_contra h
    push Not at h
    have hgt : ∑ a ∈ (Finset.univ : Finset α), (2 : ℝ) <
        ∑ a ∈ (Finset.univ : Finset α), (f a / A + g a / B) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a ha => h a ha)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgt
    linarith
  obtain ⟨a, _, ha⟩ := hle
  have hfa : 0 ≤ f a / A := div_nonneg (hf0 a) (le_of_lt hA)
  have hga : 0 ≤ g a / B := div_nonneg (hg0 a) (le_of_lt hB)
  exact ⟨a, (div_le_iff₀ hA).mp (by linarith), (div_le_iff₀ hB).mp (by linarith)⟩

lemma exists_le_avg {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) {A : ℝ} (hf : ∑ a : α, f a ≤ A * (Fintype.card α : ℝ)) :
    ∃ a : α, f a ≤ A := by
  classical
  by_contra h
  push Not at h
  have hgt : ∑ _a ∈ (Finset.univ : Finset α), A < ∑ a ∈ (Finset.univ : Finset α), f a :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => h a)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgt
  linarith

private lemma neg_sub_inv {H : Type*} [AddCommGroup H] (a b : H) :
    -a - (-a - b) = b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, neg_add_cancel_left]

private lemma neg_sub_cancel_r {H : Type*} [AddCommGroup H] (a b : H) :
    -(-a - b) - b = a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_neg_cancel_right]

private lemma mulVecLin_sub_apply {K : Type*} [Field K] {m : ℕ} (A B : Mat K m) (v : Vec K m) :
    (A - B).mulVecLin v = A.mulVecLin v - B.mulVecLin v := by
  simp

private lemma mulVecLin_add_apply {K : Type*} [Field K] {m : ℕ} (A B : Mat K m) (v : Vec K m) :
    (A + B).mulVecLin v = A.mulVecLin v + B.mulVecLin v := by
  simp

private lemma mulVecLin_smul_apply {K : Type*} [Field K] {m : ℕ} (c : K) (A : Mat K m) (v : Vec K m) :
    (c • A).mulVecLin v = c • A.mulVecLin v := by
  simp

private lemma contraction_step1 {H : Type*} [AddCommGroup H] [Fintype H]
    {m : ℕ} (F : H → Mat (ZMod p) m)
    (hodd : ∀ x, F (-x) = -F x) (hsym : ∀ x, (F x)ᵀ = F x)
    (hpos : 0 < ∑ x : H, ∑ y : H, (cob F x y).rank)
    {t1 : ℝ} (ht1 : 0 < t1) :
    let Sdef : ℝ := ∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)
    let CU : ℝ := 8 + 2 / t1
    ∃ (U : H → Submodule (ZMod p) (Vec (ZMod p) m)) (J : H → H → Mat (ZMod p) m),
      (∀ g, U (-g) = U g) ∧
      (∑ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ)) ≤ CU * Sdef / (Fintype.card H : ℝ) ∧
      (∑ x : H, ∑ y : H, ((rho (cob F x y) (U (-x - y)) (U x ⊔ U y)) : ℝ)) ≤ 2 * t1 * Sdef ∧
      (∀ x y, LinearMap.range (J x y).mulVecLin ≤ U x) ∧
      (∀ x y, LinearMap.range (J x y)ᵀ.mulVecLin ≤ U x) ∧
      (∑ x : H, ∑ y : H, ((rho (cob F x y - J x y) (U (-x - y)) (U y)) : ℝ)) ≤
        4 * t1 * Sdef := by
  classical
  intro Sdef CU
  have hHpos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have : Nonempty H := Fintype.card_pos_iff.mp Fintype.card_pos
  have hSdef_pos : 0 < Sdef := by
    have : (0 : ℝ) < ((∑ x : H, ∑ y : H, (cob F x y).rank : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
    simpa [Sdef] using this
  have hcob_sym : ∀ x y : H, (cob F x y)ᵀ = cob F x y := fun x y => by
    simp [cob, hsym]
  have hW_ex : ∀ z : H, ∃ W : Submodule (ZMod p) (Vec (ZMod p) m),
      t1 * (Fintype.card H : ℝ) * (Module.finrank (ZMod p) ↥W : ℝ) ≤
        ∑ x : H, ((cob F x (-z - x)).rank : ℝ) ∧
      ∀ U : Submodule (ZMod p) (Vec (ZMod p) m),
        ∑ x : H, (qdim W (U ⊓ LinearMap.range (cob F x (-z - x)).mulVecLin) : ℝ) ≤
          t1 * (Fintype.card H : ℝ) * (Module.finrank (ZMod p) ↥U : ℝ) := fun z =>
    exists_variational_subspace (fun x : H => LinearMap.range (cob F x (-z - x)).mulVecLin) ht1
  choose W hW_dim hW_int using hW_ex
  have hsum_cob_z : ∑ z : H, ∑ x : H, ((cob F x (-z - x)).rank : ℝ) = Sdef := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact sum_bijective_eq
      { toFun := fun z => -z - x
        invFun := fun y => -y - x
        left_inv := fun z => neg_sub_cancel_r z x
        right_inv := fun y => neg_sub_cancel_r y x }
      (fun y => ((cob F x y).rank : ℝ))
  have hW_sum_dim : t1 * (Fintype.card H : ℝ) * (∑ z : H, (Module.finrank (ZMod p) ↥(W z) : ℝ)) ≤
      Sdef := by
    rw [Finset.mul_sum, ← hsum_cob_z]
    exact Finset.sum_le_sum fun z _ => hW_dim z
  have hW_int_sum : ∑ k : H, ∑ x : H, ∑ y : H,
      (qdim (W (-x - y))
        (LinearMap.range (cob F x y).mulVecLin ⊓
          LinearMap.range (cob F (x + k) (y - k)).mulVecLin) : ℝ) ≤
      t1 * (Fintype.card H : ℝ) * Sdef := by
    have h1 : ∀ z : H, ∑ x : H, ∑ x' : H,
        (qdim (W z)
          (LinearMap.range (cob F x (-z - x)).mulVecLin ⊓
            LinearMap.range (cob F x' (-z - x')).mulVecLin) : ℝ) ≤
        t1 * (Fintype.card H : ℝ) * ∑ x : H, ((cob F x (-z - x)).rank : ℝ) := by
      intro z
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => hW_int z (LinearMap.range (cob F x (-z - x)).mulVecLin)
    have h2 : ∑ z : H, ∑ x : H, ∑ x' : H,
        (qdim (W z)
          (LinearMap.range (cob F x (-z - x)).mulVecLin ⊓
            LinearMap.range (cob F x' (-z - x')).mulVecLin) : ℝ) ≤
        t1 * (Fintype.card H : ℝ) * Sdef := by
      calc _ ≤ ∑ z : H, (t1 * (Fintype.card H : ℝ) * ∑ x : H, ((cob F x (-z - x)).rank : ℝ)) :=
            Finset.sum_le_sum fun z _ => h1 z
        _ = t1 * (Fintype.card H : ℝ) * ∑ z : H, ∑ x : H, ((cob F x (-z - x)).rank : ℝ) := by
            rw [← Finset.mul_sum]
        _ = t1 * (Fintype.card H : ℝ) * Sdef := by rw [hsum_cob_z]
    have hbij : ∑ k : H, ∑ x : H, ∑ y : H,
        (qdim (W (-x - y))
          (LinearMap.range (cob F x y).mulVecLin ⊓
            LinearMap.range (cob F (x + k) (y - k)).mulVecLin) : ℝ) =
        ∑ z : H, ∑ x : H, ∑ x' : H,
          (qdim (W z)
            (LinearMap.range (cob F x (-z - x)).mulVecLin ⊓
              LinearMap.range (cob F x' (-z - x')).mulVecLin) : ℝ) := by
      simp_rw [← Fintype.sum_prod_type']
      let e : (H × H × H) ≃ (H × H × H) :=
        { toFun := fun ⟨k, x, y⟩ => ⟨-x - y, x, x + k⟩
          invFun := fun ⟨z, x, x'⟩ => ⟨x' - x, x, -z - x⟩
          left_inv := fun ⟨k, x, y⟩ => by
            ext <;> dsimp
            · abel
            · rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_neg_cancel_comm]
          right_inv := fun ⟨z, x, x'⟩ => by
            ext <;> dsimp
            · rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg]; abel
            · abel }
      refine Fintype.sum_equiv e _ _ fun ⟨k, x, y⟩ => ?_
      dsimp [e]
      have h1' : -(-x - y) - x = y := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg]; abel
      have h2' : -(-x - y) - (x + k) = y - k := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg]; abel
      rw [h1', h2']
    rw [hbij]
    exact h2
  let diffk : H → H → Mat (ZMod p) m := fun k g => F (g + k) - F g
  have hdiffk_sum : ∑ k : H, ∑ x0 : H, ∑ g : H, ((diffk k g - diffk k x0).rank : ℝ) ≤
      2 * (Fintype.card H : ℝ) * Sdef := by
    have hrew : ∑ k : H, ∑ x0 : H, ∑ g : H, ((diffk k g - diffk k x0).rank : ℝ) =
        ∑ k : H, ∑ x : H, ∑ y : H, ((cob F x y - cob F (x + k) (y - k)).rank : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ∀ x0 g : H, diffk k g - diffk k x0 = cob F x0 (-g) - cob F (x0 + k) (-g - k) := by
        intro x0 g
        rw [cob_shift_diff hodd x0 (-g) k]
        simp [diffk]
      simp_rw [h1]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      exact (sum_bijective_eq (Equiv.neg H)
        (fun y => ((cob F x0 y - cob F (x0 + k) (y - k)).rank : ℝ)))
    rw [hrew]
    calc ∑ k : H, ∑ x : H, ∑ y : H, ((cob F x y - cob F (x + k) (y - k)).rank : ℝ)
        ≤ ∑ k : H, ∑ x : H, ∑ y : H,
            (((cob F x y).rank : ℝ) + ((cob F (x + k) (y - k)).rank : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x _ =>
            Finset.sum_le_sum fun y _ => ?_
          exact_mod_cast rank_sub_le (cob F x y) (cob F (x + k) (y - k))
      _ = ∑ k : H, ((∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)) +
            (∑ x : H, ∑ y : H, ((cob F (x + k) (y - k)).rank : ℝ))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [Finset.sum_add_distrib]
      _ = ∑ _k : H, (Sdef + Sdef) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          trans ∑ x : H, ∑ y : H, ((cob F (x + k) y).rank : ℝ)
          · refine Finset.sum_congr rfl fun x _ =>
              sum_bijective_eq (Equiv.subRight k) (fun y => ((cob F (x + k) y).rank : ℝ))
          · exact sum_bijective_eq (Equiv.addRight k)
              (fun x => ∑ y : H, ((cob F x y).rank : ℝ))
      _ = 2 * (Fintype.card H : ℝ) * Sdef := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hkx0 : ∃ p0 : H × H,
      (∑ x : H, ∑ y : H,
        (qdim (W (-x - y))
          (LinearMap.range (cob F x y).mulVecLin ⊓
            LinearMap.range (cob F (x + p0.1) (y - p0.1)).mulVecLin) : ℝ)) ≤
        2 * (t1 * Sdef) ∧
      (∑ g : H, ((diffk p0.1 g - diffk p0.1 p0.2).rank : ℝ)) ≤
        2 * (2 * Sdef / (Fintype.card H : ℝ)) := by
    apply exists_min_pair_weighted
      (f := fun p0 : H × H => ∑ x : H, ∑ y : H,
        (qdim (W (-x - y))
          (LinearMap.range (cob F x y).mulVecLin ⊓
            LinearMap.range (cob F (x + p0.1) (y - p0.1)).mulVecLin) : ℝ))
      (g := fun p0 : H × H => ∑ g : H, ((diffk p0.1 g - diffk p0.1 p0.2).rank : ℝ))
      (A := t1 * Sdef) (B := 2 * Sdef / (Fintype.card H : ℝ))
      (by positivity) (by positivity)
      (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    · rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      calc (Fintype.card H : ℝ) * ∑ k : H, ∑ x : H, ∑ y : H, _
          ≤ (Fintype.card H : ℝ) * (t1 * (Fintype.card H : ℝ) * Sdef) :=
            mul_le_mul_of_nonneg_left hW_int_sum (le_of_lt hHpos)
        _ = t1 * Sdef * ((Fintype.card H : ℝ) * (Fintype.card H : ℝ)) := by ring
    · rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
      have : 2 * Sdef / (Fintype.card H : ℝ) * ((Fintype.card H : ℝ) * (Fintype.card H : ℝ)) =
          2 * (Fintype.card H : ℝ) * Sdef := by field_simp
      rw [this]
      exact hdiffk_sum
  obtain ⟨⟨k, x0⟩, hk_int, hx0_dim⟩ := hkx0
  dsimp only at hk_int hx0_dim
  let V : H → Submodule (ZMod p) (Vec (ZMod p) m) := fun g =>
    LinearMap.range (diffk k g - diffk k x0).mulVecLin
  let U : H → Submodule (ZMod p) (Vec (ZMod p) m) := fun g =>
    V g ⊔ V (-g) ⊔ W g ⊔ W (-g)
  have hU_neg : ∀ g : H, U (-g) = U g := fun g => by
    simp only [U, neg_neg]; ac_rfl
  have hU_sum_dim : ∑ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ) ≤
      CU * Sdef / (Fintype.card H : ℝ) := by
    have hV_sum : ∑ g : H, (Module.finrank (ZMod p) ↥(V g) : ℝ) ≤
        4 * Sdef / (Fintype.card H : ℝ) := by
      have : ∀ g, Module.finrank (ZMod p) ↥(V g) = (diffk k g - diffk k x0).rank := fun _ => rfl
      simp_rw [this]
      calc ∑ g : H, ((diffk k g - diffk k x0).rank : ℝ)
          ≤ 2 * (2 * Sdef / (Fintype.card H : ℝ)) := hx0_dim
        _ = 4 * Sdef / (Fintype.card H : ℝ) := by ring
    have hW_sum' : ∑ g : H, (Module.finrank (ZMod p) ↥(W g) : ℝ) ≤
        Sdef / (t1 * (Fintype.card H : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hW_sum_dim]
    have hU_le : ∀ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ) ≤
        (Module.finrank (ZMod p) ↥(V g) : ℝ) + (Module.finrank (ZMod p) ↥(V (-g)) : ℝ) +
        (Module.finrank (ZMod p) ↥(W g) : ℝ) + (Module.finrank (ZMod p) ↥(W (-g)) : ℝ) := by
      intro g
      have h1 := Submodule.finrank_add_le_finrank_add_finrank (V g ⊔ V (-g) ⊔ W g) (W (-g))
      have h2 := Submodule.finrank_add_le_finrank_add_finrank (V g ⊔ V (-g)) (W g)
      have h3 := Submodule.finrank_add_le_finrank_add_finrank (V g) (V (-g))
      have hnat : Module.finrank (ZMod p) ↥(U g) ≤
          Module.finrank (ZMod p) ↥(V g) + Module.finrank (ZMod p) ↥(V (-g)) +
          Module.finrank (ZMod p) ↥(W g) + Module.finrank (ZMod p) ↥(W (-g)) := by
        dsimp only [U]; omega
      exact_mod_cast hnat
    have hnegV : ∑ g : H, (Module.finrank (ZMod p) ↥(V (-g)) : ℝ) =
        ∑ g : H, (Module.finrank (ZMod p) ↥(V g) : ℝ) :=
      sum_bijective_eq (Equiv.neg H) (fun g => (Module.finrank (ZMod p) ↥(V g) : ℝ))
    have hnegW : ∑ g : H, (Module.finrank (ZMod p) ↥(W (-g)) : ℝ) =
        ∑ g : H, (Module.finrank (ZMod p) ↥(W g) : ℝ) :=
      sum_bijective_eq (Equiv.neg H) (fun g => (Module.finrank (ZMod p) ↥(W g) : ℝ))
    calc ∑ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ)
        ≤ ∑ g : H, ((Module.finrank (ZMod p) ↥(V g) : ℝ) + (Module.finrank (ZMod p) ↥(V (-g)) : ℝ) +
            (Module.finrank (ZMod p) ↥(W g) : ℝ) + (Module.finrank (ZMod p) ↥(W (-g)) : ℝ)) :=
          Finset.sum_le_sum fun g _ => hU_le g
      _ = 2 * (∑ g : H, (Module.finrank (ZMod p) ↥(V g) : ℝ)) +
          2 * (∑ g : H, (Module.finrank (ZMod p) ↥(W g) : ℝ)) := by
          simp only [Finset.sum_add_distrib, hnegV, hnegW]; ring
      _ ≤ 2 * (4 * Sdef / (Fintype.card H : ℝ)) + 2 * (Sdef / (t1 * (Fintype.card H : ℝ))) := by
          linarith
      _ = CU * Sdef / (Fintype.card H : ℝ) := by
          dsimp only [CU]; field_simp; ring
  have hrho_base : ∀ x y : H,
      rho (cob F x y) (U (-x - y)) (U x ⊔ U y) ≤
        qdim (W (-x - y))
          (LinearMap.range (cob F x y).mulVecLin ⊓
            LinearMap.range (cob F (x + k) (y - k)).mulVecLin) := by
    intro x y
    have h1 : rho (cob F x y) (U (-x - y)) (U x ⊔ U y) ≤
        rho (cob F x y) (W (-x - y)) (V x ⊔ V (-y)) := by
      refine le_trans (rho_anti_left _ ?_) (rho_anti_right _ ?_)
      · exact le_trans le_sup_right le_sup_left
      · refine sup_le ?_ ?_
        · exact le_trans (le_trans le_sup_left (le_trans le_sup_left le_sup_left)) le_sup_left
        · exact le_trans (le_trans le_sup_right (le_trans le_sup_left le_sup_left)) le_sup_right
    refine le_trans h1 ?_
    unfold rho
    apply qdim_mono_right
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨v, rfl⟩, ?_⟩
    have hv_Vx : v ∈ orth (V x) := (orth_sup (V x) (V (-y)) ▸ hv).1
    have hv_Vy : v ∈ orth (V (-y)) := (orth_sup (V x) (V (-y)) ▸ hv).2
    have hdiff_sym : ∀ g : H, (diffk k g - diffk k x0)ᵀ = diffk k g - diffk k x0 := fun g => by
      simp [diffk, hsym]
    have hx_zero : (diffk k x - diffk k x0).mulVecLin v = 0 := by
      rw [← LinearMap.mem_ker, ker_mulVecLin_eq_orth_row, hdiff_sym]
      exact hv_Vx
    have hy_zero : (diffk k (-y) - diffk k x0).mulVecLin v = 0 := by
      rw [← LinearMap.mem_ker, ker_mulVecLin_eq_orth_row, hdiff_sym]
      exact hv_Vy
    have hsub_zero : (cob F x y - cob F (x + k) (y - k)).mulVecLin v = 0 := by
      have hid : cob F x y - cob F (x + k) (y - k) =
          (diffk k (-y) - diffk k x0) - (diffk k x - diffk k x0) := by
        rw [cob_shift_diff hodd x y k]; dsimp only [diffk]; abel
      rw [hid, mulVecLin_sub_apply, hy_zero, hx_zero, sub_self]
    have heq : (cob F x y).mulVecLin v = (cob F (x + k) (y - k)).mulVecLin v := by
      rw [mulVecLin_sub_apply, sub_eq_zero] at hsub_zero
      exact hsub_zero
    exact ⟨v, heq.symm⟩
  have hrho_base_sum : ∑ x : H, ∑ y : H, ((rho (cob F x y) (U (-x - y)) (U x ⊔ U y)) : ℝ) ≤
      2 * t1 * Sdef := by
    calc ∑ x : H, ∑ y : H, ((rho (cob F x y) (U (-x - y)) (U x ⊔ U y)) : ℝ)
        ≤ ∑ x : H, ∑ y : H, (qdim (W (-x - y))
            (LinearMap.range (cob F x y).mulVecLin ⊓
              LinearMap.range (cob F (x + k) (y - k)).mulVecLin) : ℝ) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by exact_mod_cast hrho_base x y
      _ ≤ 2 * (t1 * Sdef) := hk_int
      _ = 2 * t1 * Sdef := by ring
  have hJ_ex : ∀ x y : H, ∃ J : Mat (ZMod p) m,
      LinearMap.range J.mulVecLin ≤ U x ∧
      LinearMap.range Jᵀ.mulVecLin ≤ U x ∧
      rho (cob F x y - J) (U (-x - y)) (U y) ≤
        rho (cob F x y) (U (-x - y)) (U x ⊔ U y) +
        rho (cob F x y) (U x ⊔ U (-x - y)) (U y) := fun x y =>
    exists_J_of_rho (cob F x y) (U x) (U y) (U (-x - y))
  choose J hJ_col hJ_row hJ_rho using hJ_ex
  have hrho_rot_sum : ∑ x : H, ∑ y : H, ((rho (cob F x y) (U x ⊔ U (-x - y)) (U y)) : ℝ) ≤
      2 * t1 * Sdef := by
    have heq : ∑ x : H, ∑ y : H, ((rho (cob F x y) (U x ⊔ U (-x - y)) (U y)) : ℝ) =
        ∑ x : H, ∑ y : H, ((rho (cob F x y) (U (-x - y)) (U x ⊔ U y)) : ℝ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Eq.trans ?_ (sum_bijective_eq
        { toFun := fun y => -x - y
          invFun := fun y => -x - y
          left_inv := fun y => neg_sub_inv x y
          right_inv := fun y => neg_sub_inv x y }
        (fun y => ((rho (cob F x y) (U (-x - y)) (U x ⊔ U y)) : ℝ)))
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [Equiv.coe_fn_mk]
      rw [neg_sub_inv x y, cob_odd_rot hodd, ← rho_transpose, hcob_sym]
    rw [heq]
    exact hrho_base_sum
  have hJ_rho_sum : ∑ x : H, ∑ y : H, ((rho (cob F x y - J x y) (U (-x - y)) (U y)) : ℝ) ≤
      4 * t1 * Sdef := by
    calc ∑ x : H, ∑ y : H, ((rho (cob F x y - J x y) (U (-x - y)) (U y)) : ℝ)
        ≤ ∑ x : H, ∑ y : H, (((rho (cob F x y) (U (-x - y)) (U x ⊔ U y)) : ℝ) +
            ((rho (cob F x y) (U x ⊔ U (-x - y)) (U y)) : ℝ)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by exact_mod_cast hJ_rho x y
      _ = (∑ x : H, ∑ y : H, ((rho (cob F x y) (U (-x - y)) (U x ⊔ U y)) : ℝ)) +
          (∑ x : H, ∑ y : H, ((rho (cob F x y) (U x ⊔ U (-x - y)) (U y)) : ℝ)) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ 2 * t1 * Sdef + 2 * t1 * Sdef := add_le_add hrho_base_sum hrho_rot_sum
      _ = 4 * t1 * Sdef := by ring
  exact ⟨U, J, hU_neg, hU_sum_dim, hrho_base_sum, hJ_col, hJ_row, hJ_rho_sum⟩

private lemma contraction_step2 (hp : 5 ≤ p) {H : Type*} [AddCommGroup H] [Fintype H]
    {m : ℕ} (F : H → Mat (ZMod p) m)
    (hodd : ∀ x, F (-x) = -F x) (hsym : ∀ x, (F x)ᵀ = F x)
    (U : H → Submodule (ZMod p) (Vec (ZMod p) m)) (J : H → H → Mat (ZMod p) m)
    {t1 CU t2 : ℝ} (ht2 : 0 < t2)
    (hU_neg : ∀ g, U (-g) = U g)
    (hU_sum_dim : ∑ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ) ≤
      CU * (∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)) / (Fintype.card H : ℝ))
    (hrho_base_sum : ∑ x : H, ∑ y : H, ((rho (cob F x y) (U (-x - y)) (U x ⊔ U y)) : ℝ) ≤
      2 * t1 * (∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)))
    (hJ_col : ∀ x y, LinearMap.range (J x y).mulVecLin ≤ U x)
    (hJ_row : ∀ x y, LinearMap.range (J x y)ᵀ.mulVecLin ≤ U x)
    (hJ_rho_sum : ∑ x : H, ∑ y : H, ((rho (cob F x y - J x y) (U (-x - y)) (U y)) : ℝ) ≤
      4 * t1 * (∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ))) :
    let Sdef : ℝ := ∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)
    let eps2 : ℝ := 16 * t1 + 6 * t2 * CU
    ∃ (V0 : Submodule (ZMod p) (Vec (ZMod p) m)) (J1 : H → Mat (ZMod p) m),
      (Module.finrank (ZMod p) ↥V0 : ℝ) ≤ CU * Sdef / (t2 * (Fintype.card H : ℝ) ^ 2) ∧
      (∀ x, J1 (-x) = -J1 x) ∧ (∀ x, (J1 x)ᵀ = J1 x) ∧
      (∀ x, LinearMap.range (J1 x).mulVecLin ≤ U x) ∧
      (∑ x : H, ∑ y : H, ((rho (cob F x y - J1 x) (U (-x - y) ⊔ V0) (U y ⊔ V0)) : ℝ)) ≤
        4 * eps2 * Sdef := by
  classical
  intro Sdef eps2
  have hHpos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have : Nonempty H := Fintype.card_pos_iff.mp Fintype.card_pos
  have hcob_sym : ∀ x y : H, (cob F x y)ᵀ = cob F x y := fun x y => by simp [cob, hsym]
  let A_yt : H → H → Submodule (ZMod p) (Vec (ZMod p) m) := fun y t => U y ⊔ U t ⊔ U (t - y)
  let B_xyt : H → H → H → Submodule (ZMod p) (Vec (ZMod p) m) := fun x y t =>
    U (x + y) ⊔ U (x + t) ⊔ U (t - y)
  have hJJ_bound : ∀ x y t : H,
      rho (J x y - J x t) (U x ⊓ B_xyt x y t) (U x ⊓ A_yt y t) ≤
        rho (cob F y (-t)) (U (-y - (-t))) (U y ⊔ U (-t)) +
        rho (cob F (x + y) (-(x + t))) (U (-(x + y) - (-(x + t)))) (U (x + y) ⊔ U (-(x + t))) +
        rho (cob F x y - J x y) (U (-x - y)) (U y) +
        rho (cob F x t - J x t) (U (-x - t)) (U t) := by
    intro x y t
    have hcol : LinearMap.range (J x y - J x t).mulVecLin ≤ U x := by
      rintro _ ⟨v, rfl⟩
      rw [mulVecLin_sub_apply]
      exact Submodule.sub_mem _ (hJ_col x y ⟨v, rfl⟩) (hJ_col x t ⟨v, rfl⟩)
    have hrow : LinearMap.range (J x y - J x t)ᵀ.mulVecLin ≤ U x := by
      rintro _ ⟨v, rfl⟩
      rw [Matrix.transpose_sub, mulVecLin_sub_apply]
      exact Submodule.sub_mem _ (hJ_row x y ⟨v, rfl⟩) (hJ_row x t ⟨v, rfl⟩)
    refine le_trans (rho_inf_of_col_row_le hcol hrow) ?_
    have hid : J x y - J x t =
        cob F y (t - y) - cob F (x + y) (t - y) - (cob F x y - J x y) + (cob F x t - J x t) := by
      have hc := cob_cocycle F x y t
      calc J x y - J x t
          = (cob F x y + cob F (x + y) (t - y) - cob F x t - cob F y (t - y)) +
            (cob F y (t - y) - cob F (x + y) (t - y) - (cob F x y - J x y) + (cob F x t - J x t)) := by
              abel
        _ = 0 + _ := by rw [hc]; abel
        _ = _ := zero_add _
    rw [hid]
    have ht1' : rho (cob F y (t - y)) (B_xyt x y t) (A_yt y t) ≤
        rho (cob F y (-t)) (U (-y - (-t))) (U y ⊔ U (-t)) := by
      have hcob1 : cob F y (t - y) = cob F y (-t) := by
        have : -y - (-t) = t - y := by abel
        rw [← this, cob_odd_rot hodd]
      rw [hcob1]
      refine le_trans (rho_anti_left _ ?_) (rho_anti_right _ ?_)
      · have : -y - (-t) = t - y := by abel
        rw [this]; exact le_sup_right
      · rw [hU_neg t]; exact le_sup_left
    have ht2' : rho (cob F (x + y) (t - y)) (B_xyt x y t) (A_yt y t) ≤
        rho (cob F (x + y) (-(x + t))) (U (-(x + y) - (-(x + t)))) (U (x + y) ⊔ U (-(x + t))) := by
      have hcob2 : cob F (x + y) (t - y) = cob F (x + y) (-(x + t)) := by
        have : -(x + y) - (-(x + t)) = t - y := by abel
        rw [← this, cob_odd_rot hodd]
      rw [hcob2, ← rho_transpose (cob F (x + y) (-(x + t))) (B_xyt x y t) (A_yt y t), hcob_sym]
      refine le_trans (rho_anti_left _ ?_) (rho_anti_right _ ?_)
      · have : -(x + y) - (-(x + t)) = t - y := by abel
        rw [this]; exact le_sup_right
      · rw [hU_neg (x + t)]; exact le_sup_left
    have ht3' : rho (cob F x y - J x y) (B_xyt x y t) (A_yt y t) ≤
        rho (cob F x y - J x y) (U (-x - y)) (U y) := by
      refine le_trans (rho_anti_left _ ?_) (rho_anti_right _ ?_)
      · have : -x - y = -(x + y) := by abel
        rw [this, hU_neg]; exact le_trans le_sup_left le_sup_left
      · exact le_trans le_sup_left le_sup_left
    have ht4' : rho (cob F x t - J x t) (B_xyt x y t) (A_yt y t) ≤
        rho (cob F x t - J x t) (U (-x - t)) (U t) := by
      refine le_trans (rho_anti_left _ ?_) (rho_anti_right _ ?_)
      · have : -x - t = -(x + t) := by abel
        rw [this, hU_neg]; exact le_trans le_sup_right le_sup_left
      · exact le_trans le_sup_right le_sup_left
    have ha1 := rho_add_le (cob F y (t - y) - cob F (x + y) (t - y) - (cob F x y - J x y))
      (cob F x t - J x t) (B_xyt x y t) (A_yt y t)
    have ha2 := rho_sub_le (cob F y (t - y) - cob F (x + y) (t - y))
      (cob F x y - J x y) (B_xyt x y t) (A_yt y t)
    have ha3 := rho_sub_le (cob F y (t - y)) (cob F (x + y) (t - y)) (B_xyt x y t) (A_yt y t)
    omega
  have hJJ_sum : ∑ t : H, ∑ x : H, ∑ y : H,
      ((rho (J x y - J x t) (U x ⊓ B_xyt x y t) (U x ⊓ A_yt y t)) : ℝ) ≤
      12 * t1 * (Fintype.card H : ℝ) * Sdef := by
    have hs1 : ∑ t : H, ∑ x : H, ∑ y : H,
        ((rho (cob F y (-t)) (U (-y - (-t))) (U y ⊔ U (-t))) : ℝ) ≤
        2 * t1 * (Fintype.card H : ℝ) * Sdef := by
      have heq : ∑ t : H, ∑ x : H, ∑ y : H,
          ((rho (cob F y (-t)) (U (-y - (-t))) (U y ⊔ U (-t))) : ℝ) =
          (Fintype.card H : ℝ) * ∑ y : H, ∑ s : H,
            ((rho (cob F y s) (U (-y - s)) (U y ⊔ U s)) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ =>
          sum_bijective_eq (Equiv.neg H) (fun s => ((rho (cob F y s) (U (-y - s)) (U y ⊔ U s)) : ℝ))
      rw [heq]
      nlinarith [hrho_base_sum]
    have hs2 : ∑ t : H, ∑ x : H, ∑ y : H,
        ((rho (cob F (x + y) (-(x + t))) (U (-(x + y) - (-(x + t))))
          (U (x + y) ⊔ U (-(x + t)))) : ℝ) ≤
        2 * t1 * (Fintype.card H : ℝ) * Sdef := by
      have heq : ∑ t : H, ∑ x : H, ∑ y : H,
          ((rho (cob F (x + y) (-(x + t))) (U (-(x + y) - (-(x + t))))
            (U (x + y) ⊔ U (-(x + t)))) : ℝ) =
          (Fintype.card H : ℝ) * ∑ a : H, ∑ b : H,
            ((rho (cob F a b) (U (-a - b)) (U a ⊔ U b)) : ℝ) := by
        trans ∑ x : H, ∑ y : H, ∑ t : H,
            ((rho (cob F (x + y) (-(x + t))) (U (-(x + y) - (-(x + t))))
              (U (x + y) ⊔ U (-(x + t)))) : ℝ)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · trans ∑ _x : H, ∑ a : H, ∑ b : H,
              ((rho (cob F a b) (U (-a - b)) (U a ⊔ U b)) : ℝ)
          · refine Finset.sum_congr rfl fun x _ => ?_
            trans ∑ y : H, ∑ b : H,
                ((rho (cob F (x + y) b) (U (-(x + y) - b)) (U (x + y) ⊔ U b)) : ℝ)
            · refine Finset.sum_congr rfl fun y _ =>
                sum_bijective_eq
                  { toFun := fun t => -(x + t)
                    invFun := fun b => -b - x
                    left_inv := fun t => by
                      dsimp only
                      rw [neg_neg, sub_eq_add_neg, add_neg_cancel_comm]
                    right_inv := fun b => by
                      dsimp only
                      rw [sub_eq_add_neg, add_neg_cancel_comm_assoc, neg_neg] }
                  (fun b => ((rho (cob F (x + y) b) (U (-(x + y) - b)) (U (x + y) ⊔ U b)) : ℝ))
            · exact sum_bijective_eq (Equiv.addLeft x)
                (fun a => ∑ b : H, ((rho (cob F a b) (U (-a - b)) (U a ⊔ U b)) : ℝ))
          · simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [heq]
      nlinarith [hrho_base_sum]
    have hs3 : ∑ t : H, ∑ x : H, ∑ y : H,
        ((rho (cob F x y - J x y) (U (-x - y)) (U y)) : ℝ) ≤
        4 * t1 * (Fintype.card H : ℝ) * Sdef := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith [hJ_rho_sum]
    have hs4 : ∑ t : H, ∑ x : H, ∑ y : H,
        ((rho (cob F x t - J x t) (U (-x - t)) (U t)) : ℝ) ≤
        4 * t1 * (Fintype.card H : ℝ) * Sdef := by
      have heq : ∑ t : H, ∑ x : H, ∑ _y : H,
          ((rho (cob F x t - J x t) (U (-x - t)) (U t)) : ℝ) =
          (Fintype.card H : ℝ) * ∑ x : H, ∑ t : H,
            ((rho (cob F x t - J x t) (U (-x - t)) (U t)) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
      rw [heq]
      nlinarith [hJ_rho_sum]
    calc ∑ t : H, ∑ x : H, ∑ y : H,
          ((rho (J x y - J x t) (U x ⊓ B_xyt x y t) (U x ⊓ A_yt y t)) : ℝ)
        ≤ ∑ t : H, ∑ x : H, ∑ y : H,
            (((rho (cob F y (-t)) (U (-y - (-t))) (U y ⊔ U (-t))) : ℝ) +
             ((rho (cob F (x + y) (-(x + t))) (U (-(x + y) - (-(x + t))))
               (U (x + y) ⊔ U (-(x + t)))) : ℝ) +
             ((rho (cob F x y - J x y) (U (-x - y)) (U y)) : ℝ) +
             ((rho (cob F x t - J x t) (U (-x - t)) (U t)) : ℝ)) := by
          refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun x _ =>
            Finset.sum_le_sum fun y _ => ?_
          exact_mod_cast hJJ_bound x y t
      _ ≤ 12 * t1 * (Fintype.card H : ℝ) * Sdef := by
          simp only [Finset.sum_add_distrib]
          linarith
  obtain ⟨V0, hV0_dim, hV0_int⟩ := exists_variational_subspace U ht2
  have hV0_dim_bound : (Module.finrank (ZMod p) ↥V0 : ℝ) ≤
      CU * Sdef / (t2 * (Fintype.card H : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : t2 * (Fintype.card H : ℝ) * (Module.finrank (ZMod p) ↥V0 : ℝ) ≤
        CU * Sdef / (Fintype.card H : ℝ) := le_trans hV0_dim hU_sum_dim
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hHpos)
    have h3 : CU * Sdef / (Fintype.card H : ℝ) * (Fintype.card H : ℝ) = CU * Sdef := by
      field_simp
    linarith
  have hA_dim_sum : ∑ t : H, ∑ y : H, (Module.finrank (ZMod p) ↥(A_yt y t) : ℝ) ≤
      3 * CU * Sdef := by
    have hle : ∀ y t : H, (Module.finrank (ZMod p) ↥(A_yt y t) : ℝ) ≤
        (Module.finrank (ZMod p) ↥(U y) : ℝ) + (Module.finrank (ZMod p) ↥(U t) : ℝ) +
        (Module.finrank (ZMod p) ↥(U (t - y)) : ℝ) := fun y t => by
      have h1 := Submodule.finrank_add_le_finrank_add_finrank (U y ⊔ U t) (U (t - y))
      have h2 := Submodule.finrank_add_le_finrank_add_finrank (U y) (U t)
      have hnat : Module.finrank (ZMod p) ↥(A_yt y t) ≤
          Module.finrank (ZMod p) ↥(U y) + Module.finrank (ZMod p) ↥(U t) +
          Module.finrank (ZMod p) ↥(U (t - y)) := by
        dsimp only [A_yt]; omega
      exact_mod_cast hnat
    calc ∑ t : H, ∑ y : H, (Module.finrank (ZMod p) ↥(A_yt y t) : ℝ)
        ≤ ∑ t : H, ∑ y : H, ((Module.finrank (ZMod p) ↥(U y) : ℝ) +
            (Module.finrank (ZMod p) ↥(U t) : ℝ) +
            (Module.finrank (ZMod p) ↥(U (t - y)) : ℝ)) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun y _ => hle y t
      _ = 3 * (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ)) := by
          simp only [Finset.sum_add_distrib]
          have s1 : ∑ _t : H, ∑ y : H, (Module.finrank (ZMod p) ↥(U y) : ℝ) =
              (Fintype.card H : ℝ) * ∑ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have s2 : ∑ t : H, ∑ _y : H, (Module.finrank (ZMod p) ↥(U t) : ℝ) =
              (Fintype.card H : ℝ) * ∑ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          have s3 : ∑ t : H, ∑ y : H, (Module.finrank (ZMod p) ↥(U (t - y)) : ℝ) =
              (Fintype.card H : ℝ) * ∑ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ) := by
            trans ∑ _t : H, ∑ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ)
            · refine Finset.sum_congr rfl fun t _ =>
                sum_bijective_eq (Equiv.subLeft t)
                  (fun g => (Module.finrank (ZMod p) ↥(U g) : ℝ))
            · simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [s1, s2, s3]; ring
      _ ≤ 3 * (Fintype.card H : ℝ) * (CU * Sdef / (Fintype.card H : ℝ)) :=
          mul_le_mul_of_nonneg_left hU_sum_dim (by positivity)
      _ = 3 * CU * Sdef := by field_simp
  have hV0_A_sum : ∑ t : H, ∑ x : H, ∑ y : H, (qdim V0 (U x ⊓ A_yt y t) : ℝ) ≤
      3 * t2 * CU * (Fintype.card H : ℝ) * Sdef := by
    have h1 : ∑ t : H, ∑ x : H, ∑ y : H, (qdim V0 (U x ⊓ A_yt y t) : ℝ) =
        ∑ t : H, ∑ y : H, ∑ x : H, (qdim V0 (A_yt y t ⊓ U x) : ℝ) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [inf_comm]
    rw [h1]
    calc _ ≤ ∑ t : H, ∑ y : H, (t2 * (Fintype.card H : ℝ) *
              (Module.finrank (ZMod p) ↥(A_yt y t) : ℝ)) :=
            Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun y _ => hV0_int (A_yt y t)
      _ = t2 * (Fintype.card H : ℝ) *
            ∑ t : H, ∑ y : H, (Module.finrank (ZMod p) ↥(A_yt y t) : ℝ) := by
            simp_rw [← Finset.mul_sum]
      _ ≤ t2 * (Fintype.card H : ℝ) * (3 * CU * Sdef) :=
            mul_le_mul_of_nonneg_left hA_dim_sum (by positivity)
      _ = 3 * t2 * CU * (Fintype.card H : ℝ) * Sdef := by ring
  have hV0_B_sum : ∑ t : H, ∑ x : H, ∑ y : H, (qdim V0 (U x ⊓ B_xyt x y t) : ℝ) ≤
      3 * t2 * CU * (Fintype.card H : ℝ) * Sdef := by
    have hbij : ∑ t : H, ∑ x : H, ∑ y : H, (qdim V0 (U x ⊓ B_xyt x y t) : ℝ) =
        ∑ v : H, ∑ u : H, ∑ x : H, (qdim V0 (A_yt u v ⊓ U x) : ℝ) := by
      simp_rw [← Fintype.sum_prod_type']
      let e : (H × H × H) ≃ (H × H × H) :=
        { toFun := fun ⟨t, x, y⟩ => ⟨x + t, x + y, x⟩
          invFun := fun ⟨v, u, x⟩ => ⟨v - x, x, u - x⟩
          left_inv := fun ⟨t, x, y⟩ => by ext <;> dsimp <;> abel
          right_inv := fun ⟨v, u, x⟩ => by ext <;> dsimp <;> abel }
      refine Fintype.sum_equiv e _ _ fun ⟨t, x, y⟩ => ?_
      dsimp only [e, Equiv.coe_fn_mk, A_yt, B_xyt]
      have hsub : x + t - (x + y) = t - y := by abel
      rw [hsub, inf_comm]
    rw [hbij]
    calc _ ≤ ∑ v : H, ∑ u : H, (t2 * (Fintype.card H : ℝ) *
              (Module.finrank (ZMod p) ↥(A_yt u v) : ℝ)) :=
            Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => hV0_int (A_yt u v)
      _ = t2 * (Fintype.card H : ℝ) *
            ∑ v : H, ∑ u : H, (Module.finrank (ZMod p) ↥(A_yt u v) : ℝ) := by
            simp_rw [← Finset.mul_sum]
      _ ≤ t2 * (Fintype.card H : ℝ) * (3 * CU * Sdef) :=
            mul_le_mul_of_nonneg_left hA_dim_sum (by positivity)
      _ = 3 * t2 * CU * (Fintype.card H : ℝ) * Sdef := by ring
  have hJJ_V0_sum : ∑ t : H, ∑ x : H, ∑ y : H, ((rho (J x y - J x t) V0 V0) : ℝ) ≤
      (12 * t1 + 6 * t2 * CU) * (Fintype.card H : ℝ) * Sdef := by
    have hpt : ∀ t x y : H, ((rho (J x y - J x t) V0 V0) : ℝ) ≤
        ((rho (J x y - J x t) (U x ⊓ B_xyt x y t) (U x ⊓ A_yt y t)) : ℝ) +
        (qdim V0 (U x ⊓ B_xyt x y t) : ℝ) + (qdim V0 (U x ⊓ A_yt y t) : ℝ) := fun t x y => by
      have h1 := rho_le_add_qdim_left (J x y - J x t) V0 (U x ⊓ B_xyt x y t) V0
      have h2 := rho_le_add_qdim_right (J x y - J x t) (U x ⊓ B_xyt x y t) V0 (U x ⊓ A_yt y t)
      exact_mod_cast (show rho (J x y - J x t) V0 V0 ≤ _ by omega)
    calc ∑ t : H, ∑ x : H, ∑ y : H, ((rho (J x y - J x t) V0 V0) : ℝ)
        ≤ ∑ t : H, ∑ x : H, ∑ y : H,
            (((rho (J x y - J x t) (U x ⊓ B_xyt x y t) (U x ⊓ A_yt y t)) : ℝ) +
             (qdim V0 (U x ⊓ B_xyt x y t) : ℝ) + (qdim V0 (U x ⊓ A_yt y t) : ℝ)) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun x _ =>
            Finset.sum_le_sum fun y _ => hpt t x y
      _ = (∑ t : H, ∑ x : H, ∑ y : H,
            ((rho (J x y - J x t) (U x ⊓ B_xyt x y t) (U x ⊓ A_yt y t)) : ℝ)) +
          (∑ t : H, ∑ x : H, ∑ y : H, (qdim V0 (U x ⊓ B_xyt x y t) : ℝ)) +
          (∑ t : H, ∑ x : H, ∑ y : H, (qdim V0 (U x ⊓ A_yt y t) : ℝ)) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ (12 * t1 + 6 * t2 * CU) * (Fintype.card H : ℝ) * Sdef := by linarith
  obtain ⟨t0, ht0⟩ := exists_le_avg
    (f := fun t : H => ∑ x : H, ∑ y : H, ((rho (J x y - J x t) V0 V0) : ℝ))
    (A := (12 * t1 + 6 * t2 * CU) * Sdef) (by linarith [hJJ_V0_sum])
  let J0 : H → Mat (ZMod p) m := fun x => J x t0
  let X : H → Submodule (ZMod p) (Vec (ZMod p) m) := fun g => U g ⊔ V0
  have hX_neg : ∀ g : H, X (-g) = X g := fun g => by simp [X, hU_neg]
  have hJ0_rho_sum : ∑ x : H, ∑ y : H, ((rho (cob F x y - J0 x) (X (-x - y)) (X y)) : ℝ) ≤
      eps2 * Sdef := by
    have hpt : ∀ x y : H,
        rho (cob F x y - J0 x) (X (-x - y)) (X y) ≤
          rho (cob F x y - J x y) (U (-x - y)) (U y) + rho (J x y - J0 x) V0 V0 := fun x y => by
      have hid : cob F x y - J0 x = (cob F x y - J x y) + (J x y - J0 x) := by abel
      rw [hid]
      have h1 := rho_add_le (cob F x y - J x y) (J x y - J0 x) (X (-x - y)) (X y)
      have h2 := le_trans (rho_anti_left (cob F x y - J x y) (le_sup_left : U (-x - y) ≤ X (-x - y)))
        (rho_anti_right _ (le_sup_left : U y ≤ X y))
      have h3 := le_trans (rho_anti_left (J x y - J0 x) (le_sup_right : V0 ≤ X (-x - y)))
        (rho_anti_right _ (le_sup_right : V0 ≤ X y))
      dsimp only [X] at h1 h2 h3 ⊢
      omega
    calc ∑ x : H, ∑ y : H, ((rho (cob F x y - J0 x) (X (-x - y)) (X y)) : ℝ)
        ≤ ∑ x : H, ∑ y : H, (((rho (cob F x y - J x y) (U (-x - y)) (U y)) : ℝ) +
            ((rho (J x y - J0 x) V0 V0) : ℝ)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by exact_mod_cast hpt x y
      _ = (∑ x : H, ∑ y : H, ((rho (cob F x y - J x y) (U (-x - y)) (U y)) : ℝ)) +
          (∑ x : H, ∑ y : H, ((rho (J x y - J0 x) V0 V0) : ℝ)) := by simp_rw [Finset.sum_add_distrib]
      _ ≤ 4 * t1 * Sdef + (12 * t1 + 6 * t2 * CU) * Sdef := add_le_add hJ_rho_sum ht0
      _ = eps2 * Sdef := by dsimp only [eps2]; ring
  let c4 : ZMod p := (4 : ZMod p)⁻¹
  let J1 : H → Mat (ZMod p) m := fun x => c4 • (J0 x + (J0 x)ᵀ - J0 (-x) - (J0 (-x))ᵀ)
  have hJ1_odd : ∀ x : H, J1 (-x) = -J1 x := fun x => by
    simp only [J1, neg_neg, ← smul_neg]; congr 1; abel
  have hJ1_sym : ∀ x : H, (J1 x)ᵀ = J1 x := fun x => by
    simp only [J1, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_transpose]
    congr 1; abel
  have hJ1_col : ∀ x : H, LinearMap.range (J1 x).mulVecLin ≤ U x := by
    intro x
    rintro _ ⟨v, rfl⟩
    dsimp only [J1]
    rw [mulVecLin_smul_apply, mulVecLin_sub_apply, mulVecLin_sub_apply, mulVecLin_add_apply]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.add_mem _ (hJ_col x t0 ⟨v, rfl⟩) (hJ_row x t0 ⟨v, rfl⟩))
      (by rw [← hU_neg x]; exact hJ_col (-x) t0 ⟨v, rfl⟩))
      (by rw [← hU_neg x]; exact hJ_row (-x) t0 ⟨v, rfl⟩))
  have hJ1_rho_sum : ∑ x : H, ∑ y : H, ((rho (cob F x y - J1 x) (X (-x - y)) (X y)) : ℝ) ≤
      4 * eps2 * Sdef := by
    have h4mul : (4 : ZMod p) * c4 = 1 := mul_inv_cancel₀ (four_ne_zero_zmod hp)
    have hid : ∀ x y : H, cob F x y - J1 x =
        c4 • ((cob F x y - J0 x) + (cob F x y - (J0 x)ᵀ) +
              (cob F x y + J0 (-x)) + (cob F x y + (J0 (-x))ᵀ)) := by
      intro x y
      have h4s : c4 • ((4 : ZMod p) • cob F x y) = cob F x y := by
        rw [smul_smul, mul_comm c4, h4mul, one_smul]
      have h4add : (4 : ZMod p) • cob F x y =
          cob F x y + cob F x y + cob F x y + cob F x y := by
        rw [show (4 : ZMod p) = 1 + 1 + 1 + 1 by ring]
        simp only [add_smul, one_smul]
      calc cob F x y - J1 x
          = c4 • ((4 : ZMod p) • cob F x y) -
              c4 • (J0 x + (J0 x)ᵀ - J0 (-x) - (J0 (-x))ᵀ) := by rw [h4s]
        _ = c4 • ((4 : ZMod p) • cob F x y - (J0 x + (J0 x)ᵀ - J0 (-x) - (J0 (-x))ᵀ)) := by
              rw [← smul_sub]
        _ = _ := by rw [h4add]; congr 1; abel
    have hpt : ∀ x y : H,
        rho (cob F x y - J1 x) (X (-x - y)) (X y) ≤
          rho (cob F x y - J0 x) (X (-x - y)) (X y) +
          rho (cob F x y - (J0 x)ᵀ) (X (-x - y)) (X y) +
          rho (cob F x y + J0 (-x)) (X (-x - y)) (X y) +
          rho (cob F x y + (J0 (-x))ᵀ) (X (-x - y)) (X y) := by
      intro x y
      rw [hid x y]
      refine le_trans (rho_smul_le c4 _ _ _) ?_
      have a1 := rho_add_le ((cob F x y - J0 x) + (cob F x y - (J0 x)ᵀ) + (cob F x y + J0 (-x)))
        (cob F x y + (J0 (-x))ᵀ) (X (-x - y)) (X y)
      have a2 := rho_add_le ((cob F x y - J0 x) + (cob F x y - (J0 x)ᵀ))
        (cob F x y + J0 (-x)) (X (-x - y)) (X y)
      have a3 := rho_add_le (cob F x y - J0 x) (cob F x y - (J0 x)ᵀ) (X (-x - y)) (X y)
      omega
    have ht_sum : ∑ x : H, ∑ y : H, ((rho (cob F x y - (J0 x)ᵀ) (X (-x - y)) (X y)) : ℝ) =
        ∑ x : H, ∑ y : H, ((rho (cob F x y - J0 x) (X (-x - y)) (X y)) : ℝ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Eq.trans ?_ (sum_bijective_eq
        { toFun := fun y => -x - y
          invFun := fun y => -x - y
          left_inv := fun y => neg_sub_inv x y
          right_inv := fun y => neg_sub_inv x y }
        (fun y => ((rho (cob F x y - J0 x) (X (-x - y)) (X y)) : ℝ)))
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [Equiv.coe_fn_mk]
      rw [neg_sub_inv x y, cob_odd_rot hodd, ← rho_transpose (cob F x y - J0 x),
        Matrix.transpose_sub, hcob_sym]
    have hn_sum : ∑ x : H, ∑ y : H, ((rho (cob F x y + J0 (-x)) (X (-x - y)) (X y)) : ℝ) =
        ∑ x : H, ∑ y : H, ((rho (cob F x y - J0 x) (X (-x - y)) (X y)) : ℝ) := by
      refine Eq.trans ?_ (sum_bijective_eq (Equiv.neg H)
        (fun x => ∑ y : H, ((rho (cob F x y - J0 x) (X (-x - y)) (X y)) : ℝ)))
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Eq.trans ?_ (sum_bijective_eq (Equiv.neg H)
        (fun y => ((rho (cob F (-x) y - J0 (-x)) (X (-(-x) - y)) (X y)) : ℝ)))
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : -(-x) - -y = -(-x - y) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg]
      simp only [Equiv.neg_apply, h1, hX_neg, cob_odd_neg hodd]
      rw [← rho_neg]
      congr 2; abel
    have hnt_sum : ∑ x : H, ∑ y : H, ((rho (cob F x y + (J0 (-x))ᵀ) (X (-x - y)) (X y)) : ℝ) =
        ∑ x : H, ∑ y : H, ((rho (cob F x y - (J0 x)ᵀ) (X (-x - y)) (X y)) : ℝ) := by
      refine Eq.trans ?_ (sum_bijective_eq (Equiv.neg H)
        (fun x => ∑ y : H, ((rho (cob F x y - (J0 x)ᵀ) (X (-x - y)) (X y)) : ℝ)))
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Eq.trans ?_ (sum_bijective_eq (Equiv.neg H)
        (fun y => ((rho (cob F (-x) y - (J0 (-x))ᵀ) (X (-(-x) - y)) (X y)) : ℝ)))
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : -(-x) - -y = -(-x - y) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg]
      simp only [Equiv.neg_apply, h1, hX_neg, cob_odd_neg hodd]
      rw [← rho_neg]
      congr 2; abel
    calc ∑ x : H, ∑ y : H, ((rho (cob F x y - J1 x) (X (-x - y)) (X y)) : ℝ)
        ≤ ∑ x : H, ∑ y : H,
            (((rho (cob F x y - J0 x) (X (-x - y)) (X y)) : ℝ) +
             ((rho (cob F x y - (J0 x)ᵀ) (X (-x - y)) (X y)) : ℝ) +
             ((rho (cob F x y + J0 (-x)) (X (-x - y)) (X y)) : ℝ) +
             ((rho (cob F x y + (J0 (-x))ᵀ) (X (-x - y)) (X y)) : ℝ)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by exact_mod_cast hpt x y
      _ ≤ 4 * eps2 * Sdef := by
          simp only [Finset.sum_add_distrib, hnt_sum, ht_sum, hn_sum]
          linarith
  exact ⟨V0, J1, hV0_dim_bound, hJ1_odd, hJ1_sym, hJ1_col, hJ1_rho_sum⟩

private lemma contraction_step3 {H : Type*} [AddCommGroup H] [Fintype H]
    {m : ℕ} (F : H → Mat (ZMod p) m)
    (hodd : ∀ x, F (-x) = -F x) (hsym : ∀ x, (F x)ᵀ = F x)
    (U : H → Submodule (ZMod p) (Vec (ZMod p) m))
    (V0 : Submodule (ZMod p) (Vec (ZMod p) m)) (J1 : H → Mat (ZMod p) m)
    {CU t2 t3 eps2 : ℝ} (ht2 : 0 < t2) (ht3 : 0 < t3)
    (hU_sum_dim : ∑ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ) ≤
      CU * (∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)) / (Fintype.card H : ℝ))
    (hV0_dim_bound : (Module.finrank (ZMod p) ↥V0 : ℝ) ≤
      CU * (∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)) / (t2 * (Fintype.card H : ℝ) ^ 2))
    (hJ1_odd : ∀ x, J1 (-x) = -J1 x) (hJ1_sym : ∀ x, (J1 x)ᵀ = J1 x)
    (hJ1_col : ∀ x, LinearMap.range (J1 x).mulVecLin ≤ U x)
    (hJ1_rho_sum : ∑ x : H, ∑ y : H, ((rho (cob F x y - J1 x) (U (-x - y) ⊔ V0) (U y ⊔ V0)) : ℝ) ≤
      4 * eps2 * (∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ))) :
    let Sdef : ℝ := ∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)
    let CX : ℝ := CU * (1 + 1 / t2)
    ∃ F' : H → Mat (ZMod p) m,
      (∀ x, F' (-x) = -F' x) ∧ (∀ x, (F' x)ᵀ = F' x) ∧
      (Fintype.card H : ℝ) * (∑ x : H, ((F x - F' x).rank : ℝ)) ≤
        (CU + 2 * CX / t3) * Sdef ∧
      (∑ x : H, ∑ y : H, ((cob F' x y).rank : ℝ)) ≤
        (16 * eps2 + 3 * t3 * CX) * Sdef := by
  classical
  intro Sdef CX
  have hHpos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have : Nonempty H := Fintype.card_pos_iff.mp Fintype.card_pos
  let X : H → Submodule (ZMod p) (Vec (ZMod p) m) := fun g => U g ⊔ V0
  let F1 : H → Mat (ZMod p) m := fun x => F x - J1 x
  have hF1_odd : ∀ x : H, F1 (-x) = -F1 x := fun x => by
    simp only [F1, hodd, hJ1_odd]; abel
  have hF1_sym : ∀ x : H, (F1 x)ᵀ = F1 x := fun x => by
    simp only [F1, Matrix.transpose_sub, hsym, hJ1_sym]
  have hF1_cob_sym : ∀ x y : H, (cob F1 x y)ᵀ = cob F1 x y := fun x y => by
    simp [cob, hF1_sym]
  have hJ1_row : ∀ x : H, LinearMap.range (J1 x)ᵀ.mulVecLin ≤ U x := fun x => by
    rw [hJ1_sym]; exact hJ1_col x
  have hF1_rho_le : ∀ x y : H,
      rho (cob F1 x y) (X (-x - y)) (X y) ≤ rho (cob F x y - J1 x) (X (-x - y)) (X y) := by
    intro x y
    have hid : cob F1 x y = (cob F x y - J1 x) - J1 y - J1 (-x - y) := by
      have h1 : cob F1 x y = F1 x + F1 y + F1 (-x - y) := cob_odd_sym_perm1 hF1_odd x y
      have h2 : cob F x y = F x + F y + F (-x - y) := cob_odd_sym_perm1 hodd x y
      rw [h1, h2]; dsimp only [F1]; abel
    rw [hid]
    have hz1 : rho (J1 y) (X (-x - y)) (X y) = 0 :=
      rho_eq_zero_of_row_le (le_trans (hJ1_row y) le_sup_left)
    have hz2 : rho (J1 (-x - y)) (X (-x - y)) (X y) = 0 :=
      rho_eq_zero_of_col_le (le_trans (hJ1_col (-x - y)) le_sup_left)
    have ha1 := rho_sub_le ((cob F x y - J1 x) - J1 y) (J1 (-x - y)) (X (-x - y)) (X y)
    have ha2 := rho_sub_le (cob F x y - J1 x) (J1 y) (X (-x - y)) (X y)
    omega
  have hF1_rho_sum : ∑ x : H, ∑ y : H, ((rho (cob F1 x y) (X (-x - y)) (X y)) : ℝ) ≤
      4 * eps2 * Sdef :=
    le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      by exact_mod_cast hF1_rho_le x y) hJ1_rho_sum
  have hX_sum_dim : ∑ g : H, (Module.finrank (ZMod p) ↥(X g) : ℝ) ≤
      CX * Sdef / (Fintype.card H : ℝ) := by
    have hle : ∀ g : H, (Module.finrank (ZMod p) ↥(X g) : ℝ) ≤
        (Module.finrank (ZMod p) ↥(U g) : ℝ) + (Module.finrank (ZMod p) ↥V0 : ℝ) := fun g => by
      exact_mod_cast Submodule.finrank_add_le_finrank_add_finrank (U g) V0
    calc ∑ g : H, (Module.finrank (ZMod p) ↥(X g) : ℝ)
        ≤ ∑ g : H, ((Module.finrank (ZMod p) ↥(U g) : ℝ) + (Module.finrank (ZMod p) ↥V0 : ℝ)) :=
          Finset.sum_le_sum fun g _ => hle g
      _ = (∑ g : H, (Module.finrank (ZMod p) ↥(U g) : ℝ)) +
          (Fintype.card H : ℝ) * (Module.finrank (ZMod p) ↥V0 : ℝ) := by
          simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ CU * Sdef / (Fintype.card H : ℝ) +
          (Fintype.card H : ℝ) * (CU * Sdef / (t2 * (Fintype.card H : ℝ) ^ 2)) := by
          exact add_le_add hU_sum_dim (mul_le_mul_of_nonneg_left hV0_dim_bound (le_of_lt hHpos))
      _ = CX * Sdef / (Fintype.card H : ℝ) := by
          dsimp only [CX]; field_simp
  obtain ⟨V1, hV1_dim, hV1_int⟩ := exists_variational_subspace X ht3
  have hV1_dim_bound : (Module.finrank (ZMod p) ↥V1 : ℝ) ≤
      CX * Sdef / (t3 * (Fintype.card H : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : t3 * (Fintype.card H : ℝ) * (Module.finrank (ZMod p) ↥V1 : ℝ) ≤
        CX * Sdef / (Fintype.card H : ℝ) := le_trans hV1_dim hX_sum_dim
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hHpos)
    have h3 : CX * Sdef / (Fintype.card H : ℝ) * (Fintype.card H : ℝ) = CX * Sdef := by
      field_simp
    linarith
  have hV1_pair_sum : ∑ x : H, ∑ y : H, (qdim V1 (X x ⊓ X y) : ℝ) ≤ t3 * CX * Sdef := by
    calc ∑ x : H, ∑ y : H, (qdim V1 (X x ⊓ X y) : ℝ)
        ≤ ∑ x : H, (t3 * (Fintype.card H : ℝ) * (Module.finrank (ZMod p) ↥(X x) : ℝ)) :=
          Finset.sum_le_sum fun x _ => hV1_int (X x)
      _ = t3 * (Fintype.card H : ℝ) * ∑ x : H, (Module.finrank (ZMod p) ↥(X x) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ t3 * (Fintype.card H : ℝ) * (CX * Sdef / (Fintype.card H : ℝ)) :=
          mul_le_mul_of_nonneg_left hX_sum_dim (by positivity)
      _ = t3 * CX * Sdef := by field_simp
  obtain ⟨P1, _, hP1_ran, hP1_ker1, hP1_rt1⟩ := exists_proj V1
  let F' : H → Mat (ZMod p) m := fun x => (1 - P1) * F1 x * (1 - P1ᵀ)
  have hF'_odd : ∀ x : H, F' (-x) = -F' x := fun x => by
    simp only [F', hF1_odd, Matrix.mul_neg, Matrix.neg_mul]
  have hF'_sym : ∀ x : H, (F' x)ᵀ = F' x := fun x => by
    simp only [F', Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose, hF1_sym, Matrix.mul_assoc]
  have hF'_cob : ∀ x y : H, cob F' x y = (1 - P1) * cob F1 x y * (1 - P1ᵀ) := fun x y => by
    simp only [cob, F']; noncomm_ring
  have hdist : (Fintype.card H : ℝ) * (∑ x : H, ((F x - F' x).rank : ℝ)) ≤
      (CU + 2 * CX / t3) * Sdef := by
    have hpt : ∀ x : H, (F x - F' x).rank ≤
        Module.finrank (ZMod p) ↥(U x) + 2 * Module.finrank (ZMod p) ↥V1 := by
      intro x
      have hid : F x - F' x = J1 x + P1 * F1 x + (1 - P1) * F1 x * P1ᵀ := by
        dsimp only [F', F1]; noncomm_ring
      rw [hid]
      have r1 : (J1 x).rank ≤ Module.finrank (ZMod p) ↥(U x) := Submodule.finrank_mono (hJ1_col x)
      have r2 : (P1 * F1 x).rank ≤ Module.finrank (ZMod p) ↥V1 := by
        refine le_trans (Matrix.rank_mul_le_left _ _) ?_
        unfold Matrix.rank; rw [hP1_ran]
      have r3 : ((1 - P1) * F1 x * P1ᵀ).rank ≤ Module.finrank (ZMod p) ↥V1 := by
        refine le_trans (Matrix.rank_mul_le_right _ _) ?_
        rw [Matrix.rank_transpose]
        unfold Matrix.rank; rw [hP1_ran]
      have ha1 := rank_add_le (J1 x + P1 * F1 x) ((1 - P1) * F1 x * P1ᵀ)
      have ha2 := rank_add_le (J1 x) (P1 * F1 x)
      omega
    calc (Fintype.card H : ℝ) * (∑ x : H, ((F x - F' x).rank : ℝ))
        ≤ (Fintype.card H : ℝ) * ∑ x : H,
            ((Module.finrank (ZMod p) ↥(U x) : ℝ) + 2 * (Module.finrank (ZMod p) ↥V1 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (le_of_lt hHpos)
          exact_mod_cast hpt x
      _ = (Fintype.card H : ℝ) * (∑ x : H, (Module.finrank (ZMod p) ↥(U x) : ℝ)) +
          2 * (Fintype.card H : ℝ) ^ 2 * (Module.finrank (ZMod p) ↥V1 : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (Fintype.card H : ℝ) * (CU * Sdef / (Fintype.card H : ℝ)) +
          2 * (Fintype.card H : ℝ) ^ 2 * (CX * Sdef / (t3 * (Fintype.card H : ℝ) ^ 2)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hU_sum_dim (le_of_lt hHpos))
            (mul_le_mul_of_nonneg_left hV1_dim_bound (by positivity))
      _ = (CU + 2 * CX / t3) * Sdef := by field_simp
  have hcontract : ∑ x : H, ∑ y : H, ((cob F' x y).rank : ℝ) ≤
      (16 * eps2 + 3 * t3 * CX) * Sdef := by
    have hpt : ∀ x y : H, (cob F' x y).rank ≤
        rho (cob F1 x y) (X x) (X y) + rho (cob F1 x y) (X (-x - y)) (X y) +
        rho (cob F1 x y) (X x) (X (-x - y)) + rho (cob F1 x y) (X y) (X (-x - y)) +
        qdim V1 (X x ⊓ X (-x - y)) + qdim V1 (X x ⊓ X y) + qdim V1 (X y ⊓ X (-x - y)) := by
      intro x y
      rw [hF'_cob, ← rho_eq_rank_proj (cob F1 x y) P1 P1 V1 V1 hP1_ker1 hP1_rt1]
      exact rho_four_way (cob F1 x y) V1 (X x) (X y) (X (-x - y))
    have hrot1 : ∑ x : H, ∑ y : H, ((rho (cob F1 x y) (X x) (X y)) : ℝ) =
        ∑ x : H, ∑ y : H, ((rho (cob F1 x y) (X (-x - y)) (X y)) : ℝ) := by
      rw [Finset.sum_comm]
      trans ∑ y : H, ∑ x : H, ((rho (cob F1 x y) (X (-x - y)) (X y)) : ℝ)
      · refine Finset.sum_congr rfl fun y _ => ?_
        refine Eq.trans ?_ (sum_bijective_eq
          { toFun := fun x => -x - y
            invFun := fun x => -x - y
            left_inv := fun x => neg_sub_cancel_r x y
            right_inv := fun x => neg_sub_cancel_r x y }
          (fun x => ((rho (cob F1 x y) (X (-x - y)) (X y)) : ℝ)))
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [Equiv.coe_fn_mk]
        have h2 : cob F1 (-x - y) y = cob F1 x y := by
          rw [cob_odd_comm, cob_odd_comm x y]
          have : -y - x = -x - y := by abel
          rw [← this]; exact cob_odd_rot hF1_odd y x
        rw [neg_sub_cancel_r x y, h2]
      · rw [Finset.sum_comm]
    have hrot2 : ∑ x : H, ∑ y : H, ((rho (cob F1 x y) (X x) (X (-x - y))) : ℝ) =
        ∑ x : H, ∑ y : H, ((rho (cob F1 x y) (X (-x - y)) (X y)) : ℝ) := by
      rw [← hrot1]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Eq.trans ?_ (sum_bijective_eq
        { toFun := fun y => -x - y
          invFun := fun y => -x - y
          left_inv := fun y => neg_sub_inv x y
          right_inv := fun y => neg_sub_inv x y }
        (fun y => ((rho (cob F1 x y) (X x) (X y)) : ℝ)))
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [Equiv.coe_fn_mk]
      rw [cob_odd_rot hF1_odd]
    have hrot3 : ∑ x : H, ∑ y : H, ((rho (cob F1 x y) (X y) (X (-x - y))) : ℝ) =
        ∑ x : H, ∑ y : H, ((rho (cob F1 x y) (X (-x - y)) (X y)) : ℝ) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← rho_transpose, hF1_cob_sym]
    have hq1 : ∑ x : H, ∑ y : H, (qdim V1 (X x ⊓ X (-x - y)) : ℝ) =
        ∑ x : H, ∑ y : H, (qdim V1 (X x ⊓ X y) : ℝ) := by
      refine Finset.sum_congr rfl fun x _ =>
        sum_bijective_eq
          { toFun := fun y => -x - y
            invFun := fun y => -x - y
            left_inv := fun y => neg_sub_inv x y
            right_inv := fun y => neg_sub_inv x y }
          (fun y => (qdim V1 (X x ⊓ X y) : ℝ))
    have hq2 : ∑ x : H, ∑ y : H, (qdim V1 (X y ⊓ X (-x - y)) : ℝ) =
        ∑ x : H, ∑ y : H, (qdim V1 (X x ⊓ X y) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ =>
        sum_bijective_eq
          { toFun := fun x => -x - y
            invFun := fun x => -x - y
            left_inv := fun x => neg_sub_cancel_r x y
            right_inv := fun x => neg_sub_cancel_r x y }
          (fun z => (qdim V1 (X y ⊓ X z) : ℝ))
    calc ∑ x : H, ∑ y : H, ((cob F' x y).rank : ℝ)
        ≤ ∑ x : H, ∑ y : H,
            (((rho (cob F1 x y) (X x) (X y)) : ℝ) +
             ((rho (cob F1 x y) (X (-x - y)) (X y)) : ℝ) +
             ((rho (cob F1 x y) (X x) (X (-x - y))) : ℝ) +
             ((rho (cob F1 x y) (X y) (X (-x - y))) : ℝ) +
             (qdim V1 (X x ⊓ X (-x - y)) : ℝ) +
             (qdim V1 (X x ⊓ X y) : ℝ) +
             (qdim V1 (X y ⊓ X (-x - y)) : ℝ)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by exact_mod_cast hpt x y
      _ ≤ (16 * eps2 + 3 * t3 * CX) * Sdef := by
          simp only [Finset.sum_add_distrib, hrot1, hrot2, hrot3, hq1, hq2]
          linarith [hF1_rho_sum, hV1_pair_sum]
  exact ⟨F', hF'_odd, hF'_sym, hdist, hcontract⟩

private def CstepConst : ℝ :=
  let t1 : ℝ := 1 / 1536
  let CU : ℝ := 8 + 2 / t1
  let t2 : ℝ := 1 / (6 * 96 * CU)
  let CX : ℝ := CU * (1 + 1 / t2)
  let t3 : ℝ := 1 / (18 * CX)
  CU + 2 * CX / t3

private lemma CstepConst_pos : 0 < CstepConst := by
  unfold CstepConst; norm_num

private lemma odd_sym_contraction_step (hp : 5 ≤ p) {H : Type*} [AddCommGroup H] [Fintype H]
    {m : ℕ} (F : H → Mat (ZMod p) m)
    (hodd : ∀ x, F (-x) = -F x) (hsym : ∀ x, (F x)ᵀ = F x)
    (hpos : 0 < ∑ x : H, ∑ y : H, (cob F x y).rank) :
    ∃ F' : H → Mat (ZMod p) m,
      (∀ x, F' (-x) = -F' x) ∧ (∀ x, (F' x)ᵀ = F' x) ∧
      (Fintype.card H : ℝ) * (∑ x : H, ((F x - F' x).rank : ℝ)) ≤
        CstepConst * (∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)) ∧
      2 * (∑ x : H, ∑ y : H, ((cob F' x y).rank : ℝ)) ≤
        ∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ) := by
  let t1 : ℝ := 1 / 1536
  let CU : ℝ := 8 + 2 / t1
  let t2 : ℝ := 1 / (6 * 96 * CU)
  let CX : ℝ := CU * (1 + 1 / t2)
  let t3 : ℝ := 1 / (18 * CX)
  let eps2 : ℝ := 16 * t1 + 6 * t2 * CU
  have ht1 : (0 : ℝ) < t1 := by positivity
  have ht2 : (0 : ℝ) < t2 := by positivity
  have ht3 : (0 : ℝ) < t3 := by positivity
  obtain ⟨U, J, hU_neg, hU_sum, hrho_base, hJ_col, hJ_row, hJ_rho⟩ :=
    contraction_step1 F hodd hsym hpos ht1
  obtain ⟨V0, J1, hV0_dim, hJ1_odd, hJ1_sym, hJ1_col, hJ1_rho⟩ :=
    contraction_step2 hp F hodd hsym U J ht2 hU_neg hU_sum hrho_base hJ_col hJ_row hJ_rho
  obtain ⟨F', hF'_odd, hF'_sym, hdist, hcontract⟩ :=
    contraction_step3 F hodd hsym U V0 J1 ht2 ht3 hU_sum hV0_dim hJ1_odd hJ1_sym hJ1_col hJ1_rho
  have hconst : 16 * eps2 + 3 * t3 * CX = 1 / 2 := by
    dsimp only [eps2, t3, CX, t2, CU, t1]; norm_num
  have hCeq : CU + 2 * CX / t3 = CstepConst := rfl
  refine ⟨F', hF'_odd, hF'_sym, by rw [← hCeq]; exact hdist, ?_⟩
  rw [hconst] at hcontract
  linarith

private lemma odd_sym_stability (hp : 5 ≤ p) {H : Type*} [AddCommGroup H] [Fintype H]
    {m : ℕ} :
    ∀ N : ℕ, ∀ F : H → Mat (ZMod p) m,
      (∀ x, F (-x) = -F x) → (∀ x, (F x)ᵀ = F x) →
      (∑ x : H, ∑ y : H, (cob F x y).rank) ≤ N →
      ∃ L : H →+ Mat (ZMod p) m,
        (Fintype.card H : ℝ) * (∑ x : H, ((F x - L x).rank : ℝ)) ≤
          (2 * CstepConst) * (∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro F hodd hsym hN
    by_cases hzero : ∑ x : H, ∑ y : H, (cob F x y).rank = 0
    · have hadd : ∀ x y : H, F (x + y) = F x + F y := by
        intro x y
        have h1 : ∑ y' : H, (cob F x y').rank = 0 :=
          (Finset.sum_eq_zero_iff.mp hzero) x (Finset.mem_univ x)
        have h2 : (cob F x y).rank = 0 :=
          (Finset.sum_eq_zero_iff.mp h1) y (Finset.mem_univ y)
        have h3 : cob F x y = 0 := (rank_eq_zero_iff _).mp h2
        unfold cob at h3
        exact (sub_eq_zero.mp h3).symm
      have h0 : F 0 = 0 := by
        have := hadd 0 0; simp at this; exact this
      let L : H →+ Mat (ZMod p) m :=
        { toFun := F, map_zero' := h0, map_add' := hadd }
      refine ⟨L, ?_⟩
      have hL : ∀ x, ((F x - L x).rank : ℝ) = 0 := fun x => by
        simp [L]
      simp only [hL, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (by linarith [CstepConst_pos])
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    · have hpos : 0 < ∑ x : H, ∑ y : H, (cob F x y).rank := Nat.pos_of_ne_zero hzero
      obtain ⟨F', hodd', hsym', hdist, hcontract⟩ := odd_sym_contraction_step hp F hodd hsym hpos
      have hlt : ∑ x : H, ∑ y : H, (cob F' x y).rank < N := by
        have hnatR : ((2 * ∑ x : H, ∑ y : H, (cob F' x y).rank : ℕ) : ℝ) ≤
            ((∑ x : H, ∑ y : H, (cob F x y).rank : ℕ) : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using hcontract
        have hnat : 2 * (∑ x : H, ∑ y : H, (cob F' x y).rank) ≤
            ∑ x : H, ∑ y : H, (cob F x y).rank := Nat.cast_le.mp hnatR
        omega
      obtain ⟨L, hL⟩ := ih (∑ x : H, ∑ y : H, (cob F' x y).rank) hlt F' hodd' hsym' le_rfl
      refine ⟨L, ?_⟩
      have htri : (Fintype.card H : ℝ) * (∑ x : H, ((F x - L x).rank : ℝ)) ≤
          (Fintype.card H : ℝ) * (∑ x : H, ((F x - F' x).rank : ℝ)) +
          (Fintype.card H : ℝ) * (∑ x : H, ((F' x - L x).rank : ℝ)) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
        have hid : F x - L x = (F x - F' x) + (F' x - L x) := by abel
        rw [hid]
        exact_mod_cast rank_add_le (F x - F' x) (F' x - L x)
      change (Fintype.card H : ℝ) * (∑ x : H, ((F x - F' x).rank : ℝ)) ≤
          CstepConst * (∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)) at hdist
      have hCpos : 0 ≤ CstepConst := le_of_lt CstepConst_pos
      nlinarith

/-! Rectangular-to-symmetric embedding and general `U4Rank` -/

private def embedSym {i j : ℕ} (A : Matrix (Fin i) (Fin j) (ZMod p)) :
    Mat (ZMod p) (i + j) :=
  Matrix.of fun r c =>
    if hr : r.val < i then
      if hc : c.val < i then 0 else A ⟨r.val, hr⟩ ⟨c.val - i, by omega⟩
    else
      if hc : c.val < i then A ⟨c.val, hc⟩ ⟨r.val - i, by omega⟩ else 0

private def extractRect {i j : ℕ} (B : Mat (ZMod p) (i + j)) :
    Matrix (Fin i) (Fin j) (ZMod p) :=
  Matrix.of fun r c => B ⟨r.val, by omega⟩ ⟨i + c.val, by omega⟩

private lemma embedSym_transpose {i j : ℕ} (A : Matrix (Fin i) (Fin j) (ZMod p)) :
    (embedSym A)ᵀ = embedSym A := by
  ext r c
  simp only [Matrix.transpose_apply, embedSym, Matrix.of_apply]
  split_ifs <;> rfl

private lemma embedSym_add {i j : ℕ} (A B : Matrix (Fin i) (Fin j) (ZMod p)) :
    embedSym (A + B) = embedSym A + embedSym B := by
  ext r c
  simp only [embedSym, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

private lemma embedSym_sub {i j : ℕ} (A B : Matrix (Fin i) (Fin j) (ZMod p)) :
    embedSym (A - B) = embedSym A - embedSym B := by
  ext r c
  simp only [embedSym, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

private lemma extractRect_embedSym {i j : ℕ} (A : Matrix (Fin i) (Fin j) (ZMod p)) :
    extractRect (embedSym A) = A := by
  ext r c
  simp [extractRect, embedSym]

private lemma extractRect_add {i j : ℕ} (A B : Mat (ZMod p) (i + j)) :
    extractRect (A + B) = extractRect A + extractRect B := by
  ext r c; simp [extractRect]

private lemma extractRect_sub {i j : ℕ} (A B : Mat (ZMod p) (i + j)) :
    extractRect (A - B) = extractRect A - extractRect B := by
  ext r c; simp [extractRect]

private lemma extractRect_zero {i j : ℕ} :
    extractRect (0 : Mat (ZMod p) (i + j)) = 0 := by
  ext r c; simp [extractRect]

private lemma rank_extractRect_le {i j : ℕ} (B : Mat (ZMod p) (i + j)) :
    (extractRect B).rank ≤ B.rank := by
  have heq : extractRect B =
      B.submatrix (fun r : Fin i => ⟨r.val, by omega⟩)
        (fun c : Fin j => ⟨i + c.val, by omega⟩) := by
    ext r c; simp [extractRect]
  rw [heq]
  exact Matrix.rank_submatrix_le B _ _

private lemma rank_embedSym_le {i j : ℕ} (A : Matrix (Fin i) (Fin j) (ZMod p)) :
    (embedSym A).rank ≤ 2 * A.rank := by
  let B1 : Mat (ZMod p) (i + j) :=
    Matrix.of fun r c =>
      if hr : r.val < i then
        if hc : c.val < i then 0 else A ⟨r.val, hr⟩ ⟨c.val - i, by omega⟩
      else 0
  let B2 : Mat (ZMod p) (i + j) :=
    Matrix.of fun r c =>
      if hr : r.val < i then 0
      else if hc : c.val < i then A ⟨c.val, hc⟩ ⟨r.val - i, by omega⟩ else 0
  have hsum : embedSym A = B1 + B2 := by
    ext r c; simp only [embedSym, B1, B2, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  have hB2 : B2 = B1ᵀ := by
    ext r c; simp only [B1, B2, Matrix.transpose_apply, Matrix.of_apply]
    split_ifs <;> rfl
  have hB1_le : B1.rank ≤ A.rank := by
    let emb : (Fin i → ZMod p) →ₗ[ZMod p] (Fin (i + j) → ZMod p) :=
      { toFun := fun v r => if hr : r.val < i then v ⟨r.val, hr⟩ else 0
        map_add' := fun u v => by ext r; dsimp; split_ifs <;> simp
        map_smul' := fun c v => by ext r; dsimp; split_ifs <;> simp }
    have hran : LinearMap.range B1.mulVecLin ≤ (LinearMap.range A.mulVecLin).map emb := by
      rintro _ ⟨v, rfl⟩
      let w : Fin j → ZMod p := fun c => v ⟨i + c.val, by omega⟩
      refine ⟨A.mulVecLin w, ⟨w, rfl⟩, ?_⟩
      ext r
      dsimp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct]
      split_ifs with hr
      · simp only [B1, Matrix.of_apply, hr, ↓reduceDIte]
        rw [Fin.sum_univ_add]
        have hleft : ∑ c : Fin i,
            (if hc : (Fin.castAdd j c).val < i then (0 : ZMod p)
              else A ⟨r.val, hr⟩ ⟨(Fin.castAdd j c).val - i, by omega⟩) * v (Fin.castAdd j c) = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          simp
        rw [hleft, zero_add]
        symm
        refine Finset.sum_congr rfl fun c _ => ?_
        have hc : ¬ (i + c.val < i) := by omega
        simp only [Fin.val_natAdd, hc, ↓reduceDIte, add_tsub_cancel_left]
        rfl
      · simp [B1, hr]
    unfold Matrix.rank
    exact le_trans (Submodule.finrank_mono hran) (Submodule.finrank_map_le emb _)
  rw [hsum]
  calc (B1 + B2).rank ≤ B1.rank + B2.rank := rank_add_le B1 B2
    _ = B1.rank + B1.rank := by rw [hB2, Matrix.rank_transpose]
    _ ≤ 2 * A.rank := by omega

def K_rank : ℝ := 8 * CstepConst + 4

lemma K_rank_pos : 0 < K_rank := by
  unfold K_rank; linarith [CstepConst_pos]

lemma mean_rank_stability (hp : 5 ≤ p) {i j : ℕ}
    {H : Type*} [AddCommGroup H] [Fintype H]
    (F : H → Matrix (Fin i) (Fin j) (ZMod p)) :
    ∃ L : H →+ Matrix (Fin i) (Fin j) (ZMod p),
      (Fintype.card H : ℝ) * (∑ x : H, ((F x - L x).rank : ℝ)) ≤
        K_rank * (∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)) := by
  let Fsym : H → Mat (ZMod p) (i + j) := fun x => embedSym (F x)
  have hFsym_sym : ∀ x, (Fsym x)ᵀ = Fsym x := fun x => embedSym_transpose (F x)
  have hcob_sym_le : ∀ x y : H, (cob Fsym x y).rank ≤ 2 * (cob F x y).rank := fun x y => by
    have : cob Fsym x y = embedSym (cob F x y) := by
      simp only [cob, Fsym, embedSym_add, embedSym_sub]
    rw [this]
    exact rank_embedSym_le (cob F x y)
  let c2 : ZMod p := (2 : ZMod p)⁻¹
  have h2mul : (2 : ZMod p) * c2 = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hp)
  let Fodd : H → Mat (ZMod p) (i + j) := fun x => c2 • (Fsym x - Fsym (-x))
  let Feven : H → Mat (ZMod p) (i + j) := fun x => c2 • (Fsym x + Fsym (-x))
  have hsplit : ∀ x, Fsym x = Fodd x + Feven x := fun x => by
    dsimp only [Fodd, Feven]
    rw [← smul_add]
    have h1 : Fsym x - Fsym (-x) + (Fsym x + Fsym (-x)) = (2 : ZMod p) • Fsym x := by
      rw [show (2 : ZMod p) = 1 + 1 by ring, add_smul, one_smul]; abel
    rw [h1, smul_smul, mul_comm c2, h2mul, one_smul]
  have hFodd_odd : ∀ x, Fodd (-x) = -Fodd x := fun x => by
    simp only [Fodd, neg_neg, ← smul_neg]; congr 1; abel
  have hFodd_sym : ∀ x, (Fodd x)ᵀ = Fodd x := fun x => by
    simp only [Fodd, Matrix.transpose_smul, Matrix.transpose_sub, hFsym_sym]
  -- Even part bound by translates: Feven x = c2 • (cob Fsym x y + cob Fsym (-x) (x + y))
  have heven_bound : (Fintype.card H : ℝ) * (∑ x : H, ((Feven x).rank : ℝ)) ≤
      2 * (∑ x : H, ∑ y : H, ((cob Fsym x y).rank : ℝ)) := by
    have hpt : ∀ x y : H, (Feven x).rank ≤ (cob Fsym x y).rank + (cob Fsym (-x) (x + y)).rank := by
      intro x y
      have hid : Feven x = c2 • (cob Fsym x y + cob Fsym (-x) (x + y)) := by
        dsimp only [Feven, cob]
        have h1 : -x + (x + y) = y := by abel
        rw [h1]; congr 1; abel
      rw [hid]
      exact le_trans (rank_smul_le c2 _) (rank_add_le _ _)
    have hsum1 : ∑ x : H, ∑ y : H, ((Feven x).rank : ℝ) ≤
        (∑ x : H, ∑ y : H, ((cob Fsym x y).rank : ℝ)) +
        (∑ x : H, ∑ y : H, ((cob Fsym (-x) (x + y)).rank : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ => by exact_mod_cast hpt x y
    have hsum2 : ∑ x : H, ∑ y : H, ((cob Fsym (-x) (x + y)).rank : ℝ) =
        ∑ x : H, ∑ y : H, ((cob Fsym x y).rank : ℝ) := by
      trans ∑ x : H, ∑ y : H, ((cob Fsym (-x) y).rank : ℝ)
      · refine Finset.sum_congr rfl fun x _ =>
          sum_bijective_eq (Equiv.addLeft x) (fun y => ((cob Fsym (-x) y).rank : ℝ))
      · exact sum_bijective_eq (Equiv.neg H)
          (fun x => ∑ y : H, ((cob Fsym x y).rank : ℝ))
    have hlhs : ∑ x : H, ∑ _y : H, ((Feven x).rank : ℝ) =
        (Fintype.card H : ℝ) * (∑ x : H, ((Feven x).rank : ℝ)) := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    linarith
  -- Defect of Fodd ≤ 2 * defect of Fsym
  have hodd_def : ∑ x : H, ∑ y : H, ((cob Fodd x y).rank : ℝ) ≤
      2 * (∑ x : H, ∑ y : H, ((cob Fsym x y).rank : ℝ)) := by
    have hpt : ∀ x y : H, (cob Fodd x y).rank ≤
        (cob Fsym x y).rank + (cob Fsym (-x) (-y)).rank := by
      intro x y
      have hid : cob Fodd x y = c2 • (cob Fsym x y - cob Fsym (-x) (-y)) := by
        dsimp only [cob, Fodd]
        have h1 : -(x + y) = -x + -y := by abel
        rw [h1, ← smul_add, ← smul_sub]; congr 1; abel
      rw [hid]
      exact le_trans (rank_smul_le c2 _) (rank_sub_le _ _)
    have hneg : ∑ x : H, ∑ y : H, ((cob Fsym (-x) (-y)).rank : ℝ) =
        ∑ x : H, ∑ y : H, ((cob Fsym x y).rank : ℝ) := by
      trans ∑ x : H, ∑ y : H, ((cob Fsym (-x) y).rank : ℝ)
      · refine Finset.sum_congr rfl fun x _ =>
          sum_bijective_eq (Equiv.neg H) (fun y => ((cob Fsym (-x) y).rank : ℝ))
      · exact sum_bijective_eq (Equiv.neg H)
          (fun x => ∑ y : H, ((cob Fsym x y).rank : ℝ))
    calc ∑ x : H, ∑ y : H, ((cob Fodd x y).rank : ℝ)
        ≤ ∑ x : H, ∑ y : H, (((cob Fsym x y).rank : ℝ) + ((cob Fsym (-x) (-y)).rank : ℝ)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by exact_mod_cast hpt x y
      _ = 2 * (∑ x : H, ∑ y : H, ((cob Fsym x y).rank : ℝ)) := by
          simp only [Finset.sum_add_distrib, hneg]; ring
  -- Apply odd_sym_stability to Fodd
  obtain ⟨Lsym, hLsym⟩ := odd_sym_stability hp
    (∑ x : H, ∑ y : H, (cob Fodd x y).rank) Fodd hFodd_odd hFodd_sym le_rfl
  let L : H →+ Matrix (Fin i) (Fin j) (ZMod p) :=
    { toFun := fun x => extractRect (Lsym x)
      map_zero' := by simp [extractRect_zero]
      map_add' := fun x y => by simp [extractRect_add] }
  refine ⟨L, ?_⟩
  have hsym_def_le : ∑ x : H, ∑ y : H, ((cob Fsym x y).rank : ℝ) ≤
      2 * (∑ x : H, ∑ y : H, ((cob F x y).rank : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by exact_mod_cast hcob_sym_le x y
  have hdist_pt : ∀ x : H, (F x - L x).rank ≤ (Fodd x - Lsym x).rank + (Feven x).rank := by
    intro x
    have h1 : F x - L x = extractRect (Fsym x - Lsym x) := by
      rw [extractRect_sub, extractRect_embedSym]; rfl
    rw [h1]
    refine le_trans (rank_extractRect_le _) ?_
    have h2 : Fsym x - Lsym x = (Fodd x - Lsym x) + Feven x := by rw [hsplit x]; abel
    rw [h2]
    exact rank_add_le _ _
  have hdist_sum : (Fintype.card H : ℝ) * (∑ x : H, ((F x - L x).rank : ℝ)) ≤
      (Fintype.card H : ℝ) * (∑ x : H, ((Fodd x - Lsym x).rank : ℝ)) +
      (Fintype.card H : ℝ) * (∑ x : H, ((Feven x).rank : ℝ)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
    exact_mod_cast hdist_pt x
  have hCpos : 0 ≤ CstepConst := le_of_lt CstepConst_pos
  unfold K_rank
  nlinarith

end MeanRankStability

end
end BenGreenU4SeparatedAux
