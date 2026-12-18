import Conjectures.ArxivProblems.BinaryMatching.Valuations

/-
来源：GuillaumeBAUD-coder/open-math-agents，完整 BGS 证明；Apache-2.0。
变更：拆分模块、展开二元空间缩写、删除不符合平台静态规则的注释；数学内容保留。
-/
open scoped BigOperators

namespace OMA.BGS

namespace PartC

open Finset BigOperators

open scoped Classical

private lemma zz0x {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma zz0p (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma zz0c (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  constructor
  · intro h
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    have h0 : (n : ZMod 2) = 0 := (zz0p n).mpr hne
    rw [h0] at h
    exact zero_ne_one h
  · intro h
    have hne : (n : ZMod 2) ≠ 0 := fun h0 =>
      (Nat.not_even_iff_odd.mpr h) ((zz0p n).mp h0)
    exact zz0x hne

private lemma symp_bSum_right {α : Type*} {s : ℕ} (u : BinarySpace s × BinarySpace s) (b : α → BinarySpace s × BinarySpace s)
    (S : Finset α) : symp u (bSum b S) = ∑ i ∈ S, symp u (b i) := by
  induction S using Finset.induction_on with
  | empty => simp [bSum, symp_zero_right]
  | @insert a T ha ih =>
    rw [bSum, Finset.sum_insert ha, ← bSum, zz0s, ih, Finset.sum_insert ha]

private lemma zz0k {s : ℕ} (v : BinarySpace s) (hv : v ≠ 0) : v (vecHeight v hv) ≠ 0 := by
  rw [zz11 hv]; decide

private lemma zz0f {s : ℕ} {v : BinarySpace s} (hv : v ≠ 0) {j : Fin s}
    (h1 : v j ≠ 0) (h2 : ∀ m : Fin s, j < m → v m = 0) : vecHeight v hv = j := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    exact zz0k v hv (h2 _ hgt)
  · exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)

section EvenFlag

private lemma exists_even_fiber {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (S : Finset β) (hS_odd : Odd S.card) (hα_even : Even (Fintype.card α))
    (hmem : ∀ a : α, f a ∈ S) :
    ∃ b ∈ S, Even (Finset.univ.filter (fun a : α => f a = b)).card := by
  by_contra hall
  push Not at hall
  have hsum : ∑ b ∈ S, (Finset.univ.filter (fun a : α => f a = b)).card = Fintype.card α := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := f) (fun a _ => hmem a)).symm
  have hcast : (∑ b ∈ S, ((Finset.univ.filter (fun a : α => f a = b)).card : ZMod 2)) =
      (Fintype.card α : ZMod 2) := by
    rw [← Nat.cast_sum, hsum]
  have hlhs : (∑ b ∈ S, ((Finset.univ.filter (fun a : α => f a = b)).card : ZMod 2)) =
      (S.card : ZMod 2) := by
    have hone : ∀ b ∈ S, ((Finset.univ.filter (fun a : α => f a = b)).card : ZMod 2) = 1 :=
      fun b hb => (zz0c _).mpr (hall b hb)
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs, (zz0p _).mpr hα_even,
    (zz0c _).mpr hS_odd] at hcast
  exact one_ne_zero hcast

private noncomputable def linearEquiv_map_to_e0 {s : ℕ} (w : BinarySpace (s + 1)) (hw : w ≠ 0) :
    {ψ : BinarySpace (s + 1) ≃ₗ[ZMod 2] BinarySpace (s + 1) // ψ w = Pi.single 0 (1 : ZMod 2)} := by
  have hex_r : ∃ r : Fin (s + 1), w r ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  let r : Fin (s + 1) := hex_r.choose
  have hr : w r = 1 := zz0x hex_r.choose_spec
  let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 r
  let swapE : BinarySpace (s + 1) ≃ₗ[ZMod 2] BinarySpace (s + 1) :=
    { toFun := fun x k => x (σ k)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun x k => x (σ k)
      left_inv := fun x => by ext k; simp [σ]
      right_inv := fun x => by ext k; simp [σ] }
  let w₁ : BinarySpace (s + 1) := swapE w
  have hw₁0 : w₁ 0 = 1 := by simp [w₁, swapE, σ, hr]
  let shear : BinarySpace (s + 1) ≃ₗ[ZMod 2] BinarySpace (s + 1) :=
    { toFun := fun x k => if k = 0 then x 0 else x k + x 0 * w₁ k
      map_add' := fun x y => by
        ext k; by_cases hk : k = 0 <;> simp [hk, add_mul]; ring
      map_smul' := fun c x => by
        ext k; by_cases hk : k = 0 <;> simp [hk, mul_add, mul_assoc]
      invFun := fun x k => if k = 0 then x 0 else x k + x 0 * w₁ k
      left_inv := fun x => by
        ext k
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte, add_assoc, zz05, add_zero]
      right_inv := fun x => by
        ext k
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte, add_assoc, zz05, add_zero] }
  refine ⟨swapE.trans shear, ?_⟩
  ext k
  change shear w₁ k = (Pi.single 0 (1 : ZMod 2) : BinarySpace (s + 1)) k
  by_cases hk : k = 0
  · subst hk; simp [shear, hw₁0]
  · simp [shear, hk, hw₁0, zz05]

private def consEquiv {s : ℕ} (φ : BinarySpace s ≃ₗ[ZMod 2] BinarySpace s) :
    BinarySpace (s + 1) ≃ₗ[ZMod 2] BinarySpace (s + 1) where
  toFun x := Fin.cons (x 0) (φ (Fin.tail x))
  map_add' x y := by
    ext k
    refine Fin.cases (by simp) (fun j => ?_) k
    have ht : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
    simp [ht]
  map_smul' c x := by
    ext k
    refine Fin.cases (by simp) (fun j => ?_) k
    have ht : Fin.tail (c • x) = c • Fin.tail x := rfl
    simp [ht]
  invFun x := Fin.cons (x 0) (φ.symm (Fin.tail x))
  left_inv x := by
    ext k
    refine Fin.cases (by simp) (fun j => ?_) k
    simp [Fin.tail_cons, Fin.tail]
  right_inv x := by
    ext k
    refine Fin.cases (by simp) (fun j => ?_) k
    simp [Fin.tail_cons, Fin.tail]

lemma zz1l :
    ∀ (s : ℕ) {ι : Type} [Fintype ι], Even (Fintype.card ι) →
      ∀ (v : ι → BinarySpace s) (hv : ∀ i, v i ≠ 0),
        ∃ φ : BinarySpace s ≃ₗ[ZMod 2] BinarySpace s,
          IsEvenBasis (fun i => φ (v i)) (fun i h => hv i (φ.injective (by simpa using h)))
  | 0, ι, _, _, v, _ => ⟨LinearEquiv.refl _ _, fun j => j.elim0⟩
  | s + 1, ι, _, heven, v, hv => by
    let S : Finset (BinarySpace (s + 1)) := Finset.univ.erase 0
    have hS_odd : Odd S.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      have hcard : Fintype.card (BinarySpace (s + 1)) = 2 ^ (s + 1) := by
        simp [BinarySpace, BinaryField, ZMod.card]
      rw [hcard, pow_succ']
      refine ⟨2 ^ s - 1, ?_⟩
      have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
      omega
    rcases exists_even_fiber v S hS_odd heven (fun i => Finset.mem_erase.mpr ⟨hv i, Finset.mem_univ _⟩)
      with ⟨w₀, hw₀S, hw₀_even⟩
    have hw₀ : w₀ ≠ 0 := (Finset.mem_erase.mp hw₀S).1
    rcases linearEquiv_map_to_e0 w₀ hw₀ with ⟨ψ, hψw₀⟩
    let v' : ι → BinarySpace (s + 1) := fun i => ψ (v i)
    have hv' : ∀ i, v' i ≠ 0 := fun i h => hv i (ψ.injective (by simpa [v'] using h))
    let I₀ : Finset ι := Finset.univ.filter (fun i => v' i = Pi.single 0 (1 : ZMod 2))
    have hI₀_eq : I₀ = Finset.univ.filter (fun i => v i = w₀) := by
      ext i
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, v']
      constructor
      · intro h; exact ψ.injective (h.trans hψw₀.symm)
      · intro h; rw [h, hψw₀]
    have hI₀_even : Even I₀.card := hI₀_eq ▸ hw₀_even
    let I_rest : Finset ι := Finset.univ \ I₀
    have hIrest_even : Even I_rest.card := by
      have hsum : I_rest.card + I₀.card = Fintype.card ι := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ]
        have hle : I₀.card ≤ Fintype.card ι := Finset.card_le_univ I₀
        omega
      rcases heven with ⟨a, ha⟩
      rcases hI₀_even with ⟨b, hb⟩
      refine ⟨a - b, ?_⟩
      omega
    have htail_ne : ∀ i : I_rest, Fin.tail (v' i.1) ≠ 0 := by
      intro i ht0
      have hi_not : v' i.1 ≠ Pi.single 0 (1 : ZMod 2) := by
        have hmem := (Finset.mem_sdiff.mp i.2).2
        simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
      have hv0 : v' i.1 0 ≠ 0 := by
        intro h0
        apply hv' i.1
        ext k
        refine Fin.cases h0 (fun j => ?_) k
        exact congrFun ht0 j
      apply hi_not
      ext k
      refine Fin.cases (by simp [zz0x hv0]) (fun j => ?_) k
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
      exact congrFun ht0 j
    have hcard_rest : Even (Fintype.card I_rest) := by
      simpa only [Fintype.card_coe] using hIrest_even
    rcases zz1l s hcard_rest (fun i : I_rest => Fin.tail (v' i.1)) htail_ne
      with ⟨φ_tail, hφ_even⟩
    let φ : BinarySpace (s + 1) ≃ₗ[ZMod 2] BinarySpace (s + 1) := ψ.trans (consEquiv φ_tail)
    refine ⟨φ, fun j => ?_⟩
    have hφ_ne : ∀ i : ι, φ (v i) ≠ 0 := fun i h => hv i (φ.injective (by simpa using h))
    have hφ_apply : ∀ i : ι, φ (v i) = Fin.cons (v' i 0) (φ_tail (Fin.tail (v' i))) := fun _ => rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · have hfib0 : Finset.univ.filter (fun i : ι => vecHeight (φ (v i)) (hφ_ne i) = 0) = I₀ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, I₀]
        constructor
        · intro hh
          have htail0 : φ_tail (Fin.tail (v' i)) = 0 := by
            ext m
            have hm := zz09 (hφ_ne i)
              (show vecHeight (φ (v i)) (hφ_ne i) < m.succ by rw [hh]; exact Fin.succ_pos m)
            simpa [hφ_apply] using hm
          have hti : Fin.tail (v' i) = 0 := φ_tail.injective (by simpa using htail0)
          have h0 : v' i 0 = 1 := by
            have h1 := zz11 (hφ_ne i)
            rw [hh] at h1
            simpa [hφ_apply] using h1
          ext m
          refine Fin.cases (by simp [h0]) (fun r => ?_) m
          rw [Pi.single_eq_of_ne (Fin.succ_ne_zero r)]
          exact congrFun hti r
        · intro hi
          have hti : Fin.tail (v' i) = 0 := by
            ext r; simp [Fin.tail, hi]
          have h0 : v' i 0 = 1 := by simp [hi]
          apply zz0f (hφ_ne i)
          · simp [hφ_apply, h0]
          · intro m
            refine Fin.cases (fun hm => absurd hm (lt_irrefl _)) (fun r _ => ?_) m
            simp [hφ_apply, hti]
      rw [hfib0]
      exact hI₀_even
    · let lhs := Finset.univ.filter (fun i : ι => vecHeight (φ (v i)) (hφ_ne i) = k.succ)
      let rhs := Finset.univ.filter (fun i : I_rest =>
        vecHeight (φ_tail (Fin.tail (v' i.1)))
          (fun h => htail_ne i (φ_tail.injective (by simpa using h))) = k)
      have hcard_eq : lhs.card = rhs.card := by
        refine Finset.card_bij (fun (i : ι) (hi : i ∈ lhs) =>
          ⟨i, by
            rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ i, fun hi0 => ?_⟩
            have hh := (Finset.mem_filter.mp hi).2
            have hti : Fin.tail (v' i) = 0 := by
              have hi0' : v' i = Pi.single 0 (1 : ZMod 2) := (Finset.mem_filter.mp hi0).2
              ext r; simp [Fin.tail, hi0']
            have h1 := zz0k (φ (v i)) (hφ_ne i)
            rw [hh, hφ_apply] at h1
            simp [hti] at h1⟩) ?_ ?_ ?_
        · intro i hi
          simp only [rhs, Finset.mem_filter, Finset.mem_univ, true_and]
          have hh := (Finset.mem_filter.mp hi).2
          apply zz0f
          · have h1 := zz0k (φ (v i)) (hφ_ne i)
            rw [hh, hφ_apply] at h1; simpa using h1
          · intro m hm
            have h0 := zz09 (hφ_ne i)
              (show vecHeight (φ (v i)) (hφ_ne i) < m.succ by
                rw [hh]; exact Fin.succ_lt_succ_iff.mpr hm)
            simpa [hφ_apply] using h0
        · intro i₁ _ i₂ _ hEq; exact congrArg Subtype.val hEq
        · intro ⟨i, hi_rest⟩ hr
          simp only [rhs, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨i, ?_, rfl⟩
          simp only [lhs, Finset.mem_filter, Finset.mem_univ, true_and]
          apply zz0f (hφ_ne i)
          · have h1 := zz0k (φ_tail (Fin.tail (v' i)))
              (fun h => htail_ne ⟨i, hi_rest⟩ (φ_tail.injective (by simpa using h)))
            rw [hr] at h1; simpa [hφ_apply] using h1
          · intro m
            refine Fin.cases (fun hm => absurd hm (not_lt_of_ge (Fin.zero_le _))) (fun r hm => ?_) m
            have hkr : k < r := Fin.succ_lt_succ_iff.mp hm
            have hne_ft : φ_tail (Fin.tail (v' i)) ≠ 0 :=
              fun h => htail_ne ⟨i, hi_rest⟩ (φ_tail.injective (by simpa using h))
            have h0 := zz09 hne_ft (by rw [hr]; exact hkr)
            simpa [hφ_apply] using h0
      rw [hcard_eq]
      exact hφ_even k

end EvenFlag

section TreeTheory

variable {α : Type*} [DecidableEq α]

lemma IsTree.card_eq {k : ℕ} {A : Finset α} {N : Finset (Finset α)} (h : IsTree k A N) :
    A.card = 2 ^ k := by
  induction k generalizing A N with
  | zero => exact h.1
  | succ k ih =>
    rcases h with ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h1, h2, _⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ih h1, ih h2, pow_succ']; ring

lemma IsTree.root_mem {k : ℕ} {A : Finset α} {N : Finset (Finset α)} (h : IsTree k A N) :
    A ∈ N := by
  cases k with
  | zero => rw [h.2]; exact Finset.mem_singleton_self A
  | succ k => rcases h with ⟨_, _, _, _, _, _, _, _, rfl⟩; exact Finset.mem_insert_self A _

lemma IsTree.subset_root {k : ℕ} {A : Finset α} {N : Finset (Finset α)} (h : IsTree k A N) :
    ∀ C ∈ N, C ⊆ A := by
  induction k generalizing A N with
  | zero =>
    intro C hC; rw [h.2] at hC; rw [Finset.mem_singleton.mp hC]
  | succ k ih =>
    rcases h with ⟨A₁, A₂, N₁, N₂, _, hunion, h1, h2, rfl⟩
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hU
    · exact subset_rfl
    · rcases Finset.mem_union.mp hU with hC1 | hC2
      · exact (ih h1 C hC1).trans (hunion ▸ Finset.subset_union_left)
      · exact (ih h2 C hC2).trans (hunion ▸ Finset.subset_union_right)

lemma IsTree.card_pow_le {k : ℕ} {A : Finset α} {N : Finset (Finset α)} (h : IsTree k A N) :
    ∀ C ∈ N, ∃ m ≤ k, C.card = 2 ^ m := by
  induction k generalizing A N with
  | zero =>
    intro C hC; rw [h.2] at hC; rw [Finset.mem_singleton.mp hC]
    exact ⟨0, le_rfl, h.1⟩
  | succ k ih =>
    rcases h with ⟨A₁, A₂, N₁, N₂, _, _, h1, h2, rfl⟩
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hU
    · exact ⟨k + 1, le_rfl, (IsTree.card_eq (k := k + 1) ⟨A₁, A₂, N₁, N₂, ‹_›, ‹_›, h1, h2, rfl⟩)⟩
    · rcases Finset.mem_union.mp hU with hC1 | hC2
      · rcases ih h1 C hC1 with ⟨m, hm, hmc⟩; exact ⟨m, by omega, hmc⟩
      · rcases ih h2 C hC2 with ⟨m, hm, hmc⟩; exact ⟨m, by omega, hmc⟩

lemma IsTree.card_pos {k : ℕ} {A : Finset α} {N : Finset (Finset α)} (h : IsTree k A N)
    {C : Finset α} (hC : C ∈ N) : 0 < C.card := by
  rcases IsTree.card_pow_le h C hC with ⟨m, _, hm⟩
  rw [hm]; exact Nat.two_pow_pos m

lemma IsTree.zz23 {k : ℕ} {A : Finset α} {N : Finset (Finset α)} (h : IsTree k A N)
    {C : Finset α} (hC : C ∈ N) : C.card ≤ 2 ^ k := by
  rcases IsTree.card_pow_le h C hC with ⟨m, hm, hmc⟩
  rw [hmc]; exact Nat.pow_le_pow_right (by norm_num) hm

lemma mem_treesOn_iff {k : ℕ} {A : Finset α} {N : Finset (Finset α)} :
    N ∈ treesOn k A ↔ IsTree k A N := by
  simp only [treesOn, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun C hC => Finset.mem_powerset.mpr (IsTree.subset_root h C hC), h⟩

lemma IsTree.laminar {k : ℕ} {A : Finset α} {N : Finset (Finset α)} (h : IsTree k A N) :
    ∀ C₁ ∈ N, ∀ C₂ ∈ N, C₁.card ≤ C₂.card → C₁ ⊆ C₂ ∨ Disjoint C₁ C₂ := by
  induction k generalizing A N with
  | zero =>
    intro C₁ h1 C₂ h2 _
    rw [h.2] at h1 h2
    rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
    exact Or.inl subset_rfl
  | succ k ih =>
    rcases h with ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h1, h2, rfl⟩
    have htree : IsTree (k + 1) A (insert A (N₁ ∪ N₂)) :=
      ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h1, h2, rfl⟩
    intro C₁ hC₁ C₂ hC₂ hle
    rcases Finset.mem_insert.mp hC₂ with rfl | hC₂U
    · exact Or.inl (IsTree.subset_root htree C₁ hC₁)
    · rcases Finset.mem_insert.mp hC₁ with rfl | hC₁U
      · exfalso
        have hA : C₁.card = 2 ^ (k + 1) := (IsTree.card_eq htree)
        have hC₂le : C₂.card ≤ 2 ^ k := by
          rcases Finset.mem_union.mp hC₂U with hc | hc
          · exact IsTree.zz23 h1 hc
          · exact IsTree.zz23 h2 hc
        have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      · rcases Finset.mem_union.mp hC₁U with h11 | h12 <;>
        rcases Finset.mem_union.mp hC₂U with h21 | h22
        · exact ih h1 C₁ h11 C₂ h21 hle
        · exact Or.inr (Disjoint.mono (IsTree.subset_root h1 C₁ h11) (IsTree.subset_root h2 C₂ h22) hdisj)
        · exact Or.inr (Disjoint.mono (IsTree.subset_root h2 C₁ h12) (IsTree.subset_root h1 C₂ h21) hdisj.symm)
        · exact ih h2 C₁ h12 C₂ h22 hle

lemma IsTree.chain_unique {k : ℕ} {A : Finset α} {N : Finset (Finset α)} (h : IsTree k A N) :
    ∀ x ∈ A, ∀ m ≤ k, ∃! C ∈ N, x ∈ C ∧ C.card = 2 ^ m := by
  induction k generalizing A N with
  | zero =>
    intro x hx m hm
    have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨A, ⟨(IsTree.root_mem h), hx, h.1⟩, ?_⟩
    rintro C ⟨hC, _, _⟩
    rw [h.2] at hC; exact Finset.mem_singleton.mp hC
  | succ k ih =>
    rcases h with ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h1, h2, rfl⟩
    have htree : IsTree (k + 1) A (insert A (N₁ ∪ N₂)) :=
      ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h1, h2, rfl⟩
    intro x hx m hm
    by_cases hmk : m = k + 1
    · subst hmk
      refine ⟨A, ⟨Finset.mem_insert_self A _, hx, (IsTree.card_eq htree)⟩, ?_⟩
      rintro C ⟨hC, _, hCc⟩
      rcases Finset.mem_insert.mp hC with rfl | hU
      · rfl
      · exfalso
        have hle : C.card ≤ 2 ^ k := by
          rcases Finset.mem_union.mp hU with hc | hc
          · exact IsTree.zz23 h1 hc
          · exact IsTree.zz23 h2 hc
        have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
    · have hmk' : m ≤ k := by omega
      have hneA : 2 ^ m ≠ A.card := by
        rw [(IsTree.card_eq htree)]
        exact ne_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
      rw [← hunion] at hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases ih h1 x hx1 m hmk' with ⟨C, ⟨hCN₁, hxC, hCc⟩, huniq⟩
        refine ⟨C, ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hCN₁), hxC, hCc⟩, ?_⟩
        rintro D ⟨hDN, hxD, hDc⟩
        rcases Finset.mem_insert.mp hDN with rfl | hDU
        · exact absurd hDc.symm hneA
        · rcases Finset.mem_union.mp hDU with hD1 | hD2
          · exact huniq D ⟨hD1, hxD, hDc⟩
          · exact absurd (IsTree.subset_root h2 D hD2 hxD) (Finset.disjoint_left.mp hdisj hx1)
      · rcases ih h2 x hx2 m hmk' with ⟨C, ⟨hCN₂, hxC, hCc⟩, huniq⟩
        refine ⟨C, ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hCN₂), hxC, hCc⟩, ?_⟩
        rintro D ⟨hDN, hxD, hDc⟩
        rcases Finset.mem_insert.mp hDN with rfl | hDU
        · exact absurd hDc.symm hneA
        · rcases Finset.mem_union.mp hDU with hD1 | hD2
          · exact absurd (IsTree.subset_root h1 D hD1 hxD) (Finset.disjoint_right.mp hdisj hx2)
          · exact huniq D ⟨hD2, hxD, hDc⟩

lemma IsTree.singleton_mem {k : ℕ} {A : Finset α} {N : Finset (Finset α)} (h : IsTree k A N)
    {x : α} (hx : x ∈ A) : {x} ∈ N := by
  rcases IsTree.chain_unique h x hx 0 (Nat.zero_le k) with ⟨C, ⟨hCN, hxC, hCc⟩, _⟩
  rw [pow_zero] at hCc
  rcases Finset.card_eq_one.mp hCc with ⟨y, rfl⟩
  have hxy : x = y := Finset.mem_singleton.mp hxC
  subst hxy
  exact hCN

lemma IsTree.zz03 {k : ℕ} {A : Finset α} {N : Finset (Finset α)}
    (h : IsTree k A N) {C₁ C₂ : Finset α} (h1 : C₁ ∈ N) (h2 : C₂ ∈ N)
    {x : α} (hx1 : x ∈ C₁) (hx2 : x ∈ C₂) (hle : C₁.card ≤ C₂.card) : C₁ ⊆ C₂ := by
  rcases IsTree.laminar h C₁ h1 C₂ h2 hle with hsub | hdisj
  · exact hsub
  · exact absurd hx2 (Finset.disjoint_left.mp hdisj hx1)

lemma IsTree.zz0u {k : ℕ} {A : Finset α} {N : Finset (Finset α)}
    (h : IsTree k A N) {C₁ C₂ : Finset α} (h1 : C₁ ∈ N) (h2 : C₂ ∈ N)
    {x : α} (hx1 : x ∈ C₁) (hx2 : x ∈ C₂) (heq : C₁.card = C₂.card) : C₁ = C₂ :=
  Finset.Subset.antisymm (IsTree.zz03 h h1 h2 hx1 hx2 heq.le)
    (IsTree.zz03 h h2 h1 hx2 hx1 heq.ge)

lemma IsTree.zz0i {k : ℕ} {A A₁ A₂ : Finset α} {N₁ N₂ : Finset (Finset α)}
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A)
    (h1 : IsTree k A₁ N₁) (h2 : IsTree k A₂ N₂) :
    (insert A (N₁ ∪ N₂)).filter (fun C => C ⊆ A₁) = N₁ := by
  ext C
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨rfl | hC1 | hC2, hsub⟩
    · exfalso
      have htree : IsTree (k + 1) C (insert C (N₁ ∪ N₂)) :=
        ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h1, h2, rfl⟩
      have hA : C.card = 2 ^ (k + 1) := (IsTree.card_eq htree)
      have hle : C.card ≤ A₁.card := Finset.card_le_card hsub
      rw [hA, (IsTree.card_eq h1)] at hle
      have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    · exact hC1
    · exfalso
      rcases Finset.card_pos.mp (IsTree.card_pos h2 hC2) with ⟨x, hx⟩
      exact Finset.disjoint_left.mp hdisj (hsub hx) (IsTree.subset_root h2 C hC2 hx)
  · intro hC1
    exact ⟨Or.inr (Or.inl hC1), IsTree.subset_root h1 C hC1⟩

lemma IsTree.zz1h {k : ℕ} {A : Finset α} {N : Finset (Finset α)}
    {A₁ A₂ B₁ B₂ : Finset α} {N₁ N₂ M₁ M₂ : Finset (Finset α)}
    (hdisjA : Disjoint A₁ A₂) (hunionA : A₁ ∪ A₂ = A) (hA1 : IsTree k A₁ N₁) (hA2 : IsTree k A₂ N₂)
    (hNA : N = insert A (N₁ ∪ N₂))
    (hdisjB : Disjoint B₁ B₂) (hunionB : B₁ ∪ B₂ = A) (hB1 : IsTree k B₁ M₁) (hB2 : IsTree k B₂ M₂)
    (hNB : N = insert A (M₁ ∪ M₂))
    {a₀ : α} (haA : a₀ ∈ A₁) (haB : a₀ ∈ B₁) :
    A₁ = B₁ ∧ A₂ = B₂ ∧ N₁ = M₁ ∧ N₂ = M₂ := by
  have htree : IsTree (k + 1) A N := ⟨A₁, A₂, N₁, N₂, hdisjA, hunionA, hA1, hA2, hNA⟩
  have hA1N : A₁ ∈ N := by rw [hNA]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (IsTree.root_mem hA1))
  have hB1N : B₁ ∈ N := by rw [hNB]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (IsTree.root_mem hB1))
  have hAB1 : A₁ = B₁ := IsTree.zz0u htree hA1N hB1N haA haB (by rw [(IsTree.card_eq hA1), (IsTree.card_eq hB1)])
  have hAB2 : A₂ = B₂ := by
    have h1 : A \ A₁ = A₂ := by rw [← hunionA, Finset.union_sdiff_cancel_left hdisjA]
    have h2 : A \ B₁ = B₂ := by rw [← hunionB, Finset.union_sdiff_cancel_left hdisjB]
    rw [← h1, hAB1, h2]
  have hNM1 : N₁ = M₁ := by
    have h1 := IsTree.zz0i hdisjA hunionA hA1 hA2
    have h2 := IsTree.zz0i hdisjB hunionB hB1 hB2
    rw [← hNA] at h1; rw [← hNB, ← hAB1] at h2
    exact h1.symm.trans h2
  have hNM2 : N₂ = M₂ := by
    have h1 := IsTree.zz0i hdisjA.symm (by rw [Finset.union_comm, hunionA]) hA2 hA1
    have h2 := IsTree.zz0i hdisjB.symm (by rw [Finset.union_comm, hunionB]) hB2 hB1
    rw [Finset.union_comm N₂ N₁, ← hNA] at h1
    rw [Finset.union_comm M₂ M₁, ← hNB, ← hAB2] at h2
    exact h1.symm.trans h2
  exact ⟨hAB1, hAB2, hNM1, hNM2⟩

lemma zz1y (r : ℕ) :
    ∀ m < 2 ^ r, Odd ((2 ^ r - 1).choose m) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < 2 ^ r := by omega
    have hprev : Odd ((2 ^ r - 1).choose m) := ih hm'
    have hid : (2 ^ r - 1).choose (m + 1) * (m + 1) =
        (2 ^ r - 1).choose m * (2 ^ r - 1 - m) := Nat.choose_succ_right_eq (2 ^ r - 1) m
    have hm1_pos : 0 < m + 1 := Nat.succ_pos m
    let a : ℕ := (m + 1).factorization 2
    have hdvd : 2 ^ a ∣ m + 1 := Nat.ordProj_dvd (m + 1) 2
    rcases hdvd with ⟨b, hb⟩
    have hb_odd : Odd b := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2b
      rcases h2b with ⟨c, rfl⟩
      have hdvd2 : 2 ^ (a + 1) ∣ m + 1 := ⟨c, by rw [hb, pow_succ]; ring⟩
      have hle : a + 1 ≤ (m + 1).factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hdvd2
      omega
    have ha_lt_r : a < r := by
      have hle : 2 ^ a ≤ m + 1 := Nat.le_of_dvd hm1_pos ⟨b, hb⟩
      have hlt : 2 ^ a < 2 ^ r := lt_of_le_of_lt hle hm
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    have hpow_split : 2 ^ r = 2 ^ a * 2 ^ (r - a) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt ha_lt_r)]
    have hsub_eq : 2 ^ r - 1 - m = 2 ^ a * (2 ^ (r - a) - b) := by
      have h1 : 2 ^ r - 1 - m = 2 ^ r - (m + 1) := by omega
      rw [h1, hpow_split, hb, ← Nat.mul_sub_left_distrib]
    have hcancel : (2 ^ r - 1).choose (m + 1) * b =
        (2 ^ r - 1).choose m * (2 ^ (r - a) - b) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a)
      calc 2 ^ a * ((2 ^ r - 1).choose (m + 1) * b)
          = (2 ^ r - 1).choose (m + 1) * (2 ^ a * b) := by ring
        _ = (2 ^ r - 1).choose (m + 1) * (m + 1) := by rw [← hb]
        _ = (2 ^ r - 1).choose m * (2 ^ r - 1 - m) := hid
        _ = (2 ^ r - 1).choose m * (2 ^ a * (2 ^ (r - a) - b)) := by rw [hsub_eq]
        _ = 2 ^ a * ((2 ^ r - 1).choose m * (2 ^ (r - a) - b)) := by ring
    have hsub_odd : Odd (2 ^ (r - a) - b) := by
      have h2even : Even (2 ^ (r - a)) := by
        rw [show r - a = (r - a - 1) + 1 by omega, pow_succ']; exact even_two_mul _
      have hb_lt : b < 2 ^ (r - a) := by
        have h1 : 2 ^ a * b < 2 ^ a * 2 ^ (r - a) := by rw [← hb, ← hpow_split]; exact hm
        exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
      rcases h2even with ⟨u, hu⟩
      rcases hb_odd with ⟨v, hv⟩
      refine ⟨u - v - 1, ?_⟩
      omega
    have hrhs_odd : Odd ((2 ^ r - 1).choose m * (2 ^ (r - a) - b)) := hprev.mul hsub_odd
    rw [← hcancel] at hrhs_odd
    exact (Nat.odd_mul.mp hrhs_odd).1

private lemma odd_sum_of_odd {β : Type*} (S : Finset β) (f : β → ℕ)
    (hS : Odd S.card) (hf : ∀ x ∈ S, Odd (f x)) : Odd (∑ x ∈ S, f x) := by
  rw [← zz0c, Nat.cast_sum]
  have h1 : ∀ x ∈ S, (f x : ZMod 2) = 1 := fun x hx => (zz0c _).mpr (hf x hx)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact (zz0c _).mpr hS

lemma zz1p :
    ∀ (k : ℕ) (A : Finset α), A.card = 2 ^ k → Odd (treesOn k A).card
  | 0, A, hA => by
    have heq : treesOn 0 A = {{A}} := by
      ext N; simp [mem_treesOn_iff, IsTree, hA]
    rw [heq]; simp
  | k + 1, A, hA => by
    have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hA]; exact Nat.two_pow_pos _)
    rcases hAne with ⟨a₀, ha₀⟩
    let B := A.erase a₀
    let choices := B.powersetCard (2 ^ k - 1)
    let piece : Finset α → Finset (Finset (Finset α)) := fun S =>
      (treesOn k (insert a₀ S) ×ˢ treesOn k (A \ insert a₀ S)).image
        (fun p => insert A (p.1 ∪ p.2))
    have hpart : treesOn (k + 1) A = choices.biUnion piece := by
      ext N
      simp only [mem_treesOn_iff, Finset.mem_biUnion, piece, Finset.mem_image, Finset.mem_product,
        choices, Finset.mem_powersetCard, B]
      constructor
      · intro hN
        rcases hN with ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h1, h2, rfl⟩
        have hcase : ∃ X₁ X₂ M₁ M₂, Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = A ∧
            IsTree k X₁ M₁ ∧ IsTree k X₂ M₂ ∧ insert A (N₁ ∪ N₂) = insert A (M₁ ∪ M₂) ∧
            a₀ ∈ X₁ := by
          rw [← hunion] at ha₀
          rcases Finset.mem_union.mp ha₀ with h | h
          · exact ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h1, h2, rfl, h⟩
          · exact ⟨A₂, A₁, N₂, N₁, hdisj.symm, by rw [Finset.union_comm, hunion], h2, h1,
              by rw [Finset.union_comm], h⟩
        rcases hcase with ⟨X₁, X₂, M₁, M₂, hdisjX, hunionX, hX1, hX2, hEqN, haX1⟩
        let S := X₁.erase a₀
        have hSX₁ : insert a₀ S = X₁ := Finset.insert_erase haX1
        have hSX₂ : A \ insert a₀ S = X₂ := by
          rw [hSX₁, ← hunionX, Finset.union_sdiff_cancel_left hdisjX]
        have hSsub : S ⊆ A.erase a₀ := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hne, hx1⟩
          exact Finset.mem_erase.mpr ⟨hne, hunionX ▸ Finset.mem_union_left _ hx1⟩
        have hScard : S.card = 2 ^ k - 1 := by
          rw [Finset.card_erase_of_mem haX1, (IsTree.card_eq hX1)]
        refine ⟨S, ⟨hSsub, hScard⟩, (M₁, M₂), ⟨?_, ?_⟩, hEqN.symm⟩
        · rw [hSX₁]; exact hX1
        · rw [hSX₂]; exact hX2
      · rintro ⟨S, ⟨hSsub, _⟩, ⟨N₁, N₂⟩, ⟨h1, h2⟩, rfl⟩
        have hsubA : insert a₀ S ⊆ A := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact ha₀
          · exact (Finset.mem_erase.mp (hSsub hxS)).2
        exact ⟨insert a₀ S, A \ insert a₀ S, N₁, N₂, Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hsubA, h1, h2, rfl⟩
    have hdisj_pieces : Set.PairwiseDisjoint (choices : Set (Finset α)) piece := by
      intro S₁ hS₁ S₂ hS₂ hne
      simp only [Function.onFun, Finset.disjoint_left, piece, Finset.mem_image, Finset.mem_product,
        mem_treesOn_iff]
      rintro N ⟨⟨N₁, N₂⟩, ⟨h1, h2⟩, rfl⟩ ⟨⟨M₁, M₂⟩, ⟨h1', h2'⟩, hEq⟩
      have hS₁sub : insert a₀ S₁ ⊆ A := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact ha₀
        · exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₁).1 hxS)).2
      have hS₂sub : insert a₀ S₂ ⊆ A := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact ha₀
        · exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₂).1 hxS)).2
      have hu := IsTree.zz1h Finset.disjoint_sdiff
        (Finset.union_sdiff_of_subset hS₁sub) h1 h2 rfl
        Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hS₂sub) h1' h2' hEq.symm
        (Finset.mem_insert_self a₀ S₁) (Finset.mem_insert_self a₀ S₂)
      have ha1 : a₀ ∉ S₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₁).1 h)).1 rfl
      have ha2 : a₀ ∉ S₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₂).1 h)).1 rfl
      have hS12 : S₁ = S₂ := by
        have := congrArg (fun T => T.erase a₀) hu.1
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      exact hne hS12
    rw [hpart, Finset.card_biUnion hdisj_pieces]
    have hchoices_odd : Odd choices.card := by
      simp only [choices, B, Finset.card_powersetCard, Finset.card_erase_of_mem ha₀, hA]
      exact zz1y (k + 1) (2 ^ k - 1)
        (by have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega); omega)
    refine odd_sum_of_odd choices (fun S => (piece S).card) hchoices_odd (fun S hS => ?_)
    have hSsub : S ⊆ A.erase a₀ := (Finset.mem_powersetCard.mp hS).1
    have hScard : S.card = 2 ^ k - 1 := (Finset.mem_powersetCard.mp hS).2
    have haS : a₀ ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
    have hsubA : insert a₀ S ⊆ A := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact ha₀
      · exact (Finset.mem_erase.mp (hSsub hxS)).2
    have hinj : Set.InjOn (fun p : Finset (Finset α) × Finset (Finset α) => insert A (p.1 ∪ p.2))
        ((treesOn k (insert a₀ S) ×ˢ treesOn k (A \ insert a₀ S) :
          Finset (Finset (Finset α) × Finset (Finset α))) :
          Set (Finset (Finset α) × Finset (Finset α))) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_coe, Finset.mem_product, mem_treesOn_iff] at hp₁ hp₂
      have hu := IsTree.zz1h Finset.disjoint_sdiff
        (Finset.union_sdiff_of_subset hsubA) hp₁.1 hp₁.2 rfl
        Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hsubA) hp₂.1 hp₂.2 hEq
        (Finset.mem_insert_self a₀ S) (Finset.mem_insert_self a₀ S)
      exact Prod.ext hu.2.2.1 hu.2.2.2
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    have hc1 : (insert a₀ S).card = 2 ^ k := by
      rw [Finset.card_insert_of_notMem haS, hScard]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
    have hc2 : (A \ insert a₀ S).card = 2 ^ k := by
      rw [Finset.card_sdiff_of_subset hsubA, hA, hc1, pow_succ']; omega
    exact (zz1p k (insert a₀ S) hc1).mul (zz1p k (A \ insert a₀ S) hc2)

end TreeTheory

section GoodTreeParity

def mapTree {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (N : Finset (Finset α)) :
    Finset (Finset α) :=
  N.image (fun C => C.image τ)

lemma mapTree_invol {α : Type*} [DecidableEq α] {τ : Equiv.Perm α}
    (hτ : ∀ x, τ (τ x) = x) (N : Finset (Finset α)) :
    mapTree τ (mapTree τ N) = N := by
  ext C
  simp only [mapTree, Finset.mem_image]
  constructor
  · rintro ⟨D, ⟨E, hE, rfl⟩, rfl⟩
    have hEE : (E.image τ).image τ = E := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [hτ]
      · intro hx; exact ⟨τ x, ⟨x, hx, rfl⟩, hτ x⟩
    rwa [hEE]
  · intro hC
    refine ⟨C.image τ, ⟨C, hC, rfl⟩, ?_⟩
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [hτ]
    · intro hx; exact ⟨τ x, ⟨x, hx, rfl⟩, hτ x⟩

lemma IsTree.mapTree {α : Type*} [DecidableEq α] {k : ℕ} {A : Finset α}
    {N : Finset (Finset α)} (τ : Equiv.Perm α) (h : IsTree k A N) :
    IsTree k (A.image τ) (PartC.mapTree τ N) := by
  induction k generalizing A N with
  | zero =>
    refine ⟨by rw [Finset.card_image_of_injective _ τ.injective, h.1], ?_⟩
    simp [PartC.mapTree, h.2]
  | succ k ih =>
    rcases h with ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h1, h2, rfl⟩
    refine ⟨A₁.image τ, A₂.image τ, PartC.mapTree τ N₁, PartC.mapTree τ N₂, ?_, ?_, ih h1, ih h2, ?_⟩
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨x2, hx2, heq⟩
      have := τ.injective heq; subst this
      exact Finset.disjoint_left.mp hdisj hx1 hx2
    · rw [← Finset.image_union, hunion]
    · simp only [PartC.mapTree, Finset.image_insert, Finset.image_union]

lemma zz27 {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    (τ : Equiv.Perm α) {N : Finset (Finset α)} (hN : IsTree k Finset.univ N) :
    IsTree k Finset.univ (mapTree τ N) := by
  have huniv : (Finset.univ : Finset α).image τ = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨τ.symm x, by simp⟩
  simpa only [huniv] using IsTree.mapTree τ hN

lemma lemma_5_2 {s : ℕ} {α : Type*} (hs : 1 ≤ s) (d : α → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    {u v : α} (huv : vecHeight (d u) (hd u) = vecHeight (d v) (hd v)) :
    let j := vecHeight (d u) (hd u)
    let δ := d u + d v
    let b := bClass hs d hd
    (∀ m : Fin s, j ≤ m → δ m = 0) ∧
    (b u + b v = (δ, 0)) ∧
    (∀ i : α, j ≤ vecHeight (d i) (hd i) → symp (δ, 0) (b i) = 0) ∧
    (∀ i i' : α, vecHeight (d i) (hd i) = vecHeight (d i') (hd i') →
      symp (δ, 0) (b i + b i') = 0) ∧
    (symp (b u) (b v) = 0) := by
  intro j δ b
  have h1 : ∀ m : Fin s, j ≤ m → δ m = 0 :=
    fun m hm => zz1d (hd u) (hd v) huv hm
  have h2 : b u + b v = (δ, 0) := by
    apply Prod.ext
    · simp only [b, bClass, Prod.fst_add, δ]
      ext m; simp only [Pi.add_apply]
      have h0 := zz05 (eLast hs m)
      calc eLast hs m + d u m + (eLast hs m + d v m)
          = (eLast hs m + eLast hs m) + (d u m + d v m) := by ring
        _ = d u m + d v m := by rw [h0, zero_add]
    · simp only [b, bClass, Prod.snd_add, eta, huv]
      exact zz0r _
  have h3 : ∀ i : α, j ≤ vecHeight (d i) (hd i) → symp (δ, 0) (b i) = 0 := by
    intro i hi
    simp only [b, bClass, zz2b, zz2e, eLast, eta, zz19]
    have hlast : j ≤ ⟨s - 1, by omega⟩ := Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt)
    rw [h1 ⟨s - 1, by omega⟩ hlast, h1 _ hi, add_zero]
  have h4 : ∀ i i' : α, vecHeight (d i) (hd i) = vecHeight (d i') (hd i') →
      symp (δ, 0) (b i + b i') = 0 := by
    intro i i' hii'
    have hsnd : (b i + b i').2 = 0 := by
      simp only [b, bClass, Prod.snd_add, eta, hii']
      exact zz0r _
    have heq : b i + b i' = ((b i + b i').1, 0) := Prod.ext rfl hsnd
    rw [heq, zz2b, zz0y]
  have h5 : symp (b u) (b v) = 0 := by
    have hbv : b v = b u + (δ, 0) := by
      rw [← h2]
      apply Prod.ext
      · simp only [Prod.fst_add]; ext m
        simp only [Pi.add_apply]
        have h0 := zz05 ((b u).1 m)
        calc (b v).1 m = 0 + (b v).1 m := (zero_add _).symm
          _ = ((b u).1 m + (b u).1 m) + (b v).1 m := by rw [h0]
          _ = (b u).1 m + ((b u).1 m + (b v).1 m) := by ring
      · simp only [Prod.snd_add]; ext m
        simp only [Pi.add_apply]
        have h0 := zz05 ((b u).2 m)
        calc (b v).2 m = 0 + (b v).2 m := (zero_add _).symm
          _ = ((b u).2 m + (b u).2 m) + (b v).2 m := by rw [h0]
          _ = (b u).2 m + ((b u).2 m + (b v).2 m) := by ring
    rw [hbv, zz0s, symp_self, zero_add, symp_symm]
    exact h3 u le_rfl
  exact ⟨h1, h2, h3, h4, h5⟩

lemma zz1u {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    {N : Finset (Finset α)} (hN : IsTree k Finset.univ N) {u v : α} (huv : u ≠ v) :
    mapTree (Equiv.swap u v) N = N ↔ ({u, v} : Finset α) ∈ N := by
  let τ := Equiv.swap u v
  constructor
  · intro hfix
    by_contra hnot
    rcases IsTree.chain_unique hN u (Finset.mem_univ u) 1 hk with ⟨C, ⟨hCN, huC, hCc⟩, _⟩
    rw [pow_one] at hCc
    have hCer : (C.erase u).card = 1 := by rw [Finset.card_erase_of_mem huC, hCc]
    rcases Finset.card_eq_one.mp hCer with ⟨w, hw⟩
    have hCw : C = {u, w} := by
      have := Finset.insert_erase huC
      rw [hw] at this; exact this.symm
    have hwu : w ≠ u := by
      have : w ∈ C.erase u := by rw [hw]; exact Finset.mem_singleton_self w
      exact (Finset.mem_erase.mp this).1
    have hwv : w ≠ v := by
      intro h; subst h; rw [hCw] at hCN; exact hnot hCN
    have hCimg : C.image τ = {v, w} := by
      rw [hCw, Finset.image_insert, Finset.image_singleton]
      simp [τ, Equiv.swap_apply_of_ne_of_ne hwu hwv]
    have hvwN : ({v, w} : Finset α) ∈ N := by
      rw [← hfix, ← hCimg]; exact Finset.mem_image_of_mem _ hCN
    have heq : ({u, w} : Finset α) = {v, w} :=
      IsTree.zz0u hN (hCw ▸ hCN) hvwN
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        (by rw [Finset.card_pair hwu.symm, Finset.card_pair hwv.symm])
    have hu_in : u ∈ ({v, w} : Finset α) := heq ▸ Finset.mem_insert_self u {w}
    rcases Finset.mem_insert.mp hu_in with h1 | h2
    · exact huv h1
    · exact hwu (Finset.mem_singleton.mp h2).symm
  · intro hcherry
    have hsub : mapTree τ N ⊆ N := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨C, hCN, rfl⟩
      rcases IsTree.card_pow_le hN C hCN with ⟨m, _, hmc⟩
      cases m with
      | zero =>
        rw [pow_zero] at hmc
        rcases Finset.card_eq_one.mp hmc with ⟨x, rfl⟩
        rw [Finset.image_singleton]
        exact IsTree.singleton_mem hN (Finset.mem_univ (τ x))
      | succ m' =>
        have h2le : ({u, v} : Finset α).card ≤ C.card := by
          rw [Finset.card_pair huv, hmc, pow_succ']
          have := Nat.one_le_pow m' 2 (by norm_num); omega
        rcases IsTree.laminar hN {u, v} hcherry C hCN h2le with huvC | hdisj
        · have hfixC : C.image τ = C := by
            ext x; simp only [Finset.mem_image]
            constructor
            · rintro ⟨y, hy, rfl⟩
              by_cases hyu : y = u
              · rw [hyu]; simpa [τ] using huvC (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
              · by_cases hyv : y = v
                · rw [hyv]; simpa [τ] using huvC (Finset.mem_insert_self u {v})
                · rwa [Equiv.swap_apply_of_ne_of_ne hyu hyv]
            · intro hx
              refine ⟨τ x, ?_, by simp [τ]⟩
              by_cases hxu : x = u
              · rw [hxu]; simpa [τ] using huvC (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
              · by_cases hxv : x = v
                · rw [hxv]; simpa [τ] using huvC (Finset.mem_insert_self u {v})
                · rwa [Equiv.swap_apply_of_ne_of_ne hxu hxv]
          rwa [hfixC]
        · have hfixC : C.image τ = C := by
            ext x; simp only [Finset.mem_image]
            have hu_not : u ∉ C := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self u {v})
            have hv_not : v ∉ C := Finset.disjoint_left.mp hdisj
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
            constructor
            · rintro ⟨y, hy, rfl⟩
              have hyu : y ≠ u := fun h => hu_not (h ▸ hy)
              have hyv : y ≠ v := fun h => hv_not (h ▸ hy)
              rwa [Equiv.swap_apply_of_ne_of_ne hyu hyv]
            · intro hx
              have hxu : x ≠ u := fun h => hu_not (h ▸ hx)
              have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
              exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
          rwa [hfixC]
    have hcard_eq : (mapTree τ N).card = N.card := by
      refine Finset.card_image_of_injective N (fun C₁ C₂ hEq => ?_)
      have h1 := congrArg (fun D => D.image τ) hEq
      have hinv : ∀ D : Finset α, (D.image τ).image τ = D := fun D => by
        ext x; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [τ] using hy
        · intro hx; exact ⟨τ x, ⟨x, hx, rfl⟩, by simp [τ]⟩
      simpa only [hinv] using h1
    exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge

private lemma zz1k {β : Type*} [DecidableEq β]
    (S : Finset β) (f : β → β) (hclosed : ∀ x ∈ S, f x ∈ S)
    (hinvol : ∀ x ∈ S, f (f x) = x) :
    S.card % 2 = (S.filter (fun x => f x = x)).card % 2 := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hnonfix : ∃ x ∈ S, f x ≠ x
    · rcases hnonfix with ⟨x, hxS, hfx⟩
      let S' := (S.erase x).erase (f x)
      have hfxS : f x ∈ S := hclosed x hxS
      have hfx_in : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx, hfxS⟩
      have hS'card : S'.card + 2 = S.card := by
        have h1 : S'.card = (S.erase x).card - 1 := by
          rw [Finset.card_erase_of_mem hfx_in]
        have h2 : (S.erase x).card = S.card - 1 := by
          rw [Finset.card_erase_of_mem hxS]
        have hge2 : 2 ≤ S.card := by
          have : ({x, f x} : Finset β) ⊆ S := by
            intro y hy; rcases Finset.mem_insert.mp hy with rfl | h
            · exact hxS
            · rw [Finset.mem_singleton.mp h]; exact hfxS
          have := Finset.card_le_card this
          rwa [Finset.card_pair hfx.symm] at this
        omega
      have hclosed' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have h1 := Finset.mem_erase.mp hy
        have h2 := Finset.mem_erase.mp h1.2
        refine Finset.mem_erase.mpr ⟨fun hfyfx => h2.1 ?_, Finset.mem_erase.mpr ⟨fun hfyx => h1.1 ?_, hclosed y h2.2⟩⟩
        · have := congrArg f hfyfx; rwa [hinvol y h2.2, hinvol x hxS] at this
        · have := congrArg f hfyx; rwa [hinvol y h2.2] at this
      have hinvol' : ∀ y ∈ S', f (f y) = y := fun y hy =>
        hinvol y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      have hfix_eq : S'.filter (fun y => f y = y) = S.filter (fun y => f y = y) := by
        ext y
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hyS⟩, hfy⟩; exact ⟨hyS, hfy⟩
        · rintro ⟨hyS, hfy⟩
          refine ⟨⟨fun h1 => hfx ?_, fun h2 => hfx ?_, hyS⟩, hfy⟩
          · have hff : f (f x) = f x := by rw [← h1, hfy]
            rw [hinvol x hxS] at hff; exact hff.symm
          · rw [← h2, hfy]
      have hrec := ih S'.card (by omega) S' hclosed' hinvol' rfl
      rw [hfix_eq] at hrec
      omega
    · push Not at hnonfix
      have hfeq : S.filter (fun x => f x = x) = S := Finset.filter_true_of_mem hnonfix
      rw [hfeq, hcard]

private lemma exists_pair_list {α : Type*} [DecidableEq α] (S : Finset α) (hS : Even S.card) :
    ∃ L : List (α × α),
      (∀ p ∈ L, p.1 ≠ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S) ∧
      (∀ x ∈ S, ∃ p ∈ L, x = p.1 ∨ x = p.2) ∧
      (∀ i j : Fin L.length, i ≠ j → Disjoint ({(L.get i).1, (L.get i).2} : Finset α)
        ({(L.get j).1, (L.get j).2} : Finset α)) ∧
      2 * L.length = S.card := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h0 : S = ∅
    · subst h0; exact ⟨[], by simp, by simp, fun i => i.elim0, by simp at hcard; omega⟩
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      rcases hne with ⟨a, ha⟩
      have hne2 : (S.erase a).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem ha]
        rcases hS with ⟨m, hm⟩
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      rcases hne2 with ⟨b, hb⟩
      have hab : b ≠ a := (Finset.mem_erase.mp hb).1
      have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
      let S' := (S.erase a).erase b
      have hS'card : S'.card + 2 = S.card := by
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
        have h2 : 2 ≤ S.card := by
          have := Finset.card_le_card (show ({a, b} : Finset α) ⊆ S from by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
            · exact ha
            · rw [Finset.mem_singleton.mp h]; exact hbS)
          rwa [Finset.card_pair hab.symm] at this
        omega
      have hS'even : Even S'.card := by
        rcases hS with ⟨m, hm⟩; refine ⟨m - 1, ?_⟩; omega
      rcases ih S'.card (by omega) S' hS'even rfl with ⟨L', hmem', hcov', hdisj', hlen'⟩
      refine ⟨(a, b) :: L', ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hab.symm, ha, hbS⟩
        · rcases hmem' p hp' with ⟨hne, h1, h2⟩
          exact ⟨hne, (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2,
            (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2⟩
      · intro x hx
        by_cases hxa : x = a
        · exact ⟨(a, b), List.mem_cons_self, Or.inl hxa⟩
        · by_cases hxb : x = b
          · exact ⟨(a, b), List.mem_cons_self, Or.inr hxb⟩
          · have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
            rcases hcov' x hx' with ⟨p, hp, hpx⟩
            exact ⟨p, List.mem_cons_of_mem _ hp, hpx⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
          have hp := hmem' (L'.get j') (List.get_mem L' j')
          have h1 := Finset.mem_erase.mp hp.2.1
          have h2 := Finset.mem_erase.mp h1.2
          have h3 := Finset.mem_erase.mp hp.2.2
          have h4 := Finset.mem_erase.mp h3.2
          simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
            List.getElem_cons_zero, List.getElem_cons_succ,
            Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
          rintro x (rfl | rfl) (hx | hx)
          · exact h2.1 hx.symm
          · exact h4.1 hx.symm
          · exact h1.1 hx.symm
          · exact h3.1 hx.symm
        · refine Fin.cases (fun _ => ?_) (fun j' hij' => ?_) j
          · have hp := hmem' (L'.get i') (List.get_mem L' i')
            have h1 := Finset.mem_erase.mp hp.2.1
            have h2 := Finset.mem_erase.mp h1.2
            have h3 := Finset.mem_erase.mp hp.2.2
            have h4 := Finset.mem_erase.mp h3.2
            simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
              List.getElem_cons_zero, List.getElem_cons_succ,
              Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
            rintro x (rfl | rfl) (hx | hx)
            · exact h2.1 hx
            · exact h1.1 hx
            · exact h4.1 hx
            · exact h3.1 hx
          · have hij'' : i' ≠ j' := fun h => hij' (congrArg Fin.succ h)
            simpa only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] using hdisj' i' j' hij''
      · simp only [List.length_cons]; omega

private lemma exists_height_pairing {s m : ℕ} (d : Fin (2 * m) → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    (heven : IsEvenBasis d hd) :
    ∃ (pU pV : Fin m → Fin (2 * m)) (pH : Fin m → Fin s),
      Monotone pH ∧
      (∀ r : Fin m, pU r ≠ pV r) ∧
      (∀ r : Fin m, vecHeight (d (pU r)) (hd (pU r)) = pH r ∧
                    vecHeight (d (pV r)) (hd (pV r)) = pH r) ∧
      (∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
        Disjoint ({pU r₁, pV r₁} : Finset (Fin (2 * m))) ({pU r₂, pV r₂} : Finset (Fin (2 * m)))) ∧
      (∀ x : Fin (2 * m), ∃ r : Fin m, x ∈ ({pU r, pV r} : Finset (Fin (2 * m)))) := by
  let fib : Fin s → Finset (Fin (2 * m)) :=
    fun j => Finset.univ.filter (fun i => vecHeight (d i) (hd i) = j)
  have hfib_pair : ∀ j : Fin s, ∃ L : List (Fin (2 * m) × Fin (2 * m)),
      (∀ p ∈ L, p.1 ≠ p.2 ∧ p.1 ∈ fib j ∧ p.2 ∈ fib j) ∧
      (∀ x ∈ fib j, ∃ p ∈ L, x = p.1 ∨ x = p.2) ∧
      (∀ i₁ i₂ : Fin L.length, i₁ ≠ i₂ →
        Disjoint ({(L.get i₁).1, (L.get i₁).2} : Finset (Fin (2 * m)))
                 ({(L.get i₂).1, (L.get i₂).2} : Finset (Fin (2 * m)))) ∧
      2 * L.length = (fib j).card := fun j => exists_pair_list (fib j) (heven j)
  let Lf : Fin s → List (Fin (2 * m) × Fin (2 * m)) := fun j => (hfib_pair j).choose
  have hLf : ∀ j : Fin s,
      (∀ p ∈ Lf j, p.1 ≠ p.2 ∧ p.1 ∈ fib j ∧ p.2 ∈ fib j) ∧
      (∀ x ∈ fib j, ∃ p ∈ Lf j, x = p.1 ∨ x = p.2) ∧
      (∀ i₁ i₂ : Fin (Lf j).length, i₁ ≠ i₂ →
        Disjoint ({((Lf j).get i₁).1, ((Lf j).get i₁).2} : Finset (Fin (2 * m)))
                 ({((Lf j).get i₂).1, ((Lf j).get i₂).2} : Finset (Fin (2 * m)))) ∧
      2 * (Lf j).length = (fib j).card := fun j => (hfib_pair j).choose_spec
  let allList : List (Fin s × (Fin (2 * m) × Fin (2 * m))) :=
    (List.finRange s).flatMap (fun j => (Lf j).map (fun p => (j, p)))
  have hlen : allList.length = m := by
    have h2len : 2 * allList.length = 2 * m := by
      have h1 : allList.length = ∑ j : Fin s, (Lf j).length := by
        simp only [allList, List.length_flatMap, List.length_map]
        rw [← Fin.sum_univ_def (fun j : Fin s => (Lf j).length)]
      rw [h1, Finset.mul_sum]
      have h2 : ∑ j : Fin s, 2 * (Lf j).length = ∑ j : Fin s, (fib j).card :=
        Finset.sum_congr rfl (fun j _ => (hLf j).2.2.2)
      rw [h2]
      have h3 : ∑ j : Fin s, (fib j).card = (Finset.univ : Finset (Fin (2 * m))).card :=
        (Finset.card_eq_sum_card_fiberwise (f := fun i : Fin (2 * m) => vecHeight (d i) (hd i))
          (fun _ _ => Finset.mem_univ _)).symm
      rw [h3, Finset.card_univ, Fintype.card_fin]
    omega
  let pU : Fin m → Fin (2 * m) := fun r => (allList.get (r.cast hlen.symm)).2.1
  let pV : Fin m → Fin (2 * m) := fun r => (allList.get (r.cast hlen.symm)).2.2
  let pH : Fin m → Fin s := fun r => (allList.get (r.cast hlen.symm)).1
  have hmem_all : ∀ r : Fin m,
      pU r ≠ pV r ∧ pU r ∈ fib (pH r) ∧ pV r ∈ fib (pH r) := by
    intro r
    have hmem := List.get_mem allList (r.cast hlen.symm)
    simp only [allList, List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨j, _, p, hp, hEq⟩
    have hj : pH r = j := congrArg Prod.fst hEq.symm
    have hu : pU r = p.1 := congrArg (fun x => x.2.1) hEq.symm
    have hv : pV r = p.2 := congrArg (fun x => x.2.2) hEq.symm
    rw [hj, hu, hv]
    exact (hLf j).1 p hp
  have hmono : Monotone pH := by
    have hpw : allList.Pairwise (fun x y => x.1 ≤ y.1) := by
      rw [List.pairwise_flatMap]
      refine ⟨fun j _ => ?_, ?_⟩
      · rw [List.pairwise_map]; exact List.pairwise_iff_getElem.mpr (fun _ _ _ _ _ => le_rfl)
      · exact (List.pairwise_lt_finRange s).imp (fun {j₁ j₂} hlt x hx y hy => by
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
          exact le_of_lt hlt)
    intro r₁ r₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp hpw (r₁.cast hlen.symm) (r₂.cast hlen.symm) hlt
  have hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
      Disjoint ({pU r₁, pV r₁} : Finset (Fin (2 * m))) ({pU r₂, pV r₂} : Finset (Fin (2 * m))) := by
    have hpw : allList.Pairwise (fun x y =>
        Disjoint ({x.2.1, x.2.2} : Finset (Fin (2 * m))) ({y.2.1, y.2.2} : Finset (Fin (2 * m)))) := by
      rw [List.pairwise_flatMap]
      refine ⟨fun j _ => ?_, ?_⟩
      · rw [List.pairwise_map]
        rw [List.pairwise_iff_get]
        intro i₁ i₂ hlt
        exact (hLf j).2.2.1 i₁ i₂ (ne_of_lt hlt)
      · exact (List.pairwise_lt_finRange s).imp (fun {j₁ j₂} hlt x hx y hy => by
          rcases List.mem_map.mp hx with ⟨p₁, hp₁, rfl⟩
          rcases List.mem_map.mp hy with ⟨p₂, hp₂, rfl⟩
          have h1 := (hLf j₁).1 p₁ hp₁
          have h2 := (hLf j₂).1 p₂ hp₂
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hz_j1 : vecHeight (d z) (hd z) = j₁ := by
            rcases Finset.mem_insert.mp hz1 with rfl | h
            · exact (Finset.mem_filter.mp h1.2.1).2
            · rw [Finset.mem_singleton.mp h]; exact (Finset.mem_filter.mp h1.2.2).2
          have hz_j2 : vecHeight (d z) (hd z) = j₂ := by
            rcases Finset.mem_insert.mp hz2 with rfl | h
            · exact (Finset.mem_filter.mp h2.2.1).2
            · rw [Finset.mem_singleton.mp h]; exact (Finset.mem_filter.mp h2.2.2).2
          exact ne_of_lt hlt (hz_j1.symm.trans hz_j2))
    intro r₁ r₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_get.mp hpw (r₁.cast hlen.symm) (r₂.cast hlen.symm) hlt
    · exact (List.pairwise_iff_get.mp hpw (r₂.cast hlen.symm) (r₁.cast hlen.symm) hgt).symm
  have hcov : ∀ x : Fin (2 * m), ∃ r : Fin m, x ∈ ({pU r, pV r} : Finset (Fin (2 * m))) := by
    intro x
    let j := vecHeight (d x) (hd x)
    have hxj : x ∈ fib j := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
    rcases (hLf j).2.1 x hxj with ⟨p, hp, hpx⟩
    have hmem : (j, p) ∈ allList := by
      simp only [allList, List.mem_flatMap, List.mem_map]
      exact ⟨j, List.mem_finRange j, p, hp, rfl⟩
    rcases List.mem_iff_get.mp hmem with ⟨idx, hidx⟩
    refine ⟨idx.cast hlen, ?_⟩
    have hEq : allList.get ((idx.cast hlen).cast hlen.symm) = (j, p) := by simpa using hidx
    simp only [pU, pV, hEq, Finset.mem_insert, Finset.mem_singleton]
    exact hpx
  refine ⟨pU, pV, pH, hmono, fun r => (hmem_all r).1, fun r => ?_, hdisj, hcov⟩
  exact ⟨(Finset.mem_filter.mp (hmem_all r).2.1).2, (Finset.mem_filter.mp (hmem_all r).2.2).2⟩

private lemma zz1w {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : β → Finset α) (hP_card : ∀ r, (P r).card = 2)
    (hP_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂)) :
    ∀ (k : ℕ) (D : Finset β) (N : Finset (Finset α)),
      IsTree (k + 1) (D.biUnion P) N → (∀ r ∈ D, P r ∈ N) →
      IsTree k D ((N.filter (fun C => 2 ≤ C.card)).image (fun C => D.filter (fun r => P r ⊆ C)))
  | 0, D, N, hN, hPmem => by
    have hDcard : D.card = 1 := by
      have hbi : (D.biUnion P).card = 2 * D.card := by
        rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hP_disj r₁ r₂ hne)]
        rw [Finset.sum_congr rfl (fun r _ => hP_card r), Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 := (IsTree.card_eq hN)
      rw [hbi] at h2; omega
    refine ⟨hDcard, ?_⟩
    rcases Finset.card_eq_one.mp hDcard with ⟨r₀, rfl⟩
    have hroot : ({r₀} : Finset β).biUnion P = P r₀ := by simp
    rw [hroot] at hN
    ext E
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨C, ⟨hCN, hC2⟩, rfl⟩
      have hCsub : C ⊆ P r₀ := IsTree.subset_root hN C hCN
      have hCeq : C = P r₀ := Finset.eq_of_subset_of_card_le hCsub (by rw [hP_card r₀]; exact hC2)
      subst hCeq
      ext r; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact subset_rfl
    · rintro rfl
      refine ⟨P r₀, ⟨(IsTree.root_mem hN), by rw [hP_card r₀]⟩, ?_⟩
      ext r; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact subset_rfl
  | k + 1, D, N, hN, hPmem => by
    rcases hN with ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h1, h2, rfl⟩
    have htree : IsTree (k + 2) (D.biUnion P) (insert (D.biUnion P) (N₁ ∪ N₂)) :=
      ⟨A₁, A₂, N₁, N₂, hdisj, hunion, h1, h2, rfl⟩
    let D₁ := D.filter (fun r => P r ⊆ A₁)
    let D₂ := D.filter (fun r => P r ⊆ A₂)
    have hsplit_r : ∀ r ∈ D, P r ⊆ A₁ ∨ P r ⊆ A₂ := by
      intro r hr
      have hPrN : P r ∈ insert (D.biUnion P) (N₁ ∪ N₂) := hPmem r hr
      have hA1N : A₁ ∈ insert (D.biUnion P) (N₁ ∪ N₂) :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (IsTree.root_mem h1))
      have hA2N : A₂ ∈ insert (D.biUnion P) (N₁ ∪ N₂) :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (IsTree.root_mem h2))
      have h2le1 : (P r).card ≤ A₁.card := by
        rw [hP_card r, (IsTree.card_eq h1), pow_succ']; have := Nat.one_le_pow k 2 (by norm_num); omega
      have h2le2 : (P r).card ≤ A₂.card := by
        rw [hP_card r, (IsTree.card_eq h2), pow_succ']; have := Nat.one_le_pow k 2 (by norm_num); omega
      rcases Finset.card_pos.mp (by rw [hP_card r]; omega : 0 < (P r).card) with ⟨x, hx⟩
      have hxA : x ∈ A₁ ∪ A₂ := by
        rw [hunion]; exact Finset.mem_biUnion.mpr ⟨r, hr, hx⟩
      rcases Finset.mem_union.mp hxA with hx1 | hx2
      · exact Or.inl (IsTree.zz03 htree hPrN hA1N hx hx1 h2le1)
      · exact Or.inr (IsTree.zz03 htree hPrN hA2N hx hx2 h2le2)
    have hDdisj : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]; intro r h1r h2r
      rcases Finset.card_pos.mp (by rw [hP_card r]; omega : 0 < (P r).card) with ⟨x, hx⟩
      exact Finset.disjoint_left.mp hdisj
        ((Finset.mem_filter.mp h1r).2 hx) ((Finset.mem_filter.mp h2r).2 hx)
    have hDunion : D₁ ∪ D₂ = D := by
      ext r; simp only [D₁, D₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
      · intro hr; rcases hsplit_r r hr with h | h
        · exact Or.inl ⟨hr, h⟩
        · exact Or.inr ⟨hr, h⟩
    have hA1_eq : D₁.biUnion P = A₁ := by
      ext x; simp only [Finset.mem_biUnion, D₁, Finset.mem_filter]
      constructor
      · rintro ⟨r, ⟨_, hsub⟩, hx⟩; exact hsub hx
      · intro hx1
        have hxU : x ∈ D.biUnion P := by rw [← hunion]; exact Finset.mem_union_left _ hx1
        rcases Finset.mem_biUnion.mp hxU with ⟨r, hr, hxr⟩
        rcases hsplit_r r hr with hsub1 | hsub2
        · exact ⟨r, ⟨hr, hsub1⟩, hxr⟩
        · exact absurd (hsub2 hxr) (Finset.disjoint_left.mp hdisj hx1)
    have hA2_eq : D₂.biUnion P = A₂ := by
      ext x; simp only [Finset.mem_biUnion, D₂, Finset.mem_filter]
      constructor
      · rintro ⟨r, ⟨_, hsub⟩, hx⟩; exact hsub hx
      · intro hx2
        have hxU : x ∈ D.biUnion P := by rw [← hunion]; exact Finset.mem_union_right _ hx2
        rcases Finset.mem_biUnion.mp hxU with ⟨r, hr, hxr⟩
        rcases hsplit_r r hr with hsub1 | hsub2
        · exact absurd (hsub1 hxr) (Finset.disjoint_right.mp hdisj hx2)
        · exact ⟨r, ⟨hr, hsub2⟩, hxr⟩
    have hP1 : ∀ r ∈ D₁, P r ∈ N₁ := by
      intro r hr
      have hrD := (Finset.mem_filter.mp hr).1
      have hsub := (Finset.mem_filter.mp hr).2
      have hfilt := IsTree.zz0i hdisj hunion h1 h2
      rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hPmem r hrD, hsub⟩
    have hP2 : ∀ r ∈ D₂, P r ∈ N₂ := by
      intro r hr
      have hrD := (Finset.mem_filter.mp hr).1
      have hsub := (Finset.mem_filter.mp hr).2
      have hfilt := IsTree.zz0i hdisj.symm (by rw [Finset.union_comm, hunion]) h2 h1
      rw [Finset.union_comm N₂ N₁] at hfilt
      rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hPmem r hrD, hsub⟩
    have hT1 := zz1w P hP_card hP_disj k D₁ N₁ (hA1_eq.symm ▸ h1) hP1
    have hT2 := zz1w P hP_card hP_disj k D₂ N₂ (hA2_eq.symm ▸ h2) hP2
    refine ⟨D₁, D₂, _, _, hDdisj, hDunion, hT1, hT2, ?_⟩
    ext E
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨C, ⟨rfl | hC1 | hC2, hC2le⟩, rfl⟩
      · left; ext r; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hr x hx; exact Finset.mem_biUnion.mpr ⟨r, hr, hx⟩
      · right; left
        refine ⟨C, ⟨hC1, hC2le⟩, ?_⟩
        ext r; simp only [D₁, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hr, _⟩, hsub⟩; exact ⟨hr, hsub⟩
        · rintro ⟨hr, hsub⟩; exact ⟨⟨hr, hsub.trans (IsTree.subset_root h1 C hC1)⟩, hsub⟩
      · right; right
        refine ⟨C, ⟨hC2, hC2le⟩, ?_⟩
        ext r; simp only [D₂, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hr, _⟩, hsub⟩; exact ⟨hr, hsub⟩
        · rintro ⟨hr, hsub⟩; exact ⟨⟨hr, hsub.trans (IsTree.subset_root h2 C hC2)⟩, hsub⟩
    · rintro (hEqE | ⟨C, ⟨hC1, hC2le⟩, rfl⟩ | ⟨C, ⟨hC2, hC2le⟩, rfl⟩)
      · subst hEqE
        refine ⟨E.biUnion P, ⟨Or.inl rfl, ?_⟩, ?_⟩
        · rw [(IsTree.card_eq htree), pow_succ', pow_succ']; have := Nat.one_le_pow k 2 (by norm_num); omega
        · ext r; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hr x hx; exact Finset.mem_biUnion.mpr ⟨r, hr, hx⟩
      · refine ⟨C, ⟨Or.inr (Or.inl hC1), hC2le⟩, ?_⟩
        ext r; simp only [D₁, Finset.mem_filter]
        constructor
        · rintro ⟨hr, hsub⟩; exact ⟨⟨hr, hsub.trans (IsTree.subset_root h1 C hC1)⟩, hsub⟩
        · rintro ⟨⟨hr, _⟩, hsub⟩; exact ⟨hr, hsub⟩
      · refine ⟨C, ⟨Or.inr (Or.inr hC2), hC2le⟩, ?_⟩
        ext r; simp only [D₂, Finset.mem_filter]
        constructor
        · rintro ⟨hr, hsub⟩; exact ⟨⟨hr, hsub.trans (IsTree.subset_root h2 C hC2)⟩, hsub⟩
        · rintro ⟨⟨hr, _⟩, hsub⟩; exact ⟨hr, hsub⟩

private lemma zz2d {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : β → Finset α) (hP_card : ∀ r, (P r).card = 2)
    (hP_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂)) :
    ∀ (k : ℕ) (D : Finset β) (M : Finset (Finset β)),
      IsTree k D M →
      IsTree (k + 1) (D.biUnion P)
        ((M.image (fun E => E.biUnion P)) ∪ (D.biUnion P).image (fun x => {x})) ∧
      (∀ r ∈ D, P r ∈ (M.image (fun E => E.biUnion P)) ∪ (D.biUnion P).image (fun x => {x}))
  | 0, D, M, hM => by
    rcases Finset.card_eq_one.mp hM.1 with ⟨r₀, rfl⟩
    have hM_eq : M = {{r₀}} := hM.2
    rcases Finset.card_eq_two.mp (hP_card r₀) with ⟨a, b, hab, hPr⟩
    have hbi : ({r₀} : Finset β).biUnion P = {a, b} := by simp [hPr]
    have hN_eq : (M.image (fun E => E.biUnion P)) ∪ (({r₀} : Finset β).biUnion P).image (fun x => {x}) =
        insert ({a, b} : Finset α) ({{a}} ∪ {{b}}) := by
      rw [hM_eq, hbi]
      ext C; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
        Finset.mem_insert]
      constructor
      · rintro (⟨_, rfl, rfl⟩ | ⟨x, rfl | rfl, rfl⟩)
        · left; simp [hPr]
        · right; left; rfl
        · right; right; rfl
      · rintro (rfl | rfl | rfl)
        · left; exact ⟨{r₀}, rfl, by simp [hPr]⟩
        · right; exact ⟨a, Or.inl rfl, rfl⟩
        · right; exact ⟨b, Or.inr rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hN_eq, hbi]
      exact ⟨{a}, {b}, {{a}}, {{b}}, Finset.disjoint_singleton.mpr hab,
        by ext x; simp, ⟨by simp, rfl⟩, ⟨by simp, rfl⟩, rfl⟩
    · intro r hr
      rw [Finset.mem_singleton.mp hr]
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨{r₀}, (IsTree.root_mem hM), by simp⟩
  | k + 1, D, M, hM => by
    rcases hM with ⟨D₁, D₂, M₁, M₂, hDdisj, hDunion, hM1, hM2, rfl⟩
    have h1 := zz2d P hP_card hP_disj k D₁ M₁ hM1
    have h2 := zz2d P hP_card hP_disj k D₂ M₂ hM2
    have hPdisj : Disjoint (D₁.biUnion P) (D₂.biUnion P) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨r₁, hr₁, hxr₁⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨r₂, hr₂, hxr₂⟩
      have hne : r₁ ≠ r₂ := fun h => Finset.disjoint_left.mp hDdisj hr₁ (h ▸ hr₂)
      exact Finset.disjoint_left.mp (hP_disj r₁ r₂ hne) hxr₁ hxr₂
    have hPunion : D₁.biUnion P ∪ D₂.biUnion P = D.biUnion P := by
      rw [← hDunion, Finset.union_biUnion]
    have hset : ((insert D (M₁ ∪ M₂)).image (fun E => E.biUnion P)) ∪
          (D.biUnion P).image (fun x => {x}) =
        insert (D.biUnion P)
          (((M₁.image (fun E => E.biUnion P)) ∪ (D₁.biUnion P).image (fun x => {x})) ∪
           ((M₂.image (fun E => E.biUnion P)) ∪ (D₂.biUnion P).image (fun x => {x}))) := by
      rw [Finset.image_insert, Finset.image_union, ← hPunion, Finset.image_union]
      ext C; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    refine ⟨?_, ?_⟩
    · rw [hset]
      exact ⟨D₁.biUnion P, D₂.biUnion P, _, _, hPdisj, hPunion, h1.1, h2.1, rfl⟩
    · intro r hr
      rw [hset]
      rw [← hDunion] at hr
      rcases Finset.mem_union.mp hr with hr1 | hr2
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (h1.2 r hr1))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (h2.2 r hr2))

theorem zz25 {s : ℕ} (hs : 2 ≤ s)
    (d : Fin (2 ^ (s - 1)) → BinarySpace s) (hd : ∀ i, d i ≠ 0) (heven : IsEvenBasis d hd) :
    Odd (goodTreesOn (bClass (by omega : 1 ≤ s) d hd) (s - 1) Finset.univ).card := by
  let b := bClass (by omega : 1 ≤ s) d hd
  let m : ℕ := 2 ^ (s - 2)
  have hM : 2 ^ (s - 1) = 2 * m := by
    simp only [m]; rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
  let eM : Fin (2 * m) ≃ Fin (2 ^ (s - 1)) := finCongr hM.symm
  have heven' : IsEvenBasis (fun i => d (eM i)) (fun i => hd (eM i)) := by
    intro j
    have hcard_eq : (Finset.univ.filter (fun i : Fin (2 * m) =>
          vecHeight (d (eM i)) (hd (eM i)) = j)).card =
        (Finset.univ.filter (fun i : Fin (2 ^ (s - 1)) => vecHeight (d i) (hd i) = j)).card := by
      refine Finset.card_bij (fun i _ => eM i)
        (fun i hi => by simpa using hi)
        (fun _ _ _ _ h => eM.injective h)
        (fun i hi => ⟨eM.symm i, by simpa using hi, by simp⟩)
    rw [hcard_eq]; exact heven j
  rcases exists_height_pairing (fun i => d (eM i)) (fun i => hd (eM i)) heven'
    with ⟨pU', pV', pH, hpH_mono, hpUV_ne', hpH_eq', hP_disj', hP_cov'⟩
  let pU : Fin m → Fin (2 ^ (s - 1)) := fun r => eM (pU' r)
  let pV : Fin m → Fin (2 ^ (s - 1)) := fun r => eM (pV' r)
  let P : Fin m → Finset (Fin (2 ^ (s - 1))) := fun r => {pU r, pV r}
  have hpUV_ne : ∀ r, pU r ≠ pV r := fun r h => hpUV_ne' r (eM.injective h)
  have hpH_eq : ∀ r, vecHeight (d (pU r)) (hd (pU r)) = pH r ∧
                     vecHeight (d (pV r)) (hd (pV r)) = pH r := hpH_eq'
  have hP_card : ∀ r, (P r).card = 2 := fun r => Finset.card_pair (hpUV_ne r)
  have hP_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : eM.symm x ∈ ({pU' r₁, pV' r₁} : Finset (Fin (2 * m))) := by
      rcases Finset.mem_insert.mp hx1 with rfl | h
      · simp [pU]
      · rw [Finset.mem_singleton.mp h]; simp [pV]
    have h2 : eM.symm x ∈ ({pU' r₂, pV' r₂} : Finset (Fin (2 * m))) := by
      rcases Finset.mem_insert.mp hx2 with rfl | h
      · simp [pU]
      · rw [Finset.mem_singleton.mp h]; simp [pV]
    exact Finset.disjoint_left.mp (hP_disj' r₁ r₂ hne) h1 h2
  have hP_cov : ∀ x : Fin (2 ^ (s - 1)), ∃ r : Fin m, x ∈ P r := by
    intro x
    rcases hP_cov' (eM.symm x) with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rcases Finset.mem_insert.mp hr with h | h
    · have hx : x = pU r := by simpa [pU] using congrArg eM h
      rw [hx]; exact Finset.mem_insert_self _ _
    · have hx : x = pV r := by simpa [pV] using congrArg eM (Finset.mem_singleton.mp h)
      rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let Gset : ℕ → Finset (Finset (Finset (Fin (2 ^ (s - 1))))) := fun ℓ =>
    (goodTreesOn b (s - 1) Finset.univ).filter (fun N => ∀ r : Fin m, r.1 < ℓ → P r ∈ N)
  
  have hstep : ∀ (ℓ : ℕ) (hℓ : ℓ < m), (Gset ℓ).card % 2 = (Gset (ℓ + 1)).card % 2 := by
    intro ℓ hℓ
    let r₀ : Fin m := ⟨ℓ, hℓ⟩
    let u := pU r₀
    let v := pV r₀
    have huv : u ≠ v := hpUV_ne r₀
    have huv_h : vecHeight (d u) (hd u) = vecHeight (d v) (hd v) :=
      (hpH_eq r₀).1.trans (hpH_eq r₀).2.symm
    let j := vecHeight (d u) (hd u)
    have hj_eq : j = pH r₀ := (hpH_eq r₀).1
    let δ := d u + d v
    have h52 := lemma_5_2 (by omega : 1 ≤ s) d hd huv_h
    have hb_uv : b u + b v = (δ, 0) := h52.2.1
    have hsymp_ge : ∀ i, j ≤ vecHeight (d i) (hd i) → symp (δ, 0) (b i) = 0 := h52.2.2.1
    have hsymp_pair : ∀ i i', vecHeight (d i) (hd i) = vecHeight (d i') (hd i') →
        symp (δ, 0) (b i + b i') = 0 := h52.2.2.2.1
    let τ : Equiv.Perm (Fin (2 ^ (s - 1))) := Equiv.swap u v
    have hτ_invol : ∀ x, τ (τ x) = x := fun x => Equiv.swap_apply_self u v x
    have hclosed : ∀ N ∈ Gset ℓ, mapTree τ N ∈ Gset ℓ := by
      intro N hN
      simp only [Gset, goodTreesOn, Finset.mem_filter, mem_treesOn_iff] at hN ⊢
      rcases hN with ⟨⟨hNtree, hNgood⟩, hNch⟩
      have hTτ : IsTree (s - 1) Finset.univ (mapTree τ N) := zz27 τ hNtree
      
      have heq52 : ∀ C ∈ N, (2 ≤ C.card ∨ (∃ i, C = {i} ∧ j ≤ vecHeight (d i) (hd i))) →
          symp (δ, 0) (bSum b C) = 0 := by
        intro C hCN hcond
        rcases hcond with hC2 | ⟨i, rfl, hi⟩
        · let Clow := C.filter (fun i => vecHeight (d i) (hd i) < j)
          let Chigh := C.filter (fun i => j ≤ vecHeight (d i) (hd i))
          have hCsplit : C = Clow ∪ Chigh := by
            ext i; simp only [Clow, Chigh, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hi; rcases lt_or_ge (vecHeight (d i) (hd i)) j with h | h
              · exact Or.inl ⟨hi, h⟩
              · exact Or.inr ⟨hi, h⟩
            · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
          have hCdisj : Disjoint Clow Chigh :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => not_lt_of_ge h2 h1)
          rw [hCsplit, bSum_union b hCdisj, zz0s]
          have hhigh0 : symp (δ, 0) (bSum b Chigh) = 0 := by
            rw [symp_bSum_right]
            exact Finset.sum_eq_zero (fun i hi => hsymp_ge i (Finset.mem_filter.mp hi).2)
          have hlow0 : symp (δ, 0) (bSum b Clow) = 0 := by
            let Rlow := (Finset.univ : Finset (Fin m)).filter (fun r => pH r < j ∧ P r ⊆ C)
            have hClow_eq : Clow = Rlow.biUnion P := by
              ext x
              simp only [Clow, Rlow, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hxC, hxj⟩
                rcases hP_cov x with ⟨r, hxr⟩
                have hrh : pH r = vecHeight (d x) (hd x) := by
                  rcases Finset.mem_insert.mp hxr with rfl | h
                  · exact (hpH_eq r).1.symm
                  · rw [Finset.mem_singleton.mp h]; exact (hpH_eq r).2.symm
                have hrlt : r.1 < ℓ := by
                  by_contra hge; push Not at hge
                  have hle : pH r₀ ≤ pH r := hpH_mono (Fin.le_def.mpr hge)
                  rw [← hj_eq, hrh] at hle
                  exact not_lt_of_ge hle hxj
                have hPrN : P r ∈ N := hNch r hrlt
                have hPrSub : P r ⊆ C :=
                  IsTree.zz03 hNtree hPrN hCN hxr hxC (by rw [hP_card r]; exact hC2)
                exact ⟨r, ⟨hrh.symm ▸ hxj, hPrSub⟩, hxr⟩
              · rintro ⟨r, ⟨hrj, hPrSub⟩, hxr⟩
                have hPr_eq : vecHeight (d x) (hd x) = pH r := by
                  rcases Finset.mem_insert.mp hxr with rfl | h
                  · exact (hpH_eq r).1
                  · rw [Finset.mem_singleton.mp h]; exact (hpH_eq r).2
                exact ⟨hPrSub hxr, hPr_eq.symm ▸ hrj⟩
            rw [hClow_eq, symp_bSum_right,
              Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hP_disj r₁ r₂ hne)]
            refine Finset.sum_eq_zero (fun r _ => ?_)
            simp only [P, Finset.sum_pair (hpUV_ne r)]
            rw [← zz0s]
            exact hsymp_pair (pU r) (pV r) ((hpH_eq r).1.trans (hpH_eq r).2.symm)
          rw [hlow0, hhigh0, add_zero]
        · rw [zz24]; exact hsymp_ge i hi
      have hb_shift : ∀ C : Finset (Fin (2 ^ (s - 1))),
          bSum b (C.image τ) = bSum b C ∨ bSum b (C.image τ) = bSum b C + (δ, 0) := by
        intro C
        by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
        · left
          have hfix : C.image τ = C := by
            ext x; simp only [Finset.mem_image]
            constructor
            · rintro ⟨y, hy, rfl⟩
              by_cases h1 : y = u
              · subst h1; simpa [τ] using hvC
              · by_cases h2 : y = v
                · subst h2; simpa [τ] using huC
                · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
            · intro hx
              refine ⟨τ x, ?_, hτ_invol x⟩
              by_cases h1 : x = u
              · subst h1; simpa [τ] using hvC
              · by_cases h2 : x = v
                · subst h2; simpa [τ] using huC
                · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
          rw [hfix]
        · right
          have hCimg : C.image τ = insert v (C.erase u) := by
            ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨y, hy, rfl⟩
              by_cases h1 : y = u
              · subst h1; left; simp [τ]
              · have h2 : y ≠ v := fun h => hvC (h ▸ hy)
                right; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨h1, hy⟩
            · rintro (rfl | ⟨hxu, hxC⟩)
              · exact ⟨u, huC, by simp [τ]⟩
              · have hxv : x ≠ v := fun h => hvC (h ▸ hxC)
                exact ⟨x, hxC, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
          have hv_not_er : v ∉ C.erase u := fun h => hvC (Finset.mem_erase.mp h).2
          rw [hCimg, bSum, Finset.sum_insert hv_not_er, ← hb_uv]
          have hCu : bSum b C = b u + ∑ x ∈ C.erase u, b x := by
            simp only [bSum, Finset.add_sum_erase C b huC]
          rw [hCu]
          apply Prod.ext
          · simp only [Prod.fst_add]; ext k; simp only [Pi.add_apply]
            have h0 := zz05 ((b u).1 k)
            calc (b v).1 k + (∑ x ∈ C.erase u, b x).1 k
                = ((b u).1 k + (b u).1 k) + (b v).1 k + (∑ x ∈ C.erase u, b x).1 k := by rw [h0, zero_add]
              _ = (b u).1 k + (∑ x ∈ C.erase u, b x).1 k + ((b u).1 k + (b v).1 k) := by ring
          · simp only [Prod.snd_add]; ext k; simp only [Pi.add_apply]
            have h0 := zz05 ((b u).2 k)
            calc (b v).2 k + (∑ x ∈ C.erase u, b x).2 k
                = ((b u).2 k + (b u).2 k) + (b v).2 k + (∑ x ∈ C.erase u, b x).2 k := by rw [h0, zero_add]
              _ = (b u).2 k + (∑ x ∈ C.erase u, b x).2 k + ((b u).2 k + (b v).2 k) := by ring
        · right
          have hCimg : C.image τ = insert u (C.erase v) := by
            ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨y, hy, rfl⟩
              by_cases h2 : y = v
              · subst h2; left; simp [τ]
              · have h1 : y ≠ u := fun h => huC (h ▸ hy)
                right; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨h2, hy⟩
            · rintro (rfl | ⟨hxv, hxC⟩)
              · exact ⟨v, hvC, by simp [τ]⟩
              · have hxu : x ≠ u := fun h => huC (h ▸ hxC)
                exact ⟨x, hxC, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
          have hu_not_er : u ∉ C.erase v := fun h => huC (Finset.mem_erase.mp h).2
          rw [hCimg, bSum, Finset.sum_insert hu_not_er, ← hb_uv]
          have hCv : bSum b C = b v + ∑ x ∈ C.erase v, b x := by
            simp only [bSum, Finset.add_sum_erase C b hvC]
          rw [hCv]
          apply Prod.ext
          · simp only [Prod.fst_add]; ext k; simp only [Pi.add_apply]
            have h0 := zz05 ((b v).1 k)
            calc (b u).1 k + (∑ x ∈ C.erase v, b x).1 k
                = ((b v).1 k + (b v).1 k) + (b u).1 k + (∑ x ∈ C.erase v, b x).1 k := by rw [h0, zero_add]
              _ = (b v).1 k + (∑ x ∈ C.erase v, b x).1 k + ((b u).1 k + (b v).1 k) := by ring
          · simp only [Prod.snd_add]; ext k; simp only [Pi.add_apply]
            have h0 := zz05 ((b v).2 k)
            calc (b u).2 k + (∑ x ∈ C.erase v, b x).2 k
                = ((b v).2 k + (b v).2 k) + (b u).2 k + (∑ x ∈ C.erase v, b x).2 k := by rw [h0, zero_add]
              _ = (b v).2 k + (∑ x ∈ C.erase v, b x).2 k + ((b u).2 k + (b v).2 k) := by ring
        · left
          have hfix : C.image τ = C := by
            ext x; simp only [Finset.mem_image]
            constructor
            · rintro ⟨y, hy, rfl⟩
              have h1 : y ≠ u := fun h => huC (h ▸ hy)
              have h2 : y ≠ v := fun h => hvC (h ▸ hy)
              rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
            · intro hx
              have h1 : x ≠ u := fun h => huC (h ▸ hx)
              have h2 : x ≠ v := fun h => hvC (h ▸ hx)
              exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne h1 h2⟩
          rw [hfix]
      
      refine ⟨⟨hTτ, ?_⟩, ?_⟩
      · intro D₁ hD₁ D₂ hD₂ hDdisj hDcard hDunion
        rcases Finset.mem_image.mp hD₁ with ⟨C₁, hC₁N, rfl⟩
        rcases Finset.mem_image.mp hD₂ with ⟨C₂, hC₂N, rfl⟩
        have hCdisj : Disjoint C₁ C₂ := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact Finset.disjoint_left.mp hDdisj (Finset.mem_image_of_mem τ hx1)
            (Finset.mem_image_of_mem τ hx2)
        have hCcard : C₁.card = C₂.card := by
          simpa only [Finset.card_image_of_injective _ τ.injective] using hDcard
        have hCunion : C₁ ∪ C₂ ∈ N := by
          rcases Finset.mem_image.mp hDunion with ⟨C, hCN, hCeq⟩
          have hinv : C₁ ∪ C₂ = C := by
            have h1 := congrArg (fun E => E.image τ) hCeq
            have hinv' : ∀ E : Finset (Fin (2 ^ (s - 1))), (E.image τ).image τ = E := fun E => by
              ext x; simp only [Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [hτ_invol] using hy
              · intro hx; exact ⟨τ x, ⟨x, hx, rfl⟩, hτ_invol x⟩
            rw [Finset.image_union] at h1
            simpa only [hinv'] using h1.symm
          rwa [hinv]
        have hgoodC : symp (bSum b C₁) (bSum b C₂) = 0 := hNgood C₁ hC₁N C₂ hC₂N hCdisj hCcard hCunion
        
        have hsib_ok : ∀ {X Y : Finset (Fin (2 ^ (s - 1)))},
            X ∈ N → Y ∈ N → Disjoint X Y → X.card = Y.card → X ∪ Y ∈ N →
            bSum b (X.image τ) ≠ bSum b X → symp (δ, 0) (bSum b Y) = 0 := by
          intro X Y hXN hYN hXYd hXYc hXYu hshift
          refine heq52 Y hYN ?_
          rcases IsTree.card_pow_le hNtree Y hYN with ⟨my, _, hmyc⟩
          cases my with
          | zero =>
            right
            rw [pow_zero] at hmyc
            rcases Finset.card_eq_one.mp hmyc with ⟨i, rfl⟩
            refine ⟨i, rfl, ?_⟩
            by_contra hlt; push Not at hlt
            rcases hP_cov i with ⟨r, hir⟩
            have hrh : pH r = vecHeight (d i) (hd i) := by
              rcases Finset.mem_insert.mp hir with rfl | h
              · exact (hpH_eq r).1.symm
              · rw [Finset.mem_singleton.mp h]; exact (hpH_eq r).2.symm
            have hrlt : r.1 < ℓ := by
              by_contra hge; push Not at hge
              have hle : pH r₀ ≤ pH r := hpH_mono (Fin.le_def.mpr hge)
              rw [← hj_eq, hrh] at hle
              exact not_lt_of_ge hle hlt
            have hPrN : P r ∈ N := hNch r hrlt
            have hXY2 : (X ∪ {i}).card = 2 := by
              rw [Finset.card_union_of_disjoint hXYd, hXYc, Finset.card_singleton]
            have hXY_eq_Pr : X ∪ {i} = P r :=
              IsTree.zz0u hNtree hXYu hPrN
                (Finset.mem_union_right _ (Finset.mem_singleton_self i)) hir
                (by rw [hXY2, hP_card r])
            have hXsub : X ⊆ P r := hXY_eq_Pr ▸ Finset.subset_union_left
            have hrne0 : r₀ ≠ r := fun h => by
              have hval : r₀.val = r.val := congrArg Fin.val h
              simp only [r₀] at hval; omega
            have hu_not : u ∉ P r := Finset.disjoint_left.mp (hP_disj r₀ r hrne0)
              (Finset.mem_insert_self u {v})
            have hv_not : v ∉ P r := Finset.disjoint_left.mp (hP_disj r₀ r hrne0)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
            have hXfix : X.image τ = X := by
              ext x; simp only [Finset.mem_image]
              constructor
              · rintro ⟨y, hy, rfl⟩
                have hyu : y ≠ u := fun h => hu_not (hXsub (h ▸ hy))
                have hyv : y ≠ v := fun h => hv_not (hXsub (h ▸ hy))
                rwa [Equiv.swap_apply_of_ne_of_ne hyu hyv]
              · intro hx
                have hxu : x ≠ u := fun h => hu_not (hXsub (h ▸ hx))
                have hxv : x ≠ v := fun h => hv_not (hXsub (h ▸ hx))
                exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
            exact hshift (by rw [hXfix])
          | succ my' =>
            left; rw [hmyc, pow_succ']; have := Nat.one_le_pow my' 2 (by norm_num); omega
        by_cases h1eq : bSum b (C₁.image τ) = bSum b C₁
        · by_cases h2eq : bSum b (C₂.image τ) = bSum b C₂
          · rw [h1eq, h2eq, hgoodC]
          · have h2s : bSum b (C₂.image τ) = bSum b C₂ + (δ, 0) := (hb_shift C₂).resolve_left h2eq
            have h0 := hsib_ok hC₂N hC₁N hCdisj.symm hCcard.symm
              (by rw [Finset.union_comm]; exact hCunion) h2eq
            rw [h1eq, h2s, zz0s, hgoodC, zero_add, symp_symm, h0]
        · have h1s : bSum b (C₁.image τ) = bSum b C₁ + (δ, 0) := (hb_shift C₁).resolve_left h1eq
          have h01 := hsib_ok hC₁N hC₂N hCdisj hCcard hCunion h1eq
          by_cases h2eq : bSum b (C₂.image τ) = bSum b C₂
          · rw [h1s, h2eq, zz2c, hgoodC, h01, add_zero]
          · have h2s : bSum b (C₂.image τ) = bSum b C₂ + (δ, 0) := (hb_shift C₂).resolve_left h2eq
            have h02 := hsib_ok hC₂N hC₁N hCdisj.symm hCcard.symm
              (by rw [Finset.union_comm]; exact hCunion) h2eq
            rw [h1s, h2s, zz2c, zz0s, zz0s,
              hgoodC, symp_symm (bSum b C₁) (δ, 0), h02, h01, symp_self]
            decide
      · intro r hr
        have hrne : r ≠ r₀ := fun h => by
          have hval : r.val = r₀.val := congrArg Fin.val h
          simp only [r₀] at hval; omega
        have hu_not : u ∉ P r := Finset.disjoint_left.mp (hP_disj r₀ r hrne.symm)
          (Finset.mem_insert_self u {v})
        have hv_not : v ∉ P r := Finset.disjoint_left.mp (hP_disj r₀ r hrne.symm)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        have hPr_fix : (P r).image τ = P r := by
          ext x; simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hyu : y ≠ u := fun h => hu_not (h ▸ hy)
            have hyv : y ≠ v := fun h => hv_not (h ▸ hy)
            rwa [Equiv.swap_apply_of_ne_of_ne hyu hyv]
          · intro hx
            have hxu : x ≠ u := fun h => hu_not (h ▸ hx)
            have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
            exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
        rw [← hPr_fix]
        exact Finset.mem_image_of_mem _ (hNch r hr)
    have hfix_set : (Gset ℓ).filter (fun N => mapTree τ N = N) = Gset (ℓ + 1) := by
      ext N
      simp only [Gset, goodTreesOn, Finset.mem_filter, mem_treesOn_iff]
      constructor
      · rintro ⟨⟨⟨hNtree, hNgood⟩, hNch⟩, hfix⟩
        have hP0 : P r₀ ∈ N := (zz1u (by omega : 1 ≤ s - 1) hNtree huv).mp hfix
        refine ⟨⟨hNtree, hNgood⟩, fun r hr => ?_⟩
        by_cases hlt : r.1 < ℓ
        · exact hNch r hlt
        · have heq : r = r₀ := Fin.ext (by simp only [r₀]; omega)
          rw [heq]; exact hP0
      · rintro ⟨⟨hNtree, hNgood⟩, hNch⟩
        refine ⟨⟨⟨hNtree, hNgood⟩, fun r hr => hNch r (by omega)⟩, ?_⟩
        exact (zz1u (by omega : 1 ≤ s - 1) hNtree huv).mpr
          (hNch r₀ (by simp only [r₀]; omega))
    rw [← hfix_set]
    exact zz1k (Gset ℓ) (mapTree τ) hclosed
      (fun N _ => mapTree_invol hτ_invol N)
  
  have hchain : ∀ k ≤ m, (Gset 0).card % 2 = (Gset k).card % 2 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [ih (by omega), hstep k (by omega)]
  
  have hGset_m_eq : Gset m = (treesOn (s - 1) Finset.univ).filter (fun N => ∀ r : Fin m, P r ∈ N) := by
    ext N
    simp only [Gset, goodTreesOn, Finset.mem_filter, mem_treesOn_iff]
    constructor
    · rintro ⟨⟨hT, _⟩, hP⟩; exact ⟨hT, fun r => hP r r.2⟩
    · rintro ⟨hT, hP⟩
      refine ⟨⟨hT, ?_⟩, fun r _ => hP r⟩
      intro C₁ hC₁ C₂ hC₂ hCdisj hCcard hCunion
      rcases IsTree.card_pow_le hT C₁ hC₁ with ⟨m1, _, hm1c⟩
      cases m1 with
      | zero =>
        rw [pow_zero] at hm1c
        rcases Finset.card_eq_one.mp hm1c with ⟨x₁, rfl⟩
        rcases Finset.card_eq_one.mp (hCcard.symm.trans hm1c) with ⟨x₂, rfl⟩
        rcases hP_cov x₁ with ⟨r, hx₁r⟩
        have hUcard : ({x₁} ∪ {x₂} : Finset (Fin (2 ^ (s - 1)))).card = 2 := by
          rw [Finset.card_union_of_disjoint hCdisj, Finset.card_singleton, Finset.card_singleton]
        have hUeq : ({x₁} ∪ {x₂} : Finset (Fin (2 ^ (s - 1)))) = P r :=
          IsTree.zz0u hT hCunion (hP r)
            (Finset.mem_union_left _ (Finset.mem_singleton_self x₁)) hx₁r
            (by rw [hUcard, hP_card r])
        have h52r := lemma_5_2 (by omega : 1 ≤ s) d hd ((hpH_eq r).1.trans (hpH_eq r).2.symm)
        have hx₁_in : x₁ ∈ ({pU r, pV r} : Finset _) := by
          change x₁ ∈ P r; rw [← hUeq]; exact Finset.mem_union_left _ (Finset.mem_singleton_self x₁)
        have hx₂_in : x₂ ∈ ({pU r, pV r} : Finset _) := by
          change x₂ ∈ P r; rw [← hUeq]; exact Finset.mem_union_right _ (Finset.mem_singleton_self x₂)
        have hne12 : x₁ ≠ x₂ := Finset.disjoint_singleton.mp hCdisj
        simp only [zz24]
        rcases Finset.mem_insert.mp hx₁_in with rfl | h1
        · rcases Finset.mem_insert.mp hx₂_in with h2 | h2
          · exact absurd h2.symm hne12
          · rw [Finset.mem_singleton.mp h2]; exact h52r.2.2.2.2
        · rw [Finset.mem_singleton.mp h1] at hne12 ⊢
          rcases Finset.mem_insert.mp hx₂_in with rfl | h2
          · rw [symp_symm]; exact h52r.2.2.2.2
          · exact absurd (Finset.mem_singleton.mp h2).symm hne12
      | succ m1' =>
        have h2le1 : 2 ≤ C₁.card := by
          rw [hm1c, pow_succ']; have := Nat.one_le_pow m1' 2 (by norm_num); omega
        have h2le2 : 2 ≤ C₂.card := hCcard ▸ h2le1
        have hsnd0 : ∀ C ∈ N, 2 ≤ C.card → (bSum b C).2 = 0 := by
          intro C hCN hC2
          let RC := (Finset.univ : Finset (Fin m)).filter (fun r => P r ⊆ C)
          have hCeq : C = RC.biUnion P := by
            ext x; simp only [RC, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hxC
              rcases hP_cov x with ⟨r, hxr⟩
              exact ⟨r, IsTree.zz03 hT (hP r) hCN hxr hxC (by rw [hP_card r]; exact hC2), hxr⟩
            · rintro ⟨r, hsub, hxr⟩; exact hsub hxr
          rw [hCeq, bSum, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hP_disj r₁ r₂ hne)]
          rw [Prod.snd_sum]
          refine Finset.sum_eq_zero (fun r _ => ?_)
          simp only [P, Finset.sum_pair (hpUV_ne r)]
          have h52r := lemma_5_2 (by omega : 1 ≤ s) d hd ((hpH_eq r).1.trans (hpH_eq r).2.symm)
          exact congrArg Prod.snd h52r.2.1
        have heq1 : bSum b C₁ = ((bSum b C₁).1, 0) := Prod.ext rfl (hsnd0 C₁ hC₁ h2le1)
        have heq2 : bSum b C₂ = ((bSum b C₂).1, 0) := Prod.ext rfl (hsnd0 C₂ hC₂ h2le2)
        rw [heq1, heq2, zz2b, zz0y]
  
  have hbiU : (Finset.univ : Finset (Fin m)).biUnion P = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact hP_cov x
  have hcard_Gm : (Gset m).card = (treesOn (s - 2) (Finset.univ : Finset (Fin m))).card := by
    rw [hGset_m_eq]
    refine Finset.card_bij
      (fun N _ => (N.filter (fun C => 2 ≤ C.card)).image
        (fun C => (Finset.univ : Finset (Fin m)).filter (fun r => P r ⊆ C)))
      ?_ ?_ ?_
    · intro N hN
      simp only [Finset.mem_filter, mem_treesOn_iff] at hN ⊢
      have hN' : IsTree ((s - 2) + 1) ((Finset.univ : Finset (Fin m)).biUnion P) N := by
        rw [hbiU, show (s - 2) + 1 = s - 1 by omega]; exact hN.1
      exact zz1w P hP_card hP_disj (s - 2) Finset.univ N hN' (fun r _ => hN.2 r)
    · intro N₁ hN₁ N₂ hN₂ hEq
      simp only [Finset.mem_filter, mem_treesOn_iff] at hN₁ hN₂
      have hreconst : ∀ N : Finset (Finset (Fin (2 ^ (s - 1)))),
          IsTree (s - 1) Finset.univ N → (∀ r : Fin m, P r ∈ N) →
          N = ((N.filter (fun C => 2 ≤ C.card)).image
                (fun C => (Finset.univ : Finset (Fin m)).filter (fun r => P r ⊆ C))).image
                (fun E => E.biUnion P) ∪
              (Finset.univ : Finset (Fin (2 ^ (s - 1)))).image (fun x => {x}) := by
        intro N hTN hPN
        ext C
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hCN
          rcases IsTree.card_pow_le hTN C hCN with ⟨mc, _, hmc⟩
          cases mc with
          | zero =>
            rw [pow_zero] at hmc
            rcases Finset.card_eq_one.mp hmc with ⟨x, rfl⟩
            exact Or.inr ⟨x, rfl⟩
          | succ mc' =>
            have hC2 : 2 ≤ C.card := by
              rw [hmc, pow_succ']; have := Nat.one_le_pow mc' 2 (by norm_num); omega
            left
            refine ⟨(Finset.univ : Finset (Fin m)).filter (fun r => P r ⊆ C),
              ⟨C, ⟨hCN, hC2⟩, rfl⟩, ?_⟩
            ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨r, hsub, hxr⟩; exact hsub hxr
            · intro hxC
              rcases hP_cov x with ⟨r, hxr⟩
              exact ⟨r, IsTree.zz03 hTN (hPN r) hCN hxr hxC
                (by rw [hP_card r]; exact hC2), hxr⟩
        · rintro (⟨_, ⟨D, ⟨hDN, hD2⟩, rfl⟩, rfl⟩ | ⟨x, rfl⟩)
          · have hDeq : ((Finset.univ : Finset (Fin m)).filter (fun r => P r ⊆ D)).biUnion P = D := by
              ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨r, hsub, hxr⟩; exact hsub hxr
              · intro hxD
                rcases hP_cov x with ⟨r, hxr⟩
                exact ⟨r, IsTree.zz03 hTN (hPN r) hDN hxr hxD
                  (by rw [hP_card r]; exact hD2), hxr⟩
            rwa [hDeq]
          · exact IsTree.singleton_mem hTN (Finset.mem_univ x)
      rw [hreconst N₁ hN₁.1 hN₁.2, hreconst N₂ hN₂.1 hN₂.2, hEq]
    · intro M hM
      rw [mem_treesOn_iff] at hM
      let N := (M.image (fun E => E.biUnion P)) ∪ (Finset.univ : Finset (Fin (2 ^ (s - 1)))).image (fun x => {x})
      have hexp := zz2d P hP_card hP_disj (s - 2) Finset.univ M hM
      rw [hbiU, show (s - 2) + 1 = s - 1 by omega] at hexp
      refine ⟨N, Finset.mem_filter.mpr ⟨mem_treesOn_iff.mpr hexp.1, fun r => hexp.2 r (Finset.mem_univ r)⟩, ?_⟩
      ext E
      simp only [Finset.mem_image, Finset.mem_filter, N, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨C, ⟨⟨E', hE'M, rfl⟩ | ⟨x, rfl⟩, hC2⟩, rfl⟩
        · have hEeq : (Finset.univ : Finset (Fin m)).filter (fun r => P r ⊆ E'.biUnion P) = E' := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hsub
              rcases Finset.card_pos.mp (by rw [hP_card r]; omega : 0 < (P r).card) with ⟨x, hxr⟩
              rcases Finset.mem_biUnion.mp (hsub hxr) with ⟨r', hr', hxr'⟩
              have heq : r = r' := by
                by_contra hne; exact Finset.disjoint_left.mp (hP_disj r r' hne) hxr hxr'
              rwa [heq]
            · intro hr x hxr; exact Finset.mem_biUnion.mpr ⟨r, hr, hxr⟩
          rwa [hEeq]
        · simp at hC2
      · intro hEM
        have hEne : E.Nonempty := Finset.card_pos.mp (IsTree.card_pos hM hEM)
        have hC2 : 2 ≤ (E.biUnion P).card := by
          rcases hEne with ⟨r, hr⟩
          have : P r ⊆ E.biUnion P := fun x hx => Finset.mem_biUnion.mpr ⟨r, hr, hx⟩
          calc 2 = (P r).card := (hP_card r).symm
            _ ≤ (E.biUnion P).card := Finset.card_le_card this
        refine ⟨E.biUnion P, ⟨Or.inl ⟨E, hEM, rfl⟩, hC2⟩, ?_⟩
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hsub
          rcases Finset.card_pos.mp (by rw [hP_card r]; omega : 0 < (P r).card) with ⟨x, hxr⟩
          rcases Finset.mem_biUnion.mp (hsub hxr) with ⟨r', hr', hxr'⟩
          have heq : r = r' := by
            by_contra hne; exact Finset.disjoint_left.mp (hP_disj r r' hne) hxr hxr'
          rwa [heq]
        · intro hr x hxr; exact Finset.mem_biUnion.mpr ⟨r, hr, hxr⟩
  have hodd_Gm : Odd (Gset m).card := by
    rw [hcard_Gm]
    exact zz1p (s - 2) Finset.univ (by simp [m])
  have hG0 : Gset 0 = goodTreesOn b (s - 1) Finset.univ := by
    ext N; simp [Gset]
  rw [Nat.odd_iff, ← hG0, hchain m le_rfl]
  exact Nat.odd_iff.mp hodd_Gm

end GoodTreeParity

end PartC

theorem exists_even_basis {s : ℕ} (hs : 2 ≤ s) (v : Fin (2 ^ (s - 1)) → BinarySpace s)
    (hv : ∀ i, v i ≠ 0) :
    ∃ φ : BinarySpace s ≃ₗ[ZMod 2] BinarySpace s,
      IsEvenBasis (fun i => φ (v i)) (fun i => by simp [hv i]) := by
  have heven : Even (Fintype.card (Fin (2 ^ (s - 1)))) := by
    rw [Fintype.card_fin, show s - 1 = (s - 2) + 1 by omega, pow_succ']
    exact even_two_mul _
  rcases PartC.zz1l s heven v hv with ⟨φ, hφ⟩
  exact ⟨φ, hφ⟩

theorem odd_card_goodTreesOn {s : ℕ} (hs : 2 ≤ s)
    (d : Fin (2 ^ (s - 1)) → BinarySpace s) (hd : ∀ i, d i ≠ 0) (heven : IsEvenBasis d hd) :
    Odd (goodTreesOn (bClass (by omega : 1 ≤ s) d hd) (s - 1) Finset.univ).card :=
  PartC.zz25 hs d hd heven

end OMA.BGS
