import Mathlib
open Matrix Finset BigOperators
open scoped BigOperators
open scoped ComplexOrder MatrixOrder

namespace KSub

section Basic
variable {α : Type} [Fintype α] [DecidableEq α] (a0 : α)

abbrev β (a0 : α) := {x : α // x ≠ a0}

def emb (a0 : α) : β a0 ↪ α := ⟨Subtype.val, Subtype.val_injective⟩

def lift0 (T : Finset (β a0)) : Finset α := T.map (emb a0)

def lift1 (T : Finset (β a0)) : Finset α := insert a0 (lift0 a0 T)

def down (S : Finset α) : Finset (β a0) :=
  Finset.univ.filter (fun x : β a0 => x.val ∈ S)

lemma mem_lift0 {T : Finset (β a0)} {y : α} :
    y ∈ lift0 a0 T ↔ ∃ x ∈ T, x.val = y := by
  simp [lift0, emb]

lemma mem_lift1 {T : Finset (β a0)} {y : α} :
    y ∈ lift1 a0 T ↔ y = a0 ∨ ∃ x ∈ T, x.val = y := by
  simp [lift1, lift0, emb]

lemma mem_down {S : Finset α} {x : β a0} :
    x ∈ down a0 S ↔ x.val ∈ S := by
  simp [down]

lemma a0_not_mem_lift0 (T : Finset (β a0)) : a0 ∉ lift0 a0 T := by
  rw [mem_lift0]
  rintro ⟨x, _, hx⟩
  exact x.property hx

lemma down_lift0 (T : Finset (β a0)) : down a0 (lift0 a0 T) = T := by
  ext x
  rw [mem_down, mem_lift0]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    simpa [this] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma lift0_down_of_not_mem {S : Finset α} (h : a0 ∉ S) :
    lift0 a0 (down a0 S) = S := by
  ext y
  rw [mem_lift0]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_down] at hx
    exact hx
  · intro hy
    have hy0 : y ≠ a0 := fun h0 => h (h0 ▸ hy)
    refine ⟨⟨y, hy0⟩, ?_, rfl⟩
    rw [mem_down]
    exact hy

lemma insert_lift0_down {S : Finset α} (h : a0 ∈ S) :
    insert a0 (lift0 a0 (down a0 S)) = S := by
  ext y
  rw [Finset.mem_insert, mem_lift0]
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact h
    · rw [mem_down] at hx
      exact hx
  · intro hy
    by_cases hy0 : y = a0
    · exact Or.inl hy0
    · right
      refine ⟨⟨y, hy0⟩, ?_, rfl⟩
      rw [mem_down]
      exact hy

lemma down_insert_a0 (S : Finset α) : down a0 (insert a0 S) = down a0 S := by
  ext x
  simp only [mem_down, Finset.mem_insert]
  constructor
  · rintro (hx | hx)
    · exact absurd hx x.property
    · exact hx
  · intro hx
    exact Or.inr hx

noncomputable def equiv0 (T : Finset (β a0)) :
    T ≃ (lift0 a0 T : Finset α) where
  toFun x := ⟨x.val.val, by
    rw [mem_lift0]
    exact ⟨x.val, x.property, rfl⟩⟩
  invFun y := by
    classical
    have hy' : ∃ b ∈ T, b.val = y.val := (mem_lift0 (a0 := a0)).mp y.property
    let b : β a0 := Classical.choose hy'
    have hb : b ∈ T := (Classical.choose_spec hy').1
    have hbeq : b.val = y.val := (Classical.choose_spec hy').2
    have hne : y.val ≠ a0 := by
      intro h0
      exact b.property (show b.val = a0 by rw [hbeq, h0])
    refine ⟨⟨y.val, hne⟩, ?_⟩
    have hb_eq : b = (⟨y.val, hne⟩ : β a0) := Subtype.ext hbeq
    rw [← hb_eq]
    exact hb
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl

noncomputable def equiv1 (T : Finset (β a0)) :
    (T ⊕ Fin 1) ≃ (lift1 a0 T : Finset α) where
  toFun z := match z with
    | Sum.inl x => ⟨x.val.val, by
        rw [mem_lift1]
        exact Or.inr ⟨x.val, x.property, rfl⟩⟩
    | Sum.inr _ => ⟨a0, by
        rw [mem_lift1]
        exact Or.inl rfl⟩
  invFun y :=
    if h : y.val = a0 then Sum.inr (0 : Fin 1) else Sum.inl (by
      classical
      refine ⟨⟨y.val, h⟩, ?_⟩
      have hy : y.val ∈ lift1 a0 T := y.property
      have hy' : y.val = a0 ∨ ∃ b ∈ T, b.val = y.val :=
        (mem_lift1 (a0 := a0)).mp hy
      let b : β a0 := Classical.choose (Or.elim hy' (fun h0 => absurd h0 h) (fun hx => hx))
      have hb : b ∈ T := by
        have hs := Classical.choose_spec (Or.elim hy' (fun h0 => absurd h0 h) (fun hx => hx))
        exact hs.1
      have hbeq : b.val = y.val := by
        have hs := Classical.choose_spec (Or.elim hy' (fun h0 => absurd h0 h) (fun hx => hx))
        exact hs.2
      have hb_eq : b = (⟨y.val, h⟩ : β a0) := Subtype.ext hbeq
      rw [← hb_eq]
      exact hb)
  left_inv z := by
    rcases z with x | j
    · have hne : x.val.val ≠ a0 := x.val.property
      simp only [hne, dif_neg, if_false]
      congr 1
    · fin_cases j
      simp
  right_inv y := by
    by_cases h : y.val = a0
    · simp only [h, dif_pos]
      exact Subtype.ext h.symm
    · simp only [h, dif_neg]
      exact Subtype.ext rfl

private def minor {α : Type} [Fintype α] [DecidableEq α]
    (K : Matrix α α ℂ) (S : Finset α) : ℂ :=
  Matrix.det (fun i j : S => K i.val j.val)

private lemma minor_lift0 {α : Type} [Fintype α] [DecidableEq α] (a0 : α)
    (K : Matrix α α ℂ) (T : Finset (β a0)) :
    minor K (lift0 a0 T) =
      Matrix.det (fun i j : T => K i.val.val j.val.val) := by
  classical
  let MS : Matrix (lift0 a0 T) (lift0 a0 T) ℂ :=
    fun i j => K i.val j.val
  let MT : Matrix T T ℂ := fun i j => K i.val.val j.val.val
  have h := Matrix.det_submatrix_equiv_self (equiv0 a0 T) MS
  change MS.det = MT.det
  rw [← h]
  congr 1

private lemma minor_lift1 {α : Type} [Fintype α] [DecidableEq α] (a0 : α)
    (K : Matrix α α ℂ) (T : Finset (β a0)) :
    minor K (lift1 a0 T) =
      (Matrix.fromBlocks
        (fun i j : T => K i.val.val j.val.val)
        (Matrix.replicateCol (Fin 1) (fun i : T => K i.val.val a0))
        (Matrix.replicateRow (Fin 1) (fun j : T => K a0 j.val.val))
        (fun _ _ : Fin 1 => K a0 a0)).det := by
  classical
  let MS : Matrix (lift1 a0 T) (lift1 a0 T) ℂ :=
    fun i j => K i.val j.val
  let M : Matrix T T ℂ := fun i j => K i.val.val j.val.val
  let B : Matrix T (Fin 1) ℂ := Matrix.replicateCol (Fin 1) (fun i : T => K i.val.val a0)
  let C : Matrix (Fin 1) T ℂ := Matrix.replicateRow (Fin 1) (fun j : T => K a0 j.val.val)
  let D : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => K a0 a0
  have h := Matrix.det_submatrix_equiv_self (equiv1 a0 T) MS
  change MS.det = (Matrix.fromBlocks M B C D).det
  rw [← h]
  congr 1
  ext z w
  rcases z with x | i
  · rcases w with y | j
    · rfl
    · fin_cases j
      dsimp [MS, B, equiv1, Matrix.submatrix]
  · fin_cases i
    rcases w with y | j
    · dsimp [MS, C, equiv1, Matrix.submatrix]
    · fin_cases j
      rw [Matrix.fromBlocks_apply₂₂]
      rfl

private lemma minor_lift1_schur {α : Type} [Fintype α] [DecidableEq α] (a0 : α)
    (K : Matrix α α ℂ) (T : Finset (β a0)) (ha : K a0 a0 ≠ 0) :
    minor K (lift1 a0 T) =
      K a0 a0 * (Matrix.det (fun i j : T =>
        K i.val.val j.val.val -
          (K a0 a0)⁻¹ * (K i.val.val a0 * K a0 j.val.val))) := by
  classical
  rw [minor_lift1]
  let A : Matrix T T ℂ := fun i j => K i.val.val j.val.val
  let B : Matrix T (Fin 1) ℂ := Matrix.replicateCol (Fin 1) (fun i : T => K i.val.val a0)
  let C : Matrix (Fin 1) T ℂ := Matrix.replicateRow (Fin 1) (fun j : T => K a0 j.val.val)
  let D : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => K a0 a0
  let Dinv : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => (K a0 a0)⁻¹
  have hD : D.det = K a0 a0 := by
    rw [Matrix.det_fin_one]
  have hprod1 : D * Dinv = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [D, Dinv, mul_inv_cancel₀ ha]
  have hprod2 : Dinv * D = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [D, Dinv, inv_mul_cancel₀ ha]
  letI : Invertible D :=
    { invOf := Dinv
      invOf_mul_self := hprod2
      mul_invOf_self := hprod1 }
  have hinv : (⅟D) = Dinv := rfl
  change (Matrix.fromBlocks A B C D).det = _
  rw [Matrix.det_fromBlocks₂₂]
  rw [hD, hinv]
  congr 1
  have hBC : B * Dinv * C =
      Matrix.of (fun i j : T => (K a0 a0)⁻¹ * (K i.val.val a0 * K a0 j.val.val)) := by
    ext x y
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [B, C, Dinv, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    ring
  rw [hBC]
  congr 1

private lemma det_rank_one_affine {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (u v : n → ℂ) :
    ∃ C : ℂ, ∀ t : ℂ,
      (A + t • (Matrix.of fun i j => u i * v j)).det = A.det + t * C := by
  classical
  let B : Matrix n (Fin 1) ℂ := Matrix.replicateCol (Fin 1) u
  let M0 : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ := Matrix.fromBlocks A B 0 1
  let r : n ⊕ Fin 1 → ℂ := Sum.elim (fun j => -v j) (fun _ => 0)
  let C0 : ℂ := (M0.updateRow (Sum.inr 0) r).det
  refine ⟨C0, fun t => ?_⟩
  let rowt : n ⊕ Fin 1 → ℂ := fun j => M0 (Sum.inr 0) j + t * r j
  let Mt : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ := M0.updateRow (Sum.inr 0) rowt
  have hMt_det : Mt.det = M0.det + t * C0 := by
    have hrow : rowt = M0 (Sum.inr 0) + t • r := by
      ext j; simp [rowt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [Mt, C0]
    rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    have hzero : (M0.updateRow (Sum.inr 0) (M0 (Sum.inr 0))).det = M0.det := by
      rw [Matrix.updateRow_eq_self]
    rw [hzero]
  have hM0_det : M0.det = A.det := by
    dsimp [M0]
    rw [Matrix.det_fromBlocks_one₂₂]
    have hB0 : B * (0 : Matrix (Fin 1) n ℂ) = 0 := Matrix.mul_zero B
    rw [hB0, sub_zero]
  have hMt_eq : Mt = Matrix.fromBlocks A B (Matrix.replicateRow (Fin 1) (-t • v)) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [Mt, M0, rowt]
    · simp [Mt, M0, rowt]
    · fin_cases i
      simp [Mt, M0, r, rowt, Matrix.replicateRow_apply]
    · fin_cases i; fin_cases j
      simp [Mt, M0, r, rowt]
  have hMtdet2 : Mt.det = (A + t • (Matrix.of fun i j => u i * v j)).det := by
    rw [hMt_eq, Matrix.det_fromBlocks_one₂₂]
    congr 1
    have hBC : B * (Matrix.replicateRow (Fin 1) (-t • v)) =
        Matrix.of (fun i j => -(t * (u i * v j))) := by
      ext i j
      simp [B, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
      ring
    rw [hBC]
    ext i j
    simp [Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  rw [← hMtdet2, hMt_det, hM0_det]

private lemma weighted_det_rank_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (u v : n → ℂ) {a : ℂ} (ha0 : a ≠ 0) (ha1 : 1 - a ≠ 0) :
    (1 - a) * (A + (1 - a)⁻¹ • (Matrix.of fun i j => u i * v j)).det +
      a * (A - a⁻¹ • (Matrix.of fun i j => u i * v j)).det = A.det := by
  classical
  obtain ⟨C, hC⟩ := det_rank_one_affine A u v
  have h0 := hC ((1 - a)⁻¹)
  have h1 := hC (-a⁻¹)
  have hsub : A - a⁻¹ • (Matrix.of fun i j => u i * v j) =
      A + (-a⁻¹) • (Matrix.of fun i j => u i * v j) := by
    rw [sub_eq_add_neg, neg_smul]
  rw [h0, hsub, h1]
  field_simp [ha0, ha1]
  ring

private def qVal {α : Type} [Fintype α] [DecidableEq α]
    (p : Finset α → ℝ) (A : Finset α) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset α => A ⊆ S), p S

private def extend {α : Type} [Fintype α] [DecidableEq α] (a0 : α)
    (w0 w1 : ℝ) (p0 p1 : Finset (β a0) → ℝ) (S : Finset α) : ℝ :=
  if a0 ∈ S then w1 * p1 (down a0 S) else w0 * p0 (down a0 S)

private lemma sum_supersets_no_mem {α : Type} [Fintype α] [DecidableEq α] (a0 : α)
    (T : Finset (β a0)) (p : Finset (β a0) → ℝ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∉ S),
      p (down a0 S)) =
    ∑ T' ∈ Finset.univ.filter (fun T' : Finset (β a0) => T ⊆ T'), p T' := by
  classical
  refine Finset.sum_nbij' (fun S => down a0 S) (fun T' => lift0 a0 T') ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    intro x hx
    rw [mem_down]
    exact hS.1 ((mem_lift0 (a0 := a0)).2 ⟨x, hx, rfl⟩)
  · intro T' hT'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT' ⊢
    constructor
    · intro y hy
      rw [mem_lift0] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (mem_lift0 (a0 := a0)).2 ⟨x, hT' hx, rfl⟩
    · intro h0
      exact a0_not_mem_lift0 a0 T' h0
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact lift0_down_of_not_mem a0 hS.2
  · intro T' _
    exact down_lift0 a0 T'
  · intro S _; rfl

private lemma sum_supersets_mem {α : Type} [Fintype α] [DecidableEq α] (a0 : α)
    (T : Finset (β a0)) (p : Finset (β a0) → ℝ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∈ S),
      p (down a0 S)) =
    ∑ T' ∈ Finset.univ.filter (fun T' : Finset (β a0) => T ⊆ T'), p T' := by
  classical
  refine Finset.sum_nbij' (fun S => down a0 S)
    (fun T' => insert a0 (lift0 a0 T')) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    intro x hx
    rw [mem_down]
    exact hS.1 ((mem_lift0 (a0 := a0)).2 ⟨x, hx, rfl⟩)
  · intro T' hT'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT' ⊢
    constructor
    · intro y hy
      rw [mem_lift0] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact Finset.mem_insert_of_mem ((mem_lift0 (a0 := a0)).2 ⟨x, hT' hx, rfl⟩)
    · exact Finset.mem_insert_self a0 (lift0 a0 T')
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact insert_lift0_down a0 hS.2
  · intro T' _
    rw [down_insert_a0, down_lift0]
  · intro S _; rfl

private lemma extend_q_formula {α : Type} [Fintype α] [DecidableEq α] (a0 : α)
    (w0 w1 : ℝ) (p0 p1 : Finset (β a0) → ℝ) (A : Finset α) :
    qVal (extend a0 w0 w1 p0 p1) A =
      if a0 ∈ A then w1 * qVal p1 (down a0 A)
      else w0 * qVal p0 (down a0 A) + w1 * qVal p1 (down a0 A) := by
  classical
  by_cases hA : a0 ∈ A
  · rw [if_pos hA]
    let T : Finset (β a0) := down a0 A
    have hAeq : A = insert a0 (lift0 a0 T) := (insert_lift0_down a0 hA).symm
    have hfilter : Finset.univ.filter (fun S : Finset α => A ⊆ S) =
        Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∈ S) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hAeq, Finset.insert_subset_iff]
      exact and_comm
    rw [qVal, hfilter]
    calc
      (∑ S ∈ Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∈ S),
          extend a0 w0 w1 p0 p1 S)
          = ∑ S ∈ Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∈ S),
              (w1 * p1 (down a0 S)) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hS2 := (Finset.mem_filter.mp hS).2
            simp [extend, hS2.2]
      _ = w1 * (∑ S ∈ Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∈ S),
              p1 (down a0 S)) := by
            rw [Finset.mul_sum]
      _ = w1 * qVal p1 T := by
            rw [qVal, sum_supersets_mem a0 T p1]
  · rw [if_neg hA]
    let T : Finset (β a0) := down a0 A
    have hAeq : lift0 a0 T = A := lift0_down_of_not_mem a0 hA
    have hfilter : Finset.univ.filter (fun S : Finset α => A ⊆ S) =
        Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S) := by rw [hAeq]
    rw [qVal, hfilter]
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S))
      (p := fun S => a0 ∈ S)
      (f := fun S => extend a0 w0 w1 p0 p1 S)).symm
    rw [hsplit]
    have hf1 : (Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S)).filter
        (fun S => a0 ∈ S) =
        Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∈ S) := by
      ext S; simp [and_assoc]
    have hf2 : (Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S)).filter
        (fun S => ¬ a0 ∈ S) =
        Finset.univ.filter (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∉ S) := by
      ext S; simp [and_assoc]
    rw [hf1, hf2]
    have hterm1 : (∑ S ∈ Finset.univ.filter
        (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∈ S),
          extend a0 w0 w1 p0 p1 S) =
        w1 * (∑ S ∈ Finset.univ.filter
        (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∈ S), p1 (down a0 S)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS2 := (Finset.mem_filter.mp hS).2
      simp [extend, hS2.2]
    have hterm0 : (∑ S ∈ Finset.univ.filter
        (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∉ S),
          extend a0 w0 w1 p0 p1 S) =
        w0 * (∑ S ∈ Finset.univ.filter
        (fun S : Finset α => lift0 a0 T ⊆ S ∧ a0 ∉ S), p0 (down a0 S)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS2 := (Finset.mem_filter.mp hS).2
      simp [extend, hS2.2]
    rw [hterm1, hterm0]
    rw [sum_supersets_mem a0 T p1, sum_supersets_no_mem a0 T p0]
    rw [qVal, qVal]
    rw [add_comm]

private abbrev Kβ {α : Type} (a0 : α) (K : Matrix α α ℂ) :
    Matrix (β a0) (β a0) ℂ :=
  fun i j => K i.val j.val

private def uV {α : Type} (a0 : α) (K : Matrix α α ℂ) (i : β a0) : ℂ :=
  K i.val a0

private def vV {α : Type} (a0 : α) (K : Matrix α α ℂ) (j : β a0) : ℂ :=
  K a0 j.val

private def rankOne {α : Type} (a0 : α) (K : Matrix α α ℂ) :
    Matrix (β a0) (β a0) ℂ :=
  Matrix.of fun i j => uV a0 K i * vV a0 K j

private noncomputable def fullEmb {α : Type} (a0 : α) :
    (β a0 ⊕ Fin 1) → α :=
  Sum.elim Subtype.val (fun _ => a0)

private lemma fullEmb_injective {α : Type} (a0 : α) :
    Function.Injective (fullEmb a0) := by
  intro x y hxy
  rcases x with x | i <;> rcases y with y | j
  · have : x.val = y.val := hxy
    exact congrArg Sum.inl (Subtype.ext this)
  · exfalso
    exact x.property hxy
  · exfalso
    exact y.property hxy.symm
  · fin_cases i; fin_cases j; rfl

private lemma middle_psd {α : Type} [Fintype α] [DecidableEq α] (a0 : α)
    (K : Matrix α α ℂ) (hKherm : K.IsHermitian)
    (hKpsd : K.PosSemidef) (h1K : (1 - K).PosSemidef)
    (ar : ℝ) (haeq : K a0 a0 = (ar : ℂ)) (ha0 : 0 < ar) (ha1 : ar < 1) :
    (Kβ a0 K + ((1 - (ar : ℂ))⁻¹) • rankOne a0 K).PosSemidef ∧
    (1 - (Kβ a0 K + ((1 - (ar : ℂ))⁻¹) • rankOne a0 K)).PosSemidef ∧
    (Kβ a0 K - ((ar : ℂ)⁻¹) • rankOne a0 K).PosSemidef ∧
    (1 - (Kβ a0 K - ((ar : ℂ)⁻¹) • rankOne a0 K)).PosSemidef := by
  classical
  have hHerm : ∀ i j : α, star (K j i) = K i j :=
    (Matrix.IsHermitian.ext_iff).mp hKherm
  let e : (β a0 ⊕ Fin 1) → α := fullEmb a0
  have he_inj : Function.Injective e := fullEmb_injective a0
  let B : Matrix (β a0) (Fin 1) ℂ :=
    Matrix.replicateCol (Fin 1) (fun i : β a0 => K i.val a0)
  let D : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => (ar : ℂ)
  let B1 : Matrix (β a0) (Fin 1) ℂ := -B
  let D1 : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 1 - (ar : ℂ)
  have hBK : K.submatrix e e = Matrix.fromBlocks (Kβ a0 K) B Bᴴ D := by
    ext z w
    rcases z with x | i
    · rcases w with y | j
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]; rfl
      · fin_cases j
        rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂]
        simp [e, fullEmb, B, Matrix.replicateCol_apply]
    · fin_cases i
      rcases w with y | j
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁]
        simp [e, fullEmb, B, Matrix.conjTranspose_apply, Matrix.replicateCol_apply, hHerm a0 y.val]
      · fin_cases j
        rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
        simp [e, fullEmb, D, haeq]
  have hB1K : (1 - K).submatrix e e =
      Matrix.fromBlocks (1 - Kβ a0 K) B1 B1ᴴ D1 := by
    ext z w
    rcases z with x | i
    · rcases w with y | j
      · rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.sub_apply]
        by_cases hxy : x = y
        · simp [hxy, e, fullEmb, Kβ, Matrix.one_apply]
        · have hneval : ¬ (x.val = y.val) := fun h => hxy (Subtype.ext h)
          simp [hxy, hneval, e, fullEmb, Kβ, Matrix.one_apply]
      · fin_cases j
        rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.fromBlocks_apply₁₂]
        simp [x.property, B1, B, Matrix.replicateCol_apply, e, fullEmb]
    · fin_cases i
      rcases w with y | j
      · rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.fromBlocks_apply₂₁]
        have hneval : ¬ (a0 = y.val) := fun h => y.property h.symm
        simp [hneval, B1, B, Matrix.conjTranspose_apply, Matrix.neg_apply,
          Matrix.replicateCol_apply, e, fullEmb, hHerm a0 y.val]
      · fin_cases j
        rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.fromBlocks_apply₂₂]
        simp [D1, D, haeq, e, fullEmb]
  have hblockK : (Matrix.fromBlocks (Kβ a0 K) B Bᴴ D).PosSemidef := by
    have h := hKpsd.submatrix e
    rwa [hBK] at h
  have hblock1K : (Matrix.fromBlocks (1 - Kβ a0 K) B1 B1ᴴ D1).PosSemidef := by
    have h := h1K.submatrix e
    rwa [hB1K] at h
  have hKβ : (Kβ a0 K).PosSemidef := by
    exact hKpsd.submatrix (fun i : β a0 => i.val)
  have h1Kβ : (1 - Kβ a0 K).PosSemidef := by
    have h := h1K.submatrix (fun i : β a0 => i.val)
    have hsub : (1 - K).submatrix (fun i : β a0 => i.val) (fun i : β a0 => i.val) =
        1 - Kβ a0 K := by
      ext i j
      simp [Kβ, Matrix.submatrix_apply, Matrix.one_apply, Subtype.ext_iff]
    rwa [hsub] at h
  have hDpos : D.PosDef := by
    have hDeq : D = Matrix.diagonal (fun _ : Fin 1 => (ar : ℂ)) := by
      ext i j; fin_cases i; fin_cases j
      simp [D, Matrix.diagonal_apply]
    rw [hDeq]
    exact Matrix.PosDef.diagonal (fun _ =>
      Complex.pos_iff.mpr ⟨ha0, by simp⟩)
  have hDne : (ar : ℂ) ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp at hre
    linarith
  let Dinv : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => ((ar : ℂ)⁻¹)
  have hprodD1 : D * Dinv = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [D, Dinv, mul_inv_cancel₀ hDne]
  have hprodD2 : Dinv * D = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [D, Dinv, inv_mul_cancel₀ hDne]
  letI : Invertible D :=
    { invOf := Dinv
      invOf_mul_self := hprodD2
      mul_invOf_self := hprodD1 }
  have hDinv : D⁻¹ = Dinv := (Matrix.invOf_eq_nonsing_inv D).symm
  have hS1schur := (Matrix.PosDef.fromBlocks₂₂ (Kβ a0 K) B hDpos).mp hblockK
  have hD1pos : D1.PosDef := by
    have hD1eq : D1 = Matrix.diagonal (fun _ : Fin 1 => 1 - (ar : ℂ)) := by
      ext i j; fin_cases i; fin_cases j
      simp [D1, Matrix.diagonal_apply]
    rw [hD1eq]
    have h1ar : 0 < 1 - ar := by linarith
    exact Matrix.PosDef.diagonal (fun _ =>
      Complex.pos_iff.mpr ⟨by simpa [Complex.sub_re] using h1ar, by simp⟩)
  have hD1ne : 1 - (ar : ℂ) ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp [Complex.sub_re] at hre
    linarith
  let D1inv : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => (1 - (ar : ℂ))⁻¹
  have hprodD11 : D1 * D1inv = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [D1, D1inv, mul_inv_cancel₀ hD1ne]
  have hprodD12 : D1inv * D1 = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [D1, D1inv, inv_mul_cancel₀ hD1ne]
  letI : Invertible D1 :=
    { invOf := D1inv
      invOf_mul_self := hprodD12
      mul_invOf_self := hprodD11 }
  have hD1inv : D1⁻¹ = D1inv := (Matrix.invOf_eq_nonsing_inv D1).symm
  have hS0schur := (Matrix.PosDef.fromBlocks₂₂ (1 - Kβ a0 K) B1 hD1pos).mp hblock1K
  have hstarV : ∀ j : β a0, vV a0 K j = star (uV a0 K j) :=
    fun j => (hHerm a0 j.val).symm
  have hrank_star : rankOne a0 K =
      Matrix.of (fun i j => uV a0 K i * star (uV a0 K j)) := by
    ext i j
    change uV a0 K i * vV a0 K j = uV a0 K i * star (uV a0 K j)
    rw [hstarV j]
  have hRpsd : (rankOne a0 K).PosSemidef := by
    let row : Matrix (Fin 1) (β a0) ℂ := fun _ j => star (uV a0 K j)
    have hrow : rowᴴ * row = rankOne a0 K := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      simp only [Matrix.conjTranspose_apply]
      change star (row 0 i) * row 0 j = uV a0 K i * vV a0 K j
      simp only [row, star_star]
      rw [hstarV j]
    rw [← hrow]
    exact Matrix.posSemidef_conjTranspose_mul_self row
  have hcoef0 : (1 - (ar : ℂ))⁻¹ = (((1 - ar)⁻¹ : ℝ) : ℂ) := by
    have hcast : (1 : ℂ) - (ar : ℂ) = ((1 - ar : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [hcast, ← Complex.ofReal_inv]
  have hcoef1 : ((ar : ℂ)⁻¹) = ((ar⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv]
  have hS0psd : (Kβ a0 K + ((1 - (ar : ℂ))⁻¹) • rankOne a0 K).PosSemidef := by
    have hsmul : ((1 - (ar : ℂ))⁻¹) • rankOne a0 K =
        ((1 - ar)⁻¹ : ℝ) • rankOne a0 K := by
      rw [hcoef0, Complex.coe_smul]
    rw [hsmul]
    exact hKβ.add (hRpsd.smul (inv_nonneg.mpr (le_of_lt (by linarith))))
  have h1S1psd :
      (1 - (Kβ a0 K - ((ar : ℂ)⁻¹) • rankOne a0 K)).PosSemidef := by
    have heq1 : 1 - (Kβ a0 K - ((ar : ℂ)⁻¹) • rankOne a0 K) =
        1 - Kβ a0 K + ((ar : ℂ)⁻¹) • rankOne a0 K := by
      abel
    rw [heq1]
    have hsmul : ((ar : ℂ)⁻¹) • rankOne a0 K =
        (ar⁻¹ : ℝ) • rankOne a0 K := by
      rw [hcoef1, Complex.coe_smul]
    rw [hsmul]
    exact h1Kβ.add (hRpsd.smul (inv_nonneg.mpr (le_of_lt ha0)))
  have hBD : B * Dinv = Matrix.of
      (fun i : β a0 => fun _ : Fin 1 => K i.val a0 * ((ar : ℂ)⁻¹)) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [B, Dinv, Matrix.replicateCol_apply]
  have htermS1 : B * Dinv * Bᴴ = ((ar : ℂ)⁻¹) • rankOne a0 K := by
    rw [hrank_star, hBD]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.replicateCol_apply, B,
      Matrix.smul_apply, smul_eq_mul, uV]
    ring
  have hS1eq : Kβ a0 K - B * D⁻¹ * Bᴴ =
      Kβ a0 K - ((ar : ℂ)⁻¹) • rankOne a0 K := by
    rw [hDinv]
    change Kβ a0 K - (B * Dinv * Bᴴ) =
      Kβ a0 K - ((ar : ℂ)⁻¹) • rankOne a0 K
    rw [htermS1]
  have hS1psd : (Kβ a0 K - ((ar : ℂ)⁻¹) • rankOne a0 K).PosSemidef := by
    have h := hS1schur
    rwa [hS1eq] at h
  have hB1D1 : B1 * D1inv = Matrix.of
      (fun i : β a0 => fun _ : Fin 1 => (-(K i.val a0)) * (1 - (ar : ℂ))⁻¹) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [B1, B, D1inv, Matrix.replicateCol_apply, Matrix.neg_apply]
  have hterm1 : B1 * D1inv * B1ᴴ =
      ((1 - (ar : ℂ))⁻¹) • rankOne a0 K := by
    rw [hrank_star, hB1D1]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.neg_apply,
      Matrix.replicateCol_apply, B1, B, Matrix.smul_apply, smul_eq_mul, star_neg, uV]
    ring
  have h1S0eq : (1 - Kβ a0 K) - B1 * D1⁻¹ * B1ᴴ =
      1 - (Kβ a0 K + ((1 - (ar : ℂ))⁻¹) • rankOne a0 K) := by
    rw [hD1inv]
    change (1 - Kβ a0 K) - (B1 * D1inv * B1ᴴ) =
      1 - (Kβ a0 K + ((1 - (ar : ℂ))⁻¹) • rankOne a0 K)
    rw [hterm1]
    abel
  have h1S0psd : (1 - (Kβ a0 K + ((1 - (ar : ℂ))⁻¹) • rankOne a0 K)).PosSemidef := by
    have h := hS0schur
    rwa [h1S0eq] at h
  exact ⟨hS0psd, h1S0psd, hS1psd, h1S1psd⟩

private lemma extend_nonneg {α : Type} [Fintype α] [DecidableEq α] (a0 : α)
    (w0 w1 : ℝ) (p0 p1 : Finset (β a0) → ℝ) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (hp0 : ∀ T, 0 ≤ p0 T) (hp1 : ∀ T, 0 ≤ p1 T) :
    ∀ S : Finset α, 0 ≤ extend a0 w0 w1 p0 p1 S := by
  intro S
  unfold extend
  by_cases hS : a0 ∈ S
  · simp [hS, mul_nonneg hw1 (hp1 _)]
  · simp [hS, mul_nonneg hw0 (hp0 _)]

private lemma sum_extend {α : Type} [Fintype α] [DecidableEq α] (a0 : α)
    (w0 w1 : ℝ) (p0 p1 : Finset (β a0) → ℝ) :
    (∑ S : Finset α, extend a0 w0 w1 p0 p1 S) =
      w0 * (∑ T : Finset (β a0), p0 T) +
        w1 * (∑ T : Finset (β a0), p1 T) := by
  classical
  have h := extend_q_formula a0 w0 w1 p0 p1 ∅
  simp only [Finset.notMem_empty, ↓reduceIte] at h
  have hdown : down a0 (∅ : Finset α) = ∅ := by
    ext x; simp [down]
  have hq0 : qVal p0 (down a0 (∅ : Finset α)) = ∑ T : Finset (β a0), p0 T := by
    rw [hdown]; simp [qVal]
  have hq1 : qVal p1 (down a0 (∅ : Finset α)) = ∑ T : Finset (β a0), p1 T := by
    rw [hdown]; simp [qVal]
  have hsum : qVal (extend a0 w0 w1 p0 p1) ∅ =
      ∑ S : Finset α, extend a0 w0 w1 p0 p1 S := by
    simp [qVal]
  rw [hq0, hq1] at h
  rw [← hsum, h]

private lemma psd_diag_zero_columns_rows {α : Type} [Fintype α] [DecidableEq α]
    {K : Matrix α α ℂ} (hKherm : K.IsHermitian) (hKpsd : K.PosSemidef)
    {a0 : α} (h0 : K a0 a0 = 0) :
    (∀ i : α, K i a0 = 0) ∧ (∀ j : α, K a0 j = 0) := by
  classical
  let x : α → ℂ := fun i => if i = a0 then 1 else 0
  have hquad : star x ⬝ᵥ K *ᵥ x = 0 := by
    simp [dotProduct, Matrix.mulVec, x, h0]
  have hmul := (hKpsd.dotProduct_mulVec_zero_iff).mp hquad
  have hcol : ∀ i : α, K i a0 = 0 := by
    intro i
    have hi := congrFun hmul i
    simpa [Matrix.mulVec, dotProduct, x] using hi
  have hHerm : ∀ i j : α, star (K j i) = K i j :=
    (Matrix.IsHermitian.ext_iff).mp hKherm
  have hrow : ∀ j : α, K a0 j = 0 := by
    intro j
    have hij := hHerm a0 j
    rw [hcol j] at hij
    simpa using hij.symm
  exact ⟨hcol, hrow⟩

private theorem dpp_exists {α : Type} [Fintype α] [DecidableEq α]
    (K : Matrix α α ℂ) (hKherm : K.IsHermitian)
    (hKpsd : K.PosSemidef) (h1K : (1 - K).PosSemidef) :
    ∃ p : Finset α → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
      ∀ A : Finset α, (qVal p A : ℂ) = minor K A := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (K : Matrix γ γ ℂ),
      Fintype.card γ = n → K.IsHermitian → K.PosSemidef →
      (1 - K).PosSemidef →
      ∃ p : Finset γ → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
        ∀ A : Finset γ, (qVal p A : ℂ) = minor K A
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro γ _ _ K hcard hKherm hKpsd h1K
      by_cases hne : Nonempty γ
      · obtain ⟨a0⟩ := hne
        have hβlt : Fintype.card (β a0) < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (p := fun x : γ => x ≠ a0) (x := a0) (by simp)
        have hKβherm : (Kβ a0 K).IsHermitian :=
          hKherm.submatrix (fun i : β a0 => i.val)
        have hKβpsd : (Kβ a0 K).PosSemidef :=
          hKpsd.submatrix (fun i : β a0 => i.val)
        have h1Kβ : (1 - Kβ a0 K).PosSemidef := by
          have h := h1K.submatrix (fun i : β a0 => i.val)
          have hsub : (1 - K).submatrix (fun i : β a0 => i.val)
              (fun i : β a0 => i.val) = 1 - Kβ a0 K := by
            ext i j
            simp [Kβ, Matrix.submatrix_apply, Matrix.one_apply, Subtype.ext_iff]
          rwa [hsub] at h
        obtain ⟨pbase, hpbase_nn, hpbase_sum, hpbase_q⟩ :=
          ih (Fintype.card (β a0)) hβlt (Kβ a0 K) rfl hKβherm hKβpsd h1Kβ
        let ar : ℝ := (K a0 a0).re
        have hHerm : ∀ i j : γ, star (K j i) = K i j :=
          (Matrix.IsHermitian.ext_iff).mp hKherm
        have hreal : ((K a0 a0).re : ℂ) = K a0 a0 := by
          apply (Complex.conj_eq_iff_re).mp
          simpa [Complex.star_def] using hHerm a0 a0
        have haeq : K a0 a0 = (ar : ℂ) := hreal.symm
        have har_nonneg : 0 ≤ ar := by
          have hdiag := hKpsd.diag_nonneg (i := a0)
          rw [haeq] at hdiag
          have hre := (Complex.nonneg_iff.mp hdiag).1
          simpa using hre
        have har_le_one : ar ≤ 1 := by
          have hdiag := h1K.diag_nonneg (i := a0)
          have hdiag' : (1 - K) a0 a0 = 1 - (ar : ℂ) := by
            simp [Matrix.sub_apply, haeq]
          rw [hdiag'] at hdiag
          have hre := (Complex.nonneg_iff.mp hdiag).1
          have h1ar : 0 ≤ 1 - ar := by
            simpa [Complex.sub_re] using hre
          linarith
        rcases eq_or_lt_of_le har_nonneg with har_zero | har_pos
        · -- ar = 0
          have hKdiag0 : K a0 a0 = 0 := by
            simpa [haeq, har_zero]
          obtain ⟨hcol, hrow⟩ :=
            psd_diag_zero_columns_rows hKherm hKpsd hKdiag0
          refine ⟨extend a0 1 0 pbase pbase, ?_, ?_, ?_⟩
          · intro S
            exact extend_nonneg a0 1 0 pbase pbase (by norm_num) (by norm_num)
              hpbase_nn hpbase_nn S
          · rw [sum_extend a0 1 0 pbase pbase, hpbase_sum]
            norm_num
          · intro A
            rw [extend_q_formula]
            by_cases hA : a0 ∈ A
            · rw [if_pos hA]
              have hAeq : A = lift1 a0 (down a0 A) :=
                (insert_lift0_down a0 hA).symm
              have hmin0 : minor K A = 0 := by
                rw [hAeq, minor_lift1]
                let T := down a0 A
                have hB0 : Matrix.replicateCol (Fin 1)
                    (fun i : T => K i.val.val a0) = (0 : Matrix T (Fin 1) ℂ) := by
                  ext i j; simp [hcol i.val.val]
                have hC0 : Matrix.replicateRow (Fin 1)
                    (fun j : T => K a0 j.val.val) = (0 : Matrix (Fin 1) T ℂ) := by
                  ext i j; simp [hrow j.val.val]
                have hD0 : (fun _ _ : Fin 1 => K a0 a0) =
                    (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
                  ext i j; fin_cases i; fin_cases j; simp [hKdiag0]
                have hdet := Matrix.det_fromBlocks_zero₂₁
                  (fun i j : T => K i.val.val j.val.val)
                  (0 : Matrix T (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ)
                rw [hB0, hC0, hD0]
                simpa using hdet
              rw [hmin0]
              simp
            · rw [if_neg hA]
              let T := down a0 A
              have hAeq : lift0 a0 T = A := lift0_down_of_not_mem a0 hA
              have hqtarget : (qVal pbase T : ℂ) = minor K A := by
                rw [← hAeq, minor_lift0]
                simpa [minor, Kβ, T] using hpbase_q T
              simpa using hqtarget
        · rcases lt_or_eq_of_le har_le_one with har_lt_one | har_one
          · -- 0 < ar < 1
            let S0 : Matrix (β a0) (β a0) ℂ :=
              Kβ a0 K + ((1 - (ar : ℂ))⁻¹) • rankOne a0 K
            let S1 : Matrix (β a0) (β a0) ℂ :=
              Kβ a0 K - ((ar : ℂ)⁻¹) • rankOne a0 K
            have hmid := middle_psd a0 K hKherm hKpsd h1K ar haeq har_pos har_lt_one
            have hS0psd : S0.PosSemidef := hmid.1
            have h1S0psd : (1 - S0).PosSemidef := hmid.2.1
            have hS1psd : S1.PosSemidef := hmid.2.2.1
            have h1S1psd : (1 - S1).PosSemidef := hmid.2.2.2
            obtain ⟨p0, hp0_nn, hp0_sum, hp0_q⟩ :=
              ih (Fintype.card (β a0)) hβlt S0 rfl hS0psd.isHermitian hS0psd h1S0psd
            obtain ⟨p1, hp1_nn, hp1_sum, hp1_q⟩ :=
              ih (Fintype.card (β a0)) hβlt S1 rfl hS1psd.isHermitian hS1psd h1S1psd
            refine ⟨extend a0 (1 - ar) ar p0 p1, ?_, ?_, ?_⟩
            · intro S
              exact extend_nonneg a0 (1 - ar) ar p0 p1
                (by linarith) (le_of_lt har_pos) hp0_nn hp1_nn S
            · rw [sum_extend a0 (1 - ar) ar p0 p1, hp0_sum, hp1_sum]
              ring
            · intro A
              rw [extend_q_formula]
              by_cases hA : a0 ∈ A
              · rw [if_pos hA]
                let T := down a0 A
                let Msub : Matrix T T ℂ := fun i j => K i.val.val j.val.val
                let uT : T → ℂ := fun i => K i.val.val a0
                let vT : T → ℂ := fun j => K a0 j.val.val
                have hAeq : A = lift1 a0 T := (insert_lift0_down a0 hA).symm
                have hne0 : (ar : ℂ) ≠ 0 := by
                  intro hzero
                  have hre := congrArg Complex.re hzero
                  simp at hre
                  linarith
                have hdetS1w : minor S1 T =
                    (Msub - ((ar : ℂ)⁻¹) •
                      Matrix.of (fun i j : T => uT i * vT j)).det := by
                  rfl
                have hdetS1i : minor S1 T = Matrix.det (fun i j : T =>
                    K i.val.val j.val.val -
                      ((ar : ℂ)⁻¹) * (K i.val.val a0 * K a0 j.val.val)) := by
                  rw [hdetS1w]
                  rfl
                calc
                  ((ar * qVal p1 T : ℝ) : ℂ) = (ar : ℂ) * (qVal p1 T : ℂ) := by
                    push_cast
                    ring
                  _ = (ar : ℂ) * minor S1 T := by rw [hp1_q T]
                  _ = minor K (lift1 a0 T) := by
                    rw [minor_lift1_schur a0 K T (by rw [haeq]; exact hne0), haeq,
                      hdetS1i]
                  _ = minor K A := by rw [← hAeq]
              · rw [if_neg hA]
                let T := down a0 A
                let Msub : Matrix T T ℂ := fun i j => K i.val.val j.val.val
                let uT : T → ℂ := fun i => K i.val.val a0
                let vT : T → ℂ := fun j => K a0 j.val.val
                have hAeq : lift0 a0 T = A := lift0_down_of_not_mem a0 hA
                have hne0 : (ar : ℂ) ≠ 0 := by
                  intro hzero
                  have hre := congrArg Complex.re hzero
                  simp at hre
                  linarith
                have hne1 : 1 - (ar : ℂ) ≠ 0 := by
                  intro hzero
                  have hre := congrArg Complex.re hzero
                  simp [Complex.sub_re] at hre
                  linarith
                have hdetS0w : minor S0 T =
                    (Msub + ((1 - (ar : ℂ))⁻¹) •
                      Matrix.of (fun i j : T => uT i * vT j)).det := by
                  rfl
                have hdetS1w : minor S1 T =
                    (Msub - ((ar : ℂ)⁻¹) •
                      Matrix.of (fun i j : T => uT i * vT j)).det := by
                  rfl
                have hweight := weighted_det_rank_one (A := Msub) (u := uT) (v := vT)
                  (a := (ar : ℂ)) hne0 hne1
                calc
                  (((1 - ar) * qVal p0 T + ar * qVal p1 T : ℝ) : ℂ) =
                      (1 - (ar : ℂ)) * (qVal p0 T : ℂ) +
                        (ar : ℂ) * (qVal p1 T : ℂ) := by
                    push_cast
                    ring
                  _ = (1 - (ar : ℂ)) * minor S0 T +
                        (ar : ℂ) * minor S1 T := by
                    rw [hp0_q T, hp1_q T]
                  _ = (1 - (ar : ℂ)) *
                        (Msub + ((1 - (ar : ℂ))⁻¹) •
                          Matrix.of (fun i j : T => uT i * vT j)).det +
                        (ar : ℂ) *
                        (Msub - ((ar : ℂ)⁻¹) •
                          Matrix.of (fun i j : T => uT i * vT j)).det := by
                    rw [hdetS0w, hdetS1w]
                  _ = Msub.det := hweight
                  _ = minor K A := by
                    rw [← hAeq, minor_lift0]
          · -- ar = 1
            have hKdiag1 : K a0 a0 = 1 := by
              rw [haeq, har_one]; simp
            have h1Kdiag0 : (1 - K) a0 a0 = 0 := by
              simp [hKdiag1]
            obtain ⟨h1col, h1row⟩ :=
              psd_diag_zero_columns_rows h1K.isHermitian h1K h1Kdiag0
            have hcol_off : ∀ i : γ, i ≠ a0 → K i a0 = 0 := by
              intro i hi
              have h := h1col i
              have h1entry : (1 : Matrix γ γ ℂ) i a0 = 0 := by
                simp [Matrix.one_apply, hi]
              have h' : (1 - K) i a0 = - K i a0 := by
                simp [Matrix.sub_apply, h1entry]
              rw [h'] at h
              simpa using h
            have hrow_off : ∀ j : γ, j ≠ a0 → K a0 j = 0 := by
              intro j hj
              have h := h1row j
              have hne : a0 ≠ j := fun h0 => hj h0.symm
              have h1entry : (1 : Matrix γ γ ℂ) a0 j = 0 := by
                simp [Matrix.one_apply, hne]
              have h' : (1 - K) a0 j = - K a0 j := by
                simp [Matrix.sub_apply, h1entry]
              rw [h'] at h
              simpa using h
            refine ⟨extend a0 0 1 pbase pbase, ?_, ?_, ?_⟩
            · intro S
              exact extend_nonneg a0 0 1 pbase pbase (by norm_num) (by norm_num)
                hpbase_nn hpbase_nn S
            · rw [sum_extend a0 0 1 pbase pbase, hpbase_sum]
              norm_num
            · intro A
              rw [extend_q_formula]
              by_cases hA : a0 ∈ A
              · rw [if_pos hA]
                let T := down a0 A
                have hAeq : A = lift1 a0 T := (insert_lift0_down a0 hA).symm
                have hmin_eq : minor K A = minor (Kβ a0 K) T := by
                  rw [hAeq, minor_lift1]
                  have hB0 : Matrix.replicateCol (Fin 1)
                      (fun i : T => K i.val.val a0) = (0 : Matrix T (Fin 1) ℂ) := by
                    ext i j; simp [hcol_off i.val.val i.val.property]
                  have hC0 : Matrix.replicateRow (Fin 1)
                      (fun j : T => K a0 j.val.val) = (0 : Matrix (Fin 1) T ℂ) := by
                    ext i j; simp [hrow_off j.val.val j.val.property]
                  have hD1 : (fun _ _ : Fin 1 => K a0 a0) =
                      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
                    ext i j; fin_cases i; fin_cases j; simp [hKdiag1]
                  have hdet := Matrix.det_fromBlocks_zero₂₁
                    (fun i j : T => K i.val.val j.val.val)
                    (0 : Matrix T (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
                  rw [hB0, hC0, hD1]
                  simpa [minor, Kβ] using hdet
                have hq := hpbase_q T
                rw [hmin_eq]
                simpa using hq
              · rw [if_neg hA]
                let T := down a0 A
                have hAeq : lift0 a0 T = A := lift0_down_of_not_mem a0 hA
                have hqtarget : (qVal pbase T : ℂ) = minor K A := by
                  rw [← hAeq, minor_lift0]
                  simpa [minor, Kβ, T] using hpbase_q T
                simpa using hqtarget
      · -- empty type
        haveI : IsEmpty γ := not_nonempty_iff.mp hne
        let p : Finset γ → ℝ := fun S => if S = ∅ then 1 else 0
        have hsum1 : (∑ S : Finset γ, p S) = 1 := by
          have hsum0 : (∑ S : Finset γ, p S) = p ∅ := by
            apply Finset.sum_eq_single ∅
            · intro S _ hS
              simp [p, hS]
            · intro h
              exact absurd (Finset.mem_univ ∅) h
          rw [hsum0]
          simp [p]
        refine ⟨p, ?_, hsum1, ?_⟩
        · intro S
          unfold p
          split_ifs <;> norm_num
        · intro A
          have hA0 : A = ∅ := Finset.eq_empty_of_isEmpty A
          rw [hA0]
          have hq : qVal p ∅ = 1 := by
            simpa [qVal] using hsum1
          rw [hq]
          have hmin : minor K ∅ = 1 := by
            unfold minor
            exact Matrix.det_isEmpty
          rw [hmin]
          norm_num
  exact hP (Fintype.card α) K rfl hKherm hKpsd h1K

private lemma hermitian_psd_of_pointwise {α : Type} [Fintype α] [DecidableEq α]
    (K : Matrix α α ℂ)
    (hHermP : ∀ i j : α, K i j = star (K j i))
    (hq : ∀ x : α → ℂ,
      let q := (∑ i, ∑ j, star (x i) * K i j * x j).re
      0 ≤ q ∧ q ≤ ∑ i, ‖x i‖ ^ 2) :
    K.IsHermitian ∧ K.PosSemidef ∧ (1 - K).PosSemidef := by
  classical
  have hKherm : K.IsHermitian :=
    (Matrix.IsHermitian.ext_iff).mpr (fun i j => (hHermP i j).symm)
  have hdot : ∀ x : α → ℂ,
      star x ⬝ᵥ K *ᵥ x = ∑ i, ∑ j, star (x i) * K i j * x j := by
    intro x
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hnorm : ∀ x : α → ℂ,
      star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.ofReal_sum]
    calc
      star x ⬝ᵥ x = ∑ i, star (x i) * x i := by
        simp [dotProduct]
      _ = ∑ i, ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq]
  have hKpsd : K.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hKherm fun x => by
      have hqx := hq x
      dsimp only at hqx
      have hq0 : 0 ≤ (star x ⬝ᵥ K *ᵥ x).re := by
        simpa [hdot x] using hqx.1
      have him : (star x ⬝ᵥ K *ᵥ x).im = 0 := by
        simpa using hKherm.im_star_dotProduct_mulVec_self x
      exact Complex.nonneg_iff.mpr ⟨hq0, by simpa using him.symm⟩
  have h1K : (1 - K).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.sub hKherm) fun x => by
        have hqx := hq x
        dsimp only at hqx
        have hqle : (star x ⬝ᵥ K *ᵥ x).re ≤ ∑ i, ‖x i‖ ^ 2 := by
          simpa [hdot x] using hqx.2
        have him : (star x ⬝ᵥ K *ᵥ x).im = 0 := by
          simpa using hKherm.im_star_dotProduct_mulVec_self x
        have hsub : star x ⬝ᵥ (1 - K) *ᵥ x =
            ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) - star x ⬝ᵥ K *ᵥ x := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm x]
        rw [hsub]
        refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
        · rw [Complex.sub_re]
          have hre : (((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ)).re = ∑ i, ‖x i‖ ^ 2 :=
            Complex.ofReal_re _
          rw [hre]
          linarith
        · rw [Complex.sub_im]
          have himA : (((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ)).im = 0 :=
            Complex.ofReal_im _
          rw [himA, him]
          simp
  exact ⟨hKherm, hKpsd, h1K⟩

private lemma det_one_add_diag_mul {α : Type} [Fintype α] [DecidableEq α]
    (K : Matrix α α ℂ) (g : α → ℂ) :
    (1 + Matrix.diagonal g * K).det =
      ∑ s : Finset α, (∏ i ∈ s, g i) *
        (K.submatrix (Subtype.val : s → α) (Subtype.val : s → α)).det := by
  classical
  let D := (Matrix.detRowAlternating : (α → ℂ) [⋀^α]→ₗ[ℂ] ℂ)
  rw [Matrix.det, add_comm]
  change D (fun i => (Matrix.diagonal g * K) i + (1 : Matrix α α ℂ) i) = _
  conv_lhs => rw [show (fun i => (Matrix.diagonal g * K) i + (1 : Matrix α α ℂ) i) =
    (fun i => (Matrix.diagonal g * K) i) + (fun i => (1 : Matrix α α ℂ) i) from rfl]
  conv_lhs => rw [D.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  let c : α → ℂ := fun i => if i ∈ s then g i else 1
  let M : Matrix α α ℂ := Matrix.of (s.piecewise (fun i => K i) (fun i => (1 : Matrix α α ℂ) i))
  have hrow : s.piecewise (fun i => (Matrix.diagonal g * K) i)
      (fun i => (1 : Matrix α α ℂ) i) = Matrix.diagonal c * M := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hi : i ∈ s
    · simp [M, c, Finset.piecewise, hi, Matrix.diagonal_mul]
    · simp [M, c, Finset.piecewise, hi]
  rw [hrow]
  change (Matrix.diagonal c * M).det = _
  rw [Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ i : α, c i) = ∏ i ∈ s, g i := by
    simp only [c]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ) (fun i => i ∈ s)]
    have h1 : (Finset.univ.filter (fun i => i ∈ s)) = s := by ext i; simp
    have h2 : (Finset.univ.filter (fun i => i ∉ s)) = Finset.univ \ s := by ext i; simp
    rw [h1, h2]
    simp
  rw [hprod]
  congr 1
  have hM : M = Matrix.of (s.piecewise K (1 : Matrix α α ℂ)) := by
    ext i j; rfl
  rw [hM]
  exact Matrix.det_piecewise_one_eq_submatrix_det K s

private lemma generating_identity {α : Type} [Fintype α] [DecidableEq α]
    (K : Matrix α α ℂ) (p : Finset α → ℝ)
    (hpq : ∀ A : Finset α, (qVal p A : ℂ) = minor K A)
    (g : α → ℝ) :
    ((∑ S : Finset α, p S * ∏ i ∈ S, (1 + g i) : ℝ) : ℂ) =
      (1 + Matrix.diagonal (fun i => (g i : ℂ)) * K).det := by
  classical
  have hZcast : ((∑ S : Finset α, p S * ∏ i ∈ S, (1 + g i) : ℝ) : ℂ) =
      ∑ S : Finset α, (p S : ℂ) * ∏ i ∈ S, (1 + (g i : ℂ)) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast
    rfl
  rw [hZcast]
  have hprod : ∀ S : Finset α,
      (∏ i ∈ S, (1 + (g i : ℂ))) =
        ∑ A ∈ S.powerset, ∏ i ∈ A, (g i : ℂ) := by
    intro S
    exact Finset.prod_one_add S
  simp_rw [hprod]
  simp_rw [Finset.mul_sum]
  have hpow : ∀ S : Finset α,
      (∑ A ∈ S.powerset, (p S : ℂ) * ∏ i ∈ A, (g i : ℂ)) =
        ∑ A : Finset α,
          if A ⊆ S then (p S : ℂ) * ∏ i ∈ A, (g i : ℂ) else 0 := by
    intro S
    have hf : S.powerset = Finset.univ.filter (fun A : Finset α => A ⊆ S) := by
      ext A
      simp [Finset.mem_powerset]
    rw [← Finset.sum_filter, ← hf]
  simp_rw [hpow]
  rw [Finset.sum_comm]
  have hinner : ∀ A : Finset α,
      (∑ S : Finset α,
          if A ⊆ S then (p S : ℂ) * ∏ i ∈ A, (g i : ℂ) else 0) =
        (qVal p A : ℂ) * ∏ i ∈ A, (g i : ℂ) := by
    intro A
    rw [← Finset.sum_filter]
    rw [← Finset.sum_mul]
    congr 1
    rw [qVal, Complex.ofReal_sum]
  simp_rw [hinner]
  have hfinal : (∑ A : Finset α, (qVal p A : ℂ) * ∏ i ∈ A, (g i : ℂ)) =
      ∑ A : Finset α, (∏ i ∈ A, (g i : ℂ)) * minor K A := by
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hpq A]
    ring
  rw [hfinal]
  exact (det_one_add_diag_mul K (fun i => (g i : ℂ))).symm

private lemma minor_union_disjoint {α : Type} [Fintype α] [DecidableEq α]
    (K : Matrix α α ℂ) (hKherm : K.IsHermitian)
    {A B : Finset α} (hAB : Disjoint A B)
    (h0 : ∀ i ∈ A, ∀ j ∈ B, K i j = 0) :
    minor K (A ∪ B) = minor K A * minor K B := by
  classical
  have hHerm : ∀ i j : α, star (K j i) = K i j :=
    (Matrix.IsHermitian.ext_iff).mp hKherm
  have hnotA : ∀ b : B, b.val ∉ A := by
    intro b hb
    exact (Finset.disjoint_left.mp hAB hb b.property)
  let e : (A ∪ B : Finset α) ≃ A ⊕ B :=
  { toFun := fun x =>
      if h : x.val ∈ A then Sum.inl ⟨x.val, h⟩
      else Sum.inr ⟨x.val, by
        have hx := Finset.mem_union.mp x.property
        exact hx.resolve_left h⟩
    invFun := fun z => match z with
      | Sum.inl a => ⟨a.val, Finset.mem_union_left B a.property⟩
      | Sum.inr b => ⟨b.val, Finset.mem_union_right A b.property⟩
    left_inv := by
      intro x
      by_cases h : x.val ∈ A
      · simp only [h, dite_true]
      · simp only [h, dite_false]
    right_inv := by
      intro z
      rcases z with a | b
      · simp only [a.property, dite_true]
      · simp only [hnotA b, dite_false] }
  let MS : Matrix (A ∪ B : Finset α) (A ∪ B : Finset α) ℂ :=
    fun x y => K x.val y.val
  let MA : Matrix A A ℂ := fun i j => K i.val j.val
  let MB : Matrix B B ℂ := fun i j => K i.val j.val
  let MAB : Matrix A B ℂ := fun i j => K i.val j.val
  have hblock : MS.submatrix e.symm e.symm = Matrix.fromBlocks MA MAB 0 MB := by
    ext z w
    rcases z with a | b
    · rcases w with a' | b'
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
        simp [e, MS, MA]
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂]
        simp [e, MS, MAB]
    · rcases w with a' | b'
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁]
        have hzb : K b.val a'.val = 0 := by
          have hh := hHerm b.val a'.val
          rw [h0 a'.val a'.property b.val b.property] at hh
          simpa using hh.symm
        simp [e, MS, hnotA b, hzb]
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
        simp [e, MS, MB, hnotA b, hnotA b']
  have hdet := Matrix.det_submatrix_equiv_self e.symm MS
  have hdetMS : MS.det = MA.det * MB.det := by
    rw [← hdet, hblock]
    exact Matrix.det_fromBlocks_zero₂₁ MA MAB MB
  simpa [minor, MS, MA, MB] using hdetMS

private lemma log_bound_of_dpp {α : Type} [Fintype α] [DecidableEq α]
    (K : Matrix α α ℂ) (hKherm : K.IsHermitian) (hKpsd : K.PosSemidef)
    (h1K : (1 - K).PosSemidef)
    (p : Finset α → ℝ) (hp_nonneg : ∀ S, 0 ≤ p S) (hp_sum : ∑ S, p S = 1)
    (hpq : ∀ A : Finset α, (qVal p A : ℂ) = minor K A)
    (g : α → ℝ) (hg : ∀ i, -1 < g i) :
    let Z := ∑ S : Finset α, p S * ∏ i ∈ S, (1 + g i)
    0 < Z ∧ Real.log Z ≤ ∑ i, g i * (K i i).re := by
  classical
  intro Z
  have hp_exists : ∃ S : Finset α, 0 < p S := by
    by_contra h
    push_neg at h
    have hzero : ∀ S : Finset α, p S = 0 := fun S => le_antisymm (h S) (hp_nonneg S)
    have hsum0 : (∑ S : Finset α, p S) = 0 := by simp [hzero]
    linarith
  obtain ⟨S0, hS0pos⟩ := hp_exists
  have hterm_nonneg : ∀ S ∈ (Finset.univ : Finset (Finset α)),
      0 ≤ p S * ∏ i ∈ S, (1 + g i) := by
    intro S _
    apply mul_nonneg (hp_nonneg S)
    apply Finset.prod_nonneg
    intro i _
    linarith [hg i]
  have hterm_pos : 0 < p S0 * ∏ i ∈ S0, (1 + g i) := by
    apply mul_pos hS0pos
    apply Finset.prod_pos
    intro i _
    linarith [hg i]
  have hZpos : 0 < Z := by
    exact Finset.sum_pos' hterm_nonneg ⟨S0, Finset.mem_univ S0, hterm_pos⟩
  let Dg : Matrix α α ℂ := Matrix.diagonal (fun i => (g i : ℂ))
  let Dh : Matrix α α ℂ := Matrix.diagonal (fun i => ((1 + g i : ℝ) : ℂ))
  let S : Matrix α α ℂ := CFC.sqrt K
  have hK_nonneg : (0 : Matrix α α ℂ) ≤ K := Matrix.nonneg_iff_posSemidef.mpr hKpsd
  have hSsq : S * S = K := CFC.sqrt_mul_sqrt_self K hK_nonneg
  have hSnonneg : (0 : Matrix α α ℂ) ≤ S := CFC.sqrt_nonneg K
  have hSherm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp hSnonneg).isHermitian
  let M : Matrix α α ℂ := 1 + S * Dg * S
  have hZdet : (Z : ℂ) = M.det := by
    have hgen := generating_identity K p hpq g
    calc
      (Z : ℂ) = (1 + Matrix.diagonal (fun i => (g i : ℂ)) * K).det := hgen
      _ = (1 + Dg * K).det := rfl
      _ = (1 + Dg * (S * S)).det := by rw [hSsq]
      _ = (1 + (Dg * S) * S).det := by rw [Matrix.mul_assoc]
      _ = (1 + S * (Dg * S)).det := Matrix.det_one_add_mul_comm (Dg * S) S
      _ = (1 + S * Dg * S).det := by rw [Matrix.mul_assoc]
      _ = M.det := rfl
  have hDg_eq : Dh = 1 + Dg := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Dh, Dg, Matrix.diagonal_apply]
    · simp [Dh, Dg, Matrix.diagonal_apply, hij]
  have hDhpsd : Dh.PosSemidef := by
    rw [show Dh = Matrix.diagonal (fun i => ((1 + g i : ℝ) : ℂ)) from rfl,
      Matrix.posSemidef_diagonal_iff]
    intro i
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · have hpos : 0 ≤ 1 + g i := by linarith [hg i]
      simpa using hpos
    · exact (Complex.ofReal_im (1 + g i)).symm
  have hSDhS_psd : (S * Dh * S).PosSemidef := by
    have h := hDhpsd.conjTranspose_mul_mul_same S
    rwa [hSherm.eq] at h
  have hM_eq : M = (1 - K) + S * Dh * S := by
    rw [hDg_eq]
    change 1 + S * Dg * S = (1 - K) + S * (1 + Dg) * S
    rw [← hSsq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hMpsd : M.PosSemidef := by
    have h := h1K.add hSDhS_psd
    rwa [← hM_eq] at h
  have hMdet_ne : M.det ≠ 0 := by
    intro hzero
    have hZzero : (Z : ℂ) = 0 := by rw [hZdet, hzero]
    have hZ0 : Z = 0 := Complex.ofReal_eq_zero.mp hZzero
    linarith
  have hMpd : M.PosDef := (hMpsd.posDef_iff_det_ne_zero).mpr hMdet_ne
  have hMdet_real : M.det = (Z : ℂ) := hZdet.symm
  have hprodZ : Z = ∏ i, hMpd.isHermitian.eigenvalues i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, ← hMdet_real, hMpd.isHermitian.det_eq_prod_eigenvalues]
    rfl
  have hlogZ : Real.log Z =
      ∑ i, Real.log (hMpd.isHermitian.eigenvalues i) := by
    rw [hprodZ]
    exact Real.log_prod (fun i _ => ne_of_gt (hMpd.eigenvalues_pos i))
  have hsum_log_le :
      (∑ i, Real.log (hMpd.isHermitian.eigenvalues i)) ≤
        ∑ i, (hMpd.isHermitian.eigenvalues i - 1) := by
    apply Finset.sum_le_sum
    intro i _
    exact Real.log_le_sub_one_of_pos (hMpd.eigenvalues_pos i)
  have htrace_s : (S * Dg * S).trace = (Dg * K).trace := by
    rw [Matrix.trace_mul_comm (S * Dg) S]
    rw [← Matrix.mul_assoc]
    rw [hSsq, Matrix.trace_mul_comm K Dg]
  have hDgK_trace : (Dg * K).trace = ∑ i, (g i : ℂ) * K i i := by
    have hentry : ∀ i, (Dg * K) i i = (g i : ℂ) * K i i := by
      intro i
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [Dg, Matrix.diagonal_apply]
      · intro j _ hj
        have hji : i ≠ j := fun h => hj h.symm
        simp [Dg, Matrix.diagonal_apply, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp [Matrix.trace, Matrix.diag, hentry]
  have htraceM : M.trace =
      (Fintype.card α : ℂ) + ∑ i, (g i : ℂ) * K i i := by
    change (1 + S * Dg * S).trace = _
    rw [Matrix.trace_add, Matrix.trace_one, htrace_s, hDgK_trace]
  have hKdiag_real : ∀ i, K i i = ((K i i).re : ℂ) := by
    intro i
    have hconj : star (K i i) = K i i :=
      (Matrix.IsHermitian.ext_iff).mp hKherm i i
    have hre : ((K i i).re : ℂ) = K i i :=
      (Complex.conj_eq_iff_re).mp (by simpa [Complex.star_def] using hconj)
    exact hre.symm
  have htraceM_realcast : M.trace =
      (((Fintype.card α : ℝ) + ∑ i, g i * (K i i).re : ℝ) : ℂ) := by
    rw [htraceM]
    have hR : (((Fintype.card α : ℝ) + ∑ i, g i * (K i i).re : ℝ) : ℂ) =
        (Fintype.card α : ℂ) + ∑ i, (g i : ℂ) * K i i := by
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← hKdiag_real i]
    rw [hR]
  have heig_trace : M.trace =
      ((∑ i, hMpd.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hMpd.isHermitian.trace_eq_sum_eigenvalues, Complex.ofReal_sum]
    rfl
  have htrace_sum_eq : (∑ i, hMpd.isHermitian.eigenvalues i) =
      (Fintype.card α : ℝ) + ∑ i, g i * (K i i).re := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    calc
      (∑ i, (hMpd.isHermitian.eigenvalues i : ℂ)) = M.trace :=
        (hMpd.isHermitian.trace_eq_sum_eigenvalues).symm
      _ = (((Fintype.card α : ℝ) + ∑ i, g i * (K i i).re : ℝ) : ℂ) :=
        htraceM_realcast
  have hsum_const_one : (∑ _i : α, (1 : ℝ)) = (Fintype.card α : ℝ) := by
    simp
  have hsum_eig_minus_card :
      (∑ i, (hMpd.isHermitian.eigenvalues i - 1)) =
        ∑ i, g i * (K i i).re := by
    rw [Finset.sum_sub_distrib, hsum_const_one, htrace_sum_eq]
    ring
  have hZlogbound : Real.log Z ≤ ∑ i, g i * (K i i).re := by
    rw [hlogZ]
    calc
      (∑ i, Real.log (hMpd.isHermitian.eigenvalues i)) ≤
          ∑ i, (hMpd.isHermitian.eigenvalues i - 1) := hsum_log_le
      _ = ∑ i, g i * (K i i).re := hsum_eig_minus_card
  exact ⟨hZpos, hZlogbound⟩

end Basic

end KSub


theorem Conjectures.TriangleLogSaving.K012V2 :
∀ (m : ℕ) (K : Matrix (Fin m) (Fin m) ℂ), (∀ i j, K i j = star (K j i)) →
 (∀ x : Fin m → ℂ,
   let q := (∑ i, ∑ j, star (x i)*K i j*x j).re
   0 ≤ q ∧ q ≤ ∑ i, ‖x i‖^2) →
∃ p : Finset (Fin m) → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
let q : Finset (Fin m) → ℝ := fun A =>
 ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => A ⊆ S), p S
(∀ A : Finset (Fin m), (q A:ℂ) = Matrix.det (fun i j : A => K i.val j.val)) ∧
(∀ A B : Finset (Fin m), Disjoint A B → (∀ i ∈ A, ∀ j ∈ B, K i j = 0) →
 q (A ∪ B) = q A*q B) ∧
∀ g : Fin m → ℝ, let Z := ∑ S, p S * ∏ i ∈ S, (1+g i)
(Z:ℂ) = (1 + Matrix.diagonal (fun i => (g i:ℂ))*K).det ∧
((∀ i, -1 < g i) → 0 < Z ∧ Real.log Z ≤ ∑ i, g i*(K i i).re) := by
  intro m K hHermP hq
  obtain ⟨hKherm, hKpsd, h1K⟩ := KSub.hermitian_psd_of_pointwise K hHermP hq
  obtain ⟨p, hp_nn, hp_sum, hpq⟩ := KSub.dpp_exists K hKherm hKpsd h1K
  refine ⟨p, hp_nn, hp_sum, ?_⟩
  dsimp only
  constructor
  · intro A
    simpa [KSub.qVal, KSub.minor] using hpq A
  · constructor
    · intro A B hAB h0
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul]
      have hleft : ((∑ S ∈ Finset.univ.filter
          (fun S : Finset (Fin m) => (A ∪ B) ⊆ S), p S : ℝ) : ℂ) =
          KSub.minor K (A ∪ B) := by
        simpa [KSub.qVal] using hpq (A ∪ B)
      have hA : ((∑ S ∈ Finset.univ.filter
          (fun S : Finset (Fin m) => A ⊆ S), p S : ℝ) : ℂ) =
          KSub.minor K A := by
        simpa [KSub.qVal] using hpq A
      have hB : ((∑ S ∈ Finset.univ.filter
          (fun S : Finset (Fin m) => B ⊆ S), p S : ℝ) : ℂ) =
          KSub.minor K B := by
        simpa [KSub.qVal] using hpq B
      rw [hleft, hA, hB]
      exact KSub.minor_union_disjoint K hKherm hAB h0
    · intro g
      constructor
      · exact KSub.generating_identity K p hpq g
      · intro hg
        exact KSub.log_bound_of_dpp K hKherm hKpsd h1K p hp_nn hp_sum hpq g hg
