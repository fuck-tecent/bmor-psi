import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Base

namespace GreenTao
noncomputable section
open Finset BigOperators

/-! ### Helpers: points of the 2-blow-up indexed by sets of coordinates -/

/-- The point whose coordinates in `T` come from `x1`, the other ones from `x0`. -/
private def blk3_pt {k : ℕ} {α : Type*} (T : Finset (Fin k)) (x0 x1 : Fin k → α) :
    Fin k → α :=
  fun l => if l ∈ T then x1 l else x0 l

private theorem blk3_pt_empty {k : ℕ} {α : Type*} (x0 x1 : Fin k → α) :
    blk3_pt ∅ x0 x1 = x0 := by
  funext l
  simp [blk3_pt]

private theorem blk3_pt_insert {k : ℕ} {α : Type*} (T : Finset (Fin k)) (i : Fin k)
    (hi : i ∉ T) (x0 x1 : Fin k → α) :
    blk3_pt (insert i T) x0 x1 = blk3_pt T (Function.update x0 i (x1 i)) x1 := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp [blk3_pt, hi]
  · simp [blk3_pt, hl]

private theorem blk3_pt_upd0 {k : ℕ} {α : Type*} (T : Finset (Fin k)) (i : Fin k)
    (hi : i ∉ T) (x0 x1 : Fin k → α) (a : α) :
    blk3_pt T (Function.update x0 i a) x1 = Function.update (blk3_pt T x0 x1) i a := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp [blk3_pt, hi]
  · simp [blk3_pt, hl]

private theorem blk3_pt_upd1 {k : ℕ} {α : Type*} (T : Finset (Fin k)) (i : Fin k)
    (hi : i ∉ T) (x0 x1 : Fin k → α) (a : α) :
    blk3_pt T x0 (Function.update x1 i a) = blk3_pt T x0 x1 := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp [blk3_pt, hi]
  · simp [blk3_pt, hl]

private theorem blk3_indep_upd {k : ℕ} {α : Type*} {j : Fin k} {g : (Fin k → α) → ℝ}
    (hg : IndepOf j g) (y : Fin k → α) (a : α) : g (Function.update y j a) = g y :=
  hg _ _ (fun _ hi => Function.update_of_ne hi a y)

/-! ### Doubling a coordinate -/

private def blk3_eqv {k : ℕ} {α : Type*} (i : Fin k) : (Fin k → α) × α ≃ (Fin k → α) × α where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun q := (Function.update q.1 i q.2, q.1 i)
  left_inv p := by simp
  right_inv q := by simp

private theorem blk3_double {k N : ℕ} [NeZero N] (i : Fin k) (G : (Fin k → ZMod N) → ℝ) :
    ∑ x : Fin k → ZMod N, ∑ a : ZMod N, G (Function.update x i a) =
      (N : ℝ) * ∑ x, G x := by
  rw [← Fintype.sum_prod_type' (fun x a => G (Function.update x i a)),
    Fintype.sum_equiv (blk3_eqv i) (fun p => G (Function.update p.1 i p.2)) (fun q => G q.1)
      (fun p => rfl),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [Finset.mul_sum]

private theorem blk3_sum_coord {k N : ℕ} [NeZero N] (j₀ : Fin k) (G : ZMod N → ℝ) :
    (N : ℝ) * ∑ x1 : Fin k → ZMod N, G (x1 j₀) = (N : ℝ) ^ k * ∑ a : ZMod N, G a := by
  have h := blk3_double j₀ (fun x1 : Fin k → ZMod N => G (x1 j₀))
  simp only [Function.update_self] at h
  rw [← h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

private def blk3_S {k N : ℕ} [NeZero N] (i : Fin k) (R : (Fin k → ZMod N) → (Fin k → ZMod N) → ℝ)
    (x0 x1 : Fin k → ZMod N) : ℝ :=
  ∑ a : ZMod N, R (Function.update x0 i a) x1

/-- One weighted Cauchy-Schwarz step: the factor `U` (majorised by `V`) ignores coordinate `i`,
and `R` is averaged over coordinate `i` and doubled. -/
private theorem blk3_cs_step {k N : ℕ} [NeZero N] (i : Fin k)
    (U V R : (Fin k → ZMod N) → (Fin k → ZMod N) → ℝ)
    (hUV : ∀ x0 x1, |U x0 x1| ≤ V x0 x1)
    (hU0 : ∀ x0 x1 a, U (Function.update x0 i a) x1 = U x0 x1)
    (hV0 : ∀ x0 x1 a, V (Function.update x0 i a) x1 = V x0 x1)
    (hV1 : ∀ x0 x1 a, V x0 (Function.update x1 i a) = V x0 x1)
    (hR1 : ∀ x0 x1 a, R x0 (Function.update x1 i a) = R x0 x1) :
    (∑ x0, ∑ x1, U x0 x1 * R x0 x1) ^ 2 ≤
      (∑ x0, ∑ x1, V x0 x1) *
        ∑ x0, ∑ x1, V x0 x1 * (R x0 x1 * R (Function.update x0 i (x1 i)) x1) ∧
    0 ≤ ∑ x0, ∑ x1, V x0 x1 * (R x0 x1 * R (Function.update x0 i (x1 i)) x1) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hV : ∀ x0 x1, 0 ≤ V x0 x1 := fun x0 x1 => (abs_nonneg _).trans (hUV x0 x1)
  have hS0 : ∀ x0 x1 a, blk3_S i R (Function.update x0 i a) x1 = blk3_S i R x0 x1 := by
    intro x0 x1 a
    simp only [blk3_S, Function.update_idem]
  have h1 : ∑ x0, ∑ x1, U x0 x1 * blk3_S i R x0 x1 =
      (N : ℝ) * ∑ x0, ∑ x1, U x0 x1 * R x0 x1 := by
    rw [Finset.sum_comm (f := fun x0 x1 => U x0 x1 * blk3_S i R x0 x1),
      Finset.sum_comm (f := fun x0 x1 => U x0 x1 * R x0 x1), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x1 _ => ?_)
    rw [← blk3_double i (fun x0 => U x0 x1 * R x0 x1)]
    refine Finset.sum_congr rfl (fun x0 _ => ?_)
    simp only [hU0, blk3_S, Finset.mul_sum]
  have h2 : (∑ x0, ∑ x1, U x0 x1 * blk3_S i R x0 x1) ^ 2 ≤
      (∑ x0, ∑ x1, V x0 x1) * ∑ x0, ∑ x1, V x0 x1 * blk3_S i R x0 x1 ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun x0 x1 => U x0 x1 * blk3_S i R x0 x1),
      ← Fintype.sum_prod_type' (fun x0 x1 => V x0 x1),
      ← Fintype.sum_prod_type' (fun x0 x1 => V x0 x1 * blk3_S i R x0 x1 ^ 2)]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro p _
      exact hV p.1 p.2
    · intro p _
      exact mul_nonneg (hV p.1 p.2) (sq_nonneg _)
    · intro p _
      have hU2 : U p.1 p.2 ^ 2 ≤ V p.1 p.2 ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hUV p.1 p.2) 2
      calc (U p.1 p.2 * blk3_S i R p.1 p.2) ^ 2
          = U p.1 p.2 ^ 2 * blk3_S i R p.1 p.2 ^ 2 := by ring
        _ ≤ V p.1 p.2 ^ 2 * blk3_S i R p.1 p.2 ^ 2 :=
          mul_le_mul_of_nonneg_right hU2 (sq_nonneg _)
        _ = V p.1 p.2 * (V p.1 p.2 * blk3_S i R p.1 p.2 ^ 2) := by ring
  have ha : ∀ x1, ∑ x0, V x0 x1 * blk3_S i R x0 x1 ^ 2 =
      (N : ℝ) * ∑ x0, V x0 x1 * R x0 x1 * blk3_S i R x0 x1 := by
    intro x1
    rw [← blk3_double i (fun x0 => V x0 x1 * R x0 x1 * blk3_S i R x0 x1)]
    refine Finset.sum_congr rfl (fun x0 _ => ?_)
    simp only [hV0, hS0]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [blk3_S]
    ring
  have hb : ∀ x0, ∑ x1, V x0 x1 * R x0 x1 * blk3_S i R x0 x1 =
      (N : ℝ) * ∑ x1, V x0 x1 * (R x0 x1 * R (Function.update x0 i (x1 i)) x1) := by
    intro x0
    rw [← blk3_double i (fun x1 => V x0 x1 * (R x0 x1 * R (Function.update x0 i (x1 i)) x1))]
    refine Finset.sum_congr rfl (fun x1 _ => ?_)
    simp only [hV1, hR1, Function.update_self]
    rw [blk3_S, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  have h3 : ∑ x0, ∑ x1, V x0 x1 * blk3_S i R x0 x1 ^ 2 =
      (N : ℝ) ^ 2 * ∑ x0, ∑ x1, V x0 x1 * (R x0 x1 * R (Function.update x0 i (x1 i)) x1) := by
    rw [Finset.sum_comm (f := fun x0 x1 => V x0 x1 * blk3_S i R x0 x1 ^ 2)]
    simp only [ha]
    rw [← Finset.mul_sum, Finset.sum_comm (f := fun x1 x0 => V x0 x1 * R x0 x1 * blk3_S i R x0 x1)]
    simp only [hb]
    rw [← Finset.mul_sum]
    ring
  have hnn : 0 ≤ ∑ x0, ∑ x1, V x0 x1 * blk3_S i R x0 x1 ^ 2 :=
    Finset.sum_nonneg (fun x0 _ => Finset.sum_nonneg
      (fun x1 _ => mul_nonneg (hV x0 x1) (sq_nonneg _)))
  constructor
  · have key : (N : ℝ) ^ 2 * (∑ x0, ∑ x1, U x0 x1 * R x0 x1) ^ 2 ≤
        (N : ℝ) ^ 2 * ((∑ x0, ∑ x1, V x0 x1) *
          ∑ x0, ∑ x1, V x0 x1 * (R x0 x1 * R (Function.update x0 i (x1 i)) x1)) := by
      calc (N : ℝ) ^ 2 * (∑ x0, ∑ x1, U x0 x1 * R x0 x1) ^ 2
          = (∑ x0, ∑ x1, U x0 x1 * blk3_S i R x0 x1) ^ 2 := by rw [h1]; ring
        _ ≤ (∑ x0, ∑ x1, V x0 x1) * ∑ x0, ∑ x1, V x0 x1 * blk3_S i R x0 x1 ^ 2 := h2
        _ = _ := by rw [h3]; ring
    exact le_of_mul_le_mul_left key (by positivity)
  · rw [h3] at hnn
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp hnn

/-! ### Stage products of the doubling induction -/

/-- Product of `f (j₀ ∈ T)` over the points `T ⊆ X`. -/
private def blk3_Q {k N : ℕ} (j₀ : Fin k) (X : Finset (Fin k))
    (f : Bool → (Fin k → ZMod N) → ℝ) (x0 x1 : Fin k → ZMod N) : ℝ :=
  ∏ T ∈ X.powerset, f (decide (j₀ ∈ T)) (blk3_pt T x0 x1)

private theorem blk3_Q_upd1 {k N : ℕ} (j₀ : Fin k) (X : Finset (Fin k))
    (f : Bool → (Fin k → ZMod N) → ℝ) (i : Fin k) (hi : i ∉ X) (x0 x1 : Fin k → ZMod N)
    (a : ZMod N) : blk3_Q j₀ X f x0 (Function.update x1 i a) = blk3_Q j₀ X f x0 x1 := by
  unfold blk3_Q
  refine Finset.prod_congr rfl (fun T hT => ?_)
  rw [blk3_pt_upd1 T i (fun h => hi (Finset.mem_powerset.mp hT h))]

private theorem blk3_Q_upd0 {k N : ℕ} (j₀ : Fin k) (X : Finset (Fin k))
    (f : Bool → (Fin k → ZMod N) → ℝ) (i : Fin k) (hi : i ∉ X) (hf : ∀ b, IndepOf i (f b))
    (x0 x1 : Fin k → ZMod N) (a : ZMod N) :
    blk3_Q j₀ X f (Function.update x0 i a) x1 = blk3_Q j₀ X f x0 x1 := by
  unfold blk3_Q
  refine Finset.prod_congr rfl (fun T hT => ?_)
  rw [blk3_pt_upd0 T i (fun h => hi (Finset.mem_powerset.mp hT h)), blk3_indep_upd (hf _)]

private theorem blk3_Q_double {k N : ℕ} (j₀ : Fin k) (X : Finset (Fin k))
    (f : Bool → (Fin k → ZMod N) → ℝ) (i : Fin k) (hi : i ∉ X) (hij : i ≠ j₀)
    (x0 x1 : Fin k → ZMod N) :
    blk3_Q j₀ (insert i X) f x0 x1 =
      blk3_Q j₀ X f x0 x1 * blk3_Q j₀ X f (Function.update x0 i (x1 i)) x1 := by
  unfold blk3_Q
  rw [Finset.prod_powerset_insert hi]
  congr 1
  refine Finset.prod_congr rfl (fun T hT => ?_)
  have hiT : i ∉ T := fun h => hi (Finset.mem_powerset.mp hT h)
  have hdec : decide (j₀ ∈ insert i T) = decide (j₀ ∈ T) := by
    simp [Finset.mem_insert, Ne.symm hij]
  rw [blk3_pt_insert T i hiT, hdec]

private theorem blk3_Q_single {k N : ℕ} (j₀ : Fin k) (f : Bool → (Fin k → ZMod N) → ℝ)
    (x0 x1 : Fin k → ZMod N) :
    blk3_Q j₀ (insert j₀ ∅) f x0 x1 = f false x0 * f true (Function.update x0 j₀ (x1 j₀)) := by
  unfold blk3_Q
  rw [Finset.prod_powerset_insert (Finset.notMem_empty j₀), Finset.powerset_empty,
    Finset.prod_singleton, Finset.prod_singleton, blk3_pt_insert ∅ j₀ (Finset.notMem_empty j₀),
    blk3_pt_empty, blk3_pt_empty]
  simp

/-- The summand at stage `D` of the doubling induction (doubled coordinates `D ∪ {j₀}`). -/
private def blk3_Psi {k N : ℕ} (j₀ : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (H M : Fin k → Bool → (Fin k → ZMod N) → ℝ) (D : Finset (Fin k))
    (x0 x1 : Fin k → ZMod N) : ℝ :=
  blk3_Q j₀ D (fun _ => F) x0 x1 *
    (∏ i ∈ D, blk3_Q j₀ ((insert j₀ D).erase i) (M i) x0 x1) *
    ∏ i ∈ univ.erase j₀ \ D, blk3_Q j₀ (insert j₀ D) (H i) x0 x1

private def blk3_R {k N : ℕ} (j₀ : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (H M : Fin k → Bool → (Fin k → ZMod N) → ℝ) (D : Finset (Fin k)) (i : Fin k)
    (x0 x1 : Fin k → ZMod N) : ℝ :=
  blk3_Q j₀ D (fun _ => F) x0 x1 *
    (∏ i' ∈ D, blk3_Q j₀ ((insert j₀ D).erase i') (M i') x0 x1) *
    ∏ i' ∈ (univ.erase j₀ \ D).erase i, blk3_Q j₀ (insert j₀ D) (H i') x0 x1

private def blk3_Phi {k N : ℕ} [NeZero N] (j₀ : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (H M : Fin k → Bool → (Fin k → ZMod N) → ℝ) (D : Finset (Fin k)) : ℝ :=
  ∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N, blk3_Psi j₀ F H M D x0 x1

private theorem blk3_notMem_insert {k : ℕ} {j₀ i : Fin k} {D : Finset (Fin k)} (hiD : i ∉ D)
    (hij : i ≠ j₀) : i ∉ insert j₀ D := by
  rw [Finset.mem_insert]
  rintro (h | h)
  · exact hij h
  · exact hiD h

private theorem blk3_Psi_split {k N : ℕ} (j₀ : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (H M : Fin k → Bool → (Fin k → ZMod N) → ℝ) (D : Finset (Fin k)) (i : Fin k)
    (hiD : i ∉ D) (hij : i ≠ j₀) (x0 x1 : Fin k → ZMod N) :
    blk3_Psi j₀ F H M D x0 x1 =
      blk3_Q j₀ (insert j₀ D) (H i) x0 x1 * blk3_R j₀ F H M D i x0 x1 := by
  have hmem : i ∈ univ.erase j₀ \ D := by
    rw [Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨⟨hij, Finset.mem_univ i⟩, hiD⟩
  unfold blk3_Psi blk3_R
  rw [← Finset.mul_prod_erase _ _ hmem]
  ring

private theorem blk3_Psi_insert {k N : ℕ} (j₀ : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (H M : Fin k → Bool → (Fin k → ZMod N) → ℝ) (D : Finset (Fin k)) (i : Fin k)
    (hiD : i ∉ D) (hij : i ≠ j₀) (x0 x1 : Fin k → ZMod N) :
    blk3_Psi j₀ F H M (insert i D) x0 x1 =
      blk3_Q j₀ (insert j₀ D) (M i) x0 x1 *
        (blk3_R j₀ F H M D i x0 x1 *
          blk3_R j₀ F H M D i (Function.update x0 i (x1 i)) x1) := by
  have hi' : i ∉ insert j₀ D := blk3_notMem_insert hiD hij
  unfold blk3_Psi blk3_R
  rw [blk3_Q_double j₀ D (fun _ => F) i hiD hij, Finset.prod_insert hiD]
  have e1 : (insert j₀ (insert i D)).erase i = insert j₀ D := by
    rw [Finset.insert_comm j₀ i D, Finset.erase_insert hi']
  rw [e1]
  have e2 : ∀ i' ∈ D, blk3_Q j₀ ((insert j₀ (insert i D)).erase i') (M i') x0 x1 =
      blk3_Q j₀ ((insert j₀ D).erase i') (M i') x0 x1 *
        blk3_Q j₀ ((insert j₀ D).erase i') (M i') (Function.update x0 i (x1 i)) x1 := by
    intro i' hi'D
    have hne : i ≠ i' := fun h => hiD (h ▸ hi'D)
    have e : (insert j₀ (insert i D)).erase i' = insert i ((insert j₀ D).erase i') := by
      rw [Finset.insert_comm j₀ i D, Finset.erase_insert_of_ne hne]
    rw [e, blk3_Q_double j₀ _ (M i') i (fun h => hi' (Finset.mem_of_mem_erase h)) hij]
  rw [Finset.prod_congr rfl e2, Finset.prod_mul_distrib, Finset.sdiff_insert,
    Finset.insert_comm j₀ i D]
  have e3 : ∀ i' ∈ (univ.erase j₀ \ D).erase i,
      blk3_Q j₀ (insert i (insert j₀ D)) (H i') x0 x1 =
        blk3_Q j₀ (insert j₀ D) (H i') x0 x1 *
          blk3_Q j₀ (insert j₀ D) (H i') (Function.update x0 i (x1 i)) x1 :=
    fun i' _ => blk3_Q_double j₀ _ (H i') i hi' hij x0 x1
  rw [Finset.prod_congr rfl e3, Finset.prod_mul_distrib]
  ring

private theorem blk3_R_upd1 {k N : ℕ} (j₀ : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (H M : Fin k → Bool → (Fin k → ZMod N) → ℝ) (D : Finset (Fin k)) (i : Fin k)
    (hiD : i ∉ D) (hij : i ≠ j₀) (x0 x1 : Fin k → ZMod N) (a : ZMod N) :
    blk3_R j₀ F H M D i x0 (Function.update x1 i a) = blk3_R j₀ F H M D i x0 x1 := by
  have hi' : i ∉ insert j₀ D := blk3_notMem_insert hiD hij
  unfold blk3_R
  rw [blk3_Q_upd1 j₀ D _ i hiD,
    Finset.prod_congr rfl (fun i' _ => blk3_Q_upd1 j₀ _ (M i') i
      (fun h => hi' (Finset.mem_of_mem_erase h)) x0 x1 a),
    Finset.prod_congr rfl (fun i' _ => blk3_Q_upd1 j₀ _ (H i') i hi' x0 x1 a)]

private theorem blk3_gdl_step {k N : ℕ} [NeZero N] (j₀ : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (H M : Fin k → Bool → (Fin k → ZMod N) → ℝ)
    (hH : ∀ i b, IndepOf i (H i b)) (hM : ∀ i b, IndepOf i (M i b))
    (hHM : ∀ i b x, |H i b x| ≤ M i b x) (D : Finset (Fin k)) (i : Fin k)
    (hiD : i ∉ D) (hij : i ≠ j₀) :
    blk3_Phi j₀ F H M D ^ 2 ≤
      (∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N, blk3_Q j₀ (insert j₀ D) (M i) x0 x1) *
        blk3_Phi j₀ F H M (insert i D) ∧
    0 ≤ blk3_Phi j₀ F H M (insert i D) := by
  have hi' : i ∉ insert j₀ D := blk3_notMem_insert hiD hij
  have hA : blk3_Phi j₀ F H M D = ∑ x0, ∑ x1,
      blk3_Q j₀ (insert j₀ D) (H i) x0 x1 * blk3_R j₀ F H M D i x0 x1 := by
    unfold blk3_Phi
    exact Finset.sum_congr rfl (fun x0 _ => Finset.sum_congr rfl
      (fun x1 _ => blk3_Psi_split j₀ F H M D i hiD hij x0 x1))
  have hB : blk3_Phi j₀ F H M (insert i D) = ∑ x0, ∑ x1,
      blk3_Q j₀ (insert j₀ D) (M i) x0 x1 *
        (blk3_R j₀ F H M D i x0 x1 * blk3_R j₀ F H M D i (Function.update x0 i (x1 i)) x1) := by
    unfold blk3_Phi
    exact Finset.sum_congr rfl (fun x0 _ => Finset.sum_congr rfl
      (fun x1 _ => blk3_Psi_insert j₀ F H M D i hiD hij x0 x1))
  rw [hA, hB]
  refine blk3_cs_step i _ _ _ ?_ ?_ ?_ ?_ ?_
  · intro x0 x1
    unfold blk3_Q
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun T _ => abs_nonneg _) (fun T _ => hHM _ _ _)
  · exact fun x0 x1 a => blk3_Q_upd0 j₀ _ (H i) i hi' (hH i) x0 x1 a
  · exact fun x0 x1 a => blk3_Q_upd0 j₀ _ (M i) i hi' (hM i) x0 x1 a
  · exact fun x0 x1 a => blk3_Q_upd1 j₀ _ (M i) i hi' x0 x1 a
  · exact fun x0 x1 a => blk3_R_upd1 j₀ F H M D i hiD hij x0 x1 a

/-- The doubling induction: `k - 1` weighted Cauchy-Schwarz steps. -/
private theorem blk3_gdl {k N : ℕ} [NeZero N] (j₀ : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (H M : Fin k → Bool → (Fin k → ZMod N) → ℝ)
    (hH : ∀ i b, IndepOf i (H i b)) (hM : ∀ i b, IndepOf i (M i b))
    (hHM : ∀ i b x, |H i b x| ≤ M i b x) (A : ℝ) (hA : 0 ≤ A)
    (hfirst : ∀ i, i ≠ j₀ → ∀ D : Finset (Fin k), i ∉ D →
      ∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N, blk3_Q j₀ (insert j₀ D) (M i) x0 x1 ≤ A)
    (D : Finset (Fin k)) (hD : j₀ ∉ D) :
    blk3_Phi j₀ F H M ∅ ^ (2 ^ D.card) ≤ A ^ (2 ^ D.card - 1) * blk3_Phi j₀ F H M D := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, pow_one, Nat.sub_self, one_mul, le_refl]
  | insert i D hiD ih =>
    have hij : i ≠ j₀ := fun h => hD (h ▸ Finset.mem_insert_self i D)
    have hD' : j₀ ∉ D := fun h => hD (Finset.mem_insert_of_mem h)
    have ih' := ih hD'
    obtain ⟨hstep, hY⟩ := blk3_gdl_step j₀ F H M hH hM hHM D i hiD hij
    have hB := hfirst i hij D hiD
    have hXY : blk3_Phi j₀ F H M D ^ 2 ≤ A * blk3_Phi j₀ F H M (insert i D) :=
      le_trans hstep (mul_le_mul_of_nonneg_right hB hY)
    rw [Finset.card_insert_of_notMem hiD]
    have hsq : (blk3_Phi j₀ F H M ∅ ^ (2 ^ D.card)) ^ 2 ≤
        (A ^ (2 ^ D.card - 1) * blk3_Phi j₀ F H M D) ^ 2 := by
      rcases D.eq_empty_or_nonempty with h0 | hne
      · subst h0
        simp only [Finset.card_empty, pow_zero, pow_one, Nat.sub_self, one_mul, le_refl]
      · have hpos : D.card ≠ 0 := (Finset.card_pos.mpr hne).ne'
        have heven : Even (2 ^ D.card) := Nat.even_pow.mpr ⟨even_two, hpos⟩
        exact pow_le_pow_left₀ (heven.pow_nonneg _) ih' 2
    have hexp : 2 ^ (D.card + 1) - 1 = 2 * (2 ^ D.card - 1) + 1 := by
      have := Nat.one_le_two_pow (n := D.card)
      rw [pow_succ]
      omega
    calc blk3_Phi j₀ F H M ∅ ^ (2 ^ (D.card + 1))
        = (blk3_Phi j₀ F H M ∅ ^ (2 ^ D.card)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (A ^ (2 ^ D.card - 1) * blk3_Phi j₀ F H M D) ^ 2 := hsq
      _ = A ^ (2 * (2 ^ D.card - 1)) * blk3_Phi j₀ F H M D ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (2 ^ D.card - 1) 2]
      _ ≤ A ^ (2 * (2 ^ D.card - 1)) * (A * blk3_Phi j₀ F H M (insert i D)) :=
        mul_le_mul_of_nonneg_left hXY (pow_nonneg hA _)
      _ = A ^ (2 ^ (D.card + 1) - 1) * blk3_Phi j₀ F H M (insert i D) := by
        rw [hexp, pow_succ]
        ring

/-! ### First and last stages -/

private theorem blk3_Phi_empty {k N : ℕ} [NeZero N] (j₀ : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (H M : Fin k → Bool → (Fin k → ZMod N) → ℝ) :
    blk3_Phi j₀ F H M ∅ = ∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
      F x0 * ∏ i ∈ univ.erase j₀, (H i false x0 * H i true (Function.update x0 j₀ (x1 j₀))) := by
  unfold blk3_Phi blk3_Psi
  refine Finset.sum_congr rfl (fun x0 _ => Finset.sum_congr rfl (fun x1 _ => ?_))
  rw [Finset.prod_empty, mul_one, Finset.sdiff_empty]
  rw [Finset.prod_congr rfl (fun i _ => blk3_Q_single j₀ (H i) x0 x1)]
  congr 1
  unfold blk3_Q
  rw [Finset.powerset_empty, Finset.prod_singleton, blk3_pt_empty]

private theorem blk3_Phi_full {k N : ℕ} [NeZero N] (j₀ : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (H M : Fin k → Bool → (Fin k → ZMod N) → ℝ) :
    blk3_Phi j₀ F H M (univ.erase j₀) = ∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
      (∏ T ∈ (univ.erase j₀).powerset, F (blk3_pt T x0 x1)) *
        ∏ i ∈ univ.erase j₀, ∏ T ∈ (univ.erase i).powerset,
          M i (decide (j₀ ∈ T)) (blk3_pt T x0 x1) := by
  unfold blk3_Phi blk3_Psi blk3_Q
  rw [Finset.insert_erase (Finset.mem_univ j₀), Finset.sdiff_self]
  simp only [Finset.prod_empty, mul_one]

/-! ### Linear forms averages over sets of normalised factors -/

private def blk3_om {k : ℕ} (T : Finset (Fin k)) : Fin k → Bool := fun l => decide (l ∈ T)

private theorem blk3_selPt_om {k : ℕ} {α : Type*} (T : Finset (Fin k)) (x0 x1 : Fin k → α) :
    selPt (blk3_om T) x0 x1 = blk3_pt T x0 x1 := by
  funext l
  unfold selPt blk3_om blk3_pt
  by_cases h : l ∈ T <;> simp [h]

private theorem blk3_om_inj {k : ℕ} : Function.Injective (blk3_om (k := k)) := by
  intro T T' h
  ext l
  have := congrFun h l
  simpa [blk3_om] using this

private theorem blk3_lf_pairs {k N : ℕ} [NeZero N] (ν : Fin k → (Fin k → ZMod N) → ℝ) (η : ℝ)
    (hν : HLinearForms k N ν η) (P : Finset (Fin k × Finset (Fin k)))
    (hP : ∀ p ∈ P, p.1 ∉ p.2) :
    |(∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N, ∏ p ∈ P, ν p.1 (blk3_pt p.2 x0 x1)) /
        (N : ℝ) ^ (2 * k) - 1| ≤ η := by
  have hinj : Set.InjOn (fun p : Fin k × Finset (Fin k) => (p.1, blk3_om p.2)) ↑P := by
    intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (blk3_om_inj hpq.2)
  have h := hν.2.2 (P.image (fun p => (p.1, blk3_om p.2))) (by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    simp [blk3_om, hP p hp])
  have e : ∀ x0 x1 : Fin k → ZMod N,
      ∏ s ∈ P.image (fun p => (p.1, blk3_om p.2)), ν s.1 (selPt s.2 x0 x1) =
        ∏ p ∈ P, ν p.1 (blk3_pt p.2 x0 x1) := by
    intro x0 x1
    rw [Finset.prod_image hinj]
    simp only [blk3_selPt_om]
  simp only [e] at h
  exact h

private theorem blk3_prod_union {k N : ℕ} (ν : Fin k → (Fin k → ZMod N) → ℝ) (j₀ : Fin k)
    (B : Finset (Finset (Fin k))) (P₀ : Finset (Fin k × Finset (Fin k)))
    (hP₀ : ∀ p ∈ P₀, p.1 ≠ j₀) (x0 x1 : Fin k → ZMod N) :
    ∏ p ∈ ({j₀} : Finset (Fin k)) ×ˢ B ∪ P₀, ν p.1 (blk3_pt p.2 x0 x1) =
      (∏ T ∈ B, ν j₀ (blk3_pt T x0 x1)) * ∏ p ∈ P₀, ν p.1 (blk3_pt p.2 x0 x1) := by
  have hdisj : Disjoint (({j₀} : Finset (Fin k)) ×ˢ B) P₀ := by
    rw [Finset.disjoint_left]
    intro p hp hp0
    rw [Finset.mem_product, Finset.mem_singleton] at hp
    exact hP₀ p hp0 hp.1
  rw [Finset.prod_union hdisj, Finset.prod_product, Finset.prod_singleton]

/-- Expanding `∏ (ν j₀ - 1)` over the normalised points of the edge `j₀`: all main terms cancel. -/
private theorem blk3_alt_bound {k N : ℕ} [NeZero N] (ν : Fin k → (Fin k → ZMod N) → ℝ) (η : ℝ)
    (hν : HLinearForms k N ν η) (j₀ : Fin k) (P₀ : Finset (Fin k × Finset (Fin k)))
    (hP₀ : ∀ p ∈ P₀, p.1 ∉ p.2 ∧ p.1 ≠ j₀) :
    |(∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
        (∏ T ∈ (univ.erase j₀).powerset, (ν j₀ (blk3_pt T x0 x1) - 1)) *
          ∏ p ∈ P₀, ν p.1 (blk3_pt p.2 x0 x1)) / (N : ℝ) ^ (2 * k)| ≤
      2 ^ (2 ^ (k - 1)) * η := by
  set Pw := (univ.erase j₀).powerset with hPw
  have hcard : Pw.card = 2 ^ (k - 1) := by
    rw [hPw, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ, Fintype.card_fin]
  set L : Finset (Finset (Fin k)) → ℝ := fun B =>
    (∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
      (∏ T ∈ B, ν j₀ (blk3_pt T x0 x1)) * ∏ p ∈ P₀, ν p.1 (blk3_pt p.2 x0 x1)) /
        (N : ℝ) ^ (2 * k) with hL
  set c : Finset (Finset (Fin k)) → ℝ := fun B => ∏ T ∈ Pw \ B, (-1 : ℝ) with hc
  have hLb : ∀ B ∈ Pw.powerset, |L B - 1| ≤ η := by
    intro B hB
    have h := blk3_lf_pairs ν η hν (({j₀} : Finset (Fin k)) ×ˢ B ∪ P₀) (by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · rw [Finset.mem_product, Finset.mem_singleton] at hp
        rw [hp.1]
        have hsub := Finset.mem_powerset.mp (Finset.mem_powerset.mp hB hp.2)
        intro hj
        exact (Finset.mem_erase.mp (hsub hj)).1 rfl
      · exact (hP₀ p hp).1)
    simp only [blk3_prod_union ν j₀ B P₀ (fun p hp => (hP₀ p hp).2)] at h
    exact h
  have hcabs : ∀ B, |c B| = 1 := by
    intro B
    simp only [hc, Finset.prod_const, abs_pow, abs_neg, abs_one, one_pow]
  have hzero : ∑ B ∈ Pw.powerset, c B = 0 := by
    have h := Finset.prod_add (fun _ : Finset (Fin k) => (1 : ℝ)) (fun _ => (-1 : ℝ)) Pw
    simp only [Finset.prod_const_one, one_mul, add_neg_cancel] at h
    simp only [hc]
    rw [← h]
    exact Finset.prod_eq_zero (Finset.empty_mem_powerset _) rfl
  have hexp : ∀ x0 x1 : Fin k → ZMod N,
      (∏ T ∈ Pw, (ν j₀ (blk3_pt T x0 x1) - 1)) * ∏ p ∈ P₀, ν p.1 (blk3_pt p.2 x0 x1) =
        ∑ B ∈ Pw.powerset, c B * ((∏ T ∈ B, ν j₀ (blk3_pt T x0 x1)) *
          ∏ p ∈ P₀, ν p.1 (blk3_pt p.2 x0 x1)) := by
    intro x0 x1
    have h := Finset.prod_add (fun T => ν j₀ (blk3_pt T x0 x1)) (fun _ => (-1 : ℝ)) Pw
    simp only [← sub_eq_add_neg] at h
    rw [h, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    simp only [hc]
    ring
  have htot : (∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
        (∏ T ∈ Pw, (ν j₀ (blk3_pt T x0 x1) - 1)) * ∏ p ∈ P₀, ν p.1 (blk3_pt p.2 x0 x1)) /
          (N : ℝ) ^ (2 * k) = ∑ B ∈ Pw.powerset, c B * L B := by
    have e : ∀ B, c B * L B = (∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N, c B *
        ((∏ T ∈ B, ν j₀ (blk3_pt T x0 x1)) * ∏ p ∈ P₀, ν p.1 (blk3_pt p.2 x0 x1))) /
          (N : ℝ) ^ (2 * k) := by
      intro B
      simp only [hL]
      rw [← mul_div_assoc]
      simp only [Finset.mul_sum]
    simp only [e, hexp]
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm (s := Pw.powerset) (t := (univ : Finset (Fin k → ZMod N)))]
    refine Finset.sum_congr rfl (fun x0 _ => ?_)
    rw [Finset.sum_comm (s := Pw.powerset) (t := (univ : Finset (Fin k → ZMod N)))]
  have hsplit : ∑ B ∈ Pw.powerset, c B * L B = ∑ B ∈ Pw.powerset, c B * (L B - 1) := by
    have e : ∑ B ∈ Pw.powerset, c B * (L B - 1) =
        ∑ B ∈ Pw.powerset, c B * L B - ∑ B ∈ Pw.powerset, c B := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun B _ => by ring)
    rw [e, hzero, sub_zero]
  rw [htot, hsplit]
  calc |∑ B ∈ Pw.powerset, c B * (L B - 1)| ≤ ∑ B ∈ Pw.powerset, |c B * (L B - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _B ∈ Pw.powerset, η := Finset.sum_le_sum (fun B hB => by
        rw [abs_mul, hcabs B, one_mul]
        exact hLb B hB)
    _ = 2 ^ (2 ^ (k - 1)) * η := by
        rw [Finset.sum_const, Finset.card_powerset, hcard, nsmul_eq_mul]
        push_cast
        ring

/-! ### Box powers over sets of coordinates -/

private theorem blk3_box_eq {k : ℕ} {α : Type*} (j : Fin k) (G : (Fin k → α) → ℝ)
    (x0 x1 : Fin k → α) :
    ∏ ω ∈ univ.filter (fun ω : Fin k → Bool => ω j = false), G (selPt ω x0 x1) =
      ∏ T ∈ (univ.erase j).powerset, G (blk3_pt T x0 x1) := by
  have himg : (univ.erase j).powerset.image blk3_om =
      univ.filter (fun ω : Fin k → Bool => ω j = false) := by
    ext ω
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨T, hT, rfl⟩
      have hj : j ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
      simp [blk3_om, hj]
    · intro hω
      refine ⟨univ.filter (fun l => ω l = true), ?_, ?_⟩
      · intro l hl
        rw [Finset.mem_filter] at hl
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ l⟩
        rintro rfl
        rw [hω] at hl
        exact Bool.false_ne_true hl.2
      · funext l
        simp [blk3_om]
  rw [← himg, Finset.prod_image (fun a _ b _ h => blk3_om_inj h)]
  simp only [blk3_selPt_om]

private theorem blk3_boxPow_eq {k N : ℕ} [NeZero N] (j : Fin k) (G : (Fin k → ZMod N) → ℝ) :
    boxPow k N j G = (∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
      ∏ T ∈ (univ.erase j).powerset, G (blk3_pt T x0 x1)) / (N : ℝ) ^ (2 * k) := by
  unfold boxPow
  congr 1
  exact Finset.sum_congr rfl (fun x0 _ => Finset.sum_congr rfl
    (fun x1 _ => blk3_box_eq j G x0 x1))

/-! ### Normalisation and the cut norm -/

private theorem blk3_norm_pow (P Φ a c : ℝ) (m : ℕ) (hm : 1 ≤ m) (hc : 0 < c)
    (h : P ^ m ≤ (a * c) ^ (m - 1) * Φ) : (P / c) ^ m ≤ a ^ (m - 1) * (Φ / c) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h ⊢
  rw [div_pow, div_le_iff₀ (pow_pos hc _)]
  have hΦ : Φ / c * c = Φ := div_mul_cancel₀ Φ hc.ne'
  calc P ^ (n + 1) ≤ (a * c) ^ n * Φ := h
    _ = a ^ n * c ^ n * (Φ / c * c) := by rw [hΦ, mul_pow]
    _ = a ^ n * (Φ / c) * c ^ (n + 1) := by ring

/-- A cut norm bound tested against `[0,1]` functions that need not ignore coordinate `m`:
average over the value of coordinate `m`. -/
private theorem blk3_cut_apply {k N : ℕ} [NeZero N] (m : Fin k) (D : (Fin k → ZMod N) → ℝ)
    (ε : ℝ) (hD : IndepOf m D) (hcut : HCutSmall k N m D ε)
    (h : Fin k → (Fin k → ZMod N) → ℝ) (hb : ∀ i x, 0 ≤ h i x ∧ h i x ≤ 1)
    (hi : ∀ i, IndepOf i (h i)) :
    |(∑ x : Fin k → ZMod N, D x * ∏ i ∈ univ.erase m, h i x) / (N : ℝ) ^ k| ≤ ε := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN' : (N : ℝ) ≠ 0 := hN.ne'
  have hcut' : ∀ a : ZMod N,
      |(∑ y : Fin k → ZMod N, D y * ∏ i ∈ univ.erase m, h i (Function.update y m a)) /
        (N : ℝ) ^ k| ≤ ε := by
    intro a
    refine hcut (fun i y => h i (Function.update y m a)) (fun i y => hb i _) ?_ ?_
    · intro i y y' hyy'
      apply hi i
      intro l hl
      by_cases hlm : l = m
      · subst hlm
        simp
      · simp [Function.update_of_ne hlm, hyy' l hl]
    · intro i y y' hyy'
      simp only
      congr 1
      funext l
      by_cases hlm : l = m
      · subst hlm
        simp
      · simp [Function.update_of_ne hlm, hyy' l hlm]
  have hsum : (N : ℝ) * ∑ x : Fin k → ZMod N, D x * ∏ i ∈ univ.erase m, h i x =
      ∑ a : ZMod N, ∑ y : Fin k → ZMod N,
        D y * ∏ i ∈ univ.erase m, h i (Function.update y m a) := by
    rw [← blk3_double m (fun x => D x * ∏ i ∈ univ.erase m, h i x), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun y _ => ?_))
    simp only [blk3_indep_upd hD]
  have hval : (∑ x : Fin k → ZMod N, D x * ∏ i ∈ univ.erase m, h i x) / (N : ℝ) ^ k =
      (∑ a : ZMod N, (∑ y : Fin k → ZMod N,
        D y * ∏ i ∈ univ.erase m, h i (Function.update y m a)) / (N : ℝ) ^ k) / N := by
    rw [← Finset.sum_div, ← hsum]
    field_simp
  rw [hval, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |∑ a : ZMod N, (∑ y : Fin k → ZMod N,
        D y * ∏ i ∈ univ.erase m, h i (Function.update y m a)) / (N : ℝ) ^ k|
      ≤ ∑ a : ZMod N, |(∑ y : Fin k → ZMod N,
        D y * ∏ i ∈ univ.erase m, h i (Function.update y m a)) / (N : ℝ) ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : ZMod N, ε := Finset.sum_le_sum (fun a _ => hcut' a)
    _ = ε * N := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        ring

private def blk3_gH {k N : ℕ} (u : Fin k → (Fin k → ZMod N) → ℝ) (i : Fin k) (b : Bool)
    (x : Fin k → ZMod N) : ℝ :=
  if b then 1 else u i x

private def blk3_one {k N : ℕ} (_i : Fin k) (_b : Bool) (_x : Fin k → ZMod N) : ℝ := 1

private theorem blk3_div_eq (S T n : ℝ) (k : ℕ) (hn : 0 < n) (h : n * T = n ^ k * S) :
    S / n ^ (k + 1) = T / n ^ (2 * k) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have e : S * n ^ (2 * k) = (n ^ k * S) * n ^ k := by ring
  rw [e, ← h]
  ring

/-- Gowers Cauchy-Schwarz inequality on the edge `univ.erase j`. -/
theorem gowers_cs (k N : ℕ) [NeZero N] (j : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (hF : IndepOf j F) (u : Fin k → (Fin k → ZMod N) → ℝ)
    (hu : ∀ i x, |u i x| ≤ 1) (hui : ∀ i, IndepOf i (u i)) (huj : ∀ i, IndepOf j (u i)) :
    ((∑ x : Fin k → ZMod N, F x * ∏ i ∈ univ.erase j, u i x) / (N : ℝ) ^ k) ^ (2 ^ (k - 1)) ≤
      boxPow k N j F := by
  have _ := hF
  have _ := huj
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hH : ∀ i b, IndepOf i (blk3_gH u i b) := by
    intro i b x y hxy
    cases b
    · exact hui i x y hxy
    · rfl
  have hM : ∀ (i : Fin k) (b : Bool), IndepOf i (blk3_one (N := N) i b) :=
    fun _ _ _ _ _ => rfl
  have hHM : ∀ i b x, |blk3_gH u i b x| ≤ blk3_one i b x := by
    intro i b x
    cases b
    · exact hu i x
    · simp [blk3_gH, blk3_one]
  have hcardsq : ∑ _x0 : Fin k → ZMod N, ∑ _x1 : Fin k → ZMod N, (1 : ℝ) =
      1 * (N : ℝ) ^ (2 * k) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hfirst : ∀ i, i ≠ j → ∀ D : Finset (Fin k), i ∉ D →
      ∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
        blk3_Q j (insert j D) (blk3_one i) x0 x1 ≤ 1 * (N : ℝ) ^ (2 * k) := by
    intro i _ D _
    simp only [blk3_Q, blk3_one, Finset.prod_const_one]
    rw [hcardsq]
  have hg := blk3_gdl j F (blk3_gH u) blk3_one hH hM hHM
    (1 * (N : ℝ) ^ (2 * k)) (by positivity) hfirst (univ.erase j) (Finset.notMem_erase j univ)
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hg
  have h2 := blk3_norm_pow _ _ 1 ((N : ℝ) ^ (2 * k)) (2 ^ (k - 1)) Nat.one_le_two_pow
    (by positivity) hg
  rw [one_pow, one_mul, blk3_Phi_empty, blk3_Phi_full] at h2
  have e1 : (∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
      F x0 * ∏ i ∈ univ.erase j, (blk3_gH u i false x0 *
        blk3_gH u i true (Function.update x0 j (x1 j)))) / (N : ℝ) ^ (2 * k) =
      (∑ x : Fin k → ZMod N, F x * ∏ i ∈ univ.erase j, u i x) / (N : ℝ) ^ k := by
    simp only [blk3_gH, Bool.false_eq_true, ↓reduceIte, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    ring
  have e2 : (∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
      (∏ T ∈ (univ.erase j).powerset, F (blk3_pt T x0 x1)) *
        ∏ i ∈ univ.erase j, ∏ T ∈ (univ.erase i).powerset,
          blk3_one i (decide (j ∈ T)) (blk3_pt T x0 x1)) /
        (N : ℝ) ^ (2 * k) = boxPow k N j F := by
    rw [blk3_boxPow_eq]
    simp only [blk3_one, Finset.prod_const_one, mul_one]
  rw [e1, e2] at h2
  exact h2

/-- Under the linear forms condition the box power of `ν j - 1` is small. -/
theorem hlf_boxPow_le (k N : ℕ) [NeZero N] (ν : Fin k → (Fin k → ZMod N) → ℝ) (η : ℝ)
    (hν : HLinearForms k N ν η) (j : Fin k) :
    |boxPow k N j (fun x => ν j x - 1)| ≤ 2 ^ (2 ^ (k - 1)) * η := by
  have h := blk3_alt_bound ν η hν j ∅ (fun p hp => absurd hp (Finset.notMem_empty p))
  simp only [Finset.prod_empty, mul_one] at h
  rw [blk3_boxPow_eq]
  exact h

/-- Under the linear forms condition the cut norm of `ν j - 1` is small. -/
theorem hlf_cut_small (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (N : ℕ) [NeZero N] (ν : Fin k → (Fin k → ZMod N) → ℝ),
      HLinearForms k N ν η → ∀ j, HCutSmall k N j (fun x => ν j x - 1) ε := by
  refine ⟨(ε / 2) ^ (2 ^ (k - 1)), by positivity, ?_⟩
  intro N _ ν hν j u hu hui huj
  have hm : Even (2 ^ (k - 1)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hF : IndepOf j (fun x => ν j x - 1) := by
    intro x y hxy
    simp only [hν.2.1 j x y hxy]
  have h1 := gowers_cs k N j (fun x => ν j x - 1) hF u
    (fun i x => abs_le.mpr ⟨by linarith [(hu i x).1], (hu i x).2⟩) hui huj
  have h2 := hlf_boxPow_le k N ν _ hν j
  have h3 : |(∑ x : Fin k → ZMod N, (fun x => ν j x - 1) x * ∏ i ∈ univ.erase j, u i x) /
      (N : ℝ) ^ k| ^ (2 ^ (k - 1)) ≤ ε ^ (2 ^ (k - 1)) := by
    rw [hm.pow_abs]
    calc _ ≤ boxPow k N j (fun x => ν j x - 1) := h1
      _ ≤ |boxPow k N j (fun x => ν j x - 1)| := le_abs_self _
      _ ≤ 2 ^ (2 ^ (k - 1)) * (ε / 2) ^ (2 ^ (k - 1)) := h2
      _ = ε ^ (2 ^ (k - 1)) := by
        rw [← mul_pow]
        congr 1
        ring
  exact le_of_pow_le_pow_left₀ (by positivity) hε.le h3

/-- Counting lemma for weights bounded by `1` (telescoping, Conlon, Fox and Zhao Prop. 6.1). -/
theorem dense_counting (k N : ℕ) [NeZero N] (g g' : Fin k → (Fin k → ZMod N) → ℝ) (ε : ℝ)
    (hg : ∀ j, IndepOf j (g j)) (hg' : ∀ j, IndepOf j (g' j))
    (hb : ∀ j x, 0 ≤ g j x ∧ g j x ≤ 1) (hb' : ∀ j x, 0 ≤ g' j x ∧ g' j x ≤ 1)
    (hcut : ∀ j, HCutSmall k N j (fun x => g j x - g' j x) ε) :
    |(∑ x : Fin k → ZMod N, ∏ j, g j x) / (N : ℝ) ^ k -
      (∑ x : Fin k → ZMod N, ∏ j, g' j x) / (N : ℝ) ^ k| ≤ k * ε := by
  let f : ℕ → ℝ := fun m =>
    (∑ x : Fin k → ZMod N, ∏ j : Fin k, (if (j : ℕ) < m then g' j x else g j x)) / (N : ℝ) ^ k
  have hf0 : f 0 = (∑ x : Fin k → ZMod N, ∏ j, g j x) / (N : ℝ) ^ k := by
    simp [f]
  have hfk : f k = (∑ x : Fin k → ZMod N, ∏ j, g' j x) / (N : ℝ) ^ k := by
    simp [f, Fin.is_lt]
  have hstep : ∀ m, m < k → |f (m + 1) - f m| ≤ ε := by
    intro m hm
    let jm : Fin k := ⟨m, hm⟩
    let hh : Fin k → (Fin k → ZMod N) → ℝ := fun j x => if (j : ℕ) < m then g' j x else g j x
    have e0 : ∀ x, ∏ j : Fin k, (if (j : ℕ) < m then g' j x else g j x) =
        g jm x * ∏ j ∈ univ.erase jm, hh j x := by
      intro x
      rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ jm)]
      simp [jm, hh]
    have e1 : ∀ x, ∏ j : Fin k, (if (j : ℕ) < m + 1 then g' j x else g j x) =
        g' jm x * ∏ j ∈ univ.erase jm, hh j x := by
      intro x
      rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ jm)]
      congr 1
      · simp [jm]
      · refine Finset.prod_congr rfl (fun j hj => ?_)
        have hne : (j : ℕ) ≠ m := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hiff : (j : ℕ) < m + 1 ↔ (j : ℕ) < m := by omega
        simp only [hh, hiff]
    have hdiff : f m - f (m + 1) = (∑ x : Fin k → ZMod N,
        (g jm x - g' jm x) * ∏ j ∈ univ.erase jm, hh j x) / (N : ℝ) ^ k := by
      simp only [f, e0, e1]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    rw [abs_sub_comm, hdiff]
    refine blk3_cut_apply jm (fun x => g jm x - g' jm x) ε ?_ (hcut jm) hh ?_ ?_
    · intro x y hxy
      simp only [hg jm x y hxy, hg' jm x y hxy]
    · intro j x
      simp only [hh]
      split_ifs
      · exact hb' j x
      · exact hb j x
    · intro j x y hxy
      simp only [hh]
      split_ifs
      · exact hg' j x y hxy
      · exact hg j x y hxy
  rw [← hf0, ← hfk]
  have htel := Finset.sum_range_sub f k
  calc |f 0 - f k| = |∑ m ∈ range k, (f (m + 1) - f m)| := by rw [htel, abs_sub_comm]
    _ ≤ ∑ m ∈ range k, |f (m + 1) - f m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ range k, ε := Finset.sum_le_sum (fun m hm => hstep m (Finset.mem_range.mp hm))
    _ = k * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private def blk3_sel {k N : ℕ} (h h' : Fin k → (Fin k → ZMod N) → ℝ) (i : Fin k) (b : Bool)
    (x : Fin k → ZMod N) : ℝ :=
  if b then h' i x else h i x

private def blk3_maj {k N : ℕ} (ν : Fin k → (Fin k → ZMod N) → ℝ) (c c' : Fin k → Bool)
    (i : Fin k) (b : Bool) (x : Fin k → ZMod N) : ℝ :=
  if (if b then c' i else c i) then ν i x else 1

private theorem blk3_prod_pairs {k N : ℕ} (ν : Fin k → (Fin k → ZMod N) → ℝ)
    (I : Finset (Fin k)) (X : Fin k → Finset (Finset (Fin k)))
    (C : Fin k → Finset (Fin k) → Bool) (x0 x1 : Fin k → ZMod N) :
    ∏ i ∈ I, ∏ T ∈ X i, (if C i T then ν i (blk3_pt T x0 x1) else 1) =
      ∏ p ∈ (I ×ˢ (univ : Finset (Finset (Fin k)))).filter
        (fun p => p.2 ∈ X p.1 ∧ C p.1 p.2 = true), ν p.1 (blk3_pt p.2 x0 x1) := by
  rw [Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Fintype.prod_ite_mem (X i)]
  refine Finset.prod_congr rfl (fun T _ => ?_)
  by_cases hT : T ∈ X i <;> simp [hT]

/-- Strong linear forms (Conlon, Fox and Zhao Lemma 6.4, simplex version): one factor
`ν j₀ - 1` can be deleted against the doubled star at the coordinate `j₀`, every other factor
being majorised by `ν j` or by `1`. -/
theorem strong_linear_forms (k : ℕ) (hk : 2 ≤ k) (γ : ℝ) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (N : ℕ) [NeZero N] (ν h h' : Fin k → (Fin k → ZMod N) → ℝ),
      HLinearForms k N ν η →
      (∀ j, IndepOf j (h j)) → (∀ j, IndepOf j (h' j)) →
      (∀ j, (∀ x, 0 ≤ h j x ∧ h j x ≤ ν j x) ∨ (∀ x, 0 ≤ h j x ∧ h j x ≤ 1)) →
      (∀ j, (∀ x, 0 ≤ h' j x ∧ h' j x ≤ ν j x) ∨ (∀ x, 0 ≤ h' j x ∧ h' j x ≤ 1)) →
      ∀ j₀ : Fin k,
        |(∑ x : Fin k → ZMod N, ∑ a : ZMod N, (ν j₀ x - 1) *
            ∏ j ∈ univ.erase j₀, (h j x * h' j (Function.update x j₀ a))) /
          (N : ℝ) ^ (k + 1)| ≤ γ := by
  refine ⟨min 1 ((γ / 4) ^ (2 ^ (k - 1))), by positivity, ?_⟩
  intro N _ ν h h' hν hhi hh'i hb hb' j₀
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hη0 : 0 ≤ min 1 ((γ / 4) ^ (2 ^ (k - 1))) := by positivity
  have hη1 : min 1 ((γ / 4) ^ (2 ^ (k - 1))) ≤ 1 := min_le_left _ _
  have hη2 : min 1 ((γ / 4) ^ (2 ^ (k - 1))) ≤ (γ / 4) ^ (2 ^ (k - 1)) := min_le_right _ _
  have hcex : ∀ j, ∃ b : Bool, ∀ x, 0 ≤ h j x ∧ h j x ≤ (if b then ν j x else 1) := by
    intro j
    rcases hb j with h1 | h1
    · exact ⟨true, fun x => by simpa using h1 x⟩
    · exact ⟨false, fun x => by simpa using h1 x⟩
  choose c hc using hcex
  have hcex' : ∀ j, ∃ b : Bool, ∀ x, 0 ≤ h' j x ∧ h' j x ≤ (if b then ν j x else 1) := by
    intro j
    rcases hb' j with h1 | h1
    · exact ⟨true, fun x => by simpa using h1 x⟩
    · exact ⟨false, fun x => by simpa using h1 x⟩
  choose c' hc' using hcex'
  have hH : ∀ i b, IndepOf i (blk3_sel h h' i b) := by
    intro i b x y hxy
    cases b
    · exact hhi i x y hxy
    · exact hh'i i x y hxy
  have hM : ∀ i b, IndepOf i (blk3_maj ν c c' i b) := by
    intro i b x y hxy
    unfold blk3_maj
    split_ifs <;> first | exact hν.2.1 i x y hxy | rfl
  have hHM : ∀ i b x, |blk3_sel h h' i b x| ≤ blk3_maj ν c c' i b x := by
    intro i b x
    cases b
    · simp only [blk3_sel, blk3_maj, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_nonneg (hc i x).1]
      exact (hc i x).2
    · simp only [blk3_sel, blk3_maj, ↓reduceIte]
      rw [abs_of_nonneg (hc' i x).1]
      exact (hc' i x).2
  have hfirst : ∀ i, i ≠ j₀ → ∀ D : Finset (Fin k), i ∉ D →
      ∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
        blk3_Q j₀ (insert j₀ D) (blk3_maj ν c c' i) x0 x1 ≤
          (1 + min 1 ((γ / 4) ^ (2 ^ (k - 1)))) * (N : ℝ) ^ (2 * k) := by
    intro i hij D hiD
    have hi' : i ∉ insert j₀ D := blk3_notMem_insert hiD hij
    have e : ∀ x0 x1 : Fin k → ZMod N, blk3_Q j₀ (insert j₀ D) (blk3_maj ν c c' i) x0 x1 =
        ∏ p ∈ (({i} : Finset (Fin k)) ×ˢ (univ : Finset (Finset (Fin k)))).filter
          (fun p => p.2 ∈ (insert j₀ D).powerset ∧
            (if decide (j₀ ∈ p.2) then c' p.1 else c p.1) = true),
          ν p.1 (blk3_pt p.2 x0 x1) := by
      intro x0 x1
      rw [← blk3_prod_pairs ν {i} (fun _ => (insert j₀ D).powerset)
        (fun i' T => if decide (j₀ ∈ T) then c' i' else c i') x0 x1, Finset.prod_singleton]
      rfl
    have hL := blk3_lf_pairs ν _ hν ((({i} : Finset (Fin k)) ×ˢ
      (univ : Finset (Finset (Fin k)))).filter
        (fun p => p.2 ∈ (insert j₀ D).powerset ∧
          (if decide (j₀ ∈ p.2) then c' p.1 else c p.1) = true)) (by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp
      rw [hp.1.1]
      exact fun hin => hi' (Finset.mem_powerset.mp hp.2.1 hin))
    simp only [e]
    have hL' := (abs_le.mp hL).2
    have hn : (0 : ℝ) < (N : ℝ) ^ (2 * k) := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ hn] at hL'
    linarith
  have hg := blk3_gdl j₀ (fun x => ν j₀ x - 1) (blk3_sel h h') (blk3_maj ν c c') hH hM hHM
    ((1 + min 1 ((γ / 4) ^ (2 ^ (k - 1)))) * (N : ℝ) ^ (2 * k)) (by positivity) hfirst
    (univ.erase j₀) (Finset.notMem_erase j₀ univ)
  rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin] at hg
  have h2 := blk3_norm_pow _ _ (1 + min 1 ((γ / 4) ^ (2 ^ (k - 1)))) ((N : ℝ) ^ (2 * k))
    (2 ^ (k - 1)) Nat.one_le_two_pow (by positivity) hg
  rw [blk3_Phi_empty, blk3_Phi_full] at h2
  have e1 : ∀ x0 : Fin k → ZMod N, (N : ℝ) * ∑ x1 : Fin k → ZMod N,
      (fun x => ν j₀ x - 1) x0 * ∏ i ∈ univ.erase j₀, (blk3_sel h h' i false x0 *
        blk3_sel h h' i true (Function.update x0 j₀ (x1 j₀))) =
      (N : ℝ) ^ k * ∑ a : ZMod N, (ν j₀ x0 - 1) *
        ∏ j ∈ univ.erase j₀, (h j x0 * h' j (Function.update x0 j₀ a)) := by
    intro x0
    exact blk3_sum_coord j₀ (fun a => (ν j₀ x0 - 1) *
      ∏ j ∈ univ.erase j₀, (h j x0 * h' j (Function.update x0 j₀ a)))
  have e2 : (N : ℝ) * ∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
      (fun x => ν j₀ x - 1) x0 * ∏ i ∈ univ.erase j₀, (blk3_sel h h' i false x0 *
        blk3_sel h h' i true (Function.update x0 j₀ (x1 j₀))) =
      (N : ℝ) ^ k * ∑ x0 : Fin k → ZMod N, ∑ a : ZMod N, (ν j₀ x0 - 1) *
        ∏ j ∈ univ.erase j₀, (h j x0 * h' j (Function.update x0 j₀ a)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x0 _ => e1 x0)
  rw [← blk3_div_eq _ _ _ k hN e2] at h2
  set Pmaj : Finset (Fin k × Finset (Fin k)) :=
    ((univ.erase j₀) ×ˢ (univ : Finset (Finset (Fin k)))).filter
      (fun p => p.2 ∈ (univ.erase p.1).powerset ∧
        (if decide (j₀ ∈ p.2) then c' p.1 else c p.1) = true) with hPmaj
  have eM : ∀ x0 x1 : Fin k → ZMod N, ∏ i ∈ univ.erase j₀, ∏ T ∈ (univ.erase i).powerset,
      blk3_maj ν c c' i (decide (j₀ ∈ T)) (blk3_pt T x0 x1) =
        ∏ p ∈ Pmaj, ν p.1 (blk3_pt p.2 x0 x1) := by
    intro x0 x1
    rw [hPmaj, ← blk3_prod_pairs ν (univ.erase j₀) (fun i => (univ.erase i).powerset)
      (fun i T => if decide (j₀ ∈ T) then c' i else c i) x0 x1]
    rfl
  simp only [eM] at h2
  have hfull := blk3_alt_bound ν _ hν j₀ Pmaj (by
    intro p hp
    rw [hPmaj, Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨fun hin => ?_, (Finset.mem_erase.mp hp.1.1).1⟩
    exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hp.2.1 hin)).1 rfl)
  have hm : Even (2 ^ (k - 1)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  apply le_of_pow_le_pow_left₀ (n := 2 ^ (k - 1)) (by positivity) hγ.le
  rw [hm.pow_abs]
  calc _ ≤ (1 + min 1 ((γ / 4) ^ (2 ^ (k - 1)))) ^ (2 ^ (k - 1) - 1) *
        ((∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
          (∏ T ∈ (univ.erase j₀).powerset, (ν j₀ (blk3_pt T x0 x1) - 1)) *
            ∏ p ∈ Pmaj, ν p.1 (blk3_pt p.2 x0 x1)) / (N : ℝ) ^ (2 * k)) := h2
    _ ≤ (1 + min 1 ((γ / 4) ^ (2 ^ (k - 1)))) ^ (2 ^ (k - 1) - 1) *
        (2 ^ (2 ^ (k - 1)) * min 1 ((γ / 4) ^ (2 ^ (k - 1)))) :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hfull) (by positivity)
    _ ≤ 2 ^ (2 ^ (k - 1)) * (2 ^ (2 ^ (k - 1)) * (γ / 4) ^ (2 ^ (k - 1))) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · calc (1 + min 1 ((γ / 4) ^ (2 ^ (k - 1)))) ^ (2 ^ (k - 1) - 1)
              ≤ 2 ^ (2 ^ (k - 1) - 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
            _ ≤ 2 ^ (2 ^ (k - 1)) := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        · exact mul_le_mul_of_nonneg_left hη2 (by positivity)
    _ = γ ^ (2 ^ (k - 1)) := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring

/-- The densified majorant `ν' x = E_a ∏_{j ≠ j₀} ν j (x with x j₀ := a)` is close to `1`
in mean square. -/
theorem densify_sq_le (k N : ℕ) [NeZero N] (ν : Fin k → (Fin k → ZMod N) → ℝ) (η : ℝ)
    (hν : HLinearForms k N ν η) (j₀ : Fin k) :
    (∑ x : Fin k → ZMod N,
        ((∑ a : ZMod N, ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ a)) / (N : ℝ) - 1) ^ 2) /
      (N : ℝ) ^ k ≤ 3 * η := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN' : (N : ℝ) ≠ 0 := hN.ne'
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hN k
  have hcard : ∑ _x : Fin k → ZMod N, (1 : ℝ) = (N : ℝ) ^ k := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hs1 : ∑ x : Fin k → ZMod N,
      (∑ a : ZMod N, ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ a)) / (N : ℝ) =
      ∑ x : Fin k → ZMod N, ∏ j ∈ univ.erase j₀, ν j x := by
    rw [← Finset.sum_div, blk3_double j₀ (fun x => ∏ j ∈ univ.erase j₀, ν j x)]
    field_simp
  have hsq : ∑ x : Fin k → ZMod N,
      (∑ a : ZMod N, ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ a)) ^ 2 =
      (N : ℝ) * ∑ x : Fin k → ZMod N, ∑ b : ZMod N, (∏ j ∈ univ.erase j₀, ν j x) *
        ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ b) := by
    rw [← blk3_double j₀ (fun x => ∑ b : ZMod N, (∏ j ∈ univ.erase j₀, ν j x) *
      ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ b))]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Function.update_idem]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  have hs2 : ∑ x : Fin k → ZMod N,
      ((∑ a : ZMod N, ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ a)) / (N : ℝ)) ^ 2 =
      (∑ x : Fin k → ZMod N, ∑ b : ZMod N, (∏ j ∈ univ.erase j₀, ν j x) *
        ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ b)) / N := by
    simp only [div_pow]
    rw [← Finset.sum_div, hsq]
    field_simp
  have hL0 := blk3_lf_pairs ν η hν ((univ.erase j₀) ×ˢ ({∅} : Finset (Finset (Fin k)))) (by
    intro p hp
    rw [Finset.mem_product, Finset.mem_singleton] at hp
    rw [hp.2]
    exact Finset.notMem_empty _)
  have e0 : ∀ x0 x1 : Fin k → ZMod N,
      ∏ p ∈ (univ.erase j₀) ×ˢ ({∅} : Finset (Finset (Fin k))), ν p.1 (blk3_pt p.2 x0 x1) =
        ∏ j ∈ univ.erase j₀, ν j x0 := by
    intro x0 x1
    rw [Finset.prod_product]
    simp only [Finset.prod_singleton, blk3_pt_empty]
  simp only [e0] at hL0
  have eL0 : (∑ x0 : Fin k → ZMod N, ∑ _x1 : Fin k → ZMod N, ∏ j ∈ univ.erase j₀, ν j x0) /
      (N : ℝ) ^ (2 * k) = (∑ x : Fin k → ZMod N, ∏ j ∈ univ.erase j₀, ν j x) / (N : ℝ) ^ k := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    ring
  rw [eL0] at hL0
  have hL1 := blk3_lf_pairs ν η hν
    ((univ.erase j₀) ×ˢ (insert j₀ (∅ : Finset (Fin k))).powerset) (by
      intro p hp
      rw [Finset.mem_product, Finset.mem_powerset] at hp
      intro hin
      have hin' := hp.2 hin
      rw [Finset.mem_insert] at hin'
      rcases hin' with h1 | h1
      · exact (Finset.mem_erase.mp hp.1).1 h1
      · exact Finset.notMem_empty _ h1)
  have e1 : ∀ x0 x1 : Fin k → ZMod N,
      ∏ p ∈ (univ.erase j₀) ×ˢ (insert j₀ (∅ : Finset (Fin k))).powerset,
        ν p.1 (blk3_pt p.2 x0 x1) =
      (∏ j ∈ univ.erase j₀, ν j x0) * ∏ j ∈ univ.erase j₀, ν j (Function.update x0 j₀ (x1 j₀)) := by
    intro x0 x1
    rw [Finset.prod_product, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    exact blk3_Q_single j₀ (fun _ => ν j) x0 x1
  simp only [e1] at hL1
  have eL1 : (N : ℝ) * ∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
      (∏ j ∈ univ.erase j₀, ν j x0) * ∏ j ∈ univ.erase j₀, ν j (Function.update x0 j₀ (x1 j₀)) =
      (N : ℝ) ^ k * ∑ x : Fin k → ZMod N, ∑ b : ZMod N, (∏ j ∈ univ.erase j₀, ν j x) *
        ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ b) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x0 _ => ?_)
    exact blk3_sum_coord j₀ (fun b => (∏ j ∈ univ.erase j₀, ν j x0) *
      ∏ j ∈ univ.erase j₀, ν j (Function.update x0 j₀ b))
  rw [← blk3_div_eq _ _ _ k hN eL1] at hL1
  have hexpand : ∑ x : Fin k → ZMod N,
      ((∑ a : ZMod N, ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ a)) / (N : ℝ) - 1) ^ 2 =
      ∑ x : Fin k → ZMod N,
        ((∑ a : ZMod N, ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ a)) / (N : ℝ)) ^ 2 -
      2 * ∑ x : Fin k → ZMod N,
        (∑ a : ZMod N, ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ a)) / (N : ℝ) +
      ∑ _x : Fin k → ZMod N, (1 : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [hexpand, hs1, hs2, hcard]
  generalize (∑ x : Fin k → ZMod N, ∏ j ∈ univ.erase j₀, ν j x) = A0 at hL0 ⊢
  generalize (∑ x : Fin k → ZMod N, ∑ b : ZMod N, (∏ j ∈ univ.erase j₀, ν j x) *
    ∏ j ∈ univ.erase j₀, ν j (Function.update x j₀ b)) = A1 at hL1 ⊢
  have e3 : (A1 / N - 2 * A0 + (N : ℝ) ^ k) / (N : ℝ) ^ k =
      A1 / (N : ℝ) ^ (k + 1) - 2 * (A0 / (N : ℝ) ^ k) + 1 := by
    field_simp
    ring
  rw [e3]
  have h0 := (abs_le.mp hL0).1
  have h1 := (abs_le.mp hL1).2
  linarith

end
end GreenTao
