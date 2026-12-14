import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC104
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.IntervalCases

-- Incidence bases of a four-by-four additive rectangle.
namespace SquareGrid
open Matrix Finset
open scoped Matrix

abbrev I := Fin 4
abbrev J := Option (Fin 3)
abbrev A := Fin 4 ⊕ Fin 3
abbrev E := I × J

def evalEdge {R : Type} [AddGroup R] (x : A → R) (ij : E) : R :=
  x (.inl ij.1) - (ij.2.elim 0 fun j => x (.inr j))

def mat (R : Type) [CommRing R] (b : A → E) : Matrix A A R :=
  Matrix.of fun i => evalEdge (fun j => Pi.single j (1:R) : A → A → R) (b i)

lemma mv {R : Type} [CommRing R] (b : A → E) (x : A → R) (i : A) :
    (mat R b *ᵥ x) i = evalEdge x (b i) := by
  change evalEdge (fun j => Pi.single j (1:R) : A → A → R) (b i) ⬝ᵥ x = _
  simp only [evalEdge, sub_dotProduct, single_dotProduct,one_mul]
  cases (b i).2 <;> simp

lemma integral (b : A → E) (h : IsUnit (mat ℚ b)) : IsUnit (mat ℤ b) := by
  classical
  rw [← mulVec_surjective_iff_isUnit] at h ⊢
  intro y
  obtain ⟨t, ht⟩ := h (fun i => (y i : ℚ))
  have rel (i : A) : evalEdge t (b i) = (y i : ℚ) := (mv b t i).symm.trans (congrFun ht i)
  let f (x : ℚ) : ℚ := if ∃ z : ℤ, (z : ℚ) = x then 0 else 1
  have hf (x z : ℚ) (n : ℤ) (e : x-z = (n : ℚ)) : f x = f z := by
    have h' : (∃ w : ℤ, (w : ℚ) = x) ↔ ∃ w : ℤ, (w : ℚ) = z := by
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w-n,by push_cast; linarith⟩
      · rintro ⟨w, hw⟩
        exact ⟨w+n,by push_cast; linarith⟩
    simp only [f, h']
  have iszero : (fun i => f (t i)) = (0 : A → ℚ) := by
    apply mulVec_injective_iff_isUnit.mpr (mulVec_surjective_iff_isUnit.mp h)
    rw [mulVec_zero]
    funext i
    rw [mv]
    have q := hf _ _ (y i) (rel i)
    simp only [evalEdge, Pi.zero_apply, sub_eq_zero]
    rw [q]
    have f0 : f 0 = 0 := if_pos ⟨0,by simp⟩
    cases (b i).2 <;> simp [f0]
  have hint (i) : ∃ z : ℤ, (z : ℚ) = t i := by
    by_contra e
    have q : f (t i) = 0 := congrFun iszero i
    simp [f,e] at q
  choose z hz using hint
  refine ⟨z, funext fun i => ?_⟩
  rw [mv]
  apply Int.cast_injective (α := ℚ)
  rw [← rel i]
  simp only [evalEdge, Int.cast_sub, hz]
  cases (b i).2 <;> simp [hz]

def star (c : I) (f : I → J) : A → E
  | .inl i => (i, if i = c then none else f i)
  | .inr j => (c, some j)

lemma star_unit (c : I) (f : I → J) : IsUnit (mat ℚ (star c f)) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y e
  have he (i : A) := (mv (star c f) x i).symm.trans ((congrFun e i).trans (mv _ _ _))
  have hc : x (.inl c) = y (.inl c) := by simpa [star,evalEdge] using he (.inl c)
  have hj (j : Fin 3) : x (.inr j) = y (.inr j) := by
    simpa [star,evalEdge,hc] using he (.inr j)
  funext a
  cases a with
  | inr j => exact hj j
  | inl i =>
    have p := he (.inl i)
    by_cases h : i = c
    · exact h.symm ▸ hc
    · cases hm : f i <;> simpa [star,evalEdge,h,hm,hj] using p

abbrev Bases := {b : A → E // IsUnit (mat ℚ b)}
def basic : Bases := ⟨star 0 (fun _ => none),star_unit _ _⟩

lemma alt : Nontrivial Bases := by
  let b : Bases := ⟨star 1 (fun _ => none),star_unit _ _⟩
  refine ⟨basic,b,fun e => ?_⟩
  have eq := congrFun (congrArg Subtype.val e) (Sum.inr 0)
  exact (by decide : (0:I) ≠ 1) (congrArg Prod.fst eq)

lemma rewrite_integral (b : Bases) :
    ∃ U : (Matrix A A ℤ)ˣ, ∀ x : A → ℚ,
      U.val.map (Int.castRingHom ℚ) *ᵥ (evalEdge x ∘ b.val) = evalEdge x ∘ basic.val := by
  let B := (integral b.val b.prop).unit
  let C := (integral basic.val basic.prop).unit
  refine ⟨C * B⁻¹, fun x => ?_⟩
  have comp (y : Bases) : (mat ℤ y.val).map (Int.castRingHom ℚ) *ᵥ x = evalEdge x ∘ y.val := by
    have meq : (mat ℤ y.val).map (Int.castRingHom ℚ) = mat ℚ y.val := by
      ext i j
      simp only [Matrix.map_apply, mat, of_apply, evalEdge, Pi.sub_apply, map_sub]
      cases (y.val i).2 <;> simp [Pi.single_apply]
    rw [meq]
    exact funext (mv _ _)
  have e : ((C * B⁻¹).val * mat ℤ b.val) = mat ℤ basic.val := by
    change (C * B⁻¹).val * B.val = C.val
    rw [Units.val_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  rw [← comp b, ← comp basic, mulVec_mulVec, ← Matrix.map_mul, e]

lemma exchange (b t : Bases) : ∃ σ : Equiv.Perm A, ∀ i,
    IsUnit (mat ℚ (Function.update b.val i (t.val (σ i)))) := by
  let B := mat ℚ b.val
  let T := mat ℚ t.val
  let M := T * B⁻¹
  have hb : IsUnit B.det := (isUnit_iff_isUnit_det _).mp b.prop
  have he : M * B = T := by
    unfold M
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hb, Matrix.mul_one]
  have ht : T.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp t.prop).ne_zero
  have hn : M.det ≠ 0 := by
    intro h
    apply ht
    rw [← he,det_mul,h,zero_mul]
  rw [Matrix.det_apply'] at hn
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  refine ⟨σ, fun i => ?_⟩
  have hi : M (σ i) i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (mem_univ _)
  have sm : ∑ k, M (σ i) k • B k = T (σ i) := by
    rw [← he]
    funext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have up : mat ℚ (Function.update b.val i (t.val (σ i))) = B.updateRow i (T (σ i)) := by
    ext k j
    by_cases e : k = i
    · subst k; simp [mat, T]
    · simp [mat, B, updateRow_apply,e]
  rw [up, ← sm, isUnit_iff_isUnit_det, det_updateRow_sum, smul_eq_mul]
  exact (isUnit_iff_ne_zero.mpr hi).mul hb

def Best (w : E → ℝ) (b : Bases) : Prop :=
  ∀ t : Bases, ∑ i, w (t.val i) ≤ ∑ i, w (b.val i)

lemma get_best (w : E → ℝ) : ∃ b, Best w b := by
  classical
  let _ : Nonempty Bases := ⟨basic⟩
  let _ : Fintype Bases := Fintype.ofFinite _
  obtain ⟨b,_,h⟩ := Finset.exists_max_image univ (fun b : Bases => ∑ i, w (b.val i))
    univ_nonempty
  exact ⟨b, fun t => h t (mem_univ t)⟩

lemma dominates {w : E → ℝ} {b : Bases} (hb : Best w b) (t : Bases) :
    ∃ σ : Equiv.Perm A, ∀ i, w (t.val (σ i)) ≤ w (b.val i) := by
  classical
  obtain ⟨σ,hσ⟩ := exchange b t
  refine ⟨σ, fun i => ?_⟩
  let c : Bases := ⟨_, hσ i⟩
  have h := hb c
  have r : ∑ j ∈ univ.erase i, w (c.val j) = ∑ j ∈ univ.erase i, w (b.val j) := by
    apply sum_congr rfl
    intro j hj
    exact congrArg w (Function.update_of_ne (mem_erase.mp hj).1 _ _)
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun i => w (b.val i))
    (mem_univ i), r] at h
  simpa only [c, Function.update_self] using (le_of_add_le_add_right h)

end SquareGrid

-- Grid arguments for the present problem, using OpenAI math (Apache-2.0), family 383.
