import Conjectures.Goldbach.Ogp14SecondUnion13.Part4Image

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Artin Artin.Actions ArtinLines Artin188
open scoped Classical
noncomputable section

namespace SecondUnion.Small
namespace LocalCount

abbrev Aut (l : ℕ) := V l ≃+ V l
abbrev Col (l : ℕ) := Fin 6 → V l

variable {l : ℕ} [Fact l.Prime]

lemma aut_size : (Nat.card (Aut l) : ℚ) = A l := by
  let e : (V l ≃ₗ[ZMod l] V l) ≃ Aut l :=
    { toFun := fun f => f.toAddEquiv
      invFun := fun f => LinearEquiv.ofBijective (f.toAddMonoidHom.toZModLinearMap l) f.bijective
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  let b : Matrix.GeneralLinearGroup (Fin 2) (ZMod l) ≃ Aut l :=
    Matrix.GeneralLinearGroup.toLin.toEquiv.trans
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).toEquiv.trans e)
  have h := (Fact.out : l.Prime).one_lt
  have h1 : l ≤ l^2 := by nlinarith
  rw [← Nat.card_congr b, Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two]
  simp [A, Nat.cast_sub h1, Nat.cast_sub (show 1 ≤ l^2 by omega)]

-- Put a nonzero covector in the first coordinate.
def changeBasis (d : Option (ZMod l)) (u : (ZMod l)ˣ) : Aut l where
  toFun x := ![form d u x, match d with | none => x 1 | some _ => x 0]
  invFun x := match d with
    | none => ![x 0 / u.val, x 1]
    | some a => ![x 1, x 0 / u.val + a * x 1]
  left_inv x := by
    funext i
    cases d <;> fin_cases i <;> simp [form,u.ne_zero]
  right_inv x := by
    funext i
    cases d <;> fin_cases i <;> simp [form] <;> field_simp
  map_add' x y := by
    funext i
    cases d <;> fin_cases i <;> simp

def preserves (g : Aut l) (f : Cov l) := ∀ x, f.val (g x) = f.val x

lemma first_coordinate (f : Cov l) : ∃ e : Aut l, ∀ x, e x 0 = f.val x := by
  obtain ⟨⟨d,u⟩,rfl⟩ := marked_bij.surjective f
  exact ⟨changeBasis d u, fun _ => rfl⟩

def row (g : Aut l) : Cov l :=
  ⟨(form none 1).comp g.toAddMonoidHom,by
    intro h
    have he := DFunLike.congr_fun h (g.symm (e₀ l))
    simp [form,e₀] at he⟩

lemma row_sum [Fintype (Aut l)] [Fintype (Cov l)] :
    (∑ g : Aut l, ∑ f : Cov l, if preserves g f then (1:ℚ) else 0) = A l := by
  rw [sum_comm]
  calc
    _ = ∑ f : Cov l, ∑ g : Aut l, if row g = f then (1:ℚ) else 0 := by
      refine sum_congr rfl fun f _ => ?_
      obtain ⟨e,he⟩ := first_coordinate f
      let b : Aut l ≃ Aut l :=
        { toFun := fun g => g.trans e
          invFun := fun g => g.trans e.symm
          left_inv := fun g => AddEquiv.ext fun x => e.symm_apply_apply (g x)
          right_inv := fun g => AddEquiv.ext fun x => e.apply_symm_apply (g x) }
      apply Fintype.sum_equiv b
      intro g
      have h : row (b g) = f ↔ preserves g f := by
        rw [Subtype.ext_iff, AddMonoidHom.ext_iff]
        change (∀ x, (1 : (ZMod l)ˣ).val * e (g x) 0 = f.val x) ↔ _
        simp [he,preserves]
      simp only [h]
    _ = A l := by
      rw [sum_comm]
      simpa [Nat.card_eq_fintype_card] using (aut_size (l := l))

def trivial (l : ℕ) : Aut l := AddEquiv.refl _
def hasLine (g : Aut l) := deficient 1 l g 0

lemma test_preserves (g : Aut l) (d : Option (ZMod l)) (u : (ZMod l)ˣ) :
    test (g,(0 : Fin 1 → V l)) d ↔ preserves g (classify l (d,u)) := by
  rw [← test_iff _ _ u 0, turn_fix]
  simp [map_sub, sub_eq_zero, preserves]

lemma count_lines (g : Aut l) [Fintype (Cov l)] :
    (∑ f : Cov l, if preserves g f then (1:ℚ) else 0) =
      ((if hasLine g then 1 else 0) + (if g = trivial l then (l:ℚ) else 0)) * (l-1 : ℚ) := by
  have hv : (Fintype.card (ZMod l)ˣ : ℚ) = (l:ℚ)-1 := by
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : l.Prime).one_le, Nat.cast_one]
  rw [← Equiv.sum_comp (classify l), Fintype.sum_prod_type]
  simp only [← test_preserves, sum_const, card_univ, nsmul_eq_mul, hv, mul_comm ((l:ℚ)-1),
    ← sum_mul]
  rw [sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, test_card, line_count]
  simp [hasLine,trivial]
  left
  congr 2

lemma id_line : hasLine (trivial l) := by
  have hz := (cols_zero 1 l (trivial l) 0).mpr ⟨rfl,rfl⟩
  intro x hx y hy
  rw [hz x hx,hz y hy]
  rfl

lemma number_lines [Fintype (Aut l)] :
    (∑ g : Aut l, if hasLine g then (1:ℚ) else 0) = c l + 1 := by
  let : Fintype (Cov l) := Fintype.ofEquiv _ (classify l)
  have h := row_sum (l := l)
  simp only [count_lines, ← sum_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h
  have hl : 1 < (l:ℚ) := by exact_mod_cast (Fact.out : l.Prime).one_lt
  apply mul_right_cancel₀ (sub_ne_zero.mpr hl.ne')
  unfold A at h
  unfold c
  linarith


lemma test_ex (g : Aut l) (v : Fin 1 → V l) :
    deficient 1 l g v ↔ ∃ d, test (g,v) d := by
  have hh : (∃ d, test (g,v) d) ↔ 0 < Nat.card {d // test (g,v) d} := by
    rw [Nat.card_pos_iff]
    exact ⟨fun ⟨d,h⟩ => ⟨⟨⟨d,h⟩⟩,inferInstance⟩,fun ⟨⟨d⟩,_⟩ => ⟨d.val,d.property⟩⟩
  rw [hh, test_card, line_count]
  dsimp only
  split_ifs with h k k
  · exact iff_of_true h (by positivity)
  · exact iff_of_true h (by positivity)
  · exact (h (by rw [k.1,k.2]; exact id_line)).elim
  · simp [h]

lemma test_col (g : Aut l) (v : Fin 1 → V l) (d : Option (ZMod l)) :
    test (g,v) d ↔ test (g,(0 : Fin 1 → V l)) d ∧ form d 1 (v 0) = 0 := by
  rw [← test_iff _ _ 1 0,← test_iff (g,(0 : Fin 1 → V l)) d 1 0,turn_fix,turn_fix]
  simp only [Fin.forall_fin_one, Pi.zero_apply, map_zero, and_true]
  rfl

lemma unique_line (g : Aut l) (hne : g ≠ trivial l) (hg : hasLine g) :
    ∃ d : Option (ZMod l), ∀ v : Fin 1 → V l,
      deficient 1 l g v ↔ form d 1 (v 0) = 0 := by
  obtain ⟨d,hd⟩ := (test_ex g 0).mp hg
  have hu : Nat.card {d // test (g,(0 : Fin 1 → V l)) d} = 1 := by
    rw [test_card,line_count]
    change (if deficient 1 l g 0 then 1 else 0) + (if g = AddEquiv.refl _ ∧ _ then l else 0) = 1
    change deficient 1 l g 0 at hg
    rw [ite_eq_left hg,ite_eq_right (fun h => hne h.1)]
  obtain ⟨hs,_⟩ := Nat.card_eq_one_iff_unique.mp hu
  refine ⟨d,fun v => ?_⟩
  rw [test_ex]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨hb,h⟩ := (test_col g v b).mp hb
    have he : b = d := congrArg Subtype.val (hs.elim ⟨b,hb⟩ ⟨d,hd⟩)
    rwa [← he]
  · exact fun h => ⟨d,(test_col g v d).mpr ⟨hd,h⟩⟩

lemma id_bad (T : Finset ℤ) (ht : T.Nonempty) (v : Col l) :
    ¬ goodAt T (trivial l,v) := by
  obtain ⟨t,ht⟩ := ht
  intro h
  apply h t ht
  let w := (combine t (trivial l,v)).2
  change deficient 1 l (trivial l) w
  have hc : ∀ a ∈ cols 1 l (trivial l) w, a = (0,0) ∨ a = pair (w 0) := by
    rw [cols_all _ _ _ _ (fun a => a = (0,0) ∨ a = pair (w 0))]
    simp [pair,trivial,Fin.forall_fin_one]
  intro a ha b hb
  rcases hc a ha with rfl|rfl <;> rcases hc b hb with rfl|rfl <;> simp [mul_comm]

def splitCols (d : Option (ZMod l)) :
    Col l ≃ (Fin 6 → ZMod l) × (Fin 6 → ZMod l) where
  toFun v := (fun i => form d 1 (v i), fun i => changeBasis d 1 (v i) 1)
  invFun z := fun i => (changeBasis d 1).symm ![z.1 i,z.2 i]
  left_inv v := by
    funext i
    apply (changeBasis d 1).injective
    rw [AddEquiv.apply_symm_apply]
    funext j
    fin_cases j <;> rfl
  right_inv z := by
    apply Prod.ext <;> funext i
    · change changeBasis d 1 ((changeBasis d 1).symm ![z.1 i,z.2 i]) 0 = _
      rw [AddEquiv.apply_symm_apply]
      rfl
    · change changeBasis d 1 ((changeBasis d 1).symm ![z.1 i,z.2 i]) 1 = _
      rw [AddEquiv.apply_symm_apply]
      rfl

lemma col_good (T : Finset ℤ) (g : Aut l) (hne : g ≠ trivial l) (hg : hasLine g) :
    (∑ v : Col l, if goodAt T (g,v) then (1:ℚ) else 0) =
    (l:ℚ)^12 * (1 - loss l (residueCount T l)) := by
  obtain ⟨d,hd⟩ := unique_line g hne hg
  let B := T.image fun t : ℤ => (t : ZMod l)
  have he (v : Col l) : goodAt T (g,v) ↔ (splitCols d v).1 ∈ good l B := by
    simp only [goodAt, combine, hd, good, mem_filter, mem_univ, true_and, B,
      forall_mem_image, map_sum, map_zsmul]
    simp [splitCols,zsmul_eq_mul,mul_comm]
  calc
    _ = ∑ z : (Fin 6 → ZMod l) × (Fin 6 → ZMod l),
          if z.1 ∈ good l B then (1:ℚ) else 0 :=
      Fintype.sum_equiv (splitCols d) _ _ (fun v => by simp only [he])
    _ = ((good l B).card:ℚ) * (l:ℚ)^6 := by
      rw [Fintype.sum_prod_type]
      change (∑ x : Fin 6 → ZMod l, ∑ _ : Fin 6 → ZMod l, if x ∈ good l B then (1:ℚ) else 0) = _
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Fintype.card_fun,
        Fintype.card_fin, ZMod.card, Nat.cast_pow]
      rw [sum_boole, filter_mem_eq_inter, univ_inter, mul_comm]
    _ = _ := by
      change _ = _ * (1 - loss l B.card)
      rw [← density]
      have h : (l:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
      field_simp


lemma col_size : (Nat.card (Col l):ℚ) = (l:ℚ)^12 := by
  simp [Col, V, ← pow_mul]

lemma col_total (T : Finset ℤ) (ht : T.Nonempty) (g : Aut l) :
    (∑ v : Col l, if goodAt T (g,v) then (1:ℚ) else 0) =
    (l:ℚ)^12 * (1 - (if g = trivial l then 1 else 0) -
      ((if hasLine g then 1 else 0) - (if g = trivial l then 1 else 0)) *
        loss l (residueCount T l)) := by
  by_cases h : g = trivial l
  · subst g
    simp [id_bad T ht,id_line]
  by_cases hg : hasLine g
  · simp [col_good T g h hg,h,hg]
  have hs (v : Col l) : goodAt T (g,v) := by
    intro t _ hf
    obtain ⟨d,hd⟩ := (test_ex _ _).mp hf
    exact hg ((test_ex _ _).mpr ⟨d,((test_col _ _ _).mp hd).1⟩)
  simp only [hs,ite_true, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    col_size, ite_eq_right h, ite_eq_right hg]
  ring

theorem local_fraction (T : Finset ℤ) (ht : T.Nonempty) :
    (Nat.card {a : Aff 6 l // goodAt T a} : ℚ) / Nat.card (Aff 6 l) =
      q l (residueCount T l) := by
  let : Fintype (Aut l) := Fintype.ofFinite _
  have hn : (Nat.card {a : Aff 6 l // goodAt T a} : ℚ) =
      (l:ℚ)^12 * (A l - 1 - c l * loss l (residueCount T l)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole,
      Fintype.sum_prod_type]
    simp only [col_total T ht, ← mul_sum, sum_sub_distrib, ← sum_mul,
      number_lines, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true,
      ← Nat.card_eq_fintype_card, aut_size]
    ring
  have ha : A l ≠ 0 := by
    rw [← aut_size]
    exact_mod_cast (Nat.card_pos (α := Aut l)).ne'
  have hl : (l:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rw [hn, Nat.card_prod, Nat.cast_mul, aut_size, col_size, q]
  field_simp

end LocalCount

set_option maxHeartbeats 600000 in
theorem product_of_full {P : Fin 6 → E.Point} (D : Artin.Family (W := W) P)
    {S : Finset ℕ} (hp : Cutoff.primes S) (T : Finset ℤ) (ht : T.Nonempty)
    (h : Function.Surjective (frames D hp)) :
    proportion D hp T = ((∏ l ∈ S, q l (residueCount T l) : ℚ) : ℝ) := by
  have he : frames D hp '' {σ | success hp T (frames D hp σ)} =
      {a : Frames S | success hp T a} := by
    ext a
    exact ⟨fun ⟨_,hb,ha⟩ => ha ▸ hb,fun ha => by
      obtain ⟨σ,rfl⟩ := h a
      exact ⟨σ,ha,rfl⟩⟩
  let : ∀ i : S, Fact (Nat.Prime i.val) := fun i => ⟨hp _ i.property⟩
  let b : {a : Frames S // success hp T a} ≃ (∀ i : S, {a : Aff 6 i.val // goodAt T a}) :=
    Equiv.subtypePiEquivPi
  unfold proportion
  rw [he, Set.range_eq_univ.mpr h, Set.ncard_univ, ← Nat.card_coe_set_eq]
  change (Nat.card {a : Frames S // success hp T a} : ℝ) / Nat.card (∀ i : S, Aff 6 i.val) = _
  rw [Nat.card_congr b, Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib, ← prod_coe_sort S, Rat.cast_prod]
  apply prod_congr rfl
  intro i _
  simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ))
      (LocalCount.local_fraction (l := i.val) T ht)

end SecondUnion.Small
