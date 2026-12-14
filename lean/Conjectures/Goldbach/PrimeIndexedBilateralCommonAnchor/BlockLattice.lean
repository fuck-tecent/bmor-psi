import Mathlib

open Finset

namespace BilateralAnchor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the value of a function determines one coordinate when the others are fixed,
count the points in a slab by recording that value and the remaining coordinates. -/
theorem block_slab (f : (ι → ℤ) → ℤ) (a : ι)
    (hf : ∀ x y, (∀ i ≠ a, x i = y i) → f x = f y → x = y)
    (K : Finset (ι → ℤ)) (I J : Finset ℤ) (hK : ∀ n ∈ K, ∀ i, n i ∈ I) :
    (K.filter fun n => f n ∈ J).card ≤ J.card * I.card ^ (Fintype.card ι - 1) := by
  let S := K.filter fun n => f n ∈ J
  let e : S → J × (↥((univ : Finset ι).erase a) → I) := fun x =>
    (⟨f x.val, (mem_filter.mp x.property).2⟩,
      fun i => ⟨x.val i.val, hK x.val (mem_filter.mp x.property).1 i.val⟩)
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    refine hf x.val y.val ?_ (congrArg Subtype.val (congrArg Prod.fst h))
    intro i hi
    let j : ↥((univ : Finset ι).erase a) := ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩⟩
    exact congrArg Subtype.val (congrFun (congrArg Prod.snd h) j)
  simpa only [S, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    card_erase_of_mem (mem_univ a), card_univ] using Fintype.card_le_of_injective e he

theorem block_linear_injective (a : ι) (c : ι → ℤ) (b : ℤ) (hc : c a ≠ 0)
    (x y : ι → ℤ) (hxy : ∀ i ≠ a, x i = y i)
    (he : b + ∑ i, c i * x i = b + ∑ i, c i * y i) : x = y := by
  have hd := sub_eq_zero.mpr (add_left_cancel he)
  rw [← sum_sub_distrib, sum_eq_single a] at hd
  · have ha := mul_left_cancel₀ hc (sub_eq_zero.mp hd)
    funext i
    by_cases hi : i = a
    · exact hi.symm ▸ ha
    · exact hxy i hi
  · intro i _ hi
    rw [hxy i hi, sub_self]
  · simp

theorem block_linear_slab (a : ι) (c : ι → ℤ) (b : ℤ) (hc : c a ≠ 0)
    (K : Finset (ι → ℤ)) (I J : Finset ℤ) (hK : ∀ n ∈ K, ∀ i, n i ∈ I) :
    (K.filter fun n => b + ∑ i, c i * n i ∈ J).card ≤
      J.card * I.card ^ (Fintype.card ι - 1) :=
  block_slab (fun n => b + ∑ i, c i * n i) a (block_linear_injective a c b hc) K I J hK

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {ι : Type*} [Fintype ι]

/-- An integral affine form on the ambient lattice. -/
def faceAffine (b : ℤ) (c n : ι → ℤ) : ℤ := b + ∑ i, c i * n i

/-- The variation of an affine form on a residue box is controlled
by its coefficient norm times the side length. -/
theorem face_shift (b : ℤ) (c n r : ι → ℤ) (L Q : ℕ)
    (hc : ∑ i, |c i| ≤ (L : ℤ)) (hr : ∀ i, 0 ≤ r i ∧ r i < (Q : ℤ)) :
    |faceAffine b c (n + r) - faceAffine b c n| ≤ (L : ℤ) * Q := by
  have heq : faceAffine b c (n + r) - faceAffine b c n = ∑ i, c i * r i := by
    simp only [faceAffine, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  rw [heq]
  calc
    _ ≤ ∑ i, |c i * r i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| * (Q : ℤ) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (hr i).1]
      exact mul_le_mul_of_nonneg_left (hr i).2.le (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- Two boundary strips. They may overlap when the interval is short. -/
def faceStrip (l u : ℤ) (W : ℕ) : Finset ℤ :=
  Ico l (l + W) ∪ Ioc (u - W) u

theorem faceStrip_card (l u : ℤ) (W : ℕ) : (faceStrip l u W).card ≤ 2 * W := by
  unfold faceStrip
  refine (card_union_le _ _).trans ?_
  rw [Int.card_Ico, Int.card_Ioc]
  omega

theorem mem_faceStrip {l u x y : ℤ} {W : ℕ}
    (hx : x ∈ Icc l u) (hy : y ∉ Icc l u) (hxy : |y - x| ≤ (W : ℤ)) :
    x ∈ faceStrip l u W := by
  rw [mem_Icc] at hx hy
  rw [abs_le] at hxy
  rw [faceStrip, mem_union, mem_Ico, mem_Ioc]
  omega

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Every point that leaves the polytope after translation lies in a strip
near one of the original faces. Each strip loses one free coordinate. -/
theorem block_boundary (b l u : κ → ℤ) (c : κ → ι → ℤ) (L Q : ℕ)
    (hne : ∀ j, ∃ i, c j i ≠ 0) (hc : ∀ j, ∑ i, |c j i| ≤ (L : ℤ))
    (K : Finset (ι → ℤ)) (I : Finset ℤ)
    (hk : ∀ n, n ∈ K ↔ ∀ j, b j + ∑ i, c j i * n i ∈ Icc (l j) (u j))
    (hK : ∀ n ∈ K, ∀ i, n i ∈ I)
    (r : ι → ℤ) (hr : ∀ i, 0 ≤ r i ∧ r i < (Q : ℤ)) :
    (K.filter fun n => n+r ∉ K).card ≤
      Fintype.card κ * (2 * (L*Q) * I.card^(Fintype.card ι-1)) := by
  let S (j : κ) := K.filter fun n =>
    faceAffine (b j) (c j) n ∈ faceStrip (l j) (u j) (L*Q)
  have hcover : (K.filter fun n => n+r ∉ K) ⊆ univ.biUnion S := by
    intro n hn
    obtain ⟨hn, hout⟩ := mem_filter.mp hn
    obtain ⟨j,hj⟩ := not_forall.mp (mt (hk (n+r)).mpr hout)
    refine mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hn, ?_⟩⟩
    apply mem_faceStrip ((hk n).mp hn j) hj
    rw [Nat.cast_mul]
    exact face_shift (b j) (c j) n r L Q (hc j) hr
  refine (card_le_card hcover).trans ?_
  rw [← card_univ (α := κ)]
  refine card_biUnion_le_card_mul univ S _ fun j _ => ?_
  obtain ⟨i,hi⟩ := hne j
  exact (block_linear_slab i (c j) (b j) hi K I
    (faceStrip (l j) (u j) (L*Q)) hK).trans
    (Nat.mul_le_mul_right _ (faceStrip_card (l j) (u j) (L*Q)))

end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem block_shift_single {X : Type*} [AddCommGroup X] [DecidableEq X]
    (K : Finset X) (r : X) (F : X → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (B : ℕ) (hb : (K.filter fun n => n+r ∉ K).card ≤ B) :
    |(∑ n ∈ K, F n) - (∑ n ∈ K, F (n+r))| ≤ B := by
  let T := K.image fun n => n+r
  have hinj : Function.Injective (fun n : X => n + r) := fun _ _ h => add_right_cancel h
  have ht : T.card = K.card := card_image_of_injective _ hinj
  have hdiff : T \ K = (K.filter fun n => n+r ∉ K).image (fun n => n+r) := by
    ext x
    simp only [T, mem_sdiff, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨n, hn, rfl⟩, h⟩
      exact ⟨n, ⟨hn, h⟩, rfl⟩
    · rintro ⟨n, ⟨hn, h⟩, rfl⟩
      exact ⟨⟨n, hn, rfl⟩, h⟩
  have hb' : (T \ K).card ≤ B := by
    rw [hdiff, card_image_of_injective _ hinj]
    exact hb
  have hb'' : (K \ T).card ≤ B := (card_sdiff_comm ht.symm).trans_le hb'
  have hsum (A : Finset X) (ha : A.card ≤ B) : 0 ≤ (∑ x ∈ A, F x) ∧ (∑ x ∈ A, F x) ≤ B := by
    refine ⟨sum_nonneg fun x _ => (hF x).1, ?_⟩
    calc
      _ ≤ ∑ _x ∈ A, (1 : ℝ) := sum_le_sum fun x _ => (hF x).2
      _ = A.card := by simp
      _ ≤ _ := by exact_mod_cast ha
  have he : (∑ n ∈ K, F (n+r)) = ∑ x ∈ T, F x := (sum_image hinj.injOn).symm
  rw [he, ← sum_sdiff_sub_sum_sdiff, abs_le]
  have h₁ := hsum _ hb'
  have h₂ := hsum _ hb''
  constructor <;> linarith

/-- A translate loses as many points as it gains, so the one-sided
boundary count already bounds the discrepancy of a bounded weight. -/
theorem block_shift {X : Type*} [AddCommGroup X] [DecidableEq X] (K R : Finset X)
    (hR : R.Nonempty) (F : X → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (c : ℝ)
    (hc : ∀ n, ∑ r ∈ R, F (n+r) = (R.card : ℝ) * c) (B : ℕ)
    (hb : ∀ r ∈ R, (K.filter fun n => n+r ∉ K).card ≤ B) :
    |(∑ n ∈ K, F n) - (K.card : ℝ) * c| ≤ B := by
  have hr : 0 < (R.card : ℝ) := by exact_mod_cast card_pos.mpr hR
  have he : (∑ r ∈ R, ((∑ n ∈ K, F n) - (∑ n ∈ K, F (n+r)))) =
      R.card * ((∑ n ∈ K, F n) - K.card * c) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_comm (s := R) (t := K)]
    simp only [hc, sum_const, nsmul_eq_mul]
    ring
  have h := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun r hr' => block_shift_single K r F hF B (hb r hr'))
  rw [he, abs_mul, abs_of_pos hr, sum_const, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h hr

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q]

def blockReps : Finset (ι → ℤ) :=
  univ.image fun r : ι → ZMod q => fun i => ((r i).val : ℤ)

theorem blockReps_nonempty : (blockReps ι q).Nonempty :=
  univ_nonempty.image _

variable {ι}

omit [Fintype ι] [DecidableEq ι] in
private theorem blockReps_inj :
    Function.Injective (fun r : ι → ZMod q => fun i => ((r i).val : ℤ)) := by
  intro r s h
  funext i
  apply ZMod.val_injective
  exact Int.ofNat_inj.mp (congrFun h i)

theorem blockReps_card : (blockReps ι q).card = Fintype.card (ι → ZMod q) := by
  rw [blockReps, card_image_of_injective _ (blockReps_inj q), card_univ]

theorem blockReps_avg (f : (ι → ZMod q) → ℝ) (n : ι → ℤ) :
    (∑ r ∈ blockReps ι q, f (fun i => ((n+r) i : ZMod q))) =
      ((blockReps ι q).card : ℝ) * ((∑ u, f u) / (Fintype.card (ι → ZMod q) : ℝ)) := by
  have hp : 0 < (Fintype.card (ι → ZMod q) : ℝ) := by positivity
  rw [blockReps_card, mul_div_cancel₀ _ hp.ne', blockReps, sum_image (blockReps_inj q).injOn]
  refine Fintype.sum_equiv (Equiv.addLeft (fun i => (n i : ZMod q))) _ _ fun r => ?_
  simp only [Pi.add_apply, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
    Equiv.coe_addLeft]
  rfl

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Averaging all residue translations gives a boundary estimate uniform
in the constant terms of the defining inequalities. -/
theorem block_discrepancy (b l u : κ → ℤ) (c : κ → ι → ℤ) (L Q : ℕ) [NeZero Q]
    (hne : ∀ j, ∃ i, c j i ≠ 0) (hc : ∀ j, ∑ i, |c j i| ≤ (L : ℤ))
    (K : Finset (ι → ℤ)) (I : Finset ℤ)
    (hk : ∀ n, n ∈ K ↔ ∀ j, b j + ∑ i, c j i * n i ∈ Icc (l j) (u j))
    (hK : ∀ n ∈ K, ∀ i, n i ∈ I)
    (f : (ι → ZMod Q) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |(∑ n ∈ K, f (fun i => (n i : ZMod Q))) -
      K.card * ((∑ x, f x) / (Fintype.card (ι → ZMod Q) : ℝ))| ≤
      ((Fintype.card κ * (2 * (L*Q) * I.card^(Fintype.card ι-1)) : ℕ) : ℝ) := by
  apply block_shift K (blockReps ι Q) (blockReps_nonempty ι Q)
    (fun n => f (fun i => (n i : ZMod Q))) (fun _ => hf _) _ (blockReps_avg Q f)
  intro r hr
  apply block_boundary b l u c L Q hne hc K I hk hK
  obtain ⟨x,_,rfl⟩ := mem_image.mp hr
  intro i
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (x i).val_lt⟩

end BilateralAnchor
