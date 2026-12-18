import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.BoxGrid
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.PrimeBands

/-! A quantitative bound on boxes meeting the product cutoffs. We count
principal products with their permutation multiplicities. On each half
of a horizontal lattice line the quadratic form separates two points
by at least the square of their distance. -/
open Finset Filter Real
open scoped Classical
noncomputable section
namespace Disc35
namespace Rect

def line (a : R) : ℤ × Bool := (a.im,decide (0 ≤ 2*a.re+a.im))

variable {X n : ℕ} {T W : ℝ}

theorem line_separation {a b : R} (he : line a = line b) :
    ((a.re:ℝ)-b.re)^2 ≤ |massN (prin a) - massN (prin b)| := by
  have hi : a.im = b.im := congrArg Prod.fst he
  have hs : 0 ≤ 2*a.re+a.im ↔ 0 ≤ 2*b.re+b.im := by
    simpa [line] using congrArg Prod.snd he
  rw [massN,massN,norm_cast,norm_cast,hi]
  have hp : (0:ℝ) ≤ 2*a.re+b.im ↔ (0:ℝ) ≤ 2*b.re+b.im := by
    rw [hi] at hs
    exact_mod_cast hs
  have hn : (0:ℝ) ≤ (2*a.re+b.im:ℝ) * (2*b.re+b.im) := by
    by_cases ha : (0:ℝ) ≤ 2*a.re+b.im
    · exact mul_nonneg ha (hp.mp ha)
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ha) (le_of_not_ge (mt hp.mpr ha))
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  nlinarith only [mul_nonneg hn (sq_nonneg ((a.re:ℝ)-b.re))]

def strip (X : ℕ) (T W : ℝ) :=
  (disk (2*X)).filter fun a => |massN (prin a) - T| ≤ 2*W

theorem line_card (hw : 1 ≤ W) (u : ℤ × Bool) (hu : u ∈ (strip X T W).image line) :
    (((strip X T W).filter fun a => line a = u).card:ℝ) ≤ 5 * √W := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  let m := ⌊2 * √W⌋₊
  have hm : (m:ℝ) ≤ 2 * √W := Nat.floor_le (by positivity)
  have hh : ((strip X T W).filter fun b => line b = line a).card ≤
      (Icc (a.re-m) (a.re+m)).card := by
    apply card_le_card_of_injOn (fun b : R => b.re)
    · intro b hb
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      have h₁ := abs_le.mp (mem_filter.mp ha).2
      have h₂ := abs_le.mp (mem_filter.mp hb).2
      have h₃ : |massN (prin b) - massN (prin a)| ≤ 4*W := abs_le.mpr (by constructor <;> linarith)
      have h₄ : |(b.re:ℝ)-a.re| ≤ 2 * √W := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [sq_abs,mul_pow,Real.sq_sqrt (zero_le_one.trans hw)]
        exact (line_separation he).trans (by linarith)
      have h₅ : (b.re-a.re).natAbs ≤ m := Nat.le_floor (by simpa using h₄)
      change b.re ∈ Icc (a.re-m) (a.re+m)
      rw [mem_Icc]
      omega
    intro b hb c hc hbc
    have h := (mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm
    exact QuadraticAlgebra.ext hbc (congrArg Prod.fst h)
  have hc : (Icc (a.re-m) (a.re+m)).card = 2*m + 1 := by rw [Int.card_Icc]; omega
  rw [hc] at hh
  apply (Nat.cast_le (α:=ℝ) |>.mpr hh).trans
  push_cast
  linarith [show 1 ≤ √W from Real.le_sqrt_of_sq_le (by simpa using hw)]

theorem strip_bound (hx : 1 < X) (hw : 1 ≤ W) :
    ((strip X T W).card:ℝ) ≤ 180 * √W * √X := by
  let s := strip X T W
  let t := s.image line
  have ht : t ⊆ side (2*X) ×ˢ (univ : Finset Bool) := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨(coord_bounds (mem_disk.mp (mem_filter.mp ha).1)).2,mem_univ _⟩
  have hc : (t.card:ℝ) ≤ 36 * √X := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card ht)).trans
    rw [card_product,card_univ,Fintype.card_bool]
    have h := side_card (2*X) (by omega)
    push_cast at h ⊢
    have he : √(2*(X:ℝ)) ≤ 2 * √X := by
      rw [sqrt_le_iff,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
      exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) X]⟩
    linarith
  have he : Set.MapsTo line (↑s : Set R) (↑t : Set (ℤ × Bool)) :=
    fun _ ha => mem_image_of_mem line ha
  rw [card_eq_sum_card_fiberwise he,Nat.cast_sum]
  apply (sum_le_sum (fun u hu => line_card hw u hu)).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 5*√W)).trans_eq (by ring)

variable {F : Frame n} {s : Finset (Fin n → Idl)}

theorem tuple_card (hs : s ⊆ F.points) :
    s.card ≤ n.factorial * (s.image idealProduct).card := by
  apply card_le_mul_card_image
  intro I hI
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hI
  have hp (y : Fin n → Idl) (hy : y ∈ s) : ∀ p ∈ List.ofFn y, Prime p := by
    intro p h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (mem_points.mp (hs hy) i).1
  have hh : (s.filter fun y => idealProduct y = idealProduct x).card ≤
      (List.ofFn x).permutations.toFinset.card := by
    apply card_le_card_of_injOn List.ofFn _ List.ofFn_injective.injOn
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    rw [mem_coe,List.mem_toFinset,List.mem_permutations,← Multiset.coe_eq_coe,
      ← factors_of_list (hp y hy),← factors_of_list (hp x hx),List.prod_ofFn,List.prod_ofFn]
    exact congrArg UniqueFactorizationMonoid.normalizedFactors he
  exact hh.trans ((List.toFinset_card_le _).trans_eq (by rw [List.length_permutations,List.length_ofFn]))

theorem strip_card (hx : 1 < X) (hw : 1 ≤ W) (h : Valid F X) (hs : s ⊆ F.points)
    (hu : ∀ x ∈ s, sizeOfTuple x ≤ 2*X) (hb : ∀ x ∈ s, |sizeOfTuple x - T| ≤ 2*W) :
    (s.card:ℝ) ≤ n.factorial * (180 * √W * √X) := by
  have hi : s.image idealProduct ⊆ (strip X T W).image prin := by
    intro I hI
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hI
    obtain ⟨hn,hc⟩ := box_class h.principal x (hs hx')
    obtain ⟨a,ha⟩ := (cl_principal hn).mp hc
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨disk_norm.mpr ?_,?_⟩,ha.symm⟩
    · rw [← ha]
      have he := hu x hx'
      unfold sizeOfTuple massN at he
      exact_mod_cast he
    rw [← ha]; exact hb x hx'
  apply (Nat.cast_le (α:=ℝ) |>.mpr (tuple_card hs)).trans
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr ((card_le_card hi).trans card_image_le)).trans
    (strip_bound hx hw)) (Nat.cast_nonneg _)

def area (n : ℕ) : ℝ := n.factorial * 180
theorem area_pos (n : ℕ) : 0 < area n :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by norm_num)

def edge (X : ℕ) (x : Fin n → Idl) :=
  |sizeOfTuple x - X/2| ≤ 2*(spread X * X) ∨ |sizeOfTuple x - X| ≤ 2*(spread X * X)

theorem mixed (h : Fine n X) (ht : Thin F X) (hm : (F.shell X).Nonempty)
    (hn : ¬ F.shell X = F.points) : F.points.filter (edge X) = F.points := by
  have he : ∃ y ∈ F.points, ¬inside X y := by
    by_contra! he
    exact hn (filter_true_of_mem he)
  obtain ⟨y,hy,hn'⟩ := he
  obtain ⟨z,hz⟩ := hm
  obtain ⟨hz,hl,hu⟩ := mem_filter.mp hz
  have hh : (F.shell X).Nonempty := ⟨z,mem_filter.mpr ⟨hz,hl,hu⟩⟩
  apply filter_true_of_mem
  intro x hx
  have h₁ := size_diff h ht hh hx hy
  have h₂ := size_diff h ht hh hy hx
  have h₃ := size_diff h ht hh hx hz
  have h₄ := size_diff h ht hh hz hx
  by_cases hlo : (X:ℝ)/2 < sizeOfTuple y
  · have hhi := not_le.mp (fun hh => hn' ⟨hlo,hh⟩)
    exact Or.inr (abs_le.mpr (by constructor <;> linarith))
  exact Or.inl (abs_le.mpr (by constructor <;> linarith))

theorem cover_sub (F : Frame n) (X : ℕ) : F.cover X ⊆ F.points := by
  intro x hx
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
  exact (mem_cell.mp hj).1

theorem cover_size (h : Fine n X) (F : Frame n) (x : Fin n → Idl) (hx : x ∈ F.cover X) :
    sizeOfTuple x ≤ 2 * X := by
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  exact (size_le hx).trans (upper_prod h (thin_cell F X j) (mem_filter.mp hj).2)

theorem cover_mass (h : Fine n X) (hv : Valid F X) :
    ((F.cover X).card:ℝ) ≤ area n * X := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast h.large.le
  have hb (x) (hx : x ∈ F.cover X) : |sizeOfTuple x - 0| ≤ 2*X := by
    rw [sub_zero,abs_of_nonneg (by exact Nat.cast_nonneg _ : 0 ≤ sizeOfTuple x)]
    exact cover_size h F x hx
  apply (strip_card h.large hx hv (cover_sub ..) (cover_size h F) hb).trans_eq
  rw [area,mul_assoc (180:ℝ),Real.mul_self_sqrt (Nat.cast_nonneg _),mul_assoc]

theorem edge_bound (h : Fine n X) (hv : Valid F X) (T : ℝ) :
    (((F.cover X).filter fun x => |sizeOfTuple x - T| ≤ 2*(spread X*X)).card:ℝ) ≤
      area n * (X/(log X)^24) := by
  refine (strip_card h.large h.scale hv ((filter_subset ..).trans (cover_sub ..))
    (fun x hx => cover_size h F x (mem_filter.mp hx).1)
    (fun x hx => (mem_filter.mp hx).2)).trans_eq ?_
  have he : √(spread X) = 1 / log X^24 := by
    rw [spread,Real.sqrt_div (by norm_num),Real.sqrt_one,
      show 48 = 24*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
  rw [Real.sqrt_mul (spread_pos h.large).le,he,mul_assoc (180:ℝ),mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg _),area]
  ring

end Rect
open Rect

theorem edge_mass {n X : ℕ} {F : Frame n} (h : Fine n X) (hv : Valid F X) :
    (∑ j ∈ F.active X, (((F.cell X j).points.filter (edge X)).card:ℝ)) ≤
      2 * area n * (X/(log X)^24) := by
  have hd : (↑(F.active X) : Set (Fin n → ℕ)).PairwiseDisjoint
      (fun j => (F.cell X j).points.filter (edge X)) :=
    fun _ ha _ hb h' => (cells_pairwise h.large F ha hb h').mono (filter_subset ..) (filter_subset ..)
  have he : ((F.cover X).filter (edge X)).card =
      ∑ j ∈ F.active X, ((F.cell X j).points.filter (edge X)).card := by
    rw [Frame.cover,filter_biUnion,card_biUnion hd]
  rw [← Nat.cast_sum,← he]
  have eu : (F.cover X).filter (edge X) =
      ((F.cover X).filter fun x => |sizeOfTuple x - X/2| ≤ 2*(spread X*X)) ∪
      ((F.cover X).filter fun x => |sizeOfTuple x - X| ≤ 2*(spread X*X)) := by
    ext x
    simp only [mem_union,mem_filter,edge,and_or_left]
  rw [eu]
  apply (Nat.cast_le (α:=ℝ) |>.mpr (card_union_le ..)).trans
  rw [Nat.cast_add,two_mul (area n),add_mul]
  exact add_le_add (edge_bound h hv _) (edge_bound h hv _)

end Disc35
end
