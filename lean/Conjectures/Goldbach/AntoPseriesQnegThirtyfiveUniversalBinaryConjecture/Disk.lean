import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ClassNumber

/-! Translation bounds for the sharp ellipse. Each horizontal or vertical
integer line has at most one last lattice point in the positive direction. -/
open Finset
open scoped Classical
noncomputable section
namespace Disc35

def size (a : R) : ℤ := a.re^2 + a.re*a.im + 9*a.im^2
def side (M : ℕ) : Finset ℤ := Icc (-(2*((M.sqrt:ℤ)+1))) (2*((M.sqrt:ℤ)+1))
def disk (M : ℕ) : Finset R :=
  (((side M) ×ˢ (side M)).map coords.toEmbedding).filter (fun a => size a ≤ M)

variable {x y : R} {M : ℕ}

theorem side_of_sq {t : ℤ} (h : t^2 ≤ 4*(M:ℤ)) : t ∈ side M := by
  have hh : (M:ℤ) < ((M.sqrt:ℤ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' M
  rw [side,mem_Icc]
  constructor <;> by_contra! he <;> nlinarith

theorem coord_bounds (h : size x ≤ M) : x.re ∈ side M ∧ x.im ∈ side M := by
  unfold size at h
  constructor <;> apply side_of_sq <;>
    nlinarith [sq_nonneg (x.re+x.im),sq_nonneg (2*x.re+x.im),sq_nonneg x.re,sq_nonneg x.im]

theorem mem_disk : x ∈ disk M ↔ size x ≤ M := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_map.mpr ⟨(x.re,x.im),mem_product.mpr (coord_bounds h),rfl⟩

theorem disk_norm : x ∈ disk M ↔ (prin x).absNorm ≤ M := by
  rw [mem_disk, ← Nat.cast_le (α := ℤ), norm_prin]
  rfl

def edgeSet (M : ℕ) (u : R) := (disk M).filter fun x => x + u ∉ disk M

theorem edge_iff (u : R) : x ∈ edgeSet M u ↔ size x ≤ M ∧ (M:ℤ) < size (x + u) := by
  rw [edgeSet,mem_filter,mem_disk,mem_disk,not_le]

private theorem right_last (hx : x ∈ edgeSet M 1) (hy : y ∈ disk M)
    (he : x.im = y.im) : y.re ≤ x.re := by
  obtain ⟨ha,hb⟩ := (edge_iff _).mp hx
  have hc := mem_disk.mp hy
  simp only [size,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one,add_zero,he] at ha hb hc
  by_contra! h
  have h1 : 0 ≤ y.re-x.re-1 := by omega
  have h2 : 0 ≤ y.re+x.re+1+y.im := by linarith
  nlinarith [mul_nonneg h1 h2]

private theorem top_last (hx : x ∈ edgeSet M w) (hy : y ∈ disk M)
    (he : x.re = y.re) : y.im ≤ x.im := by
  obtain ⟨ha,hb⟩ := (edge_iff _).mp hx
  have hc := mem_disk.mp hy
  simp only [size,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,w,add_zero,he] at ha hb hc
  by_contra! h
  have h1 : 0 ≤ y.im-x.im-1 := by omega
  have h2 : 0 ≤ 9*(y.im+x.im+1)+y.re := by linarith
  nlinarith [mul_nonneg h1 h2]

theorem edge_card (M : ℕ) (u : R) (hu : u = 1 ∨ u = w) :
    (edgeSet M u).card ≤ (side M).card := by
  rcases hu with rfl|rfl
  · apply card_le_card_of_injOn (fun x : R => x.im)
    · exact fun _ h => (coord_bounds ((edge_iff _).mp h).1).2
    intro x hx y hy e
    exact QuadraticAlgebra.ext (le_antisymm (right_last hy (mem_filter.mp hx).1 e.symm)
      (right_last hx (mem_filter.mp hy).1 e)) e
  apply card_le_card_of_injOn (fun x : R => x.re)
  · exact fun _ h => (coord_bounds ((edge_iff _).mp h).1).1
  intro x hx y hy e
  exact QuadraticAlgebra.ext e (le_antisymm (top_last hy (mem_filter.mp hx).1 e.symm)
    (top_last hx (mem_filter.mp hy).1 e))

theorem one_shift (M : ℕ) (u : R) (hu : u = 1 ∨ u = w)
    (f : R → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ x ∈ disk M, f (x+u)) - ∑ x ∈ disk M, f x‖ ≤ 2*((side M).card:ℝ) := by
  let S := disk M
  let T := S.image (· + u)
  have inj : Function.Injective (fun x : R => x+u) := fun _ _ h => add_right_cancel h
  have hst : T.card = S.card := card_image_of_injective S inj
  have ht : T \ S ⊆ (edgeSet M u).image (· + u) := by
    intro x he
    obtain ⟨h,h'⟩ := mem_sdiff.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,h'⟩,rfl⟩
  have hc : (T \ S).card ≤ (side M).card :=
    (card_le_card ht).trans (card_image_le.trans (edge_card M u hu))
  have hb (A : Finset R) (h : A.card ≤ (side M).card) :
      ‖∑ x ∈ A, f x‖ ≤ ((side M).card:ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa using (sum_le_sum (s:=A) (fun x _ => hf x)).trans
      (show ∑ _x ∈ A, (1:ℝ) ≤ (side M).card by simpa using h)
  have he : (∑ x ∈ T \ S, f x) - ∑ x ∈ S \ T, f x =
      (∑ x ∈ disk M, f (x+u)) - ∑ x ∈ disk M, f x := by
    rw [← sdiff_inter_self_left T S, ← sdiff_inter_self_right S T,
      sum_sdiff_eq_sub (inter_subset_left ..), sum_sdiff_eq_sub (inter_subset_right ..),
      sub_sub_sub_cancel_right,show (∑ x ∈ T, f x) = ∑ x ∈ S, f (x+u) from sum_image inj.injOn]
  rw [← he, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb _ hc) (hb _ ((card_sdiff_comm hst).symm.le.trans hc)))

def travel (M : ℕ) (f : R → ℂ) (z : R) := ∑ x ∈ disk M, f (x+z)

theorem walk (M : ℕ) (u : R) (hu : u = 1 ∨ u = w) (f : R → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (z : R) (n : ℕ) :
    ‖travel M f (z+n • u) - travel M f z‖ ≤ n * (2*((side M).card:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*_)]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (travel M f (z+n • u)) _).trans
    refine add_le_add ?_ ih
    simpa only [travel,add_right_comm _ u,add_assoc] using
      one_shift M u hu (fun x => f (x + (z+n • u))) (fun x => hf _)

end Disc35
end
