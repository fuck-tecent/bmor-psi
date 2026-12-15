import Conjectures.Goldbach.PcSphericalMobiusParity.Joint

open Finset Function CarryGap
noncomputable section
namespace SpherePC

variable {α β : Type} [DecidableEq β]

theorem partition_sum (s : Finset α) (key : α → β) (f : α → ℝ) :
    ∑ v ∈ s.image key, ∑ x ∈ s.filter (fun x => key x = v), f x = ∑ x ∈ s, f x :=
  sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem _ hx) _

theorem partition_bound (s : Finset α) (key : α → β) (f : α → ℝ) (M : ℝ)
    (h : ∀ a ∈ s, ∑ x ∈ s.filter (fun x => key x = key a), f x ≤
      ((s.filter (fun x => key x = key a)).card:ℝ) * M) :
    ∑ x ∈ s, f x ≤ (s.card:ℝ) * M := by
  have he : (s.card:ℝ) * M = ∑ _x ∈ s, M := by rw [sum_const,nsmul_eq_mul]
  rw [he,← partition_sum s key f,← partition_sum s key (fun _ => M)]
  refine sum_le_sum ?_
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  rw [sum_const,nsmul_eq_mul]
  exact h a ha

theorem dual_bound (s : Finset α) (key : α → β) (f g : α → ℝ) (M : ℝ)
    (hs : s.Nonempty)
    (hg : ∀ x ∈ s, ∀ y ∈ s, key x = key y → g x = g y)
    (ht : (s.card:ℝ)⁻¹ * (∑ v ∈ s.image key,
      let t := s.filter fun x => key x = v
      (t.card:ℝ)⁻¹ * (∑ x ∈ t, f x)^2) ≤ M) :
    ∑ x ∈ s, (2 * f x * g x - g x ^ 2) ≤ (s.card:ℝ) * M := by
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)] at ht
  apply le_trans _ ht
  rw [← partition_sum s key]
  refine sum_le_sum ?_
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  let t := s.filter fun x => key x = key a
  have hp : 0 < (t.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩)
  calc
    _ = ∑ x ∈ t, (2 * f x * g a - g a ^ 2) := sum_congr rfl fun x hx => by
      rw [hg x (mem_filter.mp hx).1 a ha (mem_filter.mp hx).2]
    _ ≤ (t.card:ℝ)⁻¹ * (∑ x ∈ t, f x)^2 := by
      rw [sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,le_inv_mul_iff₀ hp]
      nlinarith only [sq_nonneg ((∑ x ∈ t, f x) - t.card * g a)]

namespace Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : Model ι}

theorem fixed_eq {U : Finset ι} {g} (hg : m.fixed U g) {z w : Pair ι}
    (hz : z ∈ grid m.states) (hw : w ∈ grid m.states)
    (hu : ∀ i ∈ U, w i ∈ (m.s i).chain (z i)) (ho : ∀ i ∉ U, w i = z i) :
    g w = g z := by
  suffices h : ∀ S ⊆ U, g (fun i => if i ∈ S then w i else z i) = g z by
    have he : (fun i => if i ∈ U then w i else z i) = w :=
      funext fun i => by split <;> [rfl; exact (ho i (by assumption)).symm]
    rw [← he,h U (Subset.refl _)]
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    intro hs
    let v := fun i => if i ∈ S then w i else z i
    have hv : v ∈ grid m.states := mem.mpr fun i => by
      unfold v; split
      · exact mem.mp hw i
      · exact mem.mp hz i
    have he : (fun i => if i ∈ insert j S then w i else z i) = update v j (w j) := by
      funext i
      by_cases h : i = j
      · subst i; simp
      · simp [h,v]
    have hju := hs (mem_insert_self ..)
    rw [he,hg j hju v hv (w j) (by simpa only [v,ite_eq_right hj] using hu j hju)]
    exact ih ((subset_insert ..).trans hs)

def restrict (V : Finset ι) (z : Pair ι) : Pair ι :=
  fun i => if i ∈ V then z i else (0,0)

def cut (t : ι → Finset Pt) (V : Finset ι) (z : Pair ι) (i : ι) :=
  if i ∈ V then {z i} else t i

theorem cut_eq {t : ι → Finset Pt} (V : Finset ι) {z} (hz : z ∈ grid t) :
    (grid t).filter (fun x => restrict V x = restrict V z) = grid (cut t V z) := by
  ext x
  rw [mem_filter,mem,mem]
  constructor
  · rintro ⟨h,e⟩ i
    by_cases hi : i ∈ V
    · simpa [cut,hi,restrict] using congrFun e i
    · simpa [cut,hi] using h i
  · intro h
    constructor
    · intro i
      by_cases hi : i ∈ V
      · rw [show x i = z i by simpa [cut,hi] using h i]; exact mem.mp hz i
      · simpa [cut,hi] using h i
    · funext i
      by_cases hi : i ∈ V
      · simpa [restrict,hi,cut] using h i
      · simp [restrict,hi]

end Model
end SpherePC
