import Conjectures.Goldbach.PcSphericalMobiusParity.SphBound

open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β γ ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [Inhabited α]
  [DecidableEq β] [DecidableEq γ]

theorem fix_global {t : ι → Finset α} {k : ι → α → β} {S : Finset ι}
    {g : (ι → α) → ℝ} (hg : fix t k S g) {x y} (hx : x ∈ grid t) (hy : y ∈ grid t)
    (hk : ∀ i ∈ S, k i (y i) = k i (x i)) (ho : ∀ i ∉ S, y i = x i) : g y = g x := by
  suffices h : ∀ T ⊆ S, g (fun i => if i ∈ T then y i else x i) = g x by
    have he : (fun i => if i ∈ S then y i else x i) = y :=
      funext fun i => by split <;> [rfl; exact (ho i (by assumption)).symm]
    rw [← he,h S (Subset.refl _)]
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    intro ht
    let z := fun j => if j ∈ T then y j else x j
    have hz : z ∈ grid t := mem.mpr fun j => by
      unfold z; split
      · exact mem.mp hy j
      · exact mem.mp hx j
    have he : (fun j => if j ∈ insert i T then y j else x j) = update z i (y i) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [h,z]
    have hu := ht (mem_insert_self ..)
    rw [he,hg i hu z hz _ (upd hz (mem.mp hy i)) (upd_axis z (by
      simp only [z,ite_eq_right hi];exact hk i hu))]
    exact ih ((subset_insert ..).trans ht)

theorem improve {t : ι → Finset α} {k : ι → α → β} {c : ι → α → γ}
    {S T : Finset ι} {f g : (ι → α) → ℝ}
    (hf : fix t k S f) (hg : fix t c T g) :
    ∃ u, fix t c T u ∧ fix t k (S \ T) u ∧ tst (grid t) f g ≤ tst (grid t) f u := by
  suffices h : ∀ U ⊆ S \ T, ∃ u, fix t c T u ∧ fix t k U u ∧
      tst (grid t) f g ≤ tst (grid t) f u from h _ (Subset.refl _)
  intro U
  induction U using Finset.induction_on with
  | empty => exact fun _ => ⟨g,hg,fun i hi => (notMem_empty i hi).elim,le_rfl⟩
  | @insert i U hi ih =>
    intro hu
    obtain ⟨u,h1,h2,h3⟩ := ih ((subset_insert ..).trans hu)
    obtain ⟨hi',hi''⟩ := mem_sdiff.mp (hu (mem_insert_self ..))
    refine ⟨_,keep_fix h1 hi'' k,extend_fix h2 hi,h3.trans ?_⟩
    · rw [tst_eq,tst_eq]
      simp only [mul_comm (f _)]
      have ha := perp u (hf i hi')
      simp only [sub_mul,sum_sub_distrib] at ha
      rw [sub_eq_zero.mp ha]
      have hh := pyth (grid t) (axis k i) u
      have hn (v : (ι → α) → ℝ) : 0 ≤ en (grid t) v := sum_nonneg fun _ _ => sq_nonneg _
      linarith only [hh,hn (fun x => u x - pr (grid t) (axis k i) u x)]

end CheckDD
