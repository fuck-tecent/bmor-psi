import Conjectures.Goldbach.PcSphericalMobiusParity.SphSlice

open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β γ ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [Inhabited α]
  [DecidableEq β] [DecidableEq γ]

def axis (k : ι → α → β) (i : ι) (x : ι → α) := (update x i default,k i (x i))
def fix (t : ι → Finset α) (k : ι → α → β) (S : Finset ι) (f : (ι → α) → ℝ) :=
  ∀ i ∈ S, stable (grid t) (axis k i) f

variable {t : ι → Finset α} {k : ι → α → β} {c : ι → α → γ}
  {S : Finset ι} {i j : ι} {f : (ι → α) → ℝ}

theorem axis_iff {x y : ι → α} :
    axis k i y = axis k i x ↔ (∀ j, j ≠ i → y j = x j) ∧ k i (y i) = k i (x i) := by
  rw [axis,axis,Prod.mk.injEq]
  refine and_congr_left fun _ => ⟨fun h j hj => by simpa [hj] using congrFun h j,fun h => ?_⟩
  ext j
  by_cases he : j = i <;> simp [he,h]

theorem upd_axis (x : ι → α) {a : α} (he : k i a = k i (x i)) :
    axis k i (update x i a) = axis k i x := by simp [axis,he]

theorem slice_pr (k : ι → α → β) (i : ι) (f : (ι → α) → ℝ) {x} (hx : x ∈ grid t) :
    pr (grid t) (axis k i) f x = pr (t i) (k i) (fun a => f (update x i a)) (x i) := by
  let U := fiber (grid t) (axis k i) x
  let T := fiber (t i) (k i) (x i)
  have h1 (y) (hy : y ∈ U) : y i ∈ T ∧ update x i (y i) = y := by
    obtain ⟨h,h'⟩ := mem_filter.mp hy
    obtain ⟨ho,he⟩ := axis_iff.mp h'
    refine ⟨mem_filter.mpr ⟨mem.mp h i,he⟩,?_⟩
    funext j; by_cases hj : j = i
    · subst j; simp
    · rw [update_of_ne hj,ho j hj]
  have h2 (a) (ha : a ∈ T) : update x i a ∈ U :=
    mem_filter.mpr ⟨upd hx (mem_filter.mp ha).1,upd_axis x (mem_filter.mp ha).2⟩
  have hu : U.card = T.card :=
    card_bij' (fun y _ => y i) (fun a _ => update x i a) (fun _ h => (h1 _ h).1) h2
      (fun _ h => (h1 _ h).2) (fun _ _ => update_self ..)
  change mean U f = mean T _
  rw [mean,mean,hu]
  exact congrArg (_ * ·) (sum_bij' (fun y _ => y i) (fun a _ => update x i a)
    (fun _ h => (h1 _ h).1) h2 (fun _ h => (h1 _ h).2) (fun _ _ => update_self ..)
    (fun y h => congrArg f (h1 y h).2.symm))

theorem stable_slice (hf : stable (grid t) (axis k i) f) {x} (hx : x ∈ grid t) :
    stable (t i) (k i) (fun a => f (update x i a)) := by
  intro a ha b hb he
  exact hf _ (upd hx ha) _ (upd hx hb) (by simp [axis,he])

theorem keep_axis (hf : stable (grid t) (axis k j) f) (hne : i ≠ j) (c : ι → α → γ) :
    stable (grid t) (axis k j) (pr (grid t) (axis c i) f) := by
  intro x hx y hy he
  obtain ⟨ho,he⟩ := axis_iff.mp he
  rw [slice_pr _ _ _ hy,slice_pr _ _ _ hx,ho i hne]
  unfold pr mean
  refine congrArg (_ * ·) (sum_congr rfl ?_)
  intro a h
  have ha := (mem_filter.mp h).1
  exact hf _ (upd hx ha) _ (upd hy ha) (axis_iff.mpr ⟨fun l hl => by
      by_cases e : l = i
      · subst l; simp
      · rw [update_of_ne e,update_of_ne e,ho l hl],by simpa [hne.symm] using he⟩)

theorem keep_fix (hf : fix t k S f) (hi : i ∉ S) (c : ι → α → γ) :
    fix t k S (pr (grid t) (axis c i) f) :=
  fun j hj => keep_axis (i := i) (hf j hj) (fun h => hi (h ▸ hj)) c

theorem sub_fix {g} (hf : fix t k S f) (hg : fix t k S g) :
    fix t k S (fun x => f x - g x) := by
  intro j hj x hx y hy he
  dsimp only
  rw [hf j hj x hx y hy he,hg j hj x hx y hy he]

theorem extend_fix (hf : fix t k S f) (hi : i ∉ S) :
    fix t k (insert i S) (pr (grid t) (axis k i) f) := by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact pr_st _ (axis k _) f
  · exact keep_fix hf hi k _ hj

end CheckDD
