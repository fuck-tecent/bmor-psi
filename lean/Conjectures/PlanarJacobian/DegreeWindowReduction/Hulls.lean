import Conjectures.PlanarJacobian.DegreeWindowReduction.Embedding

noncomputable section
namespace DegreeWindow
open LaurentAudit
variable {k : Type*} [Field k]

def pt (p : Index) : ℚ × ℚ := (p.1, p.2)

def hull (v : List Index) : Set (ℚ × ℚ) := convexHull ℚ (pt '' {e | e ∈ v})

def newton (P : Plane k) : Set (ℚ × ℚ) :=
  convexHull ℚ ((fun e : Exp => ((e 0 : ℚ), (e 1 : ℚ))) '' (P.support : Set _))

structure Chart (F : L k) (v : List Index) : Prop where
  bound : ∀ e ∈ F.coeff.support, pt e ∈ hull v
  vertex : ∀ e ∈ v, F.coeff e ≠ 0

def flipExp (e : Index) : Index := (4 * (e.2 : ℤ) - e.1, e.2)

def flipLinear : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun e := (4*e.2 - e.1, e.2)
  map_add' := by intro a b; ext <;> simp <;> ring
  map_smul' := by intro a b; ext <;> simp <;> ring

theorem flip_pt (e : Index) : pt (flipExp e) = flipLinear (pt e) := by
  simp [pt, flipExp, flipLinear]

theorem flip_twice (e : Index) : flipExp (flipExp e) = e := by
  simp [flipExp]

theorem flip_hull (v : List Index) :
    hull (v.map flipExp) = flipLinear '' hull v := by
  unfold hull
  rw [LinearMap.image_convexHull]
  congr 1
  ext p
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact ⟨pt a, ⟨a, ha, rfl⟩, (flip_pt a).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨flipExp a, List.mem_map.mpr ⟨a, ha, rfl⟩, flip_pt a⟩

theorem phi_at (F : L k) (e : Index) : (phi F).coeff (flipExp e) = F.coeff e :=
  phi_coeff F e.1 e.2

theorem Chart.transfer {F : L k} {v : List Index} (h : Chart F v) :
    Chart (phi F) (v.map flipExp) where
  bound := by
    intro e he
    have hne : F.coeff (flipExp e) ≠ 0 := by
      rw [← phi_at, flip_twice]
      exact Finsupp.mem_support_iff.mp he
    rw [flip_hull]
    exact ⟨pt (flipExp e), h.bound _ (Finsupp.mem_support_iff.mpr hne),
      (flip_pt _).symm.trans (congrArg pt (flip_twice e))⟩
  vertex := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    rw [phi_at]
    exact h.vertex a ha

theorem Chart.nonneg {F : L k} {v : List Index} (h : Chart F v)
    (hv : ∀ e ∈ v, 0 ≤ e.1) : ∀ e ∈ F.coeff.support, 0 ≤ e.1 := by
  have hs : hull v ⊆ {p : ℚ × ℚ | 0 ≤ p.1} := by
    apply convexHull_min _ (convex_halfSpace_ge (LinearMap.fst ℚ ℚ ℚ).isLinear 0)
    rintro _ ⟨e, he, rfl⟩
    change (0 : ℚ) ≤ (e.1 : ℚ)
    exact_mod_cast hv e he
  intro e he
  have hn : (0 : ℚ) ≤ (e.1 : ℚ) := hs (h.bound e he)
  exact_mod_cast hn

theorem Chart.exact_hull {P : Plane k} {v : List Index} (h : Chart (embed P) v) :
    newton P = hull v := by
  have point (u : Exp) : pt (includeExp u) = ((u 0 : ℚ), (u 1 : ℚ)) := by
    simp [pt, includeExp]
  have support : (embed P).coeff.support = P.support.image includeExp := by
    let f : Exp ↪ Index := ⟨includeExp, includeExp_inj⟩
    have hs := Finsupp.support_mapDomain_embedding f (AddMonoidAlgebra.coeff P)
    rw [Finset.map_eq_image] at hs
    exact hs
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℚ _)
    rintro _ ⟨u, hu, rfl⟩
    change ((u 0 : ℚ), (u 1 : ℚ)) ∈ hull v
    rw [← point u]
    exact h.bound _ (by rw [support]; exact Finset.mem_image_of_mem _ hu)
  · apply convexHull_min _ (convex_convexHull ℚ _)
    rintro _ ⟨e, he, rfl⟩
    have hem := Finsupp.mem_support_iff.mpr (h.vertex e he)
    rw [support] at hem
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hem
    exact subset_convexHull ℚ _ ⟨u, hu, (point u).symm⟩

theorem Chart.realize {F : L k} {v : List Index} (h : Chart F v)
    (hv : ∀ e ∈ v.map flipExp, 0 ≤ e.1) :
    ∃ P : Plane k, embed P = phi F ∧ newton P = hull (v.map flipExp) := by
  obtain ⟨P, hp⟩ := exists_plane (phi F) (h.transfer.nonneg hv)
  exact ⟨P, hp, Chart.exact_hull (hp.symm ▸ h.transfer : Chart (embed P) (v.map flipExp))⟩

end DegreeWindow
