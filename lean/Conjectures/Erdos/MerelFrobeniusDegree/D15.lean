import Conjectures.Erdos.MerelFrobeniusDegree.D13

-- Intersection.NormalizedSections
section

/-!
# A generated system from local equations of sections

Evaluation in a chosen frame at every point is additive. To obtain the
subspace of sections vanishing at the point, it suffices that the value of
a scalar multiple is divisible by the original value. All sections written
in a neighbourhood share the same change of frame at each point.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry

universe u v

variable {K : Type u} [Field K]

/-- Local data of a system of sections without base points. -/
structure FramedSystem (A : Over (Spec (.of K))) (α : Type v)
    [AddCommGroup α] [Module K α] where
  eval : ∀ x : A.left, α →+ A.left.presheaf.stalk x
  smul : ∀ (x : A.left) (c : K) (a : α), eval x a ∣ eval x (c • a)
  basepoint_free : ∀ x, ∃ a, IsUnit (eval x a)
  frame : ∀ x : A.left, ∃ U : A.left.Opens, x ∈ U ∧ ∃ f : α → Γ(A.left, U),
    ∀ y : A.left, ∀ h : y ∈ U, ∃ v : A.left.presheaf.stalk y, IsUnit v ∧
      ∀ a, A.left.presheaf.germ U y h (f a) = v * eval y a

namespace FramedSystem

variable {A B : Over (Spec (.of K))} {α : Type v} [AddCommGroup α] [Module K α]
    (F : FramedSystem A α)

/-- Pull back all the sections in their common frame. -/
noncomputable def comap (p : B ⟶ A) : FramedSystem B α where
  eval x := (p.left.stalkMap x).hom.toAddMonoidHom.comp (F.eval (p.left x))
  smul x c a := map_dvd (p.left.stalkMap x).hom (F.smul _ c a)
  basepoint_free x := by
    obtain ⟨a, ha⟩ := F.basepoint_free (p.left x)
    exact ⟨a, ha.map (p.left.stalkMap x).hom⟩
  frame x := by
    obtain ⟨U, hx, f, hf⟩ := F.frame (p.left x)
    refine ⟨p.left ⁻¹ᵁ U, hx, fun a => p.left.app U (f a), ?_⟩
    intro y hy
    obtain ⟨v, hv, h⟩ := hf (p.left y) hy
    refine ⟨(p.left.stalkMap y).hom v, hv.map _, fun a => ?_⟩
    rw [← p.left.germ_stalkMap_apply U y hy, h a]
    exact map_mul (p.left.stalkMap y).hom _ _

/-- The subspace of sections whose value lies in the maximal ideal. -/
noncomputable def bad (x : A.left) : Submodule K α where
  toAddSubmonoid := (IsLocalRing.maximalIdeal (A.left.presheaf.stalk x)).toAddSubmonoid.comap (F.eval x)
  smul_mem' c a ha :=
    (IsLocalRing.maximalIdeal (A.left.presheaf.stalk x)).mem_of_dvd (F.smul x c a) ha

theorem bad_ne_top (x : A.left) : F.bad x ≠ ⊤ := by
  obtain ⟨a, ha⟩ := F.basepoint_free x
  intro h
  have hmem : a ∈ F.bad x := by rw [h]; exact Submodule.mem_top
  change ¬ IsUnit (F.eval x a) at hmem
  exact hmem ha

variable [IsProper A.hom]

private theorem exists_ideal (a : α) :
    ∃ J : A.left.IdealSheafData, ∀ x, stalkIdeal J x = Ideal.span {F.eval x a} := by
  have := QuasiCompact.compactSpace_of_compactSpace A.hom
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : AlgebraicGeometry.IsNoetherian A.left := ⟨⟩
  refine exists_idealSheafData_of_stalks (fun x => Ideal.span {F.eval x a}) ?_
  intro x
  obtain ⟨U, hx, f, hf⟩ := F.frame x
  refine ⟨U, hx, f a, fun y hy => ?_⟩
  obtain ⟨v, hv, h⟩ := hf y hy
  change Ideal.span {F.eval y a} = Ideal.span {A.left.presheaf.germ U y hy (f a)}
  rw [h a, Ideal.span_singleton_mul_left_unit hv]

/-- The ideal of the zero scheme of a section. -/
noncomputable def ideal (a : α) : A.left.IdealSheafData := (F.exists_ideal a).choose

theorem stalkIdeal_ideal (a : α) (x : A.left) :
    stalkIdeal (F.ideal a) x = Ideal.span {F.eval x a} :=
  (F.exists_ideal a).choose_spec x

theorem principal (a : α) : PrincipalStalks (F.ideal a) :=
  fun x => ⟨_, F.stalkIdeal_ideal a x⟩

theorem ideal_comap [IsProper B.hom] (p : B ⟶ A) (a : α) :
    (F.comap p).ideal a = (F.ideal a).comap p.left := by
  apply stalkIdeal_ext
  intro x
  rw [stalkIdeal_ideal, stalkIdeal_comap, stalkIdeal_ideal, Ideal.map_span, Set.image_singleton]
  rfl

theorem mem_bad_iff (x : A.left) (a : α) : a ∈ F.bad x ↔ x ∈ (F.ideal a).support := by
  change ¬ IsUnit (F.eval x a) ↔ _
  have h := stalkIdeal_eq_top_iff_notMem_support (F.ideal a) x
  rw [F.stalkIdeal_ideal, Ideal.span_singleton_eq_top] at h
  exact (not_congr h).trans not_not

/-- Each pair of sections belongs to a pencil, including sections with full support. -/
noncomputable def pencil (a b : α) : Pencil (F.ideal a) (F.ideal b) where
  a x := F.eval x a
  b x := F.eval x b
  first := F.stalkIdeal_ideal a
  second := F.stalkIdeal_ideal b
  frame x := by
    obtain ⟨U, hx, f, hf⟩ := F.frame x
    refine ⟨U, hx, f a, f b, fun y hy => ?_⟩
    obtain ⟨v, hv, h⟩ := hf y hy
    exact ⟨v, hv, h a, h b⟩

variable [IrreducibleSpace A.left]

/-- The representative associated to a section with proper support. -/
noncomputable def movable (a : α) (ha : ((F.ideal a).support : Set A.left) ≠ Set.univ) :
    Movable A.left := ⟨F.ideal a, F.principal a, ha⟩

/-- The system with any chosen representative of proper support. -/
noncomputable def generated (a : α) (ha : ((F.ideal a).support : Set A.left) ≠ Set.univ) :
    GeneratedSystem (A := A) (F.movable a ha) α where
  ideals := F.ideal
  bad := F.bad
  proper := F.bad_ne_top
  vanishes := F.mem_bad_iff
  sections b := ⟨F.pencil a b⟩

end FramedSystem

end MerelFD.Intersection

end

-- Intersection.NormalizedSelection
section

/-!
# Choosing representatives after arbitrary pullback

Even a constant map can have image contained in a given hyperplane.
Choose the section separately for each map, while keeping the original
representative at the identity.
-/

namespace MerelFD.Intersection

open AlgebraicGeometry CategoryTheory

universe u v

variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [IsProper A.hom] [IrreducibleSpace A.left] {α : Type v}
    [AddCommGroup α] [Module K α] (L : FramedSystem A α)

omit [IrreducibleSpace A.left] in
theorem exists_avoiding_section (x : A.left) : ∃ a : α, x ∉ (L.ideal a).support := by
  obtain ⟨a, h⟩ := L.basepoint_free x
  exact ⟨a, fun hx => ((L.mem_bad_iff x a).mpr hx : ¬ IsUnit (L.eval x a)) h⟩

theorem choose_pullback_sections {S : Type*} (e : S) (f : S → (A ⟶ A))
    (he : f e = 𝟙 A) (a : α) (ha : ((L.ideal a).support : Set A.left) ≠ Set.univ) :
    ∃ (m : S → Movable A.left) (b : S → α), b e = a ∧ m e = L.movable a ha ∧
      (∀ s, (m s).val = (L.ideal (b s)).comap (f s).left) ∧
      (∀ s, Nonempty (Pencil (m s).val ((L.ideal a).comap (f s).left))) := by
  classical
  let x := Classical.choice (inferInstance : Nonempty A.left)
  have h (s : S) : ∃ c, (s = e → c = a) ∧
      (((L.ideal c).comap (f s).left).support : Set A.left) ≠ Set.univ := by
    by_cases hs : s = e
    · refine ⟨a, fun _ => rfl, ?_⟩
      rw [hs, he, Over.id_left, Scheme.IdealSheafData.comap_id]
      exact ha
    obtain ⟨c, hc⟩ := exists_avoiding_section L ((f s).left x)
    refine ⟨c, fun h => (hs h).elim, Set.nonempty_compl.mp ⟨x, ?_⟩⟩
    rw [Scheme.IdealSheafData.support_comap]
    exact hc
  choose b hb hgood using h
  let m (s : S) : Movable A.left :=
    ⟨(L.ideal (b s)).comap (f s).left, (L.principal (b s)).comap _, hgood s⟩
  refine ⟨m, b, hb e rfl, ?_, fun _ => rfl, fun s => ⟨(L.pencil (b s) a).comap (f s).left⟩⟩
  apply Subtype.ext
  change (L.ideal (b e)).comap (f e).left = L.ideal a
  rw [he, hb e rfl, Over.id_left, Scheme.IdealSheafData.comap_id]

end MerelFD.Intersection

end
