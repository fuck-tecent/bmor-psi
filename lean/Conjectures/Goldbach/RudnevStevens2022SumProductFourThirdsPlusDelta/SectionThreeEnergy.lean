import Conjectures.Goldbach.SzemerediTrotter1983PointLineIncidences

/- Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Authors of upstream material: The PaperLib contributors.
Adapted from google-deepmind/formal-papers, commit 4573418837ba257bb7b870b5536c64527b803642,
PaperLib.Combinatorics.Additive.LowEnergy.CollinearEnergy,
PaperLib.Combinatorics.PlanarIncidence.RichLines and the affine incidence definitions in
PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter.
The coordinate incidence estimate uses the construction of the Goldbach SZT module.
The affine change of coordinates and final uniform estimate were added in this adaptation.
Released under the Apache License, Version 2.0, distributed in the repository LICENSE. Upstream license:
https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/LICENSE -/

noncomputable section
namespace AffineSubspace

open scoped RealInnerProductSpace unitInterval

/-! ### 1. Point–Line Incidence Counting API -/

section IncidenceAPI

variable {k V E : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V E]

/-- Number of incidences between a finite point set `P` and a finite family of affine subspaces
`L`, counting `{(p, ℓ) ∈ P ×ˢ L | p ∈ ℓ}`. -/
noncomputable def pointLineIncidences (P : Finset E) (L : Finset (AffineSubspace k E)) : ℕ := by
  classical exact ((P ×ˢ L).filter fun pl ↦ pl.1 ∈ pl.2).card

/-- Definitional expansion of `AffineSubspace.pointLineIncidences`. -/
theorem pointLineIncidences_def [DecidablePred fun pl : E × AffineSubspace k E ↦ pl.1 ∈ pl.2]
    (P : Finset E) (L : Finset (AffineSubspace k E)) :
    pointLineIncidences P L = ((P ×ˢ L).filter fun pl ↦ pl.1 ∈ pl.2).card := by
  unfold pointLineIncidences; congr 1; ext pl; simp

@[simp]
theorem pointLineIncidences_empty_left (L : Finset (AffineSubspace k E)) :
    pointLineIncidences (∅ : Finset E) L = 0 := by
  classical simp [pointLineIncidences_def]

@[simp]
theorem pointLineIncidences_empty_right (P : Finset E) :
    pointLineIncidences P (∅ : Finset (AffineSubspace k E)) = 0 := by
  classical simp [pointLineIncidences_def]

/-- Fiber-sum expansion of `pointLineIncidences` summing over affine subspaces `ℓ ∈ L`. -/
theorem pointLineIncidences_eq_sum_lines (P : Finset E) (L : Finset (AffineSubspace k E))
    [∀ ℓ : AffineSubspace k E, DecidablePred fun p : E ↦ p ∈ ℓ] :
    pointLineIncidences P L = ∑ ℓ ∈ L, (P.filter fun p ↦ p ∈ ℓ).card := by
  classical
  rw [pointLineIncidences_def, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Finset.card_filter]

/-- Fiber-sum expansion of `pointLineIncidences` summing over points `p ∈ P`. -/
theorem pointLineIncidences_eq_sum_points (P : Finset E) (L : Finset (AffineSubspace k E))
    [∀ p : E, DecidablePred fun ℓ : AffineSubspace k E ↦ p ∈ ℓ] :
    pointLineIncidences P L = ∑ p ∈ P, (L.filter fun ℓ ↦ p ∈ ℓ).card := by
  classical
  rw [pointLineIncidences_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_filter]

@[simp]
theorem pointLineIncidences_singleton_left (p : E) (L : Finset (AffineSubspace k E))
    [DecidablePred fun ℓ : AffineSubspace k E ↦ p ∈ ℓ] :
    pointLineIncidences {p} L = (L.filter fun ℓ ↦ p ∈ ℓ).card := by
  classical rw [pointLineIncidences_eq_sum_points, Finset.sum_singleton]; congr 1; ext ℓ; simp

@[simp]
theorem pointLineIncidences_singleton_right (P : Finset E) (ℓ : AffineSubspace k E)
    [DecidablePred fun p : E ↦ p ∈ ℓ] :
    pointLineIncidences P {ℓ} = (P.filter fun p ↦ p ∈ ℓ).card := by
  classical rw [pointLineIncidences_eq_sum_lines, Finset.sum_singleton]; congr 1; ext p; simp

/-- Monotonicity of `pointLineIncidences` in both arguments. -/
theorem pointLineIncidences_mono {P₁ P₂ : Finset E} {L₁ L₂ : Finset (AffineSubspace k E)}
    (hP : P₁ ⊆ P₂) (hL : L₁ ⊆ L₂) :
    pointLineIncidences P₁ L₁ ≤ pointLineIncidences P₂ L₂ := by
  classical
  rw [pointLineIncidences_def, pointLineIncidences_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP hL))

/-- Subadditivity of `pointLineIncidences` under finite unions of point sets. -/
theorem pointLineIncidences_union_left_le [DecidableEq E] (P₁ P₂ : Finset E)
    (L : Finset (AffineSubspace k E)) :
    pointLineIncidences (P₁ ∪ P₂) L ≤
      pointLineIncidences P₁ L + pointLineIncidences P₂ L := by
  classical
  rw [pointLineIncidences_eq_sum_lines, pointLineIncidences_eq_sum_lines,
    pointLineIncidences_eq_sum_lines, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ℓ _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Subadditivity of `pointLineIncidences` under finite unions of line families. -/
theorem pointLineIncidences_union_right_le [DecidableEq (AffineSubspace k E)] (P : Finset E)
    (L₁ L₂ : Finset (AffineSubspace k E)) :
    pointLineIncidences P (L₁ ∪ L₂) ≤
      pointLineIncidences P L₁ + pointLineIncidences P L₂ := by
  classical
  rw [pointLineIncidences_eq_sum_points, pointLineIncidences_eq_sum_points,
    pointLineIncidences_eq_sum_points, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Trivial product upper bound $I(P, L) \le |P| |L|$. -/
theorem pointLineIncidences_le_card_mul_card (P : Finset E) (L : Finset (AffineSubspace k E)) :
    pointLineIncidences P L ≤ P.card * L.card := by
  classical rw [pointLineIncidences_def, ← Finset.card_product]; exact Finset.card_filter_le _ _

end IncidenceAPI

/-! ### 2. Affine Line Uniqueness and Inner-Product Lines -/

section AffineLines

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

/-- Two affine lines (`finrank = 1`) sharing two distinct points coincide. -/
theorem eq_of_mem_of_finrank_direction_eq_one {ℓ₁ ℓ₂ : AffineSubspace K E}
    (h₁ : Module.finrank K ℓ₁.direction = 1) (h₂ : Module.finrank K ℓ₂.direction = 1)
    {p q : E} (hpq : p ≠ q) (hp₁ : p ∈ ℓ₁) (hq₁ : q ∈ ℓ₁)
    (hp₂ : p ∈ ℓ₂) (hq₂ : q ∈ ℓ₂) : ℓ₁ = ℓ₂ := by
  have hne : (q -ᵥ p : V) ≠ 0 := vsub_ne_zero.mpr hpq.symm
  have hspan_le : ∀ {ℓ : AffineSubspace K E}, p ∈ ℓ → q ∈ ℓ →
      Submodule.span K {(q -ᵥ p : V)} ≤ ℓ.direction := fun hp hq ↦
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_mem_direction hq hp))
  have hfin_span : Module.finrank K (Submodule.span K {(q -ᵥ p : V)}) = 1 :=
    finrank_span_singleton hne
  have hdir₁ : Submodule.span K {(q -ᵥ p : V)} = ℓ₁.direction := by
    have : FiniteDimensional K ℓ₁.direction := Module.finite_of_finrank_pos (by omega)
    exact Submodule.eq_of_le_of_finrank_eq (hspan_le hp₁ hq₁) (hfin_span.trans h₁.symm)
  have hdir₂ : Submodule.span K {(q -ᵥ p : V)} = ℓ₂.direction := by
    have : FiniteDimensional K ℓ₂.direction := Module.finite_of_finrank_pos (by omega)
    exact Submodule.eq_of_le_of_finrank_eq (hspan_le hp₂ hq₂) (hfin_span.trans h₂.symm)
  have hdir : ℓ₁.direction = ℓ₂.direction := hdir₁.symm.trans hdir₂
  have hle : ℓ₁ ≤ ℓ₂ := fun x hx ↦ by
    have hmem : x -ᵥ p ∈ ℓ₂.direction := hdir ▸ vsub_mem_direction hx hp₁
    simpa [vsub_vadd] using vadd_mem_of_mem_direction hmem hp₂
  exact eq_of_direction_eq_of_nonempty_of_le hdir ⟨p, hp₁⟩ hle

end AffineLines
private abbrev SectionThreePlane := EuclideanSpace ℝ (Fin 2)

private theorem represented_on_line (l : AffineSubspace ℝ SectionThreePlane)
    (hd : Module.finrank ℝ l.direction = 1) :
    ∃ p u : SectionThreePlane, u ≠ 0 ∧ ∀ x, x ∈ l ↔ ∃ t : ℝ, x = t • u + p := by
  obtain ⟨v,hv,hspan⟩ := (finrank_eq_one_iff' (K := ℝ) (V := l.direction)).mp hd
  have hb : l ≠ ⊥ := by
    rintro rfl
    rw [AffineSubspace.direction_bot, finrank_bot] at hd
    contradiction
  obtain ⟨p,hp⟩ := (AffineSubspace.nonempty_iff_ne_bot l).mpr hb
  refine ⟨p,v,fun e => hv (Subtype.ext e),?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨t,ht⟩ := hspan ⟨x-p, AffineSubspace.vsub_mem_direction hx hp⟩
    refine ⟨t,?_⟩
    have e : t • (v : SectionThreePlane) = x-p := congrArg Subtype.val ht
    rw [e, sub_add_cancel]
  · rintro ⟨t,rfl⟩
    exact l.vadd_mem_of_mem_direction (l.direction.smul_mem t v.2) hp

private def shear (k : ℝ) (p : SectionThreePlane) : ℝ × ℝ :=
  (p 0 + k * p 1, p 1)

private theorem shear_injective (k : ℝ) : Function.Injective (shear k) := by
  intro p q h
  have hx : p 0+k*p 1=q 0+k*q 1 := congrArg Prod.fst h
  have hy : p 1=q 1 := congrArg Prod.snd h
  ext i
  fin_cases i
  · change p 0=q 0
    rwa [hy,add_left_inj] at hx
  · exact hy

private def shearLine (k : ℝ) (p u : SectionThreePlane) : ℝ × ℝ :=
  let m := u 1 / (u 0 + k * u 1)
  (m, p 1 - m * (p 0 + k * p 1))

private theorem shearLine_iff (p u x : SectionThreePlane) (k : ℝ)
    (h : u 0+k*u 1 ≠ 0) :
    (∃ t : ℝ, x=t • u+p) ↔ (shear k x).2 =
      (shearLine k p u).1*(shear k x).1+(shearLine k p u).2 := by
  let t := ((x 0+k*x 1)-(p 0+k*p 1))/(u 0+k*u 1)
  change _ ↔ x 1 = u 1 / (u 0+k*u 1)*(x 0+k*x 1)+
    (p 1-u 1/(u 0+k*u 1)*(p 0+k*p 1))
  constructor
  · rintro ⟨z,rfl⟩
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    have e := div_mul_cancel₀ (u 1) h
    linear_combination -z * e
  · intro he
    have h1 : x 1 = t*u 1+p 1 := by
      dsimp [t]
      linear_combination (norm := (field_simp [h]; ring)) he
    have heq := div_mul_cancel₀ ((x 0+k*x 1)-(p 0+k*p 1)) h
    change t*(u 0+k*u 1) = _ at heq
    have h0 : x 0=t*u 0+p 0 := by linear_combination -k * h1 - heq
    refine ⟨t,?_⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

private theorem coordinate_incidence (P L : Finset (ℝ × ℝ)) :
    (((P.product L).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card : ℝ) ≤
        4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
          4 * (P.card : ℝ) + (L.card : ℝ) := by
  classical
  let E := STIncidences.edges P L
  let X := SZT.pointCrossings E
  have hE : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ e.1.1 < e.2.1 :=
    fun _ he => STIncidences.edge_geometry he
  have hV : ∀ e ∈ E, ∀ v ∈ P, v ∉ openSegment ℝ e.1 e.2 :=
    fun _ he _ hv => STIncidences.edge_no_vertex he hv
  have hi := STIncidences.incidence_le (P := P) (L := L)
  have hX : 2 * X.card ≤ L.card ^ 2 := by
    obtain ⟨Y, hY, hmem⟩ := SZT.exists_ordered_crossings E
    rw [← hY]
    exact STIncidences.crossing_card_le hmem
  let v : ℝ := P.card
  let a : ℝ := L.card
  let e : ℝ := E.card
  let m : ℝ := v ^ (2/3:ℝ)*a ^ (2/3:ℝ)
  have hm : 0 ≤ m := by dsimp [m,a,v]; positivity
  have hvr : 0 ≤ v := Nat.cast_nonneg _
  have hlr : 0 ≤ a := Nat.cast_nonneg _
  have hic : (((P.product L).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card : ℝ) ≤ e+a := by dsimp [a,e,E]; exact_mod_cast hi
  have hfinal : e ≤ 4*m+4*v := by
    by_cases hd : 4*P.card ≤ E.card
    · have h := STCrossing.cube_le P E X
          (fun e he => ⟨(hE e he).1, (hE e he).2.1,
            fun h => (hE e he).2.2.ne (congrArg Prod.fst h)⟩)
          (SZT.point_crossing_support P E hE hV)
          (SZT.point_induced_bound P E hV (fun e he => (hE e he).2.2)) hd
      have h' : e^3 ≤ 64*v^2*(X.card : ℝ) := by dsimp [e,v]; exact_mod_cast h
      have hx : (X.card : ℝ) ≤ a^2 := by dsimp [a]; exact_mod_cast (show X.card ≤ L.card^2 by omega)
      have hr (y : ℝ) (hy : 0 ≤ y) : (y ^ (2/3:ℝ))^3 = y^2 := by
        rw [← Real.rpow_mul_natCast hy]; norm_num
      have hcub : e^3 ≤ (4*m)^3 := by
        calc
          _ ≤ 64*v^2*a^2 := h'.trans (mul_le_mul_of_nonneg_left hx (by positivity))
          _ = _ := by dsimp [m]; rw [mul_pow,mul_pow,hr _ hvr,hr _ hlr]; ring
      have hm' := (Odd.pow_le_pow (by decide : Odd 3)).mp hcub
      linarith
    · have h' : e ≤ 4*v := by dsimp [e,v]; exact_mod_cast le_of_lt (lt_of_not_ge hd)
      linarith
  calc
    _ ≤ e+a := hic
    _ ≤ _ := by dsimp [m,v,a] at hfinal; linarith

theorem pointLineIncidences_le_szemerediTrotter
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hL : ∀ l ∈ L, Module.finrank ℝ l.direction = 1) :
    (pointLineIncidences P L : ℝ) ≤
      4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * (P.card : ℝ) + (L.card : ℝ) := by
  classical
  let p (l : AffineSubspace ℝ SectionThreePlane) :=
    Classical.epsilon (fun z : SectionThreePlane => ∃ u : SectionThreePlane, u ≠ 0 ∧
      ∀ x, x ∈ l ↔ ∃ t : ℝ, x=t • u+z)
  let u (l : AffineSubspace ℝ SectionThreePlane) :=
    Classical.epsilon (fun w : SectionThreePlane => w ≠ 0 ∧
      ∀ x, x ∈ l ↔ ∃ t : ℝ, x=t • w+p l)
  have hu (l) (hl : l ∈ L) : u l ≠ 0 ∧ ∀ x, x ∈ l ↔ ∃ t : ℝ, x=t • u l+p l :=
    Classical.epsilon_spec (Classical.epsilon_spec (represented_on_line l (hL l hl)))
  obtain ⟨k,hk⟩ := (L.image (fun l => -(u l 0)/(u l 1))).exists_notMem
  let line (l) := shearLine k (p l) (u l)
  have hline (l) (hl : l ∈ L) (x : SectionThreePlane) : x ∈ l ↔
        (shear k x).2 = (line l).1*(shear k x).1 + (line l).2 := by
    apply (hu l hl).2 x |>.trans
    apply shearLine_iff
    intro he
    by_cases hzero : u l 1=0
    · have h0 : u l 0=0 := by simpa [hzero] using he
      apply (hu l hl).1
      ext i
      fin_cases i
      · exact h0
      · exact hzero
    · apply hk
      apply Finset.mem_image.mpr
      refine ⟨l,hl,?_⟩
      apply (div_eq_iff hzero).mpr
      linarith
  have hlinj : Set.InjOn line (L : Set _) := by
    intro l hl l' hl' he
    ext x
    rw [hline l hl x,hline l' hl' x,he]
  have hcard : pointLineIncidences P L ≤
      (((P.image (shear k)).product (L.image line)).filter
        (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card := by
    rw [pointLineIncidences_def]
    apply Finset.card_le_card_of_injOn (fun z => (shear k z.1,line z.2))
    · intro z hz
      obtain ⟨hz',hm⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hl⟩ := Finset.mem_product.mp hz'
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hl⟩,(hline z.2 hl z.1).mp hm⟩
    · intro z hz z' hz' he
      apply Prod.ext ((shear_injective k) (congrArg Prod.fst he))
      exact hlinj (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
        (Finset.mem_product.mp (Finset.mem_filter.mp hz').1).2 (congrArg Prod.snd he)
  have h := coordinate_incidence (P.image (shear k)) (L.image line)
  rw [Finset.card_image_of_injective _ (shear_injective k), Finset.card_image_of_injOn hlinj] at h
  exact le_trans (by exact_mod_cast hcard) h

end AffineSubspace
namespace AffineSubspace

open scoped RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Spanned Pair Lines, Point Pencils, and $t$-Rich Lines -/

section SpannedAndRichLines

private lemma finrank_direction_line_of_ne {p q : E2} (hpq : p ≠ q) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (vsub_ne_zero.mpr hpq)

/-- Distinct affine lines spanned by pairs of distinct points of `S ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPairLines (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical exact S.offDiag.image fun pq ↦ line[ℝ, pq.1, pq.2]

/-- Set-level definitional expansion of `AffineSubspace.planarPairLines`. -/
theorem planarPairLines_def (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (planarPairLines S : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) =
      (fun pq ↦ line[ℝ, pq.1, pq.2]) ''
        (S.offDiag : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) := by
  classical unfold planarPairLines; exact Finset.coe_image

@[simp]
theorem mem_planarPairLines_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ planarPairLines S ↔ ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = ℓ := by
  rw [← Finset.mem_coe, planarPairLines_def, Set.mem_image]
  exact ⟨fun ⟨⟨p, q⟩, hpq, h⟩ ↦
      let ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq; ⟨p, hp, q, hq, hne, h⟩,
    fun ⟨p, hp, q, hq, hne, h⟩ ↦ ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩, h⟩⟩

@[simp]
theorem planarPairLines_empty :
    planarPairLines (∅ : Finset (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  ext ℓ; simp

@[simp]
theorem planarPairLines_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    planarPairLines ({p} : Finset (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  ext ℓ; simp

/-- Every affine subspace in `planarPairLines S` has one-dimensional direction. -/
theorem finrank_direction_of_mem_planarPairLines {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ∈ planarPairLines S) :
    Module.finrank ℝ ℓ.direction = 1 := by
  obtain ⟨p, _, q, _, hpq, rfl⟩ := mem_planarPairLines_iff.mp hℓ
  exact finrank_direction_line_of_ne hpq

/-- Every line in `planarPairLines S` has at least two incidences with `S`. -/
theorem two_le_pointLineIncidences_of_mem_planarPairLines
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ∈ planarPairLines S) :
    2 ≤ pointLineIncidences S {ℓ} := by
  classical
  rw [pointLineIncidences_singleton_right]
  obtain ⟨p, hp, q, hq, hpq, hℓ_eq⟩ := mem_planarPairLines_iff.mp hℓ
  have hsub : ({p, q} : Finset E2) ⊆ S.filter (· ∈ ℓ) := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxq
    · exact Finset.mem_filter.mpr ⟨hp, hℓ_eq ▸ left_mem_affineSpan_pair ℝ x q⟩
    · rw [Finset.mem_singleton.mp hxq]
      exact Finset.mem_filter.mpr ⟨hq, hℓ_eq ▸ right_mem_affineSpan_pair ℝ p q⟩
  exact (Finset.card_pair hpq).symm.le.trans (Finset.card_le_card hsub)
/-- The finite set of $t$-rich spanned lines of `S ⊆ EuclideanSpace ℝ (Fin 2)`, consisting of
all `ℓ ∈ planarPairLines S` with `t ≤ pointLineIncidences S {ℓ}`. -/
noncomputable def planarRichPairLines (S : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℕ) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  (planarPairLines S).filter fun ℓ ↦ t ≤ pointLineIncidences S {ℓ}

/-- Definitional expansion of `AffineSubspace.planarRichPairLines`. -/
theorem planarRichPairLines_def (S : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℕ) :
    planarRichPairLines S t =
      (planarPairLines S).filter fun ℓ ↦ t ≤ pointLineIncidences S {ℓ} := by rfl

@[simp]
theorem mem_planarRichPairLines_iff {S : Finset (EuclideanSpace ℝ (Fin 2))} {t : ℕ}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ planarRichPairLines S t ↔
      ℓ ∈ planarPairLines S ∧ t ≤ pointLineIncidences S {ℓ} := by
  rw [planarRichPairLines_def]; exact Finset.mem_filter

@[simp]
theorem planarRichPairLines_empty (t : ℕ) :
    planarRichPairLines (∅ : Finset (EuclideanSpace ℝ (Fin 2))) t = ∅ := by
  ext ℓ; simp

@[simp]
theorem planarRichPairLines_singleton (p : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    planarRichPairLines ({p} : Finset (EuclideanSpace ℝ (Fin 2))) t = ∅ := by
  ext ℓ; simp

/-- Every line in `planarRichPairLines S t` has one-dimensional direction. -/
theorem finrank_direction_of_mem_planarRichPairLines {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {t : ℕ} {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : ℓ ∈ planarRichPairLines S t) :
    Module.finrank ℝ ℓ.direction = 1 :=
  finrank_direction_of_mem_planarPairLines (mem_planarRichPairLines_iff.mp hℓ).1

/-- Antitonicity of `planarRichPairLines S t` in the richness threshold `t`. -/
theorem planarRichPairLines_antitone (S : Finset (EuclideanSpace ℝ (Fin 2))) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : planarRichPairLines S t₂ ⊆ planarRichPairLines S t₁ := fun _ hℓ ↦ by
  rw [mem_planarRichPairLines_iff] at hℓ ⊢; exact ⟨hℓ.1, ht.trans hℓ.2⟩

/-- For `2 ≤ t`, an affine subspace `ℓ` belongs to `planarRichPairLines S t` if and only if `ℓ`
has one-dimensional direction and `t ≤ pointLineIncidences S {ℓ}`. -/
theorem mem_planarRichPairLines_iff_pointLineIncidences_of_two_le
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {t : ℕ} (ht : 2 ≤ t)
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ planarRichPairLines S t ↔
      Module.finrank ℝ ℓ.direction = 1 ∧ t ≤ pointLineIncidences S {ℓ} := by
  classical
  rw [mem_planarRichPairLines_iff]
  refine ⟨fun ⟨hsp, hinc⟩ ↦ ⟨finrank_direction_of_mem_planarPairLines hsp, hinc⟩,
    fun ⟨hfin, hinc⟩ ↦ ⟨?_, hinc⟩⟩
  rw [pointLineIncidences_singleton_right] at hinc
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (· ∈ ℓ)).card)
  obtain ⟨hpS, hpℓ⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS, hqℓ⟩ := Finset.mem_filter.mp hq
  exact mem_planarPairLines_iff.mpr ⟨p, hpS, q, hqS, hpq, eq_of_mem_of_finrank_direction_eq_one
    (finrank_direction_line_of_ne hpq) hfin hpq (left_mem_affineSpan_pair ℝ p q)
    (right_mem_affineSpan_pair ℝ p q) hpℓ hqℓ⟩

end SpannedAndRichLines

/-! ### 2. Szemerédi–Trotter Upper Bound on $t$-Rich Lines -/

section RichLinesBound

/-- **Szemerédi–Trotter $t$-rich lines bound**: for any finite set of points
`S ⊆ EuclideanSpace ℝ (Fin 2)` and any integer threshold `2 ≤ t`,
$$|\mathcal{L}_{\ge t}(S)| \le \frac{4096\, |S|^2}{t^3} + \frac{16\, |S|}{t}.$$ -/
theorem card_planarRichPairLines_le (S : Finset (EuclideanSpace ℝ (Fin 2))) {t : ℕ}
    (ht : 2 ≤ t) :
    ((planarRichPairLines S t).card : ℝ) ≤
      4096 * (S.card : ℝ) ^ 2 / (t : ℝ) ^ 3 + 16 * (S.card : ℝ) / (t : ℝ) := by
  classical
  set L := planarRichPairLines S t
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  by_cases hL0 : L.card = 0
  · rw [hL0, Nat.cast_zero]; positivity
  · have hL_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
    have hst := pointLineIncidences_le_szemerediTrotter S L
      fun _ hℓ ↦ finrank_direction_of_mem_planarRichPairLines hℓ
    have hlow_nat : L.card * t ≤ pointLineIncidences S L := by
      rw [pointLineIncidences_eq_sum_lines, ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum L _ t fun ℓ hℓ ↦
        pointLineIncidences_singleton_right S ℓ ▸ (mem_planarRichPairLines_iff.mp hℓ).2
    have hlow : (t : ℝ) * (L.card : ℝ) ≤ (pointLineIncidences S L : ℝ) := by
      rw [mul_comm]; exact_mod_cast hlow_nat
    have hmain : (t : ℝ) * (L.card : ℝ) ≤
        8 * (S.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) + 8 * (S.card : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : (t : ℝ) / 2 ≤ (t : ℝ) - 1) hL_pos.le]
    by_cases hcase : (S.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) ≤ (S.card : ℝ)
    · linarith [(le_div_iff₀ ht_pos).mpr (by linarith : (L.card : ℝ) * t ≤ 16 * S.card),
        show 0 ≤ 4096 * (S.card : ℝ) ^ 2 / (t : ℝ) ^ 3 by positivity]
    · push Not at hcase
      have hcube : ((t : ℝ) * (L.card : ℝ)) ^ 3 ≤
          (16 * (S.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have hS_pow : ((S.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (S.card : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have hL_pow : ((L.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (L.card : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have hcube_simp : ((t : ℝ) ^ 3 * (L.card : ℝ)) * (L.card : ℝ) ^ 2 ≤
          (4096 * (S.card : ℝ) ^ 2) * (L.card : ℝ) ^ 2 := by
        linarith [hcube, show ((t : ℝ) * (L.card : ℝ)) ^ 3 =
            ((t : ℝ) ^ 3 * (L.card : ℝ)) * (L.card : ℝ) ^ 2 by ring,
          show (16 * (S.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
            (4096 * (S.card : ℝ) ^ 2) * (L.card : ℝ) ^ 2 by
            rw [mul_pow, mul_pow, hS_pow, hL_pow]; ring]
      have hcancel := le_of_mul_le_mul_right hcube_simp (sq_pos_of_pos hL_pos)
      linarith [(le_div_iff₀ (pow_pos ht_pos 3)).mpr
        (by linarith : (L.card : ℝ) * (t : ℝ) ^ 3 ≤ 4096 * (S.card : ℝ) ^ 2),
        show 0 ≤ 16 * (S.card : ℝ) / (t : ℝ) by positivity]

end RichLinesBound
/-- Totalized-division guard for planar slopes: for `p 0 ≠ q₁ 0` and `p 0 ≠ q₂ 0`, the lines
`line[ℝ, p, q₁]` and `line[ℝ, p, q₂]` coincide iff their guarded slopes agree. -/
theorem planarLine_eq_iff_slope_eq {p q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hq₁ : p 0 ≠ q₁ 0) (hq₂ : p 0 ≠ q₂ 0) :
    line[ℝ, p, q₁] = line[ℝ, p, q₂] ↔
      (p 1 - q₁ 1) / (p 0 - q₁ 0) = (p 1 - q₂ 1) / (p 0 - q₂ 0) := by
  have hpq₁ : p ≠ q₁ := fun h ↦ hq₁ (congrArg (· 0) h)
  have hpq₂ : p ≠ q₂ := fun h ↦ hq₂ (congrArg (· 0) h)
  have hd₁ : p 0 - q₁ 0 ≠ 0 := sub_ne_zero.mpr hq₁
  have hd₂ : p 0 - q₂ 0 ≠ 0 := sub_ne_zero.mpr hq₂
  refine ⟨fun heq ↦ ?_, fun hslope ↦ ?_⟩
  · have hvsub : q₂ -ᵥ p ∈ vectorSpan ℝ ({p, q₁} : Set E2) := by
      rw [← direction_affineSpan]
      exact vsub_mem_direction (heq ▸ right_mem_affineSpan_pair ℝ p q₂)
        (left_mem_affineSpan_pair ℝ p q₁)
    rw [vectorSpan_pair, Submodule.mem_span_singleton] at hvsub
    obtain ⟨t, ht⟩ := hvsub
    have ht0 : t * (p 0 - q₁ 0) = q₂ 0 - p 0 := congrArg (· 0) ht
    have ht1 : t * (p 1 - q₁ 1) = q₂ 1 - p 1 := congrArg (· 1) ht
    have ht_ne : t ≠ 0 := fun h0 ↦
      hq₂ (sub_eq_zero.mp (by rw [h0, zero_mul] at ht0; exact ht0.symm)).symm
    rw [show p 1 - q₂ 1 = (-t) * (p 1 - q₁ 1) by linarith,
      show p 0 - q₂ 0 = (-t) * (p 0 - q₁ 0) by linarith,
      mul_div_mul_left _ _ (neg_ne_zero.mpr ht_ne)]
  · set t : ℝ := (p 0 - q₂ 0) / (p 0 - q₁ 0)
    have hvec : q₂ = t • (q₁ -ᵥ p) +ᵥ p := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t]
        linarith [div_mul_cancel₀ (p 0 - q₂ 0) hd₁]
      · simp only [Fin.mk_one, Fin.isValue, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t]
        have hcross : (p 0 - q₂ 0) * (q₁ 1 - p 1) = (q₂ 1 - p 1) * (p 0 - q₁ 0) := by
          linarith [(div_eq_div_iff hd₁ hd₂).mp hslope]
        linarith [show (p 0 - q₂ 0) / (p 0 - q₁ 0) * (q₁ 1 - p 1) = q₂ 1 - p 1 by
          rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ _ hd₁]]
    have hq₂_mem : q₂ ∈ line[ℝ, p, q₁] := hvec ▸ AffineSubspace.smul_vsub_vadd_mem _ t
      (right_mem_affineSpan_pair ℝ p q₁) (left_mem_affineSpan_pair ℝ p q₁)
      (left_mem_affineSpan_pair ℝ p q₁)
    exact eq_of_mem_of_finrank_direction_eq_one (finrank_direction_line_of_ne hpq₁)
      (finrank_direction_line_of_ne hpq₂) hpq₂ (left_mem_affineSpan_pair ℝ p q₁) hq₂_mem
      (left_mem_affineSpan_pair ℝ p q₂) (right_mem_affineSpan_pair ℝ p q₂)

end AffineSubspace
open Finset
open scoped Pointwise Combinatorics.Additive

namespace PaperLib.Finset

/-! ### 1. Fiber Convolution Cauchy–Schwarz Inequality -/

section FiberCauchySchwarz

private theorem mul_deg_le_sum_fiber_prod {α ι : Type*} [Mul α] [DecidableEq α]
    (Q : Finset α) (R : Finset ι) (X : ι → Finset α) (x : α) :
    ∑ p ∈ (Q ×ˢ Q).filter (fun p ↦ p.1 * p.2 = x),
        #(R.filter fun y ↦ p.1 ∈ X y) * #(R.filter fun y ↦ p.2 ∈ X y) ≤
      ∑ z ∈ R ×ˢ R, #((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) := by
  classical
  let F := (Q ×ˢ Q).filter fun p ↦ p.1 * p.2 = x
  have hprod : ∀ p : α × α,
      #(R.filter fun y ↦ p.1 ∈ X y) * #(R.filter fun y ↦ p.2 ∈ X y) =
        ∑ z ∈ R ×ˢ R, if p.1 ∈ X z.1 ∧ p.2 ∈ X z.2 then 1 else 0 := fun p ↦ by
    rw [← card_product, ← sum_filter, ← card_eq_sum_ones]
    congr 1
    ext ⟨y₁, y₂⟩
    simp only [mem_product, mem_filter]
    tauto
  change ∑ p ∈ F, _ ≤ _
  simp_rw [hprod]
  rw [sum_comm]
  refine sum_le_sum fun z _ ↦ ?_
  rw [← sum_filter, ← card_eq_sum_ones]
  refine card_le_card fun p hp ↦ ?_
  simp only [F, mem_filter, mem_product] at hp ⊢
  exact ⟨⟨hp.2.1, hp.2.2⟩, hp.1.2⟩

/-- **Fiberwise Cauchy–Schwarz inequality for multiplicative energy**: in any magma `α`, if every
element `q ∈ Q` lies in at least `σ ≥ 0` fibers `X y` for `y ∈ R`, then
`σ ^ 4 * (Eₘ[Q] : ℝ) ≤ (#R : ℝ) ^ 2 * ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ)`. -/
theorem pow_four_mul_mulEnergy_le_card_sq_mul_sum {α ι : Type*} [Mul α] [DecidableEq α]
    (Q : Finset α) (R : Finset ι) (X : ι → Finset α) {σ : ℝ} (hσ : 0 ≤ σ)
    (hdeg : ∀ q ∈ Q, σ ≤ (#(R.filter fun y ↦ q ∈ X y) : ℝ)) :
    σ ^ 4 * (Eₘ[Q] : ℝ) ≤
      (#R : ℝ) ^ 2 * ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) := by
  classical
  have hpointwise : ∀ x ∈ Q * Q,
      σ ^ 4 * (#((Q ×ˢ Q).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 ≤
        (#(R ×ˢ R) : ℝ) *
          ∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 := by
    intro x _
    set F_Q := (Q ×ˢ Q).filter fun p ↦ p.1 * p.2 = x
    have hlo : σ ^ 2 * (#F_Q : ℝ) ≤
        ∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) := by
      calc σ ^ 2 * (#F_Q : ℝ)
          = ∑ _p ∈ F_Q, σ * σ := by
              rw [sum_const, nsmul_eq_mul]
              ring
        _ ≤ ∑ p ∈ F_Q,
              (#(R.filter fun y ↦ p.1 ∈ X y) : ℝ) *
                (#(R.filter fun y ↦ p.2 ∈ X y) : ℝ) := by
            refine sum_le_sum fun p hp ↦ ?_
            have hpQ := mem_product.mp (mem_filter.mp hp).1
            exact mul_le_mul (hdeg p.1 hpQ.1) (hdeg p.2 hpQ.2) hσ (Nat.cast_nonneg _)
        _ ≤ ∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) := by
            exact_mod_cast mul_deg_le_sum_fiber_prod Q R X x
    have hsq : (σ ^ 2 * (#F_Q : ℝ)) ^ 2 ≤
        (∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlo 2
    have hcs := sum_mul_sq_le_sq_mul_sq (R ×ˢ R) (fun _ ↦ (1 : ℝ))
      (fun z ↦ (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
    calc σ ^ 4 * (#F_Q : ℝ) ^ 2
        = (σ ^ 2 * (#F_Q : ℝ)) ^ 2 := by ring
      _ ≤ (#(R ×ˢ R) : ℝ) *
            ∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 :=
          hsq.trans hcs
  have hfiber_le : ∀ z : ι × ι,
      ∑ x ∈ Q * Q, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 ≤
        (Eₘ[X z.1, X z.2] : ℝ) := fun z ↦ by
    let g : α → ℝ := fun x ↦ (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2
    have hzero : ∑ x ∈ (Q * Q).filter (fun x ↦ x ∉ X z.1 * X z.2), g x = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      rw [mem_filter] at hx
      have hemp : (X z.1 ×ˢ X z.2).filter (fun p ↦ p.1 * p.2 = x) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        rw [mem_filter, mem_product] at hp
        exact hx.2 (hp.2 ▸ mul_mem_mul hp.1.1 hp.1.2)
      simp [g, hemp]
    have hsplit := sum_filter_add_sum_filter_not (Q * Q) (fun x ↦ x ∈ X z.1 * X z.2) g
    have hsub : ∑ x ∈ Q * Q, g x = ∑ x ∈ (Q * Q).filter (fun x ↦ x ∈ X z.1 * X z.2), g x := by
      linarith
    change ∑ x ∈ Q * Q, g x ≤ (Eₘ[X z.1, X z.2] : ℝ)
    rw [hsub]
    calc ∑ x ∈ (Q * Q).filter (fun x ↦ x ∈ X z.1 * X z.2), g x
        ≤ ∑ x ∈ X z.1 * X z.2, g x := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
          intro x hx
          exact (mem_filter.mp hx).2
      _ = (Eₘ[X z.1, X z.2] : ℝ) := by
          dsimp only [g]
          exact_mod_cast (mulEnergy_eq_sum_sq' (X z.1) (X z.2)).symm
  have hQ_eq : (Eₘ[Q] : ℝ) =
      ∑ x ∈ Q * Q, (#((Q ×ˢ Q).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 := by
    exact_mod_cast mulEnergy_eq_sum_sq' Q Q
  calc σ ^ 4 * (Eₘ[Q] : ℝ)
      = ∑ x ∈ Q * Q, σ ^ 4 * (#((Q ×ˢ Q).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 := by
          rw [hQ_eq, mul_sum]
    _ ≤ ∑ x ∈ Q * Q, (#(R ×ˢ R) : ℝ) *
          ∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 :=
        sum_le_sum hpointwise
    _ = (#(R ×ˢ R) : ℝ) *
          ∑ z ∈ R ×ˢ R, ∑ x ∈ Q * Q,
            (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ ≤ (#(R ×ˢ R) : ℝ) * ∑ z ∈ R ×ˢ R, (Eₘ[X z.1, X z.2] : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ hfiber_le z) (Nat.cast_nonneg _)
    _ = (#R : ℝ) ^ 2 * ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) := by
        rw [card_product, Nat.cast_mul, sq, sum_product]

end FiberCauchySchwarz

/-! ### 2. Planar Collinear-Triples Geometry and Szemerédi–Trotter Bucketing -/

section PlanarCollinearTriples

private noncomputable def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 y

private theorem planarPt_coords_and_inj (x₁ y₁ x₂ y₂ : ℝ) :
    planarPt x₁ y₁ 0 = x₁ ∧
      planarPt x₁ y₁ 1 = y₁ ∧
      (planarPt x₁ y₁ = planarPt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂) := by
  have h0 : ∀ a b : ℝ, planarPt a b 0 = a := fun a b ↦ by
    simp [planarPt]
  have h1 : ∀ a b : ℝ, planarPt a b 1 = b := fun a b ↦ by
    simp [planarPt]
  refine ⟨h0 x₁ y₁, h1 x₁ y₁, ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩⟩
  exact ⟨by rw [← h0 x₁ y₁, ← h0 x₂ y₂, h], by rw [← h1 x₁ y₁, ← h1 x₂ y₂, h]⟩

private noncomputable def planarGrid (A : Finset ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (A ×ˢ A).image fun p ↦ planarPt p.1 p.2

private theorem card_planarGrid (A : Finset ℝ) :
    #(planarGrid A) = #A ^ 2 := by
  rw [planarGrid, card_image_of_injOn, card_product, sq]
  intro p₁ _ p₂ _ h
  obtain ⟨hx, hy⟩ := (planarPt_coords_and_inj p₁.1 p₁.2 p₂.1 p₂.2).2.2.mp h
  exact Prod.ext hx hy

private theorem finrank_and_nonvertical_line {p q : EuclideanSpace ℝ (Fin 2)}
    (hpq0 : p 0 ≠ q 0) (S : Finset ℝ) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 ∧
      AffineSubspace.pointLineIncidences (planarGrid S) {line[ℝ, p, q]} ≤ #S := by
  classical
  have hpq : p ≠ q := fun h ↦ hpq0 (congrArg (· 0) h)
  have hdim : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  refine ⟨hdim, ?_⟩
  rw [AffineSubspace.pointLineIncidences_singleton_right]
  refine card_le_card_of_injOn (fun u ↦ u 0) ?_ ?_
  · intro u hu
    rw [mem_coe, mem_filter] at hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu.1
    rw [mem_coe]
    dsimp only
    rw [(planarPt_coords_and_inj z.1 z.2 0 0).1]
    exact (mem_product.mp hz).1
  · intro u₁ hu₁ u₂ hu₂ hu0
    rw [mem_coe, mem_filter] at hu₁ hu₂
    have hvsub : u₁ -ᵥ u₂ ∈ vectorSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hu₁.2 hu₂.2
    rw [vectorSpan_pair, Submodule.mem_span_singleton] at hvsub
    obtain ⟨t, ht⟩ := hvsub
    have ht0 : t * (p 0 - q 0) = u₁ 0 - u₂ 0 := congrArg (· 0) ht
    have hd : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr hpq0
    have ht_zero : t = 0 := by
      have hmul0 : t * (p 0 - q 0) = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_right hd
    rw [ht_zero, zero_smul] at ht
    exact sub_eq_zero.mp ht.symm

private theorem collinear_triple_props {S : Finset ℝ} {y₁ y₂ a₁ a₂ b₁ b₂ : ℝ}
    (ha₁0 : a₁ ≠ 0) (ha₂0 : a₂ ≠ 0) (ha₁₂ : a₁ ≠ a₂)
    (hy₁a₁ : a₁ + y₁ ∈ S) (hy₂b₂ : b₂ + y₂ ∈ S)
    (hy₁a₂ : a₂ + y₁ ∈ S) (hy₂b₁ : b₁ + y₂ ∈ S)
    (hmul : a₁ * b₁ = a₂ * b₂) :
    let P₀ := planarPt y₁ y₂
    let P₁ := planarPt (y₁ + a₁) (y₂ + b₂)
    let P₂ := planarPt (y₁ + a₂) (y₂ + b₁)
    let ℓ := line[ℝ, P₀, P₁]
    P₁ ∈ planarGrid S ∧
      P₂ ∈ planarGrid S ∧
      P₁ ∈ ℓ ∧
      P₂ ∈ ℓ ∧
      2 ≤ AffineSubspace.pointLineIncidences (planarGrid S) {ℓ} := by
  classical
  dsimp only
  set P₀ := planarPt y₁ y₂
  set P₁ := planarPt (y₁ + a₁) (y₂ + b₂)
  set P₂ := planarPt (y₁ + a₂) (y₂ + b₁)
  set ℓ := line[ℝ, P₀, P₁]
  have hP₁S : P₁ ∈ planarGrid S := mem_image.mpr
    ⟨(y₁ + a₁, y₂ + b₂), mem_product.mpr ⟨add_comm y₁ a₁ ▸ hy₁a₁, add_comm y₂ b₂ ▸ hy₂b₂⟩, rfl⟩
  have hP₂S : P₂ ∈ planarGrid S := mem_image.mpr
    ⟨(y₁ + a₂, y₂ + b₁), mem_product.mpr ⟨add_comm y₁ a₂ ▸ hy₁a₂, add_comm y₂ b₁ ▸ hy₂b₁⟩, rfl⟩
  have hP₀0 : P₀ 0 = y₁ := (planarPt_coords_and_inj y₁ y₂ 0 0).1
  have hP₀1 : P₀ 1 = y₂ := (planarPt_coords_and_inj y₁ y₂ 0 0).2.1
  have hP₁0 : P₁ 0 = y₁ + a₁ := (planarPt_coords_and_inj (y₁ + a₁) (y₂ + b₂) 0 0).1
  have hP₁1 : P₁ 1 = y₂ + b₂ := (planarPt_coords_and_inj (y₁ + a₁) (y₂ + b₂) 0 0).2.1
  have hP₂0 : P₂ 0 = y₁ + a₂ := (planarPt_coords_and_inj (y₁ + a₂) (y₂ + b₁) 0 0).1
  have hP₂1 : P₂ 1 = y₂ + b₁ := (planarPt_coords_and_inj (y₁ + a₂) (y₂ + b₁) 0 0).2.1
  have h01_ne : P₀ 0 ≠ P₁ 0 := by
    rw [hP₀0, hP₁0]
    intro h
    exact ha₁0 (by linarith)
  have h02_ne : P₀ 0 ≠ P₂ 0 := by
    rw [hP₀0, hP₂0]
    intro h
    exact ha₂0 (by linarith)
  have hline_eq : line[ℝ, P₀, P₁] = line[ℝ, P₀, P₂] := by
    rw [AffineSubspace.planarLine_eq_iff_slope_eq h01_ne h02_ne]
    rw [hP₀0, hP₀1, hP₁0, hP₁1, hP₂0, hP₂1]
    have hd₁ : y₁ - (y₁ + a₁) ≠ 0 := by
      intro h
      exact ha₁0 (by linarith)
    have hd₂ : y₁ - (y₁ + a₂) ≠ 0 := by
      intro h
      exact ha₂0 (by linarith)
    rw [div_eq_div_iff hd₁ hd₂]
    linear_combination -hmul
  have hP₁ℓ : P₁ ∈ ℓ := right_mem_affineSpan_pair ℝ P₀ P₁
  have hP₂ℓ : P₂ ∈ ℓ := by
    change P₂ ∈ line[ℝ, P₀, P₁]
    rw [hline_eq]
    exact right_mem_affineSpan_pair ℝ P₀ P₂
  have hP₁₂_ne : P₁ ≠ P₂ := by
    intro h
    have hc : P₁ 0 = P₂ 0 := congrArg (· 0) h
    rw [hP₁0, hP₂0] at hc
    exact ha₁₂ (by linarith)
  have h2_le : 2 ≤ AffineSubspace.pointLineIncidences (planarGrid S) {ℓ} := by
    rw [AffineSubspace.pointLineIncidences_singleton_right]
    have hsub : ({P₁, P₂} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆
        (planarGrid S).filter (· ∈ ℓ) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_filter.mpr ⟨hP₁S, hP₁ℓ⟩
      · rw [mem_singleton.mp hx']
        exact mem_filter.mpr ⟨hP₂S, hP₂ℓ⟩
    exact (card_pair hP₁₂_ne).symm.le.trans (card_le_card hsub)
  exact ⟨hP₁S, hP₂S, hP₁ℓ, hP₂ℓ, h2_le⟩

private theorem shell_incidence_real_bound (R S : Finset ℝ) {D t : ℕ}
    (ht2 : 2 ≤ t) (htS : t ≤ #S) (hDt : #S ^ 2 ≤ D * t) :
    let P_R := planarGrid R
    let P_S := planarGrid S
    let L_t := AffineSubspace.planarRichPairLines P_S t
    4 * (t : ℝ) ^ 2 * (AffineSubspace.pointLineIncidences P_R L_t : ℝ) ≤
      4624 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
        16 * (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2 +
        16448 * (D : ℝ) * (#S : ℝ) ^ 2 := by
  dsimp only
  set P_R := planarGrid R
  set P_S := planarGrid S
  set L_t := AffineSubspace.planarRichPairLines P_S t
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    linarith
  have htS_real : (t : ℝ) ≤ (#S : ℝ) := by exact_mod_cast htS
  have hPR_card : (#P_R : ℝ) = (#R : ℝ) ^ 2 := by exact_mod_cast card_planarGrid R
  have hPS_card : (#P_S : ℝ) = (#S : ℝ) ^ 2 := by exact_mod_cast card_planarGrid S
  have hLt_raw := AffineSubspace.card_planarRichPairLines_le P_S ht2
  rw [hPS_card] at hLt_raw
  have hS_pow4 : ((#S : ℝ) ^ 2) ^ 2 = (#S : ℝ) ^ 4 := by ring
  rw [hS_pow4] at hLt_raw
  have hterm2_le : (#S : ℝ) ^ 2 / (t : ℝ) ≤ (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ ht_pos (pow_pos ht_pos 3)]
    have hsq : (t : ℝ) ^ 2 ≤ (#S : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le htS_real 2
    calc (#S : ℝ) ^ 2 * (t : ℝ) ^ 3
        = ((#S : ℝ) ^ 2 * (t : ℝ)) * (t : ℝ) ^ 2 := by ring
      _ ≤ ((#S : ℝ) ^ 2 * (t : ℝ)) * (#S : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (#S : ℝ) ^ 4 * (t : ℝ) := by ring
  have hLt_le_4112 : (#L_t : ℝ) ≤ 4112 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by
    have h16 : 16 * (#S : ℝ) ^ 2 / (t : ℝ) ≤ 16 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by
      have h1 : 16 * (#S : ℝ) ^ 2 / (t : ℝ) = 16 * ((#S : ℝ) ^ 2 / (t : ℝ)) := by ring
      have h2 : 16 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 = 16 * ((#S : ℝ) ^ 4 / (t : ℝ) ^ 3) := by ring
      linarith
    have hsum : 4096 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 + 16 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 =
        4112 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by ring
    linarith
  have hLt_cube : (#L_t : ℝ) ≤ (17 * (#S : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ)) ^ 3 := by
    have hS43 : ((#S : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = (#S : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hrhs : (17 * (#S : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ)) ^ 3 =
        4913 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by
      rw [div_pow, mul_pow, hS43]
      norm_num
    rw [hrhs]
    have hnonneg : 0 ≤ (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by positivity
    have h4112 : 4112 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 =
        4112 * ((#S : ℝ) ^ 4 / (t : ℝ) ^ 3) := by ring
    have h4913 : 4913 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 =
        4913 * ((#S : ℝ) ^ 4 / (t : ℝ) ^ 3) := by ring
    linarith
  have hLt_rpow : (#L_t : ℝ) ^ (2 / 3 : ℝ) ≤
      289 * (#S : ℝ) ^ (8 / 3 : ℝ) / (t : ℝ) ^ 2 := by
    calc (#L_t : ℝ) ^ (2 / 3 : ℝ)
        ≤ ((17 * (#S : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ)) ^ (3 : ℕ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hLt_cube (by norm_num)
      _ = (17 * (#S : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ)) ^ (2 : ℝ) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
          norm_num
      _ = (17 * (#S : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ)) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      _ = 289 * (#S : ℝ) ^ (8 / 3 : ℝ) / (t : ℝ) ^ 2 := by
          rw [div_pow, mul_pow, ← Real.rpow_natCast ((#S : ℝ) ^ (4 / 3 : ℝ)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
  have hPR_rpow : (#P_R : ℝ) ^ (2 / 3 : ℝ) = (#R : ℝ) ^ (4 / 3 : ℝ) := by
    rw [hPR_card, ← Real.rpow_natCast (#R : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hst := AffineSubspace.pointLineIncidences_le_szemerediTrotter P_R L_t
    fun _ hℓ ↦ AffineSubspace.finrank_direction_of_mem_planarRichPairLines hℓ
  rw [hPR_rpow, hPR_card] at hst
  have hpart1 : 16 * (t : ℝ) ^ 2 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#L_t : ℝ) ^ (2 / 3 : ℝ) ≤
      4624 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) := by
    calc 16 * (t : ℝ) ^ 2 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#L_t : ℝ) ^ (2 / 3 : ℝ)
        ≤ 16 * (t : ℝ) ^ 2 * (#R : ℝ) ^ (4 / 3 : ℝ) *
            (289 * (#S : ℝ) ^ (8 / 3 : ℝ) / (t : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hLt_rpow (by positivity)
      _ = 4624 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) := by
          field_simp [ht_pos.ne']
          ring
  have hpart2 : 16 * (t : ℝ) ^ 2 * (#R : ℝ) ^ 2 ≤ 16 * (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2 := by
    have hsq : (t : ℝ) ^ 2 ≤ (#S : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le htS_real 2
    nlinarith [sq_nonneg (#R : ℝ)]
  have hpart3 : 4 * (t : ℝ) ^ 2 * (#L_t : ℝ) ≤ 16448 * (D : ℝ) * (#S : ℝ) ^ 2 := by
    have hS2_le_Dt : (#S : ℝ) ^ 2 ≤ (D : ℝ) * (t : ℝ) := by exact_mod_cast hDt
    have hdiv_le : (#S : ℝ) ^ 2 / (t : ℝ) ≤ (D : ℝ) := (div_le_iff₀ ht_pos).mpr hS2_le_Dt
    calc 4 * (t : ℝ) ^ 2 * (#L_t : ℝ)
        ≤ 4 * (t : ℝ) ^ 2 * (4112 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hLt_le_4112 (by positivity)
      _ = 16448 * (#S : ℝ) ^ 2 * ((#S : ℝ) ^ 2 / (t : ℝ)) := by
          field_simp [ht_pos.ne']
          ring
      _ ≤ 16448 * (#S : ℝ) ^ 2 * (D : ℝ) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = 16448 * (D : ℝ) * (#S : ℝ) ^ 2 := by ring
  have hmul_st := mul_le_mul_of_nonneg_left hst (by positivity : (0 : ℝ) ≤ 4 * (t : ℝ) ^ 2)
  linarith

set_option maxHeartbeats 3200000 in
/-- **Planar collinear-triples sum-shell bound**: for any finite subsets `Q, R, S ⊆ ℝ` with
`0 ∉ Q`, writing `D = ∑ y ∈ R, #{q ∈ Q : q + y ∈ S}`, the summed cross-fiber multiplicative
energy across `y₁, y₂ ∈ R` satisfies the Szemerédi–Trotter incidence bound with `Nat.log 2 #S + 1`
dyadic richness shells. -/
theorem sum_mulEnergy_filter_add_mem_le {Q R S : Finset ℝ} (hQ0 : (0 : ℝ) ∉ Q) :
    let D : ℕ := ∑ y ∈ R, #(Q.filter fun q ↦ q + y ∈ S)
    ∑ y₁ ∈ R, ∑ y₂ ∈ R,
        (Eₘ[Q.filter fun q ↦ q + y₁ ∈ S, Q.filter fun q ↦ q + y₂ ∈ S] : ℝ) ≤
      16449 * ((Nat.log 2 #S + 1 : ℕ) : ℝ) *
        ((D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2 +
          (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
          (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2) := by
  classical
  intro D
  let X : ℝ → Finset ℝ := fun y ↦ Q.filter fun q ↦ q + y ∈ S
  by_cases hD0 : D = 0
  · have hX_emp : ∀ y ∈ R, X y = ∅ := by
      intro y hy
      exact card_eq_zero.mp ((sum_eq_zero_iff.mp hD0) y hy)
    have hlhs0 : ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) = 0 := by
      refine sum_eq_zero fun y₁ hy₁ ↦ sum_eq_zero fun y₂ _ ↦ ?_
      rw [hX_emp y₁ hy₁, mulEnergy_empty_left, Nat.cast_zero]
    change ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) ≤ _
    rw [hlhs0]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  · have hD_pos : 0 < D := Nat.pos_of_ne_zero hD0
    let G' : Finset (ℝ × ℝ) := (R ×ˢ Q).filter fun yq ↦ yq.2 + yq.1 ∈ S
    have hG'_card : #G' = D := by
      dsimp only [G', D]
      simp_rw [card_eq_sum_ones, sum_filter, sum_product]
    let T : Finset ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      (R ×ˢ R).biUnion fun z ↦
        ({z} : Finset (ℝ × ℝ)) ×ˢ
          (((X z.1 ×ˢ X z.1) ×ˢ (X z.2 ×ˢ X z.2)).filter
            fun q ↦ q.1.1 * q.2.1 = q.1.2 * q.2.2)
    have hT_eq : ∑ y₁ ∈ R, ∑ y₂ ∈ R, Eₘ[X y₁, X y₂] = #T := by
      dsimp only [T]
      rw [card_biUnion]
      · rw [← sum_product R R (fun z ↦ Eₘ[X z.1, X z.2])]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [card_product, card_singleton, one_mul]
        rfl
      · intro z₁ _ z₂ _ hne
        simp only [Function.onFun, disjoint_left, mem_product, mem_singleton]
        rintro ⟨_, _⟩ ⟨rfl, _⟩ ⟨hz, _⟩
        exact hne hz
    have hT_mem : ∀ s ∈ T,
        s.1.1 ∈ R ∧ s.1.2 ∈ R ∧
          s.2.1.1 ∈ X s.1.1 ∧ s.2.1.2 ∈ X s.1.1 ∧
          s.2.2.1 ∈ X s.1.2 ∧ s.2.2.2 ∈ X s.1.2 ∧
          s.2.1.1 * s.2.2.1 = s.2.1.2 * s.2.2.2 := by
      rintro ⟨⟨y₁, y₂⟩, ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ hs
      simp only [T, mem_biUnion, mem_product, mem_singleton, mem_filter] at hs
      obtain ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, hz_eq, ⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, hmul⟩ := hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz_eq
      exact ⟨hz₁, hz₂, ha₁, ha₂, hb₁, hb₂, hmul⟩
    let T_diag := T.filter fun s ↦ s.2.1.1 = s.2.1.2
    let T_off := T.filter fun s ↦ s.2.1.1 ≠ s.2.1.2
    have hT_split : #T = #T_diag + #T_off := by
      have h := sum_filter_add_sum_filter_not T (fun s ↦ s.2.1.1 = s.2.1.2) (fun _ ↦ (1 : ℕ))
      simp only [sum_const, smul_eq_mul, mul_one] at h
      exact h.symm
    have hdiag_le : #T_diag ≤ D ^ 2 := by
      rw [← hG'_card, sq, ← card_product]
      refine card_le_card_of_injOn
        (fun s ↦ ((s.1.1, s.2.1.1), (s.1.2, s.2.2.1))) ?_ ?_
      · intro s hs
        obtain ⟨hsT, _⟩ := mem_filter.mp hs
        obtain ⟨hy₁, hy₂, ha₁, _, hb₁, _, _⟩ := hT_mem s hsT
        obtain ⟨ha₁Q, ha₁S⟩ := mem_filter.mp ha₁
        obtain ⟨hb₁Q, hb₁S⟩ := mem_filter.mp hb₁
        exact mem_coe.mpr (mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy₁, ha₁Q⟩, ha₁S⟩,
           mem_filter.mpr ⟨mem_product.mpr ⟨hy₂, hb₁Q⟩, hb₁S⟩⟩)
      · rintro ⟨⟨y₁, y₂⟩, ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ hs
          ⟨⟨y₁', y₂'⟩, ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩⟩ hs' heq
        obtain ⟨hsT, ha_eq⟩ := mem_filter.mp (mem_coe.mp hs)
        obtain ⟨hsT', ha_eq'⟩ := mem_filter.mp (mem_coe.mp hs')
        obtain ⟨_, _, ha₁, _, _, _, hmul⟩ := hT_mem _ hsT
        obtain ⟨_, _, ha₁', _, _, _, hmul'⟩ := hT_mem _ hsT'
        dsimp only at ha_eq ha_eq' hmul hmul' heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := heq
        subst ha_eq
        subst ha_eq'
        have ha₁0 : a₁ ≠ 0 := fun h ↦ hQ0 (h ▸ (mem_filter.mp ha₁).1)
        have hb_eq : b₁ = b₂ := mul_left_cancel₀ ha₁0 hmul
        have hb_eq' : b₁ = b₂' := mul_left_cancel₀ ha₁0 hmul'
        rw [← hb_eq, ← hb_eq']
    let P_R := planarGrid R
    let P_S := planarGrid S
    let L₀ : ℕ := max 2 (#S ^ 2 / D + 1)
    have hL₀_ge2 : 2 ≤ L₀ := le_max_left 2 _
    have hL₀_pos : 0 < L₀ := by omega
    have hS2_lt_DL₀ : #S ^ 2 < D * L₀ := by
      have h1 : #S ^ 2 < D * (#S ^ 2 / D + 1) := Nat.lt_mul_div_succ (#S ^ 2) hD_pos
      have h2 : D * (#S ^ 2 / D + 1) ≤ D * L₀ := Nat.mul_le_mul_left D (le_max_right 2 _)
      omega
    have hD2L₀_le : D ^ 2 * L₀ ≤ 3 * D ^ 2 + D * #S ^ 2 := by
      have hmax : L₀ ≤ 2 + (#S ^ 2 / D + 1) :=
        max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      have hDL₀ : D * L₀ ≤ 3 * D + #S ^ 2 := by
        calc D * L₀ ≤ D * (2 + (#S ^ 2 / D + 1)) := Nat.mul_le_mul_left D hmax
          _ = 3 * D + D * (#S ^ 2 / D) := by ring
          _ ≤ 3 * D + #S ^ 2 := Nat.add_le_add_left (Nat.mul_div_le (#S ^ 2) D) _
      calc D ^ 2 * L₀ = D * (D * L₀) := by ring
        _ ≤ D * (3 * D + #S ^ 2) := Nat.mul_le_mul_left D hDL₀
        _ = 3 * D ^ 2 + D * #S ^ 2 := by ring
    let linePair : (ℝ × ℝ) × (ℝ × ℝ) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun p ↦ line[ℝ, planarPt p.1.1 p.2.1, planarPt (p.1.1 + p.1.2) (p.2.1 + p.2.2)]
    let lineSext : ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) →
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun s ↦ linePair ((s.1.1, s.2.1.1), (s.1.2, s.2.2.2))
    let T_low := T_off.filter fun s ↦
      AffineSubspace.pointLineIncidences P_S {lineSext s} < L₀
    let T_high := T_off.filter fun s ↦
      L₀ ≤ AffineSubspace.pointLineIncidences P_S {lineSext s}
    have hToff_split : #T_off = #T_low + #T_high := by
      have h := sum_filter_add_sum_filter_not T_off
        (fun s ↦ AffineSubspace.pointLineIncidences P_S {lineSext s} < L₀) (fun _ ↦ (1 : ℕ))
      simp only [sum_const, smul_eq_mul, mul_one, not_lt] at h
      exact h.symm
    have hlow_le : #T_low ≤ D ^ 2 * L₀ := by
      let Pairs_low := (G' ×ˢ G').filter fun p ↦
        AffineSubspace.pointLineIncidences P_S {linePair p} < L₀
      let U_low := Pairs_low.biUnion fun p ↦
        ({p} : Finset ((ℝ × ℝ) × (ℝ × ℝ))) ×ˢ (P_S.filter (· ∈ linePair p))
      have hinj_low : #T_low ≤ #U_low := by
        refine card_le_card_of_injOn
          (fun s ↦ (((s.1.1, s.2.1.1), (s.1.2, s.2.2.2)),
            planarPt (s.1.1 + s.2.1.2) (s.1.2 + s.2.2.1))) ?_ ?_
        · intro s hs
          obtain ⟨hs_off, hinc_lt⟩ := mem_filter.mp (mem_coe.mp hs)
          obtain ⟨hsT, ha₁₂⟩ := mem_filter.mp hs_off
          obtain ⟨hy₁, hy₂, ha₁, ha₂, hb₁, hb₂, hmul⟩ := hT_mem s hsT
          obtain ⟨ha₁Q, ha₁S⟩ := mem_filter.mp ha₁
          obtain ⟨ha₂Q, ha₂S⟩ := mem_filter.mp ha₂
          obtain ⟨_, hb₁S⟩ := mem_filter.mp hb₁
          obtain ⟨hb₂Q, hb₂S⟩ := mem_filter.mp hb₂
          have ha₁0 : s.2.1.1 ≠ 0 := fun h ↦ hQ0 (h ▸ ha₁Q)
          have ha₂0 : s.2.1.2 ≠ 0 := fun h ↦ hQ0 (h ▸ ha₂Q)
          obtain ⟨_, hP₂S, _, hP₂ℓ, _⟩ := collinear_triple_props ha₁0 ha₂0 ha₁₂
            ha₁S hb₂S ha₂S hb₁S hmul
          have hp_mem : ((s.1.1, s.2.1.1), (s.1.2, s.2.2.2)) ∈ Pairs_low :=
            mem_filter.mpr ⟨mem_product.mpr
              ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy₁, ha₁Q⟩, ha₁S⟩,
               mem_filter.mpr ⟨mem_product.mpr ⟨hy₂, hb₂Q⟩, hb₂S⟩⟩, hinc_lt⟩
          exact mem_coe.mpr (mem_biUnion.mpr
            ⟨((s.1.1, s.2.1.1), (s.1.2, s.2.2.2)), hp_mem,
             mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨hP₂S, hP₂ℓ⟩⟩⟩)
        · rintro ⟨⟨y₁, y₂⟩, ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ _
            ⟨⟨y₁', y₂'⟩, ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, hpt⟩ := heq
          obtain ⟨hx, hy⟩ := (planarPt_coords_and_inj _ _ _ _).2.2.mp hpt
          have ha₂_eq : a₂ = a₂' := by linarith
          have hb₁_eq : b₁ = b₁' := by linarith
          rw [ha₂_eq, hb₁_eq]
      have hU_card : #U_low ≤ D ^ 2 * L₀ := by
        calc #U_low
            ≤ ∑ p ∈ Pairs_low,
                #(({p} : Finset ((ℝ × ℝ) × (ℝ × ℝ))) ×ˢ (P_S.filter (· ∈ linePair p))) :=
              card_biUnion_le
          _ ≤ ∑ _p ∈ Pairs_low, L₀ := by
              refine sum_le_sum fun p hp ↦ ?_
              rw [card_product, card_singleton, one_mul,
                ← AffineSubspace.pointLineIncidences_singleton_right]
              exact (mem_filter.mp hp).2.le
          _ = #Pairs_low * L₀ := by rw [sum_const, smul_eq_mul]
          _ ≤ #(G' ×ˢ G') * L₀ := Nat.mul_le_mul_right L₀ (card_le_card (filter_subset _ _))
          _ = D ^ 2 * L₀ := by rw [card_product, hG'_card, sq]
      exact hinj_low.trans hU_card
    let J := (range (Nat.log 2 #S + 1)).filter fun j ↦ L₀ * 2 ^ j ≤ #S
    let L_rich : ℕ → Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
      fun j ↦ AffineSubspace.planarRichPairLines P_S (L₀ * 2 ^ j)
    let L_shell : ℕ → Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
      fun j ↦ (L_rich j).filter fun ℓ ↦
        AffineSubspace.pointLineIncidences P_S {ℓ} < 2 * (L₀ * 2 ^ j)
    let U_high := J.biUnion fun j ↦
      (L_shell j).biUnion fun ℓ ↦
        (P_R.filter (· ∈ ℓ)) ×ˢ ((P_S.filter (· ∈ ℓ)) ×ˢ (P_S.filter (· ∈ ℓ)))
    have hinj_high : #T_high ≤ #U_high := by
      refine card_le_card_of_injOn
        (fun s ↦ (planarPt s.1.1 s.1.2,
          (planarPt (s.1.1 + s.2.1.1) (s.1.2 + s.2.2.2),
           planarPt (s.1.1 + s.2.1.2) (s.1.2 + s.2.2.1)))) ?_ ?_
      · intro s hs
        obtain ⟨hs_off, hinc_ge⟩ := mem_filter.mp (mem_coe.mp hs)
        obtain ⟨hsT, ha₁₂⟩ := mem_filter.mp hs_off
        obtain ⟨hy₁, hy₂, ha₁, ha₂, hb₁, hb₂, hmul⟩ := hT_mem s hsT
        obtain ⟨ha₁Q, ha₁S⟩ := mem_filter.mp ha₁
        obtain ⟨ha₂Q, ha₂S⟩ := mem_filter.mp ha₂
        obtain ⟨_, hb₁S⟩ := mem_filter.mp hb₁
        obtain ⟨_, hb₂S⟩ := mem_filter.mp hb₂
        have ha₁0 : s.2.1.1 ≠ 0 := fun h ↦ hQ0 (h ▸ ha₁Q)
        have ha₂0 : s.2.1.2 ≠ 0 := fun h ↦ hQ0 (h ▸ ha₂Q)
        obtain ⟨hP₁S, hP₂S, hP₁ℓ, hP₂ℓ, _⟩ := collinear_triple_props ha₁0 ha₂0 ha₁₂
          ha₁S hb₂S ha₂S hb₁S hmul
        have hP₀0_ne : (planarPt s.1.1 s.1.2) 0 ≠
            (planarPt (s.1.1 + s.2.1.1) (s.1.2 + s.2.2.2)) 0 := by
          rw [(planarPt_coords_and_inj _ _ 0 0).1, (planarPt_coords_and_inj _ _ 0 0).1]
          intro h
          exact ha₁0 (by linarith)
        obtain ⟨hℓ_dim, hinc_le_S⟩ := finrank_and_nonvertical_line hP₀0_ne S
        set m := AffineSubspace.pointLineIncidences P_S {lineSext s}
        set j := Nat.log 2 (m / L₀)
        have hm_div_pos : 0 < m / L₀ := Nat.div_pos hinc_ge hL₀_pos
        have htj_le_m : L₀ * 2 ^ j ≤ m := by
          calc L₀ * 2 ^ j ≤ L₀ * (m / L₀) :=
                Nat.mul_le_mul_left L₀ (Nat.pow_log_le_self 2 hm_div_pos.ne')
            _ ≤ m := Nat.mul_div_le m L₀
        have hm_lt_2tj : m < 2 * (L₀ * 2 ^ j) := by
          have hpow_gt : m / L₀ < 2 ^ (j + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / L₀)
          have hsucc_le : m / L₀ + 1 ≤ 2 * 2 ^ j := by
            rw [pow_succ'] at hpow_gt
            omega
          have hm_lt_succ : m < L₀ * (m / L₀ + 1) := by
            have hmod := Nat.mod_lt m hL₀_pos
            have hdiv := Nat.div_add_mod m L₀
            linarith
          calc m < L₀ * (m / L₀ + 1) := hm_lt_succ
            _ ≤ L₀ * (2 * 2 ^ j) := Nat.mul_le_mul_left L₀ hsucc_le
            _ = 2 * (L₀ * 2 ^ j) := by ring
        have hj_mem_J : j ∈ J := by
          refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ?_), htj_le_m.trans hinc_le_S⟩
          exact Nat.log_mono_right ((Nat.div_le_self m L₀).trans hinc_le_S)
        have htj_ge2 : 2 ≤ L₀ * 2 ^ j := by
          have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
          calc 2 ≤ L₀ * 1 := by omega
            _ ≤ L₀ * 2 ^ j := Nat.mul_le_mul_left L₀ h1
        have hℓ_rich : lineSext s ∈ L_rich j :=
          (AffineSubspace.mem_planarRichPairLines_iff_pointLineIncidences_of_two_le htj_ge2).mpr
            ⟨hℓ_dim, htj_le_m⟩
        have hℓ_shell : lineSext s ∈ L_shell j := mem_filter.mpr ⟨hℓ_rich, hm_lt_2tj⟩
        have hP₀R : planarPt s.1.1 s.1.2 ∈ P_R :=
          mem_image.mpr ⟨(s.1.1, s.1.2), mem_product.mpr ⟨hy₁, hy₂⟩, rfl⟩
        have hP₀ℓ : planarPt s.1.1 s.1.2 ∈ lineSext s := left_mem_affineSpan_pair ℝ _ _
        exact mem_coe.mpr (mem_biUnion.mpr ⟨j, hj_mem_J, mem_biUnion.mpr ⟨lineSext s, hℓ_shell,
          mem_product.mpr ⟨mem_filter.mpr ⟨hP₀R, hP₀ℓ⟩,
            mem_product.mpr ⟨mem_filter.mpr ⟨hP₁S, hP₁ℓ⟩, mem_filter.mpr ⟨hP₂S, hP₂ℓ⟩⟩⟩⟩⟩)
      · rintro ⟨⟨y₁, y₂⟩, ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ _
          ⟨⟨y₁', y₂'⟩, ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hp0, hp1, hp2⟩ := heq
        obtain ⟨hy₁_eq, hy₂_eq⟩ := (planarPt_coords_and_inj _ _ _ _).2.2.mp hp0
        obtain ⟨hx₁_eq, hby₂_eq⟩ := (planarPt_coords_and_inj _ _ _ _).2.2.mp hp1
        obtain ⟨hx₂_eq, hby₁_eq⟩ := (planarPt_coords_and_inj _ _ _ _).2.2.mp hp2
        subst hy₁_eq
        subst hy₂_eq
        have ha₁_eq : a₁ = a₁' := by linarith
        have ha₂_eq : a₂ = a₂' := by linarith
        have hb₁_eq : b₁ = b₁' := by linarith
        have hb₂_eq : b₂ = b₂' := by linarith
        rw [ha₁_eq, ha₂_eq, hb₁_eq, hb₂_eq]
    have hUhigh_le : #U_high ≤
        ∑ j ∈ J, 4 * (L₀ * 2 ^ j) ^ 2 *
          AffineSubspace.pointLineIncidences P_R (L_rich j) := by
      calc #U_high
          ≤ ∑ j ∈ J, #((L_shell j).biUnion fun ℓ ↦
              (P_R.filter (· ∈ ℓ)) ×ˢ ((P_S.filter (· ∈ ℓ)) ×ˢ (P_S.filter (· ∈ ℓ)))) :=
            card_biUnion_le
        _ ≤ ∑ j ∈ J, ∑ ℓ ∈ L_shell j,
              #((P_R.filter (· ∈ ℓ)) ×ˢ ((P_S.filter (· ∈ ℓ)) ×ˢ (P_S.filter (· ∈ ℓ)))) :=
            sum_le_sum fun _ _ ↦ card_biUnion_le
        _ ≤ ∑ j ∈ J, ∑ ℓ ∈ L_shell j,
              #(P_R.filter (· ∈ ℓ)) * (4 * (L₀ * 2 ^ j) ^ 2) := by
            refine sum_le_sum fun j _ ↦ sum_le_sum fun ℓ hℓ ↦ ?_
            rw [card_product, card_product]
            have hlt : #(P_S.filter (· ∈ ℓ)) ≤ 2 * (L₀ * 2 ^ j) := by
              rw [← AffineSubspace.pointLineIncidences_singleton_right]
              exact (mem_filter.mp hℓ).2.le
            have hsq : #(P_S.filter (· ∈ ℓ)) * #(P_S.filter (· ∈ ℓ)) ≤
                4 * (L₀ * 2 ^ j) ^ 2 := by
              calc #(P_S.filter (· ∈ ℓ)) * #(P_S.filter (· ∈ ℓ))
                  ≤ (2 * (L₀ * 2 ^ j)) * (2 * (L₀ * 2 ^ j)) := Nat.mul_le_mul hlt hlt
                _ = 4 * (L₀ * 2 ^ j) ^ 2 := by ring
            exact Nat.mul_le_mul_left _ hsq
        _ ≤ ∑ j ∈ J, ∑ ℓ ∈ L_rich j,
              #(P_R.filter (· ∈ ℓ)) * (4 * (L₀ * 2 ^ j) ^ 2) := by
            refine sum_le_sum fun j _ ↦
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
        _ = ∑ j ∈ J, 4 * (L₀ * 2 ^ j) ^ 2 *
              AffineSubspace.pointLineIncidences P_R (L_rich j) := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [AffineSubspace.pointLineIncidences_eq_sum_lines, ← sum_mul, mul_comm]
    set B_shell : ℝ :=
      4624 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
        16 * (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2 +
        16448 * (D : ℝ) * (#S : ℝ) ^ 2
    have hfirst : 0 ≤ 4624 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsecond : 0 ≤ 16 * (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    have hthird : 0 ≤ 16448 * (D : ℝ) * (#S : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)
    have hB_nonneg : 0 ≤ B_shell := add_nonneg (add_nonneg hfirst hsecond) hthird
    have hThigh_real : (#T_high : ℝ) ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) * B_shell := by
      have hcast : (#T_high : ℝ) ≤
          ∑ j ∈ J, 4 * ((L₀ * 2 ^ j : ℕ) : ℝ) ^ 2 *
            (AffineSubspace.pointLineIncidences P_R (L_rich j) : ℝ) := by
        exact_mod_cast hinj_high.trans hUhigh_le
      have hJ_card : (#J : ℝ) ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) := by
        have hnat : #J ≤ Nat.log 2 #S + 1 :=
          (card_filter_le _ _).trans_eq (card_range _)
        exact_mod_cast hnat
      calc (#T_high : ℝ)
          ≤ ∑ j ∈ J, 4 * ((L₀ * 2 ^ j : ℕ) : ℝ) ^ 2 *
              (AffineSubspace.pointLineIncidences P_R (L_rich j) : ℝ) := hcast
        _ ≤ ∑ _j ∈ J, B_shell := by
            refine sum_le_sum fun j hj ↦ ?_
            have hj_le_S : L₀ * 2 ^ j ≤ #S := (mem_filter.mp hj).2
            have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
            have htj_ge2 : 2 ≤ L₀ * 2 ^ j := by
              calc 2 ≤ L₀ * 1 := by omega
                _ ≤ L₀ * 2 ^ j := Nat.mul_le_mul_left L₀ h1
            have hDtj : #S ^ 2 ≤ D * (L₀ * 2 ^ j) := by
              have hle : D * L₀ ≤ D * (L₀ * 2 ^ j) :=
                Nat.mul_le_mul_left D (Nat.le_mul_of_pos_right L₀ h1)
              omega
            exact shell_incidence_real_bound R S htj_ge2 hj_le_S hDtj
        _ = (#J : ℝ) * B_shell := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) * B_shell :=
            mul_le_mul_of_nonneg_right hJ_card hB_nonneg
    have hdiag_low_nat : #T_diag + #T_low ≤ 4 * D ^ 2 + D * #S ^ 2 := by
      have h1 := Nat.add_le_add hdiag_le (hlow_le.trans hD2L₀_le)
      omega
    have hdiag_low_real : (#T_diag : ℝ) + (#T_off : ℝ) ≤
        4 * (D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2 +
          ((Nat.log 2 #S + 1 : ℕ) : ℝ) * B_shell := by
      have h1 : (#T_diag : ℝ) + (#T_low : ℝ) ≤ 4 * (D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2 := by
        exact_mod_cast hdiag_low_nat
      have h2 : (#T_off : ℝ) = (#T_low : ℝ) + (#T_high : ℝ) := by exact_mod_cast hToff_split
      linarith only [h1,h2,hThigh_real]
    have hlog_ge1 : (1 : ℝ) ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (Nat.log 2 #S)
    have hsum_real : ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) =
        (#T_diag : ℝ) + (#T_off : ℝ) := by
      have h1 : ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) = (#T : ℝ) := by
        exact_mod_cast hT_eq
      have h2 : (#T : ℝ) = (#T_diag : ℝ) + (#T_off : ℝ) := by exact_mod_cast hT_split
      exact h1.trans h2
    change ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) ≤ _
    rw [hsum_real]
    have hbase_le : 4 * (D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2 ≤
        ((Nat.log 2 #S + 1 : ℕ) : ℝ) * (4 * (D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2) :=
      le_mul_of_one_le_left (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) hlog_ge1
    dsimp only [B_shell] at hdiag_low_real
    have hnn1 : 0 ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) * (D : ℝ) ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hnn2 : 0 ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) *
        ((#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ)) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hnn3 : 0 ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) *
        ((#R : ℝ) ^ 2 * (#S : ℝ) ^ 2) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith only [hbase_le,hdiag_low_real,hnn1,hnn2,hnn3]

end PlanarCollinearTriples
end PaperLib.Finset

namespace RudnevStevens
open Finset
open scoped Combinatorics.Additive

set_option maxHeartbeats 800000 in
/-- A common upper bound for the two difference-set sizes suffices for Lemma 3
of Rudnev and Stevens, even when these sets have different sizes. -/
theorem energy_of_represented_differences :
    ∃ C : ℝ, 0 < C ∧ ∀ (A R S : Finset ℝ) (T m : ℕ),
      (∀ a ∈ A, a ≠ 0) → R.card ≤ m → S.card ≤ m → 1 ≤ m →
      (∀ a ∈ A,T ≤ ((R ×ˢ S).filter (fun p => p.1-p.2=a)).card) →
        (T:ℝ)^4 * (Finset.mulEnergy A A : ℝ) ≤
          C*(m:ℝ)^6 * max 1 (Real.log m) := by
  classical
  refine ⟨197388, by norm_num, ?_⟩
  intro A R S T m hA hR hS hm hT
  let X (y : ℝ) := A.filter (fun a => a+y ∈ R)
  let D : ℕ := ∑ y ∈ S, (X y).card
  have hr : (R.card : ℝ) ≤ m := by exact_mod_cast hR
  have hs : (S.card : ℝ) ≤ m := by exact_mod_cast hS
  have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeg (a) (ha : a ∈ A) : (T:ℝ) ≤ ((S.filter (fun y => a ∈ X y)).card : ℝ) := by
    apply Nat.cast_le.mpr
    apply (hT a ha).trans
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨hz,hza⟩ := mem_filter.mp hz
      obtain ⟨hzr,hzs⟩ := mem_product.mp hz
      exact mem_filter.mpr ⟨hzs,mem_filter.mpr ⟨ha,(show a+z.2=z.1 by linarith) ▸ hzr⟩⟩
    · intro z hz z' hz' h
      obtain ⟨_,he⟩ := mem_filter.mp hz
      obtain ⟨_,he'⟩ := mem_filter.mp hz'
      exact Prod.ext (by change z.2=z'.2 at h; linarith) h
  have hcs := PaperLib.Finset.pow_four_mul_mulEnergy_le_card_sq_mul_sum A S X
    (Nat.cast_nonneg T) hdeg
  have hE := PaperLib.Finset.sum_mulEnergy_filter_add_mem_le (Q:=A) (R:=S) (S:=R)
    (fun h => hA 0 h rfl)
  change (∑ y₁ ∈ S, ∑ y₂ ∈ S, (Finset.mulEnergy (X y₁) (X y₂) : ℝ)) ≤
      16449 * ((Nat.log 2 R.card + 1 : ℕ) : ℝ) *
        ((D:ℝ)^2 + (D:ℝ)*(R.card:ℝ)^2 +
        (S.card:ℝ)^(4/3:ℝ)*(R.card:ℝ)^(8/3:ℝ)+(S.card:ℝ)^2*(R.card:ℝ)^2) at hE
  have hD : (D:ℝ) ≤ (m:ℝ)^2 := by
    have hb (y : ℝ) : (X y).card ≤ R.card := by
      apply card_le_card_of_injOn (fun a => a+y) (fun _ ha => (mem_filter.mp ha).2)
      exact (add_left_injective y).injOn
    have hb' : D ≤ S.card*R.card := by
      calc D ≤ ∑ _y ∈ S, R.card := sum_le_sum fun y _ => hb y
           _ = _ := by simp
    exact_mod_cast hb'.trans (by simpa [sq] using Nat.mul_le_mul hS hR)
  have hD2 : (D:ℝ)^2 ≤ (m:ℝ)^4 := by
    calc (D:ℝ)^2 ≤ ((m:ℝ)^2)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2
         _ = _ := by ring
  have hDR : (D:ℝ)*(R.card:ℝ)^2 ≤ (m:ℝ)^4 := by
    calc (D:ℝ)*(R.card:ℝ)^2 ≤ (m:ℝ)^2*(m:ℝ)^2 := mul_le_mul hD (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2) (sq_nonneg _) (sq_nonneg _)
         _ = _ := by ring
  have hSR : (S.card:ℝ)^2*(R.card:ℝ)^2 ≤ (m:ℝ)^4 := by
    calc (S.card:ℝ)^2*(R.card:ℝ)^2 ≤ (m:ℝ)^2*(m:ℝ)^2 := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2) (sq_nonneg _) (sq_nonneg _)
         _ = _ := by ring
  have hfrac : (S.card:ℝ)^(4/3:ℝ)*(R.card:ℝ)^(8/3:ℝ) ≤ (m:ℝ)^4 := by
    calc _ ≤ (m:ℝ)^(4/3:ℝ)*(m:ℝ)^(8/3:ℝ) := by gcongr
         _ = _ := by rw [← Real.rpow_add hmp]; norm_num
  let L := max 1 (Real.log (m:ℝ))
  have hL : (1:ℝ) ≤ L := le_max_left _ _
  have hlg : ((Nat.log 2 R.card + 1 : ℕ) : ℝ) ≤ 3*L := by
    have hp : (2:ℝ)^(Nat.log 2 m : ℝ) ≤ m := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at hl
    have hn : (Nat.log 2 R.card : ℝ) ≤ (Nat.log 2 m : ℝ) := by
      exact_mod_cast Nat.log_mono_right (b:=2) hR
    have halflog : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogm : Real.log (m:ℝ) ≤ L := le_max_right _ _
    push_cast
    nlinarith only [hn,hL,hlogm,hl,mul_le_mul_of_nonneg_left halflog (Nat.cast_nonneg (Nat.log 2 m))]
  calc
    _ ≤ (S.card:ℝ)^2 * (∑ y₁ ∈ S, ∑ y₂ ∈ S, (Finset.mulEnergy (X y₁) (X y₂):ℝ)) := hcs
    _ ≤ (S.card:ℝ)^2 * (16449 * ((Nat.log 2 R.card + 1 : ℕ) : ℝ) *
        ((D:ℝ)^2 + (D:ℝ)*(R.card:ℝ)^2 + (S.card:ℝ)^(4/3:ℝ)*(R.card:ℝ)^(8/3:ℝ) +
          (S.card:ℝ)^2*(R.card:ℝ)^2)) := mul_le_mul_of_nonneg_left hE (sq_nonneg _)
    _ ≤ (m:ℝ)^2 * (16449 * (3*L) * (4*(m:ℝ)^4)) := by
      have hi : (D:ℝ)^2 + (D:ℝ)*(R.card:ℝ)^2 + (S.card:ℝ)^(4/3:ℝ)*(R.card:ℝ)^(8/3:ℝ) +
            (S.card:ℝ)^2*(R.card:ℝ)^2 ≤ 4*(m:ℝ)^4 := by
        linarith only [hD2,hDR,hfrac,hSR]
      have hC : (0:ℝ) ≤ 16449 * ((Nat.log 2 R.card + 1 : ℕ) : ℝ) :=
        mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      have hC' : (0:ℝ) ≤ 16449 * (3*L) * (4*(m:ℝ)^4) :=
        mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (zero_le_one.trans hL)))
          (mul_nonneg (by norm_num) (pow_nonneg hmp.le _))
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hi hC) (sq_nonneg _))
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlg (by norm_num : (0:ℝ) ≤ 16449))
          (mul_nonneg (by norm_num) (pow_nonneg hmp.le _))) (sq_nonneg _))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) hC'
    _ = _ := by change _ = 197388 * (m:ℝ)^6 * L; ring

end RudnevStevens


end
