import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps.DartOps

/-!
# Pure Dart-Map Surgeries: Tightening, Merging, and Splitting

Planarity-preserving combinatorial dart-map surgeries used by `VanKampen` and `Surgeries`:
- `tightenMap`: delete consecutive darts `(d₁, d₂)` (`M.σ d₁ = d₂`, `d₁ ≠ d₂`)
- `mergeMap`: contract and delete an edge `{d₁, M.α d₁}` between distinct vertices
- `splitMap`: split a vertex along a self-loop `{d₁, M.α d₁}` and delete `{d₁, M.α d₁}`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section PureSurgeries

/-- Extended edge-pairing involution used for tightening a consecutive pair `(d₁, d₂)`. -/
def tightenαExt (M : DartMap) (d₁ d₂ : M.D) : Equiv.Perm M.D :=
  if M.α d₁ = d₂ then M.α
  else Equiv.swap d₁ (M.α d₂) * Equiv.swap d₂ (M.α d₁) * M.α

lemma tightenαExt_d1 (M : DartMap) {d₁ d₂ : M.D} (hne : d₁ ≠ d₂) :
    tightenαExt M d₁ d₂ d₁ = d₂ := by
  unfold tightenαExt
  split_ifs with h
  · exact h
  · have h2v : d₂ ≠ M.α d₂ := (M.α_ne_self d₂).symm
    change Equiv.swap d₁ (M.α d₂) (Equiv.swap d₂ (M.α d₁) (M.α d₁)) = d₂
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne.symm h2v]

lemma tightenαExt_d2 (M : DartMap) {d₁ d₂ : M.D} (hne : d₁ ≠ d₂) :
    tightenαExt M d₁ d₂ d₂ = d₁ := by
  unfold tightenαExt
  split_ifs with h
  · rw [← h, M.α_invol]
  · have h2v : d₂ ≠ M.α d₂ := (M.α_ne_self d₂).symm
    have huv : M.α d₂ ≠ M.α d₁ := fun heq => hne (M.α.injective heq).symm
    change Equiv.swap d₁ (M.α d₂) (Equiv.swap d₂ (M.α d₁) (M.α d₂)) = d₁
    rw [Equiv.swap_apply_of_ne_of_ne h2v.symm huv, Equiv.swap_apply_right]

lemma tightenαExt_eval_other (M : DartMap) {d₁ d₂ : M.D} (hne : d₁ ≠ d₂)
    (hα : M.α d₁ ≠ d₂) {x : M.D} (hx1 : x ≠ d₁) (hx2 : x ≠ d₂) :
    tightenαExt M d₁ d₂ x =
      if x = M.α d₁ then M.α d₂ else if x = M.α d₂ then M.α d₁ else M.α x := by
  unfold tightenαExt
  simp only [hα, ↓reduceIte]
  have h1u : d₁ ≠ M.α d₁ := (M.α_ne_self d₁).symm
  have huv : M.α d₁ ≠ M.α d₂ := fun heq => hne (M.α.injective heq)
  split_ifs with hxu hxv
  · rw [hxu]
    change Equiv.swap d₁ (M.α d₂) (Equiv.swap d₂ (M.α d₁) (M.α (M.α d₁))) = M.α d₂
    rw [M.α_invol, Equiv.swap_apply_of_ne_of_ne hne h1u, Equiv.swap_apply_left]
  · rw [hxv]
    change Equiv.swap d₁ (M.α d₂) (Equiv.swap d₂ (M.α d₁) (M.α (M.α d₂))) = M.α d₁
    rw [M.α_invol, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1u.symm huv]
  · have hαx1 : M.α x ≠ d₁ := fun heq => hxu (by rw [← M.α_invol x, heq])
    have hαx2 : M.α x ≠ d₂ := fun heq => hxv (by rw [← M.α_invol x, heq])
    have hαxu : M.α x ≠ M.α d₁ := fun heq => hx1 (M.α.injective heq)
    have hαxv : M.α x ≠ M.α d₂ := fun heq => hx2 (M.α.injective heq)
    change Equiv.swap d₁ (M.α d₂) (Equiv.swap d₂ (M.α d₁) (M.α x)) = M.α x
    rw [Equiv.swap_apply_of_ne_of_ne hαx2 hαxu, Equiv.swap_apply_of_ne_of_ne hαx1 hαxv]

lemma tightenαExt_invol (M : DartMap) {d₁ d₂ : M.D} (hne : d₁ ≠ d₂) (x : M.D) :
    tightenαExt M d₁ d₂ (tightenαExt M d₁ d₂ x) = x := by
  by_cases hα : M.α d₁ = d₂
  · simp [tightenαExt, hα, M.α_invol]
  · have h1u : M.α d₁ ≠ d₁ := M.α_ne_self d₁
    have h2v : M.α d₂ ≠ d₂ := M.α_ne_self d₂
    have h1v : M.α d₂ ≠ d₁ := fun heq => hα (by rw [← heq, M.α_invol])
    have huv : M.α d₁ ≠ M.α d₂ := fun heq => hne (M.α.injective heq)
    by_cases hx1 : x = d₁
    · rw [hx1, tightenαExt_d1 M hne, tightenαExt_d2 M hne]
    · by_cases hx2 : x = d₂
      · rw [hx2, tightenαExt_d2 M hne, tightenαExt_d1 M hne]
      · rw [tightenαExt_eval_other M hne hα hx1 hx2]
        split_ifs with hxu hxv
        · rw [tightenαExt_eval_other M hne hα h1v h2v]
          simp only [huv.symm, ↓reduceIte, hxu]
        · rw [tightenαExt_eval_other M hne hα h1u hα]
          simp only [↓reduceIte, hxv]
        · have hαx1 : M.α x ≠ d₁ := fun heq => hxu (by rw [← M.α_invol x, heq])
          have hαx2 : M.α x ≠ d₂ := fun heq => hxv (by rw [← M.α_invol x, heq])
          have hαxu : M.α x ≠ M.α d₁ := fun heq => hx1 (M.α.injective heq)
          have hαxv : M.α x ≠ M.α d₂ := fun heq => hx2 (M.α.injective heq)
          rw [tightenαExt_eval_other M hne hα hαx1 hαx2]
          simp only [hαxu, hαxv, ↓reduceIte, M.α_invol]

lemma tightenαExt_ne_self (M : DartMap) {d₁ d₂ : M.D} (hne : d₁ ≠ d₂) (x : M.D) :
    tightenαExt M d₁ d₂ x ≠ x := by
  by_cases hα : M.α d₁ = d₂
  · simp [tightenαExt, hα, M.α_ne_self]
  · have huv : M.α d₁ ≠ M.α d₂ := fun heq => hne (M.α.injective heq)
    by_cases hx1 : x = d₁
    · rw [hx1, tightenαExt_d1 M hne]; exact hne.symm
    · by_cases hx2 : x = d₂
      · rw [hx2, tightenαExt_d2 M hne]; exact hne
      · rw [tightenαExt_eval_other M hne hα hx1 hx2]
        split_ifs with hxu hxv
        · rw [hxu]; exact huv.symm
        · rw [hxv]; exact huv
        · exact M.α_ne_self x

/-- Intermediate dart map for tightening before deleting the self-loop `{d₁, d₂}`. -/
def tightenMid (M : DartMap) (d₁ d₂ : M.D) (hne : d₁ ≠ d₂) : DartMap where
  V := M.V
  finV := M.finV
  decV := M.decV
  D := M.D
  finD := M.finD
  decD := M.decD
  src := M.src
  α := tightenαExt M d₁ d₂
  σ := M.σ
  α_invol := tightenαExt_invol M hne
  α_ne_self := tightenαExt_ne_self M hne
  src_σ := M.src_σ
  σ_trans := M.σ_trans

lemma tightenMid_isPlanar (M : DartMap) {d₁ d₂ : M.D}
    (hσ : M.σ d₁ = d₂) (hne : d₁ ≠ d₂) (hP : M.IsPlanar) :
    (tightenMid M d₁ d₂ hne).IsPlanar := by
  by_cases hα : M.α d₁ = d₂
  · have hEq : tightenMid M d₁ d₂ hne = M := by
      cases M
      simp [tightenMid, tightenαExt, hα]
    rw [hEq]
    exact hP
  · let M' := tightenMid M d₁ d₂ hne
    have hsrc12 : M.src d₁ = M.src d₂ := by rw [← hσ, M.src_σ]
    let u := M.α d₁
    let v := M.α d₂
    have hφ2 : M.φ d₂ = u := by
      change M.α (M.σ⁻¹ d₂) = M.α d₁
      rw [← hσ]
      simp
    have h2u : d₂ ≠ u := Ne.symm hα
    have h1v : d₁ ≠ v := fun heq => hα (by rw [heq, M.α_invol])
    let φ₁ : Equiv.Perm M.D := Equiv.swap d₂ u * M.φ
    have hφ₁_orbits : numOrbits φ₁ = numOrbits M.φ + 1 :=
      numOrbits_swap_mul_same M.φ h2u ⟨1, by simpa using hφ2⟩
    let φ' : Equiv.Perm M.D := M'.φ
    have hφ'_eq : φ' = Equiv.swap d₁ v * φ₁ := by
      change tightenαExt M d₁ d₂ * M.σ⁻¹ = Equiv.swap d₁ v * (Equiv.swap d₂ u * (M.α * M.σ⁻¹))
      simp [tightenαExt, hα, u, v, mul_assoc]
    have hDF' : M'.numDartFaces = numOrbits (Equiv.swap d₁ v * φ₁) := by
      change numOrbits φ' = _
      rw [hφ'_eq]
    have hDF : M.numDartFaces = numOrbits M.φ := rfl
    have hIso' : M'.numIsolated = M.numIsolated := rfl
    have hF_cases : M'.numFaces = M.numFaces ∨ M'.numFaces = M.numFaces + 2 := by
      unfold DartMap.numFaces
      rw [hDF', hDF, hIso']
      by_cases h1v_orb : SameOrbit φ₁ d₁ v
      · right
        have h := numOrbits_swap_mul_same φ₁ h1v h1v_orb
        omega
      · left
        have h := numOrbits_swap_mul_diff φ₁ h1v_orb
        omega
    have huv_mid : M'.SameComp (M.src u) (M.src v) := by
      have hu_α : M'.α u = v := by
        change tightenαExt M d₁ d₂ u = v
        rw [tightenαExt_eval_other M hne hα (M.α_ne_self d₁) hα]
        simp [v]
      exact Relation.ReflTransGen.single ⟨u, rfl, by change M.src (M'.α u) = M.src v; rw [hu_α]⟩
    have hsub : ∀ x y : M.V, M'.SameComp x y → M.SameComp x y := by
      intro x y hxy
      induction hxy with
      | refl => exact dmSameCompRefl M _
      | tail _ hstep ih =>
        rcases hstep with ⟨d, rfl, rfl⟩
        refine dmSameCompTrans M ih ?_
        by_cases hd1 : d = d₁
        · rw [hd1]
          have : M'.α d₁ = d₂ := tightenαExt_d1 M hne
          change M.SameComp (M.src d₁) (M.src (M'.α d₁))
          rw [this, hsrc12]
          exact dmSameCompRefl M _
        · by_cases hd2 : d = d₂
          · rw [hd2]
            have : M'.α d₂ = d₁ := tightenαExt_d2 M hne
            change M.SameComp (M.src d₂) (M.src (M'.α d₂))
            rw [this, hsrc12]
            exact dmSameCompRefl M _
          · change M.SameComp (M.src d) (M.src (tightenαExt M d₁ d₂ d))
            rw [tightenαExt_eval_other M hne hα hd1 hd2]
            split_ifs with hdu hdv
            · rw [hdu]
              exact dmSameCompTrans M (dmSameCompSymm M (dmSameCompSrcα M d₁))
                (by rw [hsrc12]; exact dmSameCompSrcα M d₂)
            · rw [hdv]
              exact dmSameCompTrans M (dmSameCompSymm M (dmSameCompSrcα M d₂))
                (by rw [← hsrc12]; exact dmSameCompSrcα M d₁)
            · exact dmSameCompSrcα M d
    have hchar : ∀ x y : M.V, M.SameComp x y →
        M'.SameComp x y ∨ (M'.SameComp x (M.src d₁) ∧ M'.SameComp y (M.src u)) ∨
          (M'.SameComp x (M.src u) ∧ M'.SameComp y (M.src d₁)) := by
      intro x y hxy
      induction hxy with
      | refl => exact Or.inl (dmSameCompRefl M' _)
      | tail _ hstep ih =>
        rcases hstep with ⟨d, rfl, rfl⟩
        have hstep_cases : M'.SameComp (M.src d) (M.src (M.α d)) ∨
            (M'.SameComp (M.src d) (M.src d₁) ∧ M'.SameComp (M.src (M.α d)) (M.src u)) ∨
            (M'.SameComp (M.src d) (M.src u) ∧ M'.SameComp (M.src (M.α d)) (M.src d₁)) := by
          by_cases hd1 : d = d₁
          · rw [hd1]
            exact Or.inr (Or.inl ⟨dmSameCompRefl M' _, dmSameCompRefl M' _⟩)
          · by_cases hd2 : d = d₂
            · rw [hd2]
              exact Or.inr (Or.inl ⟨by rw [← hsrc12]; exact dmSameCompRefl M' _,
                dmSameCompSymm M' huv_mid⟩)
            · by_cases hdu : d = u
              · rw [hdu]
                change M'.SameComp (M.src (M.α d₁)) (M.src (M.α (M.α d₁))) ∨ _
                rw [M.α_invol]
                exact Or.inr (Or.inr ⟨dmSameCompRefl M' _, dmSameCompRefl M' _⟩)
              · by_cases hdv : d = v
                · rw [hdv]
                  change M'.SameComp (M.src (M.α d₂)) (M.src (M.α (M.α d₂))) ∨ _
                  rw [M.α_invol]
                  exact Or.inr (Or.inr ⟨dmSameCompSymm M' huv_mid,
                    by rw [← hsrc12]; exact dmSameCompRefl M' _⟩)
                · left
                  have hαd : M'.α d = M.α d := by
                    change tightenαExt M d₁ d₂ d = M.α d
                    rw [tightenαExt_eval_other M hne hα hd1 hd2]
                    have hdu' : d ≠ M.α d₁ := hdu
                    have hdv' : d ≠ M.α d₂ := hdv
                    simp only [hdu', hdv', ↓reduceIte]
                  exact Relation.ReflTransGen.single
                    ⟨d, rfl, by change M.src (M'.α d) = M.src (M.α d); rw [hαd]⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hstep_cases with s1 | ⟨s1, s2⟩ | ⟨s1, s2⟩
        · exact Or.inl (dmSameCompTrans M' h1 s1)
        · exact Or.inr (Or.inl ⟨dmSameCompTrans M' h1 s1, s2⟩)
        · exact Or.inr (Or.inr ⟨dmSameCompTrans M' h1 s1, s2⟩)
        · exact Or.inr (Or.inl ⟨h1, dmSameCompTrans M' (dmSameCompSymm M' s1) h2⟩)
        · exact Or.inr (Or.inl ⟨h1, s2⟩)
        · exact Or.inl (dmSameCompTrans M' h1 (dmSameCompSymm M' s2))
        · exact Or.inr (Or.inr ⟨h1, dmSameCompTrans M' (dmSameCompSymm M' s1) h2⟩)
        · exact Or.inl (dmSameCompTrans M' h1 (dmSameCompSymm M' s2))
        · exact Or.inr (Or.inr ⟨h1, s2⟩)
    have hmerge := nat_card_quot_merge_two (dmSameCompEquiv M') (dmSameCompEquiv M)
      (M.src d₁) (M.src u) hsub (dmSameCompSrcα M d₁) hchar
    have hle := dartMap_euler_le M'
    unfold DartMap.IsPlanar at hP ⊢
    change (Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M'.numFaces : ℤ) ≤
      2 * (M'.numComponents : ℤ) at hle
    change (Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M'.numFaces : ℤ) =
      2 * (M'.numComponents : ℤ)
    by_cases hcomp : M'.SameComp (M.src d₁) (M.src u)
    · have hC : M'.numComponents = M.numComponents := hmerge.1 hcomp
      rcases hF_cases with hF0 | hF2 <;> omega
    · have hC : M'.numComponents = M.numComponents + 1 := hmerge.2 hcomp
      have hnot_1v : ¬ M'.SameComp (M.src d₁) (M.src v) := fun h =>
        hcomp (dmSameCompTrans M' h (dmSameCompSymm M' huv_mid))
      have hnot_orb' : ¬ SameOrbit φ' d₁ v := fun h =>
        hnot_1v (dmSameCompSrcOfSameFace M' h)
      have hsame_φ₁ : SameOrbit φ₁ d₁ v := by
        have h := sameOrbit_swap_mul_diff φ' hnot_orb'
        have hid : Equiv.swap d₁ v * φ' = φ₁ := by
          rw [hφ'_eq, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rwa [hid] at h
      have hF2 : M'.numFaces = M.numFaces + 2 := by
        unfold DartMap.numFaces
        rw [hDF', hDF, hIso']
        have h := numOrbits_swap_mul_same φ₁ h1v hsame_φ₁
        omega
      omega

/-- Tighten a dart map by deleting consecutive darts `d₁, d₂` (`d₁ ≠ d₂`),
    bypassing them in `σ` and re-pairing `M.α d₁ ↔ M.α d₂` if `M.α d₁ ≠ d₂`. -/
def tightenMap (M : DartMap) (d₁ d₂ : M.D) (hne : d₁ ≠ d₂) : DartMap where
  V := M.V
  finV := M.finV
  decV := M.decV
  D := { x : M.D // x ≠ d₁ ∧ x ≠ d₂ }
  finD := inferInstance
  decD := inferInstance
  src x := M.src x.1
  α :=
    { toFun := fun x => ⟨tightenαExt M d₁ d₂ x.1, by
        constructor
        · intro h
          have h2 := congrArg (tightenαExt M d₁ d₂) h
          rw [tightenαExt_invol M hne, tightenαExt_d1 M hne] at h2
          exact x.2.2 h2
        · intro h
          have h2 := congrArg (tightenαExt M d₁ d₂) h
          rw [tightenαExt_invol M hne, tightenαExt_d2 M hne] at h2
          exact x.2.1 h2⟩
      invFun := fun x => ⟨tightenαExt M d₁ d₂ x.1, by
        constructor
        · intro h
          have h2 := congrArg (tightenαExt M d₁ d₂) h
          rw [tightenαExt_invol M hne, tightenαExt_d1 M hne] at h2
          exact x.2.2 h2
        · intro h
          have h2 := congrArg (tightenαExt M d₁ d₂) h
          rw [tightenαExt_invol M hne, tightenαExt_d2 M hne] at h2
          exact x.2.1 h2⟩
      left_inv := fun x => Subtype.ext (tightenαExt_invol M hne x.1)
      right_inv := fun x => Subtype.ext (tightenαExt_invol M hne x.1) }
  σ := firstReturn M.σ (fun x => x ≠ d₁ ∧ x ≠ d₂)
  α_invol x := Subtype.ext (tightenαExt_invol M hne x.1)
  α_ne_self x h := tightenαExt_ne_self M hne x.1 (congrArg Subtype.val h)
  src_σ x := dmSrcσPow M (returnTime M.σ (fun y => y ≠ d₁ ∧ y ≠ d₂) x) x.1
  σ_trans x y hsrc :=
    (firstReturn_sameOrbit_iff M.σ (fun z => z ≠ d₁ ∧ z ≠ d₂) x y).mpr (M.σ_trans x.1 y.1 hsrc)

lemma tightenMap_card_D (M : DartMap) {d₁ d₂ : M.D} (hne : d₁ ≠ d₂) :
    Fintype.card (tightenMap M d₁ d₂ hne).D + 2 = Fintype.card M.D := by
  change Fintype.card { x : M.D // x ≠ d₁ ∧ x ≠ d₂ } + 2 = Fintype.card M.D
  rw [Fintype.card_subtype]
  have hset : Finset.univ.filter (fun x : M.D => x ≠ d₁ ∧ x ≠ d₂) =
      (Finset.univ.erase d₁).erase d₂ := by
    ext x; simp [and_comm]
  rw [hset]
  have hmem : d₂ ∈ (Finset.univ : Finset M.D).erase d₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hc1 := Finset.card_erase_add_one hmem
  have hc2 := Finset.card_erase_add_one (Finset.mem_univ d₁)
  rw [Finset.card_univ] at hc2
  omega

lemma tightenMap_isPlanar (M : DartMap) {d₁ d₂ : M.D}
    (hσ : M.σ d₁ = d₂) (hne : d₁ ≠ d₂) (hP : M.IsPlanar) :
    (tightenMap M d₁ d₂ hne).IsPlanar := by
  have hα_mid : (tightenMid M d₁ d₂ hne).α d₁ = d₂ := tightenαExt_d1 M hne
  have hP_del : (deleteEdge (tightenMid M d₁ d₂ hne) d₁).IsPlanar :=
    deleteEdge_isPlanar (tightenMid M d₁ d₂ hne) d₁ (tightenMid_isPlanar M hσ hne hP)
  have hpred_iff : ∀ z : M.D,
      keepAfterEdge (tightenMid M d₁ d₂ hne) d₁ z ↔ (z ≠ d₁ ∧ z ≠ d₂) := by
    intro z
    change (z ≠ d₁ ∧ z ≠ (tightenMid M d₁ d₂ hne).α d₁) ↔ (z ≠ d₁ ∧ z ≠ d₂)
    rw [hα_mid]
  have hiso : DartMapIso (tightenMap M d₁ d₂ hne) (deleteEdge (tightenMid M d₁ d₂ hne) d₁) :=
    { eV := Equiv.refl M.V
      eD := Equiv.subtypeEquivRight (fun x => (hpred_iff x).symm)
      map_src := fun _ => rfl
      map_α := fun _ => rfl
      map_σ := fun x => by
        apply Subtype.ext
        have hstep := @firstReturn_eq_of_step (tightenMid M d₁ d₂ hne).D
          (tightenMid M d₁ d₂ hne).finD (tightenMid M d₁ d₂ hne).σ
          (keepAfterEdge (tightenMid M d₁ d₂ hne) d₁)
          (instDecidablePredKeepAfterEdge (tightenMid M d₁ d₂ hne) d₁)
          (Equiv.subtypeEquivRight (fun z => (hpred_iff z).symm) x)
          (returnTime M.σ (fun z => z ≠ d₁ ∧ z ≠ d₂) x)
          (returnTime_pos _ _ x)
          ((hpred_iff _).mpr (returnTime_mem _ _ x))
          (fun j hj0 hjlt => fun h => returnTime_min _ _ x hj0 hjlt ((hpred_iff _).mp h))
        exact hstep.symm }
  exact hiso.isPlanar_iff.mpr hP_del

/-- Intermediate dart map for merging two distinct vertices `M.src d₁ ≠ M.src (M.α d₁)`
    before deleting the self-loop `{d₁, M.α d₁}`. -/
def mergeMid (M : DartMap) (d₁ : M.D) (hsrc : M.src d₁ ≠ M.src (M.α d₁)) : DartMap where
  V := { v : M.V // v ≠ M.src (M.α d₁) }
  finV := inferInstance
  decV := inferInstance
  D := M.D
  finD := M.finD
  decD := M.decD
  src x := if h : M.src x = M.src (M.α d₁) then ⟨M.src d₁, hsrc⟩ else ⟨M.src x, h⟩
  α := M.α
  σ := M.σ * Equiv.swap d₁ (M.α d₁)
  α_invol := M.α_invol
  α_ne_self := M.α_ne_self
  src_σ x := by
    apply Subtype.ext
    simp only [apply_dite Subtype.val]
    by_cases hx1 : x = d₁
    · rw [hx1]
      have h1 : (M.σ * Equiv.swap d₁ (M.α d₁)) d₁ = M.σ (M.α d₁) := by simp
      rw [h1, M.src_σ]
      simp [hsrc]
    · by_cases hx2 : x = M.α d₁
      · rw [hx2]
        have h2 : (M.σ * Equiv.swap d₁ (M.α d₁)) (M.α d₁) = M.σ d₁ := by simp
        rw [h2, M.src_σ]
        simp [hsrc]
      · have h3 : (M.σ * Equiv.swap d₁ (M.α d₁)) x = M.σ x := by
          change M.σ (Equiv.swap d₁ (M.α d₁) x) = M.σ x
          rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        rw [h3, M.src_σ]
  σ_trans x y hxy := by
    have hdiff : ¬ SameOrbit M.σ d₁ (M.α d₁) := by
      rintro ⟨k, hk⟩
      apply hsrc
      rw [← hk, dmSrcσPow M]
    have hmerge := sameOrbit_mul_swap_diff M.σ hdiff
    have hval : (if M.src x = M.src (M.α d₁) then M.src d₁ else M.src x) =
        (if M.src y = M.src (M.α d₁) then M.src d₁ else M.src y) := by
      have h := congrArg Subtype.val hxy
      simpa [apply_dite Subtype.val] using h
    by_cases hx : M.src x = M.src d₁ ∨ M.src x = M.src (M.α d₁)
    · have hy : M.src y = M.src d₁ ∨ M.src y = M.src (M.α d₁) := by
        split_ifs at hval with h1 h2 h2
        · exact Or.inr h2
        · exact Or.inl hval.symm
        · exact Or.inr h2
        · rcases hx with hx1 | hx2
          · exact Or.inl (hval.symm.trans hx1)
          · exact absurd hx2 h1
      have hspec := mul_swap_sameOrbit_spec (M.σ * Equiv.swap d₁ (M.α d₁))
        (M.α_ne_self d₁).symm hmerge
      have hid : M.σ * Equiv.swap d₁ (M.α d₁) * Equiv.swap d₁ (M.α d₁) = M.σ := by
        simp [mul_assoc]
      rw [hid] at hspec
      have hsame_x : SameOrbit (M.σ * Equiv.swap d₁ (M.α d₁)) x d₁ := by
        rcases hx with hx1 | hx2
        · exact (hspec.2.1 x).mp (Or.inl (M.σ_trans x d₁ hx1))
        · exact (hspec.2.1 x).mp (Or.inr (M.σ_trans x (M.α d₁) hx2))
      have hsame_y : SameOrbit (M.σ * Equiv.swap d₁ (M.α d₁)) y d₁ := by
        rcases hy with hy1 | hy2
        · exact (hspec.2.1 y).mp (Or.inl (M.σ_trans y d₁ hy1))
        · exact (hspec.2.1 y).mp (Or.inr (M.σ_trans y (M.α d₁) hy2))
      exact sameOrbit_trans hsame_x (sameOrbit_symm hsame_y)
    · push Not at hx
      have hy2 : M.src y ≠ M.src (M.α d₁) := by
        intro hy2
        simp only [hx.2, hy2, ↓reduceIte] at hval
        exact hx.1 hval
      simp only [hx.2, hy2, ↓reduceIte] at hval
      have hxa : ¬ SameOrbit M.σ x d₁ := by
        rintro ⟨k, hk⟩; exact hx.1 (by rw [← hk, dmSrcσPow M])
      have hxb : ¬ SameOrbit M.σ x (M.α d₁) := by
        rintro ⟨k, hk⟩; exact hx.2 (by rw [← hk, dmSrcσPow M])
      exact (sameOrbit_mul_swap_outside M.σ hxa hxb).mpr (M.σ_trans x y hval)

/-- Merge two distinct vertices `M.src d₁ ≠ M.src (M.α d₁)` by contracting and deleting `{d₁, M.α d₁}`. -/
def mergeMap (M : DartMap) (d₁ : M.D) (hsrc : M.src d₁ ≠ M.src (M.α d₁)) : DartMap :=
  deleteEdge (mergeMid M d₁ hsrc) d₁

lemma mergeMap_card_D (M : DartMap) (d₁ : M.D) (hsrc : M.src d₁ ≠ M.src (M.α d₁)) :
    Fintype.card (mergeMap M d₁ hsrc).D + 2 = Fintype.card M.D :=
  deleteEdge_card_D (mergeMid M d₁ hsrc) d₁

lemma mergeMap_defect (M : DartMap) (d₁ : M.D) (hsrc : M.src d₁ ≠ M.src (M.α d₁)) :
    dmDefect (mergeMap M d₁ hsrc) = dmDefect M := by
  let M_mid := mergeMid M d₁ hsrc
  let M' := mergeMap M d₁ hsrc
  have hV : Fintype.card M'.V + 1 = Fintype.card M.V := by
    change Fintype.card { v : M.V // v ≠ M.src (M.α d₁) } + 1 = Fintype.card M.V
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun v : M.V => v ≠ M.src (M.α d₁)) =
        Finset.univ.erase (M.src (M.α d₁)) := by ext v; simp
    rw [hset]
    simpa using Finset.card_erase_add_one (Finset.mem_univ (M.src (M.α d₁)))
  have hE : M'.numEdges + 1 = M.numEdges := deleteEdge_numEdges M_mid d₁
  let φ_mid : Equiv.Perm M.D := M_mid.φ
  have hφ_mid : Equiv.swap d₁ (M.α d₁) * φ_mid = M.φ := by
    have h1 : φ_mid = M.α * (M.σ * Equiv.swap d₁ (M.α d₁))⁻¹ := rfl
    have h2 : M.α * Equiv.swap d₁ (M.α d₁) = Equiv.swap d₁ (M.α d₁) * M.α := by
      ext x
      by_cases hx1 : x = d₁
      · rw [hx1]; simp [M.α_invol]
      · by_cases hx2 : x = M.α d₁
        · rw [hx2]; simp [M.α_invol]
        · have hα1 : M.α x ≠ d₁ := fun h => hx2 (by rw [← M.α_invol x, h])
          have hα2 : M.α x ≠ M.α d₁ := fun h => hx1 (M.α.injective h)
          change M.α (Equiv.swap d₁ (M.α d₁) x) = Equiv.swap d₁ (M.α d₁) (M.α x)
          rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hα1 hα2]
    rw [h1, mul_inv_rev, Equiv.swap_inv, ← mul_assoc, ← mul_assoc,
      show Equiv.swap d₁ (M.α d₁) * M.α = M.α * Equiv.swap d₁ (M.α d₁) from h2.symm,
      mul_assoc M.α, Equiv.swap_mul_self, mul_one]
    rfl
  have hsrc_mid_val : ∀ d : M.D, (M_mid.src d).1 =
      if M.src d = M.src (M.α d₁) then M.src d₁ else M.src d := by
    intro d
    change (if h : M.src d = M.src (M.α d₁) then (⟨M.src d₁, hsrc⟩ : { v : M.V // v ≠ M.src (M.α d₁) })
      else ⟨M.src d, h⟩).1 = _
    simp only [apply_dite Subtype.val, dite_eq_ite]
  have hIso_mid : M_mid.numIsolated = M.numIsolated := by
    unfold DartMap.numIsolated
    refine Finset.card_bij (fun (v : { w : M.V // w ≠ M.src (M.α d₁) }) _ => v.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      intro d hd
      apply hv d
      apply Subtype.ext
      rw [hsrc_mid_val d]
      simp only [hd, v.2, ↓reduceIte]
    · intro v1 _ v2 _ h; exact Subtype.ext h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hwne : w ≠ M.src (M.α d₁) := fun heq => hw (M.α d₁) heq.symm
      refine ⟨⟨w, hwne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      intro d hd
      have hval : (M_mid.src d).1 = w := congrArg Subtype.val hd
      rw [hsrc_mid_val d] at hval
      split_ifs at hval with h
      · exact hw d₁ hval
      · exact hw d hval
  have hF : M'.numFaces = M.numFaces := by
    have h := deleteEdge_numFaces_eq M_mid d₁
    change M'.numFaces = numOrbits (Equiv.swap d₁ (M.α d₁) * φ_mid) + M_mid.numIsolated at h
    rw [h, hφ_mid, hIso_mid]
    rfl
  let collapse : M.V → M'.V := fun v =>
    if h : v = M.src (M.α d₁) then ⟨M.src d₁, hsrc⟩ else ⟨v, h⟩
  have hcoll_same : ∀ u v : M.V, M.SameComp u v → M'.SameComp (collapse u) (collapse v) := by
    intro u v huv
    induction huv with
    | refl => exact dmSameCompRefl M' _
    | tail _ hstep ih =>
      rcases hstep with ⟨d, rfl, rfl⟩
      refine dmSameCompTrans M' ih ?_
      by_cases hkeep : keepAfterEdge M_mid d₁ d
      · exact Relation.ReflTransGen.single ⟨⟨d, hkeep⟩, rfl, rfl⟩
      · unfold keepAfterEdge at hkeep
        push Not at hkeep
        by_cases hd1 : d = d₁
        · rw [hd1]
          have : collapse (M.src d₁) = collapse (M.src (M.α d₁)) := by
            apply Subtype.ext
            simp only [collapse, hsrc, ↓reduceDIte]
          rw [this]; exact dmSameCompRefl M' _
        · have hd2 : d = M.α d₁ := hkeep hd1
          rw [hd2, M.α_invol]
          have : collapse (M.src (M.α d₁)) = collapse (M.src d₁) := by
            apply Subtype.ext
            simp only [collapse, hsrc, ↓reduceDIte]
          rw [this]; exact dmSameCompRefl M' _
  have hlift_same : ∀ u v : M'.V, M'.SameComp u v → M.SameComp u.1 v.1 := by
    intro u v huv
    induction huv with
    | refl => exact dmSameCompRefl M _
    | tail _ hstep ih =>
      rcases hstep with ⟨d, rfl, rfl⟩
      refine dmSameCompTrans M ih ?_
      have hsrc_same : ∀ x : M.D, M.SameComp (M_mid.src x).1 (M.src x) := by
        intro x
        rw [hsrc_mid_val x]
        split_ifs with hx
        · rw [hx]; exact dmSameCompSrcα M d₁
        · exact dmSameCompRefl M _
      exact dmSameCompTrans M (hsrc_same d.1)
        (dmSameCompTrans M (dmSameCompSrcα M d.1) (dmSameCompSymm M (hsrc_same (M.α d.1))))
  have hC : M'.numComponents = M.numComponents := by
    unfold DartMap.numComponents
    refine Nat.card_congr ?_
    refine
      { toFun := Quot.lift (fun v => Quot.mk M.SameComp v.1)
          (fun u v h => Quot.sound (hlift_same u v h))
        invFun := Quot.lift (fun v => Quot.mk M'.SameComp (collapse v))
          (fun u v h => Quot.sound (hcoll_same u v h))
        left_inv := fun q => by
          induction q using Quot.ind with
          | _ v =>
            have hcv : collapse v.1 = v := by
              apply Subtype.ext
              simp only [collapse, v.2, ↓reduceDIte]
            change Quot.mk M'.SameComp (collapse v.1) = Quot.mk M'.SameComp v
            rw [hcv]
        right_inv := fun q => by
          induction q using Quot.ind with
          | _ v =>
            change Quot.mk M.SameComp (collapse v).1 = Quot.mk M.SameComp v
            rw [dmQuotSameCompIff M]
            by_cases hv : v = M.src (M.α d₁)
            · simp only [collapse, hv, ↓reduceDIte]
              exact dmSameCompSrcα M d₁
            · simp only [collapse, hv, ↓reduceDIte]
              exact dmSameCompRefl M _ }
  change 2 * (M'.numComponents : ℤ) - ((Fintype.card M'.V : ℤ) - (M'.numEdges : ℤ) + (M'.numFaces : ℤ)) =
    2 * (M.numComponents : ℤ) - ((Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ))
  omega

lemma mergeMap_isPlanar (M : DartMap) (d₁ : M.D) (hsrc : M.src d₁ ≠ M.src (M.α d₁))
    (hP : M.IsPlanar) : (mergeMap M d₁ hsrc).IsPlanar := by
  rw [dmIsPlanarIffDefectZero] at hP ⊢
  rw [mergeMap_defect, hP]

/-- Vertex assignment for `splitMid`, separating the two `M.σ * swap d₁ (M.α d₁)` orbits at `M.src d₁`. -/
noncomputable def splitMidSrc (M : DartMap) (d₁ : M.D) (x : M.D) :
    { v : M.V // v ≠ M.src d₁ } ⊕ Bool :=
  if h : M.src x = M.src d₁ then
    @ite _ (SameOrbit (M.σ * Equiv.swap d₁ (M.α d₁)) x d₁) (Classical.propDecidable _)
      (Sum.inr false) (Sum.inr true)
  else Sum.inl ⟨M.src x, h⟩

/-- Intermediate dart map for splitting a vertex `M.src d₁ = M.src (M.α d₁)` into two vertices
    before deleting `{d₁, M.α d₁}`. -/
noncomputable def splitMid (M : DartMap) (d₁ : M.D) (hsrc : M.src d₁ = M.src (M.α d₁)) : DartMap where
  V := { v : M.V // v ≠ M.src d₁ } ⊕ Bool
  finV := inferInstance
  decV := inferInstance
  D := M.D
  finD := M.finD
  decD := M.decD
  src := splitMidSrc M d₁
  α := M.α
  σ := M.σ * Equiv.swap d₁ (M.α d₁)
  α_invol := M.α_invol
  α_ne_self := M.α_ne_self
  src_σ x := by
    classical
    let σ' : Equiv.Perm M.D := M.σ * Equiv.swap d₁ (M.α d₁)
    have hsrc_σ' : M.src (σ' x) = M.src x := by
      by_cases hx1 : x = d₁
      · rw [hx1]
        have h : σ' d₁ = M.σ (M.α d₁) := by simp [σ']
        rw [h, M.src_σ, ← hsrc]
      · by_cases hx2 : x = M.α d₁
        · rw [hx2]
          have h : σ' (M.α d₁) = M.σ d₁ := by simp [σ']
          rw [h, M.src_σ, hsrc]
        · have h : σ' x = M.σ x := by
            change M.σ (Equiv.swap d₁ (M.α d₁) x) = M.σ x
            rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
          rw [h, M.src_σ]
    unfold splitMidSrc
    by_cases hx : M.src x = M.src d₁
    · have hx' : M.src (σ' x) = M.src d₁ := hsrc_σ'.trans hx
      change (if h : M.src (σ' x) = M.src d₁ then _ else _) =
        (if h : M.src x = M.src d₁ then _ else _)
      simp only [hx, hx', ↓reduceDIte]
      have horb : SameOrbit (M.σ * Equiv.swap d₁ (M.α d₁)) ((M.σ * Equiv.swap d₁ (M.α d₁)) x) d₁ ↔
          SameOrbit (M.σ * Equiv.swap d₁ (M.α d₁)) x d₁ :=
        sameOrbit_apply_left (M.σ * Equiv.swap d₁ (M.α d₁)) x d₁
      by_cases h1 : SameOrbit (M.σ * Equiv.swap d₁ (M.α d₁)) x d₁
      · have h2 : SameOrbit (M.σ * Equiv.swap d₁ (M.α d₁)) ((M.σ * Equiv.swap d₁ (M.α d₁)) x) d₁ :=
          horb.mpr h1
        simp only [h1, h2, ↓reduceIte]
      · have h2 : ¬ SameOrbit (M.σ * Equiv.swap d₁ (M.α d₁)) ((M.σ * Equiv.swap d₁ (M.α d₁)) x) d₁ :=
          fun h => h1 (horb.mp h)
        simp only [h1, h2, ↓reduceIte]
    · have hx' : M.src (σ' x) ≠ M.src d₁ := fun h => hx (hsrc_σ'.symm.trans h)
      change (if h : M.src (σ' x) = M.src d₁ then _ else _) =
        (if h : M.src x = M.src d₁ then _ else _)
      simp only [hx, hx', ↓reduceDIte]
      congr 1
      exact Subtype.ext hsrc_σ'
  σ_trans x y hxy := by
    let σ' : Equiv.Perm M.D := M.σ * Equiv.swap d₁ (M.α d₁)
    have hspec := mul_swap_sameOrbit_spec M.σ (M.α_ne_self d₁).symm (M.σ_trans d₁ (M.α d₁) hsrc)
    unfold splitMidSrc at hxy
    by_cases hx : M.src x = M.src d₁
    · have hy : M.src y = M.src d₁ := by
        by_contra hny
        simp only [hx, hny, ↓reduceDIte] at hxy
        split_ifs at hxy
      simp only [hx, hy, ↓reduceDIte] at hxy
      have horbx : SameOrbit σ' x d₁ ∨ SameOrbit σ' x (M.α d₁) :=
        (hspec.2.1 x).mpr (M.σ_trans x d₁ hx)
      have horby : SameOrbit σ' y d₁ ∨ SameOrbit σ' y (M.α d₁) :=
        (hspec.2.1 y).mpr (M.σ_trans y d₁ hy)
      split_ifs at hxy with h1 h2 h2
      · exact sameOrbit_trans h1 (sameOrbit_symm h2)
      · cases hxy
      · cases hxy
      · exact sameOrbit_trans (horbx.resolve_left h1) (sameOrbit_symm (horby.resolve_left h2))
    · have hy : M.src y ≠ M.src d₁ := by
        intro hy
        simp only [hx, hy, ↓reduceDIte] at hxy
        split_ifs at hxy
      simp only [hx, hy, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hxy
      have hnot : ¬ SameOrbit M.σ x d₁ := by
        rintro ⟨k, hk⟩; exact hx (by rw [← hk, dmSrcσPow M])
      exact (hspec.2.2 x hnot y).mpr (M.σ_trans x y hxy)

/-- Split vertex `M.src d₁ = M.src (M.α d₁)` along `{d₁, M.α d₁}` and delete `{d₁, M.α d₁}`. -/
noncomputable def splitMap (M : DartMap) (d₁ : M.D) (hsrc : M.src d₁ = M.src (M.α d₁)) : DartMap :=
  deleteEdge (splitMid M d₁ hsrc) d₁

lemma splitMap_card_D (M : DartMap) (d₁ : M.D) (hsrc : M.src d₁ = M.src (M.α d₁)) :
    Fintype.card (splitMap M d₁ hsrc).D + 2 = Fintype.card M.D :=
  deleteEdge_card_D (splitMid M d₁ hsrc) d₁

lemma splitMap_isPlanar (M : DartMap) (d₁ : M.D) (hsrc : M.src d₁ = M.src (M.α d₁))
    (hP : M.IsPlanar) : (splitMap M d₁ hsrc).IsPlanar := by
  classical
  let M_mid := splitMid M d₁ hsrc
  let M' := splitMap M d₁ hsrc
  have hV : Fintype.card M'.V = Fintype.card M.V + 1 := by
    change Fintype.card ({ v : M.V // v ≠ M.src d₁ } ⊕ Bool) = Fintype.card M.V + 1
    rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_subtype]
    have hset : Finset.univ.filter (fun v : M.V => v ≠ M.src d₁) =
        Finset.univ.erase (M.src d₁) := by ext v; simp
    rw [hset]
    have h := Finset.card_erase_add_one (Finset.mem_univ (M.src d₁))
    rw [Finset.card_univ] at h
    omega
  have hE : M'.numEdges + 1 = M.numEdges := deleteEdge_numEdges M_mid d₁
  let φ_mid : Equiv.Perm M.D := M_mid.φ
  have hφ_mid : Equiv.swap d₁ (M.α d₁) * φ_mid = M.φ := by
    have h1 : φ_mid = M.α * (M.σ * Equiv.swap d₁ (M.α d₁))⁻¹ := rfl
    have h2 : M.α * Equiv.swap d₁ (M.α d₁) = Equiv.swap d₁ (M.α d₁) * M.α := by
      ext x
      by_cases hx1 : x = d₁
      · rw [hx1]; simp [M.α_invol]
      · by_cases hx2 : x = M.α d₁
        · rw [hx2]; simp [M.α_invol]
        · have hα1 : M.α x ≠ d₁ := fun h => hx2 (by rw [← M.α_invol x, h])
          have hα2 : M.α x ≠ M.α d₁ := fun h => hx1 (M.α.injective h)
          change M.α (Equiv.swap d₁ (M.α d₁) x) = Equiv.swap d₁ (M.α d₁) (M.α x)
          rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hα1 hα2]
    rw [h1, mul_inv_rev, Equiv.swap_inv, ← mul_assoc, ← mul_assoc,
      show Equiv.swap d₁ (M.α d₁) * M.α = M.α * Equiv.swap d₁ (M.α d₁) from h2.symm,
      mul_assoc M.α, Equiv.swap_mul_self, mul_one]
    rfl
  have hspec := mul_swap_sameOrbit_spec M.σ (M.α_ne_self d₁).symm (M.σ_trans d₁ (M.α d₁) hsrc)
  have hsrc_d1 : splitMidSrc M d₁ d₁ = Sum.inr false := by
    unfold splitMidSrc
    simp [sameOrbit_refl]
  have hsrc_αd1 : splitMidSrc M d₁ (M.α d₁) = Sum.inr true := by
    unfold splitMidSrc
    simp only [hsrc.symm, ↓reduceDIte]
    have hnot : ¬ SameOrbit (M.σ * Equiv.swap d₁ (M.α d₁)) (M.α d₁) d₁ :=
      fun h => hspec.1 (sameOrbit_symm h)
    simp only [hnot, ↓reduceIte]
  have hIso_mid : M_mid.numIsolated = M.numIsolated := by
    unfold DartMap.numIsolated
    refine Finset.card_bij
      (fun (v : { w : M.V // w ≠ M.src d₁ } ⊕ Bool) _ =>
        match v with
        | Sum.inl w => w.1
        | Sum.inr _ => M.src d₁) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      cases v with
      | inr b =>
        cases b
        · exact (hv d₁ hsrc_d1).elim
        · exact (hv (M.α d₁) hsrc_αd1).elim
      | inl w =>
        intro d hd
        apply hv d
        change splitMidSrc M d₁ d = Sum.inl w
        unfold splitMidSrc
        have hne : M.src d ≠ M.src d₁ := by rw [hd]; exact w.2
        simp only [hne, ↓reduceDIte]
        congr 1
        exact Subtype.ext hd
    · intro v1 hv1 v2 hv2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      cases v1 with
      | inr b =>
        cases b
        · exact (hv1 d₁ hsrc_d1).elim
        · exact (hv1 (M.α d₁) hsrc_αd1).elim
      | inl w1 =>
        cases v2 with
        | inr b =>
          cases b
          · exact (hv2 d₁ hsrc_d1).elim
          · exact (hv2 (M.α d₁) hsrc_αd1).elim
        | inl w2 =>
          exact congrArg Sum.inl (Subtype.ext heq)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hwne : w ≠ M.src d₁ := fun heq => hw d₁ heq.symm
      refine ⟨Sum.inl ⟨w, hwne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      intro d hd
      change splitMidSrc M d₁ d = Sum.inl ⟨w, hwne⟩ at hd
      unfold splitMidSrc at hd
      by_cases h : M.src d = M.src d₁
      · simp only [h, ↓reduceDIte] at hd
        split_ifs at hd
      · simp only [h, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hd
        exact hw d hd
  have hF : M'.numFaces = M.numFaces := by
    have h := deleteEdge_numFaces_eq M_mid d₁
    change M'.numFaces = numOrbits (Equiv.swap d₁ (M.α d₁) * φ_mid) + M_mid.numIsolated at h
    rw [h, hφ_mid, hIso_mid]
    rfl
  let unsplit : M'.V → M.V := fun v => match v with
    | Sum.inl w => w.1
    | Sum.inr _ => M.src d₁
  have hunsplit_src : ∀ d : M.D, unsplit (splitMidSrc M d₁ d) = M.src d := by
    intro d
    unfold splitMidSrc
    by_cases h : M.src d = M.src d₁
    · simp only [h, ↓reduceDIte]
      split_ifs <;> rfl
    · simp only [h, ↓reduceDIte]
      rfl
  let R₂ : M'.V → M'.V → Prop := fun u v => M.SameComp (unsplit u) (unsplit v)
  have hEq₂ : Equivalence R₂ :=
    { refl := fun u => dmSameCompRefl M (unsplit u)
      symm := fun h => dmSameCompSymm M h
      trans := fun h1 h2 => dmSameCompTrans M h1 h2 }
  have hsub : ∀ u v : M'.V, M'.SameComp u v → R₂ u v := by
    intro u v huv
    induction huv with
    | refl => exact dmSameCompRefl M _
    | tail _ hstep ih =>
      rcases hstep with ⟨d, rfl, rfl⟩
      refine dmSameCompTrans M ih ?_
      change M.SameComp (unsplit (splitMidSrc M d₁ d.1)) (unsplit (splitMidSrc M d₁ (M.α d.1)))
      rw [hunsplit_src d.1, hunsplit_src (M.α d.1)]
      exact dmSameCompSrcα M d.1
  have hcombine : ∀ {a b c : M'.V},
      (M'.SameComp a b ∨ (M'.SameComp a (Sum.inr false) ∧ M'.SameComp b (Sum.inr true)) ∨
        (M'.SameComp a (Sum.inr true) ∧ M'.SameComp b (Sum.inr false))) →
      (M'.SameComp b c ∨ (M'.SameComp b (Sum.inr false) ∧ M'.SameComp c (Sum.inr true)) ∨
        (M'.SameComp b (Sum.inr true) ∧ M'.SameComp c (Sum.inr false))) →
      (M'.SameComp a c ∨ (M'.SameComp a (Sum.inr false) ∧ M'.SameComp c (Sum.inr true)) ∨
        (M'.SameComp a (Sum.inr true) ∧ M'.SameComp c (Sum.inr false))) := by
    intro a b c hab hbc
    rcases hab with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hbc with k1 | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Or.inl (dmSameCompTrans M' h1 k1)
    · exact Or.inr (Or.inl ⟨dmSameCompTrans M' h1 k1, k2⟩)
    · exact Or.inr (Or.inr ⟨dmSameCompTrans M' h1 k1, k2⟩)
    · exact Or.inr (Or.inl ⟨h1, dmSameCompTrans M' (dmSameCompSymm M' k1) h2⟩)
    · exact Or.inr (Or.inl ⟨h1, k2⟩)
    · exact Or.inl (dmSameCompTrans M' h1 (dmSameCompSymm M' k2))
    · exact Or.inr (Or.inr ⟨h1, dmSameCompTrans M' (dmSameCompSymm M' k1) h2⟩)
    · exact Or.inl (dmSameCompTrans M' h1 (dmSameCompSymm M' k2))
    · exact Or.inr (Or.inr ⟨h1, k2⟩)
  have hsame_unsplit : ∀ {u' v' : M'.V}, unsplit u' = unsplit v' →
      M'.SameComp u' v' ∨ (M'.SameComp u' (Sum.inr false) ∧ M'.SameComp v' (Sum.inr true)) ∨
        (M'.SameComp u' (Sum.inr true) ∧ M'.SameComp v' (Sum.inr false)) := by
    intro u' v' h
    cases u' with
    | inl wu =>
      cases v' with
      | inl wv =>
        have : wu = wv := Subtype.ext h
        rw [this]; exact Or.inl (dmSameCompRefl M' _)
      | inr bv => exact (wu.2 h).elim
    | inr bu =>
      cases v' with
      | inl wv => exact (wv.2 h.symm).elim
      | inr bv =>
        cases bu <;> cases bv
        · exact Or.inl (dmSameCompRefl M' _)
        · exact Or.inr (Or.inl ⟨dmSameCompRefl M' _, dmSameCompRefl M' _⟩)
        · exact Or.inr (Or.inr ⟨dmSameCompRefl M' _, dmSameCompRefl M' _⟩)
        · exact Or.inl (dmSameCompRefl M' _)
  have hchar : ∀ u v : M'.V, R₂ u v →
      M'.SameComp u v ∨ (M'.SameComp u (Sum.inr false) ∧ M'.SameComp v (Sum.inr true)) ∨
        (M'.SameComp u (Sum.inr true) ∧ M'.SameComp v (Sum.inr false)) := by
    intro u v huv
    have hlift_path : ∀ a b : M.V, M.SameComp a b →
        ∀ u' v' : M'.V, unsplit u' = a → unsplit v' = b →
          M'.SameComp u' v' ∨
            (M'.SameComp u' (Sum.inr false) ∧ M'.SameComp v' (Sum.inr true)) ∨
            (M'.SameComp u' (Sum.inr true) ∧ M'.SameComp v' (Sum.inr false)) := by
      intro a b hab
      induction hab with
      | refl =>
        intro u' v' hu' hv'
        exact hsame_unsplit (hu'.trans hv'.symm)
      | @tail x y _ hxy ih =>
        intro u' v' hu' hv'
        rcases hxy with ⟨d, rfl, rfl⟩
        have h1 := ih u' (splitMidSrc M d₁ d) hu' (hunsplit_src d)
        have hstep_same : M'.SameComp (splitMidSrc M d₁ d) (splitMidSrc M d₁ (M.α d)) ∨
            (M'.SameComp (splitMidSrc M d₁ d) (Sum.inr false) ∧
              M'.SameComp (splitMidSrc M d₁ (M.α d)) (Sum.inr true)) ∨
            (M'.SameComp (splitMidSrc M d₁ d) (Sum.inr true) ∧
              M'.SameComp (splitMidSrc M d₁ (M.α d)) (Sum.inr false)) := by
          by_cases hkeep : keepAfterEdge M_mid d₁ d
          · exact Or.inl (Relation.ReflTransGen.single ⟨⟨d, hkeep⟩, rfl, rfl⟩)
          · unfold keepAfterEdge at hkeep
            push Not at hkeep
            by_cases hd1 : d = d₁
            · rw [hd1, hsrc_d1, hsrc_αd1]
              exact Or.inr (Or.inl ⟨dmSameCompRefl M' _, dmSameCompRefl M' _⟩)
            · have hd2 : d = M.α d₁ := hkeep hd1
              rw [hd2, M.α_invol, hsrc_d1, hsrc_αd1]
              exact Or.inr (Or.inr ⟨dmSameCompRefl M' _, dmSameCompRefl M' _⟩)
        have htail := hsame_unsplit ((hunsplit_src (M.α d)).trans hv'.symm)
        exact hcombine (hcombine h1 hstep_same) htail
    exact hlift_path (unsplit u) (unsplit v) huv u v rfl rfl
  have hR2_card : Nat.card (Quot R₂) = M.numComponents := by
    unfold DartMap.numComponents
    refine Nat.card_congr ?_
    refine
      { toFun := Quot.lift (fun v => Quot.mk M.SameComp (unsplit v))
          (fun _ _ h => Quot.sound h)
        invFun := Quot.lift (fun v =>
            if h : v = M.src d₁ then Quot.mk R₂ (Sum.inr false)
            else Quot.mk R₂ (Sum.inl ⟨v, h⟩)) ?_
        left_inv := fun q => by
          induction q using Quot.ind with
          | _ v =>
            cases v with
            | inl w =>
              rcases w with ⟨v₀, hv₀⟩
              simp only [unsplit, hv₀, ↓reduceDIte]
            | inr b =>
              simp only [unsplit, ↓reduceDIte]
              exact Quot.sound (dmSameCompRefl M _)
        right_inv := fun q => by
          induction q using Quot.ind with
          | _ v =>
            by_cases h : v = M.src d₁
            · rw [h]; simp [unsplit]
            · simp [h, unsplit] }
    · intro x y hxy
      split_ifs with hx hy hy
      · rfl
      · apply Quot.sound; change M.SameComp (M.src d₁) y; rwa [← hx]
      · apply Quot.sound; change M.SameComp x (M.src d₁); rwa [← hy]
      · apply Quot.sound; exact hxy
  have hmerge := nat_card_quot_merge_two (dmSameCompEquiv M') hEq₂
    (Sum.inr false) (Sum.inr true) hsub (dmSameCompRefl M _) hchar
  have hCle : M'.numComponents ≤ M.numComponents + 1 := by
    unfold DartMap.numComponents at hR2_card ⊢
    by_cases hft : M'.SameComp (Sum.inr false) (Sum.inr true)
    · have h1 := hmerge.1 hft
      omega
    · have h2 := hmerge.2 hft
      omega
  have hle := dartMap_euler_le M'
  unfold DartMap.IsPlanar at hP ⊢
  change (Fintype.card M'.V : ℤ) - (M'.numEdges : ℤ) + (M'.numFaces : ℤ) =
    2 * (M'.numComponents : ℤ)
  omega

end PureSurgeries

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps
