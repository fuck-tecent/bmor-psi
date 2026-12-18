import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps.VanKampenBase

/-!
# Algebraic van Kampen Disk Theorem

Completes the capped planar picture constructors (`cappedPairOnly`, `cappedInsertPair`,
`cappedDeletePair`, `cappedWrapLetter`) and proves `van_kampen_capped`: every word
`w` with `evalWord Γ w = 1` in `ConeGroup Γ` admits a planar connected
`CappedPicture Γ w`.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section CappedPairOps

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Two-dart planar capped picture for `[l, invLetter l]`. -/
noncomputable def cappedPairOnly (Γ : LabeledGraph S V) (l : SignedLetter S) :
    CappedPicture Γ [l, invLetter l] := by
  let sw : Equiv.Perm Bool := Equiv.swap false true
  let M : DartMap :=
    { V := Unit
      finV := inferInstance
      decV := inferInstance
      D := Bool
      finD := inferInstance
      decD := inferInstance
      src := fun _ => ()
      α := sw
      σ := sw
      α_invol := fun b => by cases b <;> simp [sw]
      α_ne_self := fun b => by cases b <;> simp [sw]
      src_σ := fun _ => rfl
      σ_trans := fun b1 b2 _ => by
        cases b1 <;> cases b2
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simp [sw]⟩
        · exact ⟨1, by simp [sw]⟩
        · exact ⟨0, rfl⟩ }
  have hM_conn : M.numComponents = 1 := by
    unfold DartMap.numComponents
    have : Unique (Quot M.SameComp) :=
      ⟨⟨Quot.mk M.SameComp ()⟩, fun q => by
        induction q using Quot.ind with
        | _ u => cases u; rfl⟩
    exact Nat.card_unique
  have hM_planar : M.IsPlanar := by
    have hφ : M.φ = 1 := by
      ext b
      cases b <;> simp [M, DartMap.φ, sw]
    have hDF : M.numDartFaces = 2 := by
      change numOrbits M.φ = 2
      rw [hφ, numOrbits_one, Fintype.card_bool]
    have hIso : M.numIsolated = 0 := by
      unfold DartMap.numIsolated
      have hset : Finset.univ.filter (fun v : Unit => ∀ d : Bool, () ≠ v) = ∅ := by
        ext u; cases u; simp
      exact hset ▸ Finset.card_empty
    unfold DartMap.IsPlanar DartMap.numFaces DartMap.numEdges
    have hV : Fintype.card M.V = 1 := Fintype.card_unit
    have hD : Fintype.card M.D = 2 := Fintype.card_bool
    rw [hV, hD, hDF, hIso, hM_conn]
    norm_num
  refine
    { map := M
      planar := hM_planar
      conn := hM_conn
      outer := ()
      outerDarts := fun i => if i.1 = 0 then false else true
      outerDarts_src := fun _ => rfl
      outerDarts_inj := fun i j h => by
        have hi : i.1 < 2 := i.2
        have hj : j.1 < 2 := j.2
        dsimp only at h
        by_cases h1 : i.1 = 0 <;> by_cases h2 : j.1 = 0 <;> simp only [h1, h2, ↓reduceIte] at h
        · exact Fin.ext (h1.trans h2.symm)
        · cases h
        · cases h
        · apply Fin.ext; omega
      outerDarts_surj := fun b _ => by
        cases b
        · exact ⟨⟨0, by simp⟩, rfl⟩
        · exact ⟨⟨1, by simp⟩, rfl⟩
      outerDarts_σ := fun i => by
        have hi : i.1 < 2 := i.2
        by_cases h0 : i.1 = 0
        · simp [h0, M, sw]
        · have h1 : i.1 = 1 := by omega
          simp [h1, M, sw]
      letter := fun b => if b then invLetter l else l
      outer_letter := fun i => by
        have hi : i.1 < 2 := i.2
        by_cases h0 : i.1 = 0
        · simp [h0]
        · have h1 : i.1 = 1 := by omega
          simp [h1]
      edge := fun _ h => (h rfl).elim
      edge_letter := fun _ h => (h rfl).elim
      follow_σ_inner := fun _ h => (h rfl).elim
      g := fun b => if b then evalLetter Γ l else 1
      g_base := fun _ => rfl
      g_σ := fun b => by
        cases b
        · simp [M, sw]
        · simp [M, sw, evalLetter_mul_inv]
      match_α_letter := fun b => by
        cases b <;> simp [M, sw]
      match_α_g := fun b => by
        cases b
        · simp [M, sw]
        · simp [M, sw, evalLetter_mul_inv] }

/-- Insert a cancelling pair `[l, invLetter l]` into the outer word of a capped picture. -/
noncomputable def cappedInsertPair {Γ : LabeledGraph S V} {w₁ w₂ : List (SignedLetter S)}
    (C : CappedPicture Γ (w₁ ++ w₂)) (l : SignedLetter S) :
    CappedPicture Γ (w₁ ++ [l, invLetter l] ++ w₂) := by
  by_cases hm0 : (w₁ ++ w₂).length = 0
  · have hnil : w₁ ++ w₂ = [] := List.eq_nil_of_length_eq_zero hm0
    have h1 : w₁ = [] := (List.append_eq_nil_iff.mp hnil).1
    have h2 : w₂ = [] := (List.append_eq_nil_iff.mp hnil).2
    exact (cappedPairOnly Γ l).cast (by simp [h1, h2])
  · have hm : 0 < (w₁ ++ w₂).length := Nat.pos_of_ne_zero hm0
    let m := (w₁ ++ w₂).length
    let k := w₁.length
    have hkm : k ≤ m := by simp [m, k]
    let sw : Equiv.Perm Bool := Equiv.swap false true
    let a : C.map.D := C.outerDarts ⟨(k + m - 1) % m, Nat.mod_lt _ hm⟩
    have hσa : C.map.σ a = C.outerDarts ⟨k % m, Nat.mod_lt _ hm⟩ := by
      have h := C.outerDarts_σ ⟨(k + m - 1) % m, Nat.mod_lt _ hm⟩
      rw [h]
      congr 1
      apply Fin.ext
      change ((k + m - 1) % m + 1) % m = k % m
      rw [Nat.mod_add_mod]
      have h1 : k + m - 1 + 1 = k + m := by omega
      rw [h1, Nat.add_mod_right]
    let αNew : Equiv.Perm (C.map.D ⊕ Bool) := Equiv.Perm.sumCongr C.map.α sw
    let σBase : Equiv.Perm (C.map.D ⊕ Bool) := Equiv.Perm.sumCongr C.map.σ sw
    let σNew : Equiv.Perm (C.map.D ⊕ Bool) := σBase * Equiv.swap (Sum.inl a) (Sum.inr true)
    have hpow_base_l : ∀ (n : ℕ) (x : C.map.D), (σBase ^ n) (Sum.inl x) = Sum.inl ((C.map.σ ^ n) x) := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inl,
          pow_succ', Equiv.Perm.mul_apply]
    have hpow_base_r : ∀ (n : ℕ) (b : Bool), (σBase ^ n) (Sum.inr b) = Sum.inr ((sw ^ n) b) := by
      intro n
      induction n with
      | zero => intro b; rfl
      | succ n ih =>
        intro b
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inr,
          pow_succ', Equiv.Perm.mul_apply]
    have hdiff_σ : ¬ SameOrbit σBase (Sum.inl a) (Sum.inr true) := by
      rintro ⟨n, hn⟩
      rw [hpow_base_l] at hn
      cases hn
    have hmerge_σ := sameOrbit_mul_swap_diff σBase hdiff_σ
    have hspec_σ := mul_swap_sameOrbit_spec σNew (by simp) hmerge_σ
    have hid_σ : σNew * Equiv.swap (Sum.inl a) (Sum.inr true) = σBase := by
      simp [σNew, mul_assoc]
    rw [hid_σ] at hspec_σ
    let srcNew : C.map.D ⊕ Bool → C.map.V := fun d => match d with
      | Sum.inl x => C.map.src x
      | Sum.inr _ => C.outer
    let M : DartMap :=
      { V := C.map.V
        finV := C.map.finV
        decV := C.map.decV
        D := C.map.D ⊕ Bool
        finD := inferInstance
        decD := inferInstance
        src := srcNew
        α := αNew
        σ := σNew
        α_invol := fun d => by
          cases d with
          | inl x => simp [αNew, C.map.α_invol]
          | inr b => cases b <;> simp [αNew, sw]
        α_ne_self := fun d h => by
          cases d with
          | inl x =>
            simp only [αNew, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h
            exact C.map.α_ne_self x h
          | inr b =>
            simp only [αNew, Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at h
            cases b <;> simp [sw] at h
        src_σ := fun d => by
          by_cases h1 : d = Sum.inl a
          · rw [h1]
            have hstep : σNew (Sum.inl a) = Sum.inr false := by simp [σNew, σBase, sw]
            rw [hstep]
            exact (C.outerDarts_src _).symm
          · by_cases h2 : d = Sum.inr true
            · rw [h2]
              have hstep : σNew (Sum.inr true) = Sum.inl (C.map.σ a) := by simp [σNew, σBase]
              rw [hstep]
              change C.map.src (C.map.σ a) = C.outer
              rw [C.map.src_σ]
              exact C.outerDarts_src _
            · have hstep : σNew d = σBase d := by
                change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) d) = σBase d
                rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              rw [hstep]
              cases d with
              | inl x => exact C.map.src_σ x
              | inr b => rfl
        σ_trans := fun x y hxy => by
          by_cases hxo : srcNew x = C.outer
          · have hyo : srcNew y = C.outer := hxy.symm.trans hxo
            have horb : ∀ z : C.map.D ⊕ Bool, srcNew z = C.outer → SameOrbit σNew z (Sum.inl a) := by
              intro z hz
              cases z with
              | inl x1 =>
                rcases C.map.σ_trans x1 a (hz.trans (C.outerDarts_src _).symm) with ⟨n, hn⟩
                exact (hspec_σ.2.1 _).mp (Or.inl ⟨n, by rw [hpow_base_l, hn]⟩)
              | inr b =>
                cases b
                · exact (hspec_σ.2.1 _).mp (Or.inr ⟨1, by simp [σBase, sw]⟩)
                · exact (hspec_σ.2.1 _).mp (Or.inr (sameOrbit_refl _ _))
            exact sameOrbit_trans (horb x hxo) (sameOrbit_symm (horb y hyo))
          · cases x with
            | inr b => exact (hxo rfl).elim
            | inl x1 =>
              cases y with
              | inr b => exact (hxo hxy).elim
              | inl y1 =>
                have hxa : ¬ SameOrbit σBase (Sum.inl x1) (Sum.inl a) := by
                  rintro ⟨n, hn⟩
                  rw [hpow_base_l] at hn
                  apply hxo
                  change C.map.src x1 = C.outer
                  rw [← dmSrcσPow C.map n x1, Sum.inl.inj hn]
                  exact C.outerDarts_src _
                have hxb : ¬ SameOrbit σBase (Sum.inl x1) (Sum.inr true) := by
                  rintro ⟨n, hn⟩
                  rw [hpow_base_l] at hn
                  cases hn
                rcases C.map.σ_trans x1 y1 hxy with ⟨n, hn⟩
                exact (sameOrbit_mul_swap_outside σBase hxa hxb).mpr ⟨n, by rw [hpow_base_l, hn]⟩ }
    have hM_conn : M.numComponents = 1 := by
      have hsame_C : ∀ u v : C.map.V, C.map.SameComp u v := by
        intro u v
        have : Finite (Quot C.map.SameComp) := Finite.of_surjective _ Quot.mk_surjective
        have := Fintype.ofFinite (Quot C.map.SameComp)
        have h1 : Fintype.card (Quot C.map.SameComp) = 1 := by
          have hc := C.conn
          unfold DartMap.numComponents at hc
          rwa [Nat.card_eq_fintype_card] at hc
        have hsub : Subsingleton (Quot C.map.SameComp) :=
          Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
        exact (dmQuotSameCompIff C.map).mp (Subsingleton.elim _ _)
      have hsub_M : ∀ u v : C.map.V, C.map.SameComp u v → M.SameComp u v := by
        intro u v huv
        induction huv with
        | refl => exact dmSameCompRefl M _
        | tail _ hstep ih =>
          rcases hstep with ⟨d, rfl, rfl⟩
          exact dmSameCompTrans M ih (Relation.ReflTransGen.single ⟨Sum.inl d, rfl, rfl⟩)
      unfold DartMap.numComponents
      have : Unique (Quot M.SameComp) :=
        ⟨⟨Quot.mk M.SameComp C.outer⟩, fun q => by
          induction q using Quot.ind with
          | _ v => exact Quot.sound (hsub_M v C.outer (hsame_C v C.outer))⟩
      exact Nat.card_unique
    have hM_E : M.numEdges = C.map.numEdges + 1 := by
      have h1 := dmTwoMulNumEdges M
      have h2 := dmTwoMulNumEdges C.map
      have hD : Fintype.card M.D = Fintype.card C.map.D + 2 := by
        change Fintype.card (C.map.D ⊕ Bool) = Fintype.card C.map.D + 2
        rw [Fintype.card_sum, Fintype.card_bool]
      omega
    have hM_DF : M.numDartFaces = C.map.numDartFaces + 1 := by
      change numOrbits M.φ = numOrbits C.map.φ + 1
      have hφ_eq : M.φ = Equiv.swap (Sum.inl (C.map.α a)) (Sum.inr false) *
          Equiv.Perm.sumCongr C.map.φ (1 : Equiv.Perm Bool) := by
        ext d
        change αNew (σNew⁻¹ d) = _
        have hinv : σNew⁻¹ = Equiv.swap (Sum.inl a) (Sum.inr true) * σBase⁻¹ := by
          simp [σNew, mul_inv_rev]
        rw [hinv]
        have hcomm : αNew * Equiv.swap (Sum.inl a) (Sum.inr true) =
            Equiv.swap (Sum.inl (C.map.α a)) (Sum.inr false) * αNew := by
          ext x
          by_cases hx1 : x = Sum.inl a
          · rw [hx1]; simp [αNew, sw]
          · by_cases hx2 : x = Sum.inr true
            · rw [hx2]; simp [αNew, sw]
            · have hα1 : αNew x ≠ Sum.inl (C.map.α a) := fun h => hx1 (αNew.injective h)
              have hα2 : αNew x ≠ Sum.inr false := fun h =>
                hx2 (αNew.injective (h.trans (by simp [αNew, sw])))
              change αNew (Equiv.swap (Sum.inl a) (Sum.inr true) x) =
                Equiv.swap (Sum.inl (C.map.α a)) (Sum.inr false) (αNew x)
              rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hα1 hα2]
        have hbase : αNew * σBase⁻¹ = Equiv.Perm.sumCongr C.map.φ (1 : Equiv.Perm Bool) := by
          ext x
          cases x with
          | inl d1 => rfl
          | inr b => cases b <;> simp [αNew, σBase, sw]
        have hfull : αNew * (Equiv.swap (Sum.inl a) (Sum.inr true) * σBase⁻¹) =
            Equiv.swap (Sum.inl (C.map.α a)) (Sum.inr false) *
              Equiv.Perm.sumCongr C.map.φ (1 : Equiv.Perm Bool) := by
          rw [← mul_assoc, hcomm, mul_assoc, hbase]
        exact congrArg (fun π : Equiv.Perm _ => π d) hfull
      rw [hφ_eq]
      have hdiff_φ : ¬ SameOrbit (Equiv.Perm.sumCongr C.map.φ (1 : Equiv.Perm Bool))
          (Sum.inl (C.map.α a)) (Sum.inr false) := by
        rintro ⟨n, hn⟩
        have hpow : ∀ t : ℕ, ((Equiv.Perm.sumCongr C.map.φ (1 : Equiv.Perm Bool)) ^ t)
            (Sum.inl (C.map.α a)) = Sum.inl ((C.map.φ ^ t) (C.map.α a)) := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inl,
              pow_succ', Equiv.Perm.mul_apply]
        rw [hpow] at hn
        cases hn
      have hsub := numOrbits_swap_mul_diff (Equiv.Perm.sumCongr C.map.φ (1 : Equiv.Perm Bool)) hdiff_φ
      rw [numOrbits_sumCongr, numOrbits_one, Fintype.card_bool] at hsub
      omega
    have hM_iso : M.numIsolated = C.map.numIsolated := by
      unfold DartMap.numIsolated
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h d; exact h (Sum.inl d)
      · intro h d
        cases d with
        | inl d1 => exact h d1
        | inr b =>
          intro hEq
          exact h a ((C.outerDarts_src _).trans hEq)
    have hM_planar : M.IsPlanar := by
      have hP := C.planar
      have hC := C.conn
      unfold DartMap.IsPlanar DartMap.numFaces at hP ⊢
      change (Fintype.card C.map.V : ℤ) - (M.numEdges : ℤ) +
        ((M.numDartFaces + M.numIsolated : ℕ) : ℤ) = 2 * (M.numComponents : ℤ)
      omega
    have hlen_new : (w₁ ++ [l, invLetter l] ++ w₂).length = m + 2 := by
      simp [m]; omega
    let g0 : ConeGroup Γ := C.g (C.map.σ a)
    refine
      { map := M
        planar := hM_planar
        conn := hM_conn
        outer := C.outer
        outerDarts := fun i =>
          if hi : i.1 < k then Sum.inl (C.outerDarts ⟨i.1, by omega⟩)
          else if h0 : i.1 = k then Sum.inr false
          else if h1 : i.1 = k + 1 then Sum.inr true
          else Sum.inl (C.outerDarts ⟨i.1 - 2, by omega⟩)
        outerDarts_src := fun i => by
          split_ifs <;> simp [M, srcNew, C.outerDarts_src]
        outerDarts_inj := fun i j h => by
          dsimp only at h
          split_ifs at h with hi1 hi2 hi3 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9
          all_goals
            try (cases h)
            try (apply Fin.ext; omega)
          · have h1 := congrArg Fin.val (C.outerDarts_inj (Sum.inl.inj h))
            dsimp only at h1; exact Fin.ext h1
          · have h1 := congrArg Fin.val (C.outerDarts_inj (Sum.inl.inj h))
            dsimp only at h1; apply Fin.ext; omega
          · have h1 := congrArg Fin.val (C.outerDarts_inj (Sum.inl.inj h))
            dsimp only at h1; apply Fin.ext; omega
          · have h1 := congrArg Fin.val (C.outerDarts_inj (Sum.inl.inj h))
            dsimp only at h1; apply Fin.ext; omega
        outerDarts_surj := fun d hd => by
          cases d with
          | inl d1 =>
            rcases C.outerDarts_surj d1 hd with ⟨j, rfl⟩
            by_cases hj : j.1 < k
            · refine ⟨⟨j.1, by omega⟩, ?_⟩
              simp [hj]
            · refine ⟨⟨j.1 + 2, by omega⟩, ?_⟩
              have hnot1 : ¬ j.1 + 2 < k := by omega
              have hnot2 : j.1 + 2 ≠ k := by omega
              have hnot3 : j.1 + 2 ≠ k + 1 := by omega
              simp only [hnot1, hnot2, hnot3, ↓reduceDIte]
              congr 2
          | inr b =>
            cases b
            · refine ⟨⟨k, by omega⟩, ?_⟩
              simp
            · refine ⟨⟨k + 1, by omega⟩, ?_⟩
              have hnot1 : ¬ k + 1 < k := by omega
              simp [hnot1]
        outerDarts_σ := fun i => by
          have hi_lt : i.1 < m + 2 := by omega
          by_cases hlt : i.1 < k
          · simp only [hlt, ↓reduceDIte]
            by_cases hnext : i.1 + 1 < k
            · have hnea : Sum.inl (C.outerDarts ⟨i.1, by omega⟩) ≠ (Sum.inl a : C.map.D ⊕ Bool) := by
                intro h
                have h1 := congrArg Fin.val (C.outerDarts_inj (Sum.inl.inj h))
                have hmod : (k + m - 1) % m = k - 1 := by
                  have : k + m - 1 = (k - 1) + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                dsimp only [a] at h1; omega
              have hstep : M.σ (Sum.inl (C.outerDarts ⟨i.1, by omega⟩)) =
                  Sum.inl (C.map.σ (C.outerDarts ⟨i.1, by omega⟩)) := by
                change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) _) = _
                rw [Equiv.swap_apply_of_ne_of_ne hnea (by simp)]; rfl
              rw [hstep, C.outerDarts_σ]
              have hmod1 : (i.1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = i.1 + 1 :=
                Nat.mod_eq_of_lt (by omega)
              simp only [hmod1, hnext, ↓reduceDIte]
              congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
            · have heq : i.1 = k - 1 := by omega
              have ha_eq : C.outerDarts ⟨i.1, by omega⟩ = a := by
                dsimp only [a]; congr 1; apply Fin.ext; dsimp only
                have h1 : k + m - 1 = (k - 1) + m := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
              rw [ha_eq]
              have hstep : M.σ (Sum.inl a) = Sum.inr false := by
                change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) (Sum.inl a)) = _
                simp [σBase, sw]
              rw [hstep]
              have hmod1 : (i.1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = k := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp only [hmod1, lt_self_iff_false, ↓reduceDIte]
          · by_cases h0 : i.1 = k
            · simp only [hlt, ↓reduceDIte]
              simp only [h0, ↓reduceDIte]
              have hstep : M.σ (Sum.inr false) = Sum.inr true := by
                change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) (Sum.inr false)) = _
                rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
                simp [σBase, sw]
              rw [hstep]
              have hmod1 : (k + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = k + 1 :=
                Nat.mod_eq_of_lt (by omega)
              have hn1 : ¬ k + 1 < k := by omega
              have hn2 : k + 1 ≠ k := by omega
              simp only [hmod1, hn1, hn2, ↓reduceDIte]
            · by_cases h1 : i.1 = k + 1
              · simp only [hlt, ↓reduceDIte]
                simp only [h0, ↓reduceDIte]
                simp only [h1, ↓reduceDIte]
                have hstep : M.σ (Sum.inr true) = Sum.inl (C.map.σ a) := by
                  change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) (Sum.inr true)) = _
                  simp [σBase]
                rw [hstep, hσa]
                by_cases hkm_lt : k < m
                · have hmod1 : (k + 1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = k + 2 :=
                    Nat.mod_eq_of_lt (by omega)
                  have hn1 : ¬ k + 2 < k := by omega
                  have hn2 : k + 2 ≠ k := by omega
                  have hn3 : k + 2 ≠ k + 1 := by omega
                  simp only [hmod1, hn1, hn2, hn3, ↓reduceDIte]
                  congr 2; apply Fin.ext; dsimp only
                  rw [Nat.mod_eq_of_lt hkm_lt]; omega
                · have hkm_eq : k = m := by omega
                  have hmod1 : (k + 1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = 0 := by
                    have : k + 1 + 1 = (w₁ ++ [l, invLetter l] ++ w₂).length := by omega
                    rw [this, Nat.mod_self]
                  have hkpos : 0 < k := by omega
                  simp only [hmod1, hkpos, ↓reduceDIte]
                  congr 2; apply Fin.ext; dsimp only
                  rw [hkm_eq, Nat.mod_self]
              · simp only [hlt, h0, h1, ↓reduceDIte]
                by_cases hlast : i.1 + 1 < m + 2
                · have hnea : Sum.inl (C.outerDarts ⟨i.1 - 2, by omega⟩) ≠ (Sum.inl a : C.map.D ⊕ Bool) := by
                    intro h
                    have h1' := congrArg Fin.val (C.outerDarts_inj (Sum.inl.inj h))
                    dsimp only [a] at h1'
                    by_cases hk0 : k = 0
                    · have hmod : (k + m - 1) % m = m - 1 := by
                        rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
                      omega
                    · have hmod : (k + m - 1) % m = k - 1 := by
                        have : k + m - 1 = (k - 1) + m := by omega
                        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      omega
                  have hstep : M.σ (Sum.inl (C.outerDarts ⟨i.1 - 2, by omega⟩)) =
                      Sum.inl (C.map.σ (C.outerDarts ⟨i.1 - 2, by omega⟩)) := by
                    change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) _) = _
                    rw [Equiv.swap_apply_of_ne_of_ne hnea (by simp)]; rfl
                  rw [hstep, C.outerDarts_σ]
                  have hmod1 : (i.1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = i.1 + 1 :=
                    Nat.mod_eq_of_lt (by omega)
                  have hn1 : ¬ i.1 + 1 < k := by omega
                  have hn2 : i.1 + 1 ≠ k := by omega
                  have hn3 : i.1 + 1 ≠ k + 1 := by omega
                  simp only [hmod1, hn1, hn2, hn3, ↓reduceDIte]
                  congr 2; apply Fin.ext
                  change (i.1 - 2 + 1) % m = i.1 + 1 - 2
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                · have hi_last : i.1 = m + 1 := by omega
                  by_cases hk0 : k = 0
                  · have ha_eq : C.outerDarts ⟨i.1 - 2, by omega⟩ = a := by
                      dsimp only [a]; congr 1; apply Fin.ext; dsimp only
                      rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                    rw [ha_eq]
                    have hstep : M.σ (Sum.inl a) = Sum.inr false := by
                      change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) (Sum.inl a)) = _
                      simp [σBase, sw]
                    rw [hstep]
                    have hmod1 : (i.1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = 0 := by
                      have : i.1 + 1 = (w₁ ++ [l, invLetter l] ++ w₂).length := by omega
                      rw [this, Nat.mod_self]
                    simp only [hmod1, hk0, lt_self_iff_false, ↓reduceDIte]
                  · have hnea : Sum.inl (C.outerDarts ⟨i.1 - 2, by omega⟩) ≠ (Sum.inl a : C.map.D ⊕ Bool) := by
                      intro h
                      have h1' := congrArg Fin.val (C.outerDarts_inj (Sum.inl.inj h))
                      have hmod : (k + m - 1) % m = k - 1 := by
                        have : k + m - 1 = (k - 1) + m := by omega
                        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      dsimp only [a] at h1'; omega
                    have hstep : M.σ (Sum.inl (C.outerDarts ⟨i.1 - 2, by omega⟩)) =
                        Sum.inl (C.map.σ (C.outerDarts ⟨i.1 - 2, by omega⟩)) := by
                      change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) _) = _
                      rw [Equiv.swap_apply_of_ne_of_ne hnea (by simp)]; rfl
                    rw [hstep, C.outerDarts_σ]
                    have hmod1 : (i.1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = 0 := by
                      have : i.1 + 1 = (w₁ ++ [l, invLetter l] ++ w₂).length := by omega
                      rw [this, Nat.mod_self]
                    have hkpos : 0 < k := by omega
                    simp only [hmod1, hkpos, ↓reduceDIte]
                    congr 2; apply Fin.ext; dsimp only
                    have : i.1 - 2 + 1 = m := by omega
                    rw [this, Nat.mod_self]
        letter := fun d => match d with
          | Sum.inl x => C.letter x
          | Sum.inr b => if b then invLetter l else l
        outer_letter := fun i => by
          have hm_len : m = w₁.length + w₂.length := List.length_append
          have hi_lt : i.1 < m + 2 := by omega
          by_cases hi : i.1 < k
          · simp only [hi, ↓reduceDIte, C.outer_letter]
            have h1 : (w₁ ++ w₂)[i.1]'(by omega) = w₁[i.1]'hi := List.getElem_append_left hi
            have h2 : (w₁ ++ [l, invLetter l] ++ w₂)[i.1]'i.2 = w₁[i.1]'hi := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi]
            rw [h1, h2]
          · by_cases h0 : i.1 = k
            · simp only [hi, ↓reduceDIte]
              simp only [h0, ↓reduceDIte]
              change l = (w₁ ++ [l, invLetter l] ++ w₂)[k]'(by omega)
              rw [List.getElem_append_left (by simp [k]), List.getElem_append_right (by omega)]
              simp [k]
            · by_cases h1 : i.1 = k + 1
              · simp only [hi, ↓reduceDIte]
                simp only [h0, ↓reduceDIte]
                simp only [h1, ↓reduceDIte]
                change invLetter l = (w₁ ++ [l, invLetter l] ++ w₂)[k + 1]'(by omega)
                rw [List.getElem_append_left (by simp [k]), List.getElem_append_right (by omega)]
                have hsub : k + 1 - w₁.length = 1 := by omega
                simp [hsub]
              · simp only [hi, h0, h1, ↓reduceDIte, C.outer_letter]
                have h1' : (w₁ ++ w₂)[i.1 - 2]'(by omega) = w₂[i.1 - 2 - k]'(by omega) := by
                  rw [List.getElem_append_right (by omega)]
                have h2' : (w₁ ++ [l, invLetter l] ++ w₂)[i.1]'i.2 =
                    w₂[i.1 - (k + 2)]'(by omega) := by
                  rw [List.getElem_append_right (by simp; omega)]
                  congr 1; simp [k]
                rw [h1', h2']
                congr 1; omega
        edge := fun d hd =>
          match d, hd with
          | Sum.inl x, hd => C.edge x hd
          | Sum.inr _, hd => (hd rfl).elim
        edge_letter := fun d hd => by
          cases d with
          | inl x => exact C.edge_letter x hd
          | inr _ => exact (hd rfl).elim
        follow_σ_inner := fun d hd => by
          cases d with
          | inr _ => exact (hd rfl).elim
          | inl x =>
            have hnea : Sum.inl x ≠ (Sum.inl a : C.map.D ⊕ Bool) := fun h =>
              hd (by rw [Sum.inl.inj h]; exact C.outerDarts_src _)
            have hstep : M.σ (Sum.inl x) = Sum.inl (C.map.σ x) := by
              change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) (Sum.inl x)) = _
              rw [Equiv.swap_apply_of_ne_of_ne hnea (by simp)]; rfl
            have haux : ∀ (y : M.D) (hy : M.src y ≠ C.outer), y = Sum.inl (C.map.σ x) →
                (match y, hy with
                  | Sum.inl z, hz => C.edge z hz
                  | Sum.inr _, hz => (hz rfl).elim).src = (C.edge x hd).dst := by
              rintro _ _ rfl
              exact C.follow_σ_inner x hd
            exact haux (M.σ (Sum.inl x)) _ hstep
        g := fun d => match d with
          | Sum.inl x => C.g x
          | Sum.inr b => if b then g0 * evalLetter Γ l else g0
        g_base := fun _ => by
          by_cases hk0 : 0 < k
          · simp only [hk0, ↓reduceDIte]
            exact C.g_base hm
          · have hk : k = 0 := by omega
            simp only [hk, lt_self_iff_false, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
            change C.g (C.map.σ a) = 1
            rw [hσa]
            have hmod : k % m = 0 := by rw [hk, Nat.zero_mod]
            have hidx : (⟨k % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hmod
            rw [hidx]
            exact C.g_base hm
        g_σ := fun d => by
          by_cases h1 : d = Sum.inl a
          · rw [h1]
            have hstep : M.σ (Sum.inl a) = Sum.inr false := by
              change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) (Sum.inl a)) = _
              simp [σBase, sw]
            rw [hstep]
            change C.g (C.map.σ a) = C.g a * evalLetter Γ (C.letter a)
            exact C.g_σ a
          · by_cases h2 : d = Sum.inr true
            · rw [h2]
              have hstep : M.σ (Sum.inr true) = Sum.inl (C.map.σ a) := by
                change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) (Sum.inr true)) = _
                simp [σBase]
              rw [hstep]
              change g0 = g0 * evalLetter Γ l * evalLetter Γ (invLetter l)
              rw [mul_assoc, evalLetter_mul_inv, mul_one]
            · by_cases h3 : d = Sum.inr false
              · rw [h3]
                have hstep : M.σ (Sum.inr false) = Sum.inr true := by
                  change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) (Sum.inr false)) = _
                  rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
                  simp [σBase, sw]
                rw [hstep]
                rfl
              · have hstep : M.σ d = σBase d := by
                  change σBase (Equiv.swap (Sum.inl a) (Sum.inr true) d) = σBase d
                  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                rw [hstep]
                cases d with
                | inl x => exact C.g_σ x
                | inr b => cases b <;> [exact (h3 rfl).elim; exact (h2 rfl).elim]
        match_α_letter := fun d => by
          cases d with
          | inl x => exact C.match_α_letter x
          | inr b => cases b <;> simp [M, αNew, sw]
        match_α_g := fun d => by
          cases d with
          | inl x => exact C.match_α_g x
          | inr b =>
            cases b
            · simp [M, αNew, sw]
            · simp [M, αNew, sw, mul_assoc, evalLetter_mul_inv] }

/-- Delete a cancelling pair `[l, invLetter l]` from the outer word of a capped picture. -/
noncomputable def cappedDeletePair {Γ : LabeledGraph S V} {w₁ w₂ : List (SignedLetter S)}
    {l : SignedLetter S} (C : CappedPicture Γ (w₁ ++ [l, invLetter l] ++ w₂)) :
    CappedPicture Γ (w₁ ++ w₂) := by
  by_cases hm0 : (w₁ ++ w₂).length = 0
  · have hnil : w₁ ++ w₂ = [] := List.eq_nil_of_length_eq_zero hm0
    exact (cappedEmpty Γ).cast hnil.symm
  · have hm : 0 < (w₁ ++ w₂).length := Nat.pos_of_ne_zero hm0
    let m := (w₁ ++ w₂).length
    let k := w₁.length
    have hkm : k ≤ m := by simp [m, k]
    have hlen : (w₁ ++ [l, invLetter l] ++ w₂).length = m + 2 := by simp [m]; omega
    let d₁ : C.map.D := C.outerDarts ⟨k, by omega⟩
    let d₂ : C.map.D := C.outerDarts ⟨k + 1, by omega⟩
    have hσ12 : C.map.σ d₁ = d₂ := by
      have h := C.outerDarts_σ ⟨k, by omega⟩
      have hmod : (k + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = k + 1 :=
        Nat.mod_eq_of_lt (by omega)
      change C.map.σ (C.outerDarts ⟨k, by omega⟩) = C.outerDarts ⟨k + 1, by omega⟩
      rw [h]; congr 1; apply Fin.ext; exact hmod
    have hne12 : d₁ ≠ d₂ := by
      intro h
      have h1 := congrArg Fin.val (C.outerDarts_inj h)
      dsimp only at h1; omega
    have hlet1 : C.letter d₁ = l := by
      rw [C.outer_letter]
      dsimp only
      rw [List.getElem_append_left (by simp [k]), List.getElem_append_right (by omega)]
      simp [k]
    have hlet2 : C.letter d₂ = invLetter l := by
      rw [C.outer_letter]
      dsimp only
      rw [List.getElem_append_left (by simp [k]), List.getElem_append_right (by omega)]
      have hsub : k + 1 - w₁.length = 1 := by omega
      simp [hsub]
    let Mt := tightenMap C.map d₁ d₂ hne12
    have hPt : Mt.IsPlanar := tightenMap_isPlanar C.map hσ12 hne12 C.planar
    let K := Quot.mk Mt.SameComp C.outer
    let M := restrictComp Mt K
    have hP : M.IsPlanar := restrictComp_isPlanar Mt K hPt
    have hconn : M.numComponents = 1 := restrictComp_numComponents Mt K
    have hout_mem : ∀ (i : Fin m),
        let idx : Fin (w₁ ++ [l, invLetter l] ++ w₂).length :=
          if hi : i.1 < k then ⟨i.1, by omega⟩ else ⟨i.1 + 2, by omega⟩
        C.outerDarts idx ≠ d₁ ∧ C.outerDarts idx ≠ d₂ := by
      intro i
      split_ifs with hi
      · constructor <;> intro h
        · have h1 := congrArg Fin.val (C.outerDarts_inj h); dsimp only at h1; omega
        · have h1 := congrArg Fin.val (C.outerDarts_inj h); dsimp only at h1; omega
      · constructor <;> intro h
        · have h1 := congrArg Fin.val (C.outerDarts_inj h); dsimp only at h1; omega
        · have h1 := congrArg Fin.val (C.outerDarts_inj h); dsimp only at h1; omega
    let outerDartsNew : Fin m → M.D := fun i =>
      let idx : Fin (w₁ ++ [l, invLetter l] ++ w₂).length :=
        if hi : i.1 < k then ⟨i.1, by omega⟩ else ⟨i.1 + 2, by omega⟩
      ⟨⟨C.outerDarts idx, hout_mem i⟩, by
        change Quot.mk Mt.SameComp (C.map.src (C.outerDarts idx)) = K
        rw [C.outerDarts_src]⟩
    have hσ_inner : ∀ x : Mt.D, C.map.src x.1 ≠ C.outer → (Mt.σ x).1 = C.map.σ x.1 := by
      intro x hx
      have hkeep : C.map.σ x.1 ≠ d₁ ∧ C.map.σ x.1 ≠ d₂ := by
        constructor <;> intro h
        · apply hx; rw [← C.map.src_σ x.1, h]; exact C.outerDarts_src _
        · apply hx; rw [← C.map.src_σ x.1, h]; exact C.outerDarts_src _
      have hfr := firstReturn_eq_of_step (π := C.map.σ) (P := fun z => z ≠ d₁ ∧ z ≠ d₂)
        (x := x) (k := 1) Nat.zero_lt_one (by simpa using hkeep) (fun j hj0 hjlt => by omega)
      change (firstReturn C.map.σ (fun z => z ≠ d₁ ∧ z ≠ d₂) x).1 = C.map.σ x.1
      simpa using hfr
    have hgd2 : C.g d₂ = C.g d₁ * evalLetter Γ l := by
      rw [← hσ12, C.g_σ, hlet1]
    have hgd2_next : C.g (C.map.σ d₂) = C.g d₁ := by
      rw [C.g_σ, hgd2, hlet2, mul_assoc, evalLetter_mul_inv, mul_one]
    refine
      { map := M
        planar := hP
        conn := hconn
        outer := ⟨C.outer, rfl⟩
        outerDarts := outerDartsNew
        outerDarts_src := fun i => Subtype.ext (C.outerDarts_src _)
        outerDarts_inj := fun i j h => by
          have h1 : (outerDartsNew i).1.1 = (outerDartsNew j).1.1 :=
            congrArg (fun d : M.D => d.1.1) h
          dsimp only [outerDartsNew] at h1
          have h2 := congrArg Fin.val (C.outerDarts_inj h1)
          split_ifs at h2 with hi hj hj <;> (dsimp only at h2; apply Fin.ext; omega)
        outerDarts_surj := fun d hd => by
          have hsrc : C.map.src d.1.1 = C.outer := congrArg Subtype.val hd
          rcases C.outerDarts_surj d.1.1 hsrc with ⟨j, hj⟩
          have hj1 : j.1 ≠ k := fun h =>
            d.1.2.1 (by rw [← hj]; dsimp only [d₁]; congr 1; exact Fin.ext h)
          have hj2 : j.1 ≠ k + 1 := fun h =>
            d.1.2.2 (by rw [← hj]; dsimp only [d₂]; congr 1; exact Fin.ext h)
          by_cases hlt : j.1 < k
          · refine ⟨⟨j.1, by omega⟩, Subtype.ext (Subtype.ext ?_)⟩
            change (outerDartsNew ⟨j.1, by omega⟩).1.1 = d.1.1
            simp only [outerDartsNew, hlt, ↓reduceDIte]
            exact hj
          · refine ⟨⟨j.1 - 2, by omega⟩, Subtype.ext (Subtype.ext ?_)⟩
            change (outerDartsNew ⟨j.1 - 2, by omega⟩).1.1 = d.1.1
            have hnot : ¬ j.1 - 2 < k := by omega
            simp only [outerDartsNew, hnot, ↓reduceDIte]
            have hidx : (⟨j.1 - 2 + 2, by omega⟩ : Fin (w₁ ++ [l, invLetter l] ++ w₂).length) = j := by
              apply Fin.ext; dsimp only; omega
            rw [hidx]; exact hj
        outerDarts_σ := fun i => by
          apply Subtype.ext; apply Subtype.ext
          change (Mt.σ (outerDartsNew i).1).1 = (outerDartsNew ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩).1.1
          have hmod_lt : (i.1 + 1) % m < m := Nat.mod_lt _ hm
          let idx : Fin (w₁ ++ [l, invLetter l] ++ w₂).length :=
            if hi : i.1 < k then ⟨i.1, by omega⟩ else ⟨i.1 + 2, by omega⟩
          let idxNext : Fin (w₁ ++ [l, invLetter l] ++ w₂).length :=
            if hi : (i.1 + 1) % m < k then ⟨(i.1 + 1) % m, by omega⟩ else ⟨(i.1 + 1) % m + 2, by omega⟩
          change (firstReturn C.map.σ (fun z => z ≠ d₁ ∧ z ≠ d₂)
            ⟨C.outerDarts idx, hout_mem i⟩).1 = C.outerDarts idxNext
          by_cases hjump : C.map.σ (C.outerDarts idx) = d₁
          · have hstep3 : (C.map.σ ^ 3) (C.outerDarts idx) = C.outerDarts idxNext := by
              have hpow3 : (C.map.σ ^ 3) (C.outerDarts idx) = C.map.σ d₂ := by
                have h2 : (C.map.σ ^ 2) (C.outerDarts idx) = d₂ := by
                  rw [pow_two, Equiv.Perm.mul_apply, hjump, hσ12]
                rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Equiv.Perm.mul_apply, h2]
              rw [hpow3]
              have hσd2 := C.outerDarts_σ ⟨k + 1, by omega⟩
              rw [show d₂ = C.outerDarts ⟨k + 1, by omega⟩ from rfl, hσd2]
              congr 1; apply Fin.ext
              have hidx_val : (idx.1 + 1) % (m + 2) = k := by
                have hσi := C.outerDarts_σ idx
                rw [hjump] at hσi
                have h1 := congrArg Fin.val (C.outerDarts_inj hσi.symm)
                dsimp only [d₁] at h1
                have hmod_len : (idx.1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = (idx.1 + 1) % (m + 2) :=
                  congrArg ((idx.1 + 1) % ·) hlen
                exact hmod_len.symm.trans h1
              change (k + 1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = idxNext.1
              have hmod_k2 : (k + 1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = (k + 1 + 1) % (m + 2) :=
                congrArg ((k + 1 + 1) % ·) hlen
              rw [hmod_k2]
              by_cases hkm_lt : k < m
              · have h1 : (k + 1 + 1) % (m + 2) = k + 2 := Nat.mod_eq_of_lt (by omega)
                rw [h1]
                have hi_eq : (i.1 + 1) % m = k := by
                  dsimp only [idx] at hidx_val
                  split_ifs at hidx_val with hi
                  · dsimp only at hidx_val
                    have : i.1 + 1 = k := by rw [Nat.mod_eq_of_lt (by omega)] at hidx_val; exact hidx_val
                    rw [this, Nat.mod_eq_of_lt hkm_lt]
                  · dsimp only at hidx_val
                    have hk0 : k = 0 := by
                      by_cases hlt2 : i.1 + 2 + 1 < m + 2
                      · rw [Nat.mod_eq_of_lt hlt2] at hidx_val; omega
                      · have heq : i.1 + 2 + 1 = m + 2 := by omega
                        rw [heq, Nat.mod_self] at hidx_val; exact hidx_val.symm
                    have heq : i.1 + 1 = m := by
                      by_cases hlt2 : i.1 + 2 + 1 < m + 2
                      · rw [Nat.mod_eq_of_lt hlt2] at hidx_val; omega
                      · omega
                    rw [heq, Nat.mod_self, hk0]
                dsimp only [idxNext]
                have hnot : ¬ (i.1 + 1) % m < k := by omega
                simp only [hnot, ↓reduceDIte]
                omega
              · have hkm_eq : k = m := by omega
                have h1 : (k + 1 + 1) % (m + 2) = 0 := by rw [hkm_eq, Nat.mod_self]
                rw [h1]
                have hi_eq : (i.1 + 1) % m = 0 := by
                  dsimp only [idx] at hidx_val
                  have hi_lt : i.1 < k := by omega
                  simp only [hi_lt, ↓reduceDIte] at hidx_val
                  rw [Nat.mod_eq_of_lt (by omega)] at hidx_val
                  rw [hidx_val, hkm_eq, Nat.mod_self]
                dsimp only [idxNext]
                have hpos : (i.1 + 1) % m < k := by omega
                simp only [hpos, ↓reduceDIte]
                omega
            have hfr := firstReturn_eq_of_step (π := C.map.σ) (P := fun z => z ≠ d₁ ∧ z ≠ d₂)
              (x := ⟨C.outerDarts idx, hout_mem i⟩) (k := 3) (by omega)
              (by rw [hstep3]; exact hout_mem ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩)
              (fun j hj0 hjlt => by
                have hj12 : j = 1 ∨ j = 2 := by omega
                rcases hj12 with rfl | rfl
                · simp [hjump]
                · rw [pow_two, Equiv.Perm.mul_apply, hjump, hσ12]; simp)
            exact hfr.trans hstep3
          · have hnot2 : C.map.σ (C.outerDarts idx) ≠ d₂ := by
              intro h
              have h1 := C.map.σ.injective (h.trans hσ12.symm)
              exact (hout_mem i).1 h1
            have hstep1 : C.map.σ (C.outerDarts idx) = C.outerDarts idxNext := by
              rw [C.outerDarts_σ]
              congr 1; apply Fin.ext
              change (idx.1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = idxNext.1
              have hmod_idx : (idx.1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = (idx.1 + 1) % (m + 2) :=
                congrArg ((idx.1 + 1) % ·) hlen
              rw [hmod_idx]
              have hne_k : (idx.1 + 1) % (m + 2) ≠ k := by
                intro h
                apply hjump
                rw [C.outerDarts_σ]
                dsimp only [d₁]; congr 1; apply Fin.ext
                exact hmod_idx.trans h
              dsimp only [idx, idxNext] at hne_k ⊢
              by_cases hi : i.1 < k
              · simp only [hi, ↓reduceDIte] at hne_k ⊢
                rw [Nat.mod_eq_of_lt (by omega)] at hne_k ⊢
                have hlt : i.1 + 1 < k := by omega
                have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
                simp only [hmod, hlt, ↓reduceDIte]
              · simp only [hi, ↓reduceDIte] at hne_k ⊢
                by_cases hlast : i.1 + 1 < m
                · rw [Nat.mod_eq_of_lt (by omega)]
                  have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt hlast
                  have hnot : ¬ i.1 + 1 < k := by omega
                  simp only [hmod, hnot, ↓reduceDIte]
                · have heq : i.1 + 1 = m := by omega
                  have h1 : (i.1 + 2 + 1) % (m + 2) = 0 := by
                    have : i.1 + 2 + 1 = m + 2 := by omega
                    rw [this, Nat.mod_self]
                  rw [h1] at hne_k ⊢
                  have hkpos : 0 < k := by omega
                  have hmod : (i.1 + 1) % m = 0 := by rw [heq, Nat.mod_self]
                  simp only [hmod, hkpos, ↓reduceDIte]
            have hfr := firstReturn_eq_of_step (π := C.map.σ) (P := fun z => z ≠ d₁ ∧ z ≠ d₂)
              (x := ⟨C.outerDarts idx, hout_mem i⟩) (k := 1) Nat.zero_lt_one
              (by simpa using And.intro hjump hnot2) (fun j hj0 hjlt => by omega)
            exact hfr.trans (by simpa using hstep1)
        letter := fun d => C.letter d.1.1
        outer_letter := fun i => by
          have hm_len : m = w₁.length + w₂.length := List.length_append
          have hi_lt : i.1 < m := i.2
          change C.letter (outerDartsNew i).1.1 = (w₁ ++ w₂)[i.1]'i.2
          dsimp only [outerDartsNew]
          split_ifs with hi
          · rw [C.outer_letter]
            have h1 : (w₁ ++ [l, invLetter l] ++ w₂)[i.1]'(by omega) = w₁[i.1]'hi := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi]
            rw [h1, List.getElem_append_left hi]
          · rw [C.outer_letter]
            have h1 : (w₁ ++ [l, invLetter l] ++ w₂)[i.1 + 2]'(by omega) =
                w₂[i.1 - k]'(by omega) := by
              rw [List.getElem_append_right (by simp; omega)]
              congr 1; simp [k]
            rw [h1, List.getElem_append_right (by omega)]
        edge := fun d hd => C.edge d.1.1 (fun h => hd (Subtype.ext h))
        edge_letter := fun d hd => C.edge_letter d.1.1 _
        follow_σ_inner := fun d hd => by
          have hne : C.map.src d.1.1 ≠ C.outer := fun h => hd (Subtype.ext h)
          have hstep : (M.σ d).1.1 = C.map.σ d.1.1 := hσ_inner d.1 hne
          have haux : ∀ (y : C.map.D) (hy : C.map.src y ≠ C.outer), y = C.map.σ d.1.1 →
              (C.edge y hy).src = (C.edge d.1.1 hne).dst := by
            rintro _ _ rfl
            exact C.follow_σ_inner d.1.1 hne
          exact haux (M.σ d).1.1 _ hstep
        g := fun d => C.g d.1.1
        g_base := fun _ => by
          change C.g (outerDartsNew ⟨0, hm⟩).1.1 = 1
          dsimp only [outerDartsNew]
          by_cases hk0 : 0 < k
          · simp only [hk0, ↓reduceDIte]
            exact C.g_base (by omega)
          · have hk : k = 0 := by omega
            simp only [hk, lt_self_iff_false, ↓reduceDIte, zero_add]
            have hσ2 := C.outerDarts_σ ⟨1, by omega⟩
            have hmod : (1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length = 2 :=
              Nat.mod_eq_of_lt (by omega)
            have hidx : (⟨(1 + 1) % (w₁ ++ [l, invLetter l] ++ w₂).length, Nat.mod_lt _ (by omega)⟩ :
                Fin (w₁ ++ [l, invLetter l] ++ w₂).length) = ⟨2, by omega⟩ := Fin.ext hmod
            rw [hidx] at hσ2
            have hd2_eq : d₂ = C.outerDarts ⟨1, by omega⟩ := by
              dsimp only [d₂]; congr 1; apply Fin.ext; dsimp only; omega
            have hd1_eq : d₁ = C.outerDarts ⟨0, by omega⟩ := by
              dsimp only [d₁]; congr 1; apply Fin.ext; dsimp only; omega
            rw [← hσ2, ← hd2_eq, hgd2_next, hd1_eq]
            exact C.g_base (by omega)
        g_σ := fun d => by
          let x : C.map.D := d.1.1
          change C.g (Mt.σ d.1).1 = C.g x * evalLetter Γ (C.letter x)
          by_cases hjump : C.map.σ x = d₁
          · have hstep : (Mt.σ d.1).1 = C.map.σ d₂ := by
              have h3 : (C.map.σ ^ 3) x = C.map.σ d₂ := by
                have h2 : (C.map.σ ^ 2) x = d₂ := by
                  rw [pow_two, Equiv.Perm.mul_apply, hjump, hσ12]
                rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Equiv.Perm.mul_apply, h2]
              have hkeep3 : C.map.σ d₂ ≠ d₁ ∧ C.map.σ d₂ ≠ d₂ := by
                have hσ2 := C.outerDarts_σ ⟨k + 1, by omega⟩
                change C.map.σ d₂ = _ at hσ2
                rw [hσ2]
                constructor <;> intro h
                · have h1 := congrArg Fin.val (C.outerDarts_inj h)
                  dsimp only [d₁] at h1
                  rw [hlen] at h1
                  by_cases hlt : k + 2 < m + 2
                  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
                  · have : k + 1 + 1 = m + 2 := by omega
                    rw [this, Nat.mod_self] at h1; omega
                · have h1 := congrArg Fin.val (C.outerDarts_inj h)
                  dsimp only [d₂] at h1
                  rw [hlen] at h1
                  by_cases hlt : k + 2 < m + 2
                  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
                  · have : k + 1 + 1 = m + 2 := by omega
                    rw [this, Nat.mod_self] at h1; omega
              have hfr := firstReturn_eq_of_step (π := C.map.σ) (P := fun z => z ≠ d₁ ∧ z ≠ d₂)
                (x := d.1) (k := 3) (by omega) (by rw [h3]; exact hkeep3)
                (fun j hj0 hjlt => by
                  have hj12 : j = 1 ∨ j = 2 := by omega
                  rcases hj12 with rfl | rfl
                  · change ¬ (C.map.σ x ≠ d₁ ∧ C.map.σ x ≠ d₂)
                    simp [hjump]
                  · change ¬ ((C.map.σ ^ 2) x ≠ d₁ ∧ (C.map.σ ^ 2) x ≠ d₂)
                    rw [pow_two, Equiv.Perm.mul_apply, hjump, hσ12]; simp)
              change (firstReturn C.map.σ (fun z => z ≠ d₁ ∧ z ≠ d₂) d.1).1 = C.map.σ d₂
              exact hfr.trans h3
            rw [hstep, hgd2_next, ← hjump]
            exact C.g_σ x
          · have hnot2 : C.map.σ x ≠ d₂ := fun h =>
              d.1.2.1 (C.map.σ.injective (h.trans hσ12.symm))
            have hstep : (Mt.σ d.1).1 = C.map.σ x := by
              have hfr := firstReturn_eq_of_step (π := C.map.σ) (P := fun z => z ≠ d₁ ∧ z ≠ d₂)
                (x := d.1) (k := 1) Nat.zero_lt_one (by simpa using And.intro hjump hnot2)
                (fun j hj0 hjlt => by omega)
              change (firstReturn C.map.σ (fun z => z ≠ d₁ ∧ z ≠ d₂) d.1).1 = C.map.σ x
              simpa using hfr
            rw [hstep]
            exact C.g_σ x
        match_α_letter := fun d => by
          change C.letter (tightenαExt C.map d₁ d₂ d.1.1) = invLetter (C.letter d.1.1)
          by_cases hα : C.map.α d₁ = d₂
          · simp only [tightenαExt, hα, ↓reduceIte]
            exact C.match_α_letter d.1.1
          · rw [tightenαExt_eval_other C.map hne12 hα d.1.2.1 d.1.2.2]
            split_ifs with hu hv
            · rw [hu, C.match_α_letter, C.match_α_letter, hlet1, hlet2, invLetter_invLetter]
            · rw [hv, C.match_α_letter, C.match_α_letter, hlet1, hlet2, invLetter_invLetter]
            · exact C.match_α_letter d.1.1
        match_α_g := fun d => by
          change C.g (tightenαExt C.map d₁ d₂ d.1.1) = C.g d.1.1 * evalLetter Γ (C.letter d.1.1)
          by_cases hα : C.map.α d₁ = d₂
          · simp only [tightenαExt, hα, ↓reduceIte]
            exact C.match_α_g d.1.1
          · rw [tightenαExt_eval_other C.map hne12 hα d.1.2.1 d.1.2.2]
            split_ifs with hu hv
            · rw [hu, C.match_α_g d₂, C.match_α_g d₁, C.match_α_letter d₁, hlet1, hlet2, hgd2]
            · rw [hv, C.match_α_g d₁, C.match_α_g d₂, C.match_α_letter d₂, hlet1, hlet2, hgd2,
                invLetter_invLetter, mul_assoc, evalLetter_inv_mul, mul_one]
            · exact C.match_α_g d.1.1 }

/-- Wrap a capped picture for `w` by a conjugate letter: `[l] ++ w ++ [invLetter l]`. -/
noncomputable def cappedWrapLetter {Γ : LabeledGraph S V} {w : List (SignedLetter S)}
    (l : SignedLetter S) (C : CappedPicture Γ w) :
    CappedPicture Γ ([l] ++ w ++ [invLetter l]) := by
  let h1 : CappedPicture Γ ([] ++ [invLetter l, invLetter (invLetter l)] ++ w) :=
    cappedInsertPair (w₁ := []) (w₂ := w) C (invLetter l)
  let h2 : CappedPicture Γ (invLetter l :: (l :: w)) :=
    h1.cast (by simp)
  exact (cappedRotate h2).cast (by simp)

end CappedPairOps

section VanKampenTheorem

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

omit [Fintype S] [DecidableEq S] in
private lemma freeGroup_mk_invWord (u : List (SignedLetter S)) :
    FreeGroup.mk (invWord u) = (FreeGroup.mk u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  induction u with
  | nil => rfl
  | cons x u ih =>
    have happ : invWord (x :: u) ++ (x :: u) = invWord u ++ (invLetter x :: x :: u) := by
      simp [invWord, List.append_assoc]
    have hmul : FreeGroup.mk (invWord (x :: u)) * FreeGroup.mk (x :: u) =
        FreeGroup.mk (invWord u ++ (invLetter x :: x :: u)) := by
      change FreeGroup.mk (invWord (x :: u) ++ (x :: u)) = _
      rw [happ]
    rw [hmul]
    have hstep : FreeGroup.Red.Step (invWord u ++ (invLetter x :: x :: u)) (invWord u ++ u) := by
      rcases x with ⟨s, b⟩
      have hnot := FreeGroup.Red.Step.not (L₁ := invWord u) (L₂ := u) (x := s) (b := !b)
      simp only [Bool.not_not] at hnot
      exact hnot
    have hred : FreeGroup.mk (invWord u ++ (invLetter x :: x :: u)) =
        FreeGroup.mk (invWord u ++ u) := Quot.sound hstep
    rw [hred]
    exact ih

private lemma capped_of_redStep {Γ : LabeledGraph S V} {w₁ w₂ : List (SignedLetter S)}
    (hstep : FreeGroup.Red.Step w₁ w₂) :
    Nonempty (CappedPicture Γ w₁) ↔ Nonempty (CappedPicture Γ w₂) := by
  cases hstep with
  | @not L₁ L₂ s b =>
    have heq : L₁ ++ (s, b) :: (s, !b) :: L₂ = L₁ ++ [(s, b), invLetter (s, b)] ++ L₂ := by
      simp [invLetter]
    constructor
    · rintro ⟨C⟩
      exact ⟨cappedDeletePair (C.cast heq)⟩
    · rintro ⟨C⟩
      exact ⟨(cappedInsertPair C (s, b)).cast heq.symm⟩

private lemma capped_of_freeGroup_eq {Γ : LabeledGraph S V} {w₁ w₂ : List (SignedLetter S)}
    (heq : FreeGroup.mk w₁ = FreeGroup.mk w₂) :
    Nonempty (CappedPicture Γ w₁) ↔ Nonempty (CappedPicture Γ w₂) := by
  have heqv : Relation.EqvGen FreeGroup.Red.Step w₁ w₂ := Quot.eq.mp heq
  clear heq
  induction heqv with
  | rel _ _ hstep => exact capped_of_redStep hstep
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Algebraic van Kampen disk theorem: every word trivial in `ConeGroup Γ` admits a
    planar connected `CappedPicture Γ w`. -/
theorem van_kampen_capped (Γ : LabeledGraph S V) (w : List (SignedLetter S))
    (hw : evalWord Γ w = 1) : Nonempty (CappedPicture Γ w) := by
  let N : Subgroup (FreeGroup S) :=
    { carrier := { x : FreeGroup S | ∃ u : List (SignedLetter S),
        FreeGroup.mk u = x ∧ Nonempty (CappedPicture Γ u) }
      one_mem' := ⟨[], rfl, ⟨cappedEmpty Γ⟩⟩
      mul_mem' := by
        rintro x y ⟨u, rfl, ⟨Cu⟩⟩ ⟨v, rfl, ⟨Cv⟩⟩
        exact ⟨u ++ v, rfl, ⟨cappedConcat Cu Cv⟩⟩
      inv_mem' := by
        rintro x ⟨u, rfl, ⟨Cu⟩⟩
        exact ⟨invWord u, freeGroup_mk_invWord u, ⟨cappedMirror Cu⟩⟩ }
  have hNormal : N.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rcases hx with ⟨u, rfl, ⟨Cu⟩⟩
    induction g using Quot.ind with
    | _ v =>
      change ∃ w', FreeGroup.mk w' = FreeGroup.mk v * FreeGroup.mk u * (FreeGroup.mk v)⁻¹ ∧
        Nonempty (CappedPicture Γ w')
      have hconj : ∀ (p : List (SignedLetter S)),
          Nonempty (CappedPicture Γ (p ++ u ++ invWord p)) := by
        intro p
        induction p with
        | nil => simpa using (⟨Cu⟩ : Nonempty (CappedPicture Γ u))
        | cons l p ih =>
          rcases ih with ⟨Cp⟩
          let hwrap := cappedWrapLetter l Cp
          exact ⟨hwrap.cast (by simp [invWord, List.append_assoc])⟩
      rcases hconj v with ⟨Cv⟩
      refine ⟨v ++ u ++ invWord v, ?_, ⟨Cv⟩⟩
      rw [← freeGroup_mk_invWord v]
      rfl
  have hsub : ConeRels Γ ⊆ (N : Set (FreeGroup S)) := by
    rintro g ⟨x, u, hfollow, rfl⟩
    exact ⟨u, rfl, ⟨cappedRelator Γ x u hfollow⟩⟩
  have hle : Subgroup.normalClosure (ConeRels Γ) ≤ N :=
    Subgroup.normalClosure_le_normal hsub
  have hmem : FreeGroup.mk w ∈ Subgroup.normalClosure (ConeRels Γ) := by
    change QuotientGroup.mk (FreeGroup.mk w) =
      (1 : FreeGroup S ⧸ Subgroup.normalClosure (ConeRels Γ)) at hw
    exact (QuotientGroup.eq_one_iff _).mp hw
  rcases hle hmem with ⟨u, hu, hCu⟩
  exact (capped_of_freeGroup_eq hu).mp hCu

end VanKampenTheorem

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps
