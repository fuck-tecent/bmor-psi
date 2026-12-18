import Conjectures.Erdos.P389.Part033


             
section
open Finset E396Mid E396Shape
noncomputable section

variable {ι : Type} {k m n : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.outerSlots (k : ℕ) : Fin k → Finset (Fin 2) := fun _ => {0}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.slots (k : ℕ) : Fin k → Finset (Fin 2) := fun _ => univ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.outer_sub (k : ℕ) (i : Fin k) : outerSlots k i ⊆ slots k i :=
  subset_univ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.end_zero (k : ℕ) (i : Fin k) : (0 : Fin 2) ∈ outerSlots k i :=
  mem_singleton_self _

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.MidSpace (U : Fin k → Finset (Fin m)) := (G.config (grid U)).Space

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.midAt (U : Fin k → Finset (Fin m)) (x : Fin k → Option (Fin m)) :
    C(G.MidSpace U,G.Space) := by
  classical
  exact if h : ∀ i, e396_gridOk (U i) (x i) then
    ⟨fun q => G.configMap (grid U) q ⟨e396_gridVert x,(e396_gridVert_iff x).mpr h⟩,
      (continuous_apply _).comp (G.configMap (grid U)).continuous⟩
    else ContinuousMap.const _ (G.proj 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midAt_ok (U : Fin k → Finset (Fin m)) (x : Fin k → Option (Fin m))
    (q : G.MidSpace U) (hx : ∀ i, e396_gridOk (U i) (x i)) :
    G.midAt U x q = G.configMap (grid U) q ⟨e396_gridVert x,(e396_gridVert_iff x).mpr hx⟩ := by
  rw [midAt,dite_eq_left hx]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midAt_proj (U : Fin k → Finset (Fin m)) (x : Fin k → Option (Fin m))
    (u : G.Coord (grid U) → ℝ) (hx : ∀ i, e396_gridOk (U i) (x i)) :
    G.midAt U x ((G.config (grid U)).proj u) =
      G.proj (G.evalFace (grid U) u (e396_gridVert x)) :=
  G.midAt_ok U x _ hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midAt_map (S : Fin k → Finset (Fin n)) (U : Fin k → Finset (Fin m))
    (σ : Equiv.Perm (Fin k)) (F : Fin k → Option (Fin n) → Option (Fin m))
    (hf : e396_gridFits S U σ F) (q : G.MidSpace U)
    (x : Fin k → Option (Fin n)) (hx : ∀ i, e396_gridOk (S i) (x i)) :
    G.midAt S x ((G.gridMap S U σ F hf).map q) =
      G.midAt U (fun i => F (σ.symm i) (x (σ.symm i))) q := by
  rw [G.midAt_ok _ _ _ hx,G.midAt_ok U _ _ (e396_grid_image S U σ F hf x hx)]
  exact G.gridMap_value S U σ F hf q x hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midAt_res {S₀ S : Fin k → Finset (Fin m)}
    (h : ∀ i, S₀ i ⊆ S i) (q : G.MidSpace S) (x : Fin k → Option (Fin m))
    (hx : ∀ i, e396_gridOk (S₀ i) (x i)) :
    G.midAt S₀ x ((G.gridAvg S S₀ h).res.map q) = G.midAt S x q := by
  obtain ⟨u,rfl⟩ := (G.config (grid S)).proj_surjective q
  rw [G.midAt_ok _ _ _ hx,G.midAt_proj S _ _ (fun i => (hx i).mono (h i))]
  exact congrArg G.proj (G.gridAvg_val h u ((e396_gridVert_iff x).mpr hx))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.midCorner (k : ℕ) : C(G.MidSpace (outerSlots k), V k → G.Space) where
  toFun q T := G.midAt (outerSlots k) (endCode (fun _ => 0) T) q
  continuous_toFun := continuous_pi fun _ => (G.midAt _ _).continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midCorner_mem (q : G.MidSpace (outerSlots k)) :
    G.midCorner k q ∈ G.cubes k := by
  obtain ⟨u,rfl⟩ := (G.config (grid (outerSlots k))).proj_surjective q
  refine ⟨_,G.evalFace_weighted _ u k (embed (fun _ => 0)),fun T => ?_⟩
  change G.midAt _ _ _ = _
  rw [G.midAt_proj _ _ _ (ok_endCode (end_zero k) T),vert_endCode]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midCorner_onto {c : V k → G.Space} (hc : c ∈ G.cubes k) :
    ∃ q, G.midCorner k q = c := by
  obtain ⟨x,hx,he⟩ := hc
  let z := fun T : Finset (Fin k × Fin 2) => x (T.image Prod.fst)
  let Ω := grid (outerSlots k)
  refine ⟨(G.config Ω).proj (G.recover Ω z),?_⟩
  funext T
  change G.midAt _ _ _ = _
  rw [G.midAt_proj _ _ _ (ok_endCode (end_zero k) T),vert_endCode,
    G.mid_recover (end_zero k) z hx (by intro S; simp [z,fst_embed]),he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midCorner_inj (k : ℕ) : Function.Injective (G.midCorner k) := by
  intro q q' h
  apply G.configMap_injective (grid (outerSlots k))
  funext T
  let S := T.val.image Prod.fst
  have eq : e396_gridVert (endCode (fun _ => 0) S) = T.val := by
    rw [vert_endCode]
    ext ⟨i,j⟩
    rw [embed_mem]
    have hv (r : Fin 2) (hr : (i,r) ∈ T.val) : r = 0 :=
      mem_singleton.mp (((e396_grid_iff _ _).mp T.property _ _ hr).1)
    constructor
    · rintro ⟨hS,rfl⟩
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hS
      exact (hv b hab) ▸ hab
    · exact fun ht => ⟨mem_image_of_mem _ ht,(hv j ht).symm⟩
  have eq' : (⟨_,(e396_gridVert_iff _).mpr (ok_endCode (end_zero k) S)⟩ :
    (grid (outerSlots k)).top) = T := Subtype.ext eq
  have hh := congrFun h S
  change G.midAt _ _ q = G.midAt _ _ q' at hh
  rw [G.midAt_ok _ _ _ (ok_endCode (end_zero k) S),G.midAt_ok _ _ _ (ok_endCode (end_zero k) S),eq'] at hh
  exact hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.midBase (k : ℕ) : (V k → G.Space) → G.MidSpace (outerSlots k) :=
  have := (G.config (grid (outerSlots k))).instInhabited
  Function.invFun (G.midCorner k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midBase_midCorner (q : G.MidSpace (outerSlots k)) :
    G.midBase k (G.midCorner k q) = q :=
  have := (G.config (grid (outerSlots k))).instInhabited
  Function.leftInverse_invFun (G.midCorner_inj k) q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midCorner_midBase {c : V k → G.Space} (hc : c ∈ G.cubes k) :
    G.midCorner k (G.midBase k c) = c := by
  obtain ⟨q,rfl⟩ := G.midCorner_onto hc
  rw [G.midBase_midCorner]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cont_midBase [Finite ι] (k : ℕ) :
    ContinuousOn (G.midBase k) (G.cubes k) := by
  have := G.instT2
  have := (G.config (grid (outerSlots k))).instCompact
  have h := (G.midCorner k).continuous.isClosedEmbedding (G.midCorner_inj k)
  rw [h.isEmbedding.continuousOn_iff]
  exact continuousOn_id.congr (fun _ hc => G.midCorner_midBase hc)
end
end

             
section
open Finset E396Mid E396Shape
noncomputable section

variable {ι : Type} {k m : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.midCode (S T : V k) (i : Fin k) : Option (Fin 2) :=
  if i ∈ T then some 1 else if i ∈ S then some 0 else none

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.midCode_empty (S : V k) :
    midCode S ∅ = endCode (fun _ => 0) S := by
  funext i
  simp [midCode,endCode]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.midCode_ok (S T : V k) (i : Fin k) :
    e396_gridOk (slots k i) (midCode S T i) := fun _ _ => mem_univ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.midCode_coherent (i : Fin k) (S T : V k) (hi : i ∈ T) :
    midCode S T = midCode (insert i S) T := by
  funext j
  by_cases h : j = i
  · simp [midCode,h,hi]
  · simp [midCode,h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.partCode (S : V k) (i : Fin k) : Option (Fin 2) → Option (Fin 2)
  | none => if i ∈ S then some 0 else none
  | some _ => some 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.partCode_ok (S : V k) :
    e396_gridFits (outerSlots k) (slots k) (Equiv.refl _) (partCode S) :=
  fun _ _ _ _ _ => mem_univ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.partCode_eq (S T : V k) :
    (fun i => partCode S i (endCode (fun _ => 0) T i)) = midCode S T := by
  funext i
  by_cases h : i ∈ T <;> simp [partCode,endCode,midCode,h]

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.midGrid (k : ℕ) : C(G.MidSpace (slots k),Grid k G.Space) where
  toFun q S T := G.midAt (slots k) (midCode S T) q
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => (G.midAt _ _).continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midGrid_apply (q : G.MidSpace (slots k)) (S T : V k) :
    G.midGrid k q S T = G.midAt (slots k) (midCode S T) q := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midGrid_outer (q : G.MidSpace (slots k)) :
    outer (G.midGrid k q) =
      G.midCorner k ((G.gridAvg (slots k) (outerSlots k) (outer_sub k)).res.map q) := by
  funext S
  change G.midGrid k q S ∅ = G.midAt _ _ _
  rw [G.midGrid_apply,midCode_empty,G.midAt_res (outer_sub k) q _ (ok_endCode (end_zero k) S)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midGrid_part (q : G.MidSpace (slots k)) (S : V k) :
    G.midGrid k q S ∈ G.cubes k := by
  let p := (G.gridMap _ _ _ _ (partCode_ok S)).map q
  suffices G.midGrid k q S = G.midCorner k p by rw [this]; exact G.midCorner_mem _
  funext T
  change G.midAt _ _ _ = G.midAt _ _ _
  rw [G.midAt_map _ _ _ _ (partCode_ok S) q _ (ok_endCode (end_zero k) T)]
  simp only [Equiv.refl_symm,Equiv.refl_apply,partCode_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midGrid_coherent (q : G.MidSpace (slots k)) :
    Coherent (G.midGrid k q) := by
  intro i S T _ hi
  rw [G.midGrid_apply,G.midGrid_apply,midCode_coherent i S T hi]

variable {U U₀ : Fin k → Finset (Fin m)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.midMove (U : Fin k → Finset (Fin m)) (σ : Equiv.Perm (Fin k))
    (F : Fin k → Option (Fin 2) → Option (Fin m)) :
    C(G.MidSpace U,Grid k G.Space) where
  toFun q S T := G.midAt U (fun i => F (σ.symm i) (midCode S T (σ.symm i))) q
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => (G.midAt _ _).continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midMove_apply (σ : Equiv.Perm (Fin k))
    (F : Fin k → Option (Fin 2) → Option (Fin m)) (q : G.MidSpace U) (S T : V k) :
    G.midMove U σ F q S T = G.midAt U (fun i => F (σ.symm i) (midCode S T (σ.symm i))) q :=
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midMove_eq {σ : Equiv.Perm (Fin k)}
    {F : Fin k → Option (Fin 2) → Option (Fin m)} (hf : e396_gridFits (slots k) U σ F)
    (q : G.MidSpace U) :
    G.midMove U σ F q = G.midGrid k ((G.gridMap _ _ _ _ hf).map q) := by
  funext S T
  exact (G.midAt_map _ _ _ _ hf q _ (midCode_ok S T)).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.midEnd (U : Fin k → Finset (Fin m)) (σ : Equiv.Perm (Fin k))
    (F : Fin k → Option (Fin 2) → Option (Fin m)) :
    C(G.MidSpace U,V k → G.Space) where
  toFun q S := G.midAt U (fun i => F (σ.symm i) (endCode (fun _ => 0) S (σ.symm i))) q
  continuous_toFun := continuous_pi fun _ => (G.midAt _ _).continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midEnd_apply (σ : Equiv.Perm (Fin k))
    (F : Fin k → Option (Fin 2) → Option (Fin m)) (q : G.MidSpace U) (S : V k) :
    G.midEnd U σ F q S = G.midAt U (fun i => F (σ.symm i) (endCode (fun _ => 0) S (σ.symm i))) q :=
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midEnd_eq {σ : Equiv.Perm (Fin k)}
    {F : Fin k → Option (Fin 2) → Option (Fin m)} (hf : e396_gridFits (outerSlots k) U σ F)
    (q : G.MidSpace U) :
    G.midEnd U σ F q = G.midCorner k ((G.gridMap _ _ _ _ hf).map q) := by
  funext S
  exact (G.midAt_map _ _ _ _ hf q _ (ok_endCode (end_zero k) S)).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midMove_outer (h : ∀ i, U₀ i ⊆ U i) {σ : Equiv.Perm (Fin k)}
    {F : Fin k → Option (Fin 2) → Option (Fin m)} (hf : e396_gridFits (outerSlots k) U₀ σ F)
    (q : G.MidSpace U) :
    outer (G.midMove U σ F q) = G.midEnd U₀ σ F ((G.gridAvg U U₀ h).res.map q) := by
  funext S
  rw [outer,G.midMove_apply,midCode_empty,G.midEnd_apply,G.midAt_res h q _
    (e396_grid_image _ _ _ _ hf _ (ok_endCode (end_zero k) S))]

variable [Finite ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.midAvg {k : ℕ} (c : V k → G.Space) : C(Grid k G.Space,ℝ) →ₗ[ℝ] ℝ where
  toFun f := (G.gridAvg (slots k) (outerSlots k) (outer_sub k)).avg
    (f.comp (G.midGrid k)) (G.midBase k c)
  map_add' f g := by
    change (G.gridAvg _ _ _).avg (f.comp _ + g.comp _) _ = _
    rw [map_add,ContinuousMap.add_apply]
  map_smul' r f := by
    change (G.gridAvg _ _ _).avg (r • f.comp _) _ = _
    rw [map_smul,ContinuousMap.smul_apply]
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midAvg_apply (c : V k → G.Space) (f : C(Grid k G.Space,ℝ)) :
    G.midAvg c f = (G.gridAvg (slots k) (outerSlots k) (outer_sub k)).avg
      (f.comp (G.midGrid k)) (G.midBase k c) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midAvg_unit (c : V k → G.Space) (r : ℝ) :
    G.midAvg c (ContinuousMap.const _ r) = r :=
  (G.gridAvg (slots k) (outerSlots k) (outer_sub k)).avg_support _ _ _ (fun _ _ => rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midAvg_mono {c : V k → G.Space} (hc : c ∈ G.cubes k)
    {f g : C(Grid k G.Space,ℝ)}
    (h : ∀ w ∈ Set.range (G.midGrid k), outer w = c → f w ≤ g w) :
    G.midAvg c f ≤ G.midAvg c g := by
  rw [G.midAvg_apply,G.midAvg_apply]
  apply E396Nil.Exact.avg_mono
  intro q hq
  exact h _ ⟨q,rfl⟩ (by rw [G.midGrid_outer,hq,G.midCorner_midBase hc])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midAvg_cont (f : C(Grid k G.Space,ℝ)) :
    ContinuousOn (fun c => G.midAvg c f) (G.cubes k) :=
  ((G.gridAvg (slots k) (outerSlots k) (outer_sub k)).avg
    (f.comp (G.midGrid k))).continuous.comp_continuousOn (G.cont_midBase k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midPush (h : ∀ i, U₀ i ⊆ U i) {σ : Equiv.Perm (Fin k)}
    {F : Fin k → Option (Fin 2) → Option (Fin m)} (hf : e396_gridFits (slots k) U σ F)
    (he : e396_gridExact (slots k) (outerSlots k) U₀ σ F) (hi : ∀ i, Function.Injective (F i))
    (f : C(Grid k G.Space,ℝ)) (q : G.MidSpace U₀) :
    G.midAvg (G.midEnd U₀ σ F q) f =
      (G.gridAvg U U₀ h).avg (f.comp (G.midMove U σ F)) q := by
  have H := DFunLike.congr_fun
    (G.grid_push (outer_sub k) h σ F hf he hi (f.comp (G.midGrid k))) q
  rw [G.midAvg_apply,G.midEnd_eq (e396_grid_base (outer_sub k) he),G.midBase_midCorner]
  refine Eq.trans H.symm ?_
  apply E396Nil.Exact.avg_congr
  intro x _
  simp only [ContinuousMap.comp_apply,G.midMove_eq hf]
end
end

              
section
open Finset E396Mid E396Shape
noncomputable section

variable {ι : Type} {k m : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.still (k : ℕ) : Fin k → Option (Fin 2) → Option (Fin 2) :=
  fun _ x => x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.still_ok (σ : Equiv.Perm (Fin k)) :
    e396_gridFits (slots k) (slots k) σ (still k) := fun _ _ h => h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.still_exact (σ : Equiv.Perm (Fin k)) :
    e396_gridExact (slots k) (outerSlots k) (outerSlots k) σ (still k) :=
  fun _ _ _ => Iff.rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.still_inj (i : Fin k) : Function.Injective (still k i) :=
  fun _ _ h => h

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rotate_midCorner (q : G.MidSpace (outerSlots k)) (σ : Equiv.Perm (Fin k)) :
    rotate σ (G.midCorner k q) = G.midEnd (outerSlots k) σ (still k) q := by
  funext S
  change G.midAt _ _ _ = G.midAt _ _ _
  apply congrArg (fun x => G.midAt (outerSlots k) x q)
  funext i
  simp [endCode,still,mem_map_equiv]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.perm_midGrid (q : G.MidSpace (slots k)) (σ : Equiv.Perm (Fin k)) :
    permGrid σ (G.midGrid k q) = G.midMove (slots k) σ (still k) q := by
  funext S T
  apply congrArg (fun x => G.midAt (slots k) x q)
  funext i
  simp [still,midCode,mem_map_equiv]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mid_rotate_mem (c : V k → G.Space) (hc : c ∈ G.cubes k)
    (σ : Equiv.Perm (Fin k)) : rotate σ c ∈ G.cubes k := by
  obtain ⟨q,rfl⟩ := G.midCorner_onto hc
  rw [G.rotate_midCorner,G.midEnd_eq (e396_grid_base (outer_sub k) (still_exact σ))]
  exact G.midCorner_mem _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mid_perm_mem (w : Grid k G.Space) (hw : w ∈ Set.range (G.midGrid k))
    (σ : Equiv.Perm (Fin k)) : permGrid σ w ∈ Set.range (G.midGrid k) := by
  obtain ⟨q,rfl⟩ := hw
  rw [G.perm_midGrid,G.midMove_eq (still_ok σ)]
  exact ⟨_,rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midAvg_perm [Finite ι] (c : V k → G.Space) (hc : c ∈ G.cubes k)
    (σ : Equiv.Perm (Fin k)) (f g : C(Grid k G.Space,ℝ))
    (h : ∀ w, f w = g (permGrid σ w)) :
    G.midAvg c f = G.midAvg (rotate σ c) g := by
  obtain ⟨q,rfl⟩ := G.midCorner_onto hc
  rw [G.rotate_midCorner,G.midPush (outer_sub k) (still_ok σ) (still_exact σ) still_inj,
    G.midAvg_apply,G.midBase_midCorner]
  exact E396Nil.Exact.avg_congr _ (fun x _ => by
    simp only [ContinuousMap.comp_apply,h,G.perm_midGrid])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.Label := Option (Fin 3)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.Frame (k : ℕ) := Fin k → Option (Fin 2) → Label
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.Layout (k : ℕ) := Fin k → Finset (Fin 3)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.frame (x y z : Label) : Option (Fin 2) → Label
  | none => x
  | some b => if b = 0 then y else z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.Fits (U U₀ : Finset (Fin 3)) (F : Option (Fin 2) → Label) : Prop :=
  (∀ b, e396_gridOk U (F b)) ∧
  (∀ b, e396_gridOk U₀ (F b) ↔ e396_gridOk {0} b) ∧
  (∀ b c, F b = F c → b = c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.Compatible (U U₀ : Layout k) (F : Frame k) : Prop :=
  ∀ i, Fits (U i) (U₀ i) (F i)

variable {U U₀ : Layout k} {F : Frame k}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Compatible.grid (hf : Compatible U U₀ F) :
    e396_gridFits (slots k) U (Equiv.refl _) F :=
  fun i b _ => (hf i).1 b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Compatible.exact (hf : Compatible U U₀ F) :
    e396_gridExact (slots k) (outerSlots k) U₀ (Equiv.refl _) F :=
  fun i b _ => (hf i).2.1 b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Compatible.injective (hf : Compatible U U₀ F) :
    ∀ i, Function.Injective (F i) :=
  fun i b c h => (hf i).2.2 b c h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.byFrame (U : Layout k) (F : Frame k) :=
  G.midMove U (Equiv.refl _) F

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.endFrame (U₀ : Layout k) (F : Frame k) :=
  G.midEnd U₀ (Equiv.refl _) F

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.byFrame_mem (hf : Compatible U U₀ F) (q : G.MidSpace U) :
    G.byFrame U F q ∈ Set.range (G.midGrid k) :=
  ⟨_,(G.midMove_eq hf.grid q).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.byFrame_outer (h : ∀ i, U₀ i ⊆ U i) (hf : Compatible U U₀ F)
    (q : G.MidSpace U) : outer (G.byFrame U F q) =
      G.endFrame U₀ F ((G.gridAvg U U₀ h).res.map q) :=
  G.midMove_outer h (e396_grid_base (outer_sub k) hf.exact) q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.byFrame_avg [Finite ι] (h : ∀ i, U₀ i ⊆ U i) (hf : Compatible U U₀ F)
    (q : G.MidSpace U₀) (f : C(Grid k G.Space,ℝ)) :
    G.midAvg (G.endFrame U₀ F q) f = (G.gridAvg U U₀ h).avg (f.comp (G.byFrame U F)) q :=
  G.midPush h hf.grid hf.exact hf.injective f q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.byFrame_congr (q : G.MidSpace U) {F H : Frame k} {S T S' T' : V k}
    (h : ∀ i, F i (midCode S T i) = H i (midCode S' T' i)) :
    G.byFrame U F q S T = G.byFrame U H q S' T' :=
  congrArg (fun x => G.midAt U x q) (funext h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.endFrame_congr (q : G.MidSpace U) {F H : Frame k} {S S' : V k}
    (h : ∀ i, F i (endCode (fun _ => 0) S i) = H i (endCode (fun _ => 0) S' i)) :
    G.endFrame U F q S = G.endFrame U H q S' :=
  congrArg (fun x => G.midAt U x q) (funext h)
end
end

               
section
open Finset E396Mid E396Shape
noncomputable section

variable {ι : Type} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.wide (k : ℕ) : Layout k := fun _ => univ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.both (k : ℕ) : Layout k := fun _ => {0,1}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.edgeFrame (k : ℕ) : Frame k := fun _ => frame none (some 0) (some 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.subFrame (S : V k) : Frame k :=
  fun i => frame (if i ∈ S then some 0 else none) (some 1) (some 2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.wide_sub (U : Layout k) (i : Fin k) : U i ⊆ wide k i := subset_univ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.edge_compat (k : ℕ) : Compatible (wide k) (both k) (edgeFrame k) := by
  intro i
  change Fits univ {0,1} (frame none (some 0) (some 2))
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.sub_compat (S : V k) : Compatible (wide k) (both k) (subFrame S) := by
  intro i
  by_cases h : i ∈ S
  · simp only [subFrame,h,ite_true,both,wide]
    decide
  · simp only [subFrame,h,ite_false,both,wide]
    decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.back (z : Label) : Option (Fin 2) :=
  z.map (fun x => if x = 0 then 0 else 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.back_fits (k : ℕ) :
    e396_gridFits (both k) (slots k) (Equiv.refl _) (fun _ => back) :=
  fun _ _ _ _ _ => mem_univ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.edge_in_both (S : V k) (i : Fin k) :
    e396_gridOk (both k i) (edgeFrame k i (endCode (fun _ => 0) S i)) :=
  e396_grid_base (outer_sub k) (edge_compat k).exact i _ (ok_endCode (end_zero k) S i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.sub_in_both (S T : V k) (i : Fin k) :
    e396_gridOk (both k i) (subFrame S i (endCode (fun _ => 0) T i)) :=
  e396_grid_base (outer_sub k) (sub_compat S).exact i _ (ok_endCode (end_zero k) T i)

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.midBoth (q : G.MidSpace (slots k)) : G.MidSpace (both k) :=
  (G.gridMap _ _ _ _ (back_fits k)).map q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midBoth_edge (q : G.MidSpace (slots k)) :
    G.endFrame (both k) (edgeFrame k) (G.midBoth q) = outer (G.midGrid k q) := by
  funext S
  change G.midAt (both k) (fun i => edgeFrame k i (endCode (fun _ => 0) S i)) _ =
      G.midAt (slots k) (midCode S ∅) _
  rw [midBoth,G.midAt_map _ _ _ _ (back_fits k) q _ (edge_in_both S)]
  apply congrArg (fun x => G.midAt (slots k) x q)
  funext i
  by_cases h : i ∈ S <;> simp [edgeFrame,midCode,frame,back,endCode,h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midBoth_part (q : G.MidSpace (slots k)) (S : V k) :
    G.endFrame (both k) (subFrame S) (G.midBoth q) = G.midGrid k q S := by
  funext T
  change G.midAt (both k) (fun i => subFrame S i (endCode (fun _ => 0) T i)) _ =
      G.midAt (slots k) (midCode S T) _
  rw [midBoth,G.midAt_map _ _ _ _ (back_fits k) q _ (sub_in_both S T)]
  apply congrArg (fun x => G.midAt (slots k) x q)
  funext i
  by_cases h : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [subFrame,midCode,frame,back,endCode,h,ht]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midWide_outer (q : G.MidSpace (wide k)) :
    outer (fun S => G.byFrame (wide k) (subFrame S) q) =
      G.byFrame (wide k) (edgeFrame k) q := by
  funext S T
  unfold outer
  apply G.byFrame_congr
  intro i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [midCode,edgeFrame,subFrame,frame,hs,ht]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midWide_coherent (q : G.MidSpace (wide k)) :
    Coherent (fun S => G.byFrame (wide k) (subFrame S) q) := by
  intro i S T _ hi
  funext R
  apply G.byFrame_congr
  intro j
  by_cases h : j = i
  · subst j
    by_cases hr : i ∈ R <;> simp [midCode,subFrame,frame,hi,hr]
  · simp [subFrame,h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midAvg_refine [Finite ι] (w : Grid k G.Space) (hw : w ∈ Set.range (G.midGrid k))
    (f : C(Grid k G.Space,ℝ)) (g : V k → C(Grid k G.Space,ℝ)) (r : ℝ)
    (h : ∀ Y : V k → Grid k G.Space, Coherent Y → r ≤ f (outer Y) + ∑ S, g S (Y S)) :
    r ≤ G.midAvg (outer w) f + ∑ S, G.midAvg (w S) (g S) := by
  obtain ⟨q,rfl⟩ := hw
  let D := G.gridAvg (wide k) (both k) (wide_sub _)
  let F := f.comp (G.byFrame (wide k) (edgeFrame k))
  let H := fun S => (g S).comp (G.byFrame (wide k) (subFrame S))
  have hr : r ≤ D.avg (F + ∑ S, H S) (G.midBoth q) := by
    refine le_trans (D.avg_support (ContinuousMap.const _ r) _ r (fun _ _ => rfl)).symm.le
      (D.avg_mono ?_)
    intro p _
    specialize h _ (G.midWide_coherent p)
    rw [G.midWide_outer] at h
    rw [ContinuousMap.add_apply,ContinuousMap.sum_apply]
    exact h
  rw [map_add,map_sum,ContinuousMap.add_apply,ContinuousMap.sum_apply] at hr
  refine hr.trans_eq (congrArg₂ (· + ·) ?_ (sum_congr rfl ?_))
  · rw [← G.midBoth_edge,G.byFrame_avg (wide_sub _) (edge_compat k)]
  · intro S _
    rw [← G.midBoth_part,G.byFrame_avg (wide_sub _) (sub_compat S)]
end
end

             
section
open Finset E396Mid

variable {ι : Type} {k : ℕ} {w : ι → ℕ} {c : V k → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.top_face (hc : E396WCube w c) (a : Fin k) :
    E396WCube w (fun S => c (insert a S)) := by
  obtain ⟨h,hh,he⟩ := hc
  simp only [he,e396_cube_term_sum,← e396_wterm_erase]
  exact E396WCube.sum _ _ (fun U _ => E396WCube.term (fun i hi =>
    hh U i (hi.trans_le (card_le_card (erase_subset _ _)))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.bot_face (hc : E396WCube w c) (a : Fin k) :
    E396WCube w (fun S => c (S.erase a)) := by
  obtain ⟨h,hh,he⟩ := hc
  simp only [he,e396_cube_term_sum]
  apply E396WCube.sum _ (fun U S => e396_wterm U (h U) (S.erase a))
  intro U _
  by_cases ha : a ∈ U
  · simp only [e396_wterm_zero _ ha (notMem_erase _ _)]
    exact .const 0
  · have H (S : V k) : U ⊆ S.erase a ↔ U ⊆ S := by
      exact ⟨fun h => h.trans (erase_subset _ _), fun h i hi =>
        mem_erase.mpr ⟨by intro h';exact ha (h' ▸ hi),h hi⟩⟩
    simp only [e396_wterm,H]
    exact .term (I:=U) (h:=h U) (hh U)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.lift_glue (G : E396Nil ι) (a : Fin k) (c d e : V k → G.Space)
    (hc : c ∈ G.cubes k) (hd : d ∈ G.cubes k) (_he : e ∈ G.cubes k) (h : Glue a c d e) :
    ∃ c' d' e', E396WCube G.w c' ∧ E396WCube G.w d' ∧ E396WCube G.w e' ∧
      G.proj ∘ c' = c ∧ G.proj ∘ d' = d ∧ G.proj ∘ e' = e ∧ Glue a c' d' e' := by
  obtain ⟨x,hx,he₁⟩ := hc
  obtain ⟨y,hy,he₂⟩ := hd
  let s := fun S : V k => x (insert a S)
  let t := fun S : V k => y (S.erase a)
  let r := fun S => G.mul (G.inv (t S)) (s S)
  let z := fun S => G.mul (y S) (r S)
  let f := fun S => G.mul (x S) (G.mul (G.inv (s S)) (z S))
  have hs : E396WCube G.w s := hx.top_face a
  have ht : E396WCube G.w t := hy.bot_face a
  have hr : E396WCube G.w r := G.cubeProduct_of_poly _ _ _ (G.cube_inv ht) hs
  have hz : E396WCube G.w z := G.cubeProduct_of_poly _ _ _ hy hr
  have hf : E396WCube G.w f := G.cubeProduct_of_poly _ _ _ hx
    (G.cubeProduct_of_poly _ _ _ (G.cube_inv hs) hz)
  have hi (S : V k) : e396_intPoint (r S) := by
    apply (G.proj_eq_iff (t S) (s S)).mp
    unfold s t
    rw [← he₂,← he₁,← (h _ (notMem_erase a S)).2.1,insert_erase_eq_insert]
  have hzd (S : V k) : G.proj (z S) = d S := (G.proj_mul_int _ (hi _)).trans (he₂ S).symm
  have ha (S : V k) (hS : a ∉ S) : z S = s S := by
    unfold z r t
    rw [erase_eq_of_notMem hS,G.mul_inv_cancel]
  have h₀ (S : V k) (hS : a ∉ S) : f S = x S := by
    unfold f
    rw [ha _ hS,G.inv_mul,G.mul_zero]
  have h₁ (S : V k) : f (insert a S) = z (insert a S) := by
    unfold f s
    rw [insert_idem,G.mul_inv_cancel]
  refine ⟨x,z,f,hx,hz,hf,(funext he₁).symm,funext hzd,?_,
    fun S hS => ⟨(h₀ S hS).symm,(ha S hS).symm,(h₁ S).symm⟩⟩
  funext S
  by_cases hS : a ∈ S
  · have hv := (h _ (notMem_erase a S)).2.2
    rw [insert_erase hS] at hv
    have hu := h₁ (S.erase a)
    rw [insert_erase hS] at hu
    exact (congrArg G.proj hu).trans ((hzd _).trans hv)
  · exact (congrArg G.proj (h₀ S hS)).trans ((he₁ _).symm.trans (h S hS).1)
end

             
section
open Finset E396Mid E396Shape
noncomputable section

variable {ι B : Type} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Glue.middle {i : Fin k} {c d e d' : V k → B}
    (h : Glue i c d e) (h' : Glue i c d' e) : d = d' := by
  funext S
  by_cases hi : i ∈ S
  · have H := (h _ (notMem_erase i S)).2.2.trans (h' _ (notMem_erase i S)).2.2.symm
    rwa [insert_erase hi] at H
  exact (h S hi).2.1.symm.trans (h' S hi).2.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.stem (i : Fin k) : Layout k := fun j => if j = i then {0,1} else {0}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.twig (i : Fin k) : Layout k :=
  fun j => if j = i then univ else {0,2}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.longCode (i : Fin k) := fun j => if j = i then (1 : Fin 3) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.longFrame (i : Fin k) : Frame k :=
  fun j => frame none (some (longCode i j)) (some 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.restFrame (i : Fin k) : Frame k :=
  fun j => frame (if j = i then some 0 else none) (some (longCode i j)) (some 2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.stem_sub (i j : Fin k) : stem i j ⊆ twig i j := by
  by_cases h : j = i <;> simp [stem,twig,h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.edge_twig (i : Fin k) :
    Compatible (twig i) (stem i) (edgeFrame k) := by
  intro j
  by_cases h : j = i <;> simp only [twig,stem,edgeFrame,h,ite_true,ite_false] <;> decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.long_twig (i : Fin k) :
    Compatible (twig i) (stem i) (longFrame i) := by
  intro j
  by_cases h : j = i <;> simp only [twig,stem,longFrame,longCode,h,ite_true,ite_false] <;> decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.rest_twig (i : Fin k) :
    Compatible (twig i) (stem i) (restFrame i) := by
  intro j
  by_cases h : j = i <;> simp only [twig,stem,restFrame,longCode,h,ite_true,ite_false] <;> decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.short_stem (i j : Fin k) : (0 : Fin 3) ∈ stem i j := by
  by_cases h : j = i <;> simp [stem,h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.long_stem (i j : Fin k) : longCode i j ∈ stem i j := by
  by_cases h : j = i <;> simp [stem,longCode,h]

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.byFrame_glue (i : Fin k) {U : Layout k} (q : G.MidSpace U) :
    Glue i (G.byFrame U (edgeFrame k) q) (G.byFrame U (restFrame i) q)
      (G.byFrame U (longFrame i) q) := by
  intro S hs
  refine ⟨?_,?_,?_⟩ <;> funext T <;> apply G.byFrame_congr <;> intro j <;>
    by_cases h : j = i <;> by_cases ht : j ∈ T <;>
      simp only [edgeFrame,longFrame,restFrame,longCode,midCode,mem_insert,h,
        ite_true,ite_false,frame,false_or,true_or] <;>
      simp_all

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.outer_byFrame {U : Layout k} (F : Frame k) (q : G.MidSpace U) :
    outer (G.byFrame U F q) = G.endFrame U F q := by
  funext S
  simp only [outer,byFrame,G.midMove_apply,midCode_empty,endFrame,G.midEnd_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.endFrame_glue (i : Fin k) {U : Layout k} (q : G.MidSpace U) :
    Glue i (G.endFrame U (edgeFrame k) q) (G.endFrame U (restFrame i) q)
      (G.endFrame U (longFrame i) q) := by
  rw [← G.outer_byFrame,← G.outer_byFrame,← G.outer_byFrame]
  intro S hs
  obtain ⟨h₁,h₂,h₃⟩ := G.byFrame_glue i q S hs
  exact ⟨congrFun h₁ ∅,congrFun h₂ ∅,congrFun h₃ ∅⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midEnd_recover {U : Layout k} {a : Fin k → Fin 3}
    (ha : ∀ i, a i ∈ U i) (z : Finset (Fin k × Fin 3) → ι → ℝ)
    {c : V k → ι → ℝ} (hc : E396WCube G.w c)
    (he : ∀ T, z (T.map (embed a)) = c T) :
    G.endFrame U (fun i => frame none (some (a i)) (some 2))
      ((G.config (grid U)).proj (G.recover (grid U) z)) = G.proj ∘ c := by
  funext T
  have E : (fun i => frame none (some (a i)) (some 2) (endCode (fun _ => 0) T i)) =
      endCode a T := by
    funext j
    by_cases h : j ∈ T <;> simp [endCode,frame,h]
  simp only [endFrame,G.midEnd_apply,Equiv.refl_symm,Equiv.refl_apply,E,
    G.midAt_proj U _ _ (ok_endCode ha T),vert_endCode,G.mid_recover ha z hc he,Function.comp_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midGlue_realize (i : Fin k) (c d e : V k → G.Space)
    (hc : c ∈ G.cubes k) (hd : d ∈ G.cubes k) (he : e ∈ G.cubes k) (h : Glue i c d e) :
    ∃ q : G.MidSpace (stem i), G.endFrame (stem i) (edgeFrame k) q = c ∧
      G.endFrame (stem i) (restFrame i) q = d ∧ G.endFrame (stem i) (longFrame i) q = e := by
  obtain ⟨x,y,t,hx,_,ht,rfl,rfl,rfl,h'⟩ := G.lift_glue i c d e hc hd he h
  let z := fun T : Finset (Fin k × Fin 3) =>
    if (i,1) ∈ T then t (T.image Prod.fst) else x (T.image Prod.fst)
  let q := (G.config (grid (stem i))).proj (G.recover (grid (stem i)) z)
  have hc' : G.endFrame (stem i) (edgeFrame k) q = G.proj ∘ x := by
    apply G.midEnd_recover (short_stem i) z hx
    intro T
    simp only [z,fst_embed,embed_mem]
    simp
  have he' : G.endFrame (stem i) (longFrame i) q = G.proj ∘ t := by
    apply G.midEnd_recover (long_stem i) z ht
    intro T
    simp only [z,fst_embed,embed_mem]
    by_cases hi : i ∈ T
    · simp [longCode,hi]
    · simp [hi,(h' _ hi).1]
  refine ⟨q,hc',?_,he'⟩
  have hm := G.endFrame_glue i q
  rw [hc',he'] at hm
  exact hm.middle h
end
end

               
section
open Finset E396Mid E396Shape
noncomputable section

variable {ι : Type} {k : ℕ} (G : E396Nil ι) [Finite ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midAvg_glue (i : Fin k) (c d e : V k → G.Space)
    (hc : c ∈ G.cubes k) (hd : d ∈ G.cubes k) (he : e ∈ G.cubes k) (h : Glue i c d e)
    (f g l : C(Grid k G.Space,ℝ)) (r : ℝ)
    (hp : ∀ u ∈ Set.range (G.midGrid k), ∀ v ∈ Set.range (G.midGrid k),
      ∀ w ∈ Set.range (G.midGrid k), outer u = c → outer v = d →
      outer w = e → Glue i u v w → l w - f u - g v = r) :
    G.midAvg e l - G.midAvg c f - G.midAvg d g = r := by
  obtain ⟨q,rfl,rfl,rfl⟩ := G.midGlue_realize i c d e hc hd he h
  rw [G.byFrame_avg (stem_sub i) (long_twig i),G.byFrame_avg (stem_sub i) (edge_twig i),
    G.byFrame_avg (stem_sub i) (rest_twig i),
    ← ContinuousMap.sub_apply,← map_sub,← ContinuousMap.sub_apply,← map_sub]
  apply E396Nil.Exact.avg_support
  intro p hq
  apply hp _ (G.byFrame_mem (edge_twig i) p) _ (G.byFrame_mem (rest_twig i) p) _
    (G.byFrame_mem (long_twig i) p) _ _ _ (G.byFrame_glue i p)
  · rw [G.byFrame_outer (stem_sub i) (edge_twig i),hq]
  · rw [G.byFrame_outer (stem_sub i) (rest_twig i),hq]
  · rw [G.byFrame_outer (stem_sub i) (long_twig i),hq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.midKernel (k : ℕ) : E396Mid.Kernel (G.cubes k) where
  good := Set.range (G.midGrid k)
  cube := by
    rintro _ ⟨q,rfl⟩
    rw [G.midGrid_outer]
    exact G.midCorner_mem _
  part := by rintro _ ⟨q,rfl⟩; exact G.midGrid_part q
  coherent := by rintro _ ⟨q,rfl⟩; exact G.midGrid_coherent q
  closed :=
    have := G.instT2
    have := (G.config (grid (slots k))).instCompact
    (isCompact_range (G.midGrid k).continuous).isClosed
  perm_cube := G.mid_rotate_mem
  perm_good := G.mid_perm_mem
  avg := G.midAvg
  unit := fun c _ r => G.midAvg_unit c r
  mono := fun _ h _ _ => G.midAvg_mono h
  cont := G.midAvg_cont
  perm := G.midAvg_perm
  glue := G.midAvg_glue
  refine := G.midAvg_refine
end
end

             
section
open Finset E396Mid E396Shape
noncomputable section

variable {ι : Type} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.baseLayout (k : ℕ) : Layout k := fun _ => {0}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.headFrame (k : ℕ) : Frame k := fun _ => frame none (some 0) (some 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.head_compat (k : ℕ) : Compatible (both k) (baseLayout k) (headFrame k) := by
  intro i
  change Fits {0,1} {0} (frame none (some 0) (some 1))
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.head_wide (k : ℕ) : Compatible (wide k) (baseLayout k) (headFrame k) := by
  intro i
  change Fits univ {0} (frame none (some 0) (some 1))
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.base_sub (k : ℕ) (i : Fin k) : baseLayout k i ⊆ both k i := by
  simp [baseLayout,both]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.base_back (k : ℕ) :
    e396_gridFits (baseLayout k) (outerSlots k) (Equiv.refl _) (fun _ => back) := by
  intro i
  change ∀ b, e396_gridOk {0} b → e396_gridOk {0} (back b)
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.head_in_base (S : V k) (i : Fin k) :
    e396_gridOk (baseLayout k i) (headFrame k i (endCode (fun _ => 0) S i)) :=
  e396_grid_base (outer_sub k) (head_compat k).exact i _ (ok_endCode (end_zero k) S i)

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.midPair (k : ℕ) :
    C(G.MidSpace (wide k),Grid k G.Space × Grid k G.Space) where
  toFun p := (G.byFrame (wide k) (headFrame k) p, G.byFrame (wide k) (edgeFrame k) p)
  continuous_toFun := (G.byFrame _ _).continuous.prodMk (G.byFrame _ _).continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.midRoot (k : ℕ) := G.endFrame (baseLayout k) (headFrame k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midRoot_mem (q : G.MidSpace (baseLayout k)) : G.midRoot k q ∈ G.cubes k := by
  unfold midRoot endFrame
  rw [G.midEnd_eq (e396_grid_base (outer_sub k) (head_compat k).exact)]
  exact G.midCorner_mem _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midRoot_onto {c : V k → G.Space} (hc : c ∈ G.cubes k) :
    ∃ q, G.midRoot k q = c := by
  obtain ⟨q,rfl⟩ := G.midCorner_onto hc
  refine ⟨(G.gridMap _ _ _ _ (base_back k)).map q,?_⟩
  funext S
  change G.midAt (baseLayout k) (fun i => headFrame k i (endCode (fun _ => 0) S i)) _ =
      G.midAt (outerSlots k) _ _
  rw [G.midAt_map _ _ _ _ (base_back k) q _ (head_in_base S)]
  apply congrArg (fun x => G.midAt (outerSlots k) x q)
  funext i
  by_cases h : i ∈ S <;> simp [headFrame,frame,back,endCode,h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midPair_head (p : G.MidSpace (wide k)) :
    G.byFrame (wide k) (headFrame k) p = G.byFrame (both k) (headFrame k)
      ((G.gridAvg (wide k) (both k) (wide_sub _)).res.map p) := by
  funext S T
  exact (G.midAt_res (wide_sub _) p _
    (e396_grid_image _ _ _ _ (head_compat k).grid _ (midCode_ok S T))).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midPair_edge (q : G.MidSpace (both k)) :
    G.endFrame (both k) (edgeFrame k) q = G.midRoot k
      ((G.gridAvg (both k) (baseLayout k) (base_sub k)).res.map q) := by
  funext S
  refine Eq.trans ?_ (G.midAt_res (base_sub k) q _ (head_in_base S)).symm
  apply congrArg (fun x => G.midAt (both k) x q)
  funext i
  by_cases h : i ∈ S <;> simp [edgeFrame,headFrame,frame,endCode,h]

variable [Finite ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midPair_tower (F : C(G.MidSpace (wide k),ℝ)) :
    (G.gridAvg (both k) (baseLayout k) (base_sub k)).avg
      ((G.gridAvg (wide k) (both k) (wide_sub _)).avg F) =
      (G.gridAvg (wide k) (baseLayout k) (wide_sub _)).avg F :=
  G.config_tower _ _ _ (e396_grid_mono (wide_sub (both k))) rfl
    (e396_grid_mono (base_sub k)) rfl F

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midPair_cond (L : C(Grid k G.Space × Grid k G.Space,ℝ))
    (q : G.MidSpace (both k)) :
    (G.gridAvg (wide k) (both k) (wide_sub _)).avg (L.comp (G.midPair k)) q =
      G.midAvg (G.endFrame (both k) (edgeFrame k) q)
        (L.curry (G.byFrame (both k) (headFrame k) q)) := by
  rw [G.byFrame_avg (wide_sub _) (edge_compat k)]
  apply E396Nil.Exact.avg_congr
  intro p hp
  change L (G.byFrame (wide k) (headFrame k) p,_) = L (G.byFrame (both k) (headFrame k) q,_)
  rw [G.midPair_head,hp]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midPair_double (L : C(Grid k G.Space × Grid k G.Space,ℝ))
    (q : G.MidSpace (baseLayout k)) (T : C(Grid k G.Space,ℝ))
    (hT : ∀ u, T u = G.midAvg (G.midRoot k q) (L.curry u)) :
    (G.gridAvg (wide k) (baseLayout k) (wide_sub _)).avg (L.comp (G.midPair k)) q =
      G.midAvg (G.midRoot k q) T := by
  rw [← G.midPair_tower,G.byFrame_avg (base_sub k) (head_compat k)]
  apply E396Nil.Exact.avg_congr
  intro p hp
  rw [G.midPair_cond,G.midPair_edge,hp,ContinuousMap.comp_apply,hT]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midPair_single (L : C(Grid k G.Space,ℝ)) (q : G.MidSpace (baseLayout k)) :
    (G.gridAvg (wide k) (baseLayout k) (wide_sub _)).avg
      (L.comp (G.byFrame (wide k) (headFrame k))) q =
      G.midAvg (G.midRoot k q) L :=
  (G.byFrame_avg (wide_sub _) (head_wide k) q L).symm
end
end

             
section
open Finset E396Mid E396Shape E396Rank
open scoped BigOperators
noncomputable section

variable {A B : Type} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.axes (k : ℕ) (A : Type) :
    ((Fin k → A) × (Fin k → A) × (Fin k → A)) ≃ (Fin k × Fin 3 → A) where
  toFun x p := if p.2 = 0 then x.1 p.1 else if p.2 = 1 then x.2.1 p.1 else x.2.2 p.1
  invFun u := (fun i => u (i,0), fun i => u (i,1), fun i => u (i,2))
  left_inv x := by simp
  right_inv u := by
    funext ⟨i,j⟩
    fin_cases j <;> rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.axes_expect [Fintype A] (F : (Fin k × Fin 3 → A) → ℝ) :
    (𝔼 u, F u) = 𝔼 h, 𝔼 t, 𝔼 t', F (axes k A (h,t,t')) := by
  rw [← Fintype.expect_equiv (axes k A) _ F (fun _ => rfl)]
  simp only [← univ_product_univ,expect_product]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.axisRead (s : Fin 3) (S T : V k) (i : Fin k) : Label :=
  frame none (some 0) (some s) (midCode S T i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.axisRead_ok (s : Fin 3) (S T : V k) (i : Fin k) :
    e396_gridOk (wide k i) (axisRead s S T i) := fun _ _ => mem_univ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.axisVert (s : Fin 3) (S T : V k) : (grid (wide k)).top :=
  ⟨e396_gridVert (axisRead s S T),(e396_gridVert_iff _).mpr (axisRead_ok _ _ _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.baseVert (T : (grid (baseLayout k)).top) : (grid (wide k)).top :=
  ⟨T.val,e396_grid_mono (wide_sub (baseLayout k)) T.property⟩

variable [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.vert_sum (x : Fin k → Label) (u : Fin k × Fin 3 → A) :
    (∑ p ∈ e396_gridVert x, u p) =
      ∑ i, (x i).elim 0 (fun j => u (i,j)) := by
  rw [e396_gridVert,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  cases h : x i with
  | none => simp [h]
  | some j => simp [h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.sum_mask (h : Fin k → A) (S : V k) :
    (∑ i, E396Anchor.mask h S i) = ∑ i ∈ S, h i := by
  simp [E396Anchor.mask]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.axis_corner (s : Fin 3) (S T : V k) (z : A) (h t : Fin k → A)
    (u : Fin k × Fin 3 → A) (hh : ∀ i, u (i,0) = h i) (ht : ∀ i, u (i,s) = t i) :
    z + ∑ p ∈ (axisVert s S T).val, u p =
      corner (corner z h S) (E396Anchor.branch h t S) T := by
  change z + ∑ p ∈ e396_gridVert _, u p = _
  rw [vert_sum,corner,corner,add_assoc,← sum_mask h S,← sum_mask _ T,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hs : i ∈ S <;> by_cases he : i ∈ T <;>
    simp [axisRead,midCode,frame,E396Anchor.mask,E396Anchor.branch,hs,he,ht,hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.baseRecord (b : A → B) (z : A) (h : Fin k → A)
    (T : (grid (baseLayout k)).top) := b (z + ∑ p ∈ T.val, h p.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.base_corner (z : A) (h t t' : Fin k → A)
    (T : (grid (baseLayout k)).top) :
    z + ∑ p ∈ (baseVert T).val, axes k A (h,t,t') p =
      z + ∑ p ∈ T.val, h p.1 := by
  congr 1
  apply sum_congr rfl
  rintro ⟨i,j⟩ hj
  have he : j = 0 := mem_singleton.mp (((e396_grid_iff _ _).mp T.property _ _ hj).1)
  subst j
  rfl

variable [TopologicalSpace B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.recordMap (k : ℕ) (B : Type) [TopologicalSpace B] (s : Fin 3) :
    C(((grid (wide k)).top → B), Grid k B) where
  toFun q S T := q (axisVert s S T)
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => continuous_apply _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.pairMap (k : ℕ) (B : Type) [TopologicalSpace B] :
    C(((grid (wide k)).top → B), Grid k B × Grid k B) where
  toFun q := (recordMap k B 1 q, recordMap k B 2 q)
  continuous_toFun := (recordMap _ _ _).continuous.prodMk (recordMap _ _ _).continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.baseMap (k : ℕ) (B : Type) [TopologicalSpace B] :
    C(((grid (wide k)).top → B), ((grid (baseLayout k)).top → B)) where
  toFun q T := q (baseVert T)
  continuous_toFun := continuous_pi fun _ => continuous_apply _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.baseMap_eq (b : A → B) (z : A) (h t t' : Fin k → A) :
    baseMap k B (fun T => b (z + ∑ p ∈ T.val, axes k A (h,t,t') p)) =
      baseRecord b z h := by
  funext T
  exact congrArg b (base_corner z h t t' T)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.pairMap_eq (b : A → B) (z : A) (h t t' : Fin k → A) :
    pairMap k B (fun T => b (z + ∑ p ∈ T.val, axes k A (h,t,t') p)) =
      (E396Anchor.midRecord b z h t,E396Anchor.midRecord b z h t') := by
  apply Prod.ext
  · funext S T
    exact congrArg b (axis_corner 1 S T z h t (axes k A (h,t,t')) (fun _ => rfl) (fun _ => rfl))
  · funext S T
    exact congrArg b (axis_corner 2 S T z h t' (axes k A (h,t,t')) (fun _ => rfl) (fun _ => rfl))
end
end

                 
section
open Finset E396Mid E396Shape Filter Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} {k : ℕ} (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.midLaw (k : ℕ) := G.gridAvg (wide k) (baseLayout k) (wide_sub _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midBaseRead (p : G.MidSpace (wide k)) :
    baseMap k G.Space (G.configMap (grid (wide k)) p) =
      G.configMap (grid (baseLayout k)) ((G.midLaw k).res.map p) := by
  obtain ⟨u,rfl⟩ := (G.config (grid (wide k))).proj_surjective p
  funext T
  exact congrArg G.proj (G.gridAvg_val (wide_sub _) u T.property).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midPairRead (p : G.MidSpace (wide k)) :
    pairMap k G.Space (G.configMap (grid (wide k)) p) = G.midPair k p := by
  apply Prod.ext
  · funext S T
    exact (G.midAt_ok (wide k) _ p (axisRead_ok 1 S T)).symm
  · funext S T
    exact (G.midAt_ok (wide k) _ p (axisRead_ok 2 S T)).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.midProbe (f : C(((grid (baseLayout k)).top → G.Space),ℝ))
    (L : C(Grid k G.Space × Grid k G.Space,ℝ)) :
    C(((grid (wide k)).top → G.Space),ℝ) :=
  f.comp (baseMap k G.Space) * L.comp (pairMap k G.Space)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midProbe_haar [Finite ι] (f : C(((grid (baseLayout k)).top → G.Space),ℝ))
    (L : C(Grid k G.Space × Grid k G.Space,ℝ)) :
    (G.config (grid (wide k))).haar ((G.midProbe f L).comp (G.configMap (grid (wide k)))) =
      (G.config (grid (baseLayout k))).haar
        (f.comp (G.configMap (grid (baseLayout k))) * (G.midLaw k).avg (L.comp (G.midPair k))) := by
  rw [← (G.midLaw k).avg_pull_mul, (G.midLaw k).avg_haar]
  congr 1
  ext p
  simp only [midProbe,ContinuousMap.comp_apply,ContinuousMap.mul_apply,G.midPairRead,G.midBaseRead]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midProbe_axes (f : C(((grid (baseLayout k)).top → G.Space),ℝ))
    (L : C(Grid k G.Space × Grid k G.Space,ℝ)) {p : ℕ} [NeZero p] (g : ℝ → ι → ℝ)
    (z : ZMod p) (h t t' : Fin k → ZMod p) :
    G.midProbe f L (G.configValue (grid (wide k)) g z (axes k (ZMod p) (h,t,t'))) =
      f (baseRecord (fun y : ZMod p => G.proj (g y.val)) z h) *
        L (E396Anchor.midRecord (fun y : ZMod p => G.proj (g y.val)) z h t,
           E396Anchor.midRecord (fun y : ZMod p => G.proj (g y.val)) z h t') := by
  unfold midProbe
  rw [ContinuousMap.mul_apply,ContinuousMap.comp_apply,ContinuousMap.comp_apply]
  exact congrArg₂ (· * ·)
    (congrArg f (baseMap_eq (fun y : ZMod p => G.proj (g y.val)) z h t t'))
    (congrArg L (pairMap_eq (fun y : ZMod p => G.proj (g y.val)) z h t t'))

variable {G} [Fintype ι] [DecidableEq ι] {w : E396Window}
    {P : ℕ → ℕ} [∀ X, NeZero (P X)] {g : ℕ → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.midProbe_limit (hbal : G.Balanced w g) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (g X)) (hp : ∀ X, G.Period (g X) (P X))
    (hr : (G.config (grid (wide k))).Ready w.u)
    (f : C(((grid (baseLayout k)).top → G.Space),ℝ)) (L : C(Grid k G.Space × Grid k G.Space,ℝ)) :
    Tendsto (fun X => 𝔼 z : ZMod (P X), 𝔼 h : Fin k → ZMod (P X),
      f (baseRecord (fun y : ZMod (P X) => G.proj (g X y.val)) z h) *
        𝔼 t, 𝔼 t', L (E396Anchor.midRecord (fun y : ZMod (P X) => G.proj (g X y.val)) z h t,
          E396Anchor.midRecord (fun y : ZMod (P X) => G.proj (g X y.val)) z h t')) w.base
      (𝓝 ((G.config (grid (baseLayout k))).haar
        (f.comp (G.configMap (grid (baseLayout k))) * (G.midLaw k).avg (L.comp (G.midPair k))))) := by
  rw [← G.midProbe_haar]
  refine (hbal.free ht hg hp rfl hr (G.midProbe f L)).congr' (Eventually.of_forall ?_)
  intro X
  apply expect_congr rfl
  intro z _
  rw [axes_expect]
  simp only [G.midProbe_axes,mul_expect]
end
end

                 
section
open Finset E396Mid E396Shape Filter Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} {k : ℕ} (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.midDetect [Finite ι] (F : C(G.MidSpace (baseLayout k),ℝ))
    (h : ∀ f : C(((grid (baseLayout k)).top → G.Space),ℝ), (∀ y, 0 ≤ f y) →
      (G.config (grid (baseLayout k))).haar (f.comp (G.configMap (grid (baseLayout k))) * F) ≤ 0)
    (q : G.MidSpace (baseLayout k)) : F q ≤ 0 := by
  have := G.instCompact
  have := G.instT2
  obtain ⟨g,hg⟩ := F.exists_extension' (G.configMap_embedding (grid (baseLayout k)))
  let f : C(((grid (baseLayout k)).top → G.Space),ℝ) :=
    ⟨fun y => max (g y) 0,g.continuous.max continuous_const⟩
  let L := f.comp (G.configMap (grid (baseLayout k))) * F
  have he (p : G.MidSpace (baseLayout k)) : L p = max (F p) 0 * F p := by
    change max (g (G.configMap _ p)) 0 * F p = _
    rw [show g (G.configMap _ p) = F p from congrFun hg p]
  have hn (p : G.MidSpace (baseLayout k)) : 0 ≤ L p := by
    rw [he]
    rcases le_total (F p) 0 with hp|hp
    · simp [max_eq_right hp]
    · exact mul_nonneg (le_max_right _ _) hp
  by_contra! hq
  have hp : 0 < L q := by rw [he,max_eq_left hq.le]; exact mul_pos hq hq
  exact ((G.config (grid (baseLayout k))).haar_pos L hn hp).not_ge (h f fun _ => le_max_right _ _)

variable {G} [Fintype ι] [DecidableEq ι] {w : E396Window}
    {P : ℕ → ℕ} [∀ X, NeZero (P X)] {g : ℕ → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.midPair_bound (hbal : G.Balanced w g) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (g X)) (hp : ∀ X, G.Period (g X) (P X))
    (hr : (G.config (grid (wide k))).Ready w.u)
    (L : C(Grid k G.Space × Grid k G.Space,ℝ)) (a : ℝ)
    (h : ∀ᶠ X in w.base, ∀ (z : ZMod (P X)) (h : Fin k → ZMod (P X)),
        (𝔼 t, 𝔼 t', L (E396Anchor.midRecord (fun y : ZMod (P X) => G.proj (g X y.val)) z h t,
          E396Anchor.midRecord (fun y : ZMod (P X) => G.proj (g X y.val)) z h t')) ≤ a)
    (q : G.MidSpace (baseLayout k)) : (G.midLaw k).avg (L.comp (G.midPair k)) q ≤ a := by
  let Q : C(Grid k G.Space × Grid k G.Space,ℝ) := L - ContinuousMap.const _ a
  have hr' : (G.midLaw k).avg (Q.comp (G.midPair k)) q ≤ 0 := by
    apply G.midDetect
    intro f hf
    apply le_of_tendsto (hbal.midProbe_limit ht hg hp hr f Q)
    filter_upwards [h] with X hX
    apply expect_le univ_nonempty
    intro z _
    apply expect_le univ_nonempty
    intro v _
    apply mul_nonpos_of_nonneg_of_nonpos (hf _)
    simp only [Q,ContinuousMap.sub_apply,ContinuousMap.const_apply,expect_sub_distrib,
      Fintype.expect_const]
    exact sub_nonpos.mpr (hX z v)
  change (G.midLaw k).avg (L.comp (G.midPair k) - ContinuousMap.const _ a) q ≤ 0 at hr'
  rw [map_sub,ContinuousMap.sub_apply,(G.midLaw k).avg_support (ContinuousMap.const _ a)
    q a (fun _ _ => rfl),sub_nonpos] at hr'
  exact hr'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.midSingle_limit (hbal : G.Balanced w g) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (g X)) (hp : ∀ X, G.Period (g X) (P X))
    (hr : (G.config (grid (wide k))).Ready w.u)
    (L : C(Grid k G.Space,ℝ)) :
    Tendsto (fun X => 𝔼 z : ZMod (P X), 𝔼 h : Fin k → ZMod (P X), 𝔼 t,
      L (E396Anchor.midRecord (fun y : ZMod (P X) => G.proj (g X y.val)) z h t)) w.base
      (𝓝 ((G.config (grid (baseLayout k))).haar
        ((G.midLaw k).avg (L.comp (G.byFrame (wide k) (headFrame k)))))) := by
  let Q : C(Grid k G.Space × Grid k G.Space,ℝ) := ⟨fun z => L z.1,L.continuous.comp continuous_fst⟩
  have hs := hbal.midProbe_limit ht hg hp hr 1 Q
  have he : (1 : C(((grid (baseLayout k)).top → G.Space),ℝ)).comp (G.configMap _) = 1 := rfl
  rw [he,one_mul] at hs
  refine hs.congr' (Eventually.of_forall ?_)
  intro X
  simp only [Q,ContinuousMap.coe_mk,ContinuousMap.one_apply,one_mul,Fintype.expect_const]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.midTransfer (hbal : G.Balanced w g) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (g X)) (hp : ∀ X, G.Period (g X) (P X))
    (hr : (G.config (grid (wide k))).Ready w.u) :
    (have := G.instCompact; E396Anchor.Transfer w (fun X (z : ZMod (P X)) => G.proj (g X z.val)) (G.midKernel k)) := by
  have := G.instCompact
  constructor
  · intro L a h ε hε
    have hu : (G.config (grid (baseLayout k))).haar
        ((G.midLaw k).avg (L.comp (G.byFrame (wide k) (headFrame k)))) ≤ a := by
      refine le_trans ((G.config (grid (baseLayout k))).haar_mono ?_)
        ((G.config (grid (baseLayout k))).haar_const a).le
      intro q
      rw [midLaw,G.midPair_single]
      exact h _ (G.midRoot_mem q)
    exact ((hbal.midSingle_limit ht hg hp hr L).eventually
      (gt_mem_nhds (hu.trans_lt (lt_add_of_pos_right _ hε)))).mono (fun _ he => le_of_lt he)
  · intro L a h c hc T hT
    obtain ⟨q,rfl⟩ := G.midRoot_onto hc
    have he := hbal.midPair_bound ht hg hp hr L a h q
    rw [midLaw,G.midPair_double L q T hT] at he
    exact he
end
end

                 
section
noncomputable section

variable {ι : Type} (G : E396Nil ι) {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.TruncIdx (d : ℕ) := {i : ι // G.w i < d}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.truncProj (d : ℕ) (x : ι → ℝ) (i : G.TruncIdx d) := x i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.truncSec (d : ℕ) (y : G.TruncIdx d → ℝ) (i : ι) :=
  if hi : G.w i < d then y ⟨i,hi⟩ else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.truncW (d : ℕ) (i : G.TruncIdx d) := G.w i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.truncProj_poly (d : ℕ) :
    E396WMap true G.w (G.truncW d) (G.truncProj d) := fun i => .var i.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.truncSec_poly (d : ℕ) :
    E396WMap true (G.truncW d) G.w (G.truncSec d) := by
  intro i
  by_cases hi : G.w i < d
  · simp only [E396Nil.truncSec,dite_eq_left hi]
    exact .var (w:=G.truncW d) ⟨i,hi⟩
  · simp only [E396Nil.truncSec,dite_eq_right hi]
    exact .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.truncProj_int (d : ℕ) {x : ι → ℝ} (hx : e396_intPoint x) :
    e396_intPoint (G.truncProj d x) := fun i => hx i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.truncSec_int {y : G.TruncIdx d → ℝ} (hy : e396_intPoint y) :
    e396_intPoint (G.truncSec d y) := by
  intro i
  unfold E396Nil.truncSec
  split
  next h => exact hy ⟨i,h⟩
  next _ => exact ⟨0,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.truncProj_sec (y : G.TruncIdx d → ℝ) :
    G.truncProj d (G.truncSec d y) = y := by
  funext i
  simp [E396Nil.truncProj,E396Nil.truncSec,i.property]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.truncSec_proj (x : ι → ℝ) (i : ι) (hi : G.w i < d) :
    G.truncSec d (G.truncProj d x) i = x i := by
  simp [E396Nil.truncSec,E396Nil.truncProj,hi]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.truncMul (d : ℕ) (x y : G.TruncIdx d → ℝ) :=
  G.truncProj d (G.mul (G.truncSec d x) (G.truncSec d y))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.truncInv (d : ℕ) (x : G.TruncIdx d → ℝ) :=
  G.truncProj d (G.inv (G.truncSec d x))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.truncMul_proj (d : ℕ) (x y : ι → ℝ) :
    G.truncMul d (G.truncProj d x) (G.truncProj d y) = G.truncProj d (G.mul x y) := by
  funext i
  exact (G.mul_poly i).agree
    (Sum.elim (G.truncSec d (G.truncProj d x)) (G.truncSec d (G.truncProj d y)))
    (Sum.elim x y) (by
      rintro (j|j) hj
      · exact G.truncSec_proj x j (lt_of_le_of_lt hj i.property)
      · exact G.truncSec_proj y j (lt_of_le_of_lt hj i.property))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.truncInv_proj (d : ℕ) (x : ι → ℝ) :
    G.truncInv d (G.truncProj d x) = G.truncProj d (G.inv x) := by
  funext i
  exact (G.inv_poly i).agree (G.truncSec d (G.truncProj d x)) x
    (fun j hj => G.truncSec_proj x j (hj.trans_lt i.property))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.truncate (d : ℕ) : E396Nil (G.TruncIdx d) where
  w := G.truncW d
  pos i := G.pos i
  mul := G.truncMul d
  inv := G.truncInv d
  assoc x y z := by
    rw [← G.truncProj_sec x,← G.truncProj_sec y,← G.truncProj_sec z]
    simp only [G.truncMul_proj,G.assoc]
  zero_mul x := by
    rw [← G.truncProj_sec x]
    change G.truncMul d (G.truncProj d 0) _ = _
    rw [G.truncMul_proj,G.zero_mul]
  mul_zero x := by
    rw [← G.truncProj_sec x]
    change G.truncMul d _ (G.truncProj d 0) = _
    rw [G.truncMul_proj,G.mul_zero]
  inv_mul x := by
    rw [← G.truncProj_sec x,G.truncInv_proj,G.truncMul_proj,G.inv_mul]
    rfl
  mul_inv x := by
    rw [← G.truncProj_sec x,G.truncInv_proj,G.truncMul_proj,G.mul_inv]
    rfl
  mul_poly := (G.truncProj_poly d).comp (G.mprod ((G.truncSec_poly d).comp .fst)
    ((G.truncSec_poly d).comp .snd))
  inv_poly := (G.truncProj_poly d).comp (G.minv (G.truncSec_poly d))
  int_mul hx hy := G.truncProj_int d (G.int_mul (G.truncSec_int hx) (G.truncSec_int hy))
  int_inv hx := G.truncProj_int d (G.int_inv (G.truncSec_int hx))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.trunc_mul (d : ℕ) (x y : ι → ℝ) :
    G.truncProj d (G.mul x y) = (G.truncate d).mul (G.truncProj d x) (G.truncProj d y) :=
  (G.truncMul_proj d x y).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.trunc_inv (d : ℕ) (x : ι → ℝ) :
    G.truncProj d (G.inv x) = (G.truncate d).inv (G.truncProj d x) :=
  (G.truncInv_proj d x).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.trunc_lt (d : ℕ) (i : G.TruncIdx d) : (G.truncate d).w i < d :=
  i.property

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.trunc_horiz {χ : (G.TruncIdx d → ℝ) → ℝ}
    (hχ : (G.truncate d).Horiz χ) :
    G.Horiz (fun x => χ (G.truncProj d x)) :=
  hχ.comp (G.truncProj_poly d) (G.trunc_mul d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.trunc_proj_surj (d : ℕ) : Function.Surjective (G.truncProj d) :=
  fun y => ⟨_,G.truncProj_sec y⟩
end
end

             
section
open Filter Finset Topology Function MeasureTheory
open scoped Classical ComplexConjugate BigOperators
noncomputable section

variable {ι : Type} {𝕜 : Type} [RCLike 𝕜]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_rectAvg (f : (ι → ℝ) → 𝕜) : List ι → (ι → ℝ) → 𝕜
  | [], x => f x
  | i::l, x => ∫ t : ℝ in 0..1, e396_rectAvg f l (x + e396_axis i t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rectAvg_cont [Finite ι] {f : (ι → ℝ) → 𝕜} (hf : Continuous f) (l : List ι) :
    Continuous (e396_rectAvg f l) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    let F (x : ι → ℝ) (t : ℝ) := e396_rectAvg f l (x + e396_axis i t)
    have h : Continuous F.uncurry :=
      ih.comp (continuous_fst.add ((e396_continuous_axis i).comp continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rectAvg_int [Finite ι] (f : C((ι → ℝ),𝕜)) (l : List ι) (i : ι) (x : ι → ℝ) :
    IntervalIntegrable (fun t => e396_rectAvg f l (x + e396_axis i t)) volume 0 1 :=
  ((e396_rectAvg_cont f.continuous l).comp
    (continuous_const.add (e396_continuous_axis i))).intervalIntegrable _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_rectLinear [Finite ι] (l : List ι) (x : ι → ℝ) :
    C((ι → ℝ),𝕜) →ₗ[𝕜] 𝕜 where
  toFun := fun f => e396_rectAvg f l x
  map_add' := by
    intro f g
    induction l generalizing x with
    | nil => rfl
    | cons i l ih =>
      simp only [e396_rectAvg,ih]
      exact intervalIntegral.integral_add (e396_rectAvg_int f l i x) (e396_rectAvg_int g l i x)
  map_smul' := by
    intro a f
    induction l generalizing x with
    | nil => rfl
    | cons i l ih =>
      simp only [e396_rectAvg,ih,RingHom.id_apply]
      exact intervalIntegral.integral_smul _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rectAvg_const (l : List ι) (x : ι → ℝ) (c : 𝕜) :
    e396_rectAvg (fun _ => c) l x = c := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [e396_rectAvg,ih,intervalIntegral.integral_const, sub_zero,one_smul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rectAvg_periodic (f : (ι → ℝ) → 𝕜) (l : List ι)
    (a : ι → ℝ) (h : ∀ x, f (x+a) = f x) (x : ι → ℝ) :
    e396_rectAvg f l (x+a) = e396_rectAvg f l x := by
  induction l generalizing x with
  | nil => exact h x
  | cons i l ih =>
    rw [e396_rectAvg,e396_rectAvg]
    congr 1
    funext t
    rw [add_right_comm,ih]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rectAvg_invariant (f : (ι → ℝ) → 𝕜) (l : List ι)
    (hp : ∀ i ∈ l, ∀ x, f (x + e396_axis i 1) = f x)
    (x y : ι → ℝ) (he : ∀ j ∉ l, x j = y j) :
    e396_rectAvg f l x = e396_rectAvg f l y := by
  induction l generalizing x y with
  | nil =>
    rw [show x = y from funext (fun j => he j (by simp))]
  | cons i l ih =>
    let F (t : ℝ) := e396_rectAvg f l (x + e396_axis i t)
    have hper : Periodic F 1 := by
      intro t
      unfold F
      rw [show x + e396_axis i (t+1) = x + e396_axis i t + e396_axis i 1 by
        ext j; by_cases h : j=i <;> simp [e396_axis,h,add_assoc]]
      exact e396_rectAvg_periodic f l _ (hp i List.mem_cons_self) _
    let z := y i - x i
    have hh : ∀ t, e396_rectAvg f l (y + e396_axis i t) = F (z+t) := by
      intro t
      apply ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))
      intro j hj
      by_cases h : j = i
      · subst j
        simp only [Pi.add_apply, e396_axis, ↓reduceIte,z]
        ring
      simp [e396_axis,h,he j (by simp [h,hj])]
    rw [e396_rectAvg,e396_rectAvg]
    simp_rw [hh]
    rw [intervalIntegral.integral_comp_add_left F,add_zero]
    simpa only [zero_add] using hper.intervalIntegral_add_eq 0 z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rectAvg_mem (f : (ι → ℝ) → 𝕜) (l : List ι) (hl : l.Nodup) (x : ι → ℝ)
    {P : 𝕜 → Prop} (hp : ∀ F : ℝ → 𝕜, (∀ t ∈ Set.Icc (0:ℝ) 1, P (F t)) →
      P (∫ t in (0:ℝ)..1, F t))
    (hf : ∀ a : ι → ℝ, a ∈ Set.Icc 0 1 → (∀ j ∉ l, a j = 0) → P (f (x+a))) :
    P (e396_rectAvg f l x) := by
  induction l generalizing x with
  | nil =>
    have h := hf 0 ⟨le_rfl,fun _ => zero_le_one⟩ (fun _ _ => rfl)
    rw [add_zero] at h
    exact h
  | cons i l ih =>
    rw [e396_rectAvg]
    apply hp
    intro t ht
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    apply ih hl
    intro a ha he
    rw [add_assoc]
    apply hf
    · constructor
      · intro j
        by_cases h : j=i
        · simpa only [Pi.zero_apply, Pi.add_apply,e396_axis,h,↓reduceIte,he i hi,add_zero] using ht.1
        · simp only [Pi.zero_apply,Pi.add_apply,e396_axis,h,↓reduceIte,zero_add]
          exact ha.1 j
      · intro j
        by_cases h : j=i
        · simpa only [Pi.one_apply,Pi.add_apply,e396_axis,h,↓reduceIte,he i hi,add_zero] using ht.2
        · simp only [Pi.one_apply,Pi.add_apply,e396_axis,h,↓reduceIte,zero_add]
          exact ha.2 j
    intro j hj
    simp only [List.mem_cons,not_or] at hj
    simp [e396_axis,hj.1,he j hj.2]

variable [Finite ι] (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.topAxes (d : ℕ) := (E396Nil.allAxes ι).filter (fun i => d ≤ G.w i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.topAxes_mem (d : ℕ) (i : ι) : i ∈ (G.topAxes d).toList ↔ d ≤ G.w i := by
  simp only [topAxes,mem_toList,mem_filter,E396Nil.mem_allAxes,true_and]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.avgTopAt (d : ℕ) : C((ι → ℝ),𝕜) →ₗ[𝕜] 𝕜 :=
  e396_rectLinear (G.topAxes d).toList 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.avgTopAt_const (d : ℕ) (c : 𝕜) :
    G.avgTopAt d (ContinuousMap.const _ c) = c :=
  e396_rectAvg_const _ _ c

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.avgTopAt_mem (d : ℕ) (f : C((ι → ℝ),𝕜))
    {P : 𝕜 → Prop} (hp : ∀ F : ℝ → 𝕜, (∀ t ∈ Set.Icc (0:ℝ) 1, P (F t)) →
      P (∫ t in (0:ℝ)..1, F t))
    (hf : ∀ a : ι → ℝ, a ∈ Set.Icc 0 1 → (∀ j, G.w j < d → a j = 0) → P (f a)) :
    P (G.avgTopAt d f) := by
  apply e396_rectAvg_mem f (G.topAxes d).toList (nodup_toList _) 0 hp
  intro a ha he
  rw [zero_add]
  exact hf a ha (fun j hj => he j (by rw [G.topAxes_mem]; exact hj.not_ge))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.avgTopAt_bound (d : ℕ) (f : C((ι → ℝ),𝕜)) {C : ℝ}
    (hf : ∀ a : ι → ℝ, a ∈ Set.Icc 0 1 → (∀ j, G.w j < d → a j = 0) → ‖f a‖ ≤ C) :
    ‖G.avgTopAt d f‖ ≤ C := by
  apply G.avgTopAt_mem d f (P:=fun z => ‖z‖ ≤ C) _ hf
  intro F hF
  simpa only [sub_zero,abs_one,mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=1) (f:=F) (C:=C) (fun t ht =>
        hF t (by rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le,ht.2⟩)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.avgTopAt_nonneg (d : ℕ) (f : C((ι → ℝ),ℝ))
    (hf : ∀ a : ι → ℝ, a ∈ Set.Icc 0 1 → (∀ j, G.w j < d → a j = 0) → 0 ≤ f a) :
    0 ≤ G.avgTopAt d f :=
  G.avgTopAt_mem d f (P:=fun z => 0 ≤ z)
    (fun _ h => intervalIntegral.integral_nonneg zero_le_one h) hf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.avgTopAt_shift (d : ℕ) (f g : C((ι → ℝ),𝕜))
    (hp : ∀ i, d ≤ G.w i → ∀ x, f (x + e396_axis i 1) = f x)
    (c : ι → ℝ) (hc : ∀ j, G.w j < d → c j = 0) (hg : ∀ x, g x = f (x+c)) :
    G.avgTopAt d g = G.avgTopAt d f := by
  have he (l : List ι) (x : ι → ℝ) : e396_rectAvg g l x = e396_rectAvg f l (x+c) := by
    induction l generalizing x with
    | nil => exact hg x
    | cons i l ih =>
      rw [e396_rectAvg,e396_rectAvg]
      congr 1
      funext t
      rw [ih,add_right_comm]
  change e396_rectAvg g _ 0 = e396_rectAvg f _ 0
  rw [he,zero_add]
  exact e396_rectAvg_invariant _ _ (fun i hi => hp i ((G.topAxes_mem d i).mp hi)) _ _
    (fun j hj => hc j (lt_of_not_ge (fun h => hj ((G.topAxes_mem d j).mpr h))))
end
end

             
section
open Filter Finset Topology Function MeasureTheory
open scoped Classical ComplexConjugate BigOperators
noncomputable section

variable {ι : Type} (G : E396Nil ι) {𝕜 : Type} [RCLike 𝕜]
variable [Finite ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.avgTop (d : ℕ) : C(G.Space,𝕜) →L[𝕜] C(G.Space,𝕜) :=
  G.haarList (G.topAxes d).toList

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.avgTopAt_eq (d : ℕ) (hd : ∀ i, G.w i ≤ d)
    (f : C(G.Space,𝕜)) (q : G.Space) (g : C((ι → ℝ),𝕜))
    (hg : ∀ x, g x = f (G.act x q)) : G.avgTopAt d g = G.avgTop d f q := by
  have he (l : List ι) (hl : ∀ i ∈ l, d ≤ G.w i) (x : ι → ℝ) :
      e396_rectAvg g l x = G.haarList l f (G.act x q) := by
    induction l generalizing x with
    | nil => exact hg x
    | cons i l ih =>
      rw [e396_rectAvg,G.haarList_cons,G.haarStep_apply]
      congr 1
      funext t
      rw [ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)), ← G.act_mul,
        show G.mul (e396_axis i t) x = x + e396_axis i t from
          funext (fun j => G.left_axis _ _ ((hd j).trans (hl i List.mem_cons_self)))]
  exact (he _ (fun i hi => (G.topAxes_mem d i).mp hi) 0).trans (by rw [G.act_zero];rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.avgTop_constant (d : ℕ) (hd : ∀ i, G.w i ≤ d)
    (f : C(G.Space,𝕜)) {x y : ι → ℝ} (he : ∀ j, G.w j < d → x j = y j) :
    G.avgTop d f (G.proj x) = G.avgTop d f (G.proj y) := by
  have hu (z : ι → ℝ) (i : ι) (hi : d ≤ G.w i) (t : ℝ) :
      G.mul (e396_axis i t) z = z + e396_axis i t :=
    funext (fun j => G.left_axis _ _ ((hd j).trans hi))
  have hc : ∀ l : List ι, (∀ i ∈ l, d ≤ G.w i) → ∀ z,
      G.haarList l f (G.proj z) = e396_rectAvg (fun u => f (G.proj u)) l z := by
    intro l hl z
    induction l generalizing z with
    | nil => rfl
    | cons i l ih =>
      rw [e396_rectAvg,G.haarList_cons,G.haarStep_apply]
      congr 1
      funext t
      rw [G.act_proj,hu _ _ (hl i List.mem_cons_self),
        ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
  have hl := fun i hi => (G.topAxes_mem d i).mp hi
  rw [avgTop,hc _ hl,hc _ hl]
  apply e396_rectAvg_invariant _ _ _ _ _ (fun j hj => he j (lt_of_not_ge
    (fun h => hj ((G.topAxes_mem d j).mpr h))))
  intro i hi z
  have hz : G.mul z (e396_axis i 1) = z + e396_axis i 1 :=
    funext (fun j => G.right_axis _ _ ((hd j).trans (hl i hi)))
  rw [← hz,G.proj_mul_int _ (e396_axis_int i)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.avgTop_haar (d : ℕ) (f : C(G.Space,𝕜)) :
    G.haar (G.avgTop d f) = G.haar f :=
  G.haarList_preserve _ G.haar (fun _ _ _ g => G.haar_act g _) _
end
end

               
section
open Finset Filter Topology
open scoped BigOperators
variable {ι : Type} [Fintype ι] {α : Type*} {U : Ultrafilter α}
    {N : α → ℕ} {x : α → ℕ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wtorus (v : ι → ℝ) : UnitAddTorus ι :=
  fun i => (v i : UnitAddCircle)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wtorus_eval (k : ι → ℤ) (v : ι → ℝ) :
    UnitAddTorus.mFourier k (e396_wtorus v) = lowDigitChar (∑ i, (k i:ℝ) * v i) := by
  rw [← lowDigitChar_sum]
  change ∏ i, fourier (k i) (v i : UnitAddCircle) = _
  apply prod_congr rfl
  intro i _
  rw [fourier_coe_apply, lowDigitChar]
  congr 1
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396TorWeyl (U : Ultrafilter α) (N : α → ℕ) (x : α → ℕ → ι → ℝ) : Prop :=
  ∀ k : ι → ℤ, k ≠ 0 → Tendsto (fun X => 𝔼 n ∈ range (N X),
    lowDigitChar (∑ i, (k i:ℝ) * x X n i)) (U : Filter α) (𝓝 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TorWeyl.of_poly
    (hN : Tendsto N (U : Filter α) atTop)
    (hx : ∀ k : ι → ℤ, k ≠ 0 → ∃ (d : ℕ) (P : α → Polynomial ℝ),
      (¬ E396Flat U N P) ∧ ∀ᶠ X in (U : Filter α), (P X).natDegree ≤ d ∧
        ∀ n : ℕ, (P X).eval (n:ℝ) = ∑ i, (k i:ℝ) * x X n i) :
    E396TorWeyl U N x := by
  intro k hk
  obtain ⟨d,P,hp,h⟩ := hx k hk
  apply (E396Flat.weyl hp hN (d:=d) (h.mono fun _ h' => h'.1)).congr'
  filter_upwards [h] with X hX
  exact expect_congr rfl fun n _ => congrArg lowDigitChar (hX.2 n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TorWeyl.shift (hx : E396TorWeyl U N x) (v : ι → ℝ) :
    E396TorWeyl U N (fun X n => v + x X n) := by
  intro k hk
  have ht := (hx k hk).const_mul (lowDigitChar (∑ i, (k i:ℝ) * v i))
  simpa only [mul_zero,mul_expect, Pi.add_apply,mul_add,sum_add_distrib,lowDigitChar_add] using ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TorWeyl.match_span {y : α → ℕ → ι → ℝ}
    (hx : E396TorWeyl U N x) (hy : E396TorWeyl U N y)
    (f : C(UnitAddTorus ι, ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range UnitAddTorus.mFourier)) :
    Tendsto (fun X => 𝔼 n ∈ range (N X),
      (f (e396_wtorus (x X n)) - f (e396_wtorus (y X n)))) (U : Filter α) (𝓝 0) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    by_cases hk : k = 0
    · simp [hk, UnitAddTorus.mFourier_zero]
    simpa only [e396_wtorus_eval,expect_sub_distrib,sub_zero] using (hx k hk).sub (hy k hk)
  | zero => simp
  | add f g _ _ hf hg =>
    simpa only [ContinuousMap.add_apply, add_sub_add_comm,expect_add_distrib,add_zero] using
      hf.add hg
  | smul a f _ hf =>
    simpa only [ContinuousMap.smul_apply,smul_eq_mul,← mul_sub,← mul_expect,mul_zero] using
      hf.const_mul a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wavg_norm {s : Finset ℕ} {f : ℕ → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n ∈ s, ‖f n‖ ≤ b) : ‖𝔼 n ∈ s, f n‖ ≤ b := by
  rcases s.eq_empty_or_nonempty with he|hs
  · simpa [he] using hb
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  rw [expect_eq_sum_div_card,norm_div,norm_natCast,div_le_iff₀ hp]
  simpa only [sum_const,nsmul_eq_mul,mul_comm b] using
    norm_sum_le_of_le s (f:=f) (n:=fun _ => b) h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TorWeyl.match_cont {y : α → ℕ → ι → ℝ}
    (hx : E396TorWeyl U N x) (hy : E396TorWeyl U N y)
    (f : C(UnitAddTorus ι, ℂ)) :
    Tendsto (fun X => 𝔼 n ∈ range (N X),
      (f (e396_wtorus (x X n)) - f (e396_wtorus (y X n)))) (U : Filter α) (𝓝 0) := by
  let V := Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d:=ι)))
  have hcl : f ∈ closure (V : Set C(UnitAddTorus ι, ℂ)) := by
    change f ∈ V.topologicalClosure
    rw [show V.topologicalClosure = ⊤ from UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hcl (ε/4) (by positivity)
  rw [dist_eq_norm] at hfg
  have hu (z : UnitAddTorus ι) : ‖f z - g z‖ ≤ ε/4 :=
    ((f-g).norm_coe_le_norm z).trans hfg.le
  filter_upwards [Metric.tendsto_nhds.mp (hx.match_span hy g hg) (ε/2)
    (by positivity)] with X hX
  rw [dist_zero_right] at hX ⊢
  let G (F : C(UnitAddTorus ι, ℂ)) (n : ℕ) :=
    F (e396_wtorus (x X n)) - F (e396_wtorus (y X n))
  have hs : ‖(𝔼 n ∈ range (N X), G f n) - 𝔼 n ∈ range (N X), G g n‖ ≤ ε/2 := by
    rw [← expect_sub_distrib]
    apply e396_wavg_norm (by positivity)
    intro n _
    unfold G
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add (hu _) (hu _)).trans ?_)
    exact le_of_eq (by ring)
  change ‖𝔼 n ∈ range (N X), G f n‖ < ε
  change ‖𝔼 n ∈ range (N X), G g n‖ < ε/2 at hX
  linarith only [(norm_sub_norm_le _ _).trans hs,hX]
end

                  
section
open Finset Filter Topology
open scoped BigOperators
variable {ι : Type} {α : Type*}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wtorus_quotient :
    IsQuotientMap (e396_wtorus (ι:=ι)) := by
  let F (_i : ι) := fun x : ℝ => (x : UnitAddCircle)
  have ho : ∀ i, IsOpenMap (F i) := fun _ => QuotientAddGroup.isOpenMap_coe
  have hs : ∀ i, Function.Surjective (F i) := fun _ => QuotientAddGroup.mk_surjective
  have hc : Continuous (e396_wtorus (ι:=ι)) := by
    exact continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)
  have hx : Function.Surjective (e396_wtorus (ι:=ι)) := by
    intro x
    choose y hy using fun i => hs i (x i)
    exact ⟨y,funext hy⟩
  have hf : IsOpenMap (e396_wtorus (ι:=ι)) :=
    IsOpenMap.piMap ho (Eventually.of_forall hs)
  exact hf.isQuotientMap hc hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wtorus_lift (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (hp : ∀ x y, e396_intPoint y → f (x+y) = f x) :
    ∃ F : C(UnitAddTorus ι, ℂ), ∀ v, F (e396_wtorus v) = (f v : ℂ) := by
  choose r hr using e396_wtorus_quotient (ι:=ι) |>.surjective
  let g (v : UnitAddTorus ι) := (f (r v) : ℂ)
  have he (v : ι → ℝ) : g (e396_wtorus v) = (f v : ℂ) := by
    let u := r (e396_wtorus v)
    have hu : e396_intPoint (u-v) := by
      intro i
      have hz : ((u i - v i : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub,sub_eq_zero]
        exact congrFun (hr (e396_wtorus v)) i
      obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
      exact ⟨z,by simpa only [zsmul_eq_mul,mul_one,Pi.sub_apply] using hz⟩
    have hh := hp v (u-v) hu
    rw [add_sub_cancel] at hh
    exact congrArg Complex.ofReal hh
  have hg : Continuous g := by
    rw [e396_wtorus_quotient.continuous_iff]
    rw [show g ∘ e396_wtorus = fun x => (f x:ℂ) from funext he]
    exact Complex.continuous_ofReal.comp hf
  exact ⟨⟨g,hg⟩,he⟩

variable [Fintype ι] {U : Ultrafilter α} {N : α → ℕ} {x : α → ℕ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TorWeyl.invariant (hx : E396TorWeyl U N x)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (hp : ∀ x y, e396_intPoint y → f (x+y) = f x) (v : ι → ℝ) :
    Tendsto (fun X => 𝔼 n ∈ range (N X), (f (v + x X n) - f (x X n))) (U : Filter α) (𝓝 0) := by
  obtain ⟨F,hF⟩ := e396_wtorus_lift f hf hp
  have ht := (hx.shift v).match_cont hx F
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with X hX
  simpa only [hF,← Complex.ofReal_sub,← Complex.ofReal_expect,
    dist_zero_right,Complex.norm_real] using hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weyl_torus (hN : Tendsto N (U : Filter α) atTop)
    (hx : ∀ k : ι → ℤ, k ≠ 0 → ∃ (d : ℕ) (P : α → Polynomial ℝ),
      (¬ E396Flat U N P) ∧ ∀ᶠ X in (U : Filter α), (P X).natDegree ≤ d ∧
        ∀ n : ℕ, (P X).eval (n:ℝ) = ∑ i, (k i:ℝ) * x X n i)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (hp : ∀ x y, e396_intPoint y → f (x+y) = f x) (v : ι → ℝ) :
    Tendsto (fun X => 𝔼 n ∈ range (N X), (f (v + x X n) - f (x X n))) (U : Filter α) (𝓝 0) :=
  (E396TorWeyl.of_poly hN hx).invariant hf hp v
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι : Type} [Fintype ι] (G : E396Nil ι) (U : Ultrafilter α)
  (N : α → ℕ) (g : α → ℝ → ι → ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.emp_bound (f : C(G.Space,ℝ)) (X) :
    (have := G.instCompact; ‖𝔼 n ∈ range (N X), f (G.proj (g X n))‖ ≤ ‖f‖) := by
  have := G.instCompact
  rcases (range (N X)).eq_empty_or_nonempty with h|h
  · simp [h]
  rw [Real.norm_eq_abs]
  exact (abs_expect_le _ _).trans (expect_le h fun n _ => f.norm_coe_le_norm _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.emp_limit (f : C(G.Space,ℝ)) :
    ∃ b : ℝ, Tendsto (fun X => 𝔼 n ∈ range (N X), f (G.proj (g X n))) (U : Filter α) (𝓝 b) := by
  have := G.instCompact
  let F := fun X => 𝔼 n ∈ range (N X), f (G.proj (g X n))
  have h : ∀ᶠ X in (U : Filter α), F X ∈ Set.Icc (-‖f‖) ‖f‖ :=
    Eventually.of_forall fun X => abs_le.mp (G.emp_bound N g f X)
  obtain ⟨b,_,h⟩ := (isCompact_Icc (a := -‖f‖) (b := ‖f‖)).ultrafilter_le_nhds (U.map F)
    (le_principal_iff.mpr h)
  exact ⟨b,h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.emp (f : C(G.Space,ℝ)) := (G.emp_limit U N g f).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.tendsto_emp (f : C(G.Space,ℝ)) :
    Tendsto (fun X => 𝔼 n ∈ range (N X), f (G.proj (g X n))) (U : Filter α)
      (𝓝 (G.emp U N g f)) := (G.emp_limit U N g f).choose_spec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.empCLM : C(G.Space,ℝ) →L[ℝ] ℝ :=
  have := G.instCompact
  LinearMap.mkContinuous
    {toFun := G.emp U N g
     map_add' := by
       intro f k
       refine tendsto_nhds_unique (G.tendsto_emp U N g _) ?_
       simpa only [ContinuousMap.add_apply,expect_add_distrib] using
         (G.tendsto_emp U N g f).add (G.tendsto_emp U N g k)
     map_smul' := by
       intro a f
       refine tendsto_nhds_unique (G.tendsto_emp U N g _) ?_
       simpa only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_expect] using
         (G.tendsto_emp U N g f).const_mul a}
    1 (by
      intro f
      rw [one_mul]
      exact le_of_tendsto (G.tendsto_emp U N g f).norm (Eventually.of_forall (G.emp_bound N g f)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.emp_one (hN : Tendsto N (U : Filter α) atTop) :
    G.empCLM U N g 1 = 1 := by
  refine tendsto_nhds_unique (G.tendsto_emp U N g 1) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with X hX
  exact (expect_const (show (range (N X)).Nonempty from ⟨0,mem_range.mpr hX⟩) 1).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.emp_slide_eq {f : C(G.Space,ℝ)} {a : ι → ℝ}
    (h : Tendsto (fun X => 𝔼 n ∈ range (N X),
      (f (G.proj (G.mul a (g X n))) - f (G.proj (g X n)))) (U : Filter α) (𝓝 0)) :
    G.empCLM U N g (G.slide a f) = G.empCLM U N g f := by
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((G.tendsto_emp U N g (G.slide a f)).sub (G.tendsto_emp U N g f))
  simpa only [expect_sub_distrib,G.slide_apply,G.act_proj] using h
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι : Type} [Fintype ι] (G : E396Nil ι)
  {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.lin_horiz (hd : ∀ i, G.w i ≤ 1) (k : ι → ℤ) :
    G.Horiz (fun x => ∑ i, (k i:ℝ) * x i) := by
  constructor
  · refine ⟨1,E396WPoly.sum _ (fun i (x : ι → ℝ) => (k i:ℝ) * x i) ?_⟩
    intro i _
    have ht : E396RPoly G.w 0 (fun _ => (k i:ℝ)) := by
      simpa using E396WPoly.ratCast (w:=G.w) (d:=0) (rat:=true) (k i)
    exact (ht.mul (.var i)).mono (by simpa using hd i)
  · intro x y
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [G.mul_one_coord _ _ (le_antisymm (hd i) (G.pos i)),mul_add]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lin_ne {k : ι → ℤ} (hk : k ≠ 0) :
    (fun x : ι → ℝ => ∑ i, (k i:ℝ) * x i) ≠ 0 := by
  classical
  intro h
  apply hk
  ext i
  have he := congrFun h (Pi.single i (1:ℝ))
  simp only [Pi.zero_apply] at he ⊢
  rw [sum_eq_single i] at he
  · simpa using he
  · intro j _ hj
    simp [hj]
  · simp


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ready_one (hd : ∀ i, G.w i ≤ 1) (U : Ultrafilter α) : G.Ready U := by
  intro N g hN hg hnf
  have hadd (x y) : G.mul x y = x+y :=
    funext fun i => G.mul_one_coord x y (le_antisymm (hd i) (G.pos i))
  have hW : E396TorWeyl U N (fun X n => g X n) := by
    apply E396TorWeyl.of_poly hN
    intro k hk
    have hc := G.lin_horiz hd k
    obtain ⟨d,P,hp,h⟩ := hc.seq_poly hg
    exact ⟨d,P,hnf _ hc (e396_lin_ne hk) P h,Eventually.of_forall fun X => ⟨hp X,fun n => h X _⟩⟩
  have he (f : C(G.Space,ℝ)) (a) : G.empCLM U N g (G.slide a f) = G.empCLM U N g f := by
    apply G.emp_slide_eq
    simp only [hadd]
    exact hW.invariant (f:=fun x => f (G.proj x)) (f.continuous.comp G.continuous_proj)
      (fun x y hy => by rw [← hadd,G.proj_mul_int _ hy]) a
  intro f
  rw [← G.haar_unique (G.empCLM U N g) (G.emp_one U N g hN) he f]
  exact G.tendsto_emp U N g f
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_centTorus (ι : Type) : E396Nil ι where
  w := fun _ => 1
  pos := fun _ => zero_lt_one
  mul := (· + ·)
  inv := (-·)
  assoc := add_assoc
  zero_mul := zero_add
  mul_zero := add_zero
  inv_mul := neg_add_cancel
  mul_inv := add_neg_cancel
  mul_poly := fun i =>
    (E396WPoly.var (w := Sum.elim (fun _ : ι => 1) (fun _ : ι => 1)) (Sum.inl i)).add
      (E396WPoly.var (Sum.inr i))
  inv_poly := fun i => (E396WPoly.var (w := fun _ : ι => 1) i).neg
  int_mul := by
    intro x y hx hy i
    obtain ⟨m,hm⟩ := hx i
    obtain ⟨n,hn⟩ := hy i
    exact ⟨m+n,by simp [hm,hn]⟩
  int_inv := by
    intro x hx i
    obtain ⟨m,hm⟩ := hx i
    exact ⟨-m,by simp [hm]⟩

variable {ι : Type} (G : E396Nil ι) {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.topMask (d : ℕ) (z : ι → ℝ) (i : ι) : ℝ :=
  if G.w i < d then 0 else z i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.topMask_support (d : ℕ) (z : ι → ℝ) : ∀ i, G.w i < d → G.topMask d z i = 0 :=
  fun i hi => by simp [E396Nil.topMask,hi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.topMask_fixed {a : ι → ℝ} (ha : ∀ i, G.w i < d → a i = 0) :
    G.topMask d a = a := by
  ext i
  by_cases h : G.w i < d <;> simp [E396Nil.topMask,h,ha]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.topMask_add (d : ℕ) (a b : ι → ℝ) :
    G.topMask d (a+b) = G.topMask d a + G.topMask d b := by
  ext i
  by_cases h : G.w i < d <;> simp [E396Nil.topMask,h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.topMask_int {z : ι → ℝ} (hz : e396_intPoint z) : e396_intPoint (G.topMask d z) := by
  intro i
  by_cases h : G.w i < d
  · exact ⟨0,by simp [E396Nil.topMask,h]⟩
  · simpa [E396Nil.topMask,h] using hz i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.topMask_continuous (d : ℕ) : Continuous (G.topMask d) := by
  apply continuous_pi
  intro i
  by_cases h : G.w i < d <;> simp [E396Nil.topMask,h] <;> fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.top_comm (hd : ∀ i, G.w i ≤ d) {a : ι → ℝ} (ha : ∀ i, G.w i < d → a i = 0)
    (b : ι → ℝ) : G.mul a b = G.mul b a :=
  (G.top_left hd ha b).trans (G.top_right hd ha b).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.top_act_comm (hd : ∀ i, G.w i ≤ d) {a : ι → ℝ}
    (ha : ∀ i, G.w i < d → a i = 0) (b : ι → ℝ) (x : G.Space) :
    G.act a (G.act b x) = G.act b (G.act a x) := by
  rw [← G.act_mul, G.top_comm hd ha, G.act_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.zSlide (hd : ∀ i, G.w i ≤ d) (f : C(G.Space,ℝ)) :
    C((e396_centTorus ι).Space,C(G.Space,ℝ)) := by
  let T := e396_centTorus ι
  let F := fun a => G.slide (G.topMask d a) f
  have hc : Continuous F := (G.slide_continuous f).comp (G.topMask_continuous d)
  have he (a b) (h : T.rel a b) : F a = F b := by
    obtain ⟨z,hz,rfl⟩ := (T.rel_iff a b).mp h
    ext x
    obtain ⟨y,rfl⟩ := G.proj_surjective x
    change f (G.act (G.topMask d a) (G.proj y)) =
      f (G.act (G.topMask d (a+z)) (G.proj y))
    rw [G.topMask_add,← G.top_right hd (G.topMask_support d z),G.act_mul,
      G.act_proj (G.topMask d z), G.top_comm hd (G.topMask_support d z),
      G.proj_mul_int _ (G.topMask_int hz)]
  exact ⟨Quotient.lift F he,T.quotient_proj.continuous_iff.mpr hc⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.zSlide_proj (hd : ∀ i, G.w i ≤ d) (f : C(G.Space,ℝ)) (z : ι → ℝ) :
    G.zSlide hd f ((e396_centTorus ι).proj z) = G.slide (G.topMask d z) f := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.zSlide_zero (hd : ∀ i, G.w i ≤ d) (f : C(G.Space,ℝ)) :
    G.zSlide hd f ((e396_centTorus ι).proj 0) = f := by
  ext x
  rw [G.zSlide_proj,G.topMask_fixed (a := 0) (fun _ _ => rfl),G.slide_apply,G.act_zero]

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.zFn (hd : ∀ i, G.w i ≤ d) (f : C(G.Space,ℝ)) :
    C(G.Space,C((e396_centTorus ι).Space,ℝ)) :=
  have := G.instCompact
  have := G.instT2
  (show C(G.Space × (e396_centTorus ι).Space,ℝ) from
    ⟨fun p => G.zSlide hd f p.2 p.1,continuous_eval.comp
      (((G.zSlide hd f).continuous.comp continuous_snd).prodMk continuous_fst)⟩).curry

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.zFn_proj (hd : ∀ i, G.w i ≤ d) (f : C(G.Space,ℝ)) (x : G.Space) (z : ι → ℝ) :
    G.zFn hd f x ((e396_centTorus ι).proj z) = f (G.act (G.topMask d z) x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.zFn_act (hd : ∀ i, G.w i ≤ d) {a : ι → ℝ}
    (ha : ∀ i, G.w i < d → a i = 0) (f : C(G.Space,ℝ)) (x : G.Space) :
    G.zFn hd f (G.act a x) = (e396_centTorus ι).slide a (G.zFn hd f x) := by
  ext z
  obtain ⟨y,rfl⟩ := (e396_centTorus ι).proj_surjective z
  rw [G.zFn_proj,E396Nil.slide_apply,E396Nil.act_proj,G.zFn_proj]
  change f (G.act _ _) = f (G.act (G.topMask d (a+y)) x)
  rw [G.topMask_add,G.topMask_fixed ha,← G.act_mul,G.top_left hd (G.topMask_support d y)]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.kernelZ (hd : ∀ i, G.w i ≤ d) (f k : C(G.Space,ℝ)) (x y : G.Space) : ℝ :=
  (e396_centTorus ι).haar (G.zFn hd f x * G.zFn hd k y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.kernelZ_continuous (hd : ∀ i, G.w i ≤ d) (f k : C(G.Space,ℝ)) :
    Continuous (fun p : G.Space × G.Space => G.kernelZ hd f k p.1 p.2) :=
  have := (e396_centTorus ι).instCompact
  have := (e396_centTorus ι).instT2
  (e396_centTorus ι).haar.continuous.comp (((G.zFn hd f).continuous.comp continuous_fst).mul
    ((G.zFn hd k).continuous.comp continuous_snd))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.kernelZ_sub (hd : ∀ i, G.w i ≤ d) (f k r : C(G.Space,ℝ)) (x y : G.Space) :
    G.kernelZ hd (f-k) r x y = G.kernelZ hd f r x y - G.kernelZ hd k r x y := by
  have he : G.zFn hd (f-k) x = G.zFn hd f x - G.zFn hd k x := by
    ext z
    obtain ⟨a,rfl⟩ := (e396_centTorus ι).proj_surjective z
    rfl
  simp only [E396Nil.kernelZ,he,sub_mul,map_sub]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.kernelZ_slide (hd : ∀ i, G.w i ≤ d) {a : ι → ℝ}
    (ha : ∀ i, G.w i < d → a i = 0) (f k : C(G.Space,ℝ)) (x y : G.Space) :
    G.kernelZ hd (G.slide a f) k x y = G.kernelZ hd f k (G.act a x) y := by
  have he : G.zFn hd (G.slide a f) x = G.zFn hd f (G.act a x) := by
    ext z
    obtain ⟨b,rfl⟩ := (e396_centTorus ι).proj_surjective z
    rw [G.zFn_proj,G.zFn_proj,G.slide_apply,G.top_act_comm hd ha]
  simp only [E396Nil.kernelZ,he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.kernelZ_act (hd : ∀ i, G.w i ≤ d) {a : ι → ℝ}
    (ha : ∀ i, G.w i < d → a i = 0) (f k : C(G.Space,ℝ)) (x y : G.Space) :
    G.kernelZ hd f k (G.act a x) (G.act a y) = G.kernelZ hd f k x y := by
  simp only [E396Nil.kernelZ,G.zFn_act hd ha]
  exact (e396_centTorus ι).haar_act (G.zFn hd f x * G.zFn hd k y) a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.kernelZ_symm (hd : ∀ i, G.w i ≤ d) (f : C(G.Space,ℝ)) (x y : G.Space) :
    G.kernelZ hd f f x y = G.kernelZ hd f f y x := by
  simp only [E396Nil.kernelZ,mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.kernelZ_diag (hd : ∀ i, G.w i ≤ d) (f : C(G.Space,ℝ)) (x : G.Space) :
    0 ≤ G.kernelZ hd f f x x :=
  (e396_centTorus ι).haar_nonneg _ (fun _ => mul_self_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.kernelZ_bound (hd : ∀ i, G.w i ≤ d) (f : C(G.Space,ℝ)) (x y : G.Space) :
    (have := G.instCompact; G.kernelZ hd f f x y ≤ ‖f‖ * ‖f‖) := by
  have := G.instCompact
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply (e396_centTorus ι).haar_bound
  intro z
  obtain ⟨b,rfl⟩ := (e396_centTorus ι).proj_surjective z
  simp only [ContinuousMap.mul_apply,G.zFn_proj]
  rw [norm_mul]
  exact mul_le_mul (f.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
end
end

                   
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] (G : E396Nil ι) {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairRaw (hd : ∀ i, G.w i ≤ d) (f k : C(G.Space,ℝ)) (u : ι → ℝ)
    (z : G.PairIdx d → ℝ) : ℝ :=
  G.kernelZ hd f k (G.act u (G.proj (G.pairFirst d z))) (G.proj (G.pairBase d z))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairRaw_proj (hd : ∀ i, G.w i ≤ d) (f k : C(G.Space,ℝ)) (u : ι → ℝ)
    {x' x : ι → ℝ} (hx : G.AgreeOne x' x) :
    G.pairRaw hd f k u (G.pairProj d x' x) =
      G.kernelZ hd f k (G.act u (G.proj x')) (G.proj x) := by
  obtain ⟨a,ha,h₁,h₂⟩ := G.pair_section_proj d hx
  rw [E396Nil.pairRaw,h₁,h₂,← G.top_left hd ha,← G.top_left hd ha,← G.act_proj,
    ← G.act_proj,← G.top_act_comm hd ha, G.kernelZ_act hd ha]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairRaw_rel (hd : ∀ i, G.w i ≤ d) (f k : C(G.Space,ℝ)) (u : ι → ℝ)
    (z z') (h : (G.pair d hd).rel z z') :
    G.pairRaw hd f k u z = G.pairRaw hd f k u z' := by
  obtain ⟨a,ha,rfl⟩ := ((G.pair d hd).rel_iff z z').mp h
  have he : (G.pair d hd).mul z a = G.pairProj d
      (G.mul (G.pairFirst d z) (G.pairFirst d a)) (G.mul (G.pairBase d z) (G.pairBase d a)) := by
    simpa only [G.pairProj_section] using G.pair_mul hd (G.pair_agree z) (G.pair_agree a)
  rw [he,G.pairRaw_proj hd f k u (G.agreeOne_mul (G.pair_agree z) (G.pair_agree a)),
    G.proj_mul_int _ (G.pairFirst_int ha),G.proj_mul_int _ (G.pairBase_int ha)]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairRaw_continuous (hd : ∀ i, G.w i ≤ d) (f k : C(G.Space,ℝ)) :
    Continuous (fun p : (ι → ℝ) × (G.PairIdx d → ℝ) => G.pairRaw hd f k p.1 p.2) := by
  have h₁ : Continuous (G.pairFirst d) :=
    continuous_pi fun i => (G.pairFirst_poly (rat := false) d i).continuous
  have h₂ : Continuous (G.pairBase d) :=
    continuous_pi fun i => (G.pairBase_poly (rat := false) d i).continuous
  exact (G.kernelZ_continuous hd f k).comp ((G.continuous_act.comp
    (continuous_fst.prodMk (G.continuous_proj.comp (h₁.comp continuous_snd)))).prodMk
      (G.continuous_proj.comp (h₂.comp continuous_snd)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairTest (hd : ∀ i, G.w i ≤ d) (f k : C(G.Space,ℝ)) :
    C((ι → ℝ),C((G.pair d hd).Space,ℝ)) := by
  let W := fun p : (ι → ℝ) × (G.pair d hd).Space =>
    Quotient.lift (G.pairRaw hd f k p.1) (G.pairRaw_rel hd f k p.1) p.2
  have h : Continuous W := by
    have hu := (IsOpenQuotientMap.id (X := ι → ℝ)).prodMap (G.pair d hd).openQuotient_proj
    exact hu.continuous_comp_iff.mp (G.pairRaw_continuous hd f k)
  exact (show C((ι → ℝ) × (G.pair d hd).Space,ℝ) from ⟨W,h⟩).curry

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairTest_proj (hd : ∀ i, G.w i ≤ d) (f k : C(G.Space,ℝ)) (u : ι → ℝ)
    {x' x : ι → ℝ} (hx : G.AgreeOne x' x) :
    G.pairTest hd f k u ((G.pair d hd).proj (G.pairProj d x' x)) =
      G.kernelZ hd f k (G.act u (G.proj x')) (G.proj x) :=
  G.pairRaw_proj hd f k u hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairTest_diff (hd : ∀ i, G.w i ≤ d) (hd1 : 1 < d)
    {a : ι → ℝ} (ha : ∀ i, G.w i < d → a i = 0) (f k : C(G.Space,ℝ)) (u : ι → ℝ) :
    G.pairTest hd (G.slide a f - f) k u =
      (G.pair d hd).slide (G.pairProj d a 0) (G.pairTest hd f k u) - G.pairTest hd f k u := by
  have ha' : G.AgreeOne a 0 := fun i hi => ha i (hi ▸ hd1)
  ext z
  obtain ⟨w,rfl⟩ := (G.pair d hd).proj_surjective z
  obtain ⟨x',x,hx,rfl⟩ := G.pair_surj d w
  rw [ContinuousMap.sub_apply,E396Nil.slide_apply,E396Nil.act_proj,G.pair_mul hd ha' hx,
    G.pairTest_proj hd _ _ _ (G.agreeOne_mul ha' hx),G.zero_mul,← G.act_proj,
    G.pairTest_proj hd _ _ _ hx,G.pairTest_proj hd _ _ _ hx,G.kernelZ_sub,
    G.kernelZ_slide hd ha,G.top_act_comm hd ha]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pairTest_haar (hd : ∀ i, G.w i ≤ d) (hd1 : 1 < d)
    {a : ι → ℝ} (ha : ∀ i, G.w i < d → a i = 0) (f k : C(G.Space,ℝ)) (u : ι → ℝ) :
    (G.pair d hd).haar (G.pairTest hd (G.slide a f - f) k u) = 0 := by
  rw [G.pairTest_diff hd hd1 ha,map_sub,E396Nil.haar_act,sub_self]
end
end

                   
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} (G : E396Nil ι) {d : ℕ} {g : ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.slope (g : ℝ → ι → ℝ) : G.FirstIdx → ℝ :=
  G.firstProj (g 1) - G.firstProj (g 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.offset (g : ℝ → ι → ℝ) (h : ℝ) :=
  G.firstSec (fun i => h * G.slope g i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.offFrac (g : ℝ → ι → ℝ) (h : ℝ) :=
  G.firstSec (fun i => Int.fract (h * G.slope g i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.offInt (g : ℝ → ι → ℝ) (h : ℝ) :=
  G.firstSec (fun i => (⌊h * G.slope g i⌋:ℝ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.offFrac_mem (g : ℝ → ι → ℝ) (h : ℝ) :
    G.offFrac g h ∈ Set.Icc (0:ι → ℝ) 1 := by
  constructor
  · intro i
    by_cases hi : G.w i = 1
    · simp only [E396Nil.offFrac,E396Nil.firstSec,dite_eq_left hi,Pi.zero_apply]
      exact Int.fract_nonneg _
    · simp [E396Nil.offFrac,E396Nil.firstSec,hi]
  · intro i
    by_cases hi : G.w i = 1
    · simp only [E396Nil.offFrac,E396Nil.firstSec,dite_eq_left hi,Pi.one_apply]
      exact (Int.fract_lt_one _).le
    · simp [E396Nil.offFrac,E396Nil.firstSec,hi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.offInt_int (g : ℝ → ι → ℝ) (h : ℝ) : e396_intPoint (G.offInt g h) :=
  G.firstSec_int (fun _ => ⟨_,rfl⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.offset_agree (g : ℝ → ι → ℝ) (h : ℝ) :
    G.AgreeOne (G.offset g h) (G.mul (G.offFrac g h) (G.offInt g h)) := by
  rw [← G.firstProj_eq,G.firstProj_mul,E396Nil.offset,E396Nil.offFrac,E396Nil.offInt]
  simp only [G.firstProj_sec]
  ext i
  simp only [Pi.add_apply,Int.fract,sub_add_cancel]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pairSample (d : ℕ) (g : ℝ → ι → ℝ) (h t : ℝ) :=
  G.pairProj d (G.mul (G.mul (G.inv (G.offFrac g h)) (g (t+h))) (G.inv (G.offInt g h))) (g t)

variable {G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.first_diff (hg : G.Seq g) (i : G.FirstIdx) (t h : ℝ) :
    g (t+h) i - g t i = h * G.slope g i := by
  obtain ⟨p,hp,he⟩ := hg i.val
  obtain ⟨a,b,rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (hp.trans i.property.le)
  change g (t+h) i - g t i = h * (g 1 i - g 0 i)
  simp only [he,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.first_affine (hg : G.Seq g) (t : ℝ) :
    G.firstProj (g t) = G.firstProj (g 0) + t • G.slope g := by
  ext i
  change g t i = g 0 i + t * G.slope g i
  have he := hg.first_diff i 0 t
  rw [zero_add] at he
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.offset_agree (hg : G.Seq g) (t h : ℝ) :
    G.AgreeOne (g (t+h)) (G.mul (g t) (G.offset g h)) := by
  intro i hi
  rw [G.mul_one_coord _ _ hi]
  have he : G.offset g h i = h * G.slope g ⟨i,hi⟩ :=
    congrFun (G.firstProj_sec (fun j => h * G.slope g j)) ⟨i,hi⟩
  rw [he]
  linarith [hg.first_diff ⟨i,hi⟩ t h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.pair_agree (hg : G.Seq g) (t h : ℝ) :
    G.AgreeOne (G.mul (G.mul (G.inv (G.offFrac g h)) (g (t+h))) (G.inv (G.offInt g h)))
      (g t) := by
  apply G.pair_translate_agree
  intro i hi
  rw [← G.mul_one_coord _ _ hi,← G.offset_agree g h i hi,hg.offset_agree t h i hi,
    G.mul_one_coord _ _ hi,add_sub_cancel_left]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.pairSample (hg : G.Seq g) (hd : ∀ i, G.w i ≤ d) (h : ℝ) :
    (G.pair d hd).Seq (G.pairSample d g h) := by
  intro i
  have hP := G.pair_orbit hd (v := fun _ : Unit => 1) (fun _ => zero_lt_one) (hg.poly (.var ()))
    (G.inv (G.offFrac g h)) (G.inv (G.offInt g h)) (fun _ => h)
  obtain ⟨p,hp,he⟩ := (hP i).diag_polynomial
  exact ⟨p,hp,fun t => (he t).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.pairTest [Fintype ι] (hg : G.Seq g) (hd : ∀ i, G.w i ≤ d)
    (f k : C(G.Space,ℝ)) (h t : ℝ) :
    G.pairTest hd f k (G.offFrac g h) ((G.pair d hd).proj (G.pairSample d g h t)) =
      G.kernelZ hd f k (G.proj (g (t+h))) (G.proj (g t)) := by
  rw [E396Nil.pairSample,G.pairTest_proj hd _ _ _ (hg.pair_agree t h),
    G.proj_mul_int _ (G.int_inv (G.offInt_int g h)),G.act_proj,← G.assoc,G.mul_inv,G.zero_mul]
end
end

                  
section
open Filter Finset Topology Polynomial
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι : Type} {G : E396Nil ι} {U : Ultrafilter α}
  {N : α → ℕ} {g : α → ℝ → ι → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.bivariate {F : ℝ → ℝ → ℝ}
    (hf : E396APoly (fun _ : Bool => 1) d (fun z => F (z true) (z false))) :
    ∃ (S : ℝ → ℝ[X]) (T : ℝ[X]), T.natDegree ≤ d ∧
      (∀ h t, (S h).eval t = F t h) ∧ (∀ h, T.eval h = (S h).coeff 1) := by
  let p := fun (x : Unit → ℝ) (i : Bool) => if i then (X : ℝ[X]) else C (x ())
  have hd : ∀ x i, (p x i).natDegree ≤ 1 := by
    intro x i
    cases i <;> simp [p]
  have hp : ∀ i j, E396APoly (fun _ : Unit => 1) 1 (fun x => (p x i).coeff j) := by
    intro i j
    cases i
    · by_cases hj : j = 0
      · simp only [p,Bool.false_eq_true,↓reduceIte,hj,coeff_C_zero]
        exact .var (w := fun _ : Unit => 1) ()
      · simp only [p,Bool.false_eq_true,↓reduceIte,coeff_C,hj]
        exact .zero
    · exact .num _
  obtain ⟨r,_,hr,he⟩ := hf.jet p hd hp
  obtain ⟨T,hT,hte⟩ := (hr 1).diag_polynomial
  refine ⟨fun h => r (fun _ => h),T,hT,?_,hte⟩
  intro h t
  simpa [p] using he (fun _ => h) t

variable {hd : ∀ i, G.w i ≤ d} {η : (G.PairIdx d → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pair_shift_polynomial (hη : (G.pair d hd).Horiz η)
    (hg : ∀ x, G.Seq (g x)) :
    ∃ (e : ℕ) (S : α → ℝ → ℝ[X]) (T : α → ℝ[X]), (∀ x, (T x).natDegree ≤ e) ∧
      (∀ x h t, (S x h).eval t =
        G.pairChar η (g x (t+h)) (G.mul (g x t) (G.offset (g x) h))) ∧
      (∀ x h, (T x).eval h = (S x h).coeff 1) := by
  obtain ⟨e,he⟩ := hη.poly
  have hf (x : α) : E396APoly (fun _ : Bool => 1) (e*2) (fun z =>
      G.pairChar η (g x (z true+z false)) (G.mul (g x (z true)) (G.offset (g x) (z false)))) := by
    let w := fun _ : Bool => 1
    let A := fun z : Bool → ℝ => g x (z true + z false)
    let B := fun z : Bool → ℝ => G.mul (g x (z true)) (G.offset (g x) (z false))
    have h₁ : E396WMap false w G.w A :=
      (hg x).poly ((E396WPoly.var (w := w) true).add (.var false))
    have h₂ : E396WMap false w G.w (fun z => G.offset (g x) (z false)) := by
      apply G.firstSec_poly.real.comp
      intro i
      exact (E396WPoly.var (w := w) false).mul (.num (d:=0) _)
    have h₃ : E396WMap false w G.w B :=
      G.mprod ((hg x).poly (E396WPoly.var (w:=w) true)) h₂
    exact (he.real.comp_dilate (p:=fun z => G.pairProj d (A z) (B z))
      (G.pairProj_dilate hd h₁ h₃)).sub
      (he.real.comp_dilate (p:=fun z => G.pairProj d (B z) (B z)) (G.pairProj_dilate hd h₃ h₃))
  choose S T hT hS he' using fun x => (hf x).bivariate (F := fun t h =>
    G.pairChar η (g x (t+h)) (G.mul (g x t) (G.offset (g x) h)))
  exact ⟨e*2,S,T,hT,hS,he'⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.skew_affine (hη : (G.pair d hd).Horiz η) {p : ℝ → ι → ℝ}
    (hp : G.Seq p) (b : ι → ℝ) (t : ℝ) :
    G.pairSkew η (p t) b = G.pairSkew η (p 0) b +
      (G.pairSkew η (p 1) b - G.pairSkew η (p 0) b) * t := by
  obtain ⟨L,hL⟩ := hη.pairSkew_linear b
  rw [hη.pairSkew_flip b (p t),hη.pairSkew_flip b (p 0),hη.pairSkew_flip b (p 1),
    hL,hL,hL,hp.first_affine t,hp.first_affine 1,one_smul,map_add,map_add,map_smul,
    smul_eq_mul]
  ring
end
end

              
section
open Filter Finset Topology Polynomial
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι : Type} {G : E396Nil ι} {U : Ultrafilter α}
  {N : α → ℕ} {g : α → ℝ → ι → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.affine (hnf : G.NoFlat U N g) {χ : (ι → ℝ) → ℝ}
    (hχ : G.Horiz χ) {b a : α → ℝ} (he : ∀ x t, χ (g x t) = b x + a x * t)
    (hf : E396LinFlat U N a) : χ = 0 := by
  by_contra hn
  apply hnf χ hχ hn (fun x => C (b x) + C (a x) * X) (by simp [he])
  obtain ⟨q,B,hq,hB,h⟩ := hf
  refine ⟨q,B,hq,hB,?_⟩
  filter_upwards [h] with x hx
  intro j hj
  by_cases he' : j = 1
  · simpa [he',coeff_C_mul_X] using hx
  · refine ⟨0,?_⟩
    simpa [coeff_X,coeff_C,Ne.symm he',show j ≠ 0 by omega] using hB

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.slope (hnf : G.NoFlat U N g) (hg : ∀ x, G.Seq (g x))
    (k : G.FirstIdx → ℤ) (hk : k ≠ 0) :
    ¬ E396LinFlat U N (fun x => ∑ i, (k i:ℝ) * G.slope (g x) i) := by
  let T := e396_centTorus G.FirstIdx
  have hχ := (T.lin_horiz (fun _ => le_rfl) k).comp (H := G) G.firstProj_poly G.firstProj_mul
  intro hf
  have he (x : α) (t : ℝ) : ∑ i, (k i:ℝ) * G.firstProj (g x t) i =
      (∑ i, (k i:ℝ) * G.firstProj (g x 0) i) + (∑ i, (k i:ℝ) * G.slope (g x) i) * t := by
    rw [(hg x).first_affine t,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hz := hnf.affine hχ he hf
  apply e396_lin_ne hk
  ext x
  simpa only [G.firstProj_sec,Pi.zero_apply] using congrFun hz (G.firstSec x)

variable [DecidableEq ι] {hd : ∀ i, G.w i ≤ d} {η : (G.PairIdx d → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.skewSlope (G : E396Nil ι) (η : (G.PairIdx d → ℝ) → ℝ)
    (p : ℝ → ι → ℝ) (i : G.FirstIdx) :=
  G.pairSkew η (p 1) (G.firstSec (Pi.single i 1)) -
    G.pairSkew η (p 0) (G.firstSec (Pi.single i 1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.skew_flat (hnf : G.NoFlat U N g) (hg : ∀ x, G.Seq (g x))
    (hη : (G.pair d hd).Horiz η)
    (ha : ∀ i, E396LinFlat U N (fun x => G.skewSlope η (g x) i)) :
    ∀ x y, G.pairSkew η x y = 0 := by
  apply hη.pairSkew_vanish
  intro i
  exact hnf.affine (hη.pairSkew_first i) (fun x t => hη.skew_affine (hg x) _ t) (ha i)
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] (G : E396Nil ι) {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.kernelZ_lower (hd : ∀ i, G.w i ≤ d) (f : C(G.Space,ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (x : ℕ → G.Space), 0 < N →
      δ ≤ |𝔼 n ∈ range N, f (x n)| →
        c * (N:ℝ)^2 ≤ ∑ n ∈ range N, ∑ m ∈ range N, G.kernelZ hd f f (x n) (x m) := by
  have := G.instCompact
  let T := e396_centTorus ι
  let B : C(T.Space,ℝ) := ⟨fun z => max 0 (δ - ‖G.zSlide hd f z - f‖) ^ 2,
    ((continuous_const.max (continuous_const.sub
      (((G.zSlide hd f).continuous.sub continuous_const).norm))).pow 2)⟩
  have hp : 0 < T.haar B := by
    apply T.haar_pos B (fun z => sq_nonneg _) (x := T.proj 0)
    change 0 < max 0 (δ - ‖G.zSlide hd f ((e396_centTorus ι).proj 0) - f‖) ^ 2
    rw [G.zSlide_zero,sub_self,norm_zero,sub_zero,max_eq_right hδ.le]
    exact sq_pos_of_pos hδ
  refine ⟨_,hp,?_⟩
  intro N x hN hmean
  have hN' : 0 < (N:ℝ) := by positivity
  rw [expect_eq_sum_div_card,card_range,abs_div,abs_of_pos hN',le_div_iff₀ hN'] at hmean
  let F : C(T.Space,ℝ) := ∑ n ∈ range N, G.zFn hd f (x n)
  have he : T.haar (F * F) =
      ∑ n ∈ range N, ∑ m ∈ range N, G.kernelZ hd f f (x n) (x m) := by
    unfold F
    simp only [Finset.sum_mul,Finset.mul_sum,map_sum]
    rw [Finset.sum_comm]
    rfl
  rw [← he,mul_comm,← smul_eq_mul,← map_smul]
  apply T.haar_mono
  intro z
  change (N:ℝ)^2 * max 0 (δ - ‖G.zSlide hd f z - f‖) ^ 2 ≤ F z * F z
  rw [← mul_pow,← sq,← sq_abs (F z)]
  apply pow_le_pow_left₀ (by positivity)
  have he' : |∑ n ∈ range N, f (x n)| - |F z| ≤ (N:ℝ) * ‖G.zSlide hd f z - f‖ := by
    apply (abs_sub_abs_le_abs_sub _ _).trans
    rw [abs_sub_comm]
    unfold F
    rw [ContinuousMap.sum_apply,← Finset.sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := range N) (fun n _ =>
      (show |G.zFn hd f (x n) z - f (x n)| ≤ ‖G.zSlide hd f z - f‖ from
        (G.zSlide hd f z - f).norm_coe_le_norm (x n)))
  rw [mul_max_of_nonneg _ _ hN'.le]
  exact max_le (by simp) (by linarith)
end
end
