import Conjectures.Erdos.P389.Part020


                       
section
open Finset
variable {ι J : Type} [DecidableEq ι] {k l : ℕ} {w : ι → ℕ}
    {D : (Finset (Fin k) → ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396WPartition (I : Fin l → Finset (Fin k)) : Prop where
  pos : ∀ j, (I j).Nonempty
  cover : ∀ a, ∃! j, a ∈ I j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wblock (x : ι → ℝ) (I : Fin l → Finset (Fin k))
    (p : Fin l → ι) (h : Fin l → ℝ) (S : Finset (Fin k)) : ι → ℝ :=
  x + e396_wsum univ I (e396_wunit p h) S

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wpure (w : ι → ℕ) (D : (Finset (Fin k) → ι → ℝ) → ℝ) (l : ℕ) : Prop :=
  ∀ (x : ι → ℝ) (I : Fin l → Finset (Fin k)) (p : Fin l → ι) (h : Fin l → ℝ),
    E396WPartition I → (∀ j, (I j).card ≤ w (p j)) → D (e396_wblock x I p h) = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.block (x : ι → ℝ) {I : Fin l → Finset (Fin k)} {p : Fin l → ι}
    (h : Fin l → ℝ) (hw : ∀ j, (I j).card ≤ w (p j)) :
    E396WCube w (e396_wblock x I p h) :=
  (E396WCube.const x).add (E396WCube.wsum (fun j _ => e396_wdir_unit (h j) (hw j)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wpure.reduce (hD : ∀ l, e396_wpure w D l) (p : J → ι) (h : J → ℝ)
    (T : Finset J) (I : J → Finset (Fin k)) (hc : e396_wpartition T I)
    (hw : ∀ j ∈ T, (I j).card ≤ w (p j)) :
    D (e396_wsum T I (e396_wunit p h)) = 0 := by
  classical
  let U := T.filter (fun j => (I j).Nonempty)
  let V := T.filter (fun j => ¬(I j).Nonempty)
  let e := U.equivFin.symm
  let g := fun j => (e j).1
  let x := ∑ j ∈ V, e396_wunit p h j
  have he : e396_wsum T I (e396_wunit p h) = e396_wblock x (I ∘ g) (p ∘ g) (h ∘ g) := by
    funext S
    unfold e396_wblock e396_wsum
    rw [← sum_filter_add_sum_filter_not T (fun j => (I j).Nonempty),add_comm]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      rw [not_nonempty_iff_eq_empty.mp (mem_filter.mp hj).2,e396_wterm_empty]
    rw [← sum_attach U]
    exact (Equiv.sum_comp e (fun j => e396_wterm (I j.1) (e396_wunit p h j.1) S)).symm
  rw [he]
  refine hD _ _ _ _ _ ⟨fun j => (mem_filter.mp (e j).2).2,?_⟩
    (fun j => hw _ (mem_filter.mp (e j).2).1)
  intro a
  obtain ⟨j,⟨hj,haj⟩,hu⟩ := hc a
  let j' : ↥U := ⟨j,mem_filter.mpr ⟨hj,⟨a,haj⟩⟩⟩
  refine ⟨e.symm j',?_,?_⟩
  · simpa only [Function.comp_apply,g,Equiv.apply_symm_apply,j'] using haj
  intro i hi
  apply e.injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (hu _ ⟨(mem_filter.mp (e i).2).1,hi⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.reduce [Fintype ι] (hD : E396WCocycle w D)
    (hpure : ∀ l, e396_wpure w D l) {c : Finset (Fin k) → ι → ℝ} (hc : E396WCube w c) :
    D c = 0 := by
  obtain ⟨h,hh,he⟩ := hc
  let J := Finset (Fin k) × ι
  let T := univ.filter (fun j : J => j.1.card ≤ w j.2)
  let p : J → ι := Prod.snd
  let g : J → ℝ := fun j => h j.1 j.2
  have hc' : c = e396_wsum T Prod.fst (e396_wunit p g) := by
    funext S i
    rw [he,e396_wsum]
    unfold T
    rw [sum_filter,Fintype.sum_prod_type,Finset.sum_apply,Finset.sum_apply]
    have hS : S.powerset = univ.filter (fun U => U ⊆ S) := by ext; simp
    rw [hS,sum_filter]
    refine sum_congr rfl fun U _ => ?_
    rw [Finset.sum_apply,sum_eq_single i]
    · by_cases hi : U.card ≤ w i
      · by_cases hu : U ⊆ S <;> simp [hi,hu,e396_wunit,g,p,e396_wterm]
      · simp [hi,hh U i (lt_of_not_ge hi)]
    · intro j _ hji
      by_cases hj : U.card ≤ w j
      · by_cases hu : U ⊆ S <;> simp [hj,hu,e396_wunit,g,p,e396_wterm,hji.symm]
      simp [hj]
    simp
  rw [hc']
  exact hD.reduce_atomic p g (e396_wpure.reduce hpure p g) T Prod.fst
    (fun _ hj => (mem_filter.mp hj).2)
end

                 
section
open Finset

section

variable {ι : Type} {k : ℕ}

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_affine_delta (φ : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (h : Fin k → ι → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℝ)^(k - S.card) * φ (x + ∑ i ∈ S, h i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_powerset_map {α β : Type} (e : α ↪ β) (s : Finset α)
    (f : Finset β → ℝ) :
    ∑ S ∈ (s.map e).powerset, f S = ∑ S ∈ s.powerset, f (S.map e) := by
  let E : Finset α ↪ Finset β := ⟨Finset.map e, Finset.map_injective e⟩
  have he : s.powerset.map E = (s.map e).powerset := by
    refine eq_of_subset_of_card_le ?_ (by simp)
    intro T hT
    obtain ⟨S,hS,rfl⟩ := mem_map.mp hT
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hS))
  rw [← he,sum_map]
  rfl

                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_delta_pivot (φ : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (h : Fin k → ι → ℝ) (i : Fin k) :
    e396_affine_delta φ x h =
      ∑ S ∈ (univ.erase i).powerset, (-1:ℝ)^(k - (S.card+1)) *
        (φ ((x + ∑ j ∈ S, h j) + h i) - φ (x + ∑ j ∈ S, h j)) := by
  unfold e396_affine_delta
  conv_lhs => rw [← insert_erase (mem_univ i),sum_powerset_insert (notMem_erase i univ),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro S hS
  have hn : i ∉ S := notMem_mono (mem_powerset.mp hS) (notMem_erase i _)
  have hc : S.card + 1 ≤ k := by
    simpa [card_insert_of_notMem hn] using card_le_univ (insert i S)
  rw [card_insert_of_notMem hn,sum_insert hn,
    show k-S.card = k-(S.card+1)+1 by omega,
    pow_succ,add_comm (h i),←add_assoc]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_delta_cons (φ : (ι → ℝ) → ℝ) (x a : ι → ℝ)
    (h : Fin k → ι → ℝ) :
    e396_affine_delta φ x (Fin.cons a h) =
      e396_affine_delta (fun y => φ (y+a)-φ y) x h := by
  let e : Fin k ↪ Fin (k+1) := ⟨Fin.succ, Fin.succ_injective _⟩
  have he : (univ : Finset (Fin (k+1))).erase 0 = univ.map e := by
    rw [Fin.univ_succ,cons_eq_insert,erase_insert (by simp)]
  rw [e396_affine_delta_pivot φ x _ 0,he,e396_affine_powerset_map]
  unfold e396_affine_delta
  apply sum_congr rfl
  intro S _
  simp [sum_map,e]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_delta_symm (φ : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (h : Fin k → ι → ℝ) (σ : Equiv.Perm (Fin k)) :
    e396_affine_delta φ x (h ∘ σ) = e396_affine_delta φ x h := by
  unfold e396_affine_delta
  conv_rhs => rw [← map_univ_equiv σ,e396_affine_powerset_map]
  simp only [card_map,sum_map,Equiv.coe_toEmbedding,Function.comp_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_delta_glue (φ : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (h : Fin k → ι → ℝ) (i : Fin k) (a b : ι → ℝ) :
    e396_affine_delta φ x (Function.update h i (a+b)) =
      e396_affine_delta φ x (Function.update h i a) +
      e396_affine_delta φ (x+a) (Function.update h i b) := by
  simp only [e396_affine_delta_pivot φ _ _ i,←sum_add_distrib]
  apply sum_congr rfl
  intro S hS
  have hn : i ∉ S := notMem_mono (mem_powerset.mp hS) (notMem_erase i _)
  simp only [Function.update_self,sum_update_of_notMem hn]
  rw [add_right_comm x a,←add_assoc]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_delta_continuous [Fintype ι] (k : ℕ) (φ : (ι → ℝ) → ℝ)
    (hφ : Continuous φ) : Continuous (Function.uncurry (e396_affine_delta (k:=k) φ)) := by
  unfold Function.uncurry e396_affine_delta
  fun_prop

end
end

                   
section
variable {ι : Type} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Affine (C : (ι → ℝ) → (Fin k → ι → ℝ) → ℝ) : Prop where
  cont : Continuous (Function.uncurry C)
  perm : ∀ x h (σ : Equiv.Perm (Fin k)), C x (h ∘ σ) = C x h
  glue : ∀ x h (i : Fin k) a b, C x (Function.update h i (a+b)) =
    C x (Function.update h i a) + C (x+a) (Function.update h i b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.sub {C D : (ι → ℝ) → (Fin k → ι → ℝ) → ℝ}
    (hC : E396Affine C) (hD : E396Affine D) :
    E396Affine (fun x h => C x h - D x h) where
  cont := hC.cont.sub hD.cont
  perm x h σ := by rw [hC.perm,hD.perm]
  glue x h i a b := by rw [hC.glue,hD.glue]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.delta [Fintype ι] (k : ℕ) {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) :
    E396Affine (e396_affine_delta (k:=k) φ) :=
  ⟨e396_affine_delta_continuous k φ hφ, e396_affine_delta_symm φ, e396_affine_delta_glue φ⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_delta_sub (φ ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) (h : Fin k → ι → ℝ) :
    e396_affine_delta (fun y => φ y - ψ y) x h =
      e396_affine_delta φ x h - e396_affine_delta ψ x h := by
  simp only [e396_affine_delta,mul_sub,Finset.sum_sub_distrib]

variable {C : (ι → ℝ) → (Fin (k+1) → ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.head (hC : E396Affine C) (x : ι → ℝ) (h : Fin k → ι → ℝ) (a b : ι → ℝ) :
    C x (Fin.cons (a+b) h) = C x (Fin.cons a h) + C (x+a) (Fin.cons b h) := by
  simpa only [Fin.update_cons_zero] using hC.glue x (Fin.cons a h) 0 a b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.zero (hC : E396Affine C) (x : ι → ℝ) (h : Fin k → ι → ℝ) :
    C x (Fin.cons 0 h) = 0 := by
  have he := hC.head x h 0 0
  rw [zero_add,add_zero] at he
  exact add_eq_left.mp he.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.fixed (hC : E396Affine C) (a : ι → ℝ) :
    E396Affine (fun x (h : Fin k → ι → ℝ) => C x (Fin.cons a h)) where
  cont := by
    exact hC.cont.comp (f := fun z : (ι → ℝ) × (Fin k → ι → ℝ) =>
      (z.1, Fin.cons a z.2)) (by fun_prop)
  perm x h σ := by
    let τ := Equiv.Perm.decomposeFin.symm ((0:Fin (k+1)),σ)
    have hτ : Fin.cons a (h ∘ σ) = (Fin.cons a h) ∘ τ := by
      funext i
      cases i using Fin.cases <;> simp [τ]
    rw [hτ,hC.perm]
  glue x h i b c := by simp only [Fin.cons_update,hC.glue]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.smul_cont (hC : E396Affine C) (x e : ι → ℝ) (h : Fin k → ι → ℝ) :
    Continuous (fun t : ℝ => C x (Fin.cons (t • e) h)) := by
  exact hC.cont.comp (f := fun t : ℝ => (x,Fin.cons (t • e) h)) (by fun_prop)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_affine_avg (C : (ι → ℝ) → (Fin (k+1) → ι → ℝ) → ℝ)
    (e x : ι → ℝ) (h : Fin k → ι → ℝ) : ℝ :=
  ∫ t : ℝ in 0..1, C x (Fin.cons (t • e) h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.avg [Fintype ι] (hC : E396Affine C) (e : ι → ℝ) :
    E396Affine (e396_affine_avg C e) where
  cont := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z : (ι → ℝ) × (Fin k → ι → ℝ) => fun t : ℝ => C z.1 (Fin.cons (t • e) z.2))
    exact hC.cont.comp (f := fun z : ((ι → ℝ) × (Fin k → ι → ℝ)) × ℝ =>
      (z.1.1,Fin.cons (z.2 • e) z.1.2)) (by fun_prop)
  perm x h σ := by
    unfold e396_affine_avg
    simp_rw [show ∀ t : ℝ, C x (Fin.cons (t • e) (h ∘ σ)) = C x (Fin.cons (t • e) h)
      from fun t => (hC.fixed (t • e)).perm x h σ]
  glue x h i a b := by
    unfold e396_affine_avg
    simp_rw [show ∀ t : ℝ, C x (Fin.cons (t • e) (Function.update h i (a+b))) =
      C x (Fin.cons (t • e) (Function.update h i a)) +
      C (x+a) (Fin.cons (t • e) (Function.update h i b))
      from fun t => (hC.fixed (t • e)).glue x h i a b]
    exact intervalIntegral.integral_add ((hC.smul_cont _ _ _).intervalIntegrable _ _)
      ((hC.smul_cont _ _ _).intervalIntegrable _ _)
end

                  
section
variable {ι : Type} {k : ℕ} {C : (ι → ℝ) → (Fin (k+1) → ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.commute (hC : E396Affine C) (x a b : ι → ℝ) (h : Fin k → ι → ℝ) :
    C (x+b) (Fin.cons a h) =
      C x (Fin.cons a h) + (C (x+a) (Fin.cons b h) - C x (Fin.cons b h)) := by
  have he := hC.head x h a b
  rw [add_comm a b,hC.head] at he
  linarith only [he]

                                                                     
                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.integral (hC : E396Affine C) (e x a : ι → ℝ) (h : Fin k → ι → ℝ) :
    (∫ t : ℝ in 0..1, C (x + t • e) (Fin.cons a h)) =
      C x (Fin.cons a h) + (e396_affine_avg C e (x+a) h - e396_affine_avg C e x h) := by
  have hc := (hC.smul_cont x e h).intervalIntegrable (μ := MeasureTheory.volume) (0:ℝ) (1:ℝ)
  have hc' := (hC.smul_cont (x+a) e h).intervalIntegrable (μ := MeasureTheory.volume) (0:ℝ) (1:ℝ)
  simp_rw [hC.commute x a]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc'.sub hc),
    intervalIntegral.integral_sub hc' hc,intervalIntegral.integral_const]
  simp [e396_affine_avg]

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.periodic (hC : E396Affine C) (e : ι → ℝ)
    (he : ∀ x h, C x (Fin.cons e h) = 0)
    (x a : ι → ℝ) (h : Fin k → ι → ℝ) :
    Function.Periodic (fun t : ℝ => C (x + t • e) (Fin.cons a h)) 1 := by
  intro t
  dsimp only
  rw [add_smul,one_smul,← add_assoc,hC.commute (x+t • e) a e,he,he,sub_zero,add_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.integral_shift (hC : E396Affine C) (e : ι → ℝ)
    (he : ∀ x h, C x (Fin.cons e h) = 0)
    (x a : ι → ℝ) (h : Fin k → ι → ℝ) (s : ℝ) :
    (∫ t : ℝ in 0..1, C (x + s • e + t • e) (Fin.cons a h)) =
      ∫ t : ℝ in 0..1, C (x + t • e) (Fin.cons a h) := by
  let f (t : ℝ) := C (x + t • e) (Fin.cons a h)
  simp_rw [add_assoc x (s • e),← add_smul]
  change (∫ t : ℝ in 0..1, f (s+t)) = ∫ t : ℝ in 0..1, f t
  rw [intervalIntegral.integral_comp_add_left,add_zero]
  simpa only [zero_add] using (hC.periodic e he x a h).intervalIntegral_add_eq s 0

                                                                           
                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.line_zero (hC : E396Affine C) (e : ι → ℝ)
    (he : ∀ x h, C x (Fin.cons e h) = 0)
    (hinv : ∀ x (s : ℝ) h, C (x + s • e) h = C x h)
    (x : ι → ℝ) (h : Fin k → ι → ℝ) (s : ℝ) :
    C x (Fin.cons (s • e) h) = 0 := by
  let f : ℝ →+ ℝ :=
    { toFun := fun t => C x (Fin.cons (t • e) h)
      map_zero' := by rw [zero_smul,hC.zero]
      map_add' := by
        intro u v
        rw [add_smul,hC.head,hinv] }
  have he' : f 1 = 0 := by
    change C x (Fin.cons ((1:ℝ) • e) h) = 0
    rw [one_smul,he]
  have hc : Continuous f := hC.smul_cont x e h
  have hlin := map_real_smul f hc s 1
  rw [he',smul_zero,smul_eq_mul,mul_one] at hlin
  exact hlin

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.line_slot (hC : E396Affine C) (e : ι → ℝ)
    (he : ∀ x h, C x (Fin.cons e h) = 0)
    (hinv : ∀ x (s : ℝ) h, C (x + s • e) h = C x h)
    (x : ι → ℝ) (h : Fin (k+1) → ι → ℝ) (i : Fin (k+1)) (s : ℝ) :
    C x (Function.update h i (h i + s • e)) = C x h := by
  let v := Function.update h i (s • e)
  let τ := Equiv.swap (0:Fin (k+1)) i
  have hzero : C (x+h i) v = 0 := by
    rw [← hC.perm _ v τ,← Fin.cons_self_tail (v ∘ τ)]
    rw [show (v ∘ τ) 0 = s • e by simp [v,τ]]
    exact hC.line_zero e he hinv _ _ _
  rw [hC.glue,Function.update_eq_self,hzero,add_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.line_shift (hC : E396Affine C) (e : ι → ℝ)
    (he : ∀ x h, C x (Fin.cons e h) = 0)
    (hinv : ∀ x (s : ℝ) h, C (x + s • e) h = C x h)
    (x : ι → ℝ) (h : Fin (k+1) → ι → ℝ) (s : Fin (k+1) → ℝ) :
    C x (fun i => h i + s i • e) = C x h := by
  let v (S : Finset (Fin (k+1))) (i : Fin (k+1)) := if i ∈ S then h i + s i • e else h i
  have heq (S) : C x (v S) = C x h := by
    induction S using Finset.induction_on with
    | empty => simp [v]
    | @insert i S hi ih =>
      have hv : v (insert i S) = Function.update (v S) i (v S i + s i • e) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [v,hi]
        · simp [v,hji]
      rw [hv,hC.line_slot e he hinv,ih]
  simpa [v] using heq Finset.univ
end

                
section
open Filter Topology Finset

                                                                         
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_tail {ι : Type} (f : (ι → ℝ) → ℝ)
    (hf : Continuous f) (j : ι) (e : ι → ℝ) (he : e j = 1)
    (hz : ∀ x, 1 ≤ x j → f x = 0) :
    ∃ g : (ι → ℝ) → ℝ, Continuous g ∧ ∀ x, g x - g (x+e) = f x := by
  let H := fun (x : ι → ℝ) (n : ℕ) => f (x + (n:ℝ) • e)
  have hzero (y : ι → ℝ) (N : ℕ) (hN : 1 - y j < N) (n : ℕ) (hn : n ∉ range N) :
      H y n = 0 := by
    apply hz
    have hu : (N:ℝ) ≤ n := by exact_mod_cast not_lt.mp (mt mem_range.mpr hn)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,mul_one]
    linarith
  refine ⟨fun x => ∑' n, H x n,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    obtain ⟨N,hN⟩ := exists_nat_gt (1 - x j)
    have hc : Continuous (fun y => ∑ n ∈ range N, H y n) :=
      continuous_finsetSum _ (fun n _ => hf.comp (continuous_id.add continuous_const))
    apply hc.continuousAt.congr
    have hu : Continuous (fun y : ι → ℝ => 1 - y j) :=
      continuous_const.sub (continuous_apply j)
    filter_upwards [hu.continuousAt.eventually (gt_mem_nhds hN)] with y hy
    exact (tsum_eq_sum (hzero y N hy)).symm
  · intro x
    obtain ⟨N,hN⟩ := exists_nat_gt (1 - x j)
    have hs : Summable (H x) := summable_of_ne_finset_zero (hzero x N hN)
    have hstep (n : ℕ) : H x (n+1) = H (x+e) n := by
      unfold H
      rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul]
      congr 1
      abel
    dsimp only
    rw [hs.tsum_eq_zero_add]
    simp only [hstep,add_sub_cancel_right]
    simp [H]

                                                                      
                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_unit {ι : Type} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (hf : Continuous f) (j : ι) (e : ι → ℝ) (he : e j = 1) :
    ∃ g : (ι → ℝ) → ℝ, Continuous g ∧ ∀ x, g (x+e) - g x = f x := by
  let a := fun x : ι → ℝ => min 1 (max 0 (x j)) * f x
  have ha : Continuous a :=
    (continuous_const.min (continuous_const.max (continuous_apply j))).mul hf
  obtain ⟨u,hu,hu'⟩ := e396_affine_tail (fun x => a (-x)) (ha.comp continuous_neg) j e he
    (by
      intro x hx
      simp only [a,Pi.neg_apply,max_eq_left (by linarith : -(x j) ≤ 0),min_eq_right zero_le_one,
        zero_mul])
  obtain ⟨v,hv,hv'⟩ := e396_affine_tail (fun x => f x - a x) (hf.sub ha) j e he
    (by
      intro x hx
      simp only [a,max_eq_right (zero_le_one.trans hx),min_eq_left hx,one_mul,sub_self])
  refine ⟨fun x => u (-x+e) - v x,(hu.comp (continuous_neg.add continuous_const)).sub hv,?_⟩
  intro x
  have h := hu' (-x)
  rw [neg_neg] at h
  dsimp only
  rw [show -(x+e)+e = -x by abel]
  linarith only [h,hv' x]
end

                  
section
variable {ι : Type} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396AffineExact (ι : Type) (k : ℕ) : Prop :=
  ∀ C : (ι → ℝ) → (Fin k → ι → ℝ) → ℝ, E396Affine C →
    ∃ φ : (ι → ℝ) → ℝ, Continuous φ ∧ ∀ x h, C x h = e396_affine_delta φ x h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_delta_step (φ : (ι → ℝ) → ℝ) (x a : ι → ℝ) (h : Fin k → ι → ℝ) :
    e396_affine_delta φ x (Fin.cons a h) =
      e396_affine_delta φ (x+a) h - e396_affine_delta φ x h := by
  rw [e396_affine_delta_cons,e396_affine_delta_sub]
  simp only [e396_affine_delta,add_right_comm x a]

                                                                      
                                                                   
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.reduce [Fintype ι]
    {C : (ι → ℝ) → (Fin (k+1) → ι → ℝ) → ℝ} (hC : E396Affine C)
    (ih : E396AffineExact ι k) (j : ι) (e : ι → ℝ) (he : e j = 1) :
    ∃ ψ : (ι → ℝ) → ℝ, Continuous ψ ∧
      ∃ D : (ι → ℝ) → (Fin (k+1) → ι → ℝ) → ℝ,
        (∀ x h, C x h = D x h + e396_affine_delta ψ x h) ∧
        ∀ x h (r : ℝ) (s : Fin (k+1) → ℝ), D (x+r • e) (fun i => h i + s i • e) = D x h := by
  obtain ⟨f,hf,hfix⟩ := ih _ (hC.fixed e)
  obtain ⟨g,hg,hunit⟩ := e396_affine_unit f hf j e he
  let R (x : ι → ℝ) (h : Fin (k+1) → ι → ℝ) := C x h - e396_affine_delta g x h
  have hR : E396Affine R := hC.sub (E396Affine.delta _ hg)
  have heR (x h) : R x (Fin.cons e h) = 0 := by
    unfold R
    rw [e396_affine_delta_cons,show (fun y => g (y+e) - g y) = f from funext hunit]
    exact sub_eq_zero.mpr (hfix x h)
  obtain ⟨η,hη,havg⟩ := ih _ (hR.avg e)
  let ψ := fun x => g x - η x
  have hψ : Continuous ψ := hg.sub hη
  let D (x : ι → ℝ) (h : Fin (k+1) → ι → ℝ) := C x h - e396_affine_delta ψ x h
  have hD : E396Affine D := hC.sub (E396Affine.delta _ hψ)
  have hDavg (x a : ι → ℝ) (h : Fin k → ι → ℝ) :
      D x (Fin.cons a h) = ∫ t : ℝ in 0..1, R (x+t • e) (Fin.cons a h) := by
    rw [hR.integral,havg,havg]
    unfold D R ψ
    rw [e396_affine_delta_sub,e396_affine_delta_step η]
    ring
  have heD (x h) : D x (Fin.cons e h) = 0 := by
    rw [hDavg]
    simp only [heR,intervalIntegral.integral_zero]
  have hinv (x : ι → ℝ) (r : ℝ) (h : Fin (k+1) → ι → ℝ) :
      D (x+r • e) h = D x h := by
    rw [← Fin.cons_self_tail h,hDavg,hDavg,hR.integral_shift e heR]
  refine ⟨ψ,hψ,D,?_,?_⟩
  · intro x h
    exact (sub_add_cancel _ _).symm
  · intro x h r s
    rw [hinv,hD.line_shift e heD hinv]
end

                     
section
open Finset

variable {ι : Type} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_affine_proj [DecidableEq ι] (S : Finset ι) :
    (ι → ℝ) →+ (ι → ℝ) where
  toFun x i := if i ∈ S then x i else 0
  map_zero' := by ext i; simp
  map_add' x y := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_proj_cont [DecidableEq ι] (S : Finset ι) :
    Continuous (e396_affine_proj S) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simpa [e396_affine_proj,hi] using continuous_apply (A:=fun _ : ι => ℝ) i
  · simp [e396_affine_proj,hi,continuous_const]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_proj_step [DecidableEq ι] (S : Finset ι) (j : ι) (hj : j ∉ S)
    (x : ι → ℝ) : e396_affine_proj S x =
      e396_affine_proj (insert j S) x + (-x j) • Pi.single j (1:ℝ) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [e396_affine_proj,hj]
  · simp [e396_affine_proj,h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_delta_comp (φ : (ι → ℝ) → ℝ) (P : (ι → ℝ) →+ (ι → ℝ))
    (x : ι → ℝ) (h : Fin k → ι → ℝ) :
    e396_affine_delta (φ ∘ P) x h = e396_affine_delta φ (P x) (P ∘ h) := by
  simp only [e396_affine_delta, Function.comp_apply,map_add,map_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_exact_zero (ι : Type) : E396AffineExact ι 0 := by
  intro C hC
  refine ⟨fun x => C x 0, hC.cont.comp (f:=fun x => (x,0)) (by fun_prop), ?_⟩
  intro x h
  rw [Subsingleton.elim h 0]
  simp [e396_affine_delta]

                                                                     
                                                                        
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Affine.restrict_exact [Fintype ι] [DecidableEq ι]
    {C : (ι → ℝ) → (Fin (k+1) → ι → ℝ) → ℝ} (hC : E396Affine C)
    (ih : E396AffineExact ι k) (S : Finset ι) :
    ∃ φ : (ι → ℝ) → ℝ, Continuous φ ∧ ∀ x h,
      C (e396_affine_proj S x) (e396_affine_proj S ∘ h) = e396_affine_delta φ x h := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,continuous_const,?_⟩
    intro x h
    have hz (y : ι → ℝ) : e396_affine_proj ∅ y = 0 := by ext; simp [e396_affine_proj]
    rw [← Fin.cons_self_tail (e396_affine_proj ∅ ∘ h),Function.comp_apply,hz,hz,hC.zero]
    simp [e396_affine_delta]
  | @insert j S hj hs =>
    obtain ⟨φ,hφ,hp⟩ := hs
    obtain ⟨ψ,hψ,D,hD,hinv⟩ := hC.reduce ih j (Pi.single j 1) (by simp)
    refine ⟨fun x => φ x - ((ψ ∘ e396_affine_proj S) x - (ψ ∘ e396_affine_proj (insert j S)) x),
      hφ.sub ((hψ.comp (e396_affine_proj_cont S)).sub
        (hψ.comp (e396_affine_proj_cont (insert j S)))), ?_⟩
    intro x h
    have hd : D (e396_affine_proj S x) (e396_affine_proj S ∘ h) =
        D (e396_affine_proj (insert j S) x) (e396_affine_proj (insert j S) ∘ h) := by
      simp only [Function.comp_def,e396_affine_proj_step S j hj]
      exact hinv _ (e396_affine_proj (insert j S) ∘ h) _ (fun i => -(h i j))
    rw [e396_affine_delta_sub,e396_affine_delta_sub,e396_affine_delta_comp,
      e396_affine_delta_comp,← hp,hD,hD,hd]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_exact (ι : Type) [Fintype ι] (k : ℕ) : E396AffineExact ι k := by
  classical
  induction k with
  | zero => exact e396_affine_exact_zero _
  | succ k ih =>
    intro C hC
    obtain ⟨φ,hφ,hp⟩ := hC.restrict_exact ih univ
    refine ⟨φ,hφ,?_⟩
    intro x h
    have hu (z : ι → ℝ) : e396_affine_proj univ z = z := by ext; simp [e396_affine_proj]
    simpa only [Function.comp_def,hu] using hp x h

                                                                   
                                                                   
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_primitive {ι : Type} [Fintype ι] {k : ℕ}
    (C : (ι → ℝ) → (Fin k → ι → ℝ) → ℝ)
    (hC : Continuous (Function.uncurry C))
    (hsym : ∀ x h (σ : Equiv.Perm (Fin k)), C x (h ∘ σ) = C x h)
    (hglue : ∀ x h (i : Fin k) a b, C x (Function.update h i (a+b)) =
      C x (Function.update h i a) + C (x+a) (Function.update h i b)) :
    ∃ φ : (ι → ℝ) → ℝ, Continuous φ ∧ ∀ x h, C x h =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1:ℝ)^(k - S.card) * φ (x + ∑ i ∈ S, h i) :=
  e396_affine_exact ι k C ⟨hC,hsym,hglue⟩
end

                    
section
open Finset

variable {ι : Type} {k l : ℕ} {w : ι → ℕ}
    {D : (Finset (Fin k) → ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_waffine (x : ι → ℝ) (h : Fin k → ι → ℝ) (S : Finset (Fin k)) : ι → ℝ :=
  x + ∑ i ∈ S, h i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_waffine_eq (x : ι → ℝ) (h : Fin k → ι → ℝ) :
    e396_waffine x h = (fun S => x + e396_wsum univ (fun j => {j}) h S) := by
  funext S
  simp [e396_waffine,e396_wsum,e396_wterm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.affine (hw : ∀ i, 0 < w i) (x : ι → ℝ) (h : Fin k → ι → ℝ) :
    E396WCube w (e396_waffine x h) := by
  rw [e396_waffine_eq]
  refine (E396WCube.const x).add (E396WCube.wsum ?_)
  intro j _ i hi
  simp only [card_singleton] at hi
  exact False.elim ((not_lt_of_ge (hw i)) hi)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.toAffine [Fintype ι] (hD : E396WCocycle w D)
    (hw : ∀ i, 0 < w i) :
    E396Affine (fun x h => D (e396_waffine x h)) where
  cont := by
    exact hD.continuous.comp_continuous (f := Function.uncurry e396_waffine)
      (by unfold Function.uncurry e396_waffine; fun_prop)
      (fun z => E396WCube.affine hw z.1 z.2)
  perm x h σ := by
    have he : e396_waffine x (h ∘ σ) = fun S => e396_waffine x h (S.map σ.toEmbedding) := by
      funext S
      simp [e396_waffine,sum_map]
    rw [he,hD.symm _ (E396WCube.affine hw _ _)]
  glue x h i a b := by
    apply hD.glue i _ _ _ (E396WCube.affine hw _ _)
      (E396WCube.affine hw _ _) (E396WCube.affine hw _ _)
    intro S hi
    simp only [e396_waffine,sum_insert hi,Function.update_self,sum_update_of_notMem hi]
    simp [add_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPartition.singleton {I : Fin l → Finset (Fin k)}
    (hI : E396WPartition I) (hkl : k ≤ l) :
    ∃ e : Fin l ≃ Fin k, ∀ j, I j = {e j} := by
  choose f hf using hI.pos
  have hinj : Function.Injective f := by
    intro a b hab
    exact (hI.cover (f a)).unique (hf a) (hab ▸ hf b)
  have heq : l = k := le_antisymm (by simpa using Fintype.card_le_of_injective f hinj) hkl
  subst l
  let e := Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩
  refine ⟨e,fun j => ?_⟩
  ext i
  rw [mem_singleton]
  constructor
  · intro hi
    obtain ⟨a,rfl⟩ := e.surjective i
    exact congrArg e ((hI.cover (e a)).unique (hf a) hi)
  · rintro rfl
    exact hf j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPartition.affine [DecidableEq ι] {I : Fin l → Finset (Fin k)}
    (hI : E396WPartition I) (hkl : k ≤ l) (x : ι → ℝ) (p : Fin l → ι) (h : Fin l → ℝ) :
    ∃ a : Fin k → ι → ℝ, e396_wblock x I p h = e396_waffine x a := by
  obtain ⟨e,he⟩ := hI.singleton hkl
  refine ⟨e396_wunit p h ∘ e.symm, ?_⟩
  rw [e396_waffine_eq]
  funext S
  unfold e396_wblock e396_wsum
  rw [← e.sum_comp (fun j => e396_wterm ({j} : Finset (Fin k)) ((e396_wunit p h ∘ e.symm) j) S)]
  simp only [Function.comp_apply, Equiv.symm_apply_apply,he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.affine [Fintype ι] [DecidableEq ι]
    (hD : E396WCocycle w D) (hw : ∀ i, 0 < w i) :
    ∃ φ : (ι → ℝ) → ℝ, Continuous φ ∧ ∀ l, k ≤ l →
      e396_wpure w (fun c => D c - e396_wdelta φ c) l := by
  obtain ⟨φ,hφ,hp⟩ := e396_affine_exact ι k _ (hD.toAffine hw)
  refine ⟨φ,hφ,?_⟩
  intro l hl x I p h hI _
  obtain ⟨a,ha⟩ := hI.affine hl x p h
  rw [ha]
  exact sub_eq_zero.mpr (hp x a)
end

                
section
open Finset

variable {ι : Type} {k : ℕ} {G : E396Nil ι} {g : ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.weighted (hg : G.Seq g) (x : ℝ) (h : Fin k → ℝ) :
    E396WCube G.w (fun S : Finset (Fin k) => g (x + ∑ i ∈ S, h i)) := by
  let c := e396_waffine (fun _ : Unit => x) (fun i (_ : Unit) => h i)
  have hc : E396WCube (fun _ => 1) c := E396WCube.affine (fun _ => by exact Nat.one_pos) _ _
  have hp := hg.poly (v:= fun _ : Unit => 1) (E396WPoly.var ())
  have he (S) : c S () = x + ∑ i ∈ S, h i := by
    simp [c,e396_waffine,Finset.sum_apply]
  simpa only [he] using hp.weightedCube hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.cube (hg : G.Seq g) (x : ℝ) (h : Fin k → ℝ) :
    (fun S : Finset (Fin k) => G.proj (g (x + ∑ i ∈ S, h i))) ∈ G.cubes k :=
  ⟨_,hg.weighted x h,fun _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.int_cube (hg : G.Seq g) (x : ℤ) (h : Fin k → ℤ) :
    (fun S : Finset (Fin k) => G.proj (g ((x + ∑ i ∈ S, h i : ℤ):ℝ))) ∈ G.cubes k := by
  simpa only [Int.cast_add,Int.cast_sum] using hg.cube x (fun i => (h i:ℝ))
end

              
section
open Function

section

variable {ι : Type} {w : ι → ℕ} {d : ℕ} {f : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.rat_repr (hf : E396RPoly w d f) :
    ∃ p : MvPolynomial ι ℚ, ∀ x : ι → ℝ, f x = MvPolynomial.aeval x p := by
  induction hf with
  | const a h =>
    obtain ⟨q,rfl⟩ := h rfl
    exact ⟨MvPolynomial.C q, by simp⟩
  | var i => exact ⟨MvPolynomial.X i, by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨p,hp⟩ := h₁
    obtain ⟨q,hq⟩ := h₂
    exact ⟨p+q,fun x => by simp only [hp,hq,map_add]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨p,hp⟩ := h₁
    obtain ⟨q,hq⟩ := h₂
    exact ⟨p*q,fun x => by simp only [hp,hq,map_mul]⟩
  | mono _ _ h => exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ext_group {G H : E396Nil ι} (hw : G.w = H.w)
    (hm : G.mul = H.mul) (hi : G.inv = H.inv) : G = H := by
  cases G
  cases H
  cases hw
  cases hm
  cases hi
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.instCountable [Finite ι] : Countable (E396Nil ι) := by
  classical
  choose p hp using fun (G : E396Nil ι) i => (G.mul_poly i).rat_repr
  choose q hq using fun (G : E396Nil ι) i => (G.inv_poly i).rat_repr
  let code := fun G : E396Nil ι => (G.w, p G, q G)
  have hc : Injective code := by
    intro G H h
    obtain ⟨hw,h₁,h₂⟩ := show G.w = H.w ∧ p G = p H ∧ q G = q H by
      simpa only [code,Prod.mk.injEq] using h
    refine E396Nil.ext_group hw ?_ ?_
    · funext x y i
      exact (hp G i (Sum.elim x y)).trans ((congrArg (MvPolynomial.aeval (Sum.elim x y))
        (congrFun h₁ i)).trans (hp H i (Sum.elim x y)).symm)
    · funext x i
      exact (hq G i x).trans ((congrArg (MvPolynomial.aeval x) (congrFun h₂ i)).trans
        (hq H i x).symm)
  exact hc.countable

end
end

                
section
open Function Topology

section

variable {ι κ : Type} (G : E396Nil ι) (e : ι ≃ κ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.reindex : E396Nil κ where
  w j := G.w (e.symm j)
  pos j := G.pos _
  mul x y j := G.mul (x ∘ e) (y ∘ e) (e.symm j)
  inv x j := G.inv (x ∘ e) (e.symm j)
  assoc x y z := by
    funext j
    simp only [comp_def,Equiv.symm_apply_apply,G.assoc]
  zero_mul x := by
    funext j
    simp only [comp_def,Pi.zero_apply]
    change G.mul 0 (x ∘ e) (e.symm j) = x j
    rw [G.zero_mul,comp_apply,Equiv.apply_symm_apply]
  mul_zero x := by
    funext j
    simp only [comp_def,Pi.zero_apply]
    change G.mul (x ∘ e) 0 (e.symm j) = x j
    rw [G.mul_zero,comp_apply,Equiv.apply_symm_apply]
  inv_mul x := by
    funext j
    simp only [comp_def,Equiv.symm_apply_apply,G.inv_mul,Pi.zero_apply]
  mul_inv x := by
    funext j
    simp only [comp_def,Equiv.symm_apply_apply,G.mul_inv,Pi.zero_apply]
  mul_poly := by
    intro j
    let w : κ → ℕ := fun i => G.w (e.symm i)
    have h : E396WMap true (Sum.elim w w) (Sum.elim G.w G.w)
        (fun z => Sum.elim (fun i => z (.inl (e i))) (fun i => z (.inr (e i)))) := by
      rintro (i|i)
      · simpa only [w,Sum.elim_inl,Equiv.symm_apply_apply] using
          (E396WPoly.var (rat := true) (w := Sum.elim w w) (.inl (e i)))
      · simpa only [w,Sum.elim_inr,Equiv.symm_apply_apply] using
          (E396WPoly.var (rat := true) (w := Sum.elim w w) (.inr (e i)))
    exact (G.mul_poly (e.symm j)).comp h
  inv_poly := by
    intro j
    let w : κ → ℕ := fun i => G.w (e.symm i)
    have h : E396WMap true w G.w (fun z => z ∘ e) := by
      intro i
      simpa only [w,comp_apply,Equiv.symm_apply_apply] using
        (E396WPoly.var (rat := true) (w := w) (e i))
    exact (G.inv_poly (e.symm j)).comp h
  int_mul {x y} hx hy j :=
    G.int_mul (x := x ∘ e) (y := y ∘ e) (fun i => hx (e i)) (fun i => hy (e i)) (e.symm j)
  int_inv {x} hx j := G.int_inv (x := x ∘ e) (fun i => hx (e i)) (e.symm j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.reindex_w (i : κ) : (G.reindex e).w i = G.w (e.symm i) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.reindex_rel (x y : κ → ℝ) :
    (G.reindex e).rel x y ↔ G.rel (x ∘ e) (y ∘ e) := by
  unfold E396Nil.rel e396_intPoint
  simp only [E396Nil.reindex, comp_def, Equiv.symm_apply_apply]
  exact ⟨fun h i => by simpa using h (e i), fun h j => h (e.symm j)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.unindex : (G.reindex e).Space → G.Space :=
  Quotient.lift (fun x => G.proj (x ∘ e))
    (fun x y h => (G.proj_eq _ _).mpr ((G.reindex_rel e x y).mp h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.unindex_proj (x : κ → ℝ) :
    G.unindex e ((G.reindex e).proj x) = G.proj (x ∘ e) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.unindex_continuous : Continuous (G.unindex e) := by
  apply (G.reindex e).quotient_proj.continuous_iff.mpr
  exact G.continuous_proj.comp (continuous_pi (fun i => continuous_apply (e i)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.unindex_bijective : Bijective (G.unindex e) := by
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := (G.reindex e).proj_surjective x
    obtain ⟨b,rfl⟩ := (G.reindex e).proj_surjective y
    rw [(G.reindex e).proj_eq,G.reindex_rel]
    exact (G.proj_eq _ _).mp he
  · intro x
    obtain ⟨y,rfl⟩ := G.proj_surjective x
    exact ⟨(G.reindex e).proj (y ∘ e.symm),by simp [G.unindex_proj,comp_def]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.reindexSpace [Finite κ] : (G.reindex e).Space ≃ₜ G.Space :=
  have := G.instT2
  have := (G.reindex e).instCompact
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (G.unindex_bijective e))
    (G.unindex_continuous e)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.reindexSpace_proj [Finite κ] (x : κ → ℝ) :
    G.reindexSpace e ((G.reindex e).proj x) = G.proj (x ∘ e) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.reindexSeq {g : ℝ → ι → ℝ} (hg : G.Seq g) :
    (G.reindex e).Seq (fun t => g t ∘ e.symm) := fun j => hg (e.symm j)

end
end

             
section
open Function Topology TopologicalSpace

section

variable {ι : Type} [Finite ι] (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.bounded_tests :
    ∃ f : ℕ → C(G.Space, ℝ), (∀ n x, |f n x| ≤ 1) ∧
      ∀ g : C(G.Space, ℝ), (∀ x, |g x| ≤ 1) → ∀ ε : ℝ, 0 < ε →
        ∃ n, ∀ x, |g x - f n x| < ε := by
  have := G.instT2
  have := G.instCompact
  have := G.instSecondCountable
  let B := {g : C(G.Space, ℝ) // ∀ x, |g x| ≤ 1}
  have : Nonempty B := ⟨0,fun _ => by simp⟩
  obtain ⟨f,hf⟩ := exists_dense_seq B
  refine ⟨fun n => (f n).val, fun n => (f n).property, fun g hg ε hε => ?_⟩
  obtain ⟨n,hn⟩ := hf.exists_dist_lt ⟨g,hg⟩ hε
  change dist g (f n).val < ε at hn
  rw [dist_eq_norm] at hn
  exact ⟨n, fun x => (Real.norm_eq_abs _).symm.trans_lt
    (((g-(f n).val).norm_coe_le_norm x).trans_lt hn)⟩

end

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396NilCode (k : ℕ) where
  dim : ℕ
  group : E396Nil (Fin dim)
  wt : ∀ i, group.w i < k
  test : ℕ

section

variable {k : ℕ} (a : E396NilCode k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396NilCode.instCountable : Countable (E396NilCode k) := by
  let code := fun a : E396NilCode k =>
    (⟨a.dim,a.group,a.test⟩ : Σ n, E396Nil (Fin n) × ℕ)
  have hc : Injective code := by
    rintro ⟨m,G,hG,i⟩ ⟨n,H,hH,j⟩ h
    change (⟨m,G,i⟩ : Σ n, E396Nil (Fin n) × ℕ) = ⟨n,H,j⟩ at h
    cases h
    rfl
  have inst (n : ℕ) : Countable (E396Nil (Fin n)) := E396Nil.instCountable
  exact hc.countable

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396NilCode.fn : C(a.group.Space, ℝ) :=
  a.group.bounded_tests.choose a.test

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396NilCode.unit (x : a.group.Space) : |a.fn x| ≤ 1 :=
  a.group.bounded_tests.choose_spec.1 a.test x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396NilCode.dense {ι : Type} [Finite ι] (G : E396Nil ι)
    (hw : ∀ i, G.w i < k) (f : C(G.Space, ℝ)) (hf : ∀ x, |f x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : E396NilCode k, ∀ g, G.Seq g →
      ∃ h, a.group.Seq h ∧ ∀ t, |f (G.proj (g t)) - a.fn (a.group.proj (h t))| < ε := by
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let F : C((G.reindex e).Space, ℝ) :=
    ⟨fun x => f (G.unindex e x), f.continuous.comp (G.unindex_continuous e)⟩
  obtain ⟨n,hn⟩ := (G.reindex e).bounded_tests.choose_spec.2 F
    (fun x => hf (G.unindex e x)) ε hε
  let a : E396NilCode k := ⟨_,G.reindex e,fun i => hw (e.symm i),n⟩
  refine ⟨a,fun g hg => ⟨_,G.reindexSeq e hg,fun t => ?_⟩⟩
  let x := (G.reindex e).proj (g t ∘ e.symm)
  have he : F x = f (G.proj (g t)) := by
    simp [F,x,G.unindex_proj,comp_def]
  rw [← he]
  exact hn x

end
end

                
section
open Function

noncomputable section

variable {ι κ : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.prod (G : E396Nil ι) (H : E396Nil κ) : E396Nil (ι ⊕ κ) where
  w := Sum.elim G.w H.w
  pos := by rintro (i|i); exact G.pos i; exact H.pos i
  mul := fun x y => Sum.elim (G.mul (x ∘ Sum.inl) (y ∘ Sum.inl))
    (H.mul (x ∘ Sum.inr) (y ∘ Sum.inr))
  inv := fun x => Sum.elim (G.inv (x ∘ Sum.inl)) (H.inv (x ∘ Sum.inr))
  assoc := by
    intro x y z
    funext i
    cases i with
    | inl i => exact congrFun (G.assoc (x ∘ Sum.inl) (y ∘ Sum.inl) (z ∘ Sum.inl)) i
    | inr i => exact congrFun (H.assoc (x ∘ Sum.inr) (y ∘ Sum.inr) (z ∘ Sum.inr)) i
  zero_mul := by
    intro x
    funext i
    cases i with
    | inl i => exact congrFun (G.zero_mul (x ∘ Sum.inl)) i
    | inr i => exact congrFun (H.zero_mul (x ∘ Sum.inr)) i
  mul_zero := by
    intro x
    funext i
    cases i with
    | inl i => exact congrFun (G.mul_zero (x ∘ Sum.inl)) i
    | inr i => exact congrFun (H.mul_zero (x ∘ Sum.inr)) i
  inv_mul := by
    intro x
    funext i
    cases i with
    | inl i => exact congrFun (G.inv_mul (x ∘ Sum.inl)) i
    | inr i => exact congrFun (H.inv_mul (x ∘ Sum.inr)) i
  mul_inv := by
    intro x
    funext i
    cases i with
    | inl i => exact congrFun (G.mul_inv (x ∘ Sum.inl)) i
    | inr i => exact congrFun (H.mul_inv (x ∘ Sum.inr)) i
  mul_poly := (G.mprod (E396WMap.fst.comp .fst) (E396WMap.fst.comp .snd)).pair
    (H.mprod (E396WMap.snd.comp .fst) (E396WMap.snd.comp .snd))
  inv_poly := (G.minv .fst).pair (H.minv .snd)
  int_mul := by
    intro x y hx hy
    rintro (i|i)
    · exact G.int_mul (x := x ∘ Sum.inl) (y := y ∘ Sum.inl)
        (fun k => hx (.inl k)) (fun k => hy (.inl k)) i
    · exact H.int_mul (x := x ∘ Sum.inr) (y := y ∘ Sum.inr)
        (fun k => hx (.inr k)) (fun k => hy (.inr k)) i
  int_inv := by
    intro x hx
    rintro (i|i)
    · exact G.int_inv (x := x ∘ Sum.inl) (fun k => hx (.inl k)) i
    · exact H.int_inv (x := x ∘ Sum.inr) (fun k => hx (.inr k)) i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.prod_weight {G : E396Nil ι} {H : E396Nil κ} {d : ℕ}
    (hG : ∀ i, G.w i < d) (hH : ∀ i, H.w i < d) :
    ∀ i, (G.prod H).w i < d := by
  rintro (i|i)
  · exact hG i
  · exact hH i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.prod {G : E396Nil ι} {H : E396Nil κ} {g : ℝ → ι → ℝ}
    {h : ℝ → κ → ℝ} (hg : G.Seq g) (hh : H.Seq h) :
    (G.prod H).Seq (fun t => Sum.elim (g t) (h t)) := by
  rintro (i|i)
  · exact hg i
  · exact hh i

variable (G : E396Nil ι) (H : E396Nil κ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.prodFst : (G.prod H).Space → G.Space :=
  Quotient.lift (fun x => G.proj (x ∘ Sum.inl)) fun _ _ h =>
    (G.proj_eq _ _).mpr (fun i => h (.inl i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.prodFst_apply (x : ι → ℝ) (y : κ → ℝ) :
    G.prodFst H ((G.prod H).proj (Sum.elim x y)) = G.proj x := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.continuous_prodFst : Continuous (G.prodFst H) := by
  apply (G.prod H).quotient_proj.continuous_iff.mpr
  exact G.continuous_proj.comp
    (continuous_pi (f := fun x : ι ⊕ κ → ℝ => x ∘ Sum.inl) fun i => continuous_apply (Sum.inl i : ι ⊕ κ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.prodSnd : (G.prod H).Space → H.Space :=
  Quotient.lift (fun x => H.proj (x ∘ Sum.inr)) fun _ _ h =>
    (H.proj_eq _ _).mpr (fun i => h (.inr i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.prodSnd_apply (x : ι → ℝ) (y : κ → ℝ) :
    G.prodSnd H ((G.prod H).proj (Sum.elim x y)) = H.proj y := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.continuous_prodSnd : Continuous (G.prodSnd H) := by
  apply (G.prod H).quotient_proj.continuous_iff.mpr
  exact H.continuous_proj.comp
    (continuous_pi (f := fun x : ι ⊕ κ → ℝ => x ∘ Sum.inr) fun i => continuous_apply (Sum.inr i : ι ⊕ κ))
end
end

              
section
open Filter Finset Topology
open scoped ComplexConjugate BigOperators

noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Rank.Arr (G : ℕ → Type) := ∀ X, G X → ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Rank.Ker (G : ℕ → Type) := ∀ X, G X → G X → ℂ

variable {G : ℕ → Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.Bdd (f : E396Rank.Arr G) : Prop :=
  ∃ C : ℝ, ∀ X x, ‖f X x‖ ≤ C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.KBdd (K : E396Rank.Ker G) : Prop :=
  ∃ C : ℝ, ∀ X x y, ‖K X x y‖ ≤ C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.Phase (f : E396Rank.Arr G) : Prop := ∀ X x, ‖f X x‖ = 1

variable [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.ip {A : Type} [Fintype A] (f g : A → ℂ) : ℂ :=
  𝔼 x, conj (f x) * g x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.action {A : Type} [Fintype A] (K : A → A → ℂ) (f : A → ℂ) (x : A) :=
  𝔼 y, K x y * f y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.comp {A : Type} [Fintype A] (K L : A → A → ℂ) (x z : A) :=
  𝔼 y, K x y * L y z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.sign (n : ℕ) (z : ℂ) := if Even n then z else conj z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.corner {A : Type} [AddCommGroup A] {d : ℕ}
    (x : A) (h : Fin d → A) (S : Finset (Fin d)) := x + ∑ i ∈ S, h i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.cube {A : Type} [AddCommGroup A] (d : ℕ) (f : A → ℂ) (x : A)
    (h : Fin d → A) :=
  ∏ S : Finset (Fin d), E396Rank.sign S.card (f (E396Rank.corner x h S))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.gowers {A : Type} [AddCommGroup A] [Fintype A] (d : ℕ) (f : A → ℂ) :=
  𝔼 x, 𝔼 h, E396Rank.cube d f x h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.Dual {A : Type} [AddCommGroup A] [Fintype A] (d : ℕ)
    (g : Finset (Fin d) → A → ℂ) (x : A) :=
  𝔼 h : Fin d → A, ∏ S ∈ univ.erase (∅ : Finset (Fin d)), g S (E396Rank.corner x h S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.Lower (w : E396Window) (d : ℕ) (f : E396Rank.Arr G) : Prop :=
  E396Rank.Bdd f ∧ ∀ g : E396Rank.Arr G, E396Rank.Bdd g →
    Tendsto (fun X => E396Rank.gowers d (g X)) w.base (𝓝 0) →
    Tendsto (fun X => E396Rank.ip (g X) (f X)) w.base (𝓝 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.Good (w : E396Window) (d : ℕ) (K : E396Rank.Ker G) : Prop :=
  E396Rank.KBdd K ∧ ∀ t : ∀ X, G X, E396Rank.Lower w d (fun X x => K X x (x + t X))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.Extraction (w : E396Window) (d : ℕ) (f : E396Rank.Arr G) : Prop :=
  ∃ φ : E396Rank.Arr G, E396Rank.Phase φ ∧
    (¬ Tendsto (fun X => E396Rank.ip (φ X) (f X)) w.base (𝓝 0)) ∧
    ∀ t : ∀ X, G X, E396Rank.Lower w d (fun X x => φ X x * conj (φ X (x + t X)))
end
end

              
section
open Filter Finset E396Nil
open scoped BigOperators
noncomputable section

                                                                         
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Model (d : ℕ) where
  ι : Type
  [finite : Fintype ι]
  G : E396Nil ι
  weight : ∀ i, G.w i < d
  F : G.Space → ℝ
  cont : Continuous F
  bound : ∀ q, |F q| ≤ 1


variable {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.Model.Path (M : Model d) := {g : ℝ → M.ι → ℝ // M.G.Seq g}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Model.eval (M : Model d) (g : M.Path) (x : ℤ) : ℝ :=
  M.F (M.G.proj (g.val x))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.eval_bound (M : Model d) (g : M.Path) (x : ℤ) :
    |M.eval g x| ≤ 1 := M.bound _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Model.shift (M : Model d) (g : M.Path) (u : ℤ) : M.Path :=
  ⟨fun t => g.val (1*t+u), g.property.reparam 1 u⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.eval_shift (M : Model d) (g : M.Path) (u x : ℤ) :
    M.eval (M.shift g u) x = M.eval g (x+u) := by
  simp [eval, shift]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Model.neg (M : Model d) : Model d where
  ι := M.ι
  finite := M.finite
  G := M.G
  weight := M.weight
  F := fun q => -M.F q
  cont := M.cont.neg
  bound := fun q => by rw [abs_neg]; exact M.bound q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.eval_neg (M : Model d) (g : M.Path) (x : ℤ) :
    M.neg.eval g x = -M.eval g x := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.clip (x : ℝ) := max (-1) (min 1 x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.clip_bound (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.clip_sq {a : ℝ} (ha : |a| ≤ 1) (x : ℝ) :
    (a - clip x)^2 ≤ (a-x)^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  unfold clip
  rcases le_total x (-1) with hx|hx
  · rw [max_eq_left ((min_le_right _ _).trans hx)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [max_eq_right (le_min (by norm_num) hx)]
  rcases le_total x 1 with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h, ← neg_sq, ← neg_sq (a-x)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Model.step (M N : Model d) (ρ : ℝ) : Model d where
  ι := M.ι ⊕ N.ι
  finite := by letI := M.finite; letI := N.finite; infer_instance
  G := M.G.prod N.G
  weight := prod_weight M.weight N.weight
  F := fun q => clip (M.F (M.G.prodFst N.G q) + ρ * N.F (M.G.prodSnd N.G q))
  cont := continuous_const.max (continuous_const.min
    ((M.cont.comp (M.G.continuous_prodFst N.G)).add
      (continuous_const.mul (N.cont.comp (M.G.continuous_prodSnd N.G)))))
  bound := fun _ => clip_bound _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Model.stepPath (M N : Model d) (ρ : ℝ) (g : M.Path) (h : N.Path) :
    (M.step N ρ).Path :=
  ⟨fun t => Sum.elim (g.val t) (h.val t), g.property.prod h.property⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.eval_step (M N : Model d) (ρ : ℝ) (g : M.Path) (h : N.Path) (x : ℤ) :
    (M.step N ρ).eval (M.stepPath N ρ g h) x = clip (M.eval g x + ρ * N.eval h x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.empty : E396Nil Empty where
  w := fun _ => 1
  pos := fun _ => Nat.zero_lt_one
  mul := fun _ _ => 0
  inv := fun _ => 0
  assoc := fun _ _ _ => rfl
  zero_mul := fun _ => Subsingleton.elim _ _
  mul_zero := fun _ => Subsingleton.elim _ _
  inv_mul := fun _ => rfl
  mul_inv := fun _ => rfl
  mul_poly := fun i => i.elim
  inv_poly := fun i => i.elim
  int_mul := fun _ _ => e396_intPoint_zero
  int_inv := fun _ => e396_intPoint_zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Model.zero (d : ℕ) : Model d where
  ι := Empty
  G := E396Nil.empty
  weight := fun i => i.elim
  F := fun _ => 0
  cont := continuous_const
  bound := fun _ => by simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Model.zeroPath (d : ℕ) : (Model.zero d).Path :=
  ⟨fun _ => 0, (Model.zero d).G.seq_const 0⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.eval_zero (d : ℕ) (x : ℤ) :
    (Model.zero d).eval (Model.zeroPath d) x = 0 := rfl

                                                                          
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.FiniteInverse (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : List (Model d),
    ∀ᶠ p : ℕ in atTop, ∀ [NeZero p], p.Prime → ∀ f : ZMod p → ℝ,
      (∀ x, |f x| ≤ 1) → δ ≤ ‖E396Rank.gowers d (fun x => (f x : ℂ))‖ →
        ∃ M ∈ L, ∃ g : M.Path, ρ ≤ 𝔼 x, f x * M.eval g x.val
end
end

            
section
open Filter Finset E396Nil E396Rank Topology
open scoped BigOperators

section

variable {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396NilCode.model (a : E396NilCode d) : Model d where
  ι := Fin a.dim
  G := a.group
  weight := a.wt
  F := a.fn
  cont := a.fn.continuous
  bound := a.unit

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396NilCode.model_dense (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : E396NilCode d, ∀ g : M.Path, ∃ h : a.model.Path,
      ∀ n : ℤ, |M.eval g n - a.model.eval h n| < ε := by
  let := M.finite
  obtain ⟨a,ha⟩ := E396NilCode.dense M.G M.weight ⟨M.F,M.cont⟩ M.bound hε
  refine ⟨a,fun g => ?_⟩
  obtain ⟨h,hh,he⟩ := ha _ g.property
  exact ⟨⟨h,hh⟩,fun n => he n⟩

                                                                              
                                                                                 
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Bad (d : ℕ) (P : ℕ → ℕ) [∀ X, NeZero (P X)]
    (f : ∀ X, ZMod (P X) → ℝ) : Prop :=
  (∀ X, X ≤ P X ∧ (P X).Prime) ∧ (∀ X x, |f X x| ≤ 1) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∀ X, δ ≤ ‖gowers d (fun x => (f X x : ℂ))‖) ∧
  ∀ M : Model d, ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ g : M.Path,
    |𝔼 x, f X x * M.eval g x.val| < ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.bad_of_not_finiteInverse (hbad : ¬FiniteInverse d) :
    ∃ (P : ℕ → ℕ) (_ : ∀ X, NeZero (P X)) (f : ∀ X, ZMod (P X) → ℝ), Bad d P f := by
  classical
  unfold FiniteInverse at hbad
  obtain ⟨δ,hδ⟩ := not_forall.mp hbad
  obtain ⟨hδ,hfail⟩ := not_imp.mp hδ
  have := E396NilCode.instCountable (k:=d)
  obtain ⟨code,hcode⟩ := exists_surjective_nat (Option (E396NilCode d))
  let enum (i : ℕ) := ((code i).map E396NilCode.model).getD (Model.zero d)
  let L (X : ℕ) := (List.range X).map enum
  have hc (a : E396NilCode d) : ∀ᶠ X in atTop, a.model ∈ L X := by
    obtain ⟨i,hi⟩ := hcode (some a)
    filter_upwards [eventually_gt_atTop i] with X hX
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hX,by simp [enum,hi]⟩
  let η (X : ℕ) : ℝ := 1 / ((X:ℝ)+1)
  have he (X : ℕ) :
      ∃ (p : ℕ) (_ : NeZero p) (f : ZMod p → ℝ), (X ≤ p ∧ p.Prime) ∧
        (∀ x, |f x| ≤ 1) ∧ δ ≤ ‖gowers d (fun x => (f x : ℂ))‖ ∧
        ∀ M ∈ L X, ∀ g : M.Path, (𝔼 x, f x * M.eval g x.val) < η X := by
    have hu := not_exists.mp (not_and.mp (not_exists.mp hfail (η X)) (by
      unfold η; positivity)) (L X)
    obtain ⟨p,hp,hn⟩ := frequently_atTop.mp (not_eventually.mp hu) X
    push Not at hn
    obtain ⟨hp0,hprime,f,hf,hg,hc⟩ := hn
    exact ⟨p,hp0,f,⟨hp,hprime⟩,hf,hg,hc⟩
  choose P hP f hp hf hg hv using he
  refine ⟨P,hP,f,hp,hf,⟨δ,hδ,hg⟩,?_⟩
  have hη : Tendsto η atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hu (M : Model d) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ X in atTop, ∀ g : M.Path, (𝔼 x, f X x * M.eval g x.val) < ε := by
    obtain ⟨a,ha⟩ := E396NilCode.model_dense M (half_pos hε)
    filter_upwards [hc a,hη.eventually (gt_mem_nhds (half_pos hε))] with X hcX hηX g
    obtain ⟨l,hl⟩ := ha g
    have hu := hv X a.model hcX l
    have he : |(𝔼 x, f X x * M.eval g x.val) - (𝔼 x, f X x * a.model.eval l x.val)| ≤ ε/2 := by
      rw [← expect_sub_distrib]
      refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
      intro x _
      rw [← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf X x)).trans (hl _).le
    linarith [(abs_le.mp he).2]
  intro M ε hε
  filter_upwards [hu M ε hε, hu M.neg ε hε] with X h₁ h₂ g
  have hr := h₂ g
  simp only [Model.eval_neg, mul_neg, expect_neg_distrib] at hr
  exact abs_lt.mpr ⟨by linarith, h₁ g⟩

end
end

            
section
open Filter Finset Topology Function E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

section
variable {A : Type} [Fintype A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_norm_expect (f : A → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_conj_expect (f : A → ℂ) :
    conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_norm_sq (f : A → ℂ) :
    (𝔼 x, ‖f x‖ ^ 2) = ‖𝔼 x, f x * conj (f x)‖ := by
  have hn : 0 ≤ 𝔼 x, ‖f x‖ ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_expect,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_square (f g : A → ℂ) :
    ‖𝔼 x, f x * g x‖ ^ 2 ≤ ‖𝔼 x, f x * conj (f x)‖ * 𝔼 x, ‖g x‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (cs_norm_expect _) 2).trans ?_
  simp only [norm_mul, ← cs_norm_sq]
  exact expect_mul_sq_le_sq_mul_sq _ _ _

variable [AddCommGroup A] {V : Type} [Fintype V] [AddCommGroup V]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_avg_dir (v : A →+ V) (f g : V → ℂ)
    (hg : ∀ x t, g (x + v t) = g x) :
    (𝔼 x, f x * g x) = 𝔼 x, (𝔼 t, f (x + v t)) * g x := by
  simp only [Finset.expect_mul]
  rw [Finset.expect_comm univ univ (fun x t => f (x + v t) * g x)]
  conv_lhs => rw [← Fintype.expect_const (ι := A) (𝔼 x, f x * g x)]
  apply expect_congr rfl
  intro t _
  symm
  apply Fintype.expect_equiv (Equiv.addRight (v t))
  intro x
  simp only [Equiv.coe_addRight, hg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_one (v : A →+ V) (f g : V → ℂ) {C : ℝ}
    (hb : ∀ x, ‖g x‖ ≤ C) (hg : ∀ x t, g (x + v t) = g x) :
    ‖𝔼 x, f x * g x‖ ^ 2 ≤ ‖𝔼 x, 𝔼 t, f x * conj (f (x + v t))‖ * C^2 := by
  let m := fun x => 𝔼 t, f (x + v t)
  have hm : ∀ x t, conj (m (x + v t)) = conj (m x) := by
    intro x t
    congr 1
    apply Fintype.expect_equiv (Equiv.addLeft t)
    intro a
    simp only [Equiv.coe_addLeft, map_add, add_assoc]
  have h : (𝔼 x, 𝔼 t, f x * conj (f (x + v t))) = 𝔼 x, m x * conj (m x) := by
    rw [← cs_avg_dir v f (fun x => conj (m x)) hm]
    simp only [m, cs_conj_expect, mul_expect]
  rw [h, cs_avg_dir v f g hg]
  exact (cs_square m g).trans (mul_le_mul_of_nonneg_left
    (Finset.expect_le univ_nonempty (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2))
    (norm_nonneg _))
end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_sign_succ (n : ℕ) (z : ℂ) :
    E396Rank.sign (n+1) z = conj (E396Rank.sign n z) := by
  by_cases hn : Even n <;> simp [E396Rank.sign, Nat.even_add_one, hn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_sign_norm (n : ℕ) (z : ℂ) :
    ‖E396Rank.sign n z‖ = ‖z‖ := by
  by_cases hn : Even n <;> simp [E396Rank.sign, hn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_sign_mul (n : ℕ) (z w : ℂ) :
    E396Rank.sign n (z*w) = E396Rank.sign n z * E396Rank.sign n w := by
  by_cases hn : Even n <;> simp [E396Rank.sign, hn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_sign_conj (n : ℕ) (z : ℂ) :
    E396Rank.sign n (conj z) = conj (E396Rank.sign n z) := by
  by_cases hn : Even n <;> simp [E396Rank.sign, hn]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A V : Type} [Fintype A] [Fintype V]
variable [AddCommGroup A] [AddCommGroup V]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_update (i : ι) (f : (ι → A) → ℂ) :
    (𝔼 x : ι → A, 𝔼 y : ι → A, f (update x i (y i))) = 𝔼 x, f x := by
  let σ : ((ι → A) × (ι → A)) → ((ι → A) × (ι → A)) :=
    fun p => (update p.1 i (p.2 i), update p.2 i (p.1 i))
  have hs : Involutive σ := by
    rintro ⟨x, y⟩
    simp [σ]
  have h := Fintype.expect_bijective σ hs.bijective
    (fun p => f (update p.1 i (p.2 i))) (fun p => f p.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at h
  simpa only [Fintype.expect_const] using h

omit [Fintype A] [Fintype V] [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_insert (v : ι → A →+ V) (f : V → ℂ) {S : Finset ι}
    {i : ι} (hi : i ∉ S) (x : V) (y z : ι → A) :
    (∏ T ∈ S.powerset, E396Rank.sign T.card
      (f (x + ∑ j ∈ T, v j (z j)) * conj (f ((x + ∑ j ∈ T, v j (z j)) + v i (y i))))) =
      ∏ T ∈ (insert i S).powerset, E396Rank.sign T.card
        (f (x + ∑ j ∈ T, v j (update z i (y i) j))) := by
  rw [prod_powerset_insert hi, ← prod_mul_distrib]
  apply prod_congr rfl
  intro T hT
  have hn := notMem_of_mem_powerset_of_notMem hT hi
  have he : (∑ j ∈ T, v j (update z i (y i) j)) = ∑ j ∈ T, v j (z j) := by
    apply sum_congr rfl
    intro j hj
    rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
  rw [sum_insert hn, update_self, he, card_insert_of_notMem hn, cs_sign_succ,
    cs_sign_mul, cs_sign_conj, add_comm (v i (y i)), add_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_aux (S : Finset ι) (v : ι → A →+ V)
    (f : V → ℂ) (g : ι → V → ℂ) (C : ι → ℝ)
    (hb : ∀ i ∈ S, ∀ x, ‖g i x‖ ≤ C i)
    (ho : ∀ i ∈ S, ∀ x t, g i (x + v i t) = g i x) :
    ‖𝔼 x, f x * ∏ i ∈ S, g i x‖ ^ (2 ^ S.card) ≤
      ‖𝔼 x, 𝔼 h : ι → A, ∏ T ∈ S.powerset,
        E396Rank.sign T.card (f (x + ∑ j ∈ T, v j (h j)))‖ *
      (∏ i ∈ S, C i) ^ (2 ^ S.card) := by
  induction S using Finset.induction_on generalizing V C with
  | empty => simp [E396Rank.sign]
  | @insert i S hi ih =>
    let F (z : V × (ι → A)) := f z.1 * conj (f (z.1 + v i (z.2 i)))
    let G (j : ι) (z : V × (ι → A)) := g j z.1 * conj (g j (z.1 + v i (z.2 i)))
    let u : ι → A →+ V × (ι → A) := fun j => (v j).prod 0
    let a : V → ℂ := fun x => f x * ∏ j ∈ S, g j x
    have h₀ : ‖𝔼 x, f x * ∏ j ∈ insert i S, g j x‖ ^ 2 ≤
        ‖𝔼 z, F z * ∏ j ∈ S, G j z‖ * (C i)^2 := by
      have h := cs_one ((v i).comp (Pi.evalAddMonoidHom (fun _ : ι => A) i)) a (g i)
        (hb i (mem_insert_self _ _)) (fun x y => ho i (mem_insert_self _ _) x (y i))
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simpa only [a, F, G, prod_insert hi, prod_mul_distrib, map_mul, map_prod,
        AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply,
        mul_comm, mul_assoc, mul_left_comm] using h
    have hb' : ∀ j ∈ S, ∀ z, ‖G j z‖ ≤ (C j)^2 := by
      intro j hj z
      have h := hb j (mem_insert_of_mem hj)
      simp only [G, norm_mul, Complex.norm_conj, sq]
      exact mul_le_mul (h _) (h _) (norm_nonneg _) ((norm_nonneg _).trans (h 0))
    have ho' : ∀ j ∈ S, ∀ z t, G j (z + u j t) = G j z := by
      intro j hj z t
      have h := ho j (mem_insert_of_mem hj)
      change g j (z.1 + v j t) * conj (g j (z.1 + v j t + v i ((z.2 + 0) i))) = _
      rw [add_zero, add_right_comm, h, h]
    have h₁ := ih u F G (fun j => (C j)^2) hb' ho'
    have h₂ : (𝔼 z, 𝔼 h : ι → A, ∏ T ∈ S.powerset,
        E396Rank.sign T.card (F (z + ∑ j ∈ T, u j (h j)))) =
        𝔼 x, 𝔼 h : ι → A, ∏ T ∈ (insert i S).powerset,
        E396Rank.sign T.card (f (x + ∑ j ∈ T, v j (h j))) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      apply expect_congr rfl
      intro x _
      rw [Finset.expect_comm]
      rw [← cs_update i (fun h => ∏ T ∈ (insert i S).powerset,
        E396Rank.sign T.card (f (x + ∑ j ∈ T, v j (h j))))]
      apply expect_congr rfl
      intro z _
      apply expect_congr rfl
      intro y _
      rw [← cs_insert v f hi]
      simp only [F, u, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
        AddMonoidHom.prod_apply, AddMonoidHom.zero_apply, sum_const_zero, add_zero]
    rw [h₂, prod_pow] at h₁
    rw [card_insert_of_notMem hi, pow_succ' (2 : ℕ) S.card, pow_mul,
      prod_insert hi, mul_pow, pow_mul, pow_mul, mul_comm (((C i)^2) ^ (2^S.card)),
      ← mul_assoc]
    refine (pow_le_pow_left₀ (sq_nonneg _) h₀ (2^S.card)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
end

section
variable {A V : Type} [Fintype A] [Fintype V] [AddCommGroup A] [AddCommGroup V]
variable {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_hom (L : V →+ A) (hL : Function.Surjective L) (f : A → ℂ) :
    (𝔼 z, f (L z)) = 𝔼 x, f x := by
  choose u hu using hL
  have he : (𝔼 z, f (L z)) = 𝔼 z, 𝔼 t, f (L (z + u t)) := by
    rw [expect_comm]
    conv_lhs => rw [← Fintype.expect_const (ι := A) (𝔼 z, f (L z))]
    apply expect_congr rfl
    intro t _
    symm
    exact Fintype.expect_equiv (Equiv.addRight (u t)) _ _ (fun _ => rfl)
  rw [he]
  conv_rhs => rw [← Fintype.expect_const (ι := V) (𝔼 x, f x)]
  apply expect_congr rfl
  intro z _
  apply Fintype.expect_equiv (Equiv.addLeft (L z))
  intro t
  rw [map_add, hu]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_vn {κ : Type} [Fintype κ]
    (L : V →+ A) (hL : Surjective L)
    (v : Fin d → A →+ V) (hv : ∀ i t, L (v i t) = t)
    (f : A → ℂ) (g : κ → V → ℂ) (C : κ → ℝ)
    (hb : ∀ j x, ‖g j x‖ ≤ C j)
    (ho : ∀ j, ∃ i, ∀ x t, g j (x + v i t) = g j x) :
    ‖𝔼 x, f (L x) * ∏ j, g j x‖ ^ (2 ^ d) ≤
      ‖gowers d f‖ * (∏ j, C j) ^ (2 ^ d) := by
  choose σ hσ using ho
  let G (i : Fin d) (x : V) := ∏ j with σ j = i, g j x
  let B (i : Fin d) := ∏ j with σ j = i, C j
  have hb' : ∀ i ∈ univ, ∀ x, ‖G i x‖ ≤ B i := by
    intro i _ x
    dsimp only [G, B]
    rw [norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb j x)
  have ho' : ∀ i ∈ univ, ∀ x t, G i (x + v i t) = G i x := by
    intro i _ x t
    apply prod_congr rfl
    intro j hj
    obtain ⟨_, rfl⟩ := mem_filter.mp hj
    exact hσ j x t
  have hg : ∀ x, (∏ i, G i x) = ∏ j, g j x :=
    fun x => prod_fiberwise_of_maps_to (fun j _ => mem_univ (σ j)) (fun j => g j x)
  have hB : (∏ i, B i) = ∏ j, C j :=
    prod_fiberwise_of_maps_to (fun j _ => mem_univ (σ j)) C
  have h := cs_aux univ v (fun x => f (L x)) G B hb' ho'
  simp only [hg, hB, card_univ, Fintype.card_fin, powerset_univ, map_add, map_sum, hv] at h
  have e := cs_hom L hL (fun x => 𝔼 t, cube d f x t)
  unfold gowers
  rw [← e]
  exact h
end
end
end

               
section
open Filter Finset Topology Function E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

section
variable {A : Type} [Fintype A] [AddCommGroup A] {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.mixed (d : ℕ) (g : Finset (Fin d) → A → ℂ) :=
  𝔼 x, 𝔼 t : Fin d → A, ∏ S, g S (corner x t S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_mixed (R : Finset (Fin d)) (g : Finset (Fin d) → A → ℂ)
    (C : Finset (Fin d) → ℝ) (hb : ∀ S x, ‖g S x‖ ≤ C S) :
    ‖mixed d g‖ ^ (2 ^ d) ≤ ‖gowers d (g R)‖ * (∏ S ∈ univ.erase R, C S) ^ (2 ^ d) := by
  let L : (A × (Fin d → A)) →+ A := {
    toFun := fun z => corner z.1 z.2 R
    map_zero' := by simp [corner]
    map_add' := by
      intro z y
      simp only [corner, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
      abel }
  have hL : Surjective L := fun x => ⟨(x, 0), by simp [L, corner]⟩
  let v : Fin d → A →+ (A × (Fin d → A)) := fun i =>
    { toFun := fun t => (if i ∈ R then 0 else t,
        fun j => if j = i then if i ∈ R then t else -t else 0)
      map_zero' := by ext <;> simp
      map_add' := by
        intro x y
        ext j <;> split_ifs <;> simp_all only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
          (add_zero), neg_add] <;> by_cases he : j = i <;> simp [he] }
  have hv : ∀ i t, L (v i t) = t := by
    intro i t
    by_cases h : i ∈ R <;> simp [L, v, corner, Finset.sum_ite_eq', h]
  let D := univ.erase R
  let F (S : ↥D) (z : A × (Fin d → A)) := g S.val (corner z.1 z.2 S.val)
  have ho : ∀ S : ↥D, ∃ i, ∀ z t, F S (z + v i t) = F S z := by
    intro S
    have hn : S.val ≠ R := (mem_erase.mp S.property).1
    have he : ∃ i, ¬ (i ∈ S.val ↔ i ∈ R) := by
      by_contra! h
      exact hn (Finset.ext h)
    obtain ⟨i, hi⟩ := he
    refine ⟨i, ?_⟩
    intro z t
    simp only [F, corner, v, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add,
      Prod.snd_add, Pi.add_apply, sum_add_distrib, Finset.sum_ite_eq']
    by_cases hr : i ∈ R
    · have hS : i ∉ S.val := fun h => hi (iff_of_true h hr)
      simp [hr, hS]
    · have hS : i ∈ S.val := by by_contra h; exact hi (iff_of_false h hr)
      simp [hr, hS]
      congr 1
      abel
  have h := cs_vn L hL v hv (g R) F (fun S => C S.val)
    (fun S z => hb S.val _) ho
  have hR : (∏ S : ↥D, C S.val) = ∏ S ∈ D, C S := prod_attach D C
  rw [hR, ← Finset.univ_product_univ, Finset.expect_product] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  unfold mixed
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro t _
  rw [← mul_prod_erase _ _ (mem_univ R)]
  change _ * _ = g R (corner x t R) * _
  exact congrArg (g R (corner x t R) * ·) (prod_attach D (fun S => g S (corner x t S))).symm
end

section
variable {w : E396Window} {d : ℕ} {G : ℕ → Type}
  [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.mixed_zero (R : Finset (Fin d)) (g : Finset (Fin d) → Arr G)
    (hb : ∀ S, Bdd (g S))
    (h : Tendsto (fun X => gowers d (g R X)) w.base (𝓝 0)) :
    Tendsto (fun X => mixed d (fun S => g S X)) w.base (𝓝 0) := by
  unfold Bdd at hb
  choose C hC using hb
  let B := (∏ S ∈ univ.erase R, C S) ^ (2 ^ d)
  have h' : Tendsto (fun X => ‖gowers d (g R X)‖ * B) w.base (𝓝 0) := by
    simpa using h.norm.mul_const B
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h'.eventually (gt_mem_nhds (pow_pos he (2 ^ d)))] with X hX
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ (2 ^ d) he.le
    ((cs_mixed R (fun S => g S X) C (fun S x => hC S X x)).trans_lt hX)

end
end
end

              
section
open Filter Finset Topology E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {G : ℕ → Type} [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]
  {w : E396Window} {d : ℕ} {K L : Ker G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.seqUniform {ι : ℕ → Type} [∀ X, Nonempty (ι X)]
    {u : ∀ X, ι X → ℂ}
    (hu : ∀ t : ∀ X, ι X, Tendsto (fun X => u X (t X)) w.base (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in w.base, ∀ i, ‖u X i‖ < ε := by
  classical
  by_contra hn
  have hb : ∀ᶠ X in w.base, ∃ i, ¬ ‖u X i‖ < ε := by
    simpa only [not_forall] using (Ultrafilter.eventually_not.mpr hn)
  choose! t ht using show ∀ X, (∃ i, ¬ ‖u X i‖ < ε) → ∃ i, ¬ ‖u X i‖ < ε from fun X a => a
  obtain ⟨X,hX,hX'⟩ := (hb.and ((hu t).norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < ε by simpa)))).exists
  exact ht X hX hX'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.seqMean {ι : ℕ → Type} [∀ X, Fintype (ι X)] [∀ X, Nonempty (ι X)]
    {u : ∀ X, ι X → ℂ}
    (hu : ∀ t : ∀ X, ι X, Tendsto (fun X => u X (t X)) w.base (𝓝 0)) :
    Tendsto (fun X => 𝔼 i, u X i) w.base (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [seqUniform hu (half_pos he)] with X hX
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt ((RCLike.norm_expect_le (K:=ℂ)).trans
    (expect_le univ_nonempty fun i _ => (hX i).le)) (half_lt_self he)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.mean {ι : ℕ → Type} [∀ X, Fintype (ι X)] [∀ X, Nonempty (ι X)]
    {u : ∀ X, ι X → G X → ℂ} {C : ℝ} (hu : ∀ X i x, ‖u X i x‖ ≤ C)
    (h : ∀ t : ∀ X, ι X, Lower w d (fun X => u X (t X))) :
    Lower w d (fun X x => 𝔼 i, u X i x) := by
  refine ⟨⟨C, fun X x => (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun i _ => hu X i x)⟩, ?_⟩
  intro g hg hg'
  have H := seqMean (w:=w) (u:= fun X i => ip (g X) (u X i)) (fun t => (h t).2 g hg hg')
  refine H.congr' (Eventually.of_forall fun X => ?_)
  unfold ip
  simp_rw [mul_expect]
  rw [expect_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Good.add (hK : Good w d K) (hL : Good w d L) :
    Good w d (fun X x y => K X x y + L X x y) := by
  obtain ⟨C,hC⟩ := hK.1
  obtain ⟨B,hB⟩ := hL.1
  have hb (X x y) : ‖K X x y + L X x y‖ ≤ C+B :=
    (norm_add_le _ _).trans (add_le_add (hC X x y) (hB X x y))
  refine ⟨⟨_,hb⟩,fun t => ⟨⟨_, fun X x => hb X x _⟩,fun g hg hg' => ?_⟩⟩
  have H := ((hK.2 t).2 g hg hg').add ((hL.2 t).2 g hg hg')
  simpa only [ip, mul_add, expect_add_distrib, add_zero] using H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Good.smul (hK : Good w d K) (a : ℂ) :
    Good w d (fun X x y => a * K X x y) := by
  obtain ⟨C,hC⟩ := hK.1
  have hb (X x y) : ‖a * K X x y‖ ≤ ‖a‖*C :=
    (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hC X x y) (norm_nonneg _))
  refine ⟨⟨_,hb⟩,fun t => ⟨⟨_, fun X x => hb X x _⟩,fun g hg hg' => ?_⟩⟩
  have H := ((hK.2 t).2 g hg hg').const_mul a
  rw [mul_zero] at H
  refine H.congr' (Eventually.of_forall fun X => ?_)
  unfold ip
  rw [mul_expect]
  exact expect_congr rfl fun x _ => mul_left_comm _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Good.uniform
    (hb : KBdd K) (h : ∀ ε : ℝ, 0 < ε → ∃ L : Ker G, Good w d L ∧
      ∀ᶠ X in w.base, ∀ x y, ‖K X x y - L X x y‖ ≤ ε) : Good w d K := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨⟨_,hB⟩,fun t => ⟨⟨_,fun X x => hB X x _⟩,fun g hg hg' => ?_⟩⟩
  obtain ⟨C,hC⟩ := hg
  have hc : 0 < C+1 := by linarith [norm_nonneg (g 0 0), hC 0 0]
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨L,hL,hNear⟩ := h (ε/2/(C+1)) (by positivity)
  have hl := (Metric.tendsto_nhds.mp ((hL.2 t).2 g ⟨_,hC⟩ hg')) _ (half_pos he)
  filter_upwards [hNear,hl] with X hn hx
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt ?_ hx).trans_eq (add_halves ε))
  rw [dist_eq_norm]
  unfold ip
  rw [← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun x _ => ?_)
  rw [← mul_sub, norm_mul, RCLike.norm_conj]
  exact (mul_le_mul ((hC X x).trans (by linarith : C ≤ C+1)) (hn x _) (norm_nonneg _) hc.le).trans
    (mul_div_cancel₀ _ hc.ne').le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Good.compose (hK : Good w d K) (hL : Good w d L)
    (mulLower : ∀ {f g : Arr G}, Lower w d f → Lower w d g → Lower w d (f*g))
    (shLower : ∀ {f : Arr G}, Lower w d f → ∀ t : ∀ X, G X,
      Lower w d (fun X x => f X (x+t X))) :
    Good w d (fun X => comp (K X) (L X)) := by
  obtain ⟨C,hC⟩ := hK.1
  obtain ⟨B,hB⟩ := hL.1
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 0 0)
  have hb (X x y z) : ‖K X x y * L X y z‖ ≤ C*B := by
    rw [norm_mul]
    exact mul_le_mul (hC X x y) (hB X y z) (norm_nonneg _) hc
  refine ⟨⟨C*B,fun X x z => (RCLike.norm_expect_le (K:=ℂ)).trans
    (expect_le univ_nonempty fun y _ => hb X x y z)⟩,fun t => ?_⟩
  let U : ∀ X, G X → G X → ℂ :=
    fun X y x => K X x (x+y) * L X (x+y) (x+t X)
  have he : (fun X x => comp (K X) (L X) x (x+t X)) = fun X x => 𝔼 y, U X y x := by
    funext X x
    exact (Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun y => rfl)).symm
  rw [he]
  refine Lower.mean (u:=U) (C:=C*B) (fun X y x => hb X x _ _) (fun r => ?_)
  have hx := mulLower (hK.2 r) (shLower (hL.2 (fun X => t X - r X)) r)
  have hu : (fun X => U X (r X)) = (fun X x => K X x (x+r X)) *
      (fun X x => L X (x+r X) (x+r X+(t X-r X))) := by
    funext X x
    simp only [U, Pi.mul_apply, add_assoc, add_sub_cancel]
  rw [hu]
  exact hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Rank.Closed (w : E396Window) (d : ℕ) (G : ℕ → Type)
    [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] : Prop where
  mul : ∀ {f g : Arr G}, Lower w d f → Lower w d g → Lower w d (f*g)
  shift : ∀ {f : Arr G}, Lower w d f → ∀ t : ∀ X, G X,
    Lower w d (fun X x => f X (x+t X))
  starMem : ∀ {f : Arr G}, Lower w d f → Lower w d (fun X x => star (f X x))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Good.prod (hK : Good w d K) (hL : Good w d L) (c : Closed w d G) :
    Good w d (fun X => comp (K X) (L X)) :=
  hK.compose hL c.mul c.shift

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Good.dag (hK : Good w d K) (c : Closed w d G) :
    Good w d (fun X x y => conj (K X y x)) := by
  obtain ⟨C,hC⟩ := hK.1
  refine ⟨⟨C,fun X x y => by simpa using hC X y x⟩,fun t => ?_⟩
  simpa only [add_neg_cancel_right, starRingEnd_apply] using! 
    c.starMem (c.shift (hK.2 (fun X => -t X)) t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Good.sub (hK : Good w d K) (hL : Good w d L) :
    Good w d (K-L) := by
  simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using! hK.add (hL.smul (-1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Good.sandwich (hK : Good w d K) (hL : Good w d L) (c : Closed w d G)
    {f : Arr G} (hf : Lower w d f) (t : ∀ X, G X) :
    Good w d (fun X => comp (K X) (fun x y => f X x * L X (x+t X) y)) := by
  apply hK.prod _ c
  obtain ⟨B,hB⟩ := hL.1
  obtain ⟨C,hC⟩ := hf.1
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  refine ⟨⟨C*B,fun X x y => by
    rw [norm_mul]
    exact mul_le_mul (hC X x) (hB X _ _) (norm_nonneg _) hc⟩,fun r => ?_⟩
  simpa only [add_assoc,add_sub_cancel] using! 
    c.mul hf (c.shift (hL.2 (fun X => r X-t X)) t)
end
end

               
section
open Filter Finset Topology Function E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

section
variable {A : Type} [Fintype A] [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_gowers_conj (d : ℕ) (f : A → ℂ) :
    gowers d (fun x => conj (f x)) = conj (gowers d f) := by
  simp only [gowers, cube, cs_sign_conj, cs_conj_expect, map_prod]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_gowers_shift (d : ℕ) (f : A → ℂ) (t : A) :
    gowers d (fun x => f (x+t)) = gowers d f := by
  unfold gowers
  apply Fintype.expect_equiv (Equiv.addRight t)
  intro x
  simp only [cube, corner, Equiv.coe_addRight, add_right_comm x t]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_gowers_dual (d : ℕ) (f : A → ℂ) :
    gowers d f = 𝔼 x, f x * Dual d (fun S y => E396Rank.sign S.card (f y)) x := by
  unfold gowers
  apply expect_congr rfl
  intro x _
  rw [Dual, mul_expect]
  apply expect_congr rfl
  intro h _
  rw [cube, ← mul_prod_erase _ _ (mem_univ (∅ : Finset (Fin d)))]
  simp [corner, E396Rank.sign]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_dual_mul (d : ℕ) (g h : Finset (Fin d) → A → ℂ) (x : A) :
    Dual d g x * Dual d h x = 𝔼 t : Fin d → A,
      Dual d (fun S y => g S y * h S (y + ∑ i ∈ S, t i)) x := by
  simp only [Dual, prod_mul_distrib]
  rw [expect_comm, expect_mul]
  apply expect_congr rfl
  intro u _
  rw [mul_expect]
  symm
  apply Fintype.expect_equiv (Equiv.addLeft u)
  intro t
  simp only [Equiv.coe_addLeft, corner, Pi.add_apply, sum_add_distrib, add_assoc]
end

section
variable {w : E396Window} {d : ℕ} {G : ℕ → Type}
  [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] {f h : Arr G}

omit [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_bdd_mul (hf : Bdd f) (hh : Bdd h) : Bdd (G := G) (f*h) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hh
  refine ⟨C*D, fun X x => ?_⟩
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hC X x) (hD X x) (norm_nonneg _) ((norm_nonneg _).trans (hC X x))

omit [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_bdd_conj (hf : Bdd f) :
    Bdd (G := G) (fun X x => conj (f X x)) := by
  obtain ⟨C,hC⟩ := hf
  exact ⟨C, fun X x => by rw [Complex.norm_conj]; exact hC X x⟩

omit [∀ X, Fintype (G X)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_bdd_shift (hf : Bdd f) (t : ∀ X, G X) :
    Bdd (G := G) (fun X x => f X (x+t X)) := by
  obtain ⟨C,hC⟩ := hf
  exact ⟨C, fun X x => hC X _⟩

omit [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_bdd_sign (hf : Bdd f) (n : ℕ) :
    Bdd (G := G) (fun X x => E396Rank.sign n (f X x)) := by
  obtain ⟨C,hC⟩ := hf
  exact ⟨C, fun X x => by rw [cs_sign_norm]; exact hC X x⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_bdd_dual (g : Finset (Fin d) → Arr G) (hg : ∀ S, Bdd (g S)) :
    Bdd (G := G) (fun X => Dual d (fun S => g S X)) := by
  unfold Bdd at hg
  choose C hC using hg
  refine ⟨∏ S ∈ univ.erase ∅, C S, fun X x => ?_⟩
  unfold Dual
  refine (cs_norm_expect _).trans (expect_le univ_nonempty fun t _ => ?_)
  rw [norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun S _ => hC S X _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_conj_zero {u : ℕ → ℂ} (h : Tendsto u w.base (𝓝 0)) :
    Tendsto (fun X => conj (u X)) w.base (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at *
  simpa only [Complex.norm_conj] using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_conj_null
    (h : Tendsto (fun X => gowers d (f X)) w.base (𝓝 0)) :
    Tendsto (fun X => gowers d (fun x => conj (f X x))) w.base (𝓝 0) := by
  simpa only [cs_gowers_conj] using (cs_conj_zero h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.star (hf : Lower w d f) :
    Lower w d (G := G) (fun X x => conj (f X x)) := by
  refine ⟨cs_bdd_conj hf.1, ?_⟩
  intro g hg hg'
  have H := cs_conj_zero (hf.2 _ (cs_bdd_conj hg) (cs_conj_null hg'))
  simpa only [ip, cs_conj_expect, map_mul, starRingEnd_self_apply] using H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.shift (hf : Lower w d f) (t : ∀ X, G X) :
    Lower w d (G := G) (fun X x => f X (x+t X)) := by
  refine ⟨cs_bdd_shift hf.1 t, ?_⟩
  intro g hg hg'
  have H := hf.2 _ (cs_bdd_shift hg (-t)) (by simpa only [cs_gowers_shift] using hg')
  refine H.congr' (Eventually.of_forall fun X => ?_)
  unfold ip
  symm
  apply Fintype.expect_equiv (Equiv.addRight (t X))
  intro x
  simp only [Pi.neg_apply, Equiv.coe_addRight, add_neg_cancel_right]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_pair_null
    (hf : Bdd f) (hf' : Tendsto (fun X => gowers d (f X)) w.base (𝓝 0))
    (g : Finset (Fin d) → Arr G) (hg : ∀ S, Bdd (g S)) :
    Tendsto (fun X => 𝔼 x, f X x * Dual d (fun S => g S X) x) w.base (𝓝 0) := by
  let k (S : Finset (Fin d)) := if S = ∅ then f else g S
  have hb : ∀ S, Bdd (k S) := by
    intro S
    by_cases h : S = ∅
    · simpa only [k, h, ↓reduceIte] using hf
    · simpa only [k, h, ↓reduceIte] using hg S
  have H := mixed_zero (w:=w) ∅ k hb (by simpa only [k, ↓reduceIte] using hf')
  refine H.congr' (Eventually.of_forall fun X => ?_)
  unfold mixed
  apply expect_congr rfl
  intro x _
  rw [Dual, mul_expect]
  apply expect_congr rfl
  intro t _
  rw [← mul_prod_erase _ _ (mem_univ (∅ : Finset (Fin d)))]
  have he : k ∅ X (corner x t ∅) = f X x := by simp [k, corner]
  simp only [he]
  congr 1
  apply prod_congr rfl
  intro S hS
  simp only [k, (mem_erase.mp hS).1, ↓reduceIte]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.dual (g : Finset (Fin d) → Arr G) (hg : ∀ S, Bdd (g S)) :
    Lower w d (G := G) (fun X => Dual d (fun S => g S X)) := by
  refine ⟨cs_bdd_dual g hg, ?_⟩
  intro u hu hu'
  exact cs_pair_null (cs_bdd_conj hu) (cs_conj_null hu') g hg

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.one (w : E396Window) (d : ℕ) :
    Lower w d (G := G) (fun _ _ => 1) := by
  have H := Lower.dual (w:=w) (d:=d) (G:=G) (fun _ _ _ => 1)
    (fun _ => ⟨1, fun _ _ => by simp⟩)
  unfold Dual at H
  simpa only [prod_const_one, Fintype.expect_const] using H

end

section
variable {w : E396Window} {d : ℕ} {G : ℕ → Type}
  [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] {f h : Arr G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_null_of_dual (hf : Bdd f)
    (h : ∀ g : Finset (Fin d) → Arr G, (∀ S, Bdd (g S)) →
      Tendsto (fun X => 𝔼 x, f X x * Dual d (fun S => g S X) x) w.base (𝓝 0)) :
    Tendsto (fun X => gowers d (f X)) w.base (𝓝 0) := by
  simp_rw [cs_gowers_dual]
  exact h (fun S X x => E396Rank.sign S.card (f X x)) (fun S => cs_bdd_sign hf S.card)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_null_mul_dual
    (hf : Bdd f) (hf' : Tendsto (fun X => gowers d (f X)) w.base (𝓝 0))
    (g : Finset (Fin d) → Arr G) (hg : ∀ S, Bdd (g S)) :
    Tendsto (fun X => gowers d (fun x => f X x * Dual d (fun S => g S X) x)) w.base (𝓝 0) := by
  apply cs_null_of_dual (w:=w) (d:=d) (cs_bdd_mul hf (cs_bdd_dual g hg))
  intro k hk
  let z (X : ℕ) (t : Fin d → G X) (S : Finset (Fin d)) (x : G X) :=
    g S X x * k S X (x + ∑ i ∈ S, t i)
  have h : ∀ t : ∀ X, Fin d → G X, Tendsto (fun X =>
      𝔼 x, f X x * Dual d (z X (t X)) x) w.base (𝓝 0) := by
    intro t
    apply cs_pair_null hf hf' (fun S X => z X (t X) S)
    intro S
    exact cs_bdd_mul (hg S) (cs_bdd_shift (hk S) (fun X => ∑ i ∈ S, t X i))
  have H := seqMean (w:=w) (u:=fun X t => 𝔼 x, f X x * Dual d (z X t) x) h
  refine H.congr' (Eventually.of_forall fun X => ?_)
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  simp only [Pi.mul_apply, mul_assoc, cs_dual_mul, mul_expect, z]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.pair (hh : Lower w d h)
    (hf : Bdd f) (hf' : Tendsto (fun X => gowers d (f X)) w.base (𝓝 0)) :
    Tendsto (fun X => 𝔼 x, f X x * h X x) w.base (𝓝 0) := by
  simpa only [ip, starRingEnd_self_apply] using
    hh.2 _ (cs_bdd_conj hf) (cs_conj_null hf')

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.null_mul (hh : Lower w d h)
    (hf : Bdd f) (hf' : Tendsto (fun X => gowers d (f X)) w.base (𝓝 0)) :
    Tendsto (fun X => gowers d (fun x => f X x * h X x)) w.base (𝓝 0) := by
  apply cs_null_of_dual (w:=w) (d:=d) (cs_bdd_mul hf hh.1)
  intro k hk
  have H := hh.pair (cs_bdd_mul hf (cs_bdd_dual k hk)) (cs_null_mul_dual hf hf' k hk)
  simpa only [Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm] using H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.mul (hf : Lower w d f) (hh : Lower w d h) : Lower w d (f*h) := by
  refine ⟨cs_bdd_mul hf.1 hh.1, ?_⟩
  intro g hg hg'
  have H := hf.pair (cs_bdd_mul (cs_bdd_conj hg) hh.1)
    (hh.null_mul (cs_bdd_conj hg) (cs_conj_null hg'))
  simpa only [ip, Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm] using H

end
end
end

               
section
open Filter Finset Topology Function E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

section
variable {A : Type} [Fintype A] [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.paired (d : ℕ) (u v : A → ℂ) :=
  𝔼 t, gowers d (fun x => conj (u x) * v (x+t))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.face (d : ℕ) (u v : A → ℂ) (S : Finset (Fin (d+1))) (x : A) :=
  E396Rank.sign S.card (if 0 ∈ S then u x else v x)

omit [Fintype A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_face_prod (d : ℕ) (u v : A → ℂ) (x t : A) (h : Fin d → A) :
    (∏ S, face d u v S (corner x (Fin.cons t h) S)) =
      cube d (fun y => v y * conj (u (y+t))) x h := by
  have he : (univ : Finset (Fin (d+1))) = insert 0 (univ.image Fin.succ) := by
    ext i
    cases i using Fin.cases <;> simp
  have hn : ∀ T : Finset (Fin d), (0 : Fin (d+1)) ∉ T.image Fin.succ := by simp
  have hi : Injective (@Fin.succ d) := Fin.succ_injective d
  rw [← powerset_univ (α := Fin (d+1)), he, prod_powerset_insert (hn univ),
    powerset_image, prod_image (Finset.image_injective hi).injOn,
    prod_image (Finset.image_injective hi).injOn, powerset_univ, ← prod_mul_distrib]
  unfold cube
  apply prod_congr rfl
  intro T _
  simp only [face, corner, hn T, mem_insert_self, ↓reduceIte, card_insert_of_notMem (hn T),
    card_image_of_injective _ hi, sum_insert (hn T), sum_image hi.injOn, Fin.cons_zero,
    Fin.cons_succ, cs_sign_mul, cs_sign_succ, cs_sign_conj, add_assoc, add_comm t]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_paired_mixed (d : ℕ) (u v : A → ℂ) :
    paired d u v = mixed (d+1) (face d u v) := by
  have h : ∀ x, (𝔼 y, ∏ S, face d u v S (corner x y S)) =
      𝔼 t, 𝔼 h, cube d (fun z => v z * conj (u (z+t))) x h := by
    intro x
    have H := Fintype.expect_equiv (Fin.consEquiv (n := d) (fun _ => A))
      (fun p => cube d (fun z => v z * conj (u (z+p.1))) x p.2)
      (fun y => ∏ S, face d u v S (corner x y S)) (fun p => (cs_face_prod d u v x p.1 p.2).symm)
    rw [← Finset.univ_product_univ, Finset.expect_product] at H
    exact H.symm
  unfold paired mixed
  simp only [h]
  rw [expect_comm univ univ (fun x t => 𝔼 h, cube d (fun z => v z * conj (u (z+t))) x h)]
  apply Fintype.expect_equiv (Equiv.neg A)
  intro t
  unfold gowers
  apply Fintype.expect_equiv (Equiv.addRight t)
  intro x
  apply expect_congr rfl
  intro z _
  unfold cube
  apply prod_congr rfl
  intro S _
  simp only [Equiv.coe_addRight, show Equiv.neg A t = -t from rfl, corner, add_right_comm x t, add_neg_cancel_right,
    mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.gowers_succ (d : ℕ) (f : A → ℂ) :
    gowers (d+1) f = 𝔼 t, gowers d (fun x => conj (f x) * f (x+t)) := by
  change _ = paired d f f
  rw [cs_paired_mixed]
  simp only [gowers, mixed, face, cube, ite_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_paired_succ (d : ℕ) (u v : A → ℂ) :
    paired (d+1) u v = 𝔼 s, paired d (fun x => conj (u x)*u (x+s))
        (fun x => conj (v x)*v (x+s)) := by
  unfold paired
  simp only [gowers_succ]
  rw [expect_comm]
  apply expect_congr rfl
  intro s _
  apply expect_congr rfl
  intro t _
  congr 1
  funext x
  rw [map_mul, map_mul, add_right_comm x s t]
  ring

end

section
variable {w : E396Window} {d : ℕ} {G : ℕ → Type}
  [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] {u v : Arr G}

omit [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_bdd_sub (hu : Bdd u) (hv : Bdd v) : Bdd (G:=G) (u-v) := by
  obtain ⟨C,hC⟩ := hu
  obtain ⟨D,hD⟩ := hv
  refine ⟨C+D, fun X x => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hC X x) (hD X x))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_mixed_sub {A : Type} [Fintype A] [AddCommGroup A]
    (R : Finset (Fin d)) (g h k : Finset (Fin d) → A → ℂ) (hr : k R = g R - h R)
    (he : ∀ S, S ≠ R → g S = h S ∧ k S = h S) :
    mixed d g - mixed d h = mixed d k := by
  unfold mixed
  rw [← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  rw [← expect_sub_distrib]
  apply expect_congr rfl
  intro t _
  have eq (a : Finset (Fin d) → A → ℂ) (ha : ∀ S, S ≠ R → a S = h S) :
      (∏ S, a S (corner x t S)) =
       a R (corner x t R) * ∏ S ∈ univ.erase R, h S (corner x t S) := by
    rw [← mul_prod_erase _ _ (mem_univ R)]
    congr 1
    exact prod_congr rfl (fun S hS => by rw [ha S (mem_erase.mp hS).1])
  rw [eq g (fun S hS => (he S hS).1), eq h (fun _ _ => rfl), eq k (fun S hS => (he S hS).2),
    hr, Pi.sub_apply, sub_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.mixed_sub_zero (g h : Finset (Fin d) → Arr G)
    (hg : ∀ S, Bdd (g S)) (hh : ∀ S, Bdd (h S))
    (hsub : ∀ S, g S = h S ∨
      Tendsto (fun X => gowers d (fun x => g S X x - h S X x)) w.base (𝓝 0)) :
    Tendsto (fun X => mixed d (fun S => g S X) - mixed d (fun S => h S X)) w.base (𝓝 0) := by
  let F (D : Finset (Finset (Fin d))) (S : Finset (Fin d)) := if S ∈ D then g S else h S
  let M (D : Finset (Finset (Fin d))) (X : ℕ) := mixed d (fun S => F D S X)
  have H : ∀ D, Tendsto (fun X => M D X - M ∅ X) w.base (𝓝 0) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp only [sub_self]; exact tendsto_const_nhds
    | @insert R D hR ih =>
      have he : ∀ S, S ≠ R → F (insert R D) S = F D S := by
        intro S h
        simp [F, h]
      rcases hsub R with e | e
      · have he' : F (insert R D) = F D := by
          funext S
          by_cases h : S = R
          · subst S; simp [F, hR, e]
          · exact he S h
        simpa only [M, he'] using ih
      let k (S : Finset (Fin d)) := if S = R then g R - h R else F D S
      have hk : ∀ S, Bdd (k S) := by
        intro S
        dsimp only [k, F]
        split
        · exact cs_bdd_sub (hg R) (hh R)
        split
        · exact hg S
        · exact hh S
      have Hk := mixed_zero (w:=w) R k hk (by simpa only [k, ↓reduceIte, Pi.sub_apply] using! e)
      have hd : ∀ X, M (insert R D) X - M D X = mixed d (fun S => k S X) := by
        intro X
        apply cs_mixed_sub R
        · simp only [k,F,mem_insert_self,hR,↓reduceIte,Pi.sub_apply]
        · intro S hS
          simp only [he S hS, k,hS,↓reduceIte,and_self]
      have hsum := Hk.add ih
      rw [zero_add] at hsum
      exact hsum.congr' (Eventually.of_forall fun X => by rw [← hd]; abel)
  simpa only [M, F, mem_univ, notMem_empty, ↓reduceIte] using H univ

end

section
variable {w : E396Window} {d : ℕ} {G : ℕ → Type}
  [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] {u v : Arr G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cs_paired_sub (hu : Bdd u) (hv : Bdd v)
    (hs : Tendsto (fun X => gowers (d+1) (fun x => u X x - v X x)) w.base (𝓝 0)) :
    Tendsto (fun X => paired d (u X) (u X) - paired d (u X) (v X)) w.base (𝓝 0) := by
  simp only [cs_paired_mixed]
  apply mixed_sub_zero (fun S X => face d (u X) (u X) S)
    (fun S X => face d (u X) (v X) S)
  · intro S
    unfold face
    simp only [ite_self]
    exact cs_bdd_sign hu _
  · intro S
    unfold face
    by_cases h : 0 ∈ S
    · simp only [h, ↓reduceIte]
      exact cs_bdd_sign hu _
    · simp only [h, ↓reduceIte]
      exact cs_bdd_sign hv _
  · intro S
    unfold face
    by_cases h : 0 ∈ S
    · left; simp only [h,↓reduceIte]
    right
    by_cases he : Even S.card
    · simpa only [E396Rank.sign, h,he,↓reduceIte] using hs
    · have h' := cs_conj_null (G:=G) (f:=fun X x => u X x - v X x) hs
      simpa only [E396Rank.sign, map_sub, h, he, ↓reduceIte] using h'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.gowers_cross (hd : 1 ≤ d) (hu : Bdd u) (hv : Bdd v)
    (hc : ∀ t : ∀ X, G X,
      Tendsto (fun X => gowers d (fun x => conj (u X x) * v X (x+t X))) w.base (𝓝 0))
    (hΔ : ∀ t : ∀ X, G X, Tendsto (fun X => gowers d
      (fun x => conj (u X x) * u X (x+t X) - conj (v X x) * v X (x+t X))) w.base (𝓝 0)) :
    Tendsto (fun X => gowers (d+1) (u X)) w.base (𝓝 0) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 from by omega)
  have H := seqMean (w:=w) (u:= fun X t => gowers (e+1)
    (fun x => conj (u X x) * v X (x+t))) hc
  change Tendsto (fun X => paired (e+1) (u X) (v X)) _ _ at H
  let D (f : Arr G) (X : ℕ) (s x : G X) := conj (f X x) * f X (x+s)
  let a (X : ℕ) (s : G X) := paired e (D u X s) (D u X s) - paired e (D u X s) (D v X s)
  have Ha : ∀ s : ∀ X, G X, Tendsto (fun X => a X (s X)) w.base (𝓝 0) := by
    intro s
    exact cs_paired_sub (d:=e) (cs_bdd_mul (cs_bdd_conj hu) (cs_bdd_shift hu s))
      (cs_bdd_mul (cs_bdd_conj hv) (cs_bdd_shift hv s)) (hΔ s)
  have Hsub : Tendsto (fun X => paired (e+1) (u X) (u X) - paired (e+1) (u X) (v X))
      w.base (𝓝 0) := by
    simp only [cs_paired_succ, ← expect_sub_distrib]
    exact seqMean (w:=w) (u:=a) Ha
  have Hsum := Hsub.add H
  simp only [sub_add_cancel, add_zero] at Hsum
  simp only [gowers_succ (e+1)]
  exact Hsum
end
end
end

                 
section
open Filter Finset Topology E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

section
variable {A : Type} [Fintype A] [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.nz_gowers_zero (f : A → ℂ) : gowers 0 f = 𝔼 x, f x := by
  have he : (univ : Finset (Finset (Fin 0))) = {∅} := by
    ext s
    simp only [mem_univ, mem_singleton, Subsingleton.elim s ∅]
  simp only [gowers, cube, he, prod_singleton, card_empty, corner, sum_empty, add_zero,
    E396Rank.sign, show Even 0 from ⟨0, rfl⟩, ↓reduceIte, expect_const univ_nonempty]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.nz_gowers_one (f : A → ℂ) : gowers 1 f = (‖𝔼 x, f x‖ : ℂ) ^ 2 := by
  have hh (x : A) : (𝔼 t, f (x+t)) = 𝔼 t, f t :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun t => rfl)
  rw [gowers_succ 0]
  simp_rw [nz_gowers_zero]
  rw [expect_comm]
  simp only [← mul_expect, hh, ← expect_mul, ← cs_conj_expect]
  rw [mul_comm, Complex.mul_conj']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.nz_gowers_norm {d : ℕ} (hd : 1 ≤ d) (f : A → ℂ) :
    gowers d f = (‖gowers d f‖ : ℂ) := by
  induction d, hd using Nat.le_induction generalizing f with
  | base =>
    rw [nz_gowers_one]
    simp
  | succ d _ ih =>
    rw [gowers_succ]
    have he : (𝔼 t, gowers d (fun x => conj (f x) * f (x+t))) =
        ((𝔼 t, ‖gowers d (fun x => conj (f x) * f (x+t))‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_expect]
      exact expect_congr rfl fun _ _ => ih _
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (expect_nonneg fun _ _ => norm_nonneg _)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.nz_face_mean {d : ℕ} (hd : 1 ≤ d) (f : A → ℂ) :
    (𝔼 t, ‖gowers d (fun x => conj (f x) * f (x+t))‖) = ‖gowers (d+1) f‖ := by
  rw [gowers_succ]
  have he : (𝔼 t, gowers d (fun x => conj (f x) * f (x+t))) =
      ((𝔼 t, ‖gowers d (fun x => conj (f x) * f (x+t))‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    exact expect_congr rfl fun _ _ => nz_gowers_norm hd _
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (expect_nonneg fun _ _ => norm_nonneg _)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.nz_pair_mean (P : A → A → ℂ) (u : A → ℂ) :
    (𝔼 t, ip (fun x => conj (conj (u x) * u (x+t))) (fun x => P x (x+t))) =
      ip u (action P u) := by
  unfold ip
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  rw [action, mul_expect]
  apply Fintype.expect_equiv (Equiv.addLeft x)
  intro t
  rw [starRingEnd_self_apply]
  simp only [Equiv.coe_addLeft]
  ring

omit [AddCommGroup A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.nz_markov [Nonempty A] (a b : A → ℝ) {C : ℝ}
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, b t ≤ C) (h : 1 ≤ 𝔼 t, b t) :
    ∃ t, 1 / 2 ≤ b t ∧ a t ≤ 2 * C * (𝔼 s, a s) := by
  let M := 𝔼 t, a t
  have hm : 0 ≤ M := expect_nonneg fun t _ => ha t
  rcases hm.eq_or_lt with he | hp
  · obtain ⟨t, ht, ht'⟩ := exists_le_of_le_expect univ_nonempty h
    have hz : a t = 0 := (Finset.expect_eq_zero_iff_of_nonneg
      (s := univ) (f := a) (fun t _ => ha t)).mp he.symm t ht
    refine ⟨t, by linarith, ?_⟩
    change a t ≤ 2 * C * M
    rw [hz, ← he, mul_zero]
  have hmean : M ≤ 𝔼 t, (2 * M * b t - a t) := by
    rw [expect_sub_distrib, ← mul_expect]
    change M ≤ 2 * M * (𝔼 t, b t) - M
    nlinarith
  obtain ⟨t, _, ht⟩ := exists_le_of_le_expect univ_nonempty hmean
  refine ⟨t, ?_, ?_⟩
  · nlinarith [ha t]
  · change a t ≤ 2 * C * M
    nlinarith [hb t]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.nz_select {d : ℕ} (hd : 1 ≤ d) {P : A → A → ℂ} {u : A → ℂ}
    {C B : ℝ} (hu : ∀ x, ‖u x‖ ≤ C) (hb : ∀ x y, ‖P x y‖ ≤ B)
    (h : action P u = u ∧ ip u u = 1) :
    ∃ t, 1 / 2 ≤ ‖ip (fun x => conj (conj (u x) * u (x+t))) (fun x => P x (x+t))‖ ∧
      ‖gowers d (fun x => conj (u x) * u (x+t))‖ ≤
        2 * (C * C * B) * ‖gowers (d+1) u‖ := by
  rw [← nz_face_mean hd]
  refine nz_markov _ _ (fun _ => norm_nonneg _) ?_ ?_
  · intro t
    unfold ip
    refine (cs_norm_expect _).trans (expect_le univ_nonempty fun x _ => ?_)
    simp only [norm_mul, Complex.norm_conj]
    have hc : 0 ≤ C := (norm_nonneg _).trans (hu x)
    exact mul_le_mul (mul_le_mul (hu x) (hu _) (norm_nonneg _) hc)
      (hb x _) (norm_nonneg _) (mul_nonneg hc hc)
  · refine le_trans ?_ (cs_norm_expect _)
    rw [nz_pair_mean, h.1, h.2, norm_one]

end

variable {G : ℕ → Type} [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]
  {w : E396Window} {d : ℕ} {u : Arr G} {P : Ker G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.positive_of_good (hd : 1 ≤ d) (hu : Bdd u) (hp : Good w d P)
    (h : ∀ᶠ X in w.base, action (P X) (u X) = u X ∧ ip (u X) (u X) = 1) :
    ¬ Tendsto (fun X => gowers (d+1) (u X)) w.base (𝓝 0) := by
  intro hz
  obtain ⟨C,hC⟩ := hu
  obtain ⟨B,hB⟩ := hp.1
  choose! t ht using (fun X hX => nz_select hd (hC X) (hB X) hX)
  have hc := (hz.norm.const_mul (2 * (C * C * B)))
  rw [norm_zero, mul_zero] at hc
  let f : Arr G := fun X x => conj (u X x) * u X (x+t X)
  have hg : Tendsto (fun X => gowers d (f X)) w.base (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc)
    exact h.mono fun X hX => (ht X hX).2
  have hf : Bdd f := cs_bdd_mul (cs_bdd_conj ⟨C,hC⟩) (cs_bdd_shift ⟨C,hC⟩ t)
  have hl := (hp.2 t).2 _ (cs_bdd_conj hf) (cs_conj_null hg)
  have hs := hl.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 / 2 by norm_num))
  obtain ⟨X,hX,hX'⟩ := (h.and hs).exists
  exact not_lt_of_ge (ht X hX).1 hX'
end
end
