import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Blocks

namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W U : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    {A B C : Finset I} {i : I}
    {D : I → Module.End K V} {E : I → Module.End K W} {F : I → Module.End K U}
    {p : V →ₗ[K] W} {e : Order I} {m n d : ℕ}

def ClearOn (e : Order I) (A : Finset I) (D : I → Module.End K V) (m : ℕ)
    (P : V → Prop) : Prop :=
  ∀ d < m, ∀ x : Sheet I V, Closed e A D d x →
    (∀ s ⊆ A, s.card = d → P (x s)) → Boundary e A D d x

structure ReducesBy (A : Finset I) (D : I → Module.End K V) (B : Finset I)
    (E : I → Module.End K W) (m : ℕ) (p : V →ₗ[K] W) : Prop extends Reduces A D B E m where
  along : ∀ {e : Order I} {d : ℕ} {P : W → Prop}, Flat e A D →
    (∀ z : K, ∀ x, P x → P (z • x)) → ClearOn e B E d P →
    ClearOn e A D (d+m) (fun x => P (p x))

lemma Step.reducesBy (h : Step A i D E p) : ReducesBy A D (A.erase i) E 1 p where
  toReduces := h.reduces
  along := by
    intro e d P hf hP hc n hn x hx hp
    cases n with
    | zero => exact h.exact_zero e x hx
    | succ n =>
      refine h.reflect hf hx (hc n (Nat.lt_of_succ_lt_succ hn) _ (h.closed hx) ?_)
      intro s hs he
      apply hP
      apply hp _ (insert_subset h.mem (hs.trans (erase_subset ..)))
      rw [card_insert_of_notMem (show i ∉ s from fun hi => notMem_erase _ _ (hs hi)),he]

lemma ReducesBy.trans {q : W →ₗ[K] U} (h : ReducesBy A D B E m p)
    (k : ReducesBy B E C F n q) : ReducesBy A D C F (m+n) (q.comp p) where
  toReduces := h.toReduces.trans k.toReduces
  along := by
    intro e d P hf hP hc
    rw [add_comm m n,← add_assoc]
    exact h.along hf (fun z x hx => by rw [map_smul]; exact hP z _ hx)
      (k.along (h.flat hf) hP hc)

lemma ReducesBy.congr {q : V →ₗ[K] W} (h : ReducesBy A D B E m p)
    (he : ∀ x, p x = q x) : ReducesBy A D B E m q := (LinearMap.ext he : p = q) ▸ h

lemma ReducesBy.refl (A : Finset I) (D : I → Module.End K V) :
    ReducesBy A D A D 0 LinearMap.id where
  toReduces := Reduces.refl _ _
  along := fun _ _ => id

variable {j : I}
lemma Pair.stepsBy (h : Pair A i j D E p) (hf : Flat e A D) :
    ∃ (F : I → Module.End K (V ⧸ LinearMap.range (D i)))
      (q : (V ⧸ LinearMap.range (D i)) →ₗ[K] W),
      Step A i D F (LinearMap.range (D i)).mkQ ∧ Step (A.erase i) j F E q ∧ ∀ x, q ((LinearMap.range (D i)).mkQ x) = p x := by
  let S := LinearMap.range (D i)
  have hk (k : I) (hk : k ∈ A.erase i) : S ≤ S.comap (D k) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨D k x,hf.commute h.first (mem_of_mem_erase hk) x⟩
  let F (k : I) : Module.End K (V ⧸ S) :=
    if hm : k ∈ A.erase i then S.mapQ S (D k) (hk k hm) else 0
  have hF : Step A i D F S.mkQ := by
    refine ⟨h.first,h.inj,Submodule.mkQ_surjective _,?_,?_⟩
    · intro x
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
      rfl
    · intro k hm x
      dsimp only [F]
      rw [dite_eq_left hm]
      rfl
  have hp : S ≤ LinearMap.ker p := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr ((h.exact _).mpr ⟨x,0,by rw [map_zero,add_zero]⟩)
  let q := S.liftQ p hp
  have hq (x : V) : q (S.mkQ x) = p x := rfl
  refine ⟨F,q,hF,⟨h.second,?_,?_,?_,?_⟩,hq⟩
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨y,rfl⟩ := S.mkQ_surjective x
    rw [← hF.commute _ h.second,hF.exact] at hx
    obtain ⟨z,hz⟩ := hx
    exact (hF.exact _).mpr (h.regular (-z) y (by rw [map_neg,hz,neg_add_cancel]))
  · intro x
    obtain ⟨y,rfl⟩ := h.surj x
    exact ⟨S.mkQ y,rfl⟩
  · intro x
    obtain ⟨y,rfl⟩ := S.mkQ_surjective x
    rw [hq,h.exact]
    constructor
    · rintro ⟨u,v,rfl⟩
      exact ⟨S.mkQ v,by rw [← hF.commute _ h.second,map_add,
        (hF.exact _).mpr ⟨u,rfl⟩,zero_add]⟩
    · rintro ⟨v,hv⟩
      obtain ⟨w,rfl⟩ := S.mkQ_surjective v
      rw [← hF.commute _ h.second] at hv
      have hz : S.mkQ (y - D j w) = 0 := by rw [map_sub,hv,sub_self]
      obtain ⟨u,hu⟩ := (hF.exact _).mp hz
      exact ⟨u,w,by rw [hu,sub_add_cancel]⟩
  · intro k hk x
    obtain ⟨y,rfl⟩ := S.mkQ_surjective x
    rw [← hF.commute _ (mem_of_mem_erase hk),hq,hq,h.commute _ hk]


lemma Pair.reducesBy (h : Pair A i j D E p) :
    ReducesBy A D ((A.erase i).erase j) E 2 p where
  toReduces := h.reduces
  along := by
    intro e d P hf hP hc
    obtain ⟨_,q,h1,h2,hq⟩ := h.stepsBy hf
    exact ((h1.reducesBy.trans h2.reducesBy).congr (q := p) hq).along hf hP hc

end
end FullMoment.Forms.Koszul

namespace FullMoment.Forms.Koszul
open FullMoment.Affine Dwork Finset
open scoped Classical
noncomputable section
variable {I L : Type} [Fintype I] {V : Type} [AddCommGroup V] [Module K V]
    {A : Finset I} {y v w : I} {D : I → Module.End K V} {e : Order I}
    {d : L → ℕ} {P : BiPoly} {π : K} {c : ℕ} {D₀ : Polynomial K}

theorem chain_reducesBy (hf : Flat e A D) (hy : y ∈ A) (hv : v ∈ A.erase y)
    (hw : w ∈ (A.erase y).erase v)
    (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D₀) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (M : ℕ) (q : V ≃ₗ[K] oc (srcDeg (AuxDeg (lineDeg d)) c))
    (hY : ∀ x, (q (D y x)).val = sourceY π P (q x).val)
    (hV : ∀ x, (q (D v x)).val = preV π D₀ (q x).val)
    (hW : ∀ x, (q (D w x)).val = preChainW π D₀ M (q x).val) :
    ∃ E : I → Module.End K (oc (tagDeg (outDeg d P.natDegree) D₀)),
      ∃ p : V →ₗ[K] oc (tagDeg (outDeg d P.natDegree) D₀),
      ReducesBy A D (((A.erase y).erase v).erase w) E 3 p ∧
        (∀ x, (p x).val = chainProj π P D₀ M (q x).val) ∧
        ∀ i ∈ ((A.erase y).erase v).erase w, ∀ x,
          (E i ⟨chainProj π P D₀ M (q x).val,OC.chainProj hc he hp hP hπ hd (q x).property M⟩).val =
            chainProj π P D₀ M (q (D i x)).val := by
  obtain ⟨F,hF⟩ := first_step hf hy hc he hp hP hπ q hY
  let s := shuffleMap d P.natDegree
  have hV' : ∀ x, (s (F v x)).val = sourceV π D₀ (s x).val := by
    intro x
    obtain ⟨z,rfl⟩ := hF.surj x
    rw [← hF.commute _ hv]
    change firstProj π P (q (D v z)).val ∘ shuffleH =
      sourceV π D₀ (firstProj π P (q z).val ∘ shuffleH)
    rw [hV,firstProj_V hc he hp hP hπ (q z).property]
    rfl
  have hW' : ∀ x, (s (F w x)).val = chainW π D₀ M (s x).val := by
    intro x
    obtain ⟨z,rfl⟩ := hF.surj x
    rw [← hF.commute _ (mem_of_mem_erase hw)]
    change firstProj π P (q (D w z)).val ∘ shuffleH =
      chainW π D₀ M (firstProj π P (q z).val ∘ shuffleH)
    rw [hW,firstProj_preChainW hc he hp hP hπ (q z).property]
  obtain ⟨E,hE⟩ := chain_pair (hF.flat hf) hv hw hd hπ M s hV' hW'
  refine ⟨E,_,hF.reducesBy.trans hE.reducesBy,fun _ => rfl,fun i hi x => ?_⟩
  let p := (firstMap (lineDeg d) hc he hp hP hπ).comp q.toLinearMap
  have h := hE.commute i hi (p x)
  rw [← hF.commute i (mem_of_mem_erase (mem_of_mem_erase hi))] at h
  exact congrArg Subtype.val h.symm

end
end FullMoment.Forms.Koszul
