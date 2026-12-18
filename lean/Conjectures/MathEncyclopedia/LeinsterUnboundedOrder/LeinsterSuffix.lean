import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterCoordinateIndices
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAffineFlat

namespace SelectionLeinster

open BigOperators Polynomial LeinsterLattice

abbrev Blocks (k b : ℕ) := Fin k × Fin b → ZMod 2

def suffixSpace (k b : ℕ) (j : Fin (k*b+1)) : Submodule (ZMod 2) (Blocks k b)  := {
  carrier := {v | ∀ c : Fin k × Fin b, (c.1:ℕ)*b+(c.2:ℕ) < k*b-(j:ℕ) → v c=0}
  zero_mem' := by simp, add_mem' := by
    intro x y hx hy c hc
    change x c+y c=0
    rw [hx c hc,hy c hc,zero_add]
  smul_mem' := by
    intro a x hx c hc
    change a*x c=0
    rw [hx c hc,mul_zero]

  }

private def suffixFinEmbedding {k b : ℕ} (j : Fin (k*b+1)) :
    Fin (j:ℕ) ↪ Fin (k*b) where
  toFun i := ⟨k*b-(j:ℕ)+(i:ℕ), by have := i.isLt; have := j.isLt; omega⟩
  inj' := by
    intro x y h
    apply Fin.ext
    have h' := congrArg Fin.val h
    change k*b-(j:ℕ)+(x:ℕ)=k*b-(j:ℕ)+(y:ℕ) at h'
    omega

noncomputable def suffixEmbedding {k b : ℕ} (j : Fin (k*b+1)) :
    Fin (j:ℕ) ↪ (Fin k × Fin b) :=
  (suffixFinEmbedding j).trans finProdFinEquiv.symm.toEmbedding

theorem finProdFinEquiv_val' {k b : ℕ} (c : Fin k × Fin b) :
    ((finProdFinEquiv c):ℕ) = (c.1:ℕ)*b+(c.2:ℕ) := by
  change (c.2:ℕ)+b*(c.1:ℕ)=_
  ring

theorem suffixEmbedding_val {k b : ℕ} (j : Fin (k*b+1)) (i : Fin (j:ℕ)) :
    (((suffixEmbedding j i).1:ℕ)*b+((suffixEmbedding j i).2:ℕ)) =
      k*b-(j:ℕ)+(i:ℕ) := by
  rw [← finProdFinEquiv_val']
  change (finProdFinEquiv (finProdFinEquiv.symm (suffixFinEmbedding j i))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem suffixEmbedding_range {k b : ℕ} (j : Fin (k*b+1)) (c : Fin k × Fin b) :
    c ∈ Set.range (suffixEmbedding j) ↔ k*b-(j:ℕ) ≤ (c.1:ℕ)*b+(c.2:ℕ) := by
  constructor
  · rintro ⟨i,rfl⟩
    rw [suffixEmbedding_val]
    omega
  · intro hc
    let l := finProdFinEquiv c
    have hl : (l:ℕ) = (c.1:ℕ)*b+(c.2:ℕ) := finProdFinEquiv_val' c
    refine ⟨⟨(l:ℕ)-(k*b-(j:ℕ)), by have := l.isLt; omega⟩,?_⟩
    apply finProdFinEquiv.injective
    apply Fin.ext
    change (↑(finProdFinEquiv (suffixEmbedding j _)) : ℕ) = _
    rw [finProdFinEquiv_val',suffixEmbedding_val]
    dsimp only
    omega

noncomputable def suffixEquiv {k b : ℕ} (j : Fin (k*b+1)) :
    BinarySpace j ≃ₗ[ZMod 2] suffixSpace k b j := by
  classical
  let e := suffixEmbedding j
  let E : (Fin k × Fin b) → Option (Fin (j:ℕ)) :=
    fun c => if h : c ∈ Set.range e then some (Classical.choose h) else none
  have he : ∀ i, E (e i)=some i := by
    intro i
    have hi : e i ∈ Set.range e := ⟨i,rfl⟩
    simp only [E,dif_pos hi,Option.some.injEq]
    exact e.injective (Classical.choose_spec hi)
  let extend (f : BinarySpace j) (c : Fin k × Fin b) : ZMod 2 :=
    (E c).elim 0 f
  refine
    { toFun := fun f => ⟨extend f, ?_⟩
      invFun := fun f i => f.1 (e i)
      left_inv := fun f => funext fun i => by change extend f (e i)=f i; simp [extend,he]
      right_inv := ?_
      map_add' := fun f g => Subtype.ext (funext fun c => by
        change extend (f+g) c=extend f c+extend g c
        unfold extend
        cases E c <;> simp)
      map_smul' := fun a f => Subtype.ext (funext fun c => by
        change extend (a • f) c=a*extend f c
        unfold extend
        cases E c <;> simp [Pi.smul_apply,smul_eq_mul]) }
  · intro c hc
    have hnot : c ∉ Set.range e := fun hn => (Nat.not_le_of_lt hc) ((suffixEmbedding_range j c).1 hn)
    simp only [extend,E,dite_eq_right hnot,Option.elim_none]
  · intro f
    apply Subtype.ext
    funext c
    by_cases hc : c ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hc
      simp [extend,he]
    · have hlt := Nat.lt_of_not_ge (fun h => hc ((suffixEmbedding_range j c).2 h))
      change extend _ c = f.1 c
      rw [show f.1 c=0 from f.2 c hlt]
      simp only [extend,E,dite_eq_right hc,Option.elim_none]
def BlockVanishes {k b : ℕ} (j : Fin (k*b+1))
    (L : NonemptyAffineSubspaces (V := Blocks k b)) (a : Fin k) : Prop :=
  ∀ c : Fin b, (a:ℕ)*b+(c:ℕ) < k*b-(j:ℕ) → ∀ f ∈ L.1, f (a,c)=0

theorem all_blocks_vanish {k b : ℕ} (j : Fin (k*b+1))
    (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    (∀ a, BlockVanishes j L a) ↔ (∀ v ∈ L.1, v ∈ suffixSpace k b j) := by
  constructor
  · rintro h v hv ⟨a,c⟩ hc
    exact h a c hc v hv
  · intro h a c hc v hv
    exact h v hv (a,c) hc

open scoped Classical in
theorem affine_suffix_polynomial {k b : ℕ} (j : Fin (k*b+1)) :
    (∑ L : NonemptyAffineSubspaces (V := Blocks k b),
      if ∀ a, BlockVanishes j L a then
        (X^(Module.finrank (ZMod 2) L.1.direction+1) : Polynomial ℚ) else 0) =
    affinePolynomial j := by
  simp_rw [all_blocks_vanish]
  let W := suffixSpace k b j
  let f := fun L : NonemptyAffineSubspaces (V := Blocks k b) =>
    (X^(Module.finrank (ZMod 2) L.1.direction+1) : Polynomial ℚ)
  let P := fun L : NonemptyAffineSubspaces (V := Blocks k b) => ∀ v ∈ L.1, v ∈ W
  change (∑ L, if P L then f L else 0) = _
  have hs := Fintype.sum_subtype_add_sum_subtype P (fun L => if P L then f L else 0)
  have hb : (∑ L : {L // ¬ P L}, if P L.1 then f L.1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro L _
    simp only [ite_eq_right L.2]
  rw [hb,add_zero] at hs
  rw [← hs]
  have h : (∑ L : NonemptyAffineWithin W, if P L.1 then f L.1 else 0) =
      ∑ L : NonemptyAffineWithin W, f L.1 := by
    apply Finset.sum_congr rfl
    intro L _
    exact ite_eq_left L.2
  rw [h]
  exact affine_within_polynomial W j (suffixEquiv j)

end SelectionLeinster
