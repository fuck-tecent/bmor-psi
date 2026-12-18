import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Reflect
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.RowSpeed

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Affine Koszul Filter Slots
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d a : I → ℕ}
  {G : BiPoly} {D : Polynomial K} {c M n l B : ℕ} {q : ℝ}
open HVar

def initCoord (m e : ℕ) (D : Polynomial K) : Cell (Rows e D 0) m ≃ Full m where
  toFun x := x.2
  invFun x := ((),x)
  left_inv _ := rfl
  right_inv _ := rfl

def initLayer (m e : ℕ) (D : Polynomial K) :
    Layer (OCV (Option (ChainBlock m))) (rowDegree e D 0) m :=
  reframe (initCoord m e D) (show 0 < 1 by decide) (show 0 < 1 by decide)
    (by intro i; simp only [IndexWt,pairWt,rowDegree,zero_add,one_mul]; exact le_rfl)
    (by intro i; simp only [IndexWt,pairWt,rowDegree,zero_add,one_mul]; exact le_rfl)

def finishCoord (I : Type) : (I × ℕ) ≃ Cell I 0 where
  toFun z := (z.1,residual (0,z.2))
  invFun x := (x.1,(residual.symm x.2).2)
  left_inv z := by simp
  right_inv z := by
    obtain ⟨i,x⟩ := z
    obtain ⟨⟨u,k⟩,rfl⟩ := (residual (L := ChainBlock 0)).surjective x
    have : u = 0 := by funext j; exact Fin.elim0 j.1
    simp [this]

lemma finish_total (d : I → ℕ) (z : I × ℕ) :
    IndexWt d 0 (finishCoord I z) = lineDeg d z := by
  simp only [IndexWt,finishCoord,Equiv.coe_fn_mk,pairWt,lineDeg,residual,total_line]
  simp [total]

def finishLayer (m e : ℕ) (D : Polynomial K) :
    State (rowDegree e D m) 0 ≃ₗ[K] PosRows e D m :=
  reframe (finishCoord _) (show 0 < 1 by decide) (show 0 < 1 by decide)
    (fun z => by rw [finish_total,one_mul]) (fun z => by rw [finish_total,one_mul])

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {A : Finset I}
    {D : I → Module.End K V} {E : I → Module.End K W}

lemma ReducesBy.equiv (p : V ≃ₗ[K] W) (hp : ∀ j ∈ A, ∀ x, E j (p x) = p (D j x)) :
    ReducesBy A D A E 0 p.toLinearMap := by
  have hδ (e : Order I) (x : Sheet I V) {s : Finset I} (hs : s ⊆ A) :
      delta e E (p ∘ x) s = p (delta e D x s) := by
    rw [delta_apply,delta_apply,map_sum]
    exact sum_congr rfl fun j hj => by rw [Function.comp_apply,hp j (hs hj),map_smul]
  have hcy {e : Order I} {d : ℕ} {x : Sheet I V} (hx : Closed e A D d x) :
      Closed e A E d (p ∘ x) := fun s hs hd => by rw [hδ e _ hs,hx s hs hd,map_zero]
  have hb {e : Order I} {d : ℕ} {x : Sheet I V} :
      Boundary e A E d (p ∘ x) ↔ Boundary e A D d x := by
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨p.symm ∘ y,fun s hs hd => p.injective ?_⟩
      rw [← hδ e _ hs,show p ∘ (p.symm ∘ y) = y from funext fun t => p.apply_symm_apply _]
      exact hy s hs hd
    · rintro ⟨y,hy⟩
      refine ⟨p ∘ y,fun s hs hd => ?_⟩
      rw [hδ e _ hs,hy s hs hd]
      rfl
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro e hf y s hs
    let x := p.symm ∘ y
    have hy : p ∘ x = y := funext fun t => p.apply_symm_apply _
    rw [← hy]
    calc
      _ = delta e E (p ∘ delta e D x) s :=
        delta_congr e E (fun j _ => hδ e x ((erase_subset j s).trans hs))
      _ = 0 := by rw [hδ e _ hs,hf x s hs,map_zero]
  · intro e d _ hc n hn x hx
    exact hb.mp (hc n hn _ (hcy hx))
  · intro e _ d
    let C : cyc e A D d →ₗ[K] cyc e A E d :=
      { toFun := fun x => ⟨p ∘ x.val,hcy x.property⟩
        map_add' := fun x y => Subtype.ext (funext fun s => map_add p (x.val s) (y.val s))
        map_smul' := fun z x => Subtype.ext (funext fun s => map_smul p z (x.val s)) }
    let Hmap : H e A D d →ₗ[K] H e A E d :=
      Submodule.liftQ _ ((mkH e A E d).comp C)
        (fun x hx => LinearMap.mem_ker.mpr ((mkH_zero _).mpr (hb.mpr hx)))
    refine ⟨Hmap,(injective_iff_map_eq_zero _).mpr ?_⟩
    intro x hx
    obtain ⟨y,rfl⟩ := mkH_surj x
    change mkH e A E d (C y) = 0 at hx
    exact (mkH_zero _).mpr (hb.mp ((mkH_zero _).mp hx))
  · intro e d P _ _ hc n hn x hx hx'
    exact hb.mp (hc n hn _ (hcy hx) hx')

end
end FullMoment.Forms.Koszul
