import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Extension
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SpeedLayer

namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W U : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    {A : Finset I} {i : I}
    {D : I → Module.End K V} {E : I → Module.End K W} {F : I → Module.End K U}
    {p : V →ₗ[K] W} {g : U →ₗ[K] W} {e : Order I} {m n d : ℕ}

lemma clearOn_of_maps {P : V → Prop} (hp : Extension A i D E p) (hf : Flat e A E)
    (hg : Function.Injective g) (hc : ∀ j ∈ A, ∀ x, E j (g x) = g (F j x))
    (hP : ∀ x, P x → p x ∈ LinearMap.range g) (h : Clear e A F m) : ClearOn e A D m P := by
  have he (x : Sheet I U) {s : Finset I} (hs : s ⊆ A) :
      delta e E (g ∘ x) s = g (delta e F x s) := by
    rw [delta_apply,delta_apply,map_sum]
    exact sum_congr rfl fun j hj => by rw [Function.comp_apply,hc j (hs hj),map_smul]
  intro n hn x hx hs
  let y : Sheet I U := fun s => Function.invFun g (p (x s))
  have hy (s) (hsa : s ⊆ A) (hn' : s.card = n) : (g ∘ y) s = (p ∘ x) s :=
    Function.invFun_eq (hP _ (hs s hsa hn'))
  have hc' : Closed e A F n y := by
    intro s ha hm
    apply hg
    rw [← he _ ha,map_zero,← hp.closed hx s ha hm]
    refine delta_congr e E fun j hj => hy _ ((erase_subset j s).trans ha) ?_
    rw [card_erase_of_mem hj,hm,Nat.succ_sub_one]
  obtain ⟨u,hu⟩ := h n hn y hc'
  refine hp.reflect hf ⟨g ∘ u,fun s ha hm => ?_⟩
  rw [he _ ha,hu s ha hm]
  exact hy _ ha hm

variable {J : Type} [Fintype J] {T R : Finset I} {b : J → K} {W' : J → Index I}
    {w : I → ℕ} {q : ℝ}

lemma ClearOn.fast_below (h : ClearOn e univ (direction T R b W') m
    (fun x => Fast w q x.val)) : ClearFast w q T R b W' e m := by
  intro d hd x hx hf
  obtain ⟨hoc,hx⟩ := (daggerCycles_iff x).mp hx
  have ht := cut_boundary (h d hd _ (fill_closed hoc hx) (by
    intro s _ hs
    rw [fill,dite_eq_left hs]
    exact hf ⟨s,hs⟩))
  rwa [cut_fill] at ht

lemma ReducesBy.fast {p : OCV I →ₗ[K] V} {P : V → Prop}
    (h : ReducesBy univ (direction T R b W') A D n p)
    (hp : ∀ z : K, ∀ x, P x → P (z • x)) (hc : ClearOn e A D m P)
    (hf : ∀ x : OCV I, Fast w q x.val → P (p x)) :
    ClearFast w q T R b W' e (m+n) := by
  apply ClearOn.fast_below
  intro d hd x hx hs
  exact h.along (direction_flat T R b W' e) hp hc d hd x hx
    (fun s ha hn => hf _ (hs s ha hn))

end
end FullMoment.Forms.Koszul
