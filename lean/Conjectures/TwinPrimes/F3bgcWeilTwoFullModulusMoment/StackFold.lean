import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.FastAt
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.RowsClear
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.FastChain

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Affine Koszul Filter Slots
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d a : I → ℕ}
  {G : BiPoly} {D : Polynomial K} {c M n l B : ℕ} {q : ℝ}
open HVar FullMoment.Kummer

variable {m k : ℕ} {S : Polynomial K} {A : Fin (G.natDegree-1) → BiPoly}
    {h : Data c G D} {ι : Type} [Fintype ι] {b : ι → Poly} {Δ : Poly} {z : K}
    {w : Order (Label m)}


def Advances (w : Order (Label m)) (h : Data c G D) (b : ι → Poly)
    (Δ : Poly) (M : ℕ) (z : K) (S : Polynomial K) (A : Fin (G.natDegree-1) → BiPoly) : Prop :=
  ∀ {k n : ℕ} {V : Type} [AddCommGroup V] [Module K V] {hm : k+(n+1)=m}
    {p : RowLayer V G.natDegree D k (n+1)} {F : Label m → Module.End K V},
    Stage h b Δ M z S A hm p F → Flat w (live m k) F →
    ∃ (E : Label m → Module.End K (RowTag (MidWt (rowDegree G.natDegree D k) n) G D))
      (u : Complement (E (places hm).x) (embedChain (MidWt (rowDegree G.natDegree D k) n)
        G.natDegree D)),
      ReducesBy (live m k) F (live m (k+1)) (reducedOp E u) 5 (h.push (p.chart h.hc) M u) ∧
      DX h E (places hm).x ∧ Stage h b Δ M z S A (nextProof hm)
        (exposeChart (rowDegree G.natDegree D k) n G D) (reducedOp E u)

abbrev finalTag (m : ℕ) (i : Fin m) := blockLoc i 0

def AtEnd (m : ℕ) (h : Data c G D) (b : ι → Poly) (Δ : Poly) (M : ℕ)
    (z : K) (S : Polynomial K) (A : Fin (G.natDegree-1) → BiPoly) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module K V] {p : RowLayer V G.natDegree D m 0}
    {F : Label m → Module.End K V},
    Stage h b Δ M z S A (Nat.add_zero m) p F →
    ∃ E : Label m → Module.End K (PosRows G.natDegree D m),
      ReducesBy (live m m) F (live m m) E 0 (p.trans (finishLayer m G.natDegree D)).toLinearMap ∧
      PositiveRows none (finalTag m) (dworkGamma 3) h.hd G.natDegree M S A z E

theorem run_layers (ha : Advances w h b Δ M z S A) (he : AtEnd m h b Δ M z S A)
    (hX : Window.Swift G D c B h.he h.hd) (hq : 1 < q) (hb : q^B ≤ 3)
    {hm : k+n=m} {p : RowLayer V G.natDegree D k n} {F : Label m → Module.End K V}
    (hs : Stage h b Δ M z S A hm p F) (hf : Flat w (live m k) F) :
    ∃ (E : Label m → Module.End K (PosRows G.natDegree D m))
      (t : V →ₗ[K] PosRows G.natDegree D m),
      ReducesBy (live m k) F (live m m) E (5*n) t ∧
      PositiveRows none (finalTag m) (dworkGamma 3) h.hd G.natDegree M S A z E ∧
      ∀ x, FastAt G.natDegree D c M q k n (p x) →
        Rapid q (lineDeg (rowWeight G.natDegree D m)) (t x).val := by
  induction n generalizing k V with
  | zero =>
    have hn : k = m := hm
    subst k
    obtain ⟨E,hE,hR⟩ := he hs
    exact ⟨E,_,hE,hR,fun x hx => fast_finish hq (p x) hx⟩
  | succ n ih =>
    obtain ⟨E,u,hE,hu,hR⟩ := ha hs hf
    obtain ⟨L,t,hL,hS,hf'⟩ := ih hR (hE.flat hf)
    have ht := hE.trans hL
    rw [show 5 + 5*n = 5*(n+1) by omega] at ht
    exact ⟨L,_,ht,hS,fun x hx => hf' _ (fast_next (h := h) hX hq hb p u hu x hx)⟩

end
end FullMoment.Forms.Stack
