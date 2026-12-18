import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StackFold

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

open TgfqtLongProof

lemma finalTag_inj (m : ℕ) : Function.Injective (finalTag m) := by
  intro i j he
  exact congrArg Prod.fst (Option.some.inj he)

lemma live_end (j : Label m) :
    j ∈ live m m ↔ j = none ∨ ∃ i, finalTag m i = j := by
  rw [live_last,mem_insert,mem_image]
  simp only [mem_univ,true_and,finalTag]

lemma live_card (m : ℕ) : (live m m).card = m+1 := by
  rw [live_last,card_insert_of_notMem,card_image_of_injective _ (finalTag_inj m)]
  · simp
  · simp [blockLoc]

def FullRun (m : ℕ) (h : Data c G D) (b : ι → Poly) (Δ : Poly) (M : ℕ)
    (z : K) (S : Polynomial K) (A : Fin (G.natDegree-1) → BiPoly) : Prop :=
  Stage h b Δ M z S A (Nat.zero_add m) (initLayer m G.natDegree D)
    (action (phase b Δ m M z)) ∧
  Advances (Fintype.equivFin (Label m)) h b Δ M z S A ∧ AtEnd m h b Δ M z S A

lemma FullRun.projection (hr : FullRun m h b Δ M z S A)
    (hX : Window.Swift G D c B h.he h.hd) (hq : 1 < q) (hb : q^B ≤ 3) :
    ∃ (E : Label m → Module.End K (PosRows G.natDegree D m))
      (t : OCV (Label m) →ₗ[K] PosRows G.natDegree D m),
      ReducesBy univ (action (phase b Δ m M z)) (live m m) E (5*m) t ∧
      PositiveRows none (finalTag m) (dworkGamma 3) h.hd G.natDegree M S A z E ∧
      ∀ x, Fast (chainCost m (blockCost c (c*G.natDegree) 2 M)) q x.val →
        Rapid q (lineDeg (rowWeight G.natDegree D m)) (t x).val := by
  have hf : Flat (Fintype.equivFin (Label m)) (live m 0) (action (phase b Δ m M z)) := by
    rw [live_zero]
    exact direction_flat _ _ _ _ _
  obtain ⟨E,t,ht,hE,hf'⟩ := run_layers hr.2.1 hr.2.2 hX hq hb hr.1 hf
  rw [live_zero] at ht
  exact ⟨E,t,ht,hE,fun x hx => hf' x (fast_start hq x hx)⟩

lemma chain_of_runs {s : ℕ} {b : Fin (2*s) → Poly} {P : Poly}
    {h : Data c G (liftUni P)}
    {U : Polynomial K} {N : ℕ}
    (hp : Squarefree P) (hu : Bound U 1) (he : Bound ((liftUni P)^N-S*U) (1/3))
    (ha : ∀ j i, Bound ((A j).coeff i) 1)
    (hX : Window.Swift G (liftUni P) c B h.he h.hd)
    (hr : ∀ M, 0 < M → ∀ z, FullRun m h b P M z S A) :
    ∃ (M d : ℕ) (u : FF 3 d 1), 0 < d ∧ FastChain b P m M u := by
  obtain ⟨M,q,hM,hq,hw,hB,hc⟩ :=
    rows_clear h.hd hp hu he ha (overhead c (c*G.natDegree) 2 b P) B
  choose E t ht hE hf using fun z => (hr M hM z).projection hX hq hB
  let w := Fintype.equivFin (Label m)
  have hflat (z : K) : Flat w (live m m) (E z) :=
    (ht z).flat (direction_flat _ _ _ _ _)
  obtain ⟨d,u,hd,hcl⟩ :=
    hc (finalTag_inj m) (fun _ => by simp [finalTag,blockLoc]) live_end hflat hE
  let z := lift 3 d 1 u
  let Q := phase b P m M z
  refine ⟨M,d,u,hd,c,c*G.natDegree,2,q,hq.le,hw,↥Q.support,inferInstance,
    weigh Q,extraIndices Q,w,?_,?_⟩
  · rw [canonical,logPolynomial,sixPolynomial,one_smul,one_smul,one_mul]
    rfl
  · have hfinal := (ht z).fast
      (P := fun x => Rapid q (lineDeg (rowWeight G.natDegree (liftUni P) m)) x.val)
      (fun a _ hx => Rapid.smul hx a) hcl (hf z)
    rw [live_card,show m+1+5*m = m*6+1 by omega] at hfinal
    exact hfinal

end
end FullMoment.Forms.Stack
