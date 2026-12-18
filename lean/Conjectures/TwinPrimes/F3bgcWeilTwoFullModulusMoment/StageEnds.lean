import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.LayerEnds
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Advance

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section
open Slots HVar

variable {V : Type} [AddCommGroup V] [Module K V] {G : BiPoly} {D : Polynomial K}
    {c M m n k : ℕ} {h : Data c G D} {S : Polynomial K} {B : Fin (G.natDegree-1) → BiPoly}
    {ι : Type} [Fintype ι] {b : ι → Poly} {Δ : Poly} {z : K}

lemma zero_beside (hd : Mono D) (e : ℕ) (j : ChainBlock n) : beside hd e 0 j = 0 := by
  funext x u
  rw [beside]
  split
  · simp only [hooked,Pi.smul_apply,Function.comp_apply,shiftH,pull,onLeft,leftX,
      Pi.zero_apply,ite_self,smul_zero]
  · rfl

lemma zero_linked (hd : Mono D) (e M n : ℕ) : linked hd e M 0 n = 0 := by
  funext x u
  have hz : lead n (pull n (leftX hd e 0) x) = 0 := by
    cases n with
    | zero => rfl
    | succ n => funext i; simp only [lead,pull,onLeft,leftX,Pi.zero_apply,ite_self]
  simp only [linked,Pi.smul_apply,Function.comp_apply,Pi.add_apply,hz,add_zero]
  simp only [shiftH,pull,onLeft,potential,Pi.zero_apply,ite_self,smul_zero]

lemma Stage.initial {J : Type} [Fintype J] {a : J → K} {W : J → Full m}
    (h : Data c G D) (S : Polynomial K) (B : Fin (G.natDegree-1) → BiPoly)
    (he : phaseForm a W = phase b Δ m M z) :
    Stage h b Δ M z S B (Nat.zero_add m) (initLayer m G.natDegree D) (actLayer m a W) := by
  have ha : actLayer m a W = action (phase b Δ m M z) := by
    funext i
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun L => L x.val) (test_mixed (phaseForm_congr
      (he.trans (canonical _).symm)) (chainPlusMask m) {none} i)
  rw [ha]
  refine ⟨fun i => Fin.elim0 i,?_,?_⟩
  · intro l i x
    rw [advancing_zero,zero_beside]
    exact (add_zero _).symm
  · intro i x
    rw [zero_linked]
    exact (add_zero _).symm

lemma last_phase (b : ι → Poly) (Δ : Poly) (M : ℕ) (z : K) :
    phase b Δ 0 M z =
      phaseForm (fun _ : Unit => z) (fun _ => Action.coord (I:=Label 0) none) := by
  have h : Finsupp.equivFunOnFinite.symm (Action.coord (I:=Label 0) none) =
      Finsupp.single none 1 := by
    apply Finsupp.ext
    intro j
    cases j <;> simp [Action.coord]
  simp only [phase,fullChainForm,edgeOver,chainAdjacent,Finset.univ_eq_empty,
    sum_empty,zero_add,add_zero,map_zero,phaseForm,Fintype.sum_unique,h]
  rw [MvPolynomial.X,MvPolynomial.C_apply,MvPolynomial.monomial_mul_monomial,add_zero,one_mul]

abbrev lastIndex (k : ℕ) : Full 0 := residual (0,k)

lemma last_sub (k : ℕ) : lastIndex k - Action.coord none = lastIndex (k-1) := by
  funext i
  rcases i with _ | ⟨j,t⟩
  · simp [Action.coord,lastIndex,residual,lineIndex]
  exact Fin.elim0 j

lemma last_le (k : ℕ) : Action.coord none ≤ lastIndex k ↔ k ≠ 0 := by
  constructor
  · intro hk
    have hh : 1 ≤ k := by simpa [lastIndex,residual,lineIndex,Action.coord] using hk none
    omega
  · intro hk i
    rcases i with _ | ⟨j,t⟩
    · simp [lastIndex,residual,lineIndex,Action.coord]
      omega
    exact Fin.elim0 j

lemma last_action (b : ι → Poly) (Δ : Poly) (M : ℕ) (z : K)
    (f : OCV (Label 0)) (k : ℕ) :
    (action (phase b Δ 0 M z) none f).val (lastIndex k) =
      (k:K)*f.val (lastIndex k) +
        if k = 0 then 0 else Gamma * z * f.val (lastIndex (k-1)) := by
  have ha := test_mixed (phaseForm_congr ((canonical _).trans (last_phase b Δ M z)))
    (chainPlusMask 0) {none} none
  change rawMixed (chainPlusMask 0) {none} _ _ none f.val (lastIndex k) = _
  rw [ha,rawMixed,ite_eq_left (mem_singleton_self _),rawPlain_apply,Fintype.sum_unique,
    last_sub]
  simp only [last_le]
  have ht : half 3 (chainPlusMask 0) none = 0 := by simp [half,chainPlusMask]
  rw [ht,add_zero,show Action.coord (I := Label 0) none none = 1 by simp [Action.coord],
    Nat.cast_one,one_mul,show lastIndex k none = k from rfl]
  by_cases hz : k = 0 <;> simp [hz,Gamma]

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section
open Slots HVar

variable {V : Type} [AddCommGroup V] [Module K V] {G : BiPoly} {D : Polynomial K}
    {c M m n k : ℕ} {h : Data c G D} {S : Polynomial K} {B : Fin (G.natDegree-1) → BiPoly}
    {ι : Type} [Fintype ι] {b : ι → Poly} {Δ : Poly} {z : K}

def atEnd {e : ℕ} (x : Basis e D m 0 → K) : Line (Rows e D m) :=
  fun j => x (j.1,lastIndex j.2)

lemma last_time (hd : Mono D) (e M : ℕ) (S : Polynomial K)
    (A : Fin (e-1) → BiPoly) (i : Fin m) (x : Basis e D m 0 → K) (k : ℕ) :
    (fun j => timeRhs hd e M 0 S A i x (j,lastIndex k)) =
      rowA hd e S A m i (fun j => atEnd x (j,k)) +
        rowS hd e S m i (beforeDir Gamma hd e M m i (atEnd x) k) := by
  have ht : tailDir hd e M 0 i = pull 0 (rowDir hd e M m i) := by
    simp only [tailDir,lead,ite_self,add_zero]
  have hs : (fun j => Gamma • shiftH (tailDir hd e M 0 i x) (j,lastIndex k)) =
      beforeDir Gamma hd e M m i (atEnd x) k := by
    simp only [ht,shiftH,last_sub,show lastIndex k none = k from rfl,beforeDir]
    by_cases hk : k = 0
    · simp only [hk,ite_true,smul_zero];rfl
    · simp only [ite_eq_right hk];rfl
  rw [← hs]
  rfl

lemma last_link (hd : Mono D) (e M : ℕ) (x : Basis e D m 0 → K)
    (j : Rows e D m) (k : ℕ) :
    linked hd e M m 0 x (j,lastIndex k) =
      if k = 0 then 0 else Gamma * potential hd e M m (fun i => atEnd x (i,k-1)) j := by
  simp only [linked,Pi.smul_apply,Function.comp_apply,shiftH,show lastIndex k none = k from rfl,
    Pi.add_apply,lead,Pi.zero_apply,add_zero,last_sub,smul_eq_mul]
  split
  · rw [mul_zero]
  · rfl

variable {p : RowLayer V G.natDegree D m 0} {F : Label m → Module.End K V}

lemma Stage.final_time (hs : Stage h b Δ M z S B (Nat.add_zero m) p F)
    (i : Fin m) (x : V) (k : ℕ) :
    rowS h.hd G.natDegree S m i
      (fun j => atEnd (p (F (blockLoc i 0) x)).val (j,k)) =
    rowA h.hd G.natDegree S B m i (fun j => atEnd (p x).val (j,k)) +
      rowS h.hd G.natDegree S m i (beforeDir Gamma h.hd G.natDegree M m i (atEnd (p x).val) k) := by
  rw [← last_time]
  exact funext fun j => congrFun (hs.old i x) (j,lastIndex k)

lemma Stage.final_h (hs : Stage h b Δ M z S B (Nat.add_zero m) p F) (x : V) :
    atEnd (p (F none x)).val =
      positiveEuler Gamma (potential h.hd G.natDegree M m + z • id) (atEnd (p x).val) := by
  funext u
  rcases u with ⟨j,k⟩
  have he := congrFun (hs.euler j x) (lastIndex k)
  rw [Pi.add_apply,last_action,last_link] at he
  change (column p j (F none x)).val (lastIndex k) = _
  rw [he]
  change (k:K)*atEnd (p x).val (j,k) +
    (if k = 0 then 0 else Gamma*z*atEnd (p x).val (j,k-1)) + _ = _
  simp only [positiveEuler,Pi.add_apply,Pi.smul_apply,id_eq,smul_eq_mul]
  split <;> ring

lemma Stage.finish (hs : Stage h b Δ M z S B (Nat.add_zero m) p F) :
    ∃ E : Label m → Module.End K (PosRows G.natDegree D m),
      ReducesBy (live m m) F (live m m) E 0 (p.trans (finishLayer m G.natDegree D)).toLinearMap ∧
      PositiveRows none (fun i : Fin m => blockLoc i 0) Gamma h.hd G.natDegree M S B z E := by
  let t := p.trans (finishLayer m G.natDegree D)
  let E : Label m → Module.End K (PosRows G.natDegree D m) :=
    fun j => t.toLinearMap.comp ((F j).comp t.symm.toLinearMap)
  have ht (j : Label m) (x : V) : E j (t x) = t (F j x) := by
    change t (F j (t.symm (t x))) = _
    rw [t.symm_apply_apply]
  refine ⟨E,ReducesBy.equiv t (fun j _ => ht j),?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := t.surjective y
    rw [ht]
    exact hs.final_h x
  · intro i y k
    obtain ⟨x,rfl⟩ := t.surjective y
    simp only [ht]
    exact hs.final_time i x k

end
end FullMoment.Forms.Stack
