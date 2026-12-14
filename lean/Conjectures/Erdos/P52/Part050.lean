import Mathlib
import Conjectures.Erdos.P52.Part047
import Conjectures.Erdos.P52.Part048
import Conjectures.Erdos.P52.Part049

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace WordDeletion
noncomputable section
open Classical Ledger
open Real (log exp)

open Finset MarkedWords
variable {X K : Type} {m : ℕ} [CommMonoid K]

def drop (j : Fin (m+1)) (x : Fin (m+1) → X) := x ∘ j.succAbove

def restore (j : Fin (m+1)) (u : X) (x : Fin m → X) :=
  j.insertNth (α:=fun _ => X) u x

@[simp] lemma self (j : Fin (m+1)) (u : X) (x : Fin m → X) :
    restore j u x j = u := Fin.insertNth_apply_same ..

@[simp] lemma other (j : Fin (m+1)) (u : X) (x : Fin m → X) (r : Fin m) :
    restore j u x (j.succAbove r) = x r := Fin.insertNth_apply_succAbove ..

set_option maxHeartbeats 4000000 in
lemma positions (U C : X → K) (j : Fin m) (x : Fin m → X) :
    word U C m (j,x) = ∏ t, if t = j then C (x t) else U (x t) := by
  rw [← mul_prod_erase _ _ (mem_univ j),word,ite_eq_left rfl]
  exact congrArg _ (prod_congr rfl fun _ h => (ite_eq_right (mem_erase.mp h).1).symm)

set_option maxHeartbeats 4000000 in
lemma match_at (U C : X → K) (j : Fin (m+1)) (x : Fin (m+1) → X) :
    word U C (m+1) (j,x) = C (x j) * tpow U m (drop j x) := by
  rw [positions,Fin.prod_univ_succAbove _ j,tpow_apply,ite_eq_left rfl]
  exact congrArg _ (prod_congr rfl fun r _ => ite_eq_right (j.succAbove_ne r))

set_option maxHeartbeats 4000000 in
lemma miss (U C : X → K) (j : Fin (m+1)) (r : Fin m) (x : Fin (m+1) → X) :
    word U C (m+1) (j.succAbove r,x) = U (x j) * word U C m (r,drop j x) := by
  rw [positions,Fin.prod_univ_succAbove _ j,ite_eq_right (j.succAbove_ne r).symm,positions]
  simp only [drop,Function.comp_apply,Fin.succAbove_right_injective.eq_iff]

variable [NeZero m]
def smaller (j k : Fin (m+1)) : Fin m :=
  restore j 0 id k

@[simp] lemma smaller_other (j : Fin (m+1)) (r : Fin m) :
    smaller j (j.succAbove r) = r := other ..

set_option maxHeartbeats 4000000 in
lemma mismatch (U C : X → K) (j k : Fin (m+1)) (hk : k ≠ j) (x : Fin (m+1) → X) :
    word U C (m+1) (k,x) =
      U (x j) * word U C m (smaller j k,drop j x) := by
  obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hk
  rw [smaller_other,miss]

end
end WordDeletion
end

section
namespace SelectedPosition
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ListArrays FourSites MarkedWords WordDeletion
open PacketAction (act)
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}

abbrev Trial (X D Y Q W U : Type) (m : ℕ) :=
  (Fin (m+1) × Fin (m+1) × Fin (m+1) × W) × (Fin (m+1) → Index X D Y Q W U)
abbrev Final (X D Y Q W U B : Type) (m : ℕ) :=
  Trial X D Y Q W U m × B × B

def record (g t : ℝ) (X D Y Q W U : Type) (m : ℕ) : Board Plane (Trial X D Y Q W U m) :=
  (quad A (M t) (T g) (T g) _ _ _ _).prod ((layout g t X D Y Q W U).pow (m+1))

def finish (g t : ℝ) (X D Y Q W U B : Type) (m : ℕ) :
    Board Plane (Final X D Y Q W U B m) :=
  (record g t X D Y Q W U m).prod (Board.wire A (T g) B)

set_option maxHeartbeats 4000000 in
lemma support : (record g t X D Y Q W U m).supp ⊆ sites g t :=
  (Board.supp_prod ..).trans (Set.union_subset (on_sites amem mmem tmem tmem)
    ((Board.supp_pow ..).trans ListArrays.support))

set_option maxHeartbeats 4000000 in
lemma last_support : (finish g t X D Y Q W U B m).supp ⊆ sites g t :=
  (Board.supp_prod ..).trans (Set.union_subset support
    ((Board.supp_prod ..).trans (Set.union_subset
      ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr amem))
      ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr tmem)))))

omit F
def keep (x : Index X D Y Q W U) (r : W) : Index X D Y Q W W :=
  (x.1,x.2.1,x.2.2.1,r)

def tested (j : Fin (m+1)) (x : Trial X D Y Q W U m) :=
  keep (x.2 j) x.1.2.2.2

def chosen (j : Fin (m+1)) (x : Final X D Y Q W U B m) := (tested j x.1,x.2)

def adjust (x : Index X D Y Q W U) (r : U) : Index X D Y Q W U :=
  (x.1,x.2.1,x.2.2.1,r)

def substitute (j : Fin (m+1)) (x : Fin (m+1) → Index X D Y Q W U) (r : U)
    (l : Fin (m+1)) := if l = j then adjust (x l) r else x l

@[simp] lemma replaced (j : Fin (m+1)) (x : Trial X D Y Q W U m) (r : U) :
    substitute j x.2 r j = PacketAction.row (tested j x) r := by
  simp [substitute,PacketAction.row,tested,keep,adjust]

@[simp] lemma others (j : Fin (m+1)) (x : Fin (m+1) → Index X D Y Q W U) (r : U) :
    drop j (substitute j x r) = drop j x := by
  funext i
  simp [drop,substitute,j.succAbove_ne]
variable [CommSemiring K] [NeZero m]
def ideal (R : Index X D Y Q W U → K) (I : Index X D Y Q W W → K)
    (m : ℕ) (x : Trial X D Y Q W U m) : K :=
  if x.1.1 = x.1.2.2.1 ∧ x.1.2.1 = x.1.1 then
    I (tested x.1.1 x) * tpow R m (drop x.1.1 x.2)
  else 0

def overall (R C : Index X D Y Q W U → K) (P E : PacketAction.Result X D Y Q W B → K)
    (m : ℕ) [NeZero m] (x : Final X D Y Q W U B m) : K :=
  if x.1.1.1 = x.1.1.2.2.1 then
    if x.1.1.2.1 = x.1.1.1 then
      E (chosen x.1.1.1 x) * tpow R m (drop x.1.1.1 x.1.2)
    else
      P (chosen x.1.1.1 x) *
        word R C m (smaller x.1.1.1 x.1.1.2.1,drop x.1.1.1 x.1.2)
  else 0

set_option maxHeartbeats 4000000 in
lemma matched (R C : Index X D Y Q W U → K) (I : Index X D Y Q W W → K) :
    overall R C 0 (tmul I (wire B K)) m =
      tmul (ideal R I m) (wire B K) := by
  funext x
  simp only [overall,ideal,tmul_apply,chosen,Pi.zero_apply,ite_and]
  split_ifs <;> simp [mul_assoc,mul_comm]

end
end SelectedPosition
end

section
namespace WordAction
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ListArrays FourSites MarkedWords WordDeletion
open PacketAction (act Reader)
open SelectedPosition
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}
variable [CommSemiring K] [NeZero m] [Finite X] [Finite D] [Finite Y]
    [Finite Q] [Finite W] [Fintype U] [Fintype V]

set_option maxHeartbeats 4000000 in
lemma apply_test (F : X → Matrix V B K) (Δ : Reader Y B W V U K)
    (R C : Index X D Y Q W U → K) :
    ((marked (M t) (layout g t X D Y Q W U) (m+1)).prod
      ((Board.wire A (T g) (Fin (m+1))).prod (Board.wire A (T g) V))).Res
      (tmul (word R C (m+1)) (tmul (wire (Fin (m+1)) K) (wire V K)))
      (finish g t X D Y Q W U B m) (overall R C (act F Δ R) (act F Δ C) m) := by
  let J := Final X D Y Q W U B m × V × V × U
  let f (z : J) := ((z.1.1.1.2.1,substitute z.1.1.1.2.2.1 z.1.1.2 z.2.2.2),
    (z.1.1.1.1,z.1.1.1.2.2.1),(z.2.1,z.2.2.1))
  let a (z : J) := F (z.1.1.2 z.1.1.1.1).1.1 z.2.1 z.1.2.1
  let b (z : J) := Δ (z.1.1.2 z.1.1.1.2.2.1).1.2.2.2
    (z.1.2.2,z.1.1.1.2.2.2) z.2.2
  refine contract (N:=(Board.atom A V).prod (Board.atom (T g) (V × U))) (f:=f)
    (g:=fun z => a z * b z) ?_
    (Board.Pure.mul (Board.At.pure (s:=A) ?_) (Board.At.pure (s:=T g) ?_)) ?_
  · intro s x y h
    refine ⟨⟨h.1.1.1.2.1,?_⟩,⟨h.1.1.1.1,h.1.1.1.2.2.1⟩,h.2.1,
      fun e => congrArg Prod.fst (h.2.2 e)⟩
    intro l
    have u := h.1.1.2 l
    have hu (j : Fin (m+1)) (r : Fin (m+1) → Index X D Y Q W U) (v : U) :
        substitute j r v l = ( (r l).1, (r l).2.1,(r l).2.2.1,
          if l = j then v else (r l).2.2.2) := by
      unfold substitute
      split <;> rfl
    dsimp only [f]
    rw [hu,hu]
    refine ⟨u.1,u.2.1,u.2.2.1,fun e => ?_⟩
    simp only [h.2.2 e,h.1.1.1.2.2.1 e,u.2.2.2 e]
  · intro _ _ h
    simp only [a,h.1.1.1.1 rfl,h.2.1 rfl,h.1.2.1 rfl]
    exact congrArg (fun x => F x _ _) ((h.1.1.2 _).1.1 rfl)
  · intro _ _ h
    simp only [b,h.1.1.1.2.2.1 rfl,h.1.2.2 rfl,h.1.1.1.2.2.2 rfl,h.2.2 rfl]
    exact congrArg (fun x => Δ x _ _) ((h.1.1.2 _).1.2.2.2 rfl)
  · intro z
    simp only [tmul_apply,f,a,b,wire,overall]
    by_cases h : z.1.1.1 = z.1.1.2.2.1
    · rw [← h]
      rw [Fintype.sum_prod_type_right]
      simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      split
      · rename_i he
        rw [act,Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [he,match_at,replaced _ z.1,others]
        simp only [chosen,tested,keep]
        ring
      · rename_i he
        rw [act,Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mismatch R C _ _ he,replaced _ z.1,others]
        simp only [chosen,tested,keep]
        ring
    simp [h]
variable {p e : ℕ} [Fact p.Prime] {ω c : ℝ} [Finite B]

set_option maxHeartbeats 4000000 in
lemma bound (F : X → Matrix V B (ZMod p)) (Δ : Reader Y B W V U (ZMod p))
    {R C : Index X D Y Q W U → ZMod p}
    (hc : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) (m+1)) (word R C (m+1)) c) :
    Fits p ω e (pads g t) (finish g t X D Y Q W U B m) (overall R C (act F Δ R) (act F Δ C) m)
      (c+(dist A (T g)*log (↑m+1) + dist A (T g)*log (Nat.card V))) := by
  have h := (hc.product ((Lift.line ready.geom A (T g) (Fin (m+1))).product (Lift.line ready.geom A (T g) V))).move
    (apply_test F Δ R C)
  simpa only [Nat.card_fin,Nat.cast_add,Nat.cast_one] using h

end
end WordAction
end

section
namespace ErrorSelection
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open SelectedPosition MarkedWords WordDeletion ListArrays FourSites Placement
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}
variable [CommRing K] [NeZero m] [Finite X] [Finite D] [Finite Y]
    [Finite Q] [Finite W] [Finite U] [Finite B]

def hit (R : Index X D Y Q W U → K) (E : PacketAction.Result X D Y Q W B → K)
    (j : Fin (m+1)) (x : Final X D Y Q W U B m) :=
  if x.1.1.1 = j ∧ x.1.1.2.2.1 = j ∧ x.1.1.2.1 = j then
    E (chosen j x) * tpow R m (drop j x.1.2)
  else 0

def rest (R C : Index X D Y Q W U → K) (P : PacketAction.Result X D Y Q W B → K)
    (j : Fin (m+1)) (x : Final X D Y Q W U B m) :=
  if x.1.1.1 = j ∧ x.1.1.2.2.1 = j ∧ x.1.1.2.1 ≠ j then
    P (chosen j x) * word R C m (smaller j x.1.1.2.1,drop j x.1.2)
  else 0

variable (R C : Index X D Y Q W U → K) (P E : PacketAction.Result X D Y Q W B → K)

omit [Finite X] [Finite D] [Finite Y] [Finite Q] [Finite W] [Finite U] [Finite B] in
omit F in
set_option maxHeartbeats 4000000 in
lemma decomp :
    overall R C P E m = ∑ j : Fin (m+1), (hit R E j + rest R C P j) := by
  funext x
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem x.1.1.1 (Finset.mem_univ _)]
  · by_cases h : x.1.1.1 = x.1.1.2.2.1
    · by_cases h' : x.1.1.2.1 = x.1.1.1 <;>
        simp [overall,hit,rest,h.symm,h']
    simp [overall,hit,rest,h,Ne.symm h]
  intro j _ hj
  simp [hit,rest,Ne.symm hj]

omit [NeZero m] in
set_option maxHeartbeats 4000000 in
lemma single (j : Fin (m+1)) :
    ((PacketAction.disp g t X D Y Q W B).prod ((layout g t X D Y Q W U).pow m)).Res
      (tmul E (tpow R m)) (finish g t X D Y Q W U B m) (hit R E j) := by
  refine pull (f:=fun x => (chosen j x,drop j x.1.2))
    (g:=fun x => ((if x.1.1.1 = j then 1 else 0) * (if x.1.1.2.2.1 = j then 1 else 0)) *
      (if x.1.1.2.1 = j then 1 else 0)) ?_
    (Board.Pure.mul (Board.Pure.mul (Board.At.pure (s:=A) ?_)
      (Board.At.pure (s:=T g) ?_)) (Board.At.pure (s:=M t) ?_)) ?_
  · intro s _ _ h
    have e := h.1.2 j
    exact ⟨⟨⟨e.1,e.2.1,e.2.2.1,h.1.1.2.2.2⟩,h.2⟩,fun k => h.1.2 (j.succAbove k)⟩
  · intro _ _ h; simp only [h.1.1.1 rfl]
  · intro _ _ h; simp only [h.1.1.2.2.1 rfl]
  · intro _ _ h; simp only [h.1.1.2.1 rfl]
  · intro x
    simp only [hit,tmul_apply,ite_and]
    split_ifs <;> simp
set_option maxHeartbeats 4000000 in
lemma other (j : Fin (m+1)) :
    ((PacketAction.disp g t X D Y Q W B).prod (marked (M t) (layout g t X D Y Q W U) m)).Res
      (tmul P (word R C m)) (finish g t X D Y Q W U B m) (rest R C P j) := by
  refine pull (f:=fun x => (chosen j x,smaller j x.1.1.2.1,drop j x.1.2))
    (g:=fun x => ((if x.1.1.1 = j then 1 else 0) * (if x.1.1.2.2.1 = j then 1 else 0)) *
      (if x.1.1.2.1 ≠ j then 1 else 0)) ?_
    (Board.Pure.mul (Board.Pure.mul (Board.At.pure (s:=A) ?_)
      (Board.At.pure (s:=T g) ?_)) (Board.At.pure (s:=M t) ?_)) ?_
  · intro s _ _ h
    have e := h.1.2 j
    exact ⟨⟨⟨e.1,e.2.1,e.2.2.1,h.1.1.2.2.2⟩,h.2⟩,fun a => congrArg (smaller j) (h.1.1.2.1 a),fun k => h.1.2 (j.succAbove k)⟩
  · intro _ _ h; simp only [h.1.1.1 rfl]
  · intro _ _ h; simp only [h.1.1.2.2.1 rfl]
  · intro _ _ h; simp only [h.1.1.2.1 rfl]
  · intro x
    simp only [rest,tmul_apply,ite_and]
    split_ifs <;> simp
variable {p e : ℕ} [Fact p.Prime] {ω c d : ℝ}

set_option maxHeartbeats 4000000 in
lemma bound {R C : Index X D Y Q W U → ZMod p}
    {P E : PacketAction.Result X D Y Q W B → ZMod p}
    (hp : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B) P c)
    (he : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B) E c)
    (hu : Fits p ω e (pads g t) ((layout g t X D Y Q W U).pow m) (tpow R m) d)
    (hv : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) m) (word R C m) d) :
    Fits p ω e (pads g t) (finish g t X D Y Q W U B m) (overall R C P E m)
      (c+d+width (pads g t)*log 2 + width (pads g t)*log (↑m+1)) := by
  rw [decomp,show (m:ℝ)+1 = Fintype.card (Fin (m+1)) by simp]
  refine Lift.sum Placement.nonempty (last_support.trans (show ↑(sites g t) ⊆ (pads g t : Set Plane) from larger)) (withinSet.inside _) fun j => ?_
  exact ((he.product hu).move (single R E j)).add
    ((hp.product hv).move (other R C P j)) Placement.nonempty (last_support.trans (show ↑(sites g t) ⊆ (pads g t : Set Plane) from larger)) (withinSet.inside _)

end
end ErrorSelection
end

section
namespace WordComparison
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open SelectedPosition MarkedWords WordDeletion ListArrays Placement
open PacketAction (act Reader)
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}
variable [NeZero m] [Finite X] [Finite D] [Finite Y]
    [Finite Q] [Finite W] [Fintype U] [Fintype V] [Finite B]
    {p e : ℕ} [Fact p.Prime] {ω c d f : ℝ}

def send (g : ℝ) (V : Type) (m : ℕ) :=
  dist A (T g)*log (↑m+1) + dist A (T g)*log (Nat.card V)
def tax (g t : ℝ) := width (pads g t)*log 2

set_option maxHeartbeats 4000000 in
theorem bound {F : X → Matrix V B (ZMod p)} {Δ : Reader Y B W V U (ZMod p)}
    {R C : Index X D Y Q W U → ZMod p} {I : Index X D Y Q W W → ZMod p}
    (hp : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B) (act F Δ R) c)
    (he : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B)
      (act F Δ C - tmul I (wire B (ZMod p))) c)
    (hu : Fits p ω e (pads g t) ((layout g t X D Y Q W U).pow m) (tpow R m) d)
    (hv : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) m) (word R C m) d)
    (hw : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) (m+1)) (word R C (m+1)) f)
    (hc : c+d+tax g t + width (pads g t)*log (↑m+1) ≤ f+send g V m) :
    Fits p ω e (pads g t) (finish g t X D Y Q W U B m) (tmul (ideal R I m) (wire B (ZMod p)))
      (f+send g V m+tax g t) := by
  have hx := WordAction.bound F Δ hw
  have hy := ((ErrorSelection.bound hp he hu hv).mono hc).neg
  have hz := hx.add hy Placement.nonempty (last_support.trans (show ↑(sites g t) ⊆ (pads g t : Set Plane) from larger)) (withinSet.inside _)
  rw [← matched R C I]
  suffices h : overall R C (act F Δ R) (act F Δ C) m +
      -overall R C (act F Δ R) (act F Δ C - tmul I (wire B (ZMod p))) m =
      overall R C 0 (tmul I (wire B (ZMod p))) m by rw [← h]; exact hz
  funext x
  simp only [Pi.add_apply,Pi.neg_apply,overall,Pi.sub_apply,Pi.zero_apply]
  split_ifs <;> ring

omit [NeZero m] [Fintype U] [Finite X] [Finite Y] [Finite D] [Finite W] [Finite Q] F in
set_option maxHeartbeats 4000000 in
lemma cast (R : Index X D Y Q W U → ℤ) (I : Index X D Y Q W W → ℤ) (m : ℕ)
    [CommRing K] :
    (Int.cast ∘ ideal R I m : Trial X D Y Q W U m → K) =
      ideal (Int.cast ∘ R) (Int.cast ∘ I) m := by
  funext x
  simp [ideal,apply_ite (Int.cast : ℤ → K)]
set_option maxHeartbeats 4000000 in
theorem compare [Nonempty B] {F : X → Matrix V B (ZMod p)} {Δ : Reader Y B W V U (ZMod p)}
    {R C : Index X D Y Q W U → ℤ} {I : Index X D Y Q W W → ℤ}
    (hp : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B) (act F Δ (Int.cast ∘ R)) c)
    (he : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B)
      (act F Δ (Int.cast ∘ C) - tmul (Int.cast ∘ I) (wire B (ZMod p))) c)
    (hu : Fits p ω e (pads g t) ((layout g t X D Y Q W U).pow m) (tpow (Int.cast ∘ R) m) d)
    (hv : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) m) (Int.cast ∘ word R C m) d)
    (hw : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) (m+1)) (Int.cast ∘ word R C (m+1)) f)
    (hc : c+d+tax g t + width (pads g t)*log (↑m+1) ≤ f+send g V m)
    (ht : ∀ u : ℝ, Tight charges p (temp ω e) (withinSet (pads g t))
      (record g t X D Y Q W U m) (ideal R I m) u →
      charges.real (record g t X D Y Q W U m) (ideal R I m) ≤ u + 1)
    (hw' : width (pads g t) ≤ ω)
    (hn : Nat.card (Trial X D Y Q W U m) * Nat.card B ^ 2 ≤ p^e)
    (ha : 0 ≤ f+send g V m+tax g t) :
    charges.real (record g t X D Y Q W U m) (ideal R I m) +
      dist A (T g) * log (Nat.card B) ≤ f+send g V m+tax g t+tax g t+1 := by
  rw [cast_word] at hv hw
  have h := bound hp he hu hv hw hc
  rw [← cast] at h
  exact Lift.target ready.geom ht h
    (fun _ hx => larger (SelectedPosition.support hx)) apad tpad hw' hn ha

end
end WordComparison
end

section
namespace ArrayBudget
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement WordComparison
open Real (sqrt)

def debit (M₀ n r : ℕ) (_t : ℝ) := 2*flare*M₀*n*r
def vertical (M₀ n r N : ℕ) (g : ℝ) :=
  log N + n*(M₀*(r:ℝ)*(1+g)+2*log 2)
def buffer (g t ζ : ℝ) := 1+charges.extra (sites g t) ζ
def rate (r : ℕ) := r*log 2/2
def gain (β : ℝ) (r : ℕ) := PacketCosts.gain β (rate r)

structure Valid (M₀ a k l r h n N m : ℕ) (ζ β g t : ℝ) : Prop where
  size : g = 4^h
  far : 1 ≤ g
  nonneg : 0 ≤ t
  small : t ≤ 1
  tilt : Advantage g t
  step : 0 < m
  height : 0 < N
  first : (k:ℝ) ≤ exp (r*log 2-rate r)
  last : (l:ℝ) ≤ exp (DyadicPlan.unitSize r h * log 2 - g*rate r)
  room : log N ≤ β*n*(g*rate r-rate r)/2
  slots : (dist (M t) (T g)*n + debit M₀ n r t)*(↑m+1) + 1 < N
  cancel : debit M₀ n r t + dist (M t) (T g)*n + tax g t + 6*t*log (↑m+1) +
      t*(vertical M₀ n r N g+log 2) ≤ n*gain β r
  win : dist (M t) (T g)*n + debit M₀ n r t + buffer g t ζ + 2*tax g t + 1 +
      dist A (T g)*n*a + 12*√(log (↑m+1)) + 3*log 2 < flare/20 * log (↑m+1)
variable {g t ζ : ℝ}
set_option maxHeartbeats 4000000 in
lemma tax_pos (g t : ℝ) : 0 ≤ tax g t :=
  mul_nonneg (charges.positive _) (Real.log_nonneg (by norm_num))

set_option maxHeartbeats 4000000 in
lemma buffer_pos (hz : 0 < ζ) (g t : ℝ) : 0 ≤ buffer g t ζ := add_nonneg zero_le_one ((charges.toll_nn _).trans
    (charges.extra_ge _ hz))

omit F in
set_option maxHeartbeats 4000000 in
lemma rate_pos (r : ℕ) : 0 ≤ rate r := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold rate
  positivity

end
end ArrayBudget
end

section
namespace BaseScale
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ArrayBudget WordLength WordComparison Filter

def unit (K _t : ℝ) := flare*K/100
def fixed (g t ζ : ℝ) := buffer g t ζ + 2*tax g t + 1 + 3*log 2

structure Base (M₀ a k l r h : ℕ) (ζ β K g t : ℝ) : Prop where
  magnitude : 2 + 200*M₀ ≤ K
  size : g = 4^h
  far : 1 ≤ g
  cross : 4*K ≤ β*(g-1)*log 2/4
  pos : 0 < t
  above : t ≤ 1
  good : Advantage g t
  tilt : t*(16*K+M₀*(21+g)+3) ≤ β*log 2/8
  rpos : 1 ≤ (r:ℝ)
  first : (k:ℝ) ≤ ArrayBudget.rate r
  last : (l:ℝ) ≤ ArrayBudget.rate r
  seats : dist (M t) (T g) ≤ (K-20*M₀)*r
  axis : dist (M t) (T g) + tax g t + 2*log 2 ≤ β*log 2/8 * r
  win : dist (M t) (T g) + fixed g t ζ + dist A (T g)*a ≤ unit K t * r
  root : 288*K ≤ (unit K t)^2*r

omit F in
set_option maxHeartbeats 4000000 in
lemma grow {c : ℝ} (hc : 0 < c) (u : ℝ) :
    ∀ᶠ r : ℕ in atTop, u ≤ c*r := by
  obtain ⟨R,hr⟩ := exists_nat_gt (u/c)
  filter_upwards [eventually_ge_atTop R] with r h
  rw [mul_comm,← div_le_iff₀ hc]
  exact hr.le.trans (Nat.cast_le.mpr h)
omit F in
set_option maxHeartbeats 4000000 in
lemma choose (src : Source) (M₀ a k l R : ℕ) (ζ : ℝ) {β : ℝ} (hb : 0 < β) :
    ∃ r ≥ R, ∃ h : ℕ, ∃ K g t : ℝ, ∃ D : Drawing, @Base D M₀ a k l r h ζ β K g t := by
  let K : ℝ := 2 + 200*M₀
  have hk : 0 < K := by unfold K; positivity
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (16*K/(β*log 2)+1) (by norm_num : (1:ℝ)<4)
  let g : ℝ := 4^h
  have hg : 1 ≤ g := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)
  have hr : 4*K ≤ β*(g-1)*log 2/4 := by
    change 16*K/(β*log 2)+1 < g at hh
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)] at hh
    linarith only [hh]
  let c := 16*K+M₀*(21+g)+3
  have hc : 0 < c := by have := zero_lt_one.trans_le hg; unfold c; positivity
  have hh₀ : h ≠ 0 := by
    intro e
    rw [e,pow_zero] at hh
    exact (not_lt.mpr (le_add_of_nonneg_left (by positivity))) hh
  have he : g = 2*2^(2*h-1) := by
    unfold g
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm (2:ℝ),← pow_succ,
      show 2*h-1+1=2*h by omega]
  obtain ⟨D,t,ht,hle,ha⟩ := Placement.choose src (2*h-1) he
    (show 0 < min 1 (β*log 2/8/c) by positivity)
  have htc : t*c ≤ β*log 2/8 := (le_div_iff₀ hc).mp (hle.trans (min_le_right ..))
  have hu : 0 < unit K t := by have := ha.pos; unfold unit; positivity
  have hm : 0 < K - 20*M₀ := by unfold K; linarith [Nat.cast_nonneg (α:=ℝ) M₀]
  obtain ⟨r,hR,h1,hk',hl',hs,hax,hw,hq⟩ := ((eventually_ge_atTop R).and
    ((grow zero_lt_one 1).and ((grow (show 0 < log 2/2 by positivity) k).and
      ((grow (show 0 < log 2/2 by positivity) l).and
        ((grow hm (dist (M t) (T g))).and
          ((grow (show 0 < β*log 2/8 by positivity) (dist (M t) (T g)+tax g t+2*log 2)).and
            ((grow hu (dist (M t) (T g)+fixed g t ζ+dist A (T g)*a)).and
              (grow (sq_pos_of_pos hu) (288*K))))))))).exists
  refine ⟨r,hR,h,K,g,t,D,le_rfl,rfl,hg,hr,ht,hle.trans (min_le_left ..),ha,htc,
    by simpa using h1,?_,?_,hs,hax,hw,hq⟩
  · unfold ArrayBudget.rate
    linarith only [hk']
  unfold ArrayBudget.rate
  linarith only [hl']

end
end BaseScale
end

section
namespace ScaleBounds
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open BaseScale WordComparison Placement WordLength ArrayBudget
open Real (sqrt)
variable {M₀ a k l r h n m N : ℕ} {ζ β K g t : ℝ}
    (S : Base M₀ a k l r h ζ β K g t)
    (L : Length (K*n*r) m N)

include S

set_option maxHeartbeats 4000000 in
lemma kp : 2 ≤ K :=
  le_trans (le_add_of_nonneg_right (by positivity)) S.magnitude

set_option maxHeartbeats 4000000 in
lemma small : flare ≤ 10 := S.good.small.trans
  (by linarith only [S.above])

set_option maxHeartbeats 4000000 in
lemma big (hn : 0 < n) : 2 ≤ K*n*r := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact (kp S).trans ((le_mul_of_one_le_right (by linarith [kp S]) hn').trans
    (le_mul_of_one_le_right (mul_nonneg (by linarith [kp S]) (Nat.cast_nonneg _)) S.rpos))

set_option maxHeartbeats 4000000 in
lemma first_size : (k:ℝ) ≤ exp (r*log 2-ArrayBudget.rate r) := by
  have h : ArrayBudget.rate r ≤ r*log 2-ArrayBudget.rate r := by unfold ArrayBudget.rate; linarith
  exact (S.first.trans h).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))

set_option maxHeartbeats 4000000 in
lemma last_size : (l:ℝ) ≤ exp (DyadicPlan.unitSize r h*log 2 - g*ArrayBudget.rate r) := by
  have hh : g*ArrayBudget.rate r = DyadicPlan.unitSize r h*log 2 - g*ArrayBudget.rate r := by
    rw [S.size,DyadicPlan.unitSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ArrayBudget.rate]
    ring
  exact ((S.last.trans (le_mul_of_one_le_left (rate_pos _) S.far)).trans hh.le).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

include L in
set_option maxHeartbeats 4000000 in
lemma room : log N ≤ β*n*(g*ArrayBudget.rate r-ArrayBudget.rate r)/2 := by
  unfold ArrayBudget.rate
  linarith only [L.room,mul_le_mul_of_nonneg_right S.cross
    (show 0 ≤ (n:ℝ)*r by positivity)]

include L in
set_option maxHeartbeats 4000000 in
lemma slots :
    (dist (M t) (T g)*n + debit M₀ n r t)*((m:ℝ)+1)+1 < N := by
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
    le_rfl) L.slots
  unfold debit
  linarith only [mul_le_mul_of_nonneg_right S.seats (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right (small S) (show 0 ≤ (M₀:ℝ)*n*r by positivity)]

end
end ScaleBounds
end

section
namespace ScalePressure
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open BaseScale WordComparison Placement WordLength ArrayBudget
open Real (sqrt)
variable {M₀ a k l r h n m N : ℕ} {ζ β K g t : ℝ}
    (S : Base M₀ a k l r h ζ β K g t)
    (L : Length (K*n*r) m N)
open ScaleBounds
include S L

set_option maxHeartbeats 4000000 in
lemma light (hn : 0 < n) :
    debit M₀ n r t + 6*t*log (↑m+1) + t*(vertical M₀ n r N g + log 2) ≤
      (β*log 2/8)*n*r := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : (n:ℝ) ≤ n*(r:ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg n) S.rpos
  have hz : 2*(n:ℝ)*log 2+log 2 ≤ 3*n*r := by
    linarith only [Real.log_two_lt_d9,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg n),hr,hn']
  have hm := mul_le_mul_of_nonneg_right S.good.small
    (show 0 ≤ (M₀:ℝ)*n*r by positivity)
  have hx := mul_le_mul_of_nonneg_left L.above S.pos.le
  unfold debit vertical
  linarith only [hm,hx,mul_le_mul_of_nonneg_left L.room S.pos.le,
    mul_le_mul_of_nonneg_left hz S.pos.le,mul_le_mul_of_nonneg_right S.tilt
      (show 0 ≤ (n:ℝ)*r by positivity)]

set_option maxHeartbeats 4000000 in
lemma cancel (hn : 0 < n) :
    debit M₀ n r t + dist (M t) (T g)*n + tax g t + 6*t*log (↑m+1) +
      t*(vertical M₀ n r N g+log 2) ≤ n*gain β r := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht := le_mul_of_one_le_right (tax_pos g t) hn'
  unfold gain PacketCosts.gain ArrayBudget.rate
  linarith only [light S L hn,ht,mul_le_mul_of_nonneg_right S.axis (Nat.cast_nonneg n)]
set_option maxHeartbeats 4000000 in
lemma square (hn : 0 < n) :
    12*√(log (↑m+1)) ≤ unit K t * n*r := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := S.rpos
  have hk : 0 < K := by linarith [kp S]
  have hu : 0 < unit K t := by have := S.good.pos; unfold unit; positivity
  have he := S.root.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg r) hn') (sq_nonneg _))
  rw [← le_div_iff₀' (by norm_num : (0:ℝ)<12),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  linarith only [L.above,mul_le_mul_of_nonneg_right he (show 0 ≤ (n:ℝ)*r by positivity)]

set_option maxHeartbeats 4000000 in
lemma win (hz : 0 < ζ) (hn : 0 < n) :
    dist (M t) (T g)*n + debit M₀ n r t + buffer g t ζ + 2*tax g t + 1 +
      dist A (T g)*n*a + 12*√(log (↑m+1)) + 3*log 2 < flare/20 * log (↑m+1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hf : 0 ≤ fixed g t ζ := by
    unfold BaseScale.fixed
    have hb := buffer_pos hz g t
    have hw := tax_pos g t
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  have hc := le_mul_of_one_le_right hf hn'
  have hv := mul_le_mul_of_nonneg_right S.win (Nat.cast_nonneg n)
  have hu := square S L hn
  have hs : 100*(M₀:ℝ) < K := by linarith [S.magnitude,Nat.cast_nonneg (α:=ℝ) M₀]
  have hx : 0 < flare*n*r := by
    have := S.good.pos
    have hr := zero_lt_one.trans_le S.rpos
    positivity
  unfold BaseScale.fixed at hc hv
  unfold unit at hv hu
  unfold debit
  linarith only [hc,hv,hu,mul_pos (show 0 < K by linarith [kp S]) hx,mul_lt_mul_of_pos_right hs hx,
    mul_le_mul_of_nonneg_left L.below S.good.pos.le]
set_option maxHeartbeats 4000000 in
theorem valid (hz : 0 < ζ) (hn : 0 < n) :
    Valid M₀ a k l r h n N m ζ β g t :=
  ⟨S.size,S.far,S.pos.le,S.above,S.good,L.pos,L.height,first_size S,last_size S,
    room S L,slots S L,cancel S L hn,win S L hz hn⟩

end
end ScalePressure
end

section
namespace ReadColumns
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays Placement FourSites
variable {D Y X U W Q K : Type} [CommSemiring K] [Fintype U] [DecidableEq W] [Finite W]

set_option maxHeartbeats 4000000 in
lemma read (a b : Plane) {S : Matrix U W K}
    {C : Matrix W U K} (h : C * S = 1) :
    ((Board.atom a W).prod (Board.atom b U)).Res (fun z => S z.2 z.1)
      (Board.wire a b W) (wire W K) := by
  refine contract (N:=Board.atom b U) (f:=fun z => (z.1.1,z.2))
    (g:=fun z => C z.1.2 z.2) ?_ (Board.At.pure (s:=b) ?_) ?_
  · exact fun _ _ _ h => ⟨h.1.1,h.2⟩
  · exact fun _ _ h => congrArg₂ (fun r u => C r u) (h.1.2 rfl) (h.2 rfl)
  · rintro ⟨i,j⟩
    have he := congrArg (fun A => A j i) h
    rw [Matrix.mul_apply,Matrix.one_apply] at he
    by_cases hij : i = j
    · subst j;simpa [wire,mul_comm] using he.symm
    simpa [wire,hij,Ne.symm hij,mul_comm] using he.symm

variable [Finite X] [Finite D] [Finite Y] [Finite Q] {x : D → X} {y : D → Y}
    {R : Q → Matrix D D K} {S : Q → Matrix U W K}

set_option maxHeartbeats 4000000 in
lemma take (g t : ℝ) (i : Q) {C : Matrix W U K} (hi : C * S i = 1) :
    (layout g t X D Y Q W U).Res (pile x y R S)
      ((board g t X D Y).prod (Board.wire (M t) (T g) W))
        (tmul (tile x y (R i)) (wire W K)) := by
  let f (z : Tile X D Y × W × U) := (z.1,i,z.2)
  have h : ((board g t X D Y).prod ((Board.atom (M t) W).prod (Board.atom (T g) U))).Local
      (layout g t X D Y Q W U) f :=
    fun _ _ _ e => ⟨e.1,fun _ => rfl,e.2⟩
  exact (Board.res_pull _ h).trans
    ((Board.res_refl _ (tile x y (R i))).tmul (read _ _ hi))

end
end ReadColumns
end

section
namespace ReadLists
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays Placement FourSites UniformLists Finset

variable {X Y D V B : Type} [Finite X] [Finite Y] [Fintype D] [Finite V] [Finite B]
    {x : D → X} {y : D → Y} {g : ℝ}

set_option maxHeartbeats 4000000 in
lemma recover (g : ℝ) (e : D ≃ X × B) (f : D ≃ Y × V)
    (hx : ∀ i, (e i).1 = x i) (hy : ∀ i, (f i).1 = y i) (R : Matrix D D ℚ) :
    ((board g 0 X D Y).prod ((Board.wire A (L 0) B).prod (Board.wire (M 0) (T g) V))).Res
      (tmul (tile x y R) (tmul (wire B ℚ) (wire V ℚ)))
      (Board.wire A (T g) D) (fun z => R z.2 z.1) := by
  let r (z : (D × D) × D × D) :=
    ((x z.1.1,z.2.1,z.2.2,y z.1.2),
      ((e z.1.1).2,(e z.2.1).2),((f z.2.2).2,(f z.1.2).2))
  refine contract (N:=Board.wire (L 0) (M 0) D) (f:=r)
    ?_ (Board.pure_const _ 1) ?_
  · intro s p q h
    refine ⟨⟨fun a => congrArg x (h.1.1 a),h.2.1,h.2.2,fun a => congrArg y (h.1.2 a)⟩,?_,?_⟩
    · exact ⟨fun a => congrArg (fun i => (e i).2) (h.1.1 a),
        fun a => congrArg (fun i => (e i).2) (h.2.1 a)⟩
    · exact ⟨fun a => congrArg (fun i => (f i).2) (h.2.2 a),
        fun a => congrArg (fun i => (f i).2) (h.1.2 a)⟩
  · rintro ⟨i,j⟩
    rw [sum_eq_single_of_mem (i,j) (mem_univ _)]
    · simp [tile,wire,r]
    rintro ⟨u,v⟩ _ hne
    simp only [tmul_apply,tile,wire,r,mul_one]
    split
    · rename_i h
      split
      · rename_i hb
        split
        · rename_i hv
          exact (hne (Prod.ext
            (e.injective (Prod.ext (by simp only [hx,h.1]) hb.symm))
            (f.injective (Prod.ext (by simp only [hy,h.2]) hv)))).elim
        all_goals simp
      all_goals simp
    simp

variable [Nonempty X] [Nonempty Y] [Nonempty D]

omit [Fintype D] [Nonempty D] F in
set_option maxHeartbeats 4000000 in
lemma known (e : D ≃ X × B) [Nonempty B] :
    log (Nat.card D) = log (Nat.card X) + log (Nat.card B) := by
  rw [Nat.card_congr e,Nat.card_prod,Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

set_option maxHeartbeats 4000000 in
lemma flat (hg : 1 ≤ g) (hx : Uniform x) (hy : Uniform y)
    [DecidableEq D] {R C : Matrix D D ℚ} (hr : C*R = 1) :
    ↑(baseCost g 0 X D Y) ≤ charges.qval (board g 0 X D Y) (tile x y R) := by
  obtain ⟨B,hB,nb,e,he⟩ := hx
  obtain ⟨V,hV,nv,f,hf⟩ := hy
  have h := charges.qcontract ((recover g e f he hf R).trans
    (ReadColumns.read A (T g) hr))
  have ha : dist A (L 0) = 1 := AL₀
  have hb : dist (M 0) (T g) = g := MT₀ hg
  rw [charges.qpair,charges.qpair,charges.qwire,charges.qwire,charges.qwire,
      ready.geom.segment,ready.geom.segment,ready.geom.segment,
      ha,hb,AT hg,← WithBot.coe_add] at h
  apply WithBot.le_of_add_le_add_right (z:=↑(1*log (Nat.card B)+g*log (Nat.card V))) (WithBot.coe_ne_bot)
  rw [← WithBot.coe_add]
  refine le_trans (WithBot.coe_le_coe.mpr ?_) h
  rw [baseCost,ha,hb]
  linarith only [known e,congrArg (fun x : ℝ => g*x) (known f)]

end
end ReadLists
end

section
namespace StackUpper
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays Placement FourSites
variable {X D Y Q U W K : Type} [CommSemiring K] [Finite X] [Fintype D] [Fintype Y] [Fintype U]
  (x : D → X) (y : D → Y) (g t : ℝ)

set_option maxHeartbeats 4000000 in
lemma supply (R : Q → Matrix D D K) (S : Q → Matrix U W K) :
    ((Board.wire A (L t) X).prod ((Board.wire (L t) (M t) D).prod
      (Board.wire (M t) (T g) (Y × U)))).Res
        (tmul (wire X K) (tmul (wire D K) (wire (Y × U) K)))
      (layout g t X D Y Q W U) (pile x y R S) := by
  let aux := D × Y × U
  let B := Index X D Y Q W U
  let send (p : B × aux) := ((p.1.1.1,x p.1.1.2.1),
    (p.1.1.2.1,p.2.1),(p.2.2,(p.1.1.2.2.2,p.1.2.2.2)))
  let weight (p : B × aux) := if p.2.2.1 = y p.1.1.2.2.1 then
    R p.1.2.1 p.1.1.2.2.1 p.2.1 * S p.1.2.1 p.2.2.2 p.1.2.2.1 else 0
  refine contract (N:=Board.atom (M t) aux) (f:=send) ?_
    (g:=weight) (Board.At.pure (s:=M t) ?_) ?_
  · intro s z u h
    exact ⟨⟨h.1.1.1,fun e => congrArg x (h.1.1.2.1 e)⟩,
      ⟨h.1.1.2.1,fun e => congrArg Prod.fst (h.2 e)⟩,
      (fun e => congrArg Prod.snd (h.2 e)),
      (fun e => Prod.ext (h.1.1.2.2.2 e) (h.1.2.2.2 e))⟩
  · intro z u h
    simp only [weight,h.2 rfl,h.1.1.2.2.1 rfl,h.1.2.1 rfl,h.1.2.2.1 rfl]
  · intro z
    simp only [aux,B,Fintype.sum_prod_type,tmul_apply,send,weight,wire,
      ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Prod.mk.injEq,ite_and]
    simp [pile,tile,ite_and,ite_mul,Finset.sum_ite_irrel]
    split_ifs <;> simp_all

variable [Nonempty X] [Nonempty D] [Nonempty Y] [Nonempty U] [Finite Q] [Finite W]

set_option maxHeartbeats 4000000 in
lemma bound (R : Q → Matrix D D ℚ) (S : Q → Matrix U W ℚ) :
    charges.qval (layout g t X D Y Q W U) (pile x y R S) ≤ ↑(floorCost g t X D Y U) := by
  have hb := charges.qcontract (supply x y g t R S)
  rw [charges.qpair,charges.qpair,charges.qwire,charges.qwire,charges.qwire,ready.geom.segment,
    ready.geom.segment,ready.geom.segment,LM,Nat.card_prod,Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    ← WithBot.coe_add,← WithBot.coe_add] at hb
  refine hb.trans_eq (WithBot.coe_eq_coe.mpr ?_)
  unfold floorCost baseCost
  ring

set_option maxHeartbeats 4000000 in
lemma single (R : Matrix D D ℚ) :
    charges.qval (board g t X D Y) (tile x y R) ≤ ↑(baseCost g t X D Y) := by
  let P : Unit → Matrix Unit Unit ℚ := fun _ => 1
  have hb := bound x y g t (fun _ : Unit => R) P
  simp [floorCost] at hb
  refine le_trans (charges.qpull (f:=fun z => (z,(),(),())) ?_ ?_) hb
  · exact fun _ _ _ h => ⟨h,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro z
    simp [pile,P]

end
end StackUpper
end

section
namespace StackLower
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays Placement FourSites UniformLists

variable {X D Y Q W U K : Type} [Finite X] [Fintype D] [Fintype Y]
  {g t : ℝ} {x : D → X} {y : D → Y}

set_option maxHeartbeats 4000000 in
lemma reflection (Z : Tile X D Y → ℚ) :
    charges.qreal (board g 0 X D Y) Z ≤
      (charges.qreal (board g t X D Y) Z + charges.qreal (board g (-t) X D Y) Z)/2 := by
  have h1 : center (L t) (L (-t)) = L 0 := by unfold center L pt; module
  have h2 : center (M t) (M (-t)) = M 0 := by unfold center M pt; module
  have h3 : center A A = A := by unfold center; module
  let D₀ := pads g t ∪ pads g (-t)
  have h : (Board.atom (T g) Y).supp ⊆ D₀ :=
    (Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr (by simp [D₀]))
  have w := (Walk.fixed h).push (I:=D) (a:=M t) (b:=M (-t))
    (by simp [D₀]) (by simp [D₀]) (by simp [h2,D₀])
  have u := w.push (I:=D) (a:=L t) (b:=L (-t))
    (by simp [D₀]) (by simp [D₀]) (by simp [h1,D₀])
  have z := u.push (I:=X) (a:=A) (b:=A)
    (by simp [D₀]) (by simp [D₀]) (by simp [D₀])
  rw [h1,h2,h3] at z
  exact Tested.qmid ready.test ready.geom z Z

def loss (g t : ℝ) (X Y : Type) :=
  (dist A (L t) + dist A (L (-t)) - 2) * log (Nat.card X) +
  (dist (M t) (T g) + dist (M (-t)) (T g) - 2*g) * log (Nat.card Y)

set_option maxHeartbeats 4000000 in
lemma cost_change (hg : 1 ≤ g) (t : ℝ) (X D Y : Type) :
    baseCost g t X D Y + baseCost g (-t) X D Y ≤
      2 * baseCost g 0 X D Y + loss g t X Y := by
  simp only [baseCost,loss,AL₀,MT₀ hg]
  exact le_of_eq (by ring)

variable [Nonempty X] [Nonempty Y] [Nonempty D] [DecidableEq D]

set_option maxHeartbeats 4000000 in
lemma single (hg : 1 ≤ g) (t : ℝ)
    (hx : Uniform x) (hy : Uniform y) {R C : Matrix D D ℚ} (hr : C*R = 1) :
    ↑(baseCost g t X D Y - loss g t X Y) ≤ charges.qval (board g t X D Y) (tile x y R) := by
  have h := ReadLists.flat hg hx hy hr
  have hn : tile x y R ≠ 0 := by intro e;simp [e] at h
  have hu := StackUpper.single x y g (-t) R
  rw [charges.qval_eq _ hn,WithBot.coe_le_coe] at h hu ⊢
  linarith only [h,hu,reflection (g:=g) (t:=t) (tile x y R),cost_change hg t X D Y]

variable [Finite Q] [Fintype U] [Finite W] [Nonempty W] [DecidableEq W]

set_option maxHeartbeats 4000000 in
lemma bound (hg : 1 ≤ g) (t : ℝ)
    (hx : Uniform x) (hy : Uniform y) {R : Q → Matrix D D ℚ} {S : Q → Matrix U W ℚ}
    (i : Q) {C : Matrix D D ℚ} {E : Matrix W U ℚ} (hr : C * R i = 1) (hs : E * S i = 1) :
    ↑(floorCost g t X D Y W - loss g t X Y) ≤
      charges.qval (layout g t X D Y Q W U) (pile x y R S) := by
  refine le_trans ?_ (charges.qcontract (ReadColumns.take g t i hs))
  rw [charges.qpair,charges.qwire,ready.geom.segment,floorCost,add_sub_right_comm,WithBot.coe_add]
  exact add_le_add (single hg t hx hy hr) le_rfl

end
end StackLower
end

section
namespace ProbeLists
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays GoodTerms UniformLists
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)

abbrev Tag (N : ℕ) (b : Type) := Fin N × Option b
abbrev Column := Fin n → Fin d.d
abbrev Input := Fin n → d.X
abbrev Output := Fin n → d.Y
abbrev Cell := Index (Input d) (Column d) (Output d) (Tag N b) d.W d.U
abbrev Retained := Index (Input d) (Column d) (Output d) (Tag N b) d.W d.W

def disp (g t : ℝ) : Board Plane (Cell d) := layout g t _ _ _ _ _ _
def idealDisp (g t : ℝ) : Board Plane (Retained d) := layout g t _ _ _ _ _ _

def left (x : Column d) : Input d := d.left ∘ x
def right (y : Column d) : Output d := d.right ∘ y
def matrix (i : Fin N) : Matrix (Column d) (Column d) ℤ :=
  Matrix.of fun y x => scalar d.R i x y
def labels (q : Tag N b) := matrix d q.1

def prior (s : ℕ) (q : Tag N b) : Matrix d.U d.W ℤ :=
  if q.1.val < s then d.S q.1 none - d.S q.1 q.2 else 0

def attach {U : Type} (i : Fin N) (S : Matrix U d.W ℤ) (q : Tag N b) : Matrix U d.W ℤ :=
  if q = (i,none) then S else 0

def old (s : ℕ) : Cell d → ℤ :=
  pile (left d) (right d) (labels d) (prior d s)
def target (i : Fin N) : Cell d → ℤ :=
  pile (left d) (right d) (labels d) (attach d i (d.S i none))
def identity (i : Fin N) : Retained d → ℤ :=
  pile (left d) (right d) (labels d) (attach d i 1)

def level (g t : ℝ) := floorCost g t (Input d) (Column d) (Output d) d.W

omit F
set_option maxHeartbeats 4000000 in
lemma ordinary (s : ℕ) (z : Cell d) :
    old d s z = if z.2.1.1.val < s then
      tile (left d) (right d) (matrix d z.2.1.1) z.1 *
        (d.S z.2.1.1 none z.2.2.2 z.2.2.1 - d.S z.2.1.1 z.2.1.2 z.2.2.2 z.2.2.1)
    else 0 := by
  by_cases h : z.2.1.1.val < s <;> simp [old,pile,prior,h,labels]

set_option maxHeartbeats 4000000 in
lemma distinguished (i : Fin N) (z : Cell d) :
    target d i z = if z.2.1 = (i,none) then
      tile (left d) (right d) (matrix d i) z.1 * d.S i none z.2.2.2 z.2.2.1
    else 0 := by
  by_cases h : z.2.1 = (i,none) <;> simp [target,pile,attach,labels,h]

set_option maxHeartbeats 4000000 in
lemma natural {D X : Type} {u : D → X} (h : Uniform u) (n : ℕ) :
    Uniform (fun x : Fin n → D => u ∘ x) := by
  obtain ⟨Z,iZ,nZ,e,he⟩ := h
  let f : (Fin n → D) ≃ (Fin n → X) × (Fin n → Z) := {
    toFun := fun r => (fun j => (e (r j)).1,fun j => (e (r j)).2)
    invFun := fun r j => e.symm (r.1 j,r.2 j)
    left_inv := fun r => funext fun j => by simp
    right_inv := fun r => Prod.ext (funext fun j => by simp) (funext fun j => by simp) }
  exact ⟨Fin n → Z,inferInstance,inferInstance,f,fun r => funext fun j => he (r j)⟩

set_option maxHeartbeats 4000000 in
lemma uniformL : Uniform (left d) := natural d.uniformL n
set_option maxHeartbeats 4000000 in
lemma uniformR : Uniform (right d) := natural d.uniformR n

set_option maxHeartbeats 4000000 in
lemma regular (i : Fin N) :
    ∃ L : Matrix (Column d) (Column d) ℚ, L * (matrix d i).map (Int.cast : ℤ → ℚ) = 1 := by
  choose R hR using fun j => RationalInverses.invert (d.regular i j)
  refine ⟨Matrix.of fun x y => ∏ j, R j (x j) (y j),?_⟩
  ext x y
  have he (j : Fin n) : (∑ z, R j (x j) z * (d.R i j z (y j) : ℚ)) =
      if x j = y j then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun A => A (x j) (y j)) (hR j)
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.map_apply,matrix,scalar,Int.cast_prod,
    ← Finset.prod_mul_distrib,Matrix.one_apply]
  refine (Fintype.prod_sum (fun (j:Fin n) (z:Fin d.d) => R j (x j) z * (d.R i j z (y j):ℚ))).symm.trans ?_
  refine (Finset.prod_congr rfl fun j _ => he j).trans ?_
  simp [Finset.prod_boole,funext_iff]

end
end ProbeLists
end

section
namespace StockBounds
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays StackLower StackUpper ProbeLists

variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)

omit F in
set_option maxHeartbeats 4000000 in
lemma has_inverse (hβ : 0 ≤ β) (i : Fin N) :
    ∃ L : Matrix d.W d.U ℚ, L * (d.S i none).map (Int.cast : ℤ → ℚ) = 1 := by
  obtain ⟨_,hp⟩ := d.packets
  obtain ⟨p,_,h,w,_⟩ := hp 0
  exact PacketLeft.independent w hβ i

omit F in
include d in
set_option maxHeartbeats 4000000 in
lemma has_space (hz : 0 < ζ) (i : Fin N) : Nonempty b := by
  by_contra! he
  obtain ⟨e,g,_,_,hs⟩ := d.factors i
  have hu : Finset.univ.lcm g = 1 := by simp
  rw [hu,Nat.cast_one,Real.log_one,mul_zero] at hs
  have hi := d.positive i
  exact (not_le.mpr (by positivity)) hs

variable {g : ℝ} (t : ℝ)
open Placement

def debit (g t : ℝ) := loss g t (Input d) (Output d)

set_option maxHeartbeats 4000000 in
lemma low_old (hg : 1 ≤ g) (hz : 0 < ζ) (hβ : 0 ≤ β) (hn : 0 < N) {s : ℕ} (hs : 0 < s) :
    ↑(level d g t - debit d g t) ≤ charges.qval (disp d g t) (Int.cast ∘ old d s) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  let i : Fin N := ⟨0,hn⟩
  obtain ⟨j⟩ := has_space d hz i
  obtain ⟨R,hR⟩ := regular d i
  obtain ⟨L,hL⟩ := has_inverse d hβ i
  obtain ⟨G,hG⟩ := RationalInverses.separate _ (d.S i (some j)) hL
    (d.separate i none (some j) (by simp))
  unfold old
  rw [cast_pile]
  apply StackLower.bound hg t (uniformL d) (uniformR d) (i,some j) hR (E:=G)
  simpa [prior,i,hs] using hG

set_option maxHeartbeats 4000000 in
lemma top (g : ℝ) (s : ℕ) :
    charges.qval (disp d g t) (Int.cast ∘ old d s) ≤
      ↑(level d g t + dist (M t) (T g) * n) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  unfold old
  rw [cast_pile]
  refine (StackUpper.bound _ _ g t _ _).trans (WithBot.coe_le_coe.mpr ?_)
  have ha : log (Nat.card d.U) ≤ n + log (Nat.card d.W) := by
    simpa only [Nat.card_eq_fintype_card] using d.aspect
  unfold level floorCost
  linarith only [mul_le_mul_of_nonneg_left ha (dist_nonneg (x:=M t) (y:=T g))]

set_option maxHeartbeats 4000000 in
lemma low_target (hg : 1 ≤ g) (hβ : 0 ≤ β) (i : Fin N) :
    ↑(level d g t - debit d g t) ≤ charges.qval (disp d g t) (Int.cast ∘ target d i) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  obtain ⟨R,hR⟩ := regular d i
  obtain ⟨G,hG⟩ := has_inverse d hβ i
  unfold target
  rw [cast_pile]
  apply StackLower.bound hg t (uniformL d) (uniformR d) (i,none) hR (E:=G)
  simpa [attach] using hG

set_option maxHeartbeats 4000000 in
lemma low_identity (hg : 1 ≤ g) (i : Fin N) :
    ↑(level d g t - debit d g t) ≤ charges.qval (idealDisp d g t) (Int.cast ∘ identity d i) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  obtain ⟨R,hR⟩ := regular d i
  unfold identity
  rw [cast_pile]
  apply StackLower.bound hg t (uniformL d) (uniformR d) (i,none) hR (E:=1)
  simp [attach,Matrix.map_one]

end
end StockBounds
end

section
namespace StationaryStack
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ProbeLists StockBounds

omit F in
set_option maxHeartbeats 4000000 in
lemma slow (f : ℕ → ℝ) {m N : ℕ} {a b : ℝ} (hm : 0 < m) (hn : 0 < N)
    (h : (b-a)*m+1 < N) (h₁ : a ≤ f 1) (h₂ : f N ≤ b) :
    ∃ i : Fin N, 0 < i.val ∧ f (i.val+1) ≤ f i.val + 1 / (m:ℝ) := by
  by_contra! hx
  have hp : 0 < (m:ℝ) := by positivity
  have up : ∀ j : ℕ, 0 < j → j ≤ N → a*m+j-1 ≤ f j*m := by
    intro j
    induction j with
    | zero => intro h;omega
    | succ j ih =>
      intro _ hj
      by_cases hj' : j = 0
      · subst j
        simpa using mul_le_mul_of_nonneg_right h₁ hp.le
      have q := hx ⟨j,by omega⟩ (Nat.pos_of_ne_zero hj')
      change f j + 1/(m:ℝ) < f (j+1) at q
      have p := mul_lt_mul_of_pos_right q hp
      rw [add_mul,div_mul_cancel₀ _ hp.ne'] at p
      rw [Nat.cast_succ]
      linarith only [p,ih (Nat.pos_of_ne_zero hj') (by omega)]
  linarith only [up N hn le_rfl,h,mul_le_mul_of_nonneg_right h₂ hp.le]

set_option maxHeartbeats 4000000 in
lemma real_of_lower {X : Type} [Finite X] (L : Board Plane X)
    {T : X → ℚ} {a : ℝ} (h : ↑a ≤ charges.qval L T) :
    T ≠ 0 ∧ a ≤ charges.qreal L T :=
  by
    have hn : T ≠ 0 := by intro e; simp [e] at h
    rw [charges.qval_eq _ hn,WithBot.coe_le_coe] at h
    exact ⟨hn,h⟩
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {g t : ℝ} {m : ℕ}
def cost (g t : ℝ) (s : ℕ) :=
  charges.qreal (disp d g t) (Int.cast ∘ old d s)
set_option maxHeartbeats 4000000 in
lemma at_step (hg : 1 ≤ g) (hz : 0 < ζ) (hb : 0 ≤ β)
    (hm : 0 < m) (hN : 0 < N)
    (hl : (dist (M t) (T g) * n + debit d g t)*m + 1 < N) :
    ∃ i : Fin N, 0 < i.val ∧
      level d g t - debit d g t ≤ cost d g t i.val ∧
      cost d g t i.val ≤ level d g t + dist (M t) (T g)*n ∧
      charges.qval (disp d g t) (Int.cast ∘ old d (i.val+1)) ≤
        ↑(cost d g t i.val + 1/(m:ℝ)) := by
  have hi (s : ℕ) (hs : 0 < s) := real_of_lower _ (low_old d t hg hz hb hN hs)
  have high (s : ℕ) (hs : 0 < s) :
      cost d g t s ≤ level d g t + dist (M t) (T g)*n := by
    have hx := top d t g s
    rw [charges.qval_eq _ (hi s hs).1] at hx
    exact WithBot.coe_le_coe.mp hx
  obtain ⟨i,hi',hc⟩ := slow (cost d g t) hm hN
    (by linarith only [hl]) (hi 1 one_pos).2 (high N hN)
  exact ⟨i,hi',(hi _ hi').2,high _ hi',(charges.qval_eq _ (hi _ (Nat.succ_pos i.val)).1).le.trans (WithBot.coe_le_coe.mpr hc)⟩

end
end StationaryStack
end

section
namespace DecodedAction
noncomputable section
open Classical Ledger
open Real (log exp)

open PacketAction ProbeLists ListArrays GoodTerms DecodingMatrices
open scoped Kronecker
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)

abbrev Small := Fin n → w.B
abbrev Wide := Fin n → w.V
abbrev Decoder := Reader (Output d) (Small d w) d.W (Wide d w) d.U (ZMod p)

def first (x : Input d) := together fun j => w.F (x j)
def operation (Δ : Decoder d w) (Z : Cell d → ℤ) :=
  act (first d w) Δ (Int.cast ∘ Z)
def error (Δ : Decoder d w) (S : Tag N b → Matrix d.U d.W ℤ) :=
  PacketAction.residual (left d) (right d) Prod.fst (remainder w) (fun q => (S q).map Int.cast) Δ
def part (Δ : Decoder d w) (S : Tag N b → Matrix d.U d.W ℤ) :=
  PacketAction.residual (left d) (right d) Prod.fst (fun i u z => raw w i u z - remainder w i u z)
    (fun q => (S q).map Int.cast) Δ

set_option maxHeartbeats 4000000 in
lemma main (Δ : Decoder d w) (S : Tag N b → Matrix d.U d.W ℤ) :
    operation d w Δ (pile (left d) (right d) (labels d) S) - error d w Δ S =
      part d w Δ S := by
  rw [operation,cast_pile,part,← PacketAction.linear]
  exact congrArg (· - error d w Δ S)
    (PacketAction.eval (left d) (right d) Prod.fst (first d w) Δ
      (fun i => (matrix d i).map Int.cast) (fun q => (S q).map Int.cast))
set_option maxHeartbeats 4000000 in
lemma exact_parts (i : Fin N) (hb : 0 ≤ β) :
    ∃ Δ : Decoder d w,
      part d w Δ (prior d i.val) = 0 ∧
      part d w Δ (attach d i (d.S i none)) =
        tmul (Int.cast ∘ identity d i) (wire (Small d w) (ZMod p)) := by
  choose Δ hΔ using RestoreIdentity.restore w i hb
  refine ⟨Δ,?_,?_⟩
  · funext x
    simp only [part,PacketAction.residual,Pi.zero_apply]
    split
    · rename_i hx
      have he := (hΔ _ x.1.2.1.1 x.1.1.2.1 x.1.1.2.2.1 hx.2.symm).1 x.1.2.1.2
      rw [prior]
      split
      · have ha (A B : Matrix d.U d.W ℤ) :
            (A-B).map (Int.cast : ℤ → ZMod p) =
              castMat (ZMod p) A - castMat (ZMod p) B := by
          ext; simp [castMat]
        rw [ha,he]
        rfl
      simp
    rfl
  · apply funext
    rintro ⟨⟨⟨x,u,z,y⟩,q,a,b⟩,v,c⟩
    by_cases hq : q = (i,none)
    · subst q
      by_cases hy : y = right d z
      · subst y
        have he := (hΔ (right d z) i u z rfl).2 rfl
        unfold castMat at he
        have hz := congrArg (fun D => D (c,b) (v,a)) he
        simp only [Matrix.smul_apply,Matrix.one_apply,Prod.mk.injEq,smul_eq_mul] at hz
        simp [part,PacketAction.residual,identity,pile,tile,attach,labels,matrix,tmul_apply,
          Matrix.one_apply,wire,hz,eq_comm]
        split_ifs <;> simp_all [eq_comm]
      simp [part,PacketAction.residual,identity,pile,tile,tmul_apply,hy]
    simp [part,PacketAction.residual,attach,hq,identity,pile,tmul_apply]

set_option maxHeartbeats 4000000 in
theorem decoded (i : Fin N) (hb : 0 ≤ β) :
    ∃ Δ : Decoder d w,
      operation d w Δ (old d i.val) = error d w Δ (prior d i.val) ∧
      operation d w Δ (target d i) -
        tmul (Int.cast ∘ identity d i) (wire (Small d w) (ZMod p)) =
          error d w Δ (attach d i (d.S i none)) := by
  obtain ⟨Δ,ho,hi⟩ := exact_parts d w i hb
  refine ⟨Δ,sub_eq_zero.mp ((main d w Δ _).trans ho),?_⟩
  exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add'.mp ((main d w Δ _).trans hi))

end
end DecodedAction
end

section
namespace WordSizes
noncomputable section
open Classical Ledger
open Real (log exp)

open ProbeLists MarkedWords

def size (X : Type) := log (Nat.card X)

set_option maxHeartbeats 4000000 in
lemma positive (X : Type) : 0 ≤ size X := Real.log_natCast_nonneg _

set_option maxHeartbeats 4000000 in
lemma upper (X : Type) [Nonempty X] [Finite X] : size X ≤ Nat.card X := by
  have h := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.card_pos (α:=X)))
  unfold size
  linarith

set_option maxHeartbeats 4000000 in
lemma pair (X Y : Type) [Nonempty X] [Nonempty Y] [Finite X] [Finite Y] :
    size (X × Y) = size X + size Y := by
  rw [size,Nat.card_prod,Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

set_option maxHeartbeats 4000000 in
lemma power (n : ℕ) (X : Type) [Finite X] : size (Fin n → X) = n * size X := by
  let := Fintype.ofFinite X
  simp only [size,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Real.log_pow]

set_option maxHeartbeats 4000000 in
lemma unif {D X : Type} [Fintype D] [Fintype X] [Nonempty D] [Nonempty X]
    {f : D → X} (h : UniformLists.Uniform f) : size X ≤ size D := by
  have hd := Fintype.card_pos (α:=D)
  simp only [size,Nat.card_eq_fintype_card]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hd (UniformLists.divides h))

variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {m j : ℕ}

def denom := 1 + size d.U + size d.W + log d.d
def overhead (b : Type) [Fintype b] (N n : ℕ) :=
  (N:ℝ) + Fintype.card b + 2 + 4*n

set_option maxHeartbeats 4000000 in
lemma den_lower : 1 ≤ denom d := by
  unfold denom
  linarith [positive d.U,positive d.W,Real.log_natCast_nonneg d.d]

set_option maxHeartbeats 4000000 in
lemma single (hN : 0 < N) :
    size (Cell d) ≤ overhead b N n * denom d := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have : NeZero d.d := ⟨d.dp.ne'⟩
  have hx := unif (uniformL d)
  have hy := unif (uniformR d)
  have hd : size (Column d) = n * log d.d := by
    rw [Column,power]
    simp [size]
  have hi : size (Fin N) ≤ (N:ℝ) := by simpa using upper (Fin N)
  have hb : size (Option b) ≤ (Fintype.card b:ℝ)+1 := by
    simpa [Nat.card_eq_fintype_card] using upper (Option b)
  simp only [Cell,ListArrays.Index,ListArrays.Tile,Tag,pair]
  have hh := den_lower d
  have h1 := mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ N + (Fintype.card b:ℝ) + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_left
    (show log d.d ≤ denom d by unfold denom;linarith [positive d.U,positive d.W])
    (show (0:ℝ) ≤ 4 * n by positivity)
  unfold overhead denom at *
  linarith only [hx,hy,hd,hi,hb,h1,h2,Real.log_natCast_nonneg d.d]

def total (b : Type) [Fintype b] (N n m : ℕ) :=
  (m:ℝ) * (1 + overhead b N n)

set_option maxHeartbeats 4000000 in
lemma format (hN : 0 < N) (hj : 0 < j) (hm : j ≤ m) :
    size (Space (Cell d) j) ≤ total b N n m * denom d := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  have : NeZero d.d := ⟨d.dp.ne'⟩
  have hl : size (Fin j) ≤ (j:ℝ) := by simpa using upper (Fin j)
  rw [Space,pair,power]
  have hu : (j:ℝ) ≤ m := by exact_mod_cast hm
  have hx := (mul_le_mul_of_nonneg_right hu (positive (Cell d))).trans
    (mul_le_mul_of_nonneg_left (single d hN) (Nat.cast_nonneg m))
  unfold total
  linarith only [hl,hu,hx,mul_le_mul_of_nonneg_left (den_lower d) (Nat.cast_nonneg m)]

def threshold (b : Type) [Fintype b] (N n m : ℕ) (ζ : ℝ) :=
  max (Fintype.card b : ℝ) ((8 + 4*total b N n m)/ζ)

set_option maxHeartbeats 4000000 in
lemma high (hz : 0 < ζ) (i : Fin N) (hv : threshold b N n m ζ ≤ v) :
    (Fintype.card b:ℝ) ≤ d.H i ∧ 8 ≤ ζ*d.H i ∧
    ∀ j : ℕ, 0 < j → j ≤ m → (Fintype.card (Space (Cell d) j):ℝ) ≤ exp (ζ*d.H i/4) := by
  have hN := i.isLt
  have hn : 0 < N := (Nat.zero_le i.val).trans_lt hN
  have ht : 0 ≤ total b N n m := by unfold total overhead;positivity
  have h := d.tall i
  change v*(1+log (Fintype.card d.U)+log (Fintype.card d.W)+log d.d) ≤ d.H i at h
  have hs : v*denom d ≤ d.H i := by simpa only [denom,size,Nat.card_eq_fintype_card] using h
  have hd := den_lower d
  have hv' := max_le_iff.mp hv
  have hp := (div_le_iff₀ hz).mp hv'.2
  have hy : 0 ≤ v := (Nat.cast_nonneg _).trans hv'.1
  have hb : (Fintype.card b:ℝ) ≤ d.H i :=
    hv'.1.trans ((le_mul_of_one_le_right hy hd).trans hs)
  have hu : (8+4*total b N n m) * denom d ≤ ζ*d.H i :=
    le_trans (mul_le_mul_of_nonneg_right hp (zero_le_one.trans hd))
      (by linarith only [mul_le_mul_of_nonneg_left hs hz.le])
  refine ⟨hb,by linarith [mul_nonneg ht (show 0 ≤ denom d by linarith)],?_⟩
  intro j hj hm
  have : NeZero j := ⟨hj.ne'⟩
  have : NeZero N := ⟨hn.ne'⟩
  have : NeZero d.d := ⟨d.dp.ne'⟩
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  have hf := format d hn hj hm
  rw [size,Nat.card_eq_fintype_card] at hf
  linarith only [hf,hd,hu]

end
end WordSizes
end
