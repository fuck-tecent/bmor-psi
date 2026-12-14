import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Closure
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Library

open Finset
open scoped Classical
namespace Vizing13Inter

def bijTest (full : ℕ) (T : Matrix) :=
  (allBits full 13 fun i => anyBits 13 (T i)) &&&
   allBits full 13 fun i => allBits full 13 fun j =>
    if i = j then full else negBits full (anyBits 13 fun x => T i x &&& T j x)

def rotated (T N : Matrix) : Matrix := fun i j =>
  anyBits 13 fun x => T i x &&& anyBits 13 fun y => T j y &&& N x y

theorem bij_realized {h full : ℕ} {T : Matrix} (hf : full.testBit h = true)
    (hp : (bijTest full T).testBit h = true) :
    ∃ e : Equiv.Perm V, ∀ i x : V, (T i x).testBit h = true ↔ e i = x := by
  rw [bijTest,and_bit,allBits_bit hf,allBits_bit hf] at hp
  have ht (i : V) : ∃ x : V, (T i x).testBit h = true := by
    obtain ⟨x,hx,he⟩ := anyBits_bit.mp (hp.1 i i.isLt)
    exact ⟨⟨x,hx⟩,he⟩
  choose f hft using ht
  have uniq (i j x : V) (hi : (T i x).testBit h = true) (hj : (T j x).testBit h = true) :
      i = j := by
    have hc := (allBits_bit hf).mp (hp.2 _ i.isLt) _ j.isLt
    split at hc
    · exact Fin.ext (by assumption)
    · exact ((negBits_bit hf).mp hc (anyBits_bit.mpr ⟨x,x.isLt,and_bit.mpr ⟨hi,hj⟩⟩)).elim
  have hinj : Function.Injective f := by
    intro i j he
    apply uniq i j (f j) _ (hft j)
    rw [← he]
    exact hft i
  have hbij := (Finite.injective_iff_bijective).mp hinj
  refine ⟨Equiv.ofBijective f hbij, fun i x => ?_⟩
  change _ ↔ f i = x
  constructor
  · intro hx
    obtain ⟨j,rfl⟩ := hbij.2 x
    exact congrArg f (uniq i j _ hx (hft j))
  · rintro rfl
    exact hft i

theorem rotate_sound {G : SimpleGraph V} {T N : Matrix} {h full : ℕ}
    (hf : full.testBit h = true) (hp : (bijTest full T).testBit h = true)
    (hn : Encodes G N h) : ∃ e : Equiv.Perm V, Encodes (relabel G e) (rotated T N) h := by
  obtain ⟨e,he⟩ := bij_realized hf hp
  refine ⟨e,fun i j => ?_⟩
  rw [cvr_relabel,rotated,anyBits_bit]
  constructor
  · rintro ⟨x,hx,ht⟩
    rw [and_bit,anyBits_bit] at ht
    obtain ⟨hix,y,hy,hjy⟩ := ht
    rw [and_bit] at hjy
    rw [(he i ⟨x,hx⟩).mp hix,(he j ⟨y,hy⟩).mp hjy.1]
    exact (hn ⟨x,hx⟩ ⟨y,hy⟩).mp hjy.2
  · intro ha
    exact ⟨e i,(e i).isLt,and_bit.mpr ⟨(he i _).mpr rfl,anyBits_bit.mpr
      ⟨e j,(e j).isLt,and_bit.mpr ⟨(he j _).mpr rfl,(hn _ _).mpr ha⟩⟩⟩⟩

def eqMatrix (full : ℕ) (A : Matrix) (R : Code) : ℕ :=
  allBits full 13 fun x => allBits full 13 fun y =>
    if (atC R x).testBit y then A x y else negBits full (A x y)

def anyMatch (full : ℕ) (A : Matrix) : List Code → ℕ
  | [] => 0
  | R::rs => eqMatrix full A R ||| anyMatch full A rs

theorem anyMatch_sound {G : SimpleGraph V} {A : Matrix} {h full : ℕ}
    (hf : full.testBit h = true) (hA : Encodes G A h)
    (S : List Code) (hs : WonAll S) (hh : (anyMatch full A S).testBit h = true) :
    Transfer G := by
  induction S with
  | nil => simp [anyMatch] at hh
  | cons R rs ih =>
    rw [anyMatch,or_bit] at hh
    rcases hh with hr|hr
    · apply hs R (List.mem_cons_self ..) G
      intro i j
      rw [← hA]
      rw [eqMatrix,allBits_bit hf] at hr
      have hej := (allBits_bit hf).mp (hr i i.isLt) _ j.isLt
      split at hej
      · exact iff_of_true (by assumption) hej
      · exact iff_of_false (by assumption) ((negBits_bit hf).mp hej)
    · exact ih (fun t ht => hs _ (List.mem_cons_of_mem _ ht)) hr

def finalTest (D : Deck) (T : Matrix) : Bool :=
  let full := ones D.width
  let N := matrixStore (lowMatrix 4 11 full D.cols)
  let P := matrixStore T
  (bijTest full P == full) && (anyMatch full (matrixStore (rotated P N)) library == full)

theorem final_sound {D : Deck} {T : Matrix} (hcov : Covered 4 11 D) (h : finalTest D T = true)
    (G : SimpleGraph V) (hg : Good G) (hn : Normal G 4) : Transfer G := by
  obtain ⟨i,hi,hC⟩ := hcov G hg hn
  simp only [finalTest,matrixStore_eq,Bool.and_eq_true,beq_iff_eq] at h
  have hm := hC.encodes hn hi
  have hp := (congrArg (fun n : ℕ => n.testBit i) h.1).trans hi
  obtain ⟨e,ha⟩ := rotate_sound hi hp hm
  exact transfer_relabel e (anyMatch_sound hi ha library all_won
    ((congrArg (fun n : ℕ => n.testBit i) h.2).trans hi))

end Vizing13Inter
