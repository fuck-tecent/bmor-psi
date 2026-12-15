import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.ScaledExpansion
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkReady

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangSieveSbbSameBandPairLowerPremise/MarkFourier.lean
The Fourier mask calculation and splitting off a single coordinate are adapted to arbitrary signs and path lengths. -/
/- Adapted under Apache-2.0 from @nnzphy, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangSieveS3SingleMarkUpperPremise/Feasible.lean
Permutation pullback for labeled lists. -/

noncomputable section
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (mass Grid cost Bounded Length)
open scoped Classical
namespace Compressed

variable {r k D : ℕ} {A P : Finset ℕ} {B : ℝ}

private theorem perm_pull {α : Type*} {v : α → ℝ} {xs : List α} {a b : List ℝ} (h : a.Perm b) (hv : xs.map v = a) :
    ∃ ys, xs.Perm ys ∧ ys.map v = b := by
  induction h generalizing xs with
  | nil =>
    have he : xs = [] := by simpa using hv
    exact ⟨xs,List.Perm.refl _,hv⟩
  | cons z h ih =>
    cases xs with
    | nil => simp at hv
    | cons a xs =>
      simp only [List.map_cons,List.cons.injEq] at hv
      obtain ⟨ys,hp,he⟩ := ih hv.2
      exact ⟨a::ys,hp.cons a,by rw [List.map_cons,hv.1,he]⟩
  | swap x y l =>
    cases xs with
    | nil => simp at hv
    | cons a xs =>
      cases xs with
      | nil => simp at hv
      | cons b xs =>
        simp only [List.map_cons,List.cons.injEq] at hv
        exact ⟨b::a::xs,List.Perm.swap _ _ _,by simp only [List.map_cons,hv.1,hv.2.1,hv.2.2]⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨ys,hp,he⟩ := ih₁ hv
    obtain ⟨zs,hq,hh⟩ := ih₂ he
    exact ⟨zs,hp.trans hq,hh⟩


private theorem packed_pull {l : List ℝ} {m : ℕ} {v : Fin m → ℝ} {ν : ℝ}
    (hp : Packed id l ν) (he : (List.finRange m).map v = l) :
    Packed v (List.finRange m) ν := by
  obtain ⟨q,w,d,hp,hz⟩ := hp
  obtain ⟨ys,hy,h⟩ := perm_pull hp he
  obtain ⟨u,d',rfl,h₁,h₂⟩ := List.map_eq_append_iff.mp h
  obtain ⟨q',w',rfl,h₃,h₄⟩ := List.map_eq_append_iff.mp h₁
  refine ⟨q',w',d',hy,?_⟩
  rw [← h₂,← h₃,← h₄] at hz
  simpa [mass] using hz

private theorem sum_cons (A : Finset ℕ) (T : Fin r → Finset ℕ)
    (F : (Fin (r+1) → ℕ) → ℂ) :
    (∑ x ∈ Fintype.piFinset (Fin.cons A T), F x) =
      ∑ p ∈ A, ∑ x ∈ Fintype.piFinset T, F (Fin.cons p x) := by
  let pair := fun z : ℕ × (Fin r → ℕ) => F (Fin.cons z.1 z.2)
  rw [← sum_product A (Fintype.piFinset T) pair]
  refine sum_bij' (fun x _ => (x 0, Fin.tail x)) (fun z _ => Fin.cons z.1 z.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h := Fintype.mem_piFinset.mp hx
    exact mem_product.mpr ⟨by simpa using h 0, Fintype.mem_piFinset.mpr fun i => by
      simpa [Fin.tail] using h i.succ⟩
  · intro z hz
    have h := mem_product.mp hz
    refine Fintype.mem_piFinset.mpr ?_
    intro i
    cases i using Fin.cases with
    | zero => simpa using h.1
    | succ i => simpa using Fintype.mem_piFinset.mp h.2 i
  · exact fun x _ => Fin.cons_self_tail x
  · intro z _
    simp
  · intro x _
    simp [pair]

def picked (S : Finset ℕ) (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n ∈ S ∧ n ≠ 0 then f n else 0, by simp⟩

theorem picked_apply (S : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) :
    picked S f n = if n ∈ S ∧ n ≠ 0 then f n else 0 := rfl


def PrimeRow (k : ℕ) (x : ℝ) (p : ℕ) : Prop :=
  Nat.Prime p ∧ p ∉ r3Primes (2^k) ∧ (p:ℝ) ≤ (2^k:ℝ)^x ∧
    (0.99999*x) * Real.log (2^k:ℝ) ≤ Real.log (p:ℝ)

def Matrix (k r : ℕ) (P : Finset ℕ) (l : List ℝ) (c : ℕ → ℂ) : Prop :=
  ∃ (v : Fin l.length → ℝ) (S : Fin l.length → Finset ℕ)
    (w : Grid k r → ℂ) (g : Grid k r → Fin l.length → ArithmeticFunction ℂ),
    (List.finRange l.length).map v = l ∧
    (∀ i p, p ∈ S i → p ∈ P ∧ PrimeRow k (v i) p) ∧
    (8 * ∑ a, ‖w a‖) ≤ cost k r ∧
    (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ S i)) ∧
    (∀ x ∈ Fintype.piFinset S, (∑ a, w a * ∏ i, g a i (x i)) ≠ 0 → Function.Injective x) ∧
    ∀ n, c n = ∑ x ∈ Fintype.piFinset S,
      (∑ a, w a * ∏ i, g a i (x i)) * (if n = ∏ i, x i then 1 else 0)

variable {l : List ℝ} {c : ℕ → ℂ}

lemma Matrix.expand {ν : ℝ} {J : ℕ} {seed : ArithmeticFunction ℂ}
    (h : Matrix k r P l c) (hp : Packed id l ν) (hν : ν ≤ 0.3345) (hJ : l.length+1 ≤ J)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed) :
    BB.WinPack.Expansion k J ν
      (fun n => (∑ e ∈ n.divisors, seed e * c (n/e)).re) (cost k r) := by
  obtain ⟨v,S,w,g,he,hS,hw,hg,hsq,hc⟩ := h
  obtain ⟨q,b,d,hu,hz⟩ := packed_pull hp he
  exact (BB.WinPack.relative_expansion w g hν hJ hu hz hs hl
    (S:=S) (fun i p h => (hS i p h).2) hg hsq hc).transfer hw (fun _ => rfl)

def extra (A : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ A, if p ∣ n then c (n/p) else 0

set_option maxHeartbeats 800000 in
lemma Matrix.cons (h : Matrix k r P l c)
    (ha : ∀ p ∈ A, PrimeRow k B p) (hd : Disjoint A P) :
    Matrix k r (A ∪ P) (B::l) (extra A c) := by
  obtain ⟨v,S,w,g,he,hS,hw,hg,hsq,hc⟩ := h
  let g' (a : Grid k r) : Fin (l.length+1) → ArithmeticFunction ℂ :=
    Fin.cons (picked A (fun _ => 1)) (g a)
  have hv (a : Grid k r) (p : ℕ) (hp : p ∈ A) (x : Fin l.length → ℕ) :
      (∏ i, g' a i ((Fin.cons p x : Fin (l.length+1) → ℕ) i)) = ∏ i, g a i (x i) := by
    simp only [Fin.prod_univ_succ,g',Fin.cons_zero,Fin.cons_succ,picked_apply,
      ite_eq_left (And.intro hp (ha p hp).1.ne_zero),one_mul]
  unfold Matrix
  rw [List.length_cons]
  refine ⟨Fin.cons B v,Fin.cons A S,w,g',?_,?_,hw,?_,?_,?_⟩
  · simp [List.finRange_succ,Function.comp_def,he]
  · intro i p hp
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero] at hp ⊢
      exact ⟨mem_union_left _ hp,ha _ hp⟩
    | succ i =>
      simp only [Fin.cons_succ] at hp ⊢
      exact ⟨mem_union_right _ (hS i p hp).1,(hS i p hp).2⟩
  · intro a i n
    cases i using Fin.cases with
    | zero =>
      simp only [g',Fin.cons_zero,picked_apply]
      split
      · rename_i h
        exact ⟨by simp, fun _ => h.1⟩
      exact ⟨by simp,fun h => False.elim (h rfl)⟩
    | succ i => simpa only [g',Fin.cons_succ] using hg a i n
  · intro x hx hn
    have h := Fintype.mem_piFinset.mp hx
    have hp : x 0 ∈ A := by simpa using h 0
    have ht : Fin.tail x ∈ Fintype.piFinset S := Fintype.mem_piFinset.mpr
      fun i => by simpa [Fin.tail] using h i.succ
    have hpr (a : Grid k r) : (∏ i, g' a i (x i)) = ∏ i, g a i (Fin.tail x i) := by
      simpa only [Fin.cons_self_tail] using hv a _ hp (Fin.tail x)
    simp only [hpr] at hn
    have hi : Function.Injective (Fin.cons (x 0) (Fin.tail x)) := by
      refine Fin.cons_injective_iff.mpr ⟨?_,hsq _ ht hn⟩
      rintro ⟨i,hi⟩
      exact disjoint_left.mp hd hp (hi ▸ (hS i _ (Fintype.mem_piFinset.mp ht i)).1)
    rwa [Fin.cons_self_tail] at hi
  · intro n
    rw [extra,sum_cons]
    refine sum_congr rfl fun p hp => ?_
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd,hc]
      refine sum_congr rfl fun x _ => ?_
      have hm : (n / p = ∏ i, x i) ↔ n = p * ∏ i, x i := by
        rw [Nat.div_eq_iff_eq_mul_left (ha p hp).1.pos hd, mul_comm _ p]
      simp only [hv _ _ hp,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,hm]
    · rw [ite_eq_right hd]
      symm
      refine sum_eq_zero fun x _ => ?_
      simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
      rw [ite_eq_right (show n ≠ p * ∏ i, x i from fun h => hd ⟨_,h⟩),mul_zero]

end Compressed
