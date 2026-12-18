import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Profiles
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Thinning

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Profiles
open SimpleGraph Thinning

variable {W : Type} {T : SimpleGraph W} {a : ℕ} {f : Frame T a}
    {e : Bool} {l m n : ℕ}

def Uniform (z : Layers f e l m n) (cov test : Bool) : Prop :=
  (∀ i j, i < j → j < n → z.hit i j = cov) ∧
  ∀ i j k r, i < j → j < k → k < r → r < n → ∀ x ∈ z.A r, (Test f e z.g i j k r x ↔ test = true)

theorem restrict {N : ℕ} (z : Layers f e l m N) (q : ℕ → ℕ) (ord : StrictMono q)
    (sub : ∀ i, i < n → q i < N) :
    ∃ w : Layers f e l m n, w.A = z.A ∘ q ∧ w.g = (fun i j => z.g (q i) (q j)) ∧
      w.hit = (fun i j => z.hit (q i) (q j)) :=
  ⟨⟨z.A ∘ q,fun i j => z.g (q i) (q j),fun i j => z.R (q i) (q j),fun i j => z.hit (q i) (q j),
    fun i h => z.exists_pt _ (sub i h),
    fun _ j ij jn => z.apart _ _ (ord ij) (sub j jn),
    fun _ j ij jn => z.enough _ _ (ord ij) (sub j jn),
    fun _ j ij jn => z.sub _ _ (ord ij) (sub j jn),
    fun _ _ k ij jk kn => z.avoid _ _ _ (ord ij) (ord jk) (sub k kn),
    fun _ j ij jn => z.covered _ _ (ord ij) (sub j jn),
    fun _ j ij jn => z.uncovered _ _ (ord ij) (sub j jn),
    fun _ _ _ r ij jk kr rn => z.stable _ _ _ _ (ord ij) (ord jk) (ord kr) (sub r rn)⟩,
    rfl,rfl,rfl⟩

theorem enumerate (S : Finset ℕ) (hn : n ≤ S.card) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ i, i < n → q i ∈ S := by
  let f := S.orderEmbOfFin (rfl : S.card = S.card)
  let q := fun i => if h : i < S.card then f ⟨i,h⟩ else S.sup id + i + 1
  have mem (i : ℕ) (h : i < S.card) : q i ∈ S := by
    simp [q,h,f]
  refine ⟨q,strictMono_nat_of_lt_succ ?_,fun i hi => mem i (hi.trans_le hn)⟩
  intro i
  by_cases h : i+1 < S.card
  · have hi : i < S.card := by omega
    simp only [q,dite_eq_left h,dite_eq_left hi]
    exact f.strictMono (by simp)
  by_cases hi : i < S.card
  · have b : q i ≤ S.sup id := Finset.le_sup (f := id) (mem i hi)
    rw [show q (i+1) = S.sup id + (i+1) + 1 from dite_eq_right h]
    omega
  simp [q,h,hi]

theorem homogeneous (n : ℕ) : ∃ N, ∀ {f : Frame T a} {e l m},
    Layers f e l m N → ∃ w : Layers f e l m n, ∃ c t, Uniform w c t := by
  classical
  obtain ⟨N,hN⟩ := allLengths (C := Bool) 4 n
  refine ⟨N,?_⟩
  intro f e l m z
  let color : List ℕ → Bool
    | [i,j] => z.hit i j
    | [i,j,k,r] => decide (∀ x ∈ z.A r, Test f e z.g i j k r x)
    | _ => false
  obtain ⟨S,sub,num,h⟩ := hN (Finset.range N) (by simp) color
  obtain ⟨q,ord,mem⟩ := enumerate S num
  have small (i) (hi : i < n) := Finset.mem_range.mp (sub (mem i hi))
  obtain ⟨w,ha,hg,hh⟩ := restrict z q ord small
  obtain ⟨c,hc⟩ := h 2 (by decide)
  obtain ⟨t,ht⟩ := h 4 (by decide)
  refine ⟨w,c,t,?_,?_⟩
  · intro i j ij jn
    rw [hh]
    exact hc [q i,q j] rfl ⟨by simp [ord ij],by simp [mem i (ij.trans jn),mem j jn]⟩
  · intro i j k r ij jk kr rn x hx
    have h4 := ht [q i,q j,q k,q r] rfl ⟨by
      simp [ord ij,ord jk,ord kr,ord (ij.trans jk),ord (jk.trans kr),ord (ij.trans (jk.trans kr))],
      by simp [mem i (by omega),mem j (by omega),mem k (by omega),mem r rn]⟩
    rw [ha] at hx
    rw [← h4,hg]
    simp only [color, decide_eq_true_eq]
    exact ⟨fun a y hy => (z.stable _ _ _ _ (ord ij) (ord jk) (ord kr) (small r rn) x hx y hy).mp a,
      fun a => a x hx⟩

 

def NoLayers (T : SimpleGraph W) (a : ℕ) (cov : Bool) : Prop :=
  ∀ l, ∃ m n, ∀ (f : Frame T a) e (w : Layers f e l m n) t, ¬ Uniform w cov t

theorem profile (short : ∃ l h, Short T a l h) (no : ∀ c, NoLayers T a c) :
    ProfileBound T a := by
  intro β
  by_contra fail
  obtain ⟨l,h,sh⟩ := short
  obtain ⟨P,p,e,b,inc,large,ctrl,lim⟩ := maximal (bound_family fail) sh
  obtain ⟨m₁,n₁,h₁⟩ := no true l
  obtain ⟨m₂,n₂,h₂⟩ := no false l
  obtain ⟨N,hN⟩ := homogeneous (T := T) (a := a) (max n₁ n₂)
  obtain ⟨f,Y,Z,z,_,_,_⟩ := build inc large lim ctrl (max m₁ m₂) N 0
  obtain ⟨w,c,t,hu⟩ := hN z
  have down {m n} (hm : m ≤ max m₁ m₂) (hn : n ≤ max n₁ n₂) :
      ∃ v : Layers f e l m n, Uniform v c t := by
    refine ⟨⟨w.A,w.g,w.R,w.hit,fun i hi => w.exists_pt i (hi.trans_le hn),
      fun i j ij jn => w.apart i j ij (jn.trans_le hn),
      fun i j ij jn x hx => hm.trans (w.enough i j ij (jn.trans_le hn) x hx),
      fun i j ij jn => w.sub i j ij (jn.trans_le hn),
      fun i j k ij jk kn => w.avoid i j k ij jk (kn.trans_le hn),
      fun i j ij jn => w.covered i j ij (jn.trans_le hn),
      fun i j ij jn => w.uncovered i j ij (jn.trans_le hn),
      fun i j k r ij jk kr rn => w.stable i j k r ij jk kr (rn.trans_le hn)⟩,
      fun i j ij jn => hu.1 i j ij (jn.trans_le hn),
      fun i j k r ij jk kr rn => hu.2 i j k r ij jk kr (rn.trans_le hn)⟩
  cases c
  · obtain ⟨v,hv⟩ := down (le_max_right _ _) (le_max_right _ _)
    exact h₂ f e v t hv
  · obtain ⟨v,hv⟩ := down (le_max_left _ _) (le_max_left _ _)
    exact h₁ f e v t hv

end GS.Profiles
