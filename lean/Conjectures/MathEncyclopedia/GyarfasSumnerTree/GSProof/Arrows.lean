import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Lists

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

 

structure Frame {W : Type} (T : SimpleGraph W) (a : ℕ) where
  g : Graph
  free : ¬ T ⊴ g.G
  γ : g.V → ℕ
  proper : ∀ x y, g.G.Adj x y → γ x ≠ γ y
  lower : ∀ x, {k | ∃ y, g.G.Adj x y ∧ γ y = k ∧ k < γ x}.ncard ≤ a
  D : g.V → g.V → Prop
  rule : ∀ {x y}, D x y ↔ g.G.Adj x y ∧ γ x < γ y ∧
    ∀ z, g.G.Adj z y → γ z < γ y → γ x ≤ γ z

namespace Frame
variable {W : Type} {T : SimpleGraph W} {a : ℕ} (f : Frame T a)

def H : SimpleGraph f.g.V where
  Adj x y := f.D x y ∨ f.D y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    intro x h
    exact ((f.rule.mp (h.elim id id)).1.ne rfl)

def dir (e : Bool) (x y : f.g.V) := if e then f.D x y else f.D y x

def sparse (e : Bool) (Y : Set f.g.V) (β : ℕ → ℕ) : Prop :=
  ∀ C ⊆ Y, ∀ t : ℕ, χ f.H {x | x ∈ Y ∧ x ∉ C ∧
    1 ≤ {y | y ∈ C ∧ f.dir e x y}.ncard ∧ {y | y ∈ C ∧ f.dir e x y}.ncard ≤ t} ≤ β t
end Frame

 
def ProfileBound {W : Type} (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∀ β : ℕ → ℕ, ∃ n, ∀ f : Frame T a, ∀ Y, (∀ e, f.sparse e Y β) → χ f.H Y ≤ n

 
def Arrow18 {W : Type} (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∀ (e : Bool) (f : ℕ → Frame T a) (X : ∀ i, Set (f i).g.V),
    (∀ i, i < χ (f i).H (X i)) → ∃ β : ℕ → ℕ, ∀ m,
      ∃ i, ∃ Y ⊆ X i, m < χ (f i).H Y ∧ (f i).sparse e Y β


namespace Frame
variable {W : Type} {T : SimpleGraph W} {a : ℕ} (f : Frame T a)

 
theorem arrowSub : f.H ≤ f.g.G := by
  intro x y h
  rcases h with h|h
  · exact (f.rule.mp h).1
  · exact (f.rule.mp h).1.symm

theorem dir_symm (e : Bool) (x y : f.g.V) : f.dir (!e) x y ↔ f.dir e y x := by
  cases e <;> simp [dir]

theorem adj_iff_dir (e : Bool) (x y : f.g.V) :
    f.H.Adj x y ↔ f.dir e x y ∨ f.dir e y x := by
  cases e <;> simp [dir,H,or_comm]

 
theorem inducedPath {n : ℕ} (p : Fin (n+1) → f.g.V)
    (step : ∀ i j : Fin (n+1), i.val+1 = j.val → f.D (p i) (p j)) :
    Function.Injective p ∧ ∀ i j : Fin (n+1), i < j →
      (f.g.G.Adj (p i) (p j) ↔ i.val+1 = j.val) := by
  have inc : StrictMono (fun i => f.γ (p i)) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => (f.rule.mp (step i.castSucc i.succ rfl)).2.1
  refine ⟨fun i j h => inc.injective (congrArg f.γ h),?_⟩
  intro i j lt
  refine ⟨fun he => ?_,fun e => (f.rule.mp (step _ _ e)).1⟩
  let k : Fin (n+1) := ⟨j.val-1,by omega⟩
  have prev : k.val+1 = j.val := by dsimp [k]; omega
  have le := (f.rule.mp (step k j prev)).2.2 _ he (inc lt)
  have : ¬ i < k := fun h => le.not_gt (inc h)
  omega

 
def smaller (x : f.g.V) : Set ℕ :=
  {i | ∃ y, f.g.G.Adj x y ∧ f.γ y = i ∧ i < f.γ x}

theorem finite_smaller (x : f.g.V) : (f.smaller x).Finite := by
  apply (Set.finite_range f.γ).subset
  rintro i ⟨y,_,he,_⟩
  exact ⟨y,he⟩

 

theorem clique : f.g.G.cliqueNum ≤ a+1 := by
  classical
  obtain ⟨s,hs⟩ := f.g.G.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  by_cases hn : s.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨x,hx,high⟩ := s.exists_max_image f.γ hn
  have inj : Set.InjOn f.γ (↑(s.erase x) : Set f.g.V) := by
    intro y hy z hz he
    exact by_contra fun ne => f.proper _ _
      (hs.isClique (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hz).2 ne) he
  have sub : (↑((s.erase x).image f.γ) : Set ℕ) ⊆ f.smaller x := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hy
    have e := hs.isClique hx hy ne.symm
    exact ⟨y,e,rfl,lt_of_le_of_ne (high y hy) (f.proper _ _ e.symm)⟩
  have h := (Set.ncard_le_ncard sub (f.finite_smaller x)).trans (f.lower x)
  rw [Set.ncard_coe_finset,Finset.card_image_of_injOn inj,Finset.card_erase_of_mem hx] at h
  omega

theorem hClique : f.H.cliqueNum ≤ a+1 :=
  (clique_iff _ _).mpr (((clique_iff _ _).mp f.clique).anti f.arrowSub)

 
theorem missesLeast {X : Set f.g.V} (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ f.H.Adj x y)
    (x : X) (hne : (f.smaller x).Nonempty) :
    ∃ i ∈ f.smaller x, ∀ y ∈ X, f.g.G.Adj x y → f.γ y ≠ i := by
  classical
  let i := Nat.find hne
  refine ⟨i,Nat.find_spec hne,?_⟩
  intro y hy adj eq
  have hi := Nat.find_spec hne
  obtain ⟨_,_,_,lt⟩ := hi
  have lt' : f.γ y < f.γ x := eq.symm ▸ lt
  apply ind x x.property y hy
  right
  apply f.rule.mpr
  refine ⟨adj.symm,lt',?_⟩
  intro z hz hz'
  rw [eq]
  exact Nat.find_min' hne ⟨z,hz.symm,rfl,hz'⟩

theorem lowerInClass {X : Set f.g.V} (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ f.H.Adj x y)
    (x : X) :
    {i | ∃ y : X, (f.g.G.induce X).Adj x y ∧ f.γ y = i ∧ i < f.γ x}.ncard ≤ a-1 := by
  let S := {i | ∃ y : X, (f.g.G.induce X).Adj x y ∧ f.γ y = i ∧ i < f.γ x}
  have sub : S ⊆ f.smaller x := by
    rintro i ⟨y,he,hc,hi⟩
    exact ⟨y,he,hc,hi⟩
  change S.ncard ≤ _
  by_cases hn : (f.smaller x).Nonempty
  · obtain ⟨i,hi,miss⟩ := f.missesLeast ind x hn
    have strict : S ⊂ f.smaller x := by
      refine ⟨sub,fun he => ?_⟩
      obtain ⟨y,ha,hc,_⟩ := he hi
      exact miss y y.property ha hc
    have := (Set.ncard_lt_ncard strict (f.finite_smaller x)).trans_le (f.lower x)
    omega
  · have e : S = ∅ := Set.eq_empty_of_forall_notMem (fun _ hs => hn ⟨_,sub hs⟩)
    simp [e]

theorem sparse_restrict {e : Bool} {Y Z : Set f.g.V} {β δ : ℕ → ℕ}
    (s : f.sparse e Y β) (sub : Z ⊆ Y) (le : ∀ t, β t ≤ δ t) :
    f.sparse e Z δ := by
  intro C hc t
  apply le_trans _ ((s C (hc.trans sub) t).trans (le t))
  apply chi_mono
  exact fun x hx => ⟨sub hx.1,hx.2⟩

end Frame

variable {W : Type} {T : SimpleGraph W} {a : ℕ}

 

theorem bothSparse (thinning : Arrow18 T a) (profile : ProfileBound T a) :
    ∃ n : ℕ, ∀ f : Frame T a, χ f.H Set.univ ≤ n := by
  classical
  by_contra! large
  choose f big using large
  obtain ⟨β,hβ⟩ := thinning true f (fun _ => Set.univ) big
  choose j X _ hx s using hβ
  obtain ⟨δ,hδ⟩ := thinning false (fun i => f (j i)) X hx
  obtain ⟨m,hm⟩ := profile (fun t => max (β t) (δ t))
  obtain ⟨i,Y,sub,high,s'⟩ := hδ m
  apply high.not_ge
  apply hm (f (j i)) Y
  intro e
  cases e with
  | false =>
    exact (f (j i)).sparse_restrict s' (Set.Subset.refl _) (fun _ => le_max_right _ _)
  | true =>
    exact (f (j i)).sparse_restrict (s i) sub (fun _ => le_max_left _ _)

 
def ColourLevel (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∃ n, ∀ f : Frame T a, f.g.G.Colorable n

theorem colourZero (T : SimpleGraph W) : ColourLevel T 0 := by
  refine ⟨1,fun f => ⟨Coloring.mk (fun _ => 0) ?_⟩⟩
  have zero (x y : f.g.V) (adj : f.g.G.Adj x y) (lt : f.γ y < f.γ x) : False := by
    have h : (f.smaller x).Nonempty := ⟨f.γ y,y,adj,rfl,lt⟩
    exact (f.lower x).not_gt ((Set.ncard_pos (f.finite_smaller x)).mpr h)
  intro x y adj
  rcases lt_or_gt_of_ne (f.proper _ _ adj) with h|h
  · exact (zero y x adj.symm h).elim
  · exact (zero x y adj h).elim

 

theorem colourSucc (prev : ColourLevel T a)
    (bound : ∃ c : ℕ, ∀ f : Frame T (a+1), χ f.H Set.univ ≤ c) :
    ColourLevel T (a+1) := by
  classical
  obtain ⟨n,hn⟩ := prev
  obtain ⟨c,hc⟩ := bound
  refine ⟨c*n,?_⟩
  intro f
  obtain ⟨p,hp,proper⟩ := (chi_le _ _ _).mp (hc f)
  let X := fun i => {x | p x = i}
  have small (i : ℕ) : χ f.g.G (X i) ≤ n := by
    have ind (x) (hx : x ∈ X i) (y) (hy : y ∈ X i) (h : f.H.Adj x y) : False :=
      proper _ trivial _ trivial h (Eq.trans hx (Eq.symm hy))
    let γ := fun x : X i => f.γ x
    let G := f.g.G.induce (X i)
    let F : Frame T a := ⟨f.g.sub (X i),
      fun e => f.free (e.trans (subContained _ _)),γ,fun (x y : X i) e => f.proper x y e,
      fun x => f.lowerInClass ind x,
      fun x y => G.Adj x y ∧ γ x < γ y ∧ ∀ z, G.Adj z y → γ z < γ y → γ x ≤ γ z,
      Iff.rfl⟩
    exact (chi_le _ _ _).mpr ((paint_iff _ _ _).mpr (hn F))
  apply (chi_univ _ _).mp
  have th := chi_cover f.g.G (Finset.range c) X n (fun i _ => small i)
  rw [Finset.card_range] at th
  apply le_trans _ th
  exact chi_mono _ fun x _ => ⟨p x,Finset.mem_range.mpr (hp x trivial),rfl⟩

theorem ordered17 (thinning : ∀ a, 0 < a → Arrow18 T a)
    (profile : ∀ a, 0 < a → ProfileBound T a) : Ordered17 T := by
  have all : ∀ a, ColourLevel T a := by
    intro a
    induction a with
    | zero => exact colourZero T
    | succ a ih =>
      exact colourSucc ih
        (bothSparse (thinning _ (Nat.succ_pos _)) (profile _ (Nat.succ_pos _)))
  intro a
  obtain ⟨n,hn⟩ := all a
  refine ⟨n,?_⟩
  intro g free γ proper lower
  exact hn ⟨g,free,γ,proper,lower,
    fun x y => g.G.Adj x y ∧ γ x < γ y ∧ ∀ z, g.G.Adj z y → γ z < γ y → γ x ≤ γ z,
    Iff.rfl⟩

theorem lists_of_profiles [Finite W] (tree : T.IsTree)
    (thinning : ∀ a, 0 < a → Arrow18 T a)
    (profile : ∀ a, 0 < a → ProfileBound T a) : ListBound T :=
  lemma3 tree (ordered17 thinning profile)

end GS
