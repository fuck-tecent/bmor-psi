import Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo
import Conjectures.ListEdgeColouring.GalvinBipartiteMultigraphs
import Conjectures.ListEdgeColouring.CompleteFourThreeList
import Conjectures.ListEdgeColouring.LeastFailureSelection
import Conjectures.ListEdgeColouring.RouteZeroCoreUpgrades

set_option maxHeartbeats 900000 in

theorem Conjectures.ListEdgeColouring.GalvinAndCoreEndpoint : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    let Joint : SetE → Lists → Prop := fun S L => ∀ a ∈ Pot S L, ∀ b ∈ Pot S L, (Shared S L a b).Nonempty
    let BridgeAll : SetE → Lists → Prop := fun S L => ∀ a b, Cmp S L a b → Bridge S L a b
    let ShortLink : SetE → Lists → Prop := fun S L => ∃ a b e g f, e ∈ Only S L a b ∧ f ∈ Only S L b a ∧ g ∈ Shared S L a b ∧ Adj e g ∧ Adj g f ∧ ¬ Adj e f
    let Cross : SetE → Lists → Finset (ℕ × ℕ) := fun S L => ((Pot S L) ×ˢ (Pot S L)).filter (fun z => Cmp S L z.1 z.2)
    let Count : SetE → ℕ → Lists → Prop := fun S k L => (Pot S L).card * ((Pot S L).card-1) + 2*(Cross S L).card ≤ S.card*k*(k-1)
    let Dominates : SetE → Lists → Prop := fun S L => ∀ a b, a ≠ b → (Supp S L b).card ≤ (Supp S L a).card → ∀ T, Closed (Supp S L a ∪ Supp S L b) T → (T ∩ Supp S L b).card ≤ (T ∩ Supp S L a).card
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Hist : SetE → E → Color → E → Color → Prop := fun S e c f d => ∀ a : ℕ, (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Ring : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => Walk S L m p z ∧ 3 ≤ m ∧ p m = p 0 ∧ Set.InjOn p (Set.Iio m)
    let Orbit : SetE → Lists → Prop := fun S L => ∃ (m : ℕ) (p : ℕ → E) (z : ℕ → Color), Ring S L m p z ∧ Hist S (p 0) (z 0) (p 0) (z m) ∧ (∀ i, 0 < i → i+1 < m → z m (p i) = z 0 (p (i+1))) ∧ z m (p (m-1)) = z 0 (p 1) ∧ (∀ i, 0 < i → i < m → z m (p i) ≠ z 0 (p i)) ∧ z 0 (p 1) ∈ L (p 0) ∩ L (p 1) ∩ L (p (m-1))
    let Basic : SetE → ℕ → Lists → Prop := fun S k L => 2 ≤ k ∧ Plain S k ∧ Exact S k L ∧ (∀ a, (Supp S L a).card + k ≤ S.card) ∧ S.card*k ≤ (Pot S L).card*(S.card-k)
    let Geo : SetE → ℕ → Lists → Prop := fun S k L => Joint S L ∧ Dominates S L ∧ BridgeAll S L ∧ (∃ a b, Cmp S L a b) ∧ k < (Pot S L).card ∧ (¬ ShortLink S L → Count S k L)
    let Screen : SetE → ℕ → Lists → Prop := fun S k L => Basic S k L ∧ Geo S k L ∧ Orbit S L
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let Reg : SetE → ℕ → Prop := fun S k => ∀ e ∈ S, Full S k e
    let Rigid : SetE → Lists → Prop := fun S L => ∀ e c, Near S L e c → (Moves S L e c).card = 2
    let Bip : SetE → Prop := fun S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
    (Loop →
      (∀ S k L, Bip S → Exact S k L → (Plain S k ∨ DegBound S k) → Sol S L) ∧
      (∀ S k L, (k ≤ 2 ∨ DegBound S 2) → Plain S k → Exact S k L → Sol S L) ∧
      (∀ S L, Reg S 3 → (S.biUnion (fun e => (ends e).toFinset)).card = 4 → Exact S 3 L → Sol S L) ∧
      ((∃ S0 k0 L0, Bad S0 k0 L0) →
        ∃ S k L, Core S k L ∧ 3 ≤ k ∧ ¬ Bip S ∧ 5 ≤ S.card ∧ Screen S k L ∧
          (Rigid S L → Reg S k ∧ 6 ≤ (S.biUnion (fun e => (ends e).toFinset)).card ∧ 9 ≤ S.card)))) := by
  classical
  intro V E inst ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Pot Supp Energy
    First Best Core Class Link Cmp Shared Only Bridge Near Block Shift Closed Joint BridgeAll
    ShortLink Cross Count Dominates Slide Hist Walk Ring Orbit Basic Geo Screen Moves Star
    DegBound Par Full Reg Rigid Bip loop
  have small := Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo V E ends loop
  refine ⟨Conjectures.ListEdgeColouring.GalvinBipartiteMultigraphs V E ends loop,?_,
    Conjectures.ListEdgeColouring.CompleteFourThreeList V E ends loop,?_⟩
  · intro S k L h
    exact h.elim (small.1 S k L) (small.2 S k L)
  · intro bad
    obtain ⟨S,k,L,core⟩ := Conjectures.ListEdgeColouring.LeastFailureSelection V E ends bad
    obtain ⟨⟨hk,nb,size,screen⟩,tight⟩ :=
      Conjectures.ListEdgeColouring.RouteZeroCoreUpgrades V E ends loop S k L core
    refine ⟨S,k,L,core,hk,nb,size,screen,?_⟩
    intro rigid
    obtain ⟨reg,vs,_,es⟩ := tight rigid
    exact ⟨reg,vs,es⟩
