import Conjectures.ListEdgeColouring.RigidObstructionReduction
import Conjectures.ListEdgeColouring.FlexibleObstructionReduction
import Conjectures.ListEdgeColouring.OfflineParentConnector
import Conjectures.ListEdgeColouring.RouteZeroCoreUpgrades

set_option maxHeartbeats 1300000 in

theorem Conjectures.ListEdgeColouring.UpgradedCoreConditionalEliminator : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E -> Sym2 V),
    let A : Type:=Finset E
    let B : Type:=E -> Finset ℕ
    let C : Type:=E -> ℕ
    let Be : Prop:=∀ e, ¬ (ends e).IsDiag
    let H : E→E→Prop:=fun e f=>e ≠ f /\ ∃ v, v ∈ ends e /\ v ∈ ends f
    let N : A→C→Prop:=fun S c=>∀ e ∈ S, ∀ f ∈ S, H e f -> c e ≠ c f
    let Ag : A→B→C→Prop:=fun S L c=>N S c /\ ∀ e ∈ S, c e ∈ L e
    let Ac : A→B→Prop:=fun S L=>∃ c, Ag S L c
    let O : A→ℕ→Prop:=fun S k=>∃ c, N S c /\ (S.image c).card ≤ k
    let Af : A→ℕ→B→Prop:=fun S k L=>∀ e ∈ S, (L e).card = k
    let Az : ℕ:=sInf {m : ℕ | ∃ c : C, N Finset.univ c /\ ∀ e, c e < m}
    let M : A→B→Finset ℕ:=fun S L=>S.biUnion L
    let G : A→B→ℕ→A:=fun S L a=>S.filter (fun e=>a ∈ L e)
    let P : A→C→ℕ→A:=fun S c a=>S.filter (fun e=>c e = a)
    let Q : A→E→A:=fun S e=>S.filter (H e)
    let X : A→B→ℕ→ℕ→Prop:=fun S L a b=>¬ G S L a ⊆ G S L b /\ ¬ G S L b ⊆ G S L a
    let Aa : A→B→ℕ→ℕ→A:=fun S L a b=>G S L a ∩ G S L b
    let U : A→B→ℕ→ℕ→A:=fun S L a b=>G S L a \ G S L b
    let Ap : A→B→ℕ→ℕ→Prop:=fun S L a b=>∃ m : ℕ, 2 ≤ m /\ Even m /\ ∃ f : ℕ -> E, Set.InjOn f (Set.Iic m) /\ f 0 ∈ U S L a b /\ f m ∈ U S L b a /\ (∀ i, 0 < i -> i < m -> f i ∈ Aa S L a b) /\ (∀ i < m, H (f i) (f (i+1))) /\ (∀ i ≤ m, ∀ j ≤ m, i ≠ j -> i % 2 = j % 2 -> ¬ H (f i) (f j))
    let K : A→B→E→C→Prop:=fun S L e c=>e ∈ S /\ Ag (S.erase e) L c
    let W : A→C→E→ℕ→A:=fun S c e a=>(Q S e).filter (fun f=>c f = a)
    let Ab : C→E→ℕ→C:=fun c e a=>Function.update c e a
    let Ae : A→A→Prop:=fun T D=>D ⊆ T /\ ∀ e ∈ D, ∀ f ∈ T, H e f -> f ∈ D
    let Ba : A→B→Prop:=fun S L=>∀ a ∈ M S L, ∀ b ∈ M S L, (Aa S L a b).Nonempty
    let Aq : A→B→Prop:=fun S L=>∀ a b, X S L a b -> Ap S L a b
    let Am : A→B→Prop:=fun S L=>∃ a b e g f, e ∈ U S L a b /\ f ∈ U S L b a /\ g ∈ Aa S L a b /\ H e g /\ H g f /\ ¬ H e f
    let At : A→B→Finset (ℕ × ℕ):=fun S L=>((M S L) ×ˢ (M S L)).filter (fun z=>X S L z.1 z.2)
    let As : A→ℕ→B→Prop:=fun S k L=>(M S L).card * ((M S L).card-1) + 2*(At S L).card ≤ S.card*k*(k-1)
    let Au : A→B→Prop:=fun S L=>∀ a b, a ≠ b -> (G S L b).card ≤ (G S L a).card -> ∀ T, Ae (G S L a ∪ G S L b) T -> (T ∩ G S L b).card ≤ (T ∩ G S L a).card
    let J : A→B→E→C→E→C→Prop:=fun S L e c f d=>K S L e c /\ c f ∈ L e /\ W S c e (c f) = {f} /\ d = Ab c e (c f)
    let Ai : A→E→C→E→C→Prop:=fun S e c f d=>∀ a : ℕ, (P (S.erase e) c a).card = (P (S.erase f) d a).card
    let Bu : A→B→ℕ→(ℕ→E)→(ℕ→C)→Prop:=fun S L m p z=>(∀ i ≤ m, K S L (p i) (z i)) /\ (∀ i < m, J S L (p i) (z i) (p (i+1)) (z (i+1))) /\ ∀ i, i+2 ≤ m -> p i ≠ p (i+2)
    let Bn : A→B→ℕ→(ℕ→E)→(ℕ→C)→Prop:=fun S L m p z=>Bu S L m p z /\ 3 ≤ m /\ p m = p 0 /\ Set.InjOn p (Set.Iio m)
    let Bf : A→B→Prop:=fun S L=>∃ (m : ℕ) (p : ℕ -> E) (z : ℕ -> C), Bn S L m p z /\ Ai S (p 0) (z 0) (p 0) (z m) /\ (∀ i, 0 < i -> i+1 < m -> z m (p i) = z 0 (p (i+1))) /\ z m (p (m-1)) = z 0 (p 1) /\ (∀ i, 0 < i -> i < m -> z m (p i) ≠ z 0 (p i)) /\ z 0 (p 1) ∈ L (p 0) ∩ L (p 1) ∩ L (p (m-1))
    let An : A→ℕ→B→Prop:=fun S k L=>2 ≤ k /\ O S k /\ Af S k L /\ (∀ a, (G S L a).card + k ≤ S.card) /\ S.card*k ≤ (M S L).card*(S.card-k)
    let Ay : A→ℕ→B→Prop:=fun S k L=>Ba S L /\ Au S L /\ Aq S L /\ (∃ a b, X S L a b) /\ k < (M S L).card /\ (¬ Am S L -> As S k L)
    let Al : A→ℕ→B→Prop:=fun S k L=>An S k L /\ Ay S k L /\ Bf S L
    let R : A→B→E→C→Finset ℕ:=fun S L e c=>(L e).filter (fun a=>(W S c e a).card = 1)
    let Br : A→V→A:=fun S v=>S.filter (fun e=>v ∈ ends e)
    let Bh : A→E→A:=fun S e=>S.filter (fun f=>ends f = ends e)
    let Ax : A→ℕ→E→Prop:=fun S k e=>(Bh S e).card = 1 /\ ∀ v ∈ ends e, (Br S v).card = k
    let Bl : A→ℕ→Prop:=fun S k=>∀ e ∈ S, Ax S k e
    let Y : A→Prop:=fun D=>∀ e ∈ D, ∀ f ∈ D, ¬ H e f
    let Bp : A→ℕ→A→Prop:=fun S k D=>D ⊆ S /\ Y D /\ O (S \ D) (k-1) /\ ∀ F ⊆ S, Y F -> O (S \ F) (k-1) -> D.card ≤ F.card
    let Bk : A→E→E→Prop:=fun T=>Relation.ReflTransGen (fun e f=>e ∈ T /\ f ∈ T /\ H e f)
    let Bb : A→ℕ→A→Prop:=fun S k D=>Bp S k D /\ 2 ≤ D.card /\ ∀ c, N (S \ D) c -> ((S \ D).image c).card ≤ k-1 -> ∀ a ∈ (S \ D).image c, (∀ e ∈ D, ∃ f ∈ S \ D, c f = a /\ H e f) /\ ∀ T, Ae (D ∪ P (S \ D) c a) T -> (D ∩ T).card ≤ (P (S \ D) c a ∩ T).card
    let Av : A→ℕ→B→A→Prop:=fun S k L D=>D.card = 2 -> ∀ e ∈ D, ∀ f ∈ S \ D, ∀ c, N (S \ D) c -> ((S \ D).image c).card ≤ k-1 -> (∀ g ∈ S \ D, c g = c f -> H e g -> g = f) -> (∀ h ∈ D.erase e, ¬ H f h) -> ∀ h ∈ D.erase e, Disjoint (L f) (L h)
    let Bt : A→ℕ→B→Prop:=fun S k L=>∀ T ⊆ S, O (S \ T) (k-2) -> ∀ c a b, a ≠ b -> N T c -> (∀ e ∈ T, c e = a \/ c e = b) -> ∃ e ∈ T, ∃ f ∈ T, Bk T e f /\ c e ∉ L e /\ Equiv.swap a b (c f) ∉ L f
    let Bm : A→B→Prop:=fun S L=>∀ e c, K S L e c -> (R S L e c).card = 2
    let Ar : A→B→Prop:=fun S L=>∀ e c f d g b, J S L e c f d -> J S L f d g b -> e ≠ g -> L e = L f \/ L f = L g
    let Aw : A→ℕ→Prop:=fun S k=>∀ D ⊆ S, Y D -> O (S \ D) (k-1) -> (∀ e ∈ S, ∀ v ∈ ends e, ∃! f, f ∈ D /\ v ∈ ends f) /\ k*D.card = S.card
    let Bg : A→ℕ→B→Prop:=fun S k L=>Bt S k L /\ ∃ D, Bb S k D /\ Av S k L D /\ ∀ a, ∃ e ∈ D, a ∉ L e
    let Bs : A→ℕ→B→Prop:=fun S k L=>Bm S L /\ Bl S k /\ Aw S k /\ (¬ Am S L -> Ar S L)
    let Bj : A→B→Prop:=fun S L=>∀ e ∈ S, ∀ b ∈ L e, ∀ a : ℕ, a ∉ L e -> (G S L b).card ≤ (G S L a).card -> ∃ c, K S L e c /\ W S c e a = ∅
    let Bd : A→B→E→C→E→Prop:=fun S L e c f=>∀ b ∈ L f, b ≠ c f -> ∃ g ∈ S.erase e, H f g /\ c g = b
    let Z : A→B→E→C→A:=fun S L e c=>(Q S e).filter (fun f=>Bd S L e c f /\ c f ∈ L e)
    let Bc : A→ℕ→B→Prop:=fun S k L=>∀ e c, K S L e c -> L e = (Z S L e c).image c /\ k ≤ (Z S L e c).card /\ ∀ f ∈ Z S L e c, k ≤ (Q S f).card
    let Ak : A→B→E→C→A:=fun S L e c=>(Q S e).filter (fun f=>c f ∈ L e)
    let Bi : A→B→E→C→Prop:=fun S L e c=>K S L e c /\ 3 ≤ (R S L e c).card /\ ∀ f d, K S L f d -> (R S L f d).card ≤ (R S L e c).card
    let Bq : A→B→E→C→Prop:=fun S L e c=>∀ f d, J S L e c f d -> (Ak S L e c).card ≤ (Ak (S.erase e) L f c).card + 1
    let Ah : A→B→E→C→V→E→E→Prop:=fun S L e c u f g=>f ≠ g /\ u ∈ ends e /\ u ∈ ends f /\ u ∈ ends g /\ J S L e c f (Ab c e (c f)) /\ J S L e c g (Ab c e (c g))
    let Bo : A→B→E→C→E→E→Prop:=fun S L e c f g=>∃ d b a, J S L e c f d /\ J S L f d g b /\ J S L g b e a /\ K S L e a /\ a f = c g /\ a g = c f /\ Ai S e c e a
    let Aj : A→B→E→C→V→E→E→Prop:=fun S L e c u f g=>c g ∉ L f \/ ∃ h ∈ S.erase e, h ≠ g /\ H f h /\ c h = c g /\ u ∉ ends h
    let Ao : A→B→Prop:=fun S L=>∃ e c, Bi S L e c /\ Bq S L e c /\ (∃ u f g, Ah S L e c u f g) /\ ∀ u f g, Ah S L e c u f g -> Bo S L e c f g \/ Aj S L e c u f g \/ Aj S L e c u g f
    let Ad : A→Prop:=fun S=>∃ p : V -> Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v -> p u ≠ p v
    (Be →
      (∀ S k L, 3 ≤ k -> ¬ Ad S -> 9 ≤ S.card -> Al S k L -> Bg S k L -> Bs S k L -> Ac S L) →
      (∀ S k L, 3 ≤ k -> ¬ Ad S -> 5 ≤ S.card -> Al S k L -> Bj S L -> Bc S k L -> Ao S L -> Ac S L) →
      ∀ L, Af Finset.univ Az L -> Ac Finset.univ L)) := by
  classical
  intro V E inst ends A B C Be H N Ag Ac O Af Az M G P Q X Aa U Ap K W Ab Ae Ba Aq Am At As Au J Ai Bu
    Bn Bf An Ay Al R Br Bh Ax Bl Y Bp Bk Bb Av Bt Bm Ar Aw Bg Bs Bj Bd Z Bc Ak Bi Bq Ah Bo Aj Ao Ad
    loop rigid flexible
  apply Conjectures.ListEdgeColouring.OfflineParentConnector V E ends loop
  · intro S k L core hard
    obtain ⟨⟨hk,nb,_,_⟩,strong⟩ :=
      Conjectures.ListEdgeColouring.RouteZeroCoreUpgrades V E ends loop S k L core
    have size := (strong hard).2.2.2
    exact Conjectures.ListEdgeColouring.RigidObstructionReduction V E ends loop S k L core hard
      (rigid S k L hk nb size)
  · intro S k L core loose
    obtain ⟨⟨hk,nb,size,_⟩,_⟩ :=
      Conjectures.ListEdgeColouring.RouteZeroCoreUpgrades V E ends loop S k L core
    exact Conjectures.ListEdgeColouring.FlexibleObstructionReduction V E ends loop S k L core loose
      (flexible S k L hk nb size)
