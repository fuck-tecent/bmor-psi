import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source017

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open Finset SimpleGraph
namespace Graph189FourCut
def Range (k n : ℕ) : Prop :=
  ((26 : ℤ) ≤ k ∧ 6 * (k : ℤ) ≤ (n : ℤ) + 10) ∨
  ((33 : ℤ) ≤ k ∧ 6 * (k : ℤ) ≤ (n : ℤ) + 19)
def ExtendedRange (k n Δ : ℕ) : Prop := Range k n ∨
  (31 ≤ k ∧ k≤32 ∧ 6*k ≤ n+19 ∧ Δ ≤ Graph189FourDegreeTable.maxDeg k)
theorem extended_floor {k n Δ : ℕ} (h : ExtendedRange k n Δ) : 26 ≤ k ∧ 6*k ≤ n+19 := by
  rcases h with (⟨_,_⟩|⟨_,_⟩)|⟨_,_,_,_⟩ <;> omega
theorem large_population {k x y d : ℤ} (hk : 0 < k) (hd : 0 ≤ d)
    (margin : 3*d < 2*k) (total : 6*k-d ≤ x+y) (orient : x ≤ y)
    (product : x*y ≤ x*k+4*k*k) : 4*k < y := by
  by_contra! hy
  have yk : 0 ≤ y-k := by omega
  have right : 0 ≤ y-(3*k-d) := by omega
  have first := mul_nonneg (show 0 ≤ x-(6*k-d-y) by omega) yk
  have second := mul_nonneg (show 0 ≤ 4*k-y by omega) right
  have strict := mul_pos hk (show 0 < 2*k-3*d by omega)
  nlinarith
theorem population_bounds {k n x y : ℤ}
    (region : (26 ≤ k ∧ 6*k ≤ n+10) ∨ (36 ≤ k ∧ 6*k ≤ n+19))
    (nonneg : 0 ≤ x) (total : n-5 ≤ x+y) (orient : x ≤ y)
    (product : x*y ≤ x*k+4*k*k)
    (charged : x*y+4*x ≤ x*k+4*k*k+4*k) :
    4*k < y ∧ 16*k-44+x < 4*y ∧ (x ≤ k → 12*k-12+x < 3*y) := by
  have hk : 0 < k := by rcases region with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have big : 4*k < y := by
    rcases region with ⟨_,_⟩|⟨_,_⟩
    · exact large_population (d:=15) hk (by decide) (by omega) (by omega) orient product
    · by_cases boundary : k = 36
      · subst k
        by_contra! upper
        have first := mul_nonneg (show 0 ≤ x-(192-y) by omega) (show 0 ≤ y-32 by omega)
        have second := mul_nonneg (show 0 ≤ 144-y by omega) (show 0 ≤ y-80 by omega)
        nlinarith
      · exact large_population (d:=24) hk (by decide) (by omega) (by omega) orient product
  have extra := mul_nonneg nonneg (show 0 ≤ y-(4*k+1) by omega)
  have small : 3*x < 4*k := by
    by_contra! fail
    have m := mul_nonneg (show 0 ≤ 3*x-4*k by omega) (le_of_lt hk)
    nlinarith
  refine ⟨big, ?_, ?_⟩
  · rcases region with ⟨_,_⟩|⟨_,_⟩
    · omega
    · by_cases eq : k = 37
      · subst k
        have : x ≤ 48 := by nlinarith
        omega
      · omega
  · intro xk
    rcases region with ⟨_,_⟩|⟨_,_⟩ <;> omega
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
theorem two_common_extended (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (minimum : S.card = G.vertexConnectivity) (four : S.card = 4)
    (cap : EvenBound G)
    (orient : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ≤
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    (region : ExtendedRange G.secondSmallestDegree (Fintype.card V) G.maxDegree) :
    S.card*G.secondSmallestDegree < (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ∧
    (S.card+1)*G.secondSmallestDegree+S.card+1 < Fintype.card V ∧
    2 ≤ (S.filter (fun i => ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → G.Adj a i)).card := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  let C := S.filter (fun i => ∀ a ∈ A, k ≤ G.degree a → G.Adj a i)
  have cs : C ⊆ S := filter_subset _ _
  have sm (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have cp (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm] using cap v
  have total := Graph189MinimumQuotas.high_population_lower cut
  have prod := cut.high_product hc sm cap
  have debited := Graph189CrossBoundaryProduct.high_product cut hc sm cap
  change X.card*Y.card+X.card*S.card ≤ X.card*k+S.card*(k*k)+S.card*k at debited
  change X.card*Y.card ≤ X.card*k+S.card*(k*k) at prod
  change (Fintype.card V : ℤ)-S.card-1 ≤ (X.card:ℤ)+Y.card at total
  rw [four] at prod total debited
  have prodZ : (X.card:ℤ)*Y.card ≤ X.card*k+4*((k:ℤ)*k) := by exact_mod_cast prod
  have debitZ : (X.card:ℤ)*Y.card+X.card*4 ≤ X.card*k+4*((k:ℤ)*k)+4*k := by exact_mod_cast debited
  have bounds : 4*(k:ℤ) < Y.card ∧ 16*(k:ℤ)-44+X.card<4*Y.card ∧
      ((X.card:ℤ) ≤ k → 12*(k:ℤ)-12+X.card<3*Y.card) := by
    rcases region with historical|⟨lo,hi,order,mx⟩
    · by_cases old : ((26:ℤ) ≤ k ∧ 6*(k:ℤ)≤(Fintype.card V:ℤ)+10) ∨
          ((36:ℤ) ≤ k ∧ 6*(k:ℤ)≤(Fintype.card V:ℤ)+19)
      · exact population_bounds old (by positivity) (by omega) (by exact_mod_cast orient)
          (by nlinarith) (by nlinarith)
      · change ((26:ℤ) ≤ k ∧ 6*(k:ℤ)≤(Fintype.card V:ℤ)+10) ∨
            ((33:ℤ) ≤ k ∧ 6*(k:ℤ)≤(Fintype.card V:ℤ)+19) at historical
        have special := Graph189FourCutSaturationFacts.quotas hc cut minimum four cap
          (by change 33 ≤ k; omega) (by change k≤35; omega)
          (by change 6*k ≤ Fintype.card V+19; omega) orient
        change 4*k < Y.card ∧ 16*k+X.card<4*Y.card+44 ∧ (X.card ≤ k → 12*k+X.card<3*Y.card+12) at special
        omega
    · have special := Graph189FourDegreeFacts.quotas hc cut minimum four cap lo hi mx order orient
      change 4*k < Y.card ∧ 16*k+X.card<4*Y.card+44 ∧ (X.card ≤ k → 12*k+X.card<3*Y.card+12) at special
      omega
  obtain ⟨large,noPrivate,noResidual⟩ := bounds
  have big : S.card*k < Y.card := by rw [four]; exact_mod_cast large
  have room : (S.card+1)*k+S.card+1 < Fintype.card V := by
    rw [four]
    have h := extended_floor region
    dsimp only [k]
    omega
  refine ⟨big,room,?_⟩
  change 2 ≤ C.card
  have contact (i : V) (hi : i ∈ S) := Graph189HighLabel.all_labels_in_order_range hc cut deletion sm cp
    (big.trans_le (card_le_card (show Y ⊆ B from filter_subset _ _))) room hi
  have debit (a : V) (ha : a ∈ A) := Graph189BoundaryDebit.even_quota hc cut sm cp (Y:=Y) (filter_subset _ _) ha
  have common (a : V) (ha : a ∈ A) (ah : k ≤ G.degree a) (j : V) (jc : j ∈ C) :=
    (mem_filter.mp jc).2 a ha ah
  have missing {j : V} (js : j ∈ S) : j ∉ C ↔ ∃ y ∈ X, ¬G.Adj y j := by
    constructor
    · intro miss
      by_contra! all
      exact miss (mem_filter.mpr ⟨js,fun a ha ah => all a (mem_filter.mpr ⟨ha,ah⟩)⟩)
    · rintro ⟨a,ha,miss⟩ jc
      exact miss (common a (mem_filter.mp ha).1 (mem_filter.mp ha).2 j jc)
  have part := card_sdiff_add_card_eq_card cs
  rcases Graph189CutFamilies.singleton_or_two_missing hc cut sm deletion cap big room with singles|few
  · have privatePorts (a : V) (ha : a ∈ A) (ah : k ≤ G.degree a) :
        (Graph189PortLabels.support G S a \ C).card ≤ 1 := by
      have eq : (Graph189PortLabels.support G S a \ C) =
          (Graph189PortLabels.support G S a).filter (fun i => ∃ y ∈ X, ¬G.Adj y i) := by
        ext i
        constructor
        · intro h
          obtain ⟨hi,nc⟩ := mem_sdiff.mp h
          exact mem_filter.mpr ⟨hi,(missing (mem_filter.mp hi).1).mp nc⟩
        · intro h
          obtain ⟨hi,miss⟩ := mem_filter.mp h
          exact mem_sdiff.mpr ⟨hi,(missing (mem_filter.mp hi).1).mpr miss⟩
      rw [eq]
      exact singles a (mem_filter.mpr ⟨ha,ah⟩)
    by_contra! thin
    by_cases empty : C = ∅
    · have one (a : V) (ha : a ∈ A) (ah : k ≤ G.degree a) := privatePorts a ha ah
      simp only [empty,sdiff_empty] at one
      have q := Graph189PrivateQuota.private_from_residual hc cut cp contact one debit
      change ((X.card:ℤ)+Y.card)*S.card ≤ ((S.card:ℤ)*k-S.card*((S.card:ℤ)-1)+X.card+1)*S.card+X.card at q
      rw [four] at q
      omega
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      have cc : C.card=1 := by omega
      have dd : (S \ C).card=3 := by omega
      obtain ⟨i,ic⟩ := card_pos.mp pos
      obtain ⟨b,hb,bi⟩ := (cut.contacts_of_minimum sm (cs ic)).2
      have xk := Graph189PortDifference.common_label_capacity hc cut (X:=X) (filter_subset _ _)
        (fun a ha => common a (mem_filter.mp ha).1 (mem_filter.mp ha).2 i ic) hb bi cp
      have contradiction := noResidual (by exact_mod_cast xk)
      have q := Graph189PrivateQuota.residual_singleton_quota hc cut C cs (card_pos.mp (by omega)) cp
        (fun j hj => contact j (mem_sdiff.mp hj).1) common privatePorts debit
      change ((X.card:ℤ)+Y.card)*((S \ C).card:ℤ) ≤ ((S.card:ℤ)*k-((S \ C).card:ℤ)*(((S \ C).card:ℤ)-1)+X.card+C.card+1)*((S \ C).card:ℤ)+X.card at q
      rw [four,cc,dd] at q
      omega
  · have eq : (S \ C) = S.filter (fun i => ∃ y ∈ X, ¬G.Adj y i) := by
      ext i
      constructor
      · intro h
        obtain ⟨hi,nc⟩ := mem_sdiff.mp h
        exact mem_filter.mpr ⟨hi,(missing hi).mp nc⟩
      · intro h
        obtain ⟨hi,miss⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨hi,(missing hi).mpr miss⟩
    change (S.filter (fun i => ∃ y ∈ X, ¬G.Adj y i)).card ≤ 2 at few
    rw [← eq] at few
    omega
end Graph189FourCut
end

section
open Finset SimpleGraph
namespace Graph189FourCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem exclude_extended (hc : G.Connected) (cap : EvenBound G)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (four : G.vertexConnectivity=4)
    (region : ExtendedRange G.secondSmallestDegree (Fintype.card V) G.maxDegree) : False := by
  classical
  let k := G.secondSmallestDegree
  let H (P : Finset V) := P.filter (fun v => k ≤ G.degree v)
  let core (P T : Finset V) := T.filter (fun i => ∀ a ∈ P, k ≤ G.degree a → G.Adj a i)
  have floor := extended_floor region
  have bigOrder : 4*k+5 ≤ Fintype.card V := by
    dsimp only [k]; omega
  have hk26 : 26 ≤ k := by
    dsimp only [k]; omega
  have room : G.vertexConnectivity < Fintype.card V-1 := by omega
  have uniform {W F T : Finset V} (cut : Graph189CutSides.CutSides G W F T)
      (eq : T.card = G.vertexConnectivity) (small : (H W).card ≤ (H F).card) :
      2 ≤ (core W T).card :=
    (two_common_extended hc cut deletion eq (eq.trans four) cap small region).2.2
  have allTwo (W F T : Finset V) (cut : Graph189CutSides.CutSides G W F T)
      (eq : T.card = G.vertexConnectivity) (small : (H W).card ≤ (H F).card)
      (y : V) (yw : y ∈ W) (yh : k ≤ G.degree y) : 2 ≤ (T.filter (G.Adj y)).card := by
    have sub : core W T ⊆ T.filter (G.Adj y) := by
      intro i hi
      obtain ⟨it,common⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨it,common y yw yh⟩
    have sz := uniform cut eq small
    have b := card_le_card sub
    omega
  obtain ⟨U,F,S,minimum,sides⟩ := Graph189GraphPopulation.minimum_sides (G:=G) room
  have select : ∃ A B : Finset V, Graph189CutSides.CutSides G A B S ∧ (H A).card ≤ (H B).card := by
    rcases le_total (H U).card (H F).card with h | h
    · exact ⟨U,F,sides,h⟩
    · exact ⟨F,U,sides.swap,h⟩
  obtain ⟨A,B,cut,orient⟩ := select
  let C := core A S
  have cs : C ⊆ S := filter_subset _ _
  have c2 : 2 ≤ C.card := uniform cut minimum orient
  have ns : S.card=4 := minimum.trans four
  have ss : 2 ≤ S.card := by omega
  have small (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have common (a : V) (aa : a ∈ A) (ah : k ≤ G.degree a) (j : V) (jc : j ∈ C) :=
    (mem_filter.mp jc).2 a aa ah
  obtain ⟨big,order,_⟩ := two_common_extended hc cut deletion minimum ns cap orient region
  have cap' (v : V) : G.distEven v ≤ k+1 := by simpa [k,Nat.add_comm] using cap v
  have contact {j : V} (js : j∈S) : ∃ a∈A, k ≤ G.degree a ∧ G.Adj a j :=
    Graph189HighLabel.all_labels_in_order_range hc cut deletion small cap'
      (big.trans_le (card_le_card (filter_subset _ _))) order js
  obtain ⟨i,ic⟩ := card_pos.mp (show 0 < C.card by omega)
  by_cases full : ∃ a ∈ A, k ≤ G.degree a ∧ ∀ j ∈ S, G.Adj a j
  · obtain ⟨a,aa,ah,whole⟩ := full
    obtain ⟨j,_,b,hb,bh,support,many⟩ := Graph189FullLabelExit.full_exit hc cut cap' ss big aa ah whole
      (cs ic) (fun v va vh => common v va vh i ic)
    exact private_recut hc cut minimum cap (by omega) hb bh support many allTwo
  push Not at full
  have each (j : V) (js : j∈S) : ∃ x∈H A, G.Adj x j := by
    obtain ⟨x,xa,xh,edge⟩ := contact js
    exact ⟨x,mem_filter.mpr ⟨xa,xh⟩,edge⟩
  obtain ⟨a,ax,_⟩ := each i (cs ic)
  have notFull (x : V) (hx : x ∈ H A) : ¬∀ j ∈ S, G.Adj x j := by
    obtain ⟨j,js,lack⟩ := full x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    exact fun all => lack (all j js)
  have two := Graph189MissingLabels.two_residual (show (H A).Nonempty from ⟨a,ax⟩) each
    (fun x hx => common x (mem_filter.mp hx).1 (mem_filter.mp hx).2) notFull
  have part := card_sdiff_add_card_eq_card cs
  have dd : (S \ C).card=2 := by omega
  have cc : C.card=2 := by omega
  have singles (x : V) (xa : x∈A) (xh : k ≤ G.degree x) :
      (Graph189PortLabels.support G S x \ C).card≤1 :=
    Graph189MissingLabels.at_most_one (common x xa xh) (notFull x (mem_filter.mpr ⟨xa,xh⟩)) (by omega)
  have privatePort : ∃ j∈C, ∃ v∈B, k ≤ G.degree v ∧ S.filter (G.Adj v)={j} := by
    by_contra absent
    have bound := Graph189ResidualPrivatePort.absent_bound hc cut C cs two cap'
      (fun j hj => contact (mem_sdiff.mp hj).1) common singles absent
    change 2*(H B).card ≤ (2*(S \ C).card+C.card)*k+(H A).card+(S \ C).card*(C.card+1) at bound
    obtain ⟨v,vb,vi⟩ := (cut.contacts_of_minimum small (cs ic)).2
    have xb := Graph189PortDifference.common_label_capacity hc cut (X:=H A) (filter_subset _ _)
      (fun a ha => common a (mem_filter.mp ha).1 (mem_filter.mp ha).2 i ic) vb vi cap'
    have hk : 6 ≤ k := by dsimp only [k]; omega
    change S.card*k<(H B).card at big
    rw [ns] at big
    rw [dd,cc] at bound
    omega
  obtain ⟨j,jc,v,vb,vh,support⟩ := privatePort
  obtain ⟨t,ts,missing⟩ := full a (mem_filter.mp ax).1 (mem_filter.mp ax).2
  have cnt := Graph189ResidualPrivatePort.missing_label_population cut
    (mem_filter.mp ax).1 (mem_filter.mp ax).2 ts missing
  have many := Graph189CutSides.CutSides.common_label_contacts
    (fun x xa xh => common x xa xh j jc) cnt
  exact private_recut hc cut minimum cap (by omega) vb vh support many allTwo
end Graph189FourCut
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189FourCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_of_31 (hc : G.Connected)
    (cap : MaxEvenBound G)
    (four : G.vertexConnectivity=4) (large : 31 ≤ G.secondSmallestDegree) :
    Traceable G := by
  classical
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have least : G.degree z=G.minDegree := hz.symm
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  by_contra fail
  by_cases near : ∃ a b, ∃ p : (G.induce {v : V | v≠z}).Walk a b,p.IsHamiltonian
  · obtain ⟨a,b,p,hp⟩ := near
    have d4 := Graph189RootedSplice.connectivity_le_degree (G:=G) z
    exact fail (Graph189RootedSplice.traceable_of_hamiltonian_minimum_deletion hc cap
      (by omega) z least (by omega) p hp)
  · obtain ⟨u,ne⟩ := exists_ne z
    have size : G.secondSmallestDegree < Fintype.card V := by
      rcases degree_pair (G:=G) u z ne with h|h
      · exact lt_of_le_of_lt h (G.degree_lt_card_verts u)
      · exact lt_of_le_of_lt h (G.degree_lt_card_verts z)
    have lower := Graph189LowConnectivityLift.minimum_deletion hc z least
      (by omega) (by omega) (by omega) (Or.inr (by omega)) point (by omega) fail near
    rw [four] at lower
    have lowerN : 6*G.secondSmallestDegree ≤ Fintype.card V+19 := by norm_num at lower; omega
    have lowerZ : 6*(G.secondSmallestDegree:ℤ)≤(Fintype.card V:ℤ)+19 := by exact_mod_cast lowerN
    have deletion (u : V) : (G.induce {v : V | v≠u}).Connected := by
      have eq : {v : V | v∉({u} : Finset V)} = {v : V | v≠u} := by
        ext v
        simp
      rw [←eq]
      exact Graph189CutSides.connected_after_smaller_deletion ({u} : Finset V) (by simp [four])
    apply exclude_extended hc (fun v => by simpa only [Nat.add_comm 1] using point v) deletion four
    by_cases previous : 33 ≤ G.secondSmallestDegree
    · exact Or.inl (Or.inr ⟨by exact_mod_cast previous,by omega⟩)
    exact Or.inr ⟨large,by omega,lowerN,
      Graph189FourDegreeWidth.max_degree hc cap fail large (by omega) lowerN⟩
end Graph189FourCut
end

section
namespace Graph189Bipartite
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
omit [Nontrivial V] in
theorem hamiltonian_of_chain (L : List V) (hn : L ≠ []) (hc : L.IsChain G.Adj)
    (hd : L.Nodup) (hlen : L.length = Fintype.card V) :
    Traceable G := by
  let p := Walk.ofSupport L hn hc
  have hs : p.support = L := Walk.support_ofSupport hn hc
  refine ⟨_,_,p,Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨Walk.IsPath.mk' ?_,?_⟩⟩
  · rwa [hs]
  · have he := p.length_support
    rw [hs, hlen] at he
    omega
end Graph189Bipartite
end

section
namespace Graph189LowDegreeTwo
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem LowDegreeTwo_two_edges {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hne : a ≠ c) (hn : ¬ G.Adj a c) : G.dist a c = 2 := by
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  have hp : G.dist a c ≤ 2 := by simpa [p] using G.dist_le p
  have hpos : 0 < G.dist a c := Nat.pos_of_ne_zero
    (fun h => hne (p.reachable.dist_eq_zero_iff.mp h))
  have hone : G.dist a c ≠ 1 := fun h => hn (dist_eq_one_iff_adj.mp h)
  omega
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem LowDegreeTwo_split_two (h : G.Connected) {a c : V} (hd : G.dist a c = 2) :
    ∃ b, G.Adj a b ∧ G.Adj b c := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a c
  rw [hd] at hp
  have h1 := p.adj_getVert_succ (i := 0) (by omega)
  have h2 := p.adj_getVert_succ (i := 1) (by omega)
  rw [Walk.getVert_zero] at h1
  rw [show 1+1 = p.length by omega, Walk.getVert_length] at h2
  exact ⟨p.getVert 1,h1,h2⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem LowDegreeTwo_split_three (h : G.Connected) {a c : V} (hd : G.dist a c = 3) :
    ∃ b, G.dist a b = 2 ∧ G.Adj b c := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a c
  rw [hd] at hp
  let b := p.getVert 2
  have hstep := p.adj_getVert_succ (i := 2) (by omega)
  rw [show 2+1 = p.length by omega, Walk.getVert_length] at hstep
  have hle : G.dist a b ≤ 2 := (G.dist_le (p.take 2)).trans (by simp [Walk.take_length])
  have htri := h.dist_triangle (u := a) (v := b) (w := c)
  rw [hd,dist_eq_one_iff_adj.mpr hstep] at htri
  exact ⟨b,by omega,hstep⟩
theorem layer_bounds (h : G.Connected) (hd : G.diam ≤ 3)
    (hcap : ∀ x, (Finset.univ.filter (fun v => G.dist x v = 2)).card ≤ 2)
    (z : V) (hz : G.degree z = 2) :
    (Finset.univ.filter (fun v => G.dist z v = 2)).card +
        (Finset.univ.filter (fun v => G.dist z v = 3)).card + 3 = Fintype.card V ∧
      (Finset.univ.filter (fun v => G.dist z v = 3)).card ≤ 2 := by
  classical
  have := h.nonempty
  let W := Finset.univ.filter (fun v => G.dist z v = 2)
  let R := Finset.univ.filter (fun v => G.dist z v = 3)
  have hW : W.card ≤ 2 := hcap z
  have hmemW (w : V) : w ∈ W ↔ G.dist z w = 2 := by simp [W]
  have hmemR (r : V) : r ∈ R ↔ G.dist z r = 3 := by simp [R]
  have hR : R.card ≤ 2 := by
    by_contra! hR
    have reachW (r : V) (hr : r ∈ R) : ∃ w ∈ W, G.Adj w r := by
      obtain ⟨w,hw,he⟩ := LowDegreeTwo_split_three h ((hmemR r).mp hr)
      exact ⟨w,(hmemW w).mpr hw,he⟩
    obtain ⟨w,hw,r₁,hr₁,r₂,hr₂,hrne,hw₁,hw₂⟩ :
        ∃ w ∈ W, ∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ G.Adj w r₁ ∧ G.Adj w r₂ := by
      by_contra! hn
      let f (r : V) := if hr : r ∈ R then (reachW r hr).choose else z
      have hf (r : V) (hr : r ∈ R) : f r ∈ W ∧ G.Adj (f r) r := by
        simpa [f,hr] using (reachW r hr).choose_spec
      have hle : R.card ≤ W.card := Finset.card_le_card_of_injOn f
        (fun r hr => (hf r hr).1) (by
          intro r₁ hr₁ r₂ hr₂ he
          by_contra hne
          exact hn _ (hf r₁ hr₁).1 _ hr₁ _ hr₂ hne (hf r₁ hr₁).2
            (he.symm ▸ (hf r₂ hr₂).2))
      omega
    obtain ⟨a,hza,haw⟩ := LowDegreeTwo_split_two h ((hmemW w).mp hw)
    let A := G.neighborFinset z
    have ha : a ∈ A := (G.mem_neighborFinset z a).mpr hza
    have hA : A.card = 2 := hz
    have hnA : 0 < (A.erase a).card := by rw [Finset.card_erase_of_mem ha,hA]; decide
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hnA
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    have hbA : b ∈ A := Finset.mem_of_mem_erase hb
    have hzb := (G.mem_neighborFinset z b).mp hbA
    have hAE : ({a,b} : Finset V) = A := Finset.eq_of_subset_of_card_le
      (by intro x hx; rcases (show x = a ∨ x = b from by simpa using hx) with rfl | rfl
          · exact ha
          · exact hbA)
      (by rw [hA,Finset.card_pair hba.symm])
    let D := Finset.univ.filter (fun r => G.dist a r = 2)
    have hD : D.card ≤ 2 := hcap a
    have from_edge (r : V) (hr : r ∈ R) (y : V) (hay : G.Adj a y) (hyr : G.Adj y r) :
        r ∈ D := by
      have hrd := (hmemR r).mp hr
      have hnadj : ¬ G.Adj a r := by
        intro har
        have htri := h.dist_triangle (u := z) (v := a) (w := r)
        rw [hrd,dist_eq_one_iff_adj.mpr hza,dist_eq_one_iff_adj.mpr har] at htri
        omega
      have hne : a ≠ r := by
        intro he
        rw [← he,dist_eq_one_iff_adj.mpr hza] at hrd
        contradiction
      have hdist := LowDegreeTwo_two_edges hay hyr hne hnadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hdist⟩
    have hDE : ({r₁,r₂} : Finset V) = D := Finset.eq_of_subset_of_card_le
      (by intro r hr; rcases (show r = r₁ ∨ r = r₂ from by simpa using hr) with e | e
          · subst r; exact from_edge r₁ hr₁ w haw hw₁
          · subst r; exact from_edge r₂ hr₂ w haw hw₂)
      (by simpa [Finset.card_pair hrne] using hD)
    have onlyR {x : V} (hx : G.dist a x = 2) : x ∈ R := by
      have hD' : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
      rw [← hDE] at hD'
      rcases (show x = r₁ ∨ x = r₂ from by simpa using hD') with he | he
      · exact he.symm ▸ hr₁
      · exact he.symm ▸ hr₂
    have hab : G.Adj a b := by
      by_contra hn
      have hBR := (hmemR b).mp (onlyR (LowDegreeTwo_two_edges hza.symm hzb hba.symm hn))
      rw [dist_eq_one_iff_adj.mpr hzb] at hBR
      contradiction
    have allW (y : V) (hy : y ∈ W) : G.Adj a y := by
      obtain ⟨u,hzu,huy⟩ := LowDegreeTwo_split_two h ((hmemW y).mp hy)
      have hu : u ∈ A := (G.mem_neighborFinset z u).mpr hzu
      rw [← hAE] at hu
      rcases (show u = a ∨ u = b from by simpa using hu) with rfl | rfl
      · exact huy
      · by_contra hn
        have hy' := (hmemW y).mp hy
        have hne : a ≠ y := by
          intro he
          rw [← he,dist_eq_one_iff_adj.mpr hza] at hy'
          contradiction
        have hyR := (hmemR y).mp (onlyR (LowDegreeTwo_two_edges hab huy hne hn))
        omega
    have hsub : R ⊆ D := by
      intro r hr
      obtain ⟨y,hy,hyr⟩ := reachW r hr
      exact from_edge r hr y (allW y hy) hyr
    exact (Nat.not_lt_of_ge ((Finset.card_le_card hsub).trans hD)) hR
  have hU : Finset.univ = insert z (G.neighborFinset z ∪ W ∪ R) := by
    ext x
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_union,true_iff]
    have hle := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp h) (u := z) (v := x)).trans hd
    have hcases : G.dist z x = 0 ∨ G.dist z x = 1 ∨ G.dist z x = 2 ∨ G.dist z x = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · exact Or.inl (((h.preconnected z x).dist_eq_zero_iff.mp h0).symm)
    · exact Or.inr (Or.inl (Or.inl ((G.mem_neighborFinset z x).mpr (dist_eq_one_iff_adj.mp h1))))
    · exact Or.inr (Or.inl (Or.inr ((hmemW x).mpr h2)))
    · exact Or.inr (Or.inr ((hmemR x).mpr h3))
  have hzNot : z ∉ (G.neighborFinset z ∪ W ∪ R) := by
    simp [hmemW,hmemR]
  have hDisW : Disjoint (G.neighborFinset z) W := by
    refine Finset.disjoint_left.mpr ?_
    intro v hn hw
    have hd₁ := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset z v).mp hn)
    have hd₂ := (hmemW v).mp hw
    omega
  have hDisR : Disjoint (G.neighborFinset z ∪ W) R := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hr
    have hd₃ := (hmemR v).mp hr
    rcases Finset.mem_union.mp hv with ha | hw
    · have hd₁ := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset z v).mp ha)
      omega
    · have hd₂ := (hmemW v).mp hw
      omega
  have hun := congrArg Finset.card hU
  rw [Finset.card_univ, Finset.card_insert_of_notMem hzNot,
    Finset.card_union_of_disjoint hDisR, Finset.card_union_of_disjoint hDisW] at hun
  have hn : (G.neighborFinset z).card = 2 := hz
  change W.card + R.card + 3 = Fintype.card V ∧ R.card ≤ 2
  exact ⟨by omega,hR⟩
theorem distance_two_cap [Nontrivial V]
    (hσ : MaxEvenBound G)
    (hs : G.secondSmallestDegree = 2) :
    ∀ x, (Finset.univ.filter (fun v => G.dist x v = 2)).card ≤ 2 := by
  intro x
  have hE := (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)).trans hσ
  rw [hs] at hE
  let D := Finset.univ.filter (fun v => G.dist x v = 2)
  have hsub : insert x D ⊆ Finset.univ.filter (fun v => Even (G.dist x v)) := by
    intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hmem
    · simp
    · have hh := (Finset.mem_filter.mp hmem).2
      exact hh ▸ (by decide : Even 2)
  have hne : x ∉ D := by simp [D]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hne] at hle
  change D.card + 1 ≤ G.distEven x at hle
  change D.card ≤ 2
  omega
omit [Fintype V] in
theorem other_of_card_two {S : Finset V} {x : V} (hx : x ∈ S) (hc : S.card = 2) :
    ∃ y ∈ S, y ≠ x ∧ S = {x,y} := by
  have he : 0 < (S.erase x).card := by rw [Finset.card_erase_of_mem hx,hc]; decide
  obtain ⟨y,hy⟩ := Finset.card_pos.mp he
  have hxy := Finset.ne_of_mem_erase hy
  have hyS := Finset.mem_of_mem_erase hy
  refine ⟨y,hyS,hxy,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le _ (by simp [hc, Finset.card_pair hxy.symm])
  intro v hv
  rcases (show v = x ∨ v = y from by simpa using hv) with e | e
  · exact e.symm ▸ hx
  · exact e.symm ▸ hyS
theorem traceable_of_degree_two_of_cap (h : G.Connected) (hd : G.diam ≤ 3)
    (hmin : ∀ x, 2 ≤ G.degree x) (hlarge : 6 ≤ Fintype.card V)
    (hcap : ∀ x, (Finset.univ.filter (fun v => G.dist x v = 2)).card ≤ 2)
    (z : V) (hz : G.degree z = 2) :
    Traceable G := by
  classical
  have := h.nonempty
  let W := Finset.univ.filter (fun v => G.dist z v = 2)
  let R := Finset.univ.filter (fun v => G.dist z v = 3)
  let A := G.neighborFinset z
  obtain ⟨horder,hR⟩ := layer_bounds h hd hcap z hz
  change W.card + R.card + 3 = Fintype.card V at horder
  change R.card ≤ 2 at hR
  have hW : W.card ≤ 2 := hcap z
  have hA : A.card = 2 := hz
  have hE (x : V) : x = z ∨ x ∈ A ∨ x ∈ W ∨ x ∈ R := by
    have hle := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp h) (u := z) (v := x)).trans hd
    have hcases : G.dist z x = 0 ∨ G.dist z x = 1 ∨ G.dist z x = 2 ∨ G.dist z x = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · exact Or.inl ((h.preconnected z x).dist_eq_zero_iff.mp h0).symm
    · exact Or.inr (Or.inl ((G.mem_neighborFinset z x).mpr (dist_eq_one_iff_adj.mp h1)))
    · exact Or.inr (Or.inr (Or.inl (by simp [W,h2])))
    · exact Or.inr (Or.inr (Or.inr (by simp [R,h3])))
  have memA (x : V) : x ∈ A ↔ G.Adj z x := G.mem_neighborFinset z x
  have memW (x : V) : x ∈ W ↔ G.dist z x = 2 := by simp [W]
  have memR (x : V) : x ∈ R ↔ G.dist z x = 3 := by simp [R]
  have reachA (w : V) (hw : w ∈ W) : ∃ a ∈ A, G.Adj a w := by
    obtain ⟨a,ha,haw⟩ := LowDegreeTwo_split_two h ((memW w).mp hw)
    exact ⟨a,(memA a).mpr ha,haw⟩
  have reachW (r : V) (hr : r ∈ R) : ∃ w ∈ W, G.Adj w r := by
    obtain ⟨w,hw,hwr⟩ := LowDegreeTwo_split_three h ((memR r).mp hr)
    exact ⟨w,(memW w).mpr hw,hwr⟩
  have remote_neighbors (r : V) (hr : r ∈ R) (v : V) (hv : G.Adj r v) :
      v ∈ W ∨ v ∈ R := by
    have hrd := (memR r).mp hr
    rcases hE v with he | ha | hw | hR'
    · subst v
      rw [dist_eq_one_iff_adj.mpr hv.symm] at hrd
      contradiction
    · have htri := h.dist_triangle (u := z) (v := v) (w := r)
      rw [hrd,dist_eq_one_iff_adj.mpr ((memA v).mp ha),dist_eq_one_iff_adj.mpr hv.symm] at htri
      omega
    · exact Or.inl hw
    · exact Or.inr hR'
  have neighbor_rest (v w : V) (hw : G.Adj v w) : ∃ x, x ≠ w ∧ G.Adj v x := by
    have hne : 0 < ((G.neighborFinset v).erase w).card := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v w).mpr hw)]
      have hv : 2 ≤ (G.neighborFinset v).card := hmin v
      omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hne
    exact ⟨x,Finset.ne_of_mem_erase hx,(G.mem_neighborFinset v x).mp (Finset.mem_of_mem_erase hx)⟩
  have build (L : List V) (hlen : L.length = Fintype.card V)
      (hc : L.IsChain G.Adj) (hcover : ∀ x, x ∈ L) :
      Traceable G := by
    have hne : L ≠ [] := List.ne_nil_of_mem (hcover z)
    have huniv : L.toFinset = Finset.univ := by ext x; simp [hcover]
    have hL : (L : Multiset V).Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by
      change L.toFinset.card = L.length
      rw [huniv,Finset.card_univ,hlen])
    exact Graph189Bipartite.hamiltonian_of_chain L hne hc hL hlen
  have attach (w : V) (hw : w ∈ W) (T : List V) (hh : T.head? = some w)
      (hc : T.IsChain G.Adj) (hl : T.length = W.card + R.card)
      (hcov : ∀ x, x ∈ W ∨ x ∈ R → x ∈ T) :
      Traceable G := by
    obtain ⟨a,ha,haw⟩ := reachA w hw
    obtain ⟨b,hb,_,heA⟩ := other_of_card_two ha hA
    have hca : (a :: T).IsChain G.Adj := hc.cons (by simpa [hh] using haw)
    have hzA := (memA a).mp ha
    have hzB := (memA b).mp hb
    refine build (b :: z :: a :: T) (by simp only [List.length_cons,hl]; omega)
      (hca.cons (by simp [hzA]) |>.cons (by simp [hzB.symm])) ?_
    intro x
    have hx : x = z ∨ x = a ∨ x = b ∨ x ∈ W ∨ x ∈ R := by simpa [heA,or_assoc] using hE x
    rcases hx with e | e | e | he | he
    · simp [e]
    · simp [e]
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcov _ (Or.inl he))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcov _ (Or.inr he))))
  have shape : (W.card = 1 ∧ R.card = 2) ∨ (W.card = 2 ∧ R.card = 1) ∨
      (W.card = 2 ∧ R.card = 2) := by omega
  rcases shape with ⟨hW₁,hR₂⟩ | ⟨hW₂,hR₁⟩ | ⟨hW₂,hR₂⟩
  · obtain ⟨w,hew⟩ := Finset.card_eq_one.mp hW₁
    obtain ⟨r,s,hrs,hers⟩ := Finset.card_eq_two.mp hR₂
    have hr : r ∈ R := by simp [hers]
    have hs : s ∈ R := by simp [hers]
    have hw : w ∈ W := by simp [hew]
    obtain ⟨y,hy,hyr⟩ := reachW r hr
    have hyw : y = w := by simpa [hew] using hy
    subst y
    obtain ⟨t,ht,htr⟩ := neighbor_rest r w hyr.symm
    have hts : t = s := by
      have htR := remote_neighbors r hr t htr
      have htne : t ≠ r := G.ne_of_adj htr.symm
      simpa [hew,hers,ht,htne] using htR
    refine attach w hw [w,r,s] rfl (by simp [hyr,hts ▸ htr]) (by simp [hW₁,hR₂]) ?_
    intro x hx
    simpa [hew,hers,or_assoc] using hx
  · obtain ⟨w,v,hwv,hew⟩ := Finset.card_eq_two.mp hW₂
    obtain ⟨r,her⟩ := Finset.card_eq_one.mp hR₁
    have hw : w ∈ W := by simp [hew]
    have hr : r ∈ R := by simp [her]
    have full {x : V} (hx : x ∈ W) : G.Adj r x := by
      have hsub : G.neighborFinset r ⊆ W := by
        intro y hy
        have hadj := (G.mem_neighborFinset r y).mp hy
        rcases remote_neighbors r hr y hadj with h | h
        · exact h
        · have hy' : y = r := by simpa [her] using h
          exact (G.ne_of_adj hadj hy'.symm).elim
      have hle : W.card ≤ (G.neighborFinset r).card := by rw [hW₂]; exact hmin r
      exact (G.mem_neighborFinset r x).mp ((Finset.eq_of_subset_of_card_le hsub hle).symm ▸ hx)
    have hv : v ∈ W := by simp [hew]
    refine attach w hw [w,r,v] rfl (by simp [(full hw).symm,full hv])
      (by simp [hW₂,hR₁]) ?_
    intro x hx
    have hh : x = w ∨ x = v ∨ x = r := by simpa [hew,her,or_assoc] using hx
    simpa [or_comm,or_left_comm,or_assoc] using hh
  · obtain ⟨r,s,hrs,hers⟩ := Finset.card_eq_two.mp hR₂
    have hr : r ∈ R := by simp [hers]
    have hs : s ∈ R := by simp [hers]
    obtain ⟨w,hw,hwr⟩ := reachW r hr
    obtain ⟨v,hv,hvw,hew⟩ := other_of_card_two hw hW₂
    have cover (x : V) (hx : x ∈ W ∨ x ∈ R) : x = w ∨ x = v ∨ x = r ∨ x = s :=
      by simpa [hew,hers,or_assoc] using hx
    by_cases hrsAdj : G.Adj r s
    · by_cases hvs : G.Adj v s
      · refine attach w hw [w,r,s,v] rfl (by simp [hwr,hrsAdj,hvs.symm])
          (by simp [hW₂,hR₂]) ?_
        intro x hx
        simpa [or_comm,or_left_comm,or_assoc] using cover x hx
      · obtain ⟨y,hy,hys⟩ := reachW s hs
        have hwy : G.Adj w s := by
          have hy' : y = w ∨ y = v := by simpa [hew] using hy
          rcases hy' with e | e
          · exact e ▸ hys
          · exact (hvs (e ▸ hys)).elim
        by_cases hvr : G.Adj v r
        · refine attach w hw [w,s,r,v] rfl (by simp [hwy,hrsAdj.symm,hvr.symm])
            (by simp [hW₂,hR₂]) ?_
          intro x hx
          simpa [or_comm,or_left_comm,or_assoc] using cover x hx
        · by_cases hvwAdj : G.Adj v w
          · refine attach v hv [v,w,r,s] rfl (by simp [hvwAdj,hwr,hrsAdj])
              (by simp [hW₂,hR₂]) ?_
            intro x hx
            simpa [or_comm,or_left_comm,or_assoc] using cover x hx
          · have hvsub : G.neighborFinset v ⊆ A := by
              intro x hx
              have h := (G.mem_neighborFinset v x).mp hx
              rcases hE x with e | he | he | he
              · have hvd := (memW v).mp hv
                rw [e] at h
                rw [dist_eq_one_iff_adj.mpr h.symm] at hvd
                contradiction
              · exact he
              · have hx' : x = w ∨ x = v := by simpa [hew] using he
                rcases hx' with e | e
                · exact (hvwAdj (e ▸ h)).elim
                · exact (G.ne_of_adj h e.symm).elim
              · have hx' : x = r ∨ x = s := by simpa [hers] using he
                rcases hx' with e | e
                · exact (hvr (e ▸ h)).elim
                · exact (hvs (e ▸ h)).elim
            have heN : G.neighborFinset v = A :=
              Finset.eq_of_subset_of_card_le hvsub (hA.symm ▸ hmin v)
            have hvA (x : V) (hx : x ∈ A) : G.Adj v x :=
              (G.mem_neighborFinset v x).mp (heN ▸ hx)
            obtain ⟨a,ha,haw⟩ := reachA w hw
            obtain ⟨b,hb,_,hab⟩ := other_of_card_two ha hA
            have hzb := (memA b).mp hb
            refine build [z,b,v,a,w,r,s] (by simp; omega)
              (by simp [hzb,(hvA b hb).symm,hvA a ha,haw,hwr,hrsAdj]) ?_
            intro x
            simpa [hab,hew,hers,or_comm,or_assoc,or_left_comm] using hE x
    · have full {x y : V} (hx : x ∈ R) (hy : y ∈ W) : G.Adj x y := by
        have hsub : G.neighborFinset x ⊆ W := by
          intro u hu
          have he := (G.mem_neighborFinset x u).mp hu
          rcases remote_neighbors x hx u he with h | huR
          · exact h
          · have hxx : x = r ∨ x = s := by simpa [hers] using hx
            have huu : u = r ∨ u = s := by simpa [hers] using huR
            rcases hxx with e | e <;> rcases huu with e' | e'
            · exact (G.ne_of_adj he (e.trans e'.symm)).elim
            · exact (hrsAdj (e ▸ e' ▸ he)).elim
            · exact (hrsAdj (e' ▸ e ▸ he.symm)).elim
            · exact (G.ne_of_adj he (e.trans e'.symm)).elim
        have hle : W.card ≤ (G.neighborFinset x).card := by rw [hW₂]; exact hmin x
        exact (G.mem_neighborFinset x y).mp ((Finset.eq_of_subset_of_card_le hsub hle).symm ▸ hy)
      refine attach w hw [w,r,v,s] rfl (by simp [hwr,full hr hv,(full hs hv).symm])
        (by simp [hW₂,hR₂]) ?_
      intro x hx
      simpa [or_comm,or_left_comm,or_assoc] using cover x hx
theorem traceable_min_two_sigma_two [Nontrivial V] (h : G.Connected) (hd : G.diam ≤ 3)
    (hsmall : G.minDegree = 2) (hsecond : G.secondSmallestDegree = 2)
    (hgap : G.minDegree + G.secondSmallestDegree + 1 < Fintype.card V)
    (hσ : MaxEvenBound G) :
    Traceable G := by
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  exact traceable_of_degree_two_of_cap h hd
    (fun x => hsmall ▸ G.minDegree_le_degree x) (by omega) (distance_two_cap hσ hsecond)
    z (hz.symm.trans hsmall)
end Graph189LowDegreeTwo
end

section
namespace Graph189LowDegreeResidual
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem two_in_layer (hc : G.Connected)
    (uncut : ConnectedAfterDeletion G)
    {x y : V} {l : ℕ} (pos : 0 < l) (far : l < G.dist x y) :
    2 ≤ (univ.filter (fun v => G.dist x v = l)).card := by
  classical
  let L := univ.filter (fun v => G.dist x v = l)
  obtain ⟨walk,hlen⟩ := hc.exists_walk_length_eq_dist x y
  let z := walk.getVert l
  have hz : G.dist x z = l := by
    simpa [z] using geodesic hc walk hlen 0 l (by omega) (by omega)
  by_contra! small
  change L.card < 2 at small
  have lone : L.card ≤ 1 := by omega
  have xz : x ≠ z := by
    intro eq
    have h0 : G.dist x z = 0 := by rw [← eq]; simp
    omega
  have yz : y ≠ z := by
    intro eq
    have hh := congrArg (G.dist x) eq
    omega
  let x' : {v : V // v ≠ z} := ⟨x,xz⟩
  let y' : {v : V // v ≠ z} := ⟨y,yz⟩
  let U : Set {v : V // v ≠ z} := {v | G.dist x v.val < l}
  have xi : x' ∈ U := by change G.dist x x < l; simpa using pos
  have yo : y' ∉ U := by change ¬ G.dist x y < l; omega
  obtain ⟨p⟩ := uncut z x' y'
  obtain ⟨d,_,hin,hout⟩ := p.exists_boundary_dart U xi yo
  have adj : G.Adj d.fst.val d.snd.val := d.adj
  have h1 : G.dist x d.fst.val < l := hin
  have h2 : ¬ G.dist x d.snd.val < l := hout
  have h3 := hc.dist_triangle (u := x) (v := d.fst.val) (w := d.snd.val)
  rw [dist_eq_one_iff_adj.mpr adj] at h3
  have hL : d.snd.val ∈ L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hZ : z ∈ L := mem_filter.mpr ⟨mem_univ _,hz⟩
  exact d.snd.property (card_le_one.mp lone _ hL _ hZ)
theorem diam_le_three (hc : G.Connected)
    (uncut : ConnectedAfterDeletion G)
    (cap : ∀ v, G.distEven v ≤ 3) : G.diam ≤ 3 := by
  classical
  let : Nonempty V := hc.nonempty
  by_contra! hgt
  obtain ⟨x,y,hxy⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  let w := p.getVert 4
  have hw : G.dist x w = 4 := by
    simpa [w] using geodesic hc p hp 0 4 (by decide) (by omega)
  let L := univ.filter (fun z => G.dist x z = 2)
  have big : 2 ≤ L.card := two_in_layer hc uncut (x := x) (y := y) (by decide) (by omega)
  have wout : w ∉ L := by simp [L,hw]
  have xw : x ≠ w := by
    intro eq
    have h0 : G.dist x w = 0 := by rw [← eq]; simp
    omega
  have xout : x ∉ insert w L := by simp [L,xw]
  have sub : insert x (insert w L) ⊆ univ.filter (fun z => Even (G.dist x z)) := by
    intro z hz
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hz with rfl | h
    · simp
    · rcases mem_insert.mp h with rfl | member
      · rw [hw]; decide
      · rw [(mem_filter.mp member).2]; decide
  have bound := card_le_card sub
  rw [card_insert_of_notMem xout, card_insert_of_notMem wout] at bound
  change _ ≤ G.distEven x at bound
  have := cap x
  omega
variable [Nontrivial V] [DecidableRel G.Adj]
theorem low_degree_residual (hc : G.Connected)
    (hcap : MaxEvenBound G)
    (uncut : ConnectedAfterDeletion G)
    (hlarge : 2*G.secondSmallestDegree+3 ≤ Fintype.card V)
    (hk : G.secondSmallestDegree ≤ 2) :
    Traceable G := by
  classical
  let ds := G.degreeSequence
  have len : 1 < ds.length := by simpa [ds,degreeSequence] using Fintype.one_lt_card (α := V)
  have mem : G.secondSmallestDegree ∈ ds := by
    change ds.getD 1 0 ∈ ds
    cases h : ds with
    | nil => simp [h] at len
    | cons a t =>
      cases h' : t with
      | nil => simp [h,h'] at len
      | cons b t => simp
  have hm : G.secondSmallestDegree ∈ univ.val.map (fun v : V => G.degree v) := by
    simpa [ds,degreeSequence] using mem
  obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hm
  have hmin : G.minDegree ≤ G.secondSmallestDegree := hz ▸ G.minDegree_le_degree z
  have cap (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans hcap
  have order := order_bound hc cap
  have k2 : G.secondSmallestDegree = 2 := by
    by_contra! hn
    have ub : (G.minDegree+1)*(G.secondSmallestDegree+1) ≤ (G.secondSmallestDegree+1)*2 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have min2 : G.minDegree = 2 := by
    rw [k2] at order hmin
    omega
  exact Graph189LowDegreeTwo.traceable_min_two_sigma_two hc
    (diam_le_three hc uncut (fun v => by have hh := cap v; omega))
    min2 k2 (by omega) hcap
end Graph189LowDegreeResidual
end

section
namespace Graph189LowDegreeResidual
open Finset SimpleGraph
theorem traceable_low_degree {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hc : G.Connected)
    (hcap : MaxEvenBound G)
    (hk : G.secondSmallestDegree ≤ 2) : Traceable G := by
  classical
  have cap (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans hcap
  by_cases small : Fintype.card V ≤ 2*G.secondSmallestDegree + 2
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.theorem_C hc cap small
  by_cases uncut : ∀ v : V, (G.induce {u | u ≠ v}).Connected
  · exact low_degree_residual hc hcap uncut (by omega) hk
  · push Not at uncut
    exact Graph189CutH1.cut_vertex_case G hc cap (by omega) uncut
end Graph189LowDegreeResidual
end

section
open SimpleGraph Graph189ExteriorGap
namespace Graph189MidpointExchange
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
theorem exchange {a b z : V} (p : G.Walk a b) (hp : p.IsPath)
    (out : z ∉ p.support) (i : ℕ) (ri : i+2 < p.support.length)
    (first : G.Adj (p.getVert i) z) (last : G.Adj (p.getVert (i+2)) z) :
    ∃ u v, ∃ r : G.Walk u v, r.IsPath ∧ r.length = p.length ∧ p.getVert (i+1) ∉ r.support ∧
      ∀ t, t ≠ p.getVert (i+1) → t = z ∨ t ∈ p.support → t ∈ r.support := by
  classical
  let m := p.getVert (i+1)
  let f := Equiv.swap m z
  let L := p.support.map f
  have length := p.length_support
  have fixed (j : ℕ) (rj : j < p.support.length) (different : j ≠ i+1) :
      f (p.getVert j) = p.getVert j := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro eq
      exact different (hp.getVert_injOn (by change j ≤ p.length; omega)
        (by change i+1 ≤ p.length; omega) eq)
    · intro eq
      exact out (eq ▸ p.getVert_mem_support j)
  have exchanged : f (p.getVert (i+1)) = z := Equiv.swap_apply_left m z
  have chain : L.IsChain G.Adj := by
    apply List.isChain_iff_getElem.mpr
    intro j hj
    have bound : j+1 < p.support.length := by simpa [L] using hj
    simp only [L,List.getElem_map]
    rw [get_at p (by omega : j < p.support.length),get_at p bound]
    by_cases eq : j=i
    · subst j
      rw [exchanged,fixed _ (by omega) (by omega)]
      exact first
    by_cases eq' : j=i+1
    · subst j
      rw [exchanged,fixed _ (by omega) (by omega)]
      exact last.symm
    rw [fixed _ (by omega) eq',fixed _ bound (by omega)]
    exact p.adj_getVert_succ (by omega)
  have nd : L.Nodup := hp.support_nodup.map f.injective
  have nonempty : L ≠ [] := by simp [L,p.support_ne_nil]
  let r := Walk.ofSupport L nonempty chain
  have support : r.support = L := Walk.support_ofSupport nonempty chain
  refine ⟨_,_,r,Walk.IsPath.mk' (by rwa [support]),?_,?_,?_⟩
  · have len := r.length_support
    rw [support] at len
    simp only [L,List.length_map] at len
    omega
  · rw [support]
    intro h
    obtain ⟨v,hv,he⟩ := List.mem_map.mp h
    have fz : f z = m := Equiv.swap_apply_right m z
    exact out ((f.injective (he.trans fz.symm)) ▸ hv)
  · intro t diff h
    rw [support]
    rcases h with hz | ht
    · exact List.mem_map.mpr ⟨m,p.getVert_mem_support _,(Equiv.swap_apply_left m z).trans hz.symm⟩
    · exact List.mem_map.mpr ⟨t,ht,Equiv.swap_apply_of_ne_of_ne diff
        (fun e => out (e ▸ ht))⟩
end Graph189MidpointExchange
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189ThreeSmallExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V}
theorem isolated_low (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (out : a∉p.support) (isolated : ∀ b, G.Adj a b → b∈p.support)
    (quota : (univ.filter (fun z => G.dist a z=2)).card ≤ 3) : G.degree a ≤ 2 := by
  classical
  by_contra! high
  have sub : G.neighborFinset a ⊆ p.support.toFinset :=
    fun b h => List.mem_toFinset.mpr (isolated b ((G.mem_neighborFinset _ _).mp h))
  have card := contact_card_neighbors p hp a
  rw [inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree] at card
  have shift := single_positions_lt_path_shell p hp longest out (card_pos.mp (by omega))
  have incl : p.support.toFinset.filter (fun z => G.dist a z=2) ⊆
      univ.filter (fun z => G.dist a z=2) := fun z h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have count := (card_le_card incl).trans quota
  omega
theorem no_pair (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ao : a∉p.support) (bo : b∉p.support) (ab : G.Adj a b)
    (onlyA : ∀ v, G.Adj a v → v∉p.support → v=b)
    (onlyB : ∀ v, G.Adj b v → v∉p.support → v=a)
    (da : 3 ≤ G.degree a) (db : 2 ≤ G.degree b)
    (quota : (univ.filter (fun z => G.dist a z=2)).card ≤ 3)
    (small : Fintype.card V ≤ 11) : False := by
  classical
  have num (u v : V) (only : ∀ w, G.Adj u w → w∉p.support → w=v) :
      G.degree u ≤ (contactPositions p u).card + 1 := by
    have ss : G.neighborFinset u \ p.support.toFinset ⊆ {v} := by
      intro w h
      exact mem_singleton.mpr (only w ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1)
        (fun h' => (mem_sdiff.mp h).2 (List.mem_toFinset.mpr h')))
    have bound := card_le_card ss
    rw [card_singleton] at bound
    have sum := Finset.card_sdiff_add_card_inter (G.neighborFinset u) p.support.toFinset
    have contact := contact_card_neighbors p hp u
    change _ + _ = G.degree u at sum
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < (contactPositions p a).card by have := num a b onlyA; omega)
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (contactPositions p b).card by have := num b a onlyB; omega)
  have positions (u v : V) (uo : u∉p.support) (vo : v∉p.support) (uv : G.Adj u v)
      (t : ℕ) (h : t∈contactPositions p u) : 2 ≤ t ∧ t+3 ≤ p.support.length := by
    obtain ⟨tr,te⟩ := (mem_contactPositions p u t).mp h
    have attach : G.Adj p.support[t] u := by rwa [get_at p tr]
    let q : G.Walk u v := Walk.cons uv Walk.nil
    have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,uv.ne])
    have hd : List.Disjoint q.support p.support := by simp [q,List.disjoint_left,uo,vo]
    have hd' : List.Disjoint q.reverse.support p.support := by
      simpa only [Walk.support_reverse,List.disjoint_reverse_left] using hd
    have front := prefix_of_detour p hp longest ⟨t,tr⟩ q.reverse hq.reverse hd' attach.symm
    have back := suffix_of_detour p hp longest ⟨t,tr⟩ q hq hd attach
    simpa [q] using And.intro front back
  have sep (t : ℕ) (h : t∈contactPositions p a) : t=l ∨ t+3 ≤ l ∨ l+3 ≤ t := by
    obtain ⟨tr,te⟩ := (mem_contactPositions p a t).mp h
    obtain ⟨lr,le⟩ := (mem_contactPositions p b l).mp hl
    have A : G.Adj p.support[t] a := by rwa [get_at p tr]
    have B : G.Adj p.support[l] b := by rwa [get_at p lr]
    rcases lt_trichotomy t l with less | eq | more
    · exact Or.inr (Or.inl (adjacent_omitted_contact_spacing p hp longest ao bo ab
        ⟨t,tr⟩ ⟨l,lr⟩ less A B))
    · exact Or.inl eq
    · exact Or.inr (Or.inr (adjacent_omitted_contact_spacing p hp longest bo ao ab.symm
        ⟨l,lr⟩ ⟨t,tr⟩ more B A))
  have total := card_outside_add_path p hp ({a,b} : Finset V) (by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl <;> assumption)
  simp [ab.ne] at total
  have plen := p.length_support
  have pi := positions a b ao bo ab i hi
  have pj := positions a b ao bo ab j hj
  have pl := positions b a bo ao ab.symm l hl
  have si := sep i hi
  have sj := sep j hj
  rcases lt_or_gt_of_ne ne with h|h
  · have := two_marks_exact p hp longest ao quota hi hj h
    omega
  · have := two_marks_exact p hp longest ao quota hj hi h
    omega
theorem not_one_omission (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (degree : ∀ v, 2 ≤ G.degree v) (highPair : ∀ u v : V, u ≠ v → 3 ≤ G.degree u ∨ 3 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun z => G.dist v z=2)).card ≤ 3)
    {a : V} (out : a∉p.support) (sole : ∀ v : V, v ≠ a → v∈p.support) : False := by
  classical
  have isolated : ∀ v, G.Adj a v → v∈p.support := fun v e => sole v e.ne.symm
  have low := isolated_low p hp longest out isolated (quota a)
  have sub : G.neighborFinset a ⊆ p.support.toFinset := fun v h =>
    List.mem_toFinset.mpr (isolated v ((G.mem_neighborFinset _ _).mp h))
  have num := contact_card_neighbors p hp a
  rw [inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree] at num
  obtain ⟨l,hl,r,hr,hne⟩ := one_lt_card.mp (show 1 < (contactPositions p a).card by
    have := degree a
    omega)
  have marks : ∃ i : ℕ, i∈contactPositions p a ∧ i+2∈contactPositions p a := by
    rcases lt_or_gt_of_ne hne with h|h
    · have e := two_marks_exact p hp longest out (quota a) hl hr h
      exact ⟨l,hl,e.symm ▸ hr⟩
    · have e := two_marks_exact p hp longest out (quota a) hr hl h
      exact ⟨r,hr,e.symm ▸ hl⟩
  obtain ⟨i,hi,hj⟩ := marks
  obtain ⟨ir,ia⟩ := (mem_contactPositions p a i).mp hi
  obtain ⟨jr,ja⟩ := (mem_contactPositions p a (i+2)).mp hj
  let m := p.getVert (i+1)
  have am : a ≠ m := fun eq => out (eq ▸ p.getVert_mem_support (i+1))
  obtain ⟨u,v,q,hq,eqlen,mo,retain⟩ := Graph189MidpointExchange.exchange p hp out i jr ia ja
  have qmax : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ q.length := by
    intro s t r hr
    rw [eqlen]
    exact longest r hr
  have mIso (t : V) (e : G.Adj m t) : t∈q.support := by
    apply retain t e.ne.symm
    by_cases h : t=a
    · exact Or.inl h
    · exact Or.inr (sole t h)
  have mlow := isolated_low q hq qmax mo mIso (quota m)
  change G.degree m ≤ 2 at mlow
  have := highPair a m am
  omega
end Graph189ThreeSmallExterior
end

section
open SimpleGraph Finset Graph189ExteriorGap Graph189ThreeSmallExterior
namespace Graph189ThreeLowMinimum
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_ten (hc : G.Connected)
    (uncut : ConnectedAfterDeletion G)
    (degree : ∀ v, 2 ≤ G.degree v) (highPair : ∀ u v : V, u ≠ v → 3 ≤ G.degree u ∨ 3 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun z => G.dist v z=2)).card ≤ 3)
    (small : Fintype.card V ≤ 10) :
    Traceable G := by
  classical
  obtain ⟨z⟩ := hc.nonempty
  obtain ⟨x,y,p,hp,longest⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) z
  refine ⟨x,y,p,hp.isHamiltonian_iff.mpr ?_⟩
  intro a
  by_contra missing
  let E := univ \ p.support.toFinset
  let D (b : V) := G.neighborFinset b \ p.support.toFinset
  let S := E.filter (fun b => (D b).Nonempty)
  have emem {v : V} : v∈E ↔ v∉p.support := by simp [E]
  have dm {b c : V} : c∈D b ↔ G.Adj b c ∧ c∉p.support := by simp [D]
  have sm {b : V} : b∈S ↔ b∉p.support ∧ (D b).Nonempty := by simp [S,emem]
  have noPair {u v : V} (uo : u∉p.support) (vo : v∉p.support) (uv : G.Adj u v)
      (onlyU : ∀ w, G.Adj u w → w∉p.support → w=v)
      (onlyV : ∀ w, G.Adj v w → w∉p.support → w=u) : False := by
    rcases highPair u v uv.ne with h|h
    · exact no_pair p hp longest uo vo uv onlyU onlyV h (degree v) (quota u) (by omega)
    · exact no_pair p hp longest vo uo uv.symm onlyV onlyU h (degree u) (quota v) (by omega)
  have nonempty : S.Nonempty := by
    by_contra empty
    have isolated (u : V) (uo : u∉p.support) (v : V) (e : G.Adj u v) : v∈p.support := by
      by_contra vo
      exact empty ⟨u,sm.mpr ⟨uo,v,dm.mpr ⟨e,vo⟩⟩⟩
    have alow := isolated_low p hp longest missing (isolated a missing) (quota a)
    apply not_one_omission p hp longest degree highPair quota missing
    intro v va
    by_contra vo
    have vlow := isolated_low p hp longest vo (isolated v vo) (quota v)
    have := highPair v a va
    omega
  have boundary (u v : V) (us : u∈S) (vs : v∉S) (uv : G.Adj u v) : v∈p.support := by
    by_contra vo
    exact vs (sm.mpr ⟨vo,u,dm.mpr ⟨uv.symm,(sm.mp us).1⟩⟩)
  have route (u w : V) (us : u∈S) (wp : w∈p.support) (uw : G.Adj u w) :
      ∃ v∈D u, ∃ t∈D v, t ≠ u := by
    obtain ⟨uo,uNbr⟩ := sm.mp us
    by_contra! fail
    have only (v : V) (hv : v∈D u) (t : V) (adj : G.Adj v t) (out : t∉p.support) : t=u :=
      fail v hv t (dm.mpr ⟨adj,out⟩)
    obtain ⟨v,hv⟩ := uNbr
    obtain ⟨uv,vo⟩ := dm.mp hv
    by_cases unique : ∀ t, G.Adj u t → t∉p.support → t=v
    · exact noPair uo vo uv unique (only v hv)
    push Not at unique
    obtain ⟨t,ut,tOff,tv⟩ := unique
    have ht : t∈D u := dm.mpr ⟨ut,tOff⟩
    have highU : 3 ≤ G.degree u := by
      have sub : ({v,t,w} : Finset V) ⊆ G.neighborFinset u := by
        intro q h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl <;> apply (G.mem_neighborFinset _ _).mpr <;> assumption
      have vw : v ≠ w := by rintro rfl; exact vo wp
      have tw : t ≠ w := by rintro rfl; exact tOff wp
      have size := card_le_card sub
      rw [card_triple_eq_three_iff.mpr ⟨tv.symm,vw,tw⟩] at size
      exact size
    have low (b : V) (hb : b∈D u) : G.degree b ≤ 2 := by
      obtain ⟨ub,bo⟩ := dm.mp hb
      have size : (D b).card ≤ 1 := by
        have sub : D b ⊆ {u} := fun t h => mem_singleton.mpr (fail b hb t h)
        simpa using card_le_card sub
      have bound := half_degree_outside_longest p hp longest bo uo ub.symm (quota b) highU
      change G.degree b ≤ 2*(D b).card at bound
      omega
    have vl := low v hv
    have tl := low t ht
    have := highPair t v tv
    omega
  have tails (u : V) (us : u∈S) (i : Fin p.support.length) (e : G.Adj p.support[i.val] u) :
      3 ≤ i.val ∧ i.val+4 ≤ p.support.length ∧ 3 ≤ E.card := by
    have uo := (sm.mp us).1
    obtain ⟨v,hv,t,ht,tu⟩ := route u _ us (List.getElem_mem _) e.symm
    obtain ⟨uv,vo⟩ := dm.mp hv
    obtain ⟨vt,tOff⟩ := dm.mp ht
    let q : G.Walk u t := Walk.cons uv (Walk.cons vt Walk.nil)
    have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,uv.ne,vt.ne,tu.symm])
    have hd : List.Disjoint q.support p.support := by simp [q,List.disjoint_left,uo,vo,tOff]
    have hd' : List.Disjoint q.reverse.support p.support := by
      simpa only [Walk.support_reverse,List.disjoint_reverse_left] using hd
    have front := prefix_of_detour p hp longest i q.reverse hq.reverse hd' e.symm
    have back := suffix_of_detour p hp longest i q hq hd e
    have sub : ({u,v,t} : Finset V) ⊆ E := by
      intro b hb
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl|rfl <;> apply emem.mpr <;> assumption
    have count := card_le_card sub
    rw [card_triple_eq_three_iff.mpr ⟨uv.ne,tu.symm,vt.ne⟩] at count
    have pathLength := p.length_support
    simp [q] at front back
    omega
  obtain ⟨u,us⟩ := nonempty
  have xp : x∉S := fun h => (sm.mp h).1 p.start_mem_support
  obtain ⟨r⟩ := hc u x
  obtain ⟨d,_,din,dout⟩ := r.exists_boundary_dart (S : Set V) us xp
  have onP := boundary d.fst d.snd din dout d.adj
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp onP
  have attach : G.Adj p.support[i] d.fst := by simpa only [eq] using d.adj.symm
  have ti := tails d.fst din ⟨i,hi⟩ attach
  change 3 ≤ i ∧ i+4 ≤ p.support.length ∧ 3 ≤ E.card at ti
  have total := card_outside_add_path p hp E (fun _ h => emem.mp h)
  have xw : x ≠ d.snd := by
    intro same
    have e : p.getVert i = p.getVert 0 := by rw [←get_at p hi,eq,Walk.getVert_zero,same]
    have sz := p.length_support
    have iz := hp.getVert_injOn (show i ≤ p.length by omega) (show 0 ≤ p.length by omega) e
    omega
  have uw : u ≠ d.snd := by rintro eq'; exact dout (eq' ▸ us)
  let U := {v : V // v ≠ d.snd}
  let u' : U := ⟨u,uw⟩
  let x' : U := ⟨x,xw⟩
  obtain ⟨r'⟩ := uncut d.snd u' x'
  obtain ⟨f,_,fin,fout⟩ := r'.exists_boundary_dart {b : U | b.val∈S} us xp
  have onP' := boundary f.fst.val f.snd.val fin fout f.adj
  obtain ⟨j,hj,eq'⟩ := List.mem_iff_getElem.mp onP'
  have attach' : G.Adj p.support[j] f.fst.val := by simpa only [eq'] using (show G.Adj f.snd.val f.fst.val from f.adj.symm)
  have tj := tails f.fst.val fin ⟨j,hj⟩ attach'
  change 3 ≤ j ∧ j+4 ≤ p.support.length ∧ 3 ≤ E.card at tj
  have same : i=j := by omega
  subst j
  exact f.snd.property (eq'.symm.trans eq)
end Graph189ThreeLowMinimum
end

section
open SimpleGraph Finset
namespace Graph189ThreeOriginal
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_three (hc : G.Connected)
    (cap : MaxEvenBound G)
    (hk : G.secondSmallestDegree = 3) :
    Traceable G := by
  classical
  have localCap (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  by_cases short : Fintype.card V ≤ 2*G.secondSmallestDegree + 2
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.theorem_C hc localCap short
  by_cases uncut : ∀ v : V, (G.induce {u | u ≠ v}).Connected
  · have minimum := Graph189CutBounds.two_le_degree hc localCap (by omega)
    have pair (u v : V) (ne : u ≠ v) : 3 ≤ G.degree u ∨ 3 ≤ G.degree v := by
      rw [←hk]
      exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair u v ne
    have upper := Graph189OrderBound.order_le hc cap
    rw [hk] at upper
    have smallDegree : G.minDegree ≤ 3 := by
      let ds := G.degreeSequence
      have len : 1 < ds.length := by simpa [ds,degreeSequence] using Fintype.one_lt_card (α := V)
      have mem : G.secondSmallestDegree ∈ ds := by
        change ds.getD 1 0 ∈ ds
        cases e : ds with
        | nil => simp [e] at len
        | cons a t =>
          cases f : t with
          | nil => simp [e,f] at len
          | cons b r => simp
      have hm : G.secondSmallestDegree ∈ univ.val.map (fun v : V => G.degree v) := by
        simpa [ds,degreeSequence] using mem
      obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hm
      have := G.minDegree_le_degree z
      omega
    by_cases tie : G.minDegree = 3
    · exact Graph189ThreeRegularMinimum.traceable_tied_three hc uncut cap tie hk
    apply Graph189ThreeLowMinimum.traceable_ten hc uncut minimum pair _ (by norm_num at upper; omega)
    exact Graph189ThreeRegularMinimum.exact_two_quota cap hk
  · push Not at uncut
    exact Graph189CutH1.cut_vertex_case G hc localCap (by omega) uncut
end Graph189ThreeOriginal
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FourTriangle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem exterior_degree (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (minimum : ∀ v, 4 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w = 2)).card ≤ 4)
    (x : (p.support.toFinsetᶜ : Finset V)) :
    2 ≤ (G.induce ((p.support.toFinsetᶜ : Finset V) : Set V)).degree x := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  have outside : x.val ∉ p.support := fun h => (mem_compl.mp x.property) (List.mem_toFinset.mpr h)
  have half := (high_exterior_half p hp longest outside (quota _) (minimum _)
    (fun v => by have := minimum v; omega) (fun u _ hu _ => by have := minimum u; omega)).2
  change 2 ≤ (G.induce (E : Set V)).degree x
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  have same : (G.neighborFinset x.val).filter (fun v => v ∈ (E : Set V)) =
      G.neighborFinset x.val \ p.support.toFinset := by ext v; simp [E]
  rw [same]
  have := minimum x.val
  omega
theorem triangle_contacts (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (minimum : ∀ v, 4 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w = 2)).card ≤ 4)
    (order : Fintype.card V ≤ 15) (size : (p.support.toFinsetᶜ : Finset V).card = 3) :
    let E := (p.support.toFinsetᶜ : Finset V)
    (∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian) ∧
      ∃ M : Finset (Fin p.support.length), M.card=2 ∧
        ∀ w∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] w ↔ i∈M := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=3 at size
  have out (w : V) (hw : w ∈ E) : w ∉ p.support :=
    fun h => (mem_compl.mp hw) (List.mem_toFinset.mpr h)
  let H := G.induce (E : Set V)
  have routes (x y : E) (ne : x≠y) : ∃ q : H.Walk x y, q.IsHamiltonian := by
    apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=H) le_top _
      (Graph189TerminalLeafClosure.complete_prescribed x y ne)
    intro u v _ _
    have du := exterior_degree p hp longest minimum quota u
    have dv := exterior_degree p hp longest minimum quota v
    change 2 ≤ H.degree u at du
    change 2 ≤ H.degree v at dv
    change Fintype.card E+1 ≤ H.degree u + H.degree v
    rw [Fintype.card_coe,size]
    omega
  let N (w : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] w)
  let A := E.biUnion N
  have rows (w : V) (hw : w ∈ E) : 2 ≤ (N w).card := by
    have d := Graph189DenseExteriorOrder.neighbors_on_path p E
      (fun _ _ v _ no => by simpa [E] using no) hw
    change G.degree w+1 ≤ E.card+(N w).card at d
    have := minimum w
    omega
  have bound : A.card ≤ 2 := by
    by_contra! extra
    obtain ⟨B,n,f,edge⟩ := Graph189ExteriorAttachment.extra_port p E 2 (by omega) rows extra
    have bd := exterior_hamilton_connected_matching p hp longest E (by omega) out routes B
      (card_pos.mp (by omega)) f edge
    rw [n,size] at bd
    omega
  have sub {w : V} (hw : w∈E) : N w ⊆ A := fun _ hi => mem_biUnion.mpr ⟨w,hw,hi⟩
  have same {w : V} (hw : w∈E) : N w=A := eq_of_subset_of_card_le (sub hw) (bound.trans (rows w hw))
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < E.card by omega)
  exact ⟨routes,A,le_antisymm bound ((rows w hw).trans (card_le_card (sub hw))),fun v hv i => by
    rw [← same hv]
    simp [N]⟩
end Graph189FourTriangle
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FourTriangle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem no_three_omitted (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (minimum : ∀ v, 4 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w = 2)).card ≤ 4)
    (order : Fintype.card V ≤ 15) (size : (p.support.toFinsetᶜ : Finset V).card = 3) : False := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=3 at size
  obtain ⟨routes,M,card,contacts⟩ := triangle_contacts p hp longest minimum quota order size
  obtain ⟨u,v,une,pair⟩ := card_eq_two.mp card
  obtain ⟨i,j,ij,pair⟩ : ∃ i j : Fin p.support.length, i < j ∧ M={i,j} := by
    rcases lt_or_gt_of_ne une with h|h
    · exact ⟨u,v,h,pair⟩
    · exact ⟨v,u,h,by simpa [Finset.pair_comm] using pair⟩
  have first : i∈M := by simp [pair]
  have last : j∈M := by simp [pair]
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < E.card by omega)
  let X : E := ⟨x,hx⟩
  let Y : E := ⟨y,hy⟩
  have out {w : V} (hw : w∈E) : w∉p.support := by simpa [E] using hw
  obtain ⟨w,hw⟩ := routes X Y (fun h => ne (congrArg Subtype.val h))
  let inc := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := w.map inc
  have hq : q.IsPath := hw.isPath.map Subtype.val_injective
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro z hz
    rw [show q.support=w.support.map inc from Walk.support_map _ _] at hz
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
    exact out c.property
  have qlen : q.support.length=3 := by
    change (w.map inc).support.length=3
    rw [Walk.support_map,List.length_map,hw.length_support]
    change Fintype.card E=3
    rwa [Fintype.card_coe]
  have touch (t : Fin p.support.length) (ht : t∈M) : G.Adj p.support[t.val] x ∧ G.Adj p.support[t.val] y :=
    ⟨(contacts x hx t).mpr ht,(contacts y hy t).mpr ht⟩
  have front := prefix_of_detour p hp longest i q hq dis (touch i first).2.symm
  have middle := interval_of_detour p hp longest i j ij q hq dis (touch i first).1 (touch j last).2.symm
  have back := suffix_of_detour p hp longest j q hq dis (touch j last).1
  rw [qlen] at front middle back
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  have tight : i.val=3 ∨ p.support.length-(j.val+1)=3 := by omega
  have marks (t : Fin p.support.length) : G.Adj p.support[t.val] x ↔ t.val=i.val ∨ t.val=j.val := by
    rw [contacts x hx t,pair]
    simp only [mem_insert,mem_singleton,Fin.ext_iff]
  have naturalMarks : contactPositions p x = {i.val,j.val} := by
    ext l
    constructor
    · intro h
      obtain ⟨hl,edge⟩ := (mem_contactPositions p x l).mp h
      have value := (marks ⟨l,hl⟩).mp (by simpa only [get_at] using edge)
      simpa only [mem_insert,mem_singleton] using value
    · intro h
      rcases mem_insert.mp h with rfl|other
      · exact (mem_contactPositions p x i.val).mpr ⟨i.isLt,by simpa only [get_at] using (touch i first).1⟩
      obtain rfl := mem_singleton.mp other
      exact (mem_contactPositions p x j.val).mpr ⟨j.isLt,by simpa only [get_at] using (touch j last).1⟩
  have uniform (t : Fin p.support.length) {c d} (r : G.Walk c d) (hr : r.IsPath) (_ : p.support[t.val] ∈ r.support)
      (same : r.length=p.length) (z : V) (hz : z∈r.support) (u : V) (hu : u∉r.support)
      (v : V) (hv : v∉r.support) (edge : G.Adj z u) : G.Adj z v := by
    have count := card_add_card_compl r.support.toFinset
    rw [List.toFinset_card_of_nodup hr.support_nodup] at count
    have len : r.support.length=p.support.length := by rw [r.length_support,same,←p.length_support]
    obtain ⟨_,N,_,common⟩ := triangle_contacts r hr (fun t h => by rw [same]; exact longest t h)
      minimum quota order (by omega)
    obtain ⟨l,hl,value⟩ := List.mem_iff_getElem.mp hz
    let pos : Fin r.support.length := ⟨l,hl⟩
    rw [←value] at edge ⊢
    exact (common v (by simpa using hv) pos).mpr ((common u (by simpa using hu) pos).mp edge)
  rcases tight with tightLeft|tightRight
  · have via := interval_exchange_witnesses p hp j M q hq dis touch (uniform j)
      (lo:=0) (hi:=i.val) (by omega) i.isLt.le (by omega) (Or.inr ij.le) (Or.inl rfl)
      (Or.inr ⟨i,first,rfl⟩) (Or.inr i.isLt)
    apply Graph189FourTerminalGap.impossible_of_exact p hp (out hx)
      (by omega) (by omega) (by omega) naturalMarks i.isLt.le (by omega : 0+3=i.val) _ via (quota x)
    intro l hl
    have := mem_Ico.mp hl
    omega
  · have via := interval_exchange_witnesses p hp i M q hq dis touch (uniform i)
      (lo:=j.val+1) (hi:=p.support.length) (by omega) le_rfl (by omega) (Or.inl (by omega))
      (Or.inr ⟨j,last,rfl⟩) (Or.inl rfl) (Or.inl (by omega))
    apply Graph189FourTerminalGap.impossible_of_exact p hp (out hx)
      (by omega) (by omega) (by omega) naturalMarks le_rfl (by omega : j.val+1+3=p.support.length) _ via (quota x)
    intro l hl
    have := mem_Ico.mp hl
    omega
end Graph189FourTriangle
end

section
open Finset SimpleGraph
namespace Graph189FourRoutes
variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
omit [DecidableEq W] in
theorem three_from (degrees : ∀ w, 2 ≤ H.degree w) (u : W) :
    ∃ w, ∃ q : H.Walk u w, q.IsPath ∧ 3 ≤ q.support.length := by
  classical
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (H.neighborFinset u).card by
    rw [H.card_neighborFinset_eq_degree]; have := degrees u; omega)
  obtain ⟨w,hw,wu⟩ := exists_mem_ne (show 1 < (H.neighborFinset v).card by
    rw [H.card_neighborFinset_eq_degree]; exact degrees v) u
  have uv := (H.mem_neighborFinset u v).mp hv
  have vw := (H.mem_neighborFinset v w).mp hw
  let q : H.Walk u w := Walk.cons uv (Walk.cons vw Walk.nil)
  exact ⟨w,q,Walk.IsPath.mk' (by simp [q,uv.ne,vw.ne,wu.symm]),by simp [q]⟩
theorem three_between (size : Fintype.card W ≤ 5) (degrees : ∀ w, 2 ≤ H.degree w) (u v : W) (ne : u≠v) :
    ∃ q : H.Walk u v, q.IsPath ∧ 3 ≤ q.support.length := by
  classical
  let K := H.deleteEdges {s(u,v)}
  let N (r : W) := insert r (H.neighborFinset r)
  have three (r : W) : 3 ≤ (N r).card := by
    rw [show N r=insert r (H.neighborFinset r) from rfl,card_insert_of_notMem (by simp),H.card_neighborFinset_eq_degree]
    have := degrees r
    omega
  have keep {r z : W} (ru : r≠u) (rv : r≠v) (edge : H.Adj r z) : K.Adj r z :=
    SimpleGraph.deleteEdges_adj.mpr ⟨edge,by simp [ru,rv]⟩
  have oneSide {r : W} (ru : r≠u) (rv : r≠v) (z : W) (hz : z∈N r) : K.Reachable r z := by
    rcases mem_insert.mp hz with rfl|on
    · exact Reachable.rfl
    · exact (keep ru rv ((H.mem_neighborFinset _ _).mp on)).reachable
  obtain ⟨c,hc,cv⟩ := exists_mem_ne (show 1 < (H.neighborFinset u).card from degrees u) v
  obtain ⟨d,hd,du⟩ := exists_mem_ne (show 1 < (H.neighborFinset v).card from degrees v) u
  have uc := (H.mem_neighborFinset _ _).mp hc
  have vd := (H.mem_neighborFinset _ _).mp hd
  have uc' := (keep uc.ne.symm cv uc.symm).reachable.symm
  have vd' := (keep du vd.ne.symm vd.symm).reachable.symm
  have reach : K.Reachable u v := by
    by_contra no
    have dis : Disjoint (N c) (N d) := disjoint_left.mpr (by
      intro z h₁ h₂
      exact no ((uc'.trans (oneSide uc.ne.symm cv z h₁)).trans
        (vd'.trans (oneSide du vd.ne.symm z h₂)).symm))
    have count := (N c ∪ N d).card_le_univ
    rw [card_union_of_disjoint dis] at count
    have := three c
    have := three d
    omega
  obtain ⟨q,hq⟩ := reach.exists_isPath
  have zero : q.length≠0 := fun eq => ne (Walk.exists_length_eq_zero_iff.mp ⟨q,eq⟩)
  have one : q.length≠1 := by
    intro eq
    have edge := Walk.adj_of_length_eq_one eq
    simp [K] at edge
  let incl : K ≤ H := deleteEdges_le _
  refine ⟨q.mapLe incl,hq.mapLe incl,?_⟩
  rw [Walk.length_support,Walk.length_mapLe]
  omega
theorem four_from (size : Fintype.card W=4) (degrees : ∀ w, 2 ≤ H.degree w) (u : W) :
    ∃ w, ∃ q : H.Walk u w, q.IsPath ∧ 4 ≤ q.support.length := by
  classical
  have conn : H.Connected := {
    nonempty := ⟨u⟩
    preconnected := by
      intro x y
      by_cases e : x=y
      · exact e ▸ Reachable.refl x
      obtain ⟨q,_,_⟩ := three_between H (by omega) degrees x y e
      exact q.reachable }
  obtain ⟨w,q,hq⟩ := Graph189RootedTrace.rooted_local_ore conn u (by
    intro a b c _ _ _ _ _
    apply (card_le_univ _).trans
    have := degrees a
    have := degrees c
    omega)
  exact ⟨w,q,hq.isPath,by rw [hq.length_support,size]⟩
end Graph189FourRoutes
end

section
open Finset SimpleGraph
namespace Graph189DenseExteriorOrder
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y : V}
theorem component_internal_degree (p : G.Walk x y) (W : Finset V)
    (outside : ∀ w ∈ W, w ∉ p.support)
    (boundary : ∀ w ∈ W, ∀ v, G.Adj w v → v ∉ W → v ∈ p.support)
    (a : W) : (G.induce (W : Set V)).degree a =
      (G.neighborFinset a.val \ p.support.toFinset).card := by
  classical
  have same : (G.neighborFinset a.val).filter (fun v => v ∈ (W : Set V)) =
      G.neighborFinset a.val \ p.support.toFinset := by
    ext v
    simp only [mem_filter,mem_sdiff,List.mem_toFinset,mem_coe]
    constructor
    · intro h
      exact ⟨h.1,outside v h.2⟩
    · intro h
      refine ⟨h.1,?_⟩
      by_contra no
      exact h.2 (boundary a a.property v ((G.mem_neighborFinset _ _).mp h.1) no)
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter,same]
end Graph189DenseExteriorOrder
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FourExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem exterior_component (p : G.Walk a b) {v : V} (off : v∉p.support) :
    ∃ W : Finset V, v∈W ∧ (G.induce (W : Set V)).Connected ∧
      (∀ w∈W, w∉p.support) ∧ (∀ w∈W, ∀ z, G.Adj w z → z∉W → z∈p.support) := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  let H := G.induce (E : Set V)
  let x : E := ⟨v,by simpa [E] using off⟩
  let C := H.connectedComponentMk x
  let emb : E ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let W := C.supp.toFinset.map emb
  have mem {z : V} : z∈W ↔ ∃ t : E, t∈C.supp ∧ t.val=z := by simp [W,emb]
  let f : C.toSimpleGraph →g G.induce (W : Set V) := {
    toFun := fun t => ⟨t.val.val,mem.mpr ⟨t.val,t.property,rfl⟩⟩
    map_rel' := fun h => h }
  refine ⟨W,mem.mpr ⟨x,rfl,rfl⟩,C.connected_toSimpleGraph.map f ?_,?_,?_⟩
  · intro w
    obtain ⟨t,ht,e⟩ := mem.mp w.property
    exact ⟨⟨t,ht⟩,Subtype.ext e⟩
  · intro w hw
    obtain ⟨t,_,rfl⟩ := mem.mp hw
    exact fun h => (mem_compl.mp t.property) (List.mem_toFinset.mpr h)
  · intro w hw z edge absent
    by_contra missing
    let z' : E := ⟨z,by simpa [E] using missing⟩
    obtain ⟨t,ht,rfl⟩ := mem.mp hw
    have near : H.Adj t z' := edge
    exact absent (mem.mpr ⟨z',C.mem_supp_of_adj_mem_supp ht near,rfl⟩)
omit [Fintype V] [DecidableRel G.Adj] in
theorem two_ports (p : G.Walk a b) (hp : p.IsPath)
    (W : Finset V) (outside : ∀ w∈W, w∉p.support)
    (boundary : ∀ w∈W, ∀ z, G.Adj w z → z∉W → z∈p.support)
    (size : 2 ≤ W.card) (space : 2 ≤ p.support.length)
    (cuts : ∀ U : Finset V, U.card<2 → (G.induce {v : V | v∉U}).Connected) :
    ∃ (i j : Fin p.support.length) (u v : W), i < j ∧ u≠v ∧
      G.Adj p.support[i.val] u.val ∧ G.Adj p.support[j.val] v.val := by
  classical
  obtain ⟨A,sub,sz,f,links⟩ := matching_at_component_boundary (G:=G) p.support.toFinset W
    (disjoint_left.mpr (fun _ h hw => outside _ hw (List.mem_toFinset.mp h)))
    (fun w hw z hz edge => List.mem_toFinset.mpr (boundary w hw z edge hz))
    (by rwa [List.toFinset_card_of_nodup hp.support_nodup]) size cuts
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp sz
  let X : A := ⟨x,hx⟩
  let Y : A := ⟨y,hy⟩
  have diff : f X ≠ f Y := fun e => ne (congrArg Subtype.val (f.injective e))
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (sub hx))
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (sub hy))
  let I : Fin p.support.length := ⟨i,hi⟩
  let J : Fin p.support.length := ⟨j,hj⟩
  have eI : G.Adj p.support[I.val] (f X).val := by simpa [I,ei] using links X
  have eJ : G.Adj p.support[J.val] (f Y).val := by simpa [J,ej] using links Y
  have distinct : i≠j := by rintro rfl; exact ne (ei.symm.trans ej)
  rcases lt_or_gt_of_ne distinct with lt|gt
  · exact ⟨I,J,f X,f Y,lt,diff,eI,eJ⟩
  · exact ⟨J,I,f Y,f X,gt,diff.symm,eJ,eI⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem mapped {W : Finset V} (p : G.Walk a b) (outside : ∀ z∈W, z∉p.support)
    {u v : W} (q : (G.induce (W : Set V)).Walk u v) (hq : q.IsPath) :
    ∃ r : G.Walk u.val v.val, r.IsPath ∧ List.Disjoint r.support p.support ∧ r.support.length=q.support.length := by
  let inc := (Embedding.induce (G:=G) (W : Set V)).toHom
  have ds : List.Disjoint (q.map inc).support p.support := by
    rw [Walk.support_map,List.disjoint_left]
    intro z hz
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    exact outside t.val t.property
  have len : (q.map inc).support.length=q.support.length := by rw [Walk.support_map,List.length_map]
  exact ⟨q.map inc,hq.map Subtype.val_injective,ds,len⟩
theorem detour_order (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (W : Finset V) (outside : ∀ z∈W, z∉p.support)
    {i j : Fin p.support.length} {u v : W}
    (ij : i < j) (left : G.Adj p.support[i.val] u.val) (right : G.Adj p.support[j.val] v.val)
    (t d : ℕ)
    (tails : ∀ z : W, ∃ w, ∃ q : (G.induce (W : Set V)).Walk z w, q.IsPath ∧ t ≤ q.support.length)
    (inner : ∃ q : (G.induce (W : Set V)).Walk u v, q.IsPath ∧ d ≤ q.support.length) :
    2*t+d+2 ≤ p.support.length := by
  obtain ⟨_,q,hq,l⟩ := tails u
  obtain ⟨r,hr,dis,len⟩ := mapped p outside q hq
  have rc : List.Disjoint r.reverse.support p.support := by simpa [Walk.support_reverse] using dis
  have f := prefix_of_detour p hp longest i r.reverse hr.reverse rc left.symm
  rw [Walk.support_reverse,List.length_reverse,len] at f
  obtain ⟨_,q',hq',l'⟩ := tails v
  obtain ⟨r',hr',dis',len'⟩ := mapped p outside q' hq'
  have g := suffix_of_detour p hp longest j r' hr' dis' right
  rw [len'] at g
  obtain ⟨q'',hq'',l''⟩ := inner
  obtain ⟨r'',hr'',dis'',len''⟩ := mapped p outside q'' hq''
  have h := interval_of_detour p hp longest i j ij r'' hr'' dis'' left right.symm
  rw [len''] at h
  omega
theorem fewer_than_four (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (cuts : ∀ U : Finset V, U.card < 2 → (G.induce {v : V | v∉U}).Connected)
    (minimum : ∀ v, 4 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w = 2)).card ≤ 4)
    (order : Fintype.card V ≤ 15) :
    (p.support.toFinsetᶜ : Finset V).card < 4 := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card < 4
  by_contra! big
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < E.card by omega)
  have miss : v∉p.support := by simpa [E] using hv
  obtain ⟨W,vW,conn,out,bd⟩ := exterior_component p miss
  let H := G.induce (W : Set V)
  have raw (w : V) (off : w∉p.support) : 2 ≤ (G.neighborFinset w \ p.support.toFinset).card := by
    have d := (high_exterior_half p hp longest off (quota w) (minimum w)
      (fun u => by have := minimum u; omega) (fun u _ hu _ => by have := minimum u; omega)).2
    have := minimum w
    omega
  have deg (w : W) : 2 ≤ H.degree w := by
    change 2 ≤ (G.induce (W : Set V)).degree w
    rw [Graph189DenseExteriorOrder.component_internal_degree p W out bd]
    exact raw w.val (out w.val w.property)
  have Wlarge : 3 ≤ W.card := by
    let w : W := ⟨v,vW⟩
    have bound := H.degree_lt_card_verts w
    change H.degree w < Fintype.card W at bound
    rw [Fintype.card_coe] at bound
    have := deg w
    omega
  have space : 2 ≤ p.support.length := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
      rw [G.card_neighborFinset_eq_degree]; have := minimum v; omega)
    have edge := (G.mem_neighborFinset _ _).mp hz
    have len := longest edge.toWalk edge.isPath_toWalk
    rw [edge.length_toWalk] at len
    have := p.length_support
    omega
  obtain ⟨i,j,u,w,ij,ne,left,right⟩ := two_ports p hp W out bd (by omega) space cuts
  have connected : ∃ q : H.Walk u w, q.IsPath ∧ 2 ≤ q.support.length := by
    obtain ⟨q,hq⟩ := conn.exists_isPath u w
    have nz : q.length≠0 := fun h => ne (Walk.exists_length_eq_zero_iff.mp ⟨q,h⟩)
    exact ⟨q,hq,by have := q.length_support; omega⟩
  have b₁ := detour_order p hp longest W out ij left right 3 2
    (Graph189FourRoutes.three_from H deg) connected
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  have Wsub : W ⊆ E := fun z hz => by simpa [E] using out z hz
  have Wsmall : Fintype.card W ≤ 5 := by rw [Fintype.card_coe]; have := card_le_card Wsub; omega
  have route := Graph189FourRoutes.three_between H Wsmall deg u w ne
  have b₂ := detour_order p hp longest W out ij left right 3 3 (Graph189FourRoutes.three_from H deg) route
  have Efour : E.card=4 := by omega
  have whole : W=E := by
    apply eq_of_subset_of_card_le Wsub
    by_contra! small
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (E \ W).card by rw [card_sdiff_of_subset Wsub]; omega)
    obtain ⟨zE,zW⟩ := mem_sdiff.mp hz
    let N := G.neighborFinset z \ p.support.toFinset
    have incl : insert z N ⊆ E \ W := by
      intro t ht
      rcases mem_insert.mp ht with rfl|member
      · exact hz
      obtain ⟨edge,off⟩ := mem_sdiff.mp member
      have tm : t∈E := mem_compl.mpr off
      refine mem_sdiff.mpr ⟨tm,fun tw => ?_⟩
      have bad := bd t tw z ((G.mem_neighborFinset _ _).mp edge).symm zW
      exact (mem_compl.mp zE) (List.mem_toFinset.mpr bad)
    have bound := card_le_card incl
    have notself : z∉N := fun h => G.irrefl ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1)
    rw [card_insert_of_notMem notself,card_sdiff_of_subset Wsub] at bound
    have low : 2 ≤ N.card := raw z (by simpa [E] using zE)
    omega
  have four : Fintype.card W=4 := by rw [Fintype.card_coe,whole,Efour]
  have b₃ := detour_order p hp longest W out ij left right 4 3 (Graph189FourRoutes.four_from H four deg) route
  omega
end Graph189FourExterior
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FourTiedOriginal
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_tied_four (hc : G.Connected)
    (cap : MaxEvenBound G)
    (least : G.minDegree=4) (degree : G.secondSmallestDegree=4) :
    Traceable G := by
  classical
  have localCap (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  by_cases short : Fintype.card V ≤ 2*G.secondSmallestDegree+2
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.theorem_C hc localCap short
  by_cases uncut : ∀ z : V, (G.induce {v : V | v≠z}).Connected
  · have minimum (v : V) : 4 ≤ G.degree v := least ▸ G.minDegree_le_degree v
    have order := Graph189OrderBound.order_le hc cap
    rw [least,degree] at order
    norm_num at order
    have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card ≤ 4 := by
      let T := univ.filter (fun w => G.dist v w=2)
      have self : v∉T := by simp [T]
      have sub : insert v T ⊆ univ.filter (fun w => Even (G.dist v w)) := by
        intro w hw
        rcases mem_insert.mp hw with rfl|h
        · simp
        · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
      have bound := card_le_card sub
      rw [card_insert_of_notMem self] at bound
      change T.card+1 ≤ G.distEven v at bound
      have := localCap v
      change T.card ≤ 4
      omega
    have cuts (U : Finset V) (small : U.card < 2) : (G.induce {v : V | v∉U}).Connected := by
      by_cases empty : U=∅
      · subst U
        rw [show {v : V | v∉(∅ : Finset V)}=Set.univ by ext; simp]
        exact hc.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show U.card=1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega)
      rw [show {w : V | w∉({v} : Finset V)}={w : V | w≠v} by ext; simp]
      exact uncut v
    obtain ⟨x⟩ := hc.nonempty
    obtain ⟨a,b,p,hp,longest⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) x
    refine ⟨a,b,p,hp.isHamiltonian_of_mem (fun v => ?_)⟩
    by_contra missing
    have lower := high_outside_order_gap p hp longest missing (quota v) (minimum v)
      (fun w => by have := minimum w; omega) (fun u _ hu _ => by have := minimum u; omega)
    have upper := Graph189FourExterior.fewer_than_four p hp longest cuts minimum quota order
    have total := card_add_card_compl p.support.toFinset
    rw [List.toFinset_card_of_nodup hp.support_nodup] at total
    exact Graph189FourTriangle.no_three_omitted p hp longest minimum quota order (by omega)
  · push Not at uncut
    exact Graph189CutH1.cut_vertex_case G hc localCap (by omega) uncut
end Graph189FourTiedOriginal
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189FourExterior
namespace Graph189FourLowExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem three_omitted (p : G.Walk a b) (hp : p.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (cuts : ∀ U : Finset V, U.card<2 → (G.induce {v : V | v∉U}).Connected)
    (z : V) (zdeg : G.degree z=2 ∨ G.degree z=3)
    (high : ∀ w, w≠z → 4 ≤ G.degree w)
    (raw : ∀ w, w≠z → w∉p.support → 2 ≤ (G.neighborFinset w \ p.support.toFinset).card)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ 4)
    (order : Fintype.card V ≤ 11+G.degree z) {v : V} (vz : v≠z) (off : v∉p.support) :
    (p.support.toFinsetᶜ : Finset V).card=3 := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=3
  obtain ⟨W,vW,conn,out,bd⟩ := exterior_component p off
  let H := G.induce (W : Set V)
  have d (w : W) (wz : w.val≠z) : 2 ≤ H.degree w := by
    change 2 ≤ (G.induce (W : Set V)).degree w
    rw [Graph189DenseExteriorOrder.component_internal_degree p W out bd]
    exact raw w.val wz (out w.val w.property)
  have large : 3 ≤ W.card := by
    let w : W := ⟨v,vW⟩
    have dl := d w vz
    have bound := H.degree_lt_card_verts w
    change H.degree w < Fintype.card W at bound
    rw [Fintype.card_coe] at bound
    omega
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have highNeighbor (w : W) : ∃ y : W, H.Adj w y ∧ y.val≠z := by
    by_cases lo : w.val=z
    · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (H.neighborFinset w).card from conn.preconnected.degree_pos_of_nontrivial w)
      have e := (H.mem_neighborFinset _ _).mp hy
      exact ⟨y,e,fun h => e.ne (Subtype.ext (lo.trans h.symm))⟩
    · obtain ⟨u,hu,y,hy,uy⟩ := one_lt_card.mp (show 1 < (H.neighborFinset w).card from d w lo)
      by_cases uz : u.val=z
      · exact ⟨y,(H.mem_neighborFinset _ _).mp hy,fun e => uy (Subtype.ext (uz.trans e.symm))⟩
      · exact ⟨u,(H.mem_neighborFinset _ _).mp hu,uz⟩
  have tails (w : W) : ∃ y, ∃ q : H.Walk w y, q.IsPath ∧ 3 ≤ q.support.length := by
    obtain ⟨y,wy,yz⟩ := highNeighbor w
    obtain ⟨u,hu,uw⟩ := exists_mem_ne (show 1 < (H.neighborFinset y).card from d y yz) w
    have yu := (H.mem_neighborFinset _ _).mp hu
    let q : H.Walk w u := .cons wy (.cons yu .nil)
    exact ⟨u,q,Walk.IsPath.mk' (by simp [q,wy.ne,yu.ne,uw.symm]),by simp [q]⟩
  have space : 2 ≤ p.support.length := by
    let w : W := ⟨v,vW⟩
    obtain ⟨y,wy,_⟩ := highNeighbor w
    have e : G.Adj v y.val := wy
    have len := maximal e.toWalk e.isPath_toWalk
    rw [e.length_toWalk] at len
    have := p.length_support
    omega
  obtain ⟨i,j,u,w,ij,ne,left,right⟩ := two_ports p hp W out bd (by omega) space cuts
  have route : ∃ q : H.Walk u w, q.IsPath ∧ 2 ≤ q.support.length := by
    obtain ⟨q,hq⟩ := conn.exists_isPath u w
    have nonzero : q.length≠0 := fun h => ne (Walk.exists_length_eq_zero_iff.mp ⟨q,h⟩)
    exact ⟨q,hq,by have := q.length_support; omega⟩
  have base := detour_order p hp maximal W out ij left right 3 2 tails route
  have count := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at count
  change p.support.length+E.card=Fintype.card V at count
  have ws := card_le_card (show W ⊆ E from fun t ht => by simpa [E] using out t ht)
  rcases zdeg with two|three
  · omega
  have all (w : W) : 2 ≤ H.degree w := by
    by_cases wz : w.val=z
    · obtain ⟨y,e,yz⟩ := highNeighbor w
      have h := half_degree_outside_longest p hp maximal (out w.val w.property) (out y.val y.property)
        (show G.Adj w.val y.val from e) (quota w.val) (high y.val yz)
      change 2 ≤ (G.induce (W : Set V)).degree w
      rw [Graph189DenseExteriorOrder.component_internal_degree p W out bd]
      rw [wz,three] at h
      rw [wz]
      omega
    · exact d w wz
  have small : Fintype.card W ≤ 5 := by rw [Fintype.card_coe]; omega
  have longer := Graph189FourRoutes.three_between H small all u w ne
  have stronger := detour_order p hp maximal W out ij left right 3 3 tails longer
  omega
end Graph189FourLowExterior
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189FourNarrowPorts
theorem two_rows (A B : Finset ℕ) (a2 : 2 ≤ A.card) (b2 : 2 ≤ B.card)
    (aw : ∀ a∈A, 3 ≤ a ∧ a ≤ 7) (bw : ∀ b∈B, 3 ≤ b ∧ b ≤ 7)
    (spacing : ∀ a∈A, ∀ b∈B, a=b ∨ a+4 ≤ b ∨ b+4 ≤ a) :
    A={3,7} ∧ B={3,7} := by
  have row (X Y : Finset ℕ) (x2 : 2 ≤ X.card) (y2 : 2 ≤ Y.card)
      (wx : ∀ i∈X, 3 ≤ i ∧ i ≤ 7) (wy : ∀ j∈Y, 3 ≤ j ∧ j ≤ 7)
      (apart : ∀ i∈X, ∀ j∈Y, i=j ∨ i+4 ≤ j ∨ j+4 ≤ i) : X={3,7} := by
    apply eq_of_subset_of_card_le _ (by simpa using x2)
    intro i hi
    obtain ⟨j,hj,ne⟩ := exists_mem_ne y2 i
    have := wx i hi
    have := wy j hj
    have := apart i hi j hj
    simp only [mem_insert,mem_singleton]
    omega
  exact ⟨row A B a2 b2 aw bw spacing,row B A b2 a2 bw aw (by
    intro i hi j hj
    have := spacing j hj i hi
    omega)⟩
theorem three_marks_exact {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (outside : x∉p.support) (quota : (univ.filter (fun z => G.dist x z=2)).card ≤ 4)
    {i j l : ℕ} (hi : i∈contactPositions p x) (hj : j∈contactPositions p x) (hl : l∈contactPositions p x)
    (ij : i < j) (jl : j < l) : i+2=j ∧ j+2=l := by
  classical
  have apart {m n : ℕ} (hm : m∈contactPositions p x) (hn : n∈contactPositions p x) (lt : m < n) : m+2 ≤ n := by
    obtain ⟨mv,me⟩ := (mem_contactPositions p x m).mp hm
    obtain ⟨nv,ne⟩ := (mem_contactPositions p x n).mp hn
    exact omitted_contact_spacing p hp longest outside ⟨m,mv⟩ ⟨n,nv⟩ lt
      (by simpa [get_at] using me) (by simpa [get_at] using ne)
  have first := apart hi hj ij
  have second := apart hj hl jl
  obtain ⟨ip,ib,im,ia⟩ := shifted_contact p hp longest outside hi
  obtain ⟨jp,jb,jm,ja⟩ := shifted_contact p hp longest outside hj
  obtain ⟨lp,lb,lm,la⟩ := shifted_contact p hp longest outside hl
  let A : Finset ℕ := {i-1,i+1,j+1,l+1}
  have acard : A.card=4 := by
    dsimp [A]
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
  have full (s : ℕ) (inPath : s < p.support.length) (two : G.dist x (p.getVert s)=2) : s∈A := by
    by_contra missing
    let S := insert s A
    have good (t : ℕ) (ht : t∈S) : t < p.support.length ∧ G.dist x (p.getVert t)=2 := by
      simp only [S,A,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> constructor <;> first | assumption | omega
    have inj : Set.InjOn p.getVert (S : Set ℕ) := by
      intro m hm n hn eq
      have := (good m hm).1
      have := (good n hn).1
      have := p.length_support
      exact hp.getVert_injOn (by change m ≤ p.length; omega) (by change n ≤ p.length; omega) eq
    have sub : S.image p.getVert ⊆ univ.filter (fun z => G.dist x z=2) := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,(good t ht).2⟩
    have c := (card_le_card sub).trans quota
    rw [card_image_of_injOn inj,show S=insert s A from rfl,card_insert_of_notMem missing,acard] at c
    omega
  have m := full (j-1) (by omega) jm
  have n := full (l-1) (by omega) lm
  simp only [A,mem_insert,mem_singleton] at m n
  omega
end Graph189FourNarrowPorts
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FourLowTriangle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem data (p : G.Walk a b) (hp : p.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (z : V) (degree : ∀ v, v≠z → 4 ≤ G.degree v)
    (retained : ∀ v, v≠z → v∉p.support → 2 ≤ (G.neighborFinset v \ p.support.toFinset).card)
    (order : Fintype.card V ≤ 14) (size : (p.support.toFinsetᶜ : Finset V).card = 3) :
    let E := (p.support.toFinsetᶜ : Finset V)
    p.support.length=11 ∧
    (∀ u v : E, u≠v → ∃ q : (G.induce (E : Set V)).Walk u v, q.IsHamiltonian) ∧
    ∀ v∈E, v≠z → contactPositions p v={3,7} := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  let H := G.induce (E : Set V)
  change E.card=3 at size
  have out {x : V} (hx : x∈E) : x∉p.support := by simpa [E] using hx
  have completeRow {x : V} (hx : x∈E) (nz : x≠z) :
      G.neighborFinset x \ p.support.toFinset=E.erase x := by
    have sub : G.neighborFinset x \ p.support.toFinset ⊆ E.erase x := by
      intro y hy
      obtain ⟨edge,off⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp edge).ne.symm,mem_compl.mpr off⟩
    apply eq_of_subset_of_card_le sub
    rw [card_erase_of_mem hx,size]
    exact retained x nz (out hx)
  have links {x y : E} (ne : x≠y) (xz : x.val≠z) : H.Adj x y := by
    have inRow : y.val∈G.neighborFinset x.val \ p.support.toFinset := by
      rw [completeRow x.property xz]
      exact mem_erase.mpr ⟨fun e => ne (Subtype.ext e.symm),y.property⟩
    exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp inRow).1
  have allAdj {x y : E} (ne : x≠y) : H.Adj x y := by
    by_cases xz : x.val=z
    · exact (links ne.symm (fun yz => ne (Subtype.ext (xz.trans yz.symm)))).symm
    · exact links ne xz
  have eqTop : H=⊤ := by
    ext x y
    exact ⟨fun h => h.ne,fun h => allAdj h⟩
  have routes (x y : E) (ne : x≠y) : ∃ q : H.Walk x y, q.IsHamiltonian := by
    rw [eqTop]
    exact Graph189TerminalLeafClosure.complete_prescribed x y ne
  have other (x : E) : ∃ w : E, w≠x ∧ w.val≠z := by
    by_contra! no
    have sub : E ⊆ {x.val,z} := by
      intro w hw
      by_cases same : w=x.val
      · exact mem_insert.mpr (Or.inl same)
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (no ⟨w,hw⟩
          (fun e => same (congrArg Subtype.val e)))))
    have bound := (card_le_card sub).trans card_le_two
    omega
  have markCount (x : E) (xz : x.val≠z) : 2 ≤ (contactPositions p x.val).card := by
    rw [contact_card_neighbors p hp]
    have count := card_sdiff_add_card_inter (G.neighborFinset x.val) p.support.toFinset
    rw [completeRow x.property xz,card_erase_of_mem x.property,size,G.card_neighborFinset_eq_degree] at count
    have := degree x.val xz
    omega
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  have route (x y : E) (ne : x≠y) : ExteriorRoute p x.val y.val 3 := by
    obtain ⟨q,hq⟩ := routes x y ne
    have e := route_of_induced_hamilton p E (fun _ hx => out hx) hq
    rwa [size] at e
  have tails (x : E) {i : ℕ} (hi : i∈contactPositions p x.val) :
      3 ≤ i ∧ i+4 ≤ p.support.length := by
    obtain ⟨y,ny,_⟩ := other x
    obtain ⟨q,hq,dis,s⟩ := route x y ny.symm
    obtain ⟨ir,ie⟩ := (mem_contactPositions p x.val i).mp hi
    have e : G.Adj p.support[i] x.val := by simpa only [get_at] using ie
    have rdis : List.Disjoint q.reverse.support p.support := by simpa [Walk.support_reverse] using dis
    have lo := prefix_of_detour p hp maximal ⟨i,ir⟩ q.reverse hq.reverse rdis e.symm
    have up := suffix_of_detour p hp maximal ⟨i,ir⟩ q hq dis e
    rw [Walk.support_reverse,List.length_reverse] at lo
    change q.support.length ≤ i at lo
    change i+1+q.support.length ≤ p.support.length at up
    omega
  have apart (x y : E) (ne : x≠y) {i j : ℕ}
      (hi : i∈contactPositions p x.val) (hj : j∈contactPositions p y.val) (lt : i < j) : i+4 ≤ j := by
    obtain ⟨q,hq,dis,s⟩ := route x y ne
    obtain ⟨ir,ie⟩ := (mem_contactPositions p x.val i).mp hi
    obtain ⟨jr,je⟩ := (mem_contactPositions p y.val j).mp hj
    have bound := interval_of_detour p hp maximal ⟨i,ir⟩ ⟨j,jr⟩ lt q hq dis
      (by simpa only [get_at] using ie) (by simpa only [get_at] using je.symm)
    change i+1+q.support.length ≤ j at bound
    omega
  have highRows (x : E) (xz : x.val≠z) : contactPositions p x.val={3,7} := by
    obtain ⟨y,ne,yz⟩ := other x
    exact (Graph189FourNarrowPorts.two_rows _ _ (markCount x xz) (markCount y yz)
      (fun i hi => by have := tails x hi; omega)
      (fun j hj => by have := tails y hj; omega)
      (by intro i hi j hj
          rcases lt_trichotomy i j with h|h|h
          · exact Or.inr (Or.inl (apart x y ne.symm hi hj h))
          · exact Or.inl h
          · exact Or.inr (Or.inr (apart y x ne hj hi h)))).1
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨x,_,xz⟩ := other ⟨w,hw⟩
  have seven := tails x (i:=7) (by rw [highRows x xz]; simp)
  exact ⟨by omega,routes,fun v hv nz => highRows ⟨v,hv⟩ nz⟩
end Graph189FourLowTriangle
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FourLowTriangle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem no_triangle_through (p : G.Walk a b) (hp : p.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (z : V) (on : z∈p.support) (degree : ∀ v, v≠z → 4 ≤ G.degree v)
    (retain : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length=p.length →
      ∀ w, w≠z → w∉r.support → 2 ≤ (G.neighborFinset w \ r.support.toFinset).card)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ 4)
    (order : Fintype.card V ≤ 14) (size : (p.support.toFinsetᶜ : Finset V).card=3) : False := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=3 at size
  obtain ⟨plen,routes,rows⟩ := data p hp maximal z degree (retain p hp rfl) order size
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < E.card by omega)
  let X : E := ⟨x,hx⟩
  let Y : E := ⟨y,hy⟩
  have off {w : V} (hw : w∈E) : w∉p.support := by simpa [E] using hw
  have nz {w : V} (hw : w∈E) : w≠z := fun e => off hw (e ▸ on)
  obtain ⟨w,hw⟩ := routes X Y (fun h => ne (congrArg Subtype.val h))
  let inc := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := w.map inc
  have hq : q.IsPath := hw.isPath.map Subtype.val_injective
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    rw [show q.support=w.support.map inc from Walk.support_map _ _] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact off u.property
  have qlen : q.support.length=3 := by
    change (w.map inc).support.length=3
    rw [Walk.support_map,List.length_map,hw.length_support]
    change Fintype.card E=3
    rwa [Fintype.card_coe]
  let I : Fin p.support.length := ⟨3,by omega⟩
  let J : Fin p.support.length := ⟨7,by omega⟩
  let M : Finset (Fin p.support.length) := {I,J}
  have touching (i : Fin p.support.length) (hi : i∈M) (w : V) (hw : w∈E) : G.Adj p.support[i.val] w := by
    have hit : i.val∈contactPositions p w := by
      rw [rows w hw (nz hw)]
      rcases mem_insert.mp hi with rfl|other
      · simp [I]
      · obtain rfl := mem_singleton.mp other
        simp [J]
    simpa only [get_at] using ((mem_contactPositions p w i.val).mp hit).2
  have touch (i : Fin p.support.length) (hi : i∈M) := And.intro (touching i hi x hx) (touching i hi y hy)
  obtain ⟨n,rn,value⟩ := List.mem_iff_getElem.mp on
  let t : Fin p.support.length := ⟨n,rn⟩
  have uniform {c d} (r : G.Walk c d) (hr : r.IsPath) (keep : p.support[t.val]∈r.support) (same : r.length=p.length)
      (v : V) (hv : v∈r.support) (x : V) (ox : x∉r.support) (y : V) (oy : y∉r.support) (vx : G.Adj v x) : G.Adj v y := by
    have zIn : z∈r.support := by simpa only [t,value] using keep
    have count := card_add_card_compl p.support.toFinset
    have count' := card_add_card_compl r.support.toFinset
    rw [List.toFinset_card_of_nodup hp.support_nodup] at count
    rw [List.toFinset_card_of_nodup hr.support_nodup] at count'
    change p.support.length+E.card=Fintype.card V at count
    have len : r.support.length=p.support.length := by rw [r.length_support,same,←p.length_support]
    obtain ⟨_,_,all⟩ := data r hr (fun q h => by rw [same]; exact maximal q h) z degree (retain r hr same) order (by omega)
    have eqx := all x (by simpa using ox) (fun e => ox (e ▸ zIn))
    have eqy := all y (by simpa using oy) (fun e => oy (e ▸ zIn))
    obtain ⟨l,rl,ev⟩ := List.mem_iff_getElem.mp hv
    have hit : l∈contactPositions r x := (mem_contactPositions r x l).mpr ⟨rl,by rwa [←get_at r rl,ev]⟩
    rw [eqx,←eqy] at hit
    simpa only [←get_at r rl,ev] using ((mem_contactPositions r y l).mp hit).2
  have marked := rows x hx (nz hx)
  by_cases early : n<3
  · have via := interval_exchange_witnesses p hp t M q hq dis touch uniform (lo:=8) (hi:=11)
      (by decide) plen.ge (by omega) (Or.inl (by change n<8; omega))
      (Or.inr ⟨J,by simp [M],rfl⟩) (Or.inl plen.symm) (Or.inl (by decide))
    apply Graph189FourTerminalGap.impossible_of_exact p hp (off hx) (by decide) (by decide) (by omega) marked
      plen.ge rfl _ via (quota x)
    intro l hl
    have := mem_Ico.mp hl
    omega
  · have via := interval_exchange_witnesses p hp t M q hq dis touch uniform (lo:=0) (hi:=3)
      (by decide) (by omega) (by omega) (Or.inr (by change 3 ≤ n; omega)) (Or.inl rfl)
      (Or.inr ⟨I,by simp [M],rfl⟩) (Or.inr (by omega))
    apply Graph189FourTerminalGap.impossible_of_exact p hp (off hx) (by decide) (by decide) (by omega) marked
      (by omega) (by decide : 0+3=3) _ via (quota x)
    intro l hl
    have := mem_Ico.mp hl
    omega
theorem no_triangle (p : G.Walk a b) (hp : p.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (z : V) (degree : ∀ v, v≠z → 4 ≤ G.degree v)
    (retain : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length=p.length →
      ∀ w, w≠z → w∉r.support → 2 ≤ (G.neighborFinset w \ r.support.toFinset).card)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ 4)
    (order : Fintype.card V ≤ 14) (size : (p.support.toFinsetᶜ : Finset V).card=3) : False := by
  classical
  by_cases old : z∈p.support
  · exact no_triangle_through p hp maximal z old degree retain quota order size
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=3 at size
  obtain ⟨plen,routes,rows⟩ := data p hp maximal z degree (retain p hp rfl) order size
  obtain ⟨y,hy,yz⟩ := exists_mem_ne (show 1 < E.card by omega) z
  let Z : E := ⟨z,by simpa [E] using old⟩
  let Y : E := ⟨y,hy⟩
  obtain ⟨w,hw⟩ := routes Z Y (fun e => yz (congrArg Subtype.val e).symm)
  let inc := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := w.map inc
  have hq : q.IsPath := hw.isPath.map Subtype.val_injective
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    rw [show q.support=w.support.map inc from Walk.support_map _ _] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact fun h => (mem_compl.mp u.property) (List.mem_toFinset.mpr h)
  have qlen : q.support.length=3 := by
    change (w.map inc).support.length=3
    rw [Walk.support_map,List.length_map,hw.length_support]
    change Fintype.card E=3
    rwa [Fintype.card_coe]
  have e : G.Adj y p.support[3] := by
    have mark : 3∈contactPositions p y := by rw [rows y hy yz]; simp
    have edge := ((mem_contactPositions p y 3).mp mark).2
    simpa only [get_at] using edge.symm
  obtain ⟨a',b',r,hr,supp⟩ := splice_support p hp [] (p.support.take 3) (p.support.drop 3)
    (by simp) q hq dis (by simp) (by
      intro v hv
      have head : (p.support.drop 3).head?=some p.support[3] := by simp [List.head?_drop]
      have value : p.support[3]=v := by simpa only [head,Option.mem_def,Option.some.injEq] using hv
      exact value ▸ e)
  have rz : z∈r.support := by
    rw [supp,List.nil_append,List.mem_append]
    exact Or.inl (show inc Z ∈ q.support from q.start_mem_support)
  have rr : r.support.length=p.support.length := by rw [supp]; simp [qlen,plen]
  have len : r.length=p.length := by have := p.length_support; have := r.length_support; omega
  have aSize := card_add_card_compl p.support.toFinset
  have bSize := card_add_card_compl r.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at aSize
  rw [List.toFinset_card_of_nodup hr.support_nodup] at bSize
  change p.support.length+E.card=Fintype.card V at aSize
  apply no_triangle_through r hr (fun q h => by rw [len]; exact maximal q h) z rz degree
    (fun q h same => retain q h (same.trans len)) quota order (by omega)
end Graph189FourLowTriangle
end

section
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189FourProtected
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {a b : V}
theorem uniform (Q : G.Walk a b) (hQ : Q.IsPath) (t : Fin Q.support.length)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → Q.support[t.val] ∈ r.support → r.length ≤ Q.length)
    (low : G.degree Q.support[t.val] < G.secondSmallestDegree) (k4 : G.secondSmallestDegree=4)
    (cap : EvenBoundRight G) (order : Fintype.card V ≤ 14)
    (size : (Q.support.toFinsetᶜ : Finset V).card=3) :
    let E := (Q.support.toFinsetᶜ : Finset V)
    (∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian) ∧
      ∃ M : Finset (Fin Q.support.length), M.card=2 ∧
        ∀ w∈E, ∀ i : Fin Q.support.length, G.Adj Q.support[i.val] w ↔ i∈M := by
  classical
  let E := (Q.support.toFinsetᶜ : Finset V)
  let H := G.induce (E : Set V)
  change E.card=3 at size
  have out (w : V) (hw : w∈E) : w∉Q.support := by simpa [E] using hw
  have deg (w : E) : 2 ≤ H.degree w := by
    have h := protected_exterior_minimum Q hQ t maximal low cap w
    rw [k4] at h
    exact h
  have routes (x y : E) (ne : x≠y) : ∃ q : H.Walk x y, q.IsHamiltonian := by
    apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=H) le_top _
      (Graph189TerminalLeafClosure.complete_prescribed x y ne)
    intro u v _ _
    change Fintype.card E+1 ≤ H.degree u+H.degree v
    rw [Fintype.card_coe,size]
    have := deg u
    have := deg v
    omega
  refine ⟨routes,uniform_contacts_of_order Q hQ t maximal E out (by omega) routes 2 (by omega)
    (by rw [size]; omega) ?_⟩
  intro w hw
  have ne : w ≠ Q.support[t.val] := fun e => out w hw (e ▸ List.getElem_mem _)
  have high := (degree_pair (G:=G) w _ ne).resolve_right (Nat.not_le.mpr low)
  have d := Graph189DenseExteriorOrder.neighbors_on_path Q E
    (fun _ _ x _ nx => by simpa [E] using nx) hw
  rw [size] at d
  omega
theorem traceable_of_two_deletion (hc : G.Connected) (z : V) (zdeg : G.degree z=2)
    (k4 : G.secondSmallestDegree=4) (cap : EvenBoundRight G)
    {c d : {v : V | v≠z}} (P : (G.induce {v : V | v≠z}).Walk c d) (hP : P.IsHamiltonian) :
    Traceable G := by
  classical
  by_contra nontrace
  have order : Fintype.card V ≤ 13 := by
    have bound := Graph189QuadraticOrder.rooted hc z 4 (fun v => by simpa [k4] using cap v)
    rw [zdeg] at bound
    omega
  obtain ⟨a,b,p,hp,t,eq,longest⟩ := exists_longest_through G z
  let E := (p.support.toFinsetᶜ : Finset V)
  have mx : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length :=
    fun r hr h => longest r hr (eq ▸ h)
  have low : G.degree p.support[t.val] < G.secondSmallestDegree := by rw [eq,zdeg,k4]; decide
  have gap := protected_size_of_traceable_deletion z (by omega) P hP p hp longest
  rw [zdeg] at gap
  change 1+2+(2+1)*E.card ≤ Fintype.card V at gap
  have omitted : E.Nonempty := by
    by_contra empty
    apply nontrace
    refine ⟨a,b,p,hp.isHamiltonian_of_mem (fun x => ?_)⟩
    by_contra no
    exact empty ⟨x,by simpa [E] using no⟩
  obtain ⟨x,hx⟩ := omitted
  let X : E := ⟨x,hx⟩
  have deg := protected_exterior_minimum p hp t mx low cap X
  rw [k4] at deg
  have ub := (G.induce (E : Set V)).degree_lt_card_verts X
  change (G.induce (E : Set V)).degree X < Fintype.card E at ub
  rw [Fintype.card_coe] at ub
  change 2 ≤ (G.induce (E : Set V)).degree X at deg
  have size : E.card=3 := by omega
  obtain ⟨routes,M,sz,links⟩ := uniform p hp t mx low k4 cap (by omega) size
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  have common {i j} (r : G.Walk i j) (hr : r.IsPath) (retained : p.support[t.val]∈r.support)
      (same : r.length=p.length) (v : V) (hv : v∈r.support) (w : V) (hw : w∉r.support)
      (u : V) (hu : u∉r.support) (vw : G.Adj v w) : G.Adj v u := by
    have count := card_add_card_compl r.support.toFinset
    rw [List.toFinset_card_of_nodup hr.support_nodup] at count
    have len : r.support.length=p.support.length := by rw [r.length_support,same,←p.length_support]
    obtain ⟨i,hi,atZ⟩ := List.mem_iff_getElem.mp (show z∈r.support from eq ▸ retained)
    let T : Fin r.support.length := ⟨i,hi⟩
    have lo : G.degree r.support[T.val] < G.secondSmallestDegree := by change G.degree r.support[i] < _; rw [atZ,zdeg,k4]; decide
    have mx' : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → r.support[T.val]∈q.support → q.length ≤ r.length := by
      intro _ _ q hq ht
      rw [same]
      apply longest q hq
      simpa only [T,atZ] using ht
    obtain ⟨_,_,_,both⟩ := uniform r hr T mx' lo k4 cap (by omega) (by omega)
    obtain ⟨l,hl,ev⟩ := List.mem_iff_getElem.mp hv
    rw [←ev] at vw ⊢
    exact (both u (by simpa using hu) ⟨l,hl⟩).mpr ((both w (by simpa using hw) ⟨l,hl⟩).mp vw)
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < E.card by omega) x
  let Y : E := ⟨y,hy⟩
  obtain ⟨w,hw⟩ := routes X Y (fun e => ne (congrArg Subtype.val e).symm)
  let inc := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := w.map inc
  have hq : q.IsPath := hw.isPath.map Subtype.val_injective
  have outside {v : V} (h : v∈E) : v∉p.support := by simpa [E] using h
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    rw [show q.support=w.support.map inc from Walk.support_map _ _] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact outside u.property
  have qlen : q.support.length=3 := by
    change (w.map inc).support.length=3
    rw [Walk.support_map,List.length_map,hw.length_support]
    change Fintype.card E=3
    rwa [Fintype.card_coe]
  have touch (i : Fin p.support.length) (hi : i∈M) :
      G.Adj p.support[i.val] x ∧ G.Adj p.support[i.val] y := ⟨(links x hx i).mpr hi,(links y hy i).mpr hi⟩
  let A := M.orderEmbOfFin (show M.card=1+1 from sz)
  have mem (i : Fin 2) : A i∈M := M.orderEmbOfFin_mem sz i
  have adj (i : Fin 2) := touch (A i) (mem i)
  have first := (protected_contact_internal p hp t mx (outside hx) _ (adj 0).1).1
  have last := (protected_contact_internal p hp t mx (outside hx) _ (adj (Fin.last 1)).1).2
  have space (i : Fin 1) := protected_contact_spacing p hp t mx (outside hx) _ _ (A.strictMono i.castSucc_lt_succ)
    (adj i.castSucc).1 (adj i.succ).1
  obtain ⟨lo,hi,nonempty,bound,len,safe,lb,ub,one,unmarked⟩ := locate_tight_protected_gap t M
    (j:=1) (m:=3) sz (by decide) first last space
    (fun h => by have ql := protected_prefix_of_detour p hp t mx _ h q hq dis (adj 0).2.symm; simpa only [qlen] using ql)
    (fun h => by have ql := protected_suffix_of_detour p hp t mx _ h q hq dis (adj _).1; simpa only [qlen] using ql)
    (fun i h => by have ql := protected_interval_of_detour p hp t mx _ _ (A.strictMono i.castSucc_lt_succ) h
                    q hq dis (adj i.castSucc).1 (adj i.succ).2.symm; simpa only [qlen] using ql)
    (by omega)
  have witnesses := interval_exchange_witnesses p hp t M q hq dis touch common nonempty bound
    (len.trans qlen.symm) safe lb ub one
  let I := A 0
  let J := A (Fin.last 1)
  have spaced : I.val+2 ≤ J.val := space 0
  have neq : I≠J := fun e => by rw [e] at spaced; omega
  have pair : M={I,J} := by
    symm
    apply eq_of_subset_of_card_le (by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact mem 0
      obtain rfl := mem_singleton.mp h
      exact mem (Fin.last 1))
    rw [card_pair neq,sz]
  have mark : contactPositions p x = {I.val,J.val} := by
    ext l
    constructor
    · intro h
      obtain ⟨hl,edge⟩ := (mem_contactPositions p x l).mp h
      have inM := (links x hx ⟨l,hl⟩).mp (by simpa [get_at] using edge)
      rw [pair] at inM
      simpa only [mem_insert,mem_singleton,Fin.ext_iff] using inM
    · intro h
      rcases mem_insert.mp h with rfl|other
      · exact (mem_contactPositions p x I.val).mpr ⟨I.isLt,by simpa [get_at] using (adj 0).1⟩
      have e := mem_singleton.mp other
      subst l
      exact (mem_contactPositions p x J.val).mpr ⟨J.isLt,by rw [←get_at p J.isLt]; exact (adj (Fin.last 1)).1⟩
  have range : lo+3=hi := by rw [←len,Nat.add_sub_of_le nonempty.le]
  refine Graph189FourTerminalGap.impossible p hp (outside hx) (i:=I.val) (j:=J.val) (lo:=lo) (hi:=hi) first spaced last mark bound range ?_ witnesses ?_
  · intro l hl
    have h := mem_Ico.mp hl
    have old := unmarked I (mem 0)
    have next := unmarked J (mem (Fin.last 1))
    omega
  · simpa only [k4] using cap x
end Graph189FourProtected
end
