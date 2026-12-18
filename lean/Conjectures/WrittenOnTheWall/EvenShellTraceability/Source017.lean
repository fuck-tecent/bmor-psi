import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source016

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
namespace Graph189ThreeCut
theorem sharp_numerical {x y k : ℤ} (deg : 26 ≤ k)
    (region : (5*k-6 ≤ x+y) ∨ (38 ≤ k ∧ 5*k-15 ≤ x+y) ∨ (67 ≤ k ∧ 5*k-25 ≤ x+y))
    (nonnegative : 0 ≤ x) (oriented : x ≤ y) (product : x*y ≤ k*x+3*k*k) :
    3*k < y ∧ 9*k-15+x<3*y ∧ (x ≤ k → 6*k+x<2*y) := by
  have yy := mul_nonneg nonnegative (sub_nonneg.mpr oriented)
  have upper : 13*x≤30*k := by
    by_contra! high
    have h := mul_nonneg (show 0≤13*x-30*k by omega) (show 0≤13*x+17*k by omega)
    nlinarith only [h,yy,product,sq_nonneg (k-1),deg]
  rcases region with h|h|h
  · obtain ⟨small,large⟩ := numerical deg nonnegative oriented h product
    omega
  · obtain ⟨hk,sum⟩ := h
    have up : x≤3*k-27 := by
      by_contra! bad
      have eq : k=38 := by omega
      have xx : x=87 := by omega
      rw [eq,xx] at product
      omega
    have small : x ≤ k+11 := by
      by_contra! high
      have q := mul_nonneg (show 0 ≤ x-k-12 by omega) (show 0≤3*k-27-x by omega)
      have t := mul_nonneg nonnegative (show 0 ≤ x+y-5*k+15 by omega)
      nlinarith only [product,q,t,hk]
    omega
  · obtain ⟨hk,sum⟩ := h
    have small : x ≤ k+18 := by
      by_contra! high
      have q := mul_nonneg (show 0 ≤ x-k-19 by omega) (show 0≤3*k-44-x by omega)
      have t := mul_nonneg nonnegative (show 0 ≤ x+y-5*k+25 by omega)
      nlinarith only [product,q,t,hk]
    omega
end Graph189ThreeCut
open SimpleGraph Finset
namespace Graph189ThreeCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
def HighOrder (k n : ℕ) : Prop :=
  5*k ≤ n+2 ∨ (38 ≤ k ∧ 5*k ≤ n+11) ∨ (67 ≤ k ∧ 5*k ≤ n+21)
theorem quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card = G.vertexConnectivity) (three : S.card=3)
    (cap : EvenBound G)
    (degree : 26 ≤ G.secondSmallestDegree) (region : HighOrder G.secondSmallestDegree (Fintype.card V))
    (orient : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ≤
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card) :
    let k : ℤ := G.secondSmallestDegree
    let x : ℤ := (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
    let y : ℤ := (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
    3*k < y ∧ 9*k-15+x<3*y ∧ (x ≤ k → 6*k+x<2*y) := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  have smaller (T : Finset V) (lt : T.card < S.card) := Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have natProd := cut.high_product hc smaller cap
  change X.card*Y.card ≤ X.card*k+S.card*(k*k) at natProd
  rw [three] at natProd
  have prod : (X.card:ℤ)*Y.card ≤ (k:ℤ)*X.card+3*k*k := by
    exact_mod_cast (show X.card*Y.card ≤ k*X.card+3*k*k by simpa only [Nat.mul_comm X.card k,Nat.mul_assoc] using natProd)
  have total := Graph189MinimumQuotas.high_population_lower cut
  change (Fintype.card V:ℤ)-S.card-1 ≤ (X.card:ℤ)+Y.card at total
  rw [three] at total
  change 26 ≤ k at degree
  change HighOrder k (Fintype.card V) at region
  change 3*(k:ℤ) < Y.card ∧ 9*(k:ℤ)-15+X.card<3*(Y.card:ℤ) ∧
    ((X.card:ℤ) ≤ k → 6*(k:ℤ)+X.card<2*(Y.card:ℤ))
  rcases region with h|h|h
  · exact sharp_numerical (by exact_mod_cast degree) (Or.inl (by omega))
      (Int.natCast_nonneg X.card) (show (X.card:ℤ) ≤ Y.card by exact_mod_cast orient) prod
  · obtain ⟨h1,h2⟩ := h
    exact sharp_numerical (by exact_mod_cast degree) (Or.inr (Or.inl ⟨by omega,by omega⟩))
      (Int.natCast_nonneg X.card) (show (X.card:ℤ) ≤ Y.card by exact_mod_cast orient) prod
  · obtain ⟨h1,h2⟩ := h
    exact sharp_numerical (by exact_mod_cast degree) (Or.inr (Or.inr ⟨by omega,by omega⟩))
      (Int.natCast_nonneg X.card) (show (X.card:ℤ) ≤ Y.card by exact_mod_cast orient) prod
theorem order_room {k n : ℕ} (hk : 26 ≤ k) (hr : HighOrder k n) : 4*k+4 < n := by
  rcases hr with h|h|h <;> omega
end Graph189ThreeCut
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ThreeCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
def Supported (k n : ℕ) : Prop :=
  (26 ≤ k ∧ HighOrder k n) ∨ Graph189ThreeCutThresholds.Certified k n
theorem supported_quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card = G.vertexConnectivity) (three : S.card=3)
    (cap : EvenBound G)
    (region : Supported G.secondSmallestDegree (Fintype.card V))
    (orient : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ≤
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card) :
    let k : ℤ := G.secondSmallestDegree
    let x : ℤ := (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
    let y : ℤ := (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
    3*k < y ∧ 9*k-15+x<3*y ∧ (x ≤ k → 6*k+x<2*y) := by
  rcases region with ⟨degree,region⟩ | region
  · exact quotas hc cut minimum three cap degree region orient
  · exact Graph189ThreeCutThresholds.quotas hc cut minimum three cap region orient
theorem supported_room {k n : ℕ} (region : Supported k n) : 4*k+4 < n :=
  region.elim (fun h => order_room h.1 h.2) Graph189ThreeCutThresholds.order_room
def Covered (k n : ℕ) : Prop := Supported k n ∨ (33 ≤ k ∧ k≤36 ∧ 5*k ≤ n+11)
theorem covered_room {k n : ℕ} (region : Covered k n) : 4*k+4 < n := by
  rcases region with old|⟨lo,_,floor⟩
  · exact supported_room old
  · omega
theorem covered_quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card = G.vertexConnectivity) (three : S.card=3)
    (cap : EvenBound G)
    (region : Covered G.secondSmallestDegree (Fintype.card V))
    (orient : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ≤
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card) :
    let k : ℤ := G.secondSmallestDegree
    let x : ℤ := (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
    let y : ℤ := (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
    3*k < y ∧ (9*k-15+x<3*y ∨ ((A.card:ℤ)<2*k ∧ 12*k<2*x+3*y+12)) ∧ (x ≤ k → 6*k+x<2*y) := by
  rcases region with old|⟨lo,hi,floor⟩
  · obtain ⟨big,privateBound,last⟩ := supported_quotas hc cut minimum three cap old orient
    exact ⟨big,Or.inl privateBound,last⟩
  · exact Graph189ThreeDensityWindow.quotas hc cut minimum three cap lo hi floor orient
def PortQuotas (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) : Prop :=
  let k : ℤ := G.secondSmallestDegree
  let x : ℤ := (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
  let y : ℤ := (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
  3*k < y ∧ (9*k-15+x<3*y ∨ ((A.card:ℤ)<2*k ∧ 12*k<2*x+3*y+12)) ∧
    ∀ i∈S, (∀a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a i) → 6*k+x<2*y+2
theorem covered_port_quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (three : S.card=3)
    (cap : ∀v,G.distEven v≤1+G.secondSmallestDegree)
    (region : Covered G.secondSmallestDegree (Fintype.card V))
    (orient : (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
      (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card) : PortQuotas G A B S := by
  obtain ⟨big,privateBound,last⟩ := covered_quotas hc cut minimum three cap region orient
  refine ⟨big,privateBound,?_⟩
  intro i hi all
  have smaller (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  obtain ⟨b,hb,bi⟩ := (cut.contacts_of_minimum smaller hi).2
  have few := Graph189PortDifference.common_label_capacity hc cut
    (X:=A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)) (filter_subset _ _)
    (fun v hv => all v (mem_filter.mp hv).1 (mem_filter.mp hv).2) hb bi
    (fun v => by simpa only [Nat.add_comm 1] using cap v)
  have h := last (by exact_mod_cast few)
  omega
theorem ports_of_quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card = G.vertexConnectivity) (three : S.card=3)
    (deletion : ∀ z : V, (G.induce {v : V | v≠z}).Connected)
    (cap : EvenBound G)
    (roomOrder : 4*G.secondSmallestDegree+4 < Fintype.card V)
    (data : PortQuotas G A B S) :
    (∃ i∈S, ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a i) ∧
    (∃ a∈A, G.secondSmallestDegree ≤ G.degree a ∧ ∀ i∈S, G.Adj a i) ∧
    ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → 2≤(S.filter (G.Adj a)).card := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  change 3*(k:ℤ) < Y.card ∧ (9*(k:ℤ)-15+X.card<3*(Y.card:ℤ) ∨
      ((A.card:ℤ)<2*k ∧ 12*(k:ℤ)<2*X.card+3*Y.card+12)) ∧
    (∀i∈S, (∀a∈A,k ≤ G.degree a → G.Adj a i) → 6*(k:ℤ)+X.card<2*(Y.card:ℤ)+2) at data
  obtain ⟨largeY,notPrivate,notResidual⟩ := data
  have big : S.card*k < Y.card := by
    rw [three]
    exact_mod_cast largeY
  have nbig : (S.card+1)*k+S.card+1 < Fintype.card V := by
    rw [three]
    exact roomOrder
  have big' := big.trans_le (card_le_card (show Y⊆B from filter_subset _ _))
  have sm (T : Finset V) (lt : T.card < S.card) := Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have cp (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm] using cap v
  have contacts (i : V) (hi : i∈S) := Graph189HighLabel.all_labels_in_order_range hc cut deletion sm cp big' nbig hi
  have debit (a : V) (ha : a∈A) := Graph189BoundaryDebit.even_quota hc cut sm cp (Y:=Y) (filter_subset _ _) ha
  have common : ∃ i∈S, ∀ a∈A, k ≤ G.degree a → G.Adj a i := by
    by_contra! no
    have missed (i : V) (hi : i∈S) : ∃ y∈X, ¬G.Adj y i := by
      obtain ⟨y,ya,high,absent⟩ := no i hi
      exact ⟨y,mem_filter.mpr ⟨ya,high⟩,absent⟩
    rcases Graph189CutFamilies.singleton_or_two_missing hc cut sm deletion cap big nbig with singles|few
    · have privatePorts (a : V) (aa : a∈A) (ah : k ≤ G.degree a) : (Graph189PortLabels.support G S a).card≤1 := by
        have h := singles a (mem_filter.mpr ⟨aa,ah⟩)
        have equal : ((Graph189PortLabels.support G S a).filter (fun i => ∃ y∈X, ¬G.Adj y i))=Graph189PortLabels.support G S a :=
          filter_eq_self.mpr (fun i hi => missed i (mem_filter.mp hi).1)
        rwa [equal] at h
      have q := Graph189PrivateQuota.private_from_residual hc cut cp contacts privatePorts debit
      change ((X.card:ℤ)+Y.card)*S.card ≤ ((S.card:ℤ)*k-S.card*((S.card:ℤ)-1)+X.card+1)*S.card+X.card at q
      rw [three] at q
      rcases notPrivate with old | ⟨smallA,strong⟩
      · omega
      · have density := Graph189ThreePrivateDensity.dense_private_quota hc cut sm three
          (by exact_mod_cast smallA) cp contacts privatePorts
        change 2*X.card+3*Y.card+12≤12*k at density
        omega
    · have equal : (S.filter (fun i => ∃ y∈X, ¬G.Adj y i))=S := filter_eq_self.mpr missed
      rw [equal,three] at few
      omega
  obtain ⟨i,hi,all⟩ := common
  have full : ∃ a∈A, k ≤ G.degree a ∧ ∀ j∈S, G.Adj a j := by
    by_contra! no
    let C : Finset V := {i}
    have cs : C⊆S := singleton_subset_iff.mpr hi
    have size : (S \ C).card=2 := by
      have h := card_sdiff_add_card_eq_card cs
      simpa [C,three] using h
    have privatePorts (a : V) (aa : a∈A) (ah : k ≤ G.degree a) : (Graph189PortLabels.support G S a \ C).card≤1 := by
      let T := Graph189PortLabels.support G S a
      have mem : i∈T := mem_filter.mpr ⟨hi,all a aa ah⟩
      obtain ⟨j,js,miss⟩ := no a aa ah
      have sub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun eq =>
        miss (mem_filter.mp (show j∈T from eq ▸ js)).2⟩
      have h := card_lt_card sub
      change (T \ C).card≤1
      have csub : C⊆T := singleton_subset_iff.mpr mem
      have r := card_sdiff_add_card_eq_card csub
      rw [show C.card=1 from card_singleton i] at r
      omega
    obtain ⟨z,hz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
    have low := Graph189CutSides.connectivity_le_degree (G:=G) z
    have enough : 2 ≤ G.secondSmallestDegree := by omega
    have residual := Graph189TwoResidual.strict_quota hc cut C cs
      (card_pos.mp (by omega)) cp (fun j hj => contacts j (mem_sdiff.mp hj).1)
      (fun a ha high j hj => (mem_singleton.mp hj).symm ▸ all a ha high) privatePorts debit
      three (card_singleton _) enough
    change 2*Y.card+2≤6*k+X.card at residual
    have contradiction := notResidual i hi all
    omega
  obtain ⟨a,aa,ah,whole⟩ := full
  refine ⟨⟨i,hi,all⟩,⟨a,aa,ah,whole⟩,?_⟩
  intro v hv vh
  have wholeSet : Graph189PortLabels.support G S a=S := filter_eq_self.mpr whole
  have near (y : V) (hy : y∈Y) : G.dist v y≤4 := by
    have upper := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=v) (v:=y)).trans (diameter_le_five hc cap)
    have far : G.dist v y≠5 := by
      intro eq
      exact (five_endpoints hc cp v y eq).elim (not_lt_of_ge vh) (not_lt_of_ge (mem_filter.mp hy).2)
    omega
  have h := Graph189PortDifference.one_new_label (Y:=Y) hc cut (filter_subset _ _) hv aa near
    (fun j hj => (cut.contacts_of_minimum sm hj).1) cp big
  rw [wholeSet] at h
  have sz := card_sdiff_add_card_eq_card (show Graph189PortLabels.support G S v⊆S from filter_subset _ _)
  change 2≤(Graph189PortLabels.support G S v).card
  omega
end Graph189ThreeCut
open SimpleGraph Finset
namespace Graph189ThreeCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem excludes_from_quotas (hc : G.Connected)
    (cap : MaxEvenBound G)
    (three : G.vertexConnectivity=3) (roomOrder : 4*G.secondSmallestDegree+4 < Fintype.card V)
    (rows : ∀ {A B S : Finset V}, Graph189CutSides.CutSides G A B S → S.card=G.vertexConnectivity →
      (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
        (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card → PortQuotas G A B S) : False := by
  classical
  let k := G.secondSmallestDegree
  let H (P : Finset V) := P.filter (fun v => k ≤ G.degree v)
  have room : G.vertexConnectivity < Fintype.card V-1 := by omega
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have deletion (z : V) : (G.induce {v : V | v≠z}).Connected := by
    have same : {v : V | v∉({z} : Finset V)} = {v : V | v≠z} := by ext v; simp
    rw [←same]
    apply Graph189CutSides.connected_after_smaller_deletion (G:=G) ({z} : Finset V)
    simp [three]
  have uniform (W F T : Finset V) (cut : Graph189CutSides.CutSides G W F T)
      (eq : T.card=G.vertexConnectivity) (orientation : (H W).card≤(H F).card) :=
    (ports_of_quotas hc cut eq (eq.trans three) deletion point roomOrder (rows cut eq orientation)).2.2
  obtain ⟨U,F,S,minimum,sides⟩ := Graph189GraphPopulation.minimum_sides (G:=G) room
  have select : ∃ A B : Finset V, Graph189CutSides.CutSides G A B S ∧ (H A).card≤(H B).card := by
    rcases le_total (H U).card (H F).card with h|h
    · exact ⟨U,F,sides,h⟩
    · exact ⟨F,U,sides.swap,h⟩
  obtain ⟨A,B,cut,orient⟩ := select
  have ss := minimum.trans three
  obtain ⟨common,full,_⟩ := ports_of_quotas hc cut minimum ss deletion point roomOrder (rows cut minimum orient)
  obtain ⟨i,hi,all⟩ := common
  obtain ⟨a,aa,ah,whole⟩ := full
  have giant := (rows cut minimum orient).1
  have many : S.card*G.secondSmallestDegree < (H B).card := by
    rw [ss]
    exact_mod_cast giant
  have point' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by have h := point v; omega
  obtain ⟨j,_,b,hb,bh,support,enough⟩ := Graph189FullLabelExit.full_exit hc cut point'
    (by omega) many aa ah whole hi all
  exact Graph189FourCut.private_recut hc cut minimum point (by omega) hb bh support enough uniform
theorem excludes_covered (hc : G.Connected)
    (cap : MaxEvenBound G)
    (three : G.vertexConnectivity=3) (region : Covered G.secondSmallestDegree (Fintype.card V)) : False :=
  excludes_from_quotas hc cap three (covered_room region) (fun cut minimum orient =>
    covered_port_quotas hc cut minimum (minimum.trans three)
      (fun v => (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap) region orient)
theorem excludes_supported (hc : G.Connected)
    (cap : MaxEvenBound G)
    (three : G.vertexConnectivity=3) (region : Supported G.secondSmallestDegree (Fintype.card V)) : False :=
  excludes_covered hc cap three (Or.inl region)
theorem excludes_high (hc : G.Connected)
    (cap : MaxEvenBound G)
    (three : G.vertexConnectivity=3) (degree : 26 ≤ G.secondSmallestDegree)
    (region : HighOrder G.secondSmallestDegree (Fintype.card V)) : False :=
  excludes_supported hc cap three (Or.inl ⟨degree,region⟩)
end Graph189ThreeCut
end

section
namespace Graph189CompletionLinkedFour
open SimpleGraph Finset Graph189ExteriorDegreeCycle Graph189UniversalCycle
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem completion (w : V) {z : V} (C : (completeAt G w).Walk z z) (hc : C.IsCycle)
    (maximal : ∀ v (R : (completeAt G w).Walk v v), R.IsCycle → R.length ≤ C.length)
    (cap : EvenBoundRight G) {l d : ℕ}
    (min : ∀ v : {x : V | x ≠ w}, d ≤ G.degree v.val)
    (three : 3 ≤ l) (ratio : 3*l ≤ G.secondSmallestDegree+2)
    (low : 2*l+2 ≤ d) (gap : G.secondSmallestDegree+6≤2*d)
    (edge : ∀ {u v : {x : V | x ≠ w}} (p : (G.induce {x : V | x ≠ w}).Walk u v), p.IsPath →
      (∀ {a b}, ∀ q : (G.induce {x : V | x ≠ w}).Walk a b, q.IsPath → q.length ≤ p.length) →
      ∃ a ∉ p.support, ∃ b ∉ p.support, (G.induce {x : V | x ≠ w}).Adj a b) :
    Graph189LinkedExterior.Linked ((completeAt G w).induce {t : V | t∉C.support}) l := by
  classical
  let H := G.induce {x : V | x ≠ w}
  obtain ⟨u,v,p,hp,_,support,longest⟩ := longest_in_deletion G w C hc maximal
  let high (a : {x : V | x ≠ w}) := G.secondSmallestDegree ≤ G.degree a.val
  have pair (a b : {x : V | x ≠ w}) (ne : a≠b) : high a ∨ high b :=
    degree_pair (G:=G) a.val b.val (fun eq => ne (Subtype.ext eq))
  have hd (a : {x : V | x ≠ w}) (h : high a) : G.secondSmallestDegree ≤ H.degree a+1 :=
    h.trans (degree_le_deletion_add_one w a)
  have md (a : {x : V | x ≠ w}) : d ≤ H.degree a+1 := (min a).trans (degree_le_deletion_add_one w a)
  have caps (a : {x : V | x ≠ w}) : (univ.filter (fun z => H.dist a z=2)).card ≤ G.secondSmallestDegree :=
    induced_second_layer (G:=G) {x : V | x ≠ w} a (cap a.val)
  have linked := Graph189DeletionLinked.exterior p hp (fun q => longest _ _ q)
    (edge p hp (fun q => longest _ _ q)) high pair hd md caps three ratio low gap
  let U := {t : {v : V | v ≠ w} | t∉p.support.toFinset}
  let W := {t : V | t∉C.support}
  let f : H.induce U →g (completeAt G w).induce W := {
    toFun := fun t => ⟨t.val.val,fun h => t.property (List.mem_toFinset.mpr ((support _).mpr h))⟩
    map_rel' := fun h => Or.inl h }
  apply Graph189LinkedExterior.map f _ linked
  intro a b eq
  exact Subtype.ext (Subtype.ext (congrArg (fun x : W => x.val) eq))
theorem critical_fixed (w : V) {z : V}
    (C : (completeAt G w).Walk z z) (hc : C.IsCycle)
    (maximal : ∀ v (R : (completeAt G w).Walk v v), R.IsCycle → R.length ≤ C.length)
    (notTrace : ¬Traceable G)
    (cap : EvenBoundRight G)
    {l : ℕ} (three : 3 ≤ l) (ratio : 3*l ≤ G.secondSmallestDegree+2)
    (room : 2*l+2 ≤ G.minDegree)
    (gap : G.secondSmallestDegree+6≤2*G.minDegree) (k5 : 5 ≤ G.secondSmallestDegree) :
    Graph189LinkedExterior.Linked ((completeAt G w).induce {t : V | t∉C.support}) l := by
  have md (a : {x : V | x ≠ w}) : G.minDegree ≤ G.degree a.val := G.minDegree_le_degree a.val
  apply completion w C hc maximal cap md three ratio room gap
  intro u v p hp longest
  have half (a : V) : G.secondSmallestDegree < 2*G.degree a := by
    have := G.minDegree_le_degree a
    omega
  have paths := high_min_all_paths_gap notTrace (by omega) cap half
  have missing := deletion_gap w p hp paths
  by_contra! independent
  have small := independent_omits_at_most_two w p hp longest independent (by omega) cap
  omega
end Graph189CompletionLinkedFour
end

section
open SimpleGraph Finset Graph189ExteriorDegreeCycle Graph189UniversalCycle
namespace Graph189LowConnectivityLift
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem minimum_deletion (hc : G.Connected) (z : V) (least : G.degree z=G.minDegree)
    (small : 3 ≤ G.vertexConnectivity) (big : G.vertexConnectivity≤4)
    (degree : 20 ≤ G.secondSmallestDegree)
    (threshold : G.vertexConnectivity=3 ∨ 30 ≤ G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    (room : G.vertexConnectivity < Fintype.card V-1)
    (nontrace : ¬Traceable G)
    (absent : ¬∃ a b, ∃ p : (G.induce {v : V | v≠z}).Walk a b,p.IsHamiltonian) :
    (G.vertexConnectivity+2)*(G.secondSmallestDegree-(G.vertexConnectivity+1)+2)-1 ≤ Fintype.card V := by
  classical
  let s := G.vertexConnectivity
  let k := G.secondSmallestDegree
  change (s+2)*(k-(s+1)+2)-1 ≤ Fintype.card V
  change 20 ≤ k at degree
  change 3 ≤ s at small
  change s≤4 at big
  change s=3 ∨ 30 ≤ k at threshold
  by_cases free : ∀ T : Finset V, T.card=s → z∈T → (G.induce {v : V | v∉T}).Connected
  · have conn := completeAt_connectivity_add_one z room free
    have bound := Graph189ConeLinkedOrder.order (completeAt G z) z (l:=s+1) (d:=k)
      (by omega) (by omega) (secondDegree_le_completeAt_minDegree z least) conn
      (fun _ C hC max => Graph189CompletionLinked.minimum_fixed z least C hC max nontrace absent cap
        (by omega) (by change 3*(s+1) ≤ k+2; omega) (by change 2*(s+1)+2 ≤ k; omega)
        (by change 6 ≤ k; omega))
    exact bound
  · push Not at free
    obtain ⟨T,size,zt,bad⟩ := free
    have living : ∃ v, v∉T := by
      by_contra! all
      have allT := eq_univ_iff_forall.mpr all
      rw [allT,card_univ] at size
      change s < Fintype.card V-1 at room
      omega
    obtain ⟨A,B,sides⟩ := Graph189CutSides.exists_cutSides_of_disconnected T living bad
    have bound := sides.anchor_degree
      (fun U lt => Graph189CutSides.connected_after_smaller_deletion (G:=G) U (lt.trans_eq size))
      (fun v => by have h := cap v; omega) zt
    change k+1 ≤ G.degree z+T.card at bound
    rw [least,size] at bound
    have crit : 3*G.vertexConnectivity<2*(G.minDegree+1) := by change 3*s < _; omega
    obtain ⟨w,conn⟩ := Graph189CriticalConnectivity.exists_completion (G:=G) room crit
    have ord := Graph189ConeLinkedOrder.order (completeAt G w) w (l:=s+1) (d:=G.minDegree)
      (by omega) (by omega) (minDegree_le_completeAt w) conn
      (fun _ C hC max => Graph189CompletionLinkedFour.critical_fixed w C hC max nontrace cap
        (by omega) (by change 3*(s+1) ≤ k+2; omega) (by omega)
        (by change k+6≤2*G.minDegree; omega) (by omega))
    change (s+2)*(G.minDegree-(s+1)+2)-1 ≤ Fintype.card V at ord
    by_cases tied : k ≤ G.minDegree
    · have cmp := Nat.mul_le_mul_left (s+2)
        (show k-(s+1)+2 ≤ G.minDegree-(s+1)+2 by omega)
      omega
    exfalso
    have low : G.degree z < G.secondSmallestDegree := by rw [least]; change _ < k; omega
    obtain ⟨_,_,_,_,_,_,r,_,_,rmax,_,debit⟩ := sides.low_cut_deficit hc
      (fun U lt => Graph189CutSides.connected_after_smaller_deletion (G:=G) U (lt.trans_eq size))
      (fun v => by have h := cap v; omega) zt low
    change Fintype.card V+k*(k-G.degree z)≤2*k+(k+1)*r at debit
    rw [least] at debit
    rw [size] at rmax
    have upper := debit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (k+1) rmax) (2*k))
    have ds : k-G.minDegree=1 ∨ k-G.minDegree=2 ∨ k-G.minDegree=3 := by omega
    have bys : s=3 ∨ s=4 := by omega
    rcases bys with h|h <;> rw [h] at ord upper <;>
      rcases ds with d|d|d <;> rw [d] at upper <;> omega
end Graph189LowConnectivityLift
end

section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ThreeConnectivity
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (connected : G.Connected)
    (cap : MaxEvenBound G)
    (degree : 38 ≤ G.secondSmallestDegree) (three : G.vertexConnectivity=3) :
    Traceable G := by
  classical
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have least : G.degree z=G.minDegree := hz.symm
  obtain ⟨u,ne⟩ := exists_ne z
  have size : G.secondSmallestDegree < Fintype.card V := by
    rcases degree_pair (G:=G) u z ne with h|h
    · exact lt_of_le_of_lt h (G.degree_lt_card_verts u)
    · exact lt_of_le_of_lt h (G.degree_lt_card_verts z)
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  by_contra fail
  by_cases near : ∃ a b, ∃ p : (G.induce {v : V | v≠z}).Walk a b,p.IsHamiltonian
  · obtain ⟨a,b,p,hp⟩ := near
    have delta := Graph189RootedSplice.connectivity_le_degree (G:=G) z
    exact fail (Graph189RootedSplice.traceable_of_hamiltonian_minimum_deletion connected cap
      (by omega) z least (by omega) p hp)
  · have lower := Graph189LowConnectivityLift.minimum_deletion connected z least
      (by omega) (by omega) (by omega) (Or.inl three) point (by omega) fail near
    rw [three] at lower
    exact Graph189ThreeCut.excludes_high connected cap three (by omega)
      (Or.inr (Or.inl ⟨degree,by omega⟩))
theorem traceable_ge37 (connected : G.Connected)
    (cap : MaxEvenBound G)
    (degree : 37 ≤ G.secondSmallestDegree) (three : G.vertexConnectivity=3) :
    Traceable G := by
  classical
  by_cases big : 38 ≤ G.secondSmallestDegree
  · exact traceable connected cap big three
  have eq : G.secondSmallestDegree=37 := by omega
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have least : G.degree z=G.minDegree := hz.symm
  obtain ⟨u,ne⟩ := exists_ne z
  have size : G.secondSmallestDegree < Fintype.card V := by
    rcases degree_pair (G:=G) u z ne with h|h
    · exact lt_of_le_of_lt h (G.degree_lt_card_verts u)
    · exact lt_of_le_of_lt h (G.degree_lt_card_verts z)
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  by_contra fail
  by_cases near : ∃ a b, ∃ p : (G.induce {v : V | v≠z}).Walk a b,p.IsHamiltonian
  · obtain ⟨a,b,p,hp⟩ := near
    have delta := Graph189RootedSplice.connectivity_le_degree (G:=G) z
    exact fail (Graph189RootedSplice.traceable_of_hamiltonian_minimum_deletion connected cap
      (by omega) z least (by omega) p hp)
  · have lower := Graph189LowConnectivityLift.minimum_deletion connected z least
      (by omega) (by omega) (by omega) (Or.inl three) point (by omega) fail near
    rw [three] at lower
    apply Graph189ThreeCut.excludes_supported connected cap three
    apply Or.inr
    apply Exists.intro (⟨37,174,47⟩ : Graph189ThreeCutThresholds.Window)
    exact ⟨by decide,eq.symm,by change 174 ≤ Fintype.card V; omega⟩
theorem traceable_ge33 (connected : G.Connected)
    (cap : MaxEvenBound G)
    (degree : 33 ≤ G.secondSmallestDegree) (three : G.vertexConnectivity=3) :
    Traceable G := by
  classical
  by_cases prev : 37 ≤ G.secondSmallestDegree
  · exact traceable_ge37 connected cap prev three
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have least : G.degree z=G.minDegree := hz.symm
  obtain ⟨u,ne⟩ := exists_ne z
  have size : G.secondSmallestDegree < Fintype.card V := by
    rcases degree_pair (G:=G) u z ne with h|h
    · exact lt_of_le_of_lt h (G.degree_lt_card_verts u)
    · exact lt_of_le_of_lt h (G.degree_lt_card_verts z)
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  by_contra fail
  by_cases near : ∃ a b, ∃ p : (G.induce {v : V | v≠z}).Walk a b,p.IsHamiltonian
  · obtain ⟨a,b,p,hp⟩ := near
    have delta := Graph189RootedSplice.connectivity_le_degree (G:=G) z
    exact fail (Graph189RootedSplice.traceable_of_hamiltonian_minimum_deletion connected cap
      (by omega) z least (by omega) p hp)
  · have lower := Graph189LowConnectivityLift.minimum_deletion connected z least
      (by omega) (by omega) (by omega) (Or.inl three) point (by omega) fail near
    rw [three] at lower
    apply Graph189ThreeCut.excludes_covered connected cap three
    exact Or.inr ⟨degree,by omega,by omega⟩
end Graph189ThreeConnectivity
end

section
namespace Graph189ThreeNearArithmetic
theorem row_bound {k a b u v m t : ℕ}
    (aCap : a+t ≤ m) (bCap : b ≤ m) (budget : u+v ≤ k) :
    a*v+b*u+t*v ≤ k*m := by
  have debit := Nat.mul_le_mul_right v aCap
  have second := Nat.mul_le_mul_right u bCap
  have layers := Nat.mul_le_mul_right m budget
  nlinarith only [debit,second,layers]
theorem impossible {g : ℕ} (sizes : g=20 ∨ g=22)
    {a1 a2 a3 b1 b2 b3 u1 u2 u3 v1 v2 v3 : ℕ}
    (aFirst : a1 ≤ g) (aSecond : a2 ≤ g) (aThird : a3 ≤ g)
    (bFirst : b1≤(g+1)) (ordered : b3 ≤ b2 ∧ b2 ≤ b1)
    (budget1 : u1+v1≤(g+2)) (budget2 : u2+v2≤(g+2)) (budget3 : u3+v3≤(g+2))
    (charge : ((3*g/2)*(2*(g+2)+3)) ≤ a1+a2+a3+(a1*v1+b1*u1)+(a2*v2+b2*u2)+(a3*v3+b3*u3))
    (near : b1=(g+1) → (g+3) ≤ v1+v2+v3)
    (allNear : b3=(g+1) → (2*g+3) ≤ v1+v2+v3)
    (twoNear : b2=(g+1) → b3<(g+1) → a3=g →
      (2*g+3) ≤ v1+v2+v3 ∨ a1+a2+a3≤(2*g)) : False := by
  have bSecond : b2≤(g+1) := by omega
  have bThird : b3≤(g+1) := by omega
  by_cases two : b2=(g+1)
  · have one : b1=(g+1) := by omega
    have h1 := row_bound (m:=(g+1)) (t:=1) (by omega : a1+1≤(g+1)) bFirst budget1
    have h2 := row_bound (m:=(g+1)) (t:=1) (by omega : a2+1≤(g+1)) bSecond budget2
    by_cases three : b3=(g+1)
    · have h3 := row_bound (m:=(g+1)) (t:=1) (by omega : a3+1≤(g+1)) bThird budget3
      have count := allNear three
      rcases sizes with rfl|rfl <;> omega
    · have small : b3 ≤ g := by omega
      by_cases lastFull : a3=g
      · have h3 := row_bound (m:=g) (t:=0) (by omega : a3+0 ≤ g) small budget3
        rcases twoNear two (by omega) lastFull with count|light <;> rcases sizes with rfl|rfl <;> omega
      · have h3 := row_bound (m:=g) (t:=1) (by omega : a3+1 ≤ g) small budget3
        have count := near one
        rcases sizes with rfl|rfl <;> omega
  · have h1 := row_bound (m:=(g+1)) (t:=0) (by omega : a1+0≤(g+1)) bFirst budget1
    have h2 := row_bound (m:=g) (t:=0) (by omega : a2+0 ≤ g) (by omega : b2 ≤ g) budget2
    have h3 := row_bound (m:=g) (t:=0) (by omega : a3+0 ≤ g) (by omega : b3 ≤ g) budget3
    rcases sizes with rfl|rfl <;> omega
end Graph189ThreeNearArithmetic
end

section
open Finset
namespace Graph189ThreeNearSupports
theorem fork_bound {g : ℕ} {β : Type*} [DecidableEq β] (C D E : Finset β)
    (left : (C∪D).card≤(g+2)) (right : (C∪E).card≤(g+2)) (near : C.card=(g+1)) :
    (C∪D∪E).card≤(g+3) := by
  have same : (C∪D)∪(C∪E)=C∪D∪E := by ext v; simp only [mem_union]; tauto
  have c : C⊆(C∪D)∩(C∪E) := fun v hv => mem_inter.mpr ⟨mem_union_left D hv,mem_union_left E hv⟩
  have sz := card_union_add_card_inter (C∪D) (C∪E)
  rw [same] at sz
  have bound := card_le_card c
  omega
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
theorem graph_cases {g : ℕ} {X A D E : Finset α} {B C F : Finset β}
    (subA : A⊆X) (subD : D⊆X) (subE : E⊆X)
    (xsize : X.card=(3*g/2))
    (bCap : B.card≤(g+1)) (cCap : C.card≤(g+1)) (fCap : F.card≤(g+1))
    (nearA : B.card=(g+1) → A.Nonempty ∧ A⊆D∪E)
    (nearD : C.card=(g+1) → D.Nonempty ∧ D⊆A∪E)
    (nearE : F.card=(g+1) → E.Nonempty ∧ E⊆A∪D)
    (ad : (A∩D).Nonempty → (B∪C).card≤(g+2))
    (ae : (A∩E).Nonempty → (B∪F).card≤(g+2))
    (de : (D∩E).Nonempty → (C∪F).card≤(g+2))
    (rank : F.card ≤ C.card ∧ C.card ≤ B.card) :
    let P := B∪C∪F
    (B.card=(g+1) → P.card≤(2*g+3)) ∧ (F.card=(g+1) → P.card≤(g+3)) ∧
      (C.card=(g+1) → F.card<(g+1) → E.card=g → P.card≤(g+3) ∨ A.card+D.card+E.card≤(2*g)) := by
  classical
  let P := B∪C∪F
  have flip : B∪F∪C=P := by dsimp only [P]; ac_rfl
  have second : C∪B∪F=P := by dsimp only [P]; ac_rfl
  have third : F∪B∪C=P := by dsimp only [P]; ac_rfl
  have first_center (j : (A∩D).Nonempty) (l : (A∩E).Nonempty) (near : B.card=(g+1)) : P.card≤(g+3) :=
    fork_bound B C F (ad j) (ae l) near
  have second_center (j : (A∩D).Nonempty) (l : (D∩E).Nonempty) (near : C.card=(g+1)) : P.card≤(g+3) := by
    rw [←second]
    exact fork_bound C B F (by simpa only [union_comm C B] using ad j) (de l) near
  have third_center (j : (A∩E).Nonempty) (l : (D∩E).Nonempty) (near : F.card=(g+1)) : P.card≤(g+3) := by
    rw [←third]
    exact fork_bound F B C (by simpa only [union_comm F B] using ae j)
      (by simpa only [union_comm F C] using de l) near
  have edge {T U W : Finset α} (non : T.Nonempty) (all : T⊆U∪W) :
      (T∩U).Nonempty ∨ (T∩W).Nonempty := by
    obtain ⟨a,ha⟩ := non
    rcases mem_union.mp (all ha) with x|x
    · exact Or.inl ⟨a,mem_inter.mpr ⟨ha,x⟩⟩
    · exact Or.inr ⟨a,mem_inter.mpr ⟨ha,x⟩⟩
  have avoid {T U W : Finset α} (all : T⊆U∪W) (no : ¬(T∩U).Nonempty) : T⊆W := by
    intro v hv
    exact (mem_union.mp (all hv)).resolve_left fun h => no ⟨v,mem_inter.mpr ⟨hv,h⟩⟩
  have dis {T U : Finset α} (no : ¬(T∩U).Nonempty) : Disjoint T U :=
    disjoint_left.mpr fun v ht hu => no ⟨v,mem_inter.mpr ⟨ht,hu⟩⟩
  change (B.card=(g+1) → P.card≤(2*g+3)) ∧ (F.card=(g+1) → P.card≤(g+3)) ∧ _
  refine ⟨?_,?_,?_⟩
  · intro near
    obtain ⟨non,all⟩ := nearA near
    rcases edge non all with ab|af
    · have h := card_union_le (B∪C) F
      have p := ad ab
      change (B∪C∪F).card≤(2*g+3)
      omega
    · rw [←flip]
      have h := card_union_le (B∪F) C
      have p := ae af
      omega
  · intro full
    have bn : B.card=(g+1) := by omega
    have cn : C.card=(g+1) := by omega
    by_cases j : (A∩D).Nonempty
    · obtain ⟨non,all⟩ := nearE full
      rcases edge non all with l|l
      · exact first_center j (by simpa only [inter_comm E A] using l) bn
      · exact second_center j (by simpa only [inter_comm E D] using l) cn
    · obtain ⟨a,aa⟩ := (nearA bn).1
      obtain ⟨d,dd⟩ := (nearD cn).1
      have aE := avoid (nearA bn).2 j aa
      have dE := avoid (nearD cn).2 (by simpa only [inter_comm D A] using j) dd
      exact third_center ⟨a,mem_inter.mpr ⟨aa,aE⟩⟩ ⟨d,mem_inter.mpr ⟨dd,dE⟩⟩ full
  · intro cn _ sized
    have bn : B.card=(g+1) := by omega
    by_cases j : (A∩D).Nonempty
    · by_cases l : (A∩E).Nonempty
      · exact Or.inl (first_center j l bn)
      by_cases l' : (D∩E).Nonempty
      · exact Or.inl (second_center j l' cn)
      right
      have boundA := card_le_card (union_subset subA subE)
      have boundD := card_le_card (union_subset subD subE)
      rw [card_union_of_disjoint (dis l)] at boundA
      rw [card_union_of_disjoint (dis l')] at boundD
      omega
    · right
      have toE := union_subset (avoid (nearA bn).2 j)
        (avoid (nearD cn).2 (by simpa only [inter_comm D A] using j))
      have bound := card_le_card toE
      rw [card_union_of_disjoint (dis j)] at bound
      omega
end Graph189ThreeNearSupports
end

section
open SimpleGraph Finset
namespace Graph189DebitedCutProduct
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
theorem count (hc : G.Connected) (X Y S : Finset V)
    (source : Disjoint X S) (target : Disjoint Y S)
    (diam : ∀ x∈X, ∀ y∈Y, G.dist x y≤4)
    (through : ∀ x∈X, ∀ y∈Y, ∃ i∈S, G.dist x y=G.dist x i+G.dist i y) :
    X.card*Y.card ≤ (∑ x∈X, (Y.filter fun y => Even (G.dist x y)).card) +
      ∑ i∈S, ((X.filter fun x => G.dist x i=1).card*(Y.filter fun y => G.dist i y=2).card +
        (X.filter fun x => G.dist x i=2).card*(Y.filter fun y => G.dist i y=1).card) := by
  classical
  let E (x : V) := Y.filter (fun y => Even (G.dist x y))
  let O (i : V) :=
    (X.filter (fun x => G.dist x i=1) ×ˢ Y.filter (fun y => G.dist i y=2)) ∪
    (X.filter (fun x => G.dist x i=2) ×ˢ Y.filter (fun y => G.dist i y=1))
  let L := X.biUnion (fun x => {x} ×ˢ E x)
  let R := S.biUnion O
  have covered : X ×ˢ Y ⊆ L ∪ R := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    by_cases parity : Even (G.dist x y)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,
        mem_filter.mpr ⟨hy,parity⟩⟩⟩)
    · obtain ⟨i,hi,route⟩ := through x hx y hy
      have left : G.dist x i≠0 := fun eq => disjoint_left.mp source hx ((hc.dist_eq_zero_iff.mp eq).symm ▸ hi)
      have right : G.dist i y≠0 := fun eq => disjoint_left.mp target hy ((hc.dist_eq_zero_iff.mp eq) ▸ hi)
      have room := diam x hx y hy
      rw [Nat.even_iff] at parity
      have split : (G.dist x i=1 ∧ G.dist i y=2) ∨ (G.dist x i=2 ∧ G.dist i y=1) := by omega
      apply mem_union_right
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      rcases split with ⟨l,r⟩|⟨l,r⟩
      · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,l⟩,mem_filter.mpr ⟨hy,r⟩⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,l⟩,mem_filter.mpr ⟨hy,r⟩⟩)
  rw [←card_product]
  apply (card_le_card covered).trans ((card_union_le L R).trans (Nat.add_le_add ?_ ?_))
  · simpa [L] using (card_biUnion_le (s:=X) (t:=fun x => {x} ×ˢ E x))
  · apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    simpa only [O,card_product] using
      card_union_le
        (X.filter (fun x => G.dist x i=1) ×ˢ Y.filter (fun y => G.dist i y=2))
        (X.filter (fun x => G.dist x i=2) ×ˢ Y.filter (fun y => G.dist i y=1))
theorem with_columns (hc : G.Connected) {A B S X Y : Finset V}
    (sides : Graph189CutSides.CutSides G A B S) (lX : X⊆A) (rY : Y⊆B)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (cap : EvenBound G)
    (highX : ∀ x∈X, G.secondSmallestDegree ≤ G.degree x)
    (highY : ∀ y∈Y, G.secondSmallestDegree ≤ G.degree y) :
    X.card*Y.card+X.card*S.card ≤ X.card*G.secondSmallestDegree+
      (∑ i∈S, (X.filter fun x => G.dist x i=1).card) +
      ∑ i∈S, ((X.filter fun x => G.dist x i=1).card*(Y.filter fun y => G.dist i y=2).card +
        (X.filter fun x => G.dist x i=2).card*(Y.filter fun y => G.dist i y=1).card) := by
  classical
  let k := G.secondSmallestDegree
  let supports (x : V) := (Graph189PortLabels.support G S x).card
  let E (x : V) := (Y.filter (fun y => Even (G.dist x y))).card
  have counts := count hc X Y S (sides.left_cut.mono_left lX) (sides.right_cut.mono_left rY)
    (fun x hx y hy => Graph189PositiveEvenCut.high_distance_four hc cap (highX x hx) (highY y hy))
    (fun x hx y hy => Graph189PositiveEvenCut.separator_distance hc sides (lX hx) (rY hy))
  have even (x : V) (hx : x∈X) : E x+S.card ≤ k+supports x :=
    Graph189BoundaryDebit.even_quota hc sides smaller
      (fun v => by simpa only [Nat.add_comm 1] using cap v) rY (lX hx)
  have eq : (∑ x∈X, supports x) = ∑ i∈S, (X.filter fun x => G.dist x i=1).card := by
    simp only [supports,Graph189PortLabels.support,card_eq_sum_ones,sum_filter,dist_eq_one_iff_adj]
    exact Finset.sum_comm
  have sum : (∑ x∈X, E x) + X.card*S.card ≤
      X.card*k + ∑ i∈S, (X.filter fun x => G.dist x i=1).card := by
    simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,eq] using Finset.sum_le_sum even
  have add := Nat.add_le_add_right counts (X.card*S.card)
  rw [Nat.add_right_comm] at add
  exact add.trans (Nat.add_le_add_right sum _)
end Graph189DebitedCutProduct
end

section
open SimpleGraph Finset Graph189PositiveEvenCut
namespace Graph189ThreeColumns
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S X Y : Finset V}
theorem nonport_second (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (cap : EvenBound G)
    (xs : X⊆A) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (many : G.secondSmallestDegree < X.card) {b : V} (hb : b∈B)
    (bh : G.secondSmallestDegree ≤ G.degree b) (np : ∀ i∈S,¬G.Adj i b) :
    ∃ i∈S,G.dist i b=2 := by
  classical
  by_contra missing
  have all : X⊆evenOthers G b := by
    intro a ha
    have ne : a≠b := fun e => disjoint_left.mp cut.apart (xs ha) (e ▸ hb)
    apply mem_even_others ne
    rw [dist_comm]
    by_contra odd
    have near := high_distance_four hc cap (xh a ha) bh
    obtain ⟨i,hi,_,d⟩ := Graph189CoSingleton.odd_to_nonport hc cut (xs ha) hb np near odd
    exact missing ⟨i,hi,d⟩
  have c := (card_le_card all).trans (even_others_card
    (show G.distEven b ≤ G.secondSmallestDegree+1 by have h := cap b; omega))
  omega
theorem concentration_general (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (cap : EvenBound G)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b)
    (many : G.secondSmallestDegree < X.card) {v : ℕ}
    (q : ∀ i∈S,(Y.filter (G.Adj i)).card ≤ v) :
    (∑ i∈S,(X.filter (G.Adj i)).card) ≤ X.card ∨
      Y.card ≤ G.secondSmallestDegree+(S.card-2)*v+∑ i∈S,(Y.filter (fun b => G.dist i b=2)).card := by
  classical
  let supp (a : V) := S.filter (fun i => G.Adj i a)
  let col (i : V) := Y.filter (G.Adj i)
  let layer (i : V) := Y.filter (fun b => G.dist i b=2)
  by_cases privatePorts : ∀ a∈X,(supp a).card≤1
  · left
    have double : (∑ i∈S,(X.filter (G.Adj i)).card)=∑ a∈X,(supp a).card := by
      simp only [supp,card_eq_sum_ones,sum_filter]
      exact Finset.sum_comm
    rw [double]
    simpa using Finset.sum_le_sum privatePorts
  · push Not at privatePorts
    obtain ⟨a,ha,multiple⟩ := privatePorts
    obtain ⟨i,is,j,js,ne⟩ := Finset.one_lt_card.mp multiple
    obtain ⟨hi,ia⟩ := mem_filter.mp is
    obtain ⟨hj,ja⟩ := mem_filter.mp js
    let C : Finset V := {i,j}
    let D := S \ C
    have csub : C⊆S := insert_subset hi (singleton_subset_iff.mpr hj)
    have cs : C.card=2 := by simp [C,ne]
    have ds := card_sdiff_add_card_eq_card csub
    change D.card+C.card=S.card at ds
    have d : D.card=S.card-2 := by omega
    have close : col i ∪ col j⊆evenOthers G a := by
      intro b hb
      have one (l : V) (al : G.Adj a l) (member : b∈col l) : b∈evenOthers G a := by
        obtain ⟨bt,lb⟩ := mem_filter.mp member
        have ne' : b≠a := fun e => disjoint_left.mp cut.apart (xs ha) (e ▸ ys bt)
        have d' := Graph189PortDifference.cross_two hc cut (xs ha) (ys bt) al lb
        exact mem_even_others ne' (by simp [d'])
      exact (mem_union.mp hb).elim (one i ia.symm) (one j ja.symm)
    have both := (card_le_card close).trans (even_others_card
      (show G.distEven a ≤ G.secondSmallestDegree+1 by have h := cap a; omega))
    have rest : (D.biUnion col).card≤(S.card-2)*v := by
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _i∈D,v := Finset.sum_le_sum fun l hl => q l (mem_sdiff.mp hl).1
        _ = (S.card-2)*v := by simp [d]
    have incl : Y⊆((col i∪col j)∪D.biUnion col)∪S.biUnion layer := by
      intro b hb
      by_cases port : ∃ l∈S,G.Adj l b
      · obtain ⟨l,ls,lb⟩ := port
        have member : b∈col l := mem_filter.mpr ⟨hb,lb⟩
        apply mem_union_left
        by_cases lc : l∈C
        · have eq : l=i ∨ l=j := by simpa [C] using lc
          exact mem_union_left _ (eq.elim (fun h => mem_union_left _ (h ▸ member))
            (fun h => mem_union_right _ (h ▸ member)))
        · exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨ls,lc⟩,member⟩)
      · obtain ⟨l,ls,dist⟩ := nonport_second hc cut cap xs xh many (ys hb) (yh b hb)
          (fun l ls lb => port ⟨l,ls,lb⟩)
        exact mem_union_right _ (mem_biUnion.mpr ⟨l,ls,mem_filter.mpr ⟨hb,dist⟩⟩)
    have total := (card_le_card incl).trans (card_union_le _ _)
    have ports := card_union_le (col i∪col j) (D.biUnion col)
    have layers : (S.biUnion layer).card≤∑ i∈S,(layer i).card := card_biUnion_le
    right
    change Y.card ≤ G.secondSmallestDegree+(S.card-2)*v+∑ i∈S,(layer i).card
    omega
end Graph189ThreeColumns
end

section
open SimpleGraph Finset
namespace Graph189AsymmetricCharge
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S X Y : Finset V}
theorem routeChoices_general (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (cap : EvenBound G)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b) (many : G.secondSmallestDegree < X.card)
    {u v : ℕ} (rank : u ≤ v)
    (sa : ∀ i∈S,(X.filter (G.Adj i)).card ≤ u)
    (sb : ∀ i∈S,(Y.filter (G.Adj i)).card ≤ v) :
    let k := G.secondSmallestDegree
    X.card*Y.card+S.card*X.card ≤ k*X.card+X.card+S.card*k*v ∨
      X.card*Y.card+S.card*X.card+(v-u)*(Y.card-k-(S.card-2)*v) ≤ k*X.card+S.card*u+S.card*k*v := by
  classical
  let k := G.secondSmallestDegree
  let A1 (i : V) := X.filter (G.Adj i)
  let A2 (i : V) := X.filter (fun a => G.dist i a=2)
  let B1 (i : V) := Y.filter (G.Adj i)
  let B2 (i : V) := Y.filter (fun b => G.dist i b=2)
  let odd (i : V) := (A1 i).card*(B2 i).card+(A2 i).card*(B1 i).card
  have firstA (i : V) : X.filter (fun a => G.dist a i=1)=A1 i := by
    ext a
    simp only [A1,mem_filter,dist_eq_one_iff_adj]
    exact and_congr_right (fun _ => G.adj_comm a i)
  have secondA (i : V) : X.filter (fun a => G.dist a i=2)=A2 i := by
    ext a
    simp only [A2,mem_filter,dist_comm (u:=a) (v:=i)]
  have firstB (i : V) : Y.filter (fun b => G.dist i b=1)=B1 i := by
    simp only [B1,dist_eq_one_iff_adj]
  have raw := Graph189DebitedCutProduct.with_columns hc cut xs ys smaller cap xh yh
  simp only [firstA,secondA,firstB] at raw
  change X.card*Y.card+X.card*S.card ≤ X.card*k+(∑ i∈S,(A1 i).card)+∑ i∈S,odd i at raw
  have base : X.card*Y.card+S.card*X.card ≤ k*X.card+(∑ i∈S,(A1 i).card)+∑ i∈S,odd i := by
    simpa only [Nat.mul_comm X.card S.card,Nat.mul_comm X.card k] using raw
  have row (i : V) (hi : i∈S) : odd i+(v-u)*(B2 i).card ≤ k*v := by
    have both := Graph189PrivateQuota.two_layer_budget G
      (show G.distEven i ≤ k+1 by have h := cap i; change _≤1+k at h; omega) (A2 i) (B2 i)
      (cut.apart.mono ((filter_subset _ _).trans xs) ((filter_subset _ _).trans ys))
      (fun a ha => (mem_filter.mp ha).2) (fun b hb => (mem_filter.mp hb).2)
    have l := Nat.mul_le_mul_right (B2 i).card (sa i hi)
    have r := Nat.mul_le_mul_left (A2 i).card (sb i hi)
    have t := Nat.mul_le_mul_right v both
    have e : (v-u)+u=v := Nat.sub_add_cancel rank
    have ee := congrArg (fun z => z*(B2 i).card) e
    change (A1 i).card*(B2 i).card+(A2 i).card*(B1 i).card+(v-u)*(B2 i).card ≤ k*v
    change (A1 i).card*(B2 i).card ≤ u*(B2 i).card at l
    change (A2 i).card*(B1 i).card≤(A2 i).card*v at r
    nlinarith only [l,r,t,ee]
  have pack := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at pack
  have leftCap : (∑ i∈S,(A1 i).card) ≤ S.card*u := by simpa [A1] using Finset.sum_le_sum sa
  have split := Graph189ThreeColumns.concentration_general hc cut cap xs ys xh yh many sb
  change (∑ i∈S,(A1 i).card) ≤ X.card ∨ Y.card ≤ k+(S.card-2)*v+(∑ i∈S,(B2 i).card) at split
  change X.card*Y.card+S.card*X.card ≤ k*X.card+X.card+S.card*k*v ∨
      X.card*Y.card+S.card*X.card+(v-u)*(Y.card-k-(S.card-2)*v) ≤ k*X.card+S.card*u+S.card*k*v
  have e : k*(S.card*v)=S.card*k*v := by ring
  rw [e] at pack
  rcases split with privatePorts | layer
  · left
    omega
  · right
    have count : Y.card-k-(S.card-2)*v≤∑ i∈S,(B2 i).card := by omega
    have extra := Nat.mul_le_mul_left (v-u) count
    omega
theorem routeChoices (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (cap : EvenBound G)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b) (many : G.secondSmallestDegree < X.card)
    (three : S.card=3) {u v : ℕ} (rank : u ≤ v)
    (sa : ∀ i∈S,(X.filter (G.Adj i)).card ≤ u)
    (sb : ∀ i∈S,(Y.filter (G.Adj i)).card ≤ v) :
    let k := G.secondSmallestDegree
    X.card*Y.card+3*X.card ≤ k*X.card+X.card+3*k*v ∨
      X.card*Y.card+3*X.card+(v-u)*(Y.card-k-v) ≤ k*X.card+3*u+3*k*v := by
  simpa [three] using routeChoices_general hc cut smaller cap xs ys xh yh many rank sa sb
end Graph189AsymmetricCharge
end

section
open SimpleGraph Finset Graph189PositiveEvenCut
namespace Graph189AlmostFullColumn
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S X Y : Finset V}
theorem opposite_population (connected : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    {k t : ℕ} (cap : ∀ v, G.distEven v ≤ k+1)
    (xs : X⊆A) (ys : Y⊆B) {i : V} (hi : i∈S)
    (near : k≤(X.filter (G.Adj i)).card+t) (small : 2*t < S.card) :
    Y.card ≤ k+(Y.filter (G.Adj i)).card+t := by
  classical
  let U := X.filter (G.Adj i)
  let F := Y.filter (G.Adj i)
  obtain ⟨b,hb,bi⟩ := (cut.contacts_of_minimum smaller hi).2
  let E := evenOthers G b \ U
  let T := S \ Graph189PortLabels.support G S b
  let K := E∪T
  have us : U⊆A := (filter_subset _ _).trans xs
  have ub (u : V) (hu : u∈U) : u≠b := fun eq => Finset.disjoint_left.mp cut.apart (us hu) (eq ▸ hb)
  have u2 (u : V) (hu : u∈U) : G.dist b u=2 :=
    Graph189PortDifference.cross_two connected cut.swap hb (us hu) bi (mem_filter.mp hu).2
  have uEven : U⊆evenOthers G b :=
    fun u hu => mem_even_others (ub u hu) (by simp [u2 u hu])
  have used := card_sdiff_add_card_eq_card uEven
  have emax := even_others_card (cap b)
  change E.card+U.card=_ at used
  change k ≤ U.card+t at near
  have ec : E.card ≤ t := by omega
  have debit := Graph189BoundaryDebit.even_quota connected cut.swap smaller cap us hb
  have hfilter : U.filter (fun u => Even (G.dist b u))=U :=
    filter_eq_self.mpr fun u hu => by simp [u2 u hu]
  rw [hfilter] at debit
  have ts := card_sdiff_add_card_eq_card (show Graph189PortLabels.support G S b⊆S from filter_subset _ _)
  change T.card+_=S.card at ts
  have tc : T.card ≤ t := by omega
  have ksmall : K.card < S.card := by
    have ku : K.card ≤ E.card+T.card := card_union_le _ _
    omega
  have bK : b∉K := by
    intro mem
    rcases mem_union.mp mem with e | missing
    · exact (mem_erase.mp (mem_sdiff.mp e).1).1 rfl
    · exact disjoint_left.mp cut.right_cut hb (mem_sdiff.mp missing).1
  have adjacent {v : V} (vb : v∈B) (vE : v∉E) (vb' : v≠b) : G.Adj b v := by
    by_contra nonadj
    have vK : v∉K := fun h => (mem_union.mp h).elim vE
      (fun hT => disjoint_left.mp cut.right_cut vb (mem_sdiff.mp hT).1)
    let D := {w : V | w∉K}
    obtain ⟨p⟩ := smaller K ksmall (⟨v,vK⟩ : D) (⟨b,bK⟩ : D)
    let far (w : D) := w.val∈B ∧ w.val≠b ∧ ¬G.Adj b w.val
    obtain ⟨w,u,hw,hu,edge,_⟩ := Graph189CutSides.walk_exits (G:=G.induce D) far p
      ⟨vb,vb',nonadj⟩ (fun h => h.2.1 rfl)
    have wu : G.Adj w.val u.val := edge
    have bu : G.Adj b u.val := by
      rcases cut.cover u.val with ua | ub | ui
      · exact (cut.no_cross _ ua _ hw.1 wu.symm).elim
      · by_contra missing
        have un : u.val≠b := fun eq => hw.2.2 (eq ▸ wu.symm)
        exact hu ⟨ub,un,missing⟩
      · by_contra missing
        apply u.property
        exact mem_union_right _ (mem_sdiff.mpr ⟨ui,fun support => missing (mem_filter.mp support).2⟩)
    have w2 := Graph189PrivateQuota.exact_two connected bu wu.symm hw.2.1.symm hw.2.2
    apply w.property
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_even_others hw.2.1 (by simp [w2]),fun h => disjoint_left.mp cut.apart (us h) hw.1⟩)
  have incl : Y⊆F∪E∪evenOthers G i := by
    intro v hv
    by_cases port : G.Adj i v
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv,port⟩))
    by_cases ve : v∈E
    · exact mem_union_left _ (mem_union_right _ ve)
    have vb' : v≠b := fun eq => port (eq ▸ bi.symm)
    have vi : v≠i := fun eq => disjoint_left.mp cut.right_cut (ys hv) (eq ▸ hi)
    have d := Graph189PrivateQuota.exact_two connected bi.symm (adjacent (ys hv) ve vb') vi.symm port
    exact mem_union_right _ (mem_even_others vi (by simp [d]))
  have full := (card_le_card incl).trans (card_union_le _ _)
  have two : (F∪E).card ≤ F.card+E.card := card_union_le _ _
  have remain := even_others_card (cap i)
  change Y.card ≤ k+F.card+t
  omega
end Graph189AlmostFullColumn
end

section
open SimpleGraph Finset Graph189PositiveEvenCut
namespace Graph189ClosedSide
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S U Y : Finset V}
theorem neighborhood (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    {b : V} (hb : b∈B) {k t : ℕ} (cap : G.distEven b ≤ k+1)
    (us : U⊆A) (uEven : U⊆evenOthers G b) (used : k ≤ U.card+t)
    (contacts : t<(Graph189PortLabels.support G S b).card)
    (connected : G.Connected) :
    ∃ E : Finset V, E.card ≤ t ∧ ∀ v∈B,v∉E → v≠b → G.Adj b v := by
  classical
  let E := evenOthers G b \ U
  let T := S \ Graph189PortLabels.support G S b
  let K := E∪T
  have counts := card_sdiff_add_card_eq_card uEven
  change E.card+U.card=_ at counts
  have emax := even_others_card cap
  have ec : E.card ≤ t := by omega
  have ts := card_sdiff_add_card_eq_card (show Graph189PortLabels.support G S b⊆S from filter_subset _ _)
  change T.card+(Graph189PortLabels.support G S b).card=S.card at ts
  have ksmall : K.card < S.card := by
    have ku : K.card ≤ E.card+T.card := card_union_le _ _
    omega
  have bK : b∉K := by
    intro mem
    rcases mem_union.mp mem with e | missing
    · exact (mem_erase.mp (mem_sdiff.mp e).1).1 rfl
    · exact disjoint_left.mp cut.right_cut hb (mem_sdiff.mp missing).1
  have adjacent {v : V} (vb : v∈B) (vE : v∉E) (vb' : v≠b) : G.Adj b v := by
    by_contra nonadj
    have vK : v∉K := fun h => (mem_union.mp h).elim vE
      (fun hT => disjoint_left.mp cut.right_cut vb (mem_sdiff.mp hT).1)
    let D := {w : V | w∉K}
    obtain ⟨p⟩ := smaller K ksmall (⟨v,vK⟩ : D) (⟨b,bK⟩ : D)
    let far (w : D) := w.val∈B ∧ w.val≠b ∧ ¬G.Adj b w.val
    obtain ⟨w,u,hw,hu,edge,_⟩ := Graph189CutSides.walk_exits (G:=G.induce D) far p
      ⟨vb,vb',nonadj⟩ (fun h => h.2.1 rfl)
    have wu : G.Adj w.val u.val := edge
    have bu : G.Adj b u.val := by
      rcases cut.cover u.val with ua | ub | ui
      · exact (cut.no_cross _ ua _ hw.1 wu.symm).elim
      · by_contra missing
        have un : u.val≠b := fun eq => hw.2.2 (eq ▸ wu.symm)
        exact hu ⟨ub,un,missing⟩
      · by_contra missing
        apply u.property
        exact mem_union_right _ (mem_sdiff.mpr ⟨ui,fun support => missing (mem_filter.mp support).2⟩)
    have w2 := Graph189PrivateQuota.exact_two connected bu wu.symm hw.2.1.symm hw.2.2
    apply w.property
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_even_others hw.2.1 (by simp [w2]),fun h => disjoint_left.mp cut.apart (us h) hw.1⟩)
  exact ⟨E,ec,fun _ vb ve ne => adjacent vb ve ne⟩
theorem second_column (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    {b : V} (hb : b∈B) {k t : ℕ} (cap : G.distEven b ≤ k+1)
    (us : U⊆A) (uEven : U⊆evenOthers G b) (used : k ≤ U.card+t)
    (contacts : t<(Graph189PortLabels.support G S b).card) (connected : G.Connected)
    (ys : Y⊆B) {j : V} (hj : j∈S) (bj : G.Adj b j) :
    Y.card≤(Y.filter (G.Adj j)).card+(Y.filter (fun v => G.dist j v=2)).card+t := by
  classical
  obtain ⟨E,emax,near⟩ := neighborhood cut smaller hb cap us uEven used contacts connected
  let F := Y.filter (G.Adj j)
  let D := Y.filter (fun v => G.dist j v=2)
  have incl : Y⊆F∪D∪E := by
    intro v hv
    by_cases port : G.Adj j v
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv,port⟩))
    by_cases e : v∈E
    · exact mem_union_right _ e
    have vb : v≠b := fun eq => port (eq ▸ bj.symm)
    have vj : v≠j := fun eq => disjoint_left.mp cut.right_cut (ys hv) (eq ▸ hj)
    have d := Graph189PrivateQuota.exact_two connected bj.symm (near v (ys hv) e vb) vj.symm port
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv,d⟩))
  have nf := (card_le_card incl).trans (card_union_le _ _)
  have nc := card_union_le F D
  change Y.card ≤ F.card+D.card+t
  omega
end Graph189ClosedSide
end

section
open SimpleGraph Finset Graph189PositiveEvenCut
namespace Graph189SaturatedOpposite
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S X Y : Finset V}
theorem population (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (cap : EvenBound G)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b) (many : G.secondSmallestDegree < X.card)
    {i : V} (hi : i∈S) (sat : G.secondSmallestDegree≤(Y.filter (G.Adj i)).card) :
    Y.card+S.card*X.card ≤ G.secondSmallestDegree+S.card*(2*G.secondSmallestDegree) := by
  classical
  let k := G.secondSmallestDegree
  let U := Y.filter (G.Adj i)
  let A1 (j : V) := X.filter (G.Adj j)
  let A2 (j : V) := X.filter (fun v => G.dist j v=2)
  let B2 (j : V) := Y.filter (fun v => G.dist j v=2)
  have cp (v : V) : G.distEven v ≤ k+1 := by have h := cap v; change _≤1+k at h; omega
  obtain ⟨a,aa,ai⟩ := (cut.contacts_of_minimum smaller hi).1
  have us : U⊆B := (filter_subset _ _).trans ys
  have u2 (u : V) (hu : u∈U) : G.dist a u=2 :=
    Graph189PortDifference.cross_two hc cut aa (us hu) ai (mem_filter.mp hu).2
  have uEven : U⊆evenOthers G a :=
    fun u hu => mem_even_others (fun h => disjoint_left.mp cut.apart aa (h ▸ us hu)) (by simp [u2 u hu])
  change k ≤ U.card at sat
  have em := even_others_card (cp a)
  have eq : U=evenOthers G a := eq_of_subset_of_card_le uEven (em.trans sat)
  have support := Graph189BoundaryDebit.even_quota hc cut smaller cp us aa
  have hfilter : U.filter (fun u => Even (G.dist a u))=U :=
    filter_eq_self.mpr fun u hu => by simp [u2 u hu]
  rw [hfilter] at support
  have full : Graph189PortLabels.support G S a=S :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have all (j : V) (hj : j∈S) : G.Adj a j :=
    (mem_filter.mp (show j∈Graph189PortLabels.support G S a from by rw [full]; exact hj)).2
  have spos : 0<(Graph189PortLabels.support G S a).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ai⟩⟩
  have cover : Y⊆U∪S.biUnion B2 := by
    intro v hv
    by_cases some : ∃ j∈S,G.Adj j v
    · obtain ⟨j,hj,jv⟩ := some
      have ne : v≠a := fun h => disjoint_left.mp cut.apart aa (h ▸ ys hv)
      have d := Graph189PortDifference.cross_two hc cut aa (ys hv) (all j hj) jv
      exact mem_union_left _ (eq ▸ mem_even_others ne (by simp [d]))
    · obtain ⟨j,hj,d⟩ := Graph189ThreeColumns.nonport_second hc cut cap xs xh many (ys hv) (yh v hv)
          (fun j hj jv => some ⟨j,hj,jv⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hv,d⟩⟩)
  have row (j : V) (hj : j∈S) : (B2 j).card+X.card≤2*k := by
    obtain ⟨b,bb,bj⟩ := (cut.contacts_of_minimum smaller hj).2
    have a1 := Graph189PortDifference.common_label_capacity hc cut (X:=A1 j)
      ((filter_subset _ _).trans xs) (fun v hv => (mem_filter.mp hv).2.symm) bb bj cp
    have known := Graph189ClosedSide.second_column cut.swap smaller aa (cp a) us uEven
      (t:=0) (by omega) spos hc xs hj (all j hj)
    change X.card≤(A1 j).card+(A2 j).card+0 at known
    have quota := Graph189PrivateQuota.two_layer_budget G (cp j) (A2 j) (B2 j)
      (cut.apart.mono ((filter_subset _ _).trans xs) ((filter_subset _ _).trans ys))
      (fun v hv => (mem_filter.mp hv).2) (fun v hv => (mem_filter.mp hv).2)
    omega
  have rows := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at rows
  have reach := (card_le_card cover).trans (card_union_le _ _)
  have layers : (S.biUnion B2).card≤∑ j∈S,(B2 j).card := card_biUnion_le
  have uk := (card_le_card uEven).trans em
  change Y.card+S.card*X.card ≤ k+S.card*(2*k)
  omega
end Graph189SaturatedOpposite
end

section
open Finset SimpleGraph
namespace Graph189CutColumnCaps
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S X Y : Finset V}
theorem below_threshold (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    {k t : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (xs : X⊆A) (ys : Y⊆B)
    (room : 2*t < S.card) (many : 2*k+t < Y.card) {i : V} (hi : i∈S) :
    (X.filter (G.Adj i)).card+t < k := by
  classical
  by_contra! near
  have close := Graph189AlmostFullColumn.opposite_population hc cut smaller cap xs ys hi near room
  obtain ⟨a,aa,ai⟩ := (cut.contacts_of_minimum smaller hi).1
  have bound := Graph189PortDifference.common_label_capacity hc cut.swap
    (X:=Y.filter (G.Adj i)) ((filter_subset _ _).trans ys)
    (fun b hb => (mem_filter.mp hb).2.symm) aa ai cap
  omega
theorem common_below_threshold (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    {k t : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (xs : X⊆A) (ys : Y⊆B)
    (room : 2*t < S.card) (many : 2*k+t < Y.card) {i : V} (hi : i∈S)
    (common : ∀ x∈X,G.Adj x i) : X.card+t < k := by
  classical
  have bound := below_threshold hc cut smaller cap xs ys room many hi
  rwa [filter_eq_self.mpr (fun x hx => (common x hx).symm)] at bound
end Graph189CutColumnCaps
end

section
namespace Graph189ThreeCutSaturationTable
def level (k x y : ℕ) : ℕ :=
  if 2*k+1 < y then k-2 else
  if 2*k < y ∨ (k < y ∧ 7*k < x+3*y) then k-1 else k
theorem level_order {k x y : ℕ} (xy : x ≤ y) : level k x y ≤ level k y x := by
  unfold level
  split_ifs <;> omega
def Charge (k x y : ℕ) : Prop :=
  let u := level k x y
  let v := level k y x
  x*y+3*x ≤ k*x+x+3*k*v ∨
    x*y+3*x+(v-u)*(y-k-v) ≤ k*x+3*u+3*k*v
def Good (k x y : ℕ) : Prop :=
  3*k < y ∧ (9*k+x<3*y+15 ∨ (x+1<2*k ∧ 12*k<2*x+3*y+12)) ∧
    (x ≤ k-2 → 6*k+x<2*y)
instance (k x y : ℕ) : Decidable (Charge k x y) := by unfold Charge; infer_instance
instance (k x y : ℕ) : Decidable (Good k x y) := by unfold Good; infer_instance
def start (k x : ℕ) := max x (5*k-15-x)
def row (k x : ℕ) : Bool :=
  (List.range (3*k+x/2+1-start k x)).all fun j =>
    let y := start k x+j
    decide ((k < x → Charge k x y) → Good k x y)
def valid (k : ℕ) := (List.range (3*k+1)).all (row k)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table : (List.range 12).all (fun i => valid (25+i))=true := by decide
theorem quotas {k x y : ℕ} (lo : 25 ≤ k) (hi : k≤36) (xy : x ≤ y)
    (order : 5*k ≤ x+y+15) (base : x*(y+3) ≤ k*x+3*k*(k+1))
    (charge : k < x → Charge k x y) : Good k x y := by
  have bound : x≤3*k := by
    by_contra! high
    have a := Nat.mul_le_mul_left x (show 3*k+1 ≤ y by omega)
    have b := Nat.mul_le_mul_left k (show 3*k+1 ≤ x by omega)
    nlinarith only [a,b,base,high,Nat.zero_le (k*k)]
  by_cases large : 3*k+x/2 < y
  · unfold Good
    omega
  have h := List.all_eq_true.mp table (k-25) (List.mem_range.mpr (by omega))
  rw [show 25+(k-25)=k by omega] at h
  have hx := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have floor : start k x ≤ y := max_le xy (by omega)
  have iy : y-start k x<3*k+x/2+1-start k x := by omega
  have hy := List.all_eq_true.mp hx (y-start k x) (List.mem_range.mpr iy)
  have e : start k x+(y-start k x)=y := by omega
  simp only [e,decide_eq_true_eq] at hy
  exact hy charge
end Graph189ThreeCutSaturationTable
end

section
open SimpleGraph Finset Graph189ThreeCutSaturationTable
namespace Graph189ThreeCutSaturationFacts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S X Y : Finset V}
theorem first_column (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (three : S.card=3) (cap : EvenBound G)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b) {i : V} (hi : i∈S) :
    (X.filter (G.Adj i)).card ≤ level G.secondSmallestDegree X.card Y.card := by
  classical
  let k := G.secondSmallestDegree
  have cp (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm] using cap v
  change _ ≤ level k X.card Y.card
  unfold level
  split
  next high =>
    have h := Graph189CutColumnCaps.below_threshold hc cut smaller cp xs ys
      (t:=1) (by omega) high hi
    omega
  next low =>
    split
    next middle =>
      rcases middle with large|⟨many,aboveCutoff⟩
      · have h := Graph189CutColumnCaps.below_threshold hc cut smaller cp xs ys
          (t:=0) (by omega) (by omega) hi
        omega
      · by_contra! full
        have h := Graph189SaturatedOpposite.population hc cut.swap smaller cap ys xs yh xh many hi
          (show G.secondSmallestDegree≤(X.filter (G.Adj i)).card by change k ≤ _; omega)
        change X.card+S.card*Y.card ≤ k+S.card*(2*k) at h
        rw [three] at h
        omega
    next other =>
      obtain ⟨b,bb,bi⟩ := (cut.contacts_of_minimum smaller hi).2
      exact Graph189PortDifference.common_label_capacity hc cut
        (X:=(X.filter (G.Adj i))) ((filter_subset _ _).trans xs)
        (fun v hv => (mem_filter.mp hv).2.symm) bb bi cp
theorem population_data (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (three : S.card=3)
    (cap : EvenBound G)
    (orient : (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
      (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card) :
    let k := G.secondSmallestDegree
    let x := (A.filter (fun a => k ≤ G.degree a)).card
    let y := (B.filter (fun b => k ≤ G.degree b)).card
    (Fintype.card V ≤ x+y+4) ∧ x*(y+3) ≤ k*x+3*k*(k+1) ∧
      (k < x → Charge k x y) := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun a => k ≤ G.degree a)
  let Y := B.filter (fun b => k ≤ G.degree b)
  have xs : X⊆A := filter_subset _ _
  have ys : Y⊆B := filter_subset _ _
  have xh (a : V) (ha : a∈X) : k ≤ G.degree a := (mem_filter.mp ha).2
  have yh (b : V) (hb : b∈Y) : k ≤ G.degree b := (mem_filter.mp hb).2
  have smaller (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have cross := Graph189CrossBoundaryProduct.high_product cut hc smaller cap
  change X.card*Y.card+X.card*S.card ≤ X.card*k+S.card*(k*k)+S.card*k at cross
  rw [three] at cross
  have base : X.card*(Y.card+3) ≤ k*X.card+3*k*(k+1) := by nlinarith only [cross]
  have pop := Graph189MinimumQuotas.high_population_lower cut
  change (Fintype.card V:ℤ)-S.card-1≤(X.card:ℤ)+Y.card at pop
  rw [three] at pop
  have sa (i : V) (iS : i∈S) := first_column hc cut smaller three cap xs ys xh yh iS
  have sb (i : V) (iS : i∈S) := first_column hc cut.swap smaller three cap ys xs yh xh iS
  have lower : Fintype.card V ≤ X.card+Y.card+4 := by omega
  exact ⟨lower,base,fun many =>
    Graph189AsymmetricCharge.routeChoices hc cut smaller cap xs ys xh yh many three
      (level_order (k:=k) orient) sa sb⟩
theorem quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (three : S.card=3)
    (cap : EvenBound G)
    (lo : 25 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤36)
    (order : 5*G.secondSmallestDegree ≤ Fintype.card V+11)
    (orient : (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
      (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card) :
    let k := G.secondSmallestDegree
    let x := (A.filter (fun a => k ≤ G.degree a)).card
    let y := (B.filter (fun b => k ≤ G.degree b)).card
    Good k x y := by
  obtain ⟨pop,base,charge⟩ := population_data hc cut minimum three cap orient
  exact Graph189ThreeCutSaturationTable.quotas lo hi orient (by omega) base charge
end Graph189ThreeCutSaturationFacts
end

section
open SimpleGraph Finset Graph189PositiveEvenCut
namespace Graph189ThreeNearGraph
theorem largest {α : Type*} [DecidableEq α] {T : Finset α} (f : α→ℕ)
    (non : T.Nonempty) : ∃ i∈T,∀ j∈T,f j ≤ f i := by
  classical
  have n := non.image f
  obtain ⟨i,hi,top⟩ := mem_image.mp (max'_mem _ n)
  refine ⟨i,hi,fun j hj => ?_⟩
  rw [top]
  exact le_max' _ _ (mem_image_of_mem f hj)
theorem order_three {α : Type*} [DecidableEq α] {S : Finset α}
    (f : α→ℕ) (three : S.card=3) :
    ∃ i j l : α,i≠j ∧ i≠l ∧ j≠l ∧ S={i,j,l} ∧ f l ≤ f j ∧ f j ≤ f i := by
  classical
  obtain ⟨i,ins,top⟩ := largest f (card_pos.mp (by omega : 0 < S.card))
  have sc := card_erase_of_mem ins
  obtain ⟨j,js,middle⟩ := largest f (card_pos.mp (by omega : 0<(S.erase i).card))
  have tc := card_erase_of_mem js
  obtain ⟨l,single⟩ := card_eq_one.mp (by omega : ((S.erase i).erase j).card=1)
  have ls : l∈(S.erase i).erase j := single ▸ mem_singleton_self _
  have distinct := (mem_erase.mp ls).1
  have lrest := (mem_erase.mp ls).2
  have equal : S={i,j,l} := by
    calc
      S=insert i (S.erase i) := (insert_erase ins).symm
      _=insert i (insert j ((S.erase i).erase j)) := by rw [insert_erase js]
      _={i,j,l} := by rw [single]
  exact ⟨i,j,l,(mem_erase.mp js).1.symm,(mem_erase.mp lrest).1.symm,distinct.symm,
    equal,middle l lrest,top j (mem_erase.mp js).2⟩
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S X Y : Finset V}
theorem excludes_boundary {g : ℕ} (sizes : g=20 ∨ g=22) (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (three : S.card=3) (cap : EvenBound G)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b)
    (degree : G.secondSmallestDegree=(g+2)) (xsize : X.card=(3*g/2)) (ysize : Y.card=(3*(g+2))) : False := by
  classical
  let A1 (i : V) := X.filter (G.Adj i)
  let B1 (i : V) := Y.filter (G.Adj i)
  let A2 (i : V) := X.filter (fun a => G.dist i a=2)
  let B2 (i : V) := Y.filter (fun b => G.dist i b=2)
  have cp (v : V) : G.distEven v≤(g+2)+1 := by have h := cap v; omega
  have aBound (i : V) (hi : i∈S) : (A1 i).card ≤ g := by
    have t := Graph189ThreeCutSaturationFacts.first_column hc cut smaller three cap xs ys xh yh hi
    rw [degree,xsize,ysize] at t
    exact t.trans (by rcases sizes with rfl|rfl <;> decide)
  have bBound (i : V) (hi : i∈S) : (B1 i).card≤(g+1) := by
    have t := Graph189ThreeCutSaturationFacts.first_column hc cut.swap smaller three cap ys xs yh xh hi
    rw [degree,xsize,ysize] at t
    exact t.trans (by rcases sizes with rfl|rfl <;> decide)
  have budget (i : V) := Graph189PrivateQuota.two_layer_budget G (cp i) (A2 i) (B2 i)
    (cut.apart.mono ((filter_subset _ _).trans xs) ((filter_subset _ _).trans ys))
    (fun a ha => (mem_filter.mp ha).2) (fun b hb => (mem_filter.mp hb).2)
  have near (i j l : V) (names : S={i,j,l}) (bc : (B1 i).card=(g+1)) :
      (A1 i).Nonempty ∧ A1 i⊆A1 j∪A1 l := by
    have ins : i∈S := by rw [names]; simp
    have high := Graph189AlmostFullColumn.opposite_population hc cut.swap smaller cp ys xs ins
      (t:=1) (by change (g+2)≤(B1 i).card+1; omega) (by omega)
    change X.card≤(g+2)+(A1 i).card+1 at high
    refine ⟨card_pos.mp (by omega),?_⟩
    intro a ha
    obtain ⟨ax,ia⟩ := mem_filter.mp ha
    have col2 (b : V) (bcol : b∈B1 i) : G.dist a b=2 :=
      Graph189PortDifference.cross_two hc cut (xs ax) (ys (mem_filter.mp bcol).1)
        ia.symm (mem_filter.mp bcol).2
    have useB := Graph189BoundaryDebit.even_quota hc cut smaller cp
      (show B1 i⊆B from (filter_subset _ _).trans ys) (xs ax)
    have eq : (B1 i).filter (fun b => Even (G.dist a b))=B1 i :=
      filter_eq_self.mpr fun b hb => by simp [col2 b hb]
    rw [eq,three,bc] at useB
    by_contra missing
    have onlyi : Graph189PortLabels.support G S a⊆{i} := by
      intro w hw
      obtain ⟨ws,aw⟩ := mem_filter.mp hw
      have cases : w=i ∨ w=j ∨ w=l := by simpa only [names,mem_insert,mem_singleton] using ws
      rcases cases with e|e|e
      · exact mem_singleton.mpr e
      · exact False.elim (missing (mem_union_left _ (mem_filter.mpr ⟨ax,e ▸ aw.symm⟩)))
      · exact False.elim (missing (mem_union_right _ (mem_filter.mpr ⟨ax,e ▸ aw.symm⟩)))
    have bound := card_le_card onlyi
    simp only [card_singleton] at bound
    omega
  have pair (i j : V) (share : (A1 i∩A1 j).Nonempty) : (B1 i∪B1 j).card≤(g+2) := by
    obtain ⟨a,ha⟩ := share
    obtain ⟨ai,aj⟩ := mem_inter.mp ha
    have ax := (mem_filter.mp ai).1
    have one (l : V) (ll : a∈A1 l) (b : V) (bl : b∈B1 l) : b∈evenOthers G a := by
      have bt := (mem_filter.mp bl).1
      have ne : b≠a := fun e => disjoint_left.mp cut.apart (xs ax) (e ▸ ys bt)
      have two := Graph189PortDifference.cross_two hc cut (xs ax) (ys bt)
        (mem_filter.mp ll).2.symm (mem_filter.mp bl).2
      exact mem_even_others ne (by simp [two])
    have sub : B1 i∪B1 j⊆evenOthers G a :=
      fun b hb => (mem_union.mp hb).elim (one i ai b) (one j aj b)
    exact (card_le_card sub).trans (even_others_card (cp a))
  obtain ⟨i,j,l,ij,il,jl,names,rank⟩ := order_three (fun w => (B1 w).card) three
  have members : i∈S ∧ j∈S ∧ l∈S := by simp [names]
  have jname : S={j,i,l} := by rw [names]; ext v; simp only [mem_insert,mem_singleton]; tauto
  have lname : S={l,i,j} := by rw [names]; ext v; simp only [mem_insert,mem_singleton]; tauto
  have cases := Graph189ThreeNearSupports.graph_cases (g:=g) (X:=X) (A:=A1 i) (D:=A1 j)
    (E:=A1 l) (B:=B1 i) (C:=B1 j) (F:=B1 l)
    (filter_subset _ _) (filter_subset _ _) (filter_subset _ _) xsize
    (bBound i members.1) (bBound j members.2.1) (bBound l members.2.2)
    (near i j l names) (near j i l jname) (near l i j lname)
    (pair i j) (pair i l) (pair j l) rank
  let P := B1 i∪B1 j∪B1 l
  have cover : Y⊆P∪S.biUnion B2 := by
    intro b hb
    by_cases port : ∃ w∈S,G.Adj w b
    · obtain ⟨w,ws,wb⟩ := port
      have labels : w=i ∨ w=j ∨ w=l := by simpa only [names,mem_insert,mem_singleton] using ws
      have h : b∈B1 w := mem_filter.mpr ⟨hb,wb⟩
      apply mem_union_left
      change b∈B1 i∪B1 j∪B1 l
      rcases labels with e|e|e
      · exact mem_union_left _ (mem_union_left _ (e ▸ h))
      · exact mem_union_left _ (mem_union_right _ (e ▸ h))
      · exact mem_union_right _ (e ▸ h)
    · obtain ⟨w,ws,dist⟩ := Graph189ThreeColumns.nonport_second hc cut cap xs xh (by omega)
          (ys hb) (yh b hb) (fun w ws wb => port ⟨w,ws,wb⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨w,ws,mem_filter.mpr ⟨hb,dist⟩⟩)
  have covered := (card_le_card cover).trans (card_union_le _ _)
  have used : (S.biUnion B2).card≤∑ w∈S,(B2 w).card := card_biUnion_le
  have sums (f : V→ℕ) : (∑ w∈S,f w)=f i+f j+f l := by
    simp [names,ij,il,jl,Nat.add_assoc]
  rw [sums] at used
  have raw := Graph189DebitedCutProduct.with_columns hc cut xs ys smaller cap xh yh
  have one (w : V) : X.filter (fun x => G.dist x w=1)=A1 w := by
    ext a
    simp only [A1,mem_filter,dist_eq_one_iff_adj]
    exact and_congr_right (fun _ => G.adj_comm a w)
  have two (w : V) : X.filter (fun x => G.dist x w=2)=A2 w := by
    ext a
    simp only [A2,mem_filter,dist_comm (u:=a) (v:=w)]
  have target (w : V) : Y.filter (fun b => G.dist w b=1)=B1 w := by
    simp only [B1,dist_eq_one_iff_adj]
  simp only [one,two,target,three,degree,xsize,ysize,sums] at raw
  have charge : ((3*g/2)*(2*(g+2)+3))≤(A1 i).card+(A1 j).card+(A1 l).card+
      ((A1 i).card*(B2 i).card+(B1 i).card*(A2 i).card)+
      ((A1 j).card*(B2 j).card+(B1 j).card*(A2 j).card)+
      ((A1 l).card*(B2 l).card+(B1 l).card*(A2 l).card) := by
    dsimp only [B2]
    rw [Nat.mul_comm (B1 i).card,Nat.mul_comm (B1 j).card,Nat.mul_comm (B1 l).card]
    rcases sizes with rfl|rfl <;> omega
  change ((B1 i).card=(g+1) → P.card≤(2*g+3)) ∧ ((B1 l).card=(g+1) → P.card≤(g+3)) ∧
    ((B1 j).card=(g+1) → (B1 l).card<(g+1) → (A1 l).card=g →
      P.card≤(g+3) ∨ (A1 i).card+(A1 j).card+(A1 l).card≤(2*g)) at cases
  apply Graph189ThreeNearArithmetic.impossible sizes (aBound i members.1) (aBound j members.2.1)
    (aBound l members.2.2) (bBound i members.1) rank (budget i) (budget j) (budget l) charge
  · intro nearI
    have h := cases.1 nearI
    omega
  · intro nearL
    have h := cases.2.1 nearL
    omega
  · intro nearJ smallL fullL
    rcases cases.2.2 nearJ smallL fullL with h|h
    · left
      omega
    · exact Or.inr h
theorem excludes_population (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (three : S.card=3) (cap : EvenBound G)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b)
    (k24 : G.secondSmallestDegree=24) (x33 : X.card=33) (y72 : Y.card=72) : False :=
  excludes_boundary (g:=22) (Or.inr rfl) hc cut smaller three cap xs ys xh yh k24 x33 y72
end Graph189ThreeNearGraph
end

section
namespace Graph189ThreeCutSaturation24
open Graph189ThreeCutSaturationTable
def GoodStrict (k x y : ℕ) : Prop :=
  3*k < y ∧ (9*k+x<3*y+15 ∨ (x+1<2*k ∧ 12*k<2*x+3*y+12)) ∧
    (x ≤ k-2 → 6*k+x<2*y+2)
instance (k x y : ℕ) : Decidable (GoodStrict k x y) := by
  unfold GoodStrict
  infer_instance
def first (x : ℕ) := max x (105-x)
def row (x : ℕ) : Bool :=
  (List.range (73+x/2-first x)).all fun j =>
    let y := first x+j
    decide ((24 < x → Charge 24 x y) → GoodStrict 24 x y ∨ (x=33 ∧ y=72))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : (List.range 73).all row=true := by decide
theorem arithmetic {x y : ℕ} (order : 105 ≤ x+y) (orient : x ≤ y)
    (base : x*(y+3)≤24*x+3*24*(24+1)) (charge : 24 < x → Charge 24 x y) :
    GoodStrict 24 x y ∨ (x=33 ∧ y=72) := by
  have bound : x≤72 := by
    by_contra! h
    have m := Nat.mul_le_mul_left x (show 73 ≤ y by omega)
    nlinarith only [base,m,h]
  by_cases large : 72+x/2 < y
  · left
    unfold GoodStrict
    omega
  have hx := List.all_eq_true.mp checked x (List.mem_range.mpr (by omega))
  have lower : first x ≤ y := max_le orient (by omega)
  have iy : y-first x<73+x/2-first x := by omega
  have hy := List.all_eq_true.mp hx (y-first x) (List.mem_range.mpr iy)
  have e : first x+(y-first x)=y := by omega
  simp only [e,decide_eq_true_eq] at hy
  exact hy charge
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
theorem quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (three : S.card=3)
    (cap : EvenBound G)
    (lo : 24 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤36)
    (order : 5*G.secondSmallestDegree ≤ Fintype.card V+11)
    (orient : (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
      (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card) :
    let k := G.secondSmallestDegree
    let x := (A.filter (fun a => k ≤ G.degree a)).card
    let y := (B.filter (fun b => k ≤ G.degree b)).card
    GoodStrict k x y := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun a => k ≤ G.degree a)
  let Y := B.filter (fun a => k ≤ G.degree a)
  by_cases pre : 25 ≤ G.secondSmallestDegree
  · obtain ⟨big,privateBound,residual⟩ := Graph189ThreeCutSaturationFacts.quotas hc cut minimum
      three cap pre hi order orient
    exact ⟨big,privateBound,fun small => by have h := residual small; omega⟩
  have k24 : k=24 := by change 24 ≤ k at lo; change ¬25 ≤ k at pre; omega
  have data := Graph189ThreeCutSaturationFacts.population_data hc cut minimum three cap orient
  change Fintype.card V ≤ X.card+Y.card+4 ∧ X.card*(Y.card+3) ≤ k*X.card+3*k*(k+1) ∧
    (k < X.card → Charge k X.card Y.card) at data
  rw [k24] at data
  change 5*k ≤ Fintype.card V+11 at order
  obtain ⟨sum,base,charge⟩ := data
  change GoodStrict k X.card Y.card
  rw [k24]
  rcases arithmetic (by omega) (show X.card ≤ Y.card from orient) base charge with yes|⟨x,y⟩
  · exact yes
  · have smaller (T : Finset V) (lt : T.card < S.card) :=
      Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
    exact False.elim (Graph189ThreeNearGraph.excludes_population hc cut smaller three cap
      (X:=X) (Y:=Y) (filter_subset _ _) (filter_subset _ _) (fun a ha => (mem_filter.mp ha).2)
      (fun b hb => (mem_filter.mp hb).2) k24 x y)
end Graph189ThreeCutSaturation24
end

section
open SimpleGraph Finset OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ThreeConnectivity
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_ge24 (connected : G.Connected)
    (cap : MaxEvenBound G)
    (degree : 24 ≤ G.secondSmallestDegree) (three : G.vertexConnectivity=3) :
    Traceable G := by
  classical
  by_cases prev : 33 ≤ G.secondSmallestDegree
  · exact Graph189ThreeConnectivity.traceable_ge33 connected cap prev three
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have least : G.degree z=G.minDegree := hz.symm
  obtain ⟨u,ne⟩ := exists_ne z
  have size : G.secondSmallestDegree < Fintype.card V := by
    rcases degree_pair (G:=G) u z ne with h|h
    · exact lt_of_le_of_lt h (G.degree_lt_card_verts u)
    · exact lt_of_le_of_lt h (G.degree_lt_card_verts z)
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  by_contra fail
  by_cases near : ∃ a b, ∃ p : (G.induce {v : V | v≠z}).Walk a b,p.IsHamiltonian
  · obtain ⟨a,b,p,hp⟩ := near
    have delta := Graph189RootedSplice.connectivity_le_degree (G:=G) z
    exact fail (Graph189RootedSplice.traceable_of_hamiltonian_minimum_deletion connected cap
      (by omega) z least (by omega) p hp)
  · have lower := Graph189LowConnectivityLift.minimum_deletion connected z least
      (by omega) (by omega) (by omega) (Or.inl three) point (by omega) fail near
    rw [three] at lower
    apply Graph189ThreeCut.excludes_from_quotas connected cap three (by omega)
    intro A B S cut sm orient
    let k := G.secondSmallestDegree
    let X := A.filter (fun a => k ≤ G.degree a)
    let Y := B.filter (fun b => k ≤ G.degree b)
    have sz := sm.trans three
    have bound := Graph189ThreeCutSaturation24.quotas connected cut sm sz
      (fun v => by have h := point v; omega) degree (by omega) (by omega) orient
    change Graph189ThreeCutSaturation24.GoodStrict k X.card Y.card at bound
    obtain ⟨big,privateBound,last⟩ := bound
    have one : (A \ X).card≤1 := by
      apply card_le_one.mpr
      intro x hx y hy
      by_contra ne
      rcases degree_pair (G:=G) x y ne with h|h
      · exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
      · exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩)
    have allCard := card_sdiff_add_card_eq_card (show X⊆A from filter_subset _ _)
    change 3*(k:ℤ) < Y.card ∧ (9*(k:ℤ)-15+X.card<3*(Y.card:ℤ) ∨
      ((A.card:ℤ)<2*k ∧ 12*(k:ℤ)<2*X.card+3*Y.card+12)) ∧
      ∀i∈S,(∀a∈A,k ≤ G.degree a → G.Adj a i) → 6*(k:ℤ)+X.card<2*(Y.card:ℤ)+2
    refine ⟨by omega,?_,?_⟩
    · rcases privateBound with loose|⟨dense,strict⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega,by omega⟩
    · intro i si common
      have smaller (T : Finset V) (lt : T.card < S.card) :=
        Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq sm)
      have lowerDegree : 24 ≤ k := degree
      have limited := Graph189CutColumnCaps.common_below_threshold connected cut smaller point
        (X:=X) (Y:=Y) (filter_subset _ _) (filter_subset _ _) (t:=1) (by omega) (by omega) si
        (fun a ha => common a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
      have residual := last (by omega)
      omega
end Graph189ThreeConnectivity
end

section
open SimpleGraph Finset Graph189ThreeCutSaturationTable
namespace Graph189ThreeOrderWindows
def cutoff : ℕ → ℕ
  | 9 => 44 | 10 => 48 | 11 => 52 | 12 => 57 | 13 => 61 | 14 => 65
  | 15 => 70 | 16 => 74 | 17 => 78 | 18 => 83 | 19 => 87 | 20 => 92
  | 21 => 96 | 22 => 100 | 23 => 105 | _ => 0
def start (k x : ℕ) := max x (cutoff k-4-x)
def row (k x : ℕ) : Bool :=
  (List.range (3*k+x/2+1-start k x)).all fun j =>
    let y := start k x+j
    decide (x*(y+3) ≤ k*x+3*k*(k+1) → (k < x → Charge k x y) → Graph189ThreeCutSaturation24.GoodStrict k x y ∨ k=22 ∧ x=30 ∧ y=66)
def valid (k : ℕ) := (List.range (3*k+1)).all (row k)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem table : (List.range 15).all (fun j => valid (9+j))=true := by decide
theorem quotas {k x y : ℕ} (lo : 9 ≤ k) (hi : k≤23) (xy : x ≤ y)
    (floor : cutoff k ≤ x+y+4) (base : x*(y+3) ≤ k*x+3*k*(k+1))
    (charge : k < x → Charge k x y) : Graph189ThreeCutSaturation24.GoodStrict k x y ∨ k=22 ∧ x=30 ∧ y=66 := by
  have top : x≤3*k := by
    by_contra! high
    have m := Nat.mul_le_mul_left x (show 3*k+1 ≤ y by omega)
    nlinarith only [base,m,high,Nat.zero_le (k*k)]
  by_cases big : 3*k+x/2 < y
  · left
    unfold Graph189ThreeCutSaturation24.GoodStrict
    omega
  have v := List.all_eq_true.mp table (k-9) (List.mem_range.mpr (by omega))
  rw [show 9+(k-9)=k by omega] at v
  have hx := List.all_eq_true.mp v x (List.mem_range.mpr (by omega))
  have lower : start k x ≤ y := max_le xy (by omega)
  have idx : y-start k x<3*k+x/2+1-start k x := by omega
  have hy := List.all_eq_true.mp hx (y-start k x) (List.mem_range.mpr idx)
  simp only [show start k x+(y-start k x)=y by omega,decide_eq_true_eq] at hy
  exact hy base charge
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (hc : G.Connected)
    (cap : MaxEvenBound G)
    (conn : G.vertexConnectivity=3) (lo : 9 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤23)
    (order : cutoff G.secondSmallestDegree ≤ Fintype.card V) : ∃a b,∃p : G.Walk a b,p.IsHamiltonian := by
  classical
  let k := G.secondSmallestDegree
  have fit : 4*k+4 < cutoff k := by
    change 9 ≤ k at lo
    change k≤23 at hi
    interval_cases k <;> decide
  exfalso
  apply Graph189ThreeCut.excludes_from_quotas hc cap conn (fit.trans_le order)
  intro A B S cut sm orient
  let X := A.filter (fun a => k ≤ G.degree a)
  let Y := B.filter (fun b => k ≤ G.degree b)
  have three := sm.trans conn
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  obtain ⟨pop,base,charge⟩ := Graph189ThreeCutSaturationFacts.population_data hc cut sm three point orient
  have good : Graph189ThreeCutSaturation24.GoodStrict k X.card Y.card := by
    rcases quotas lo hi orient (order.trans pop) base charge with h|⟨kk,xx,yy⟩
    · exact h
    exact False.elim (Graph189ThreeNearGraph.excludes_boundary (g:=20) (Or.inl rfl) hc cut
      (fun T lt => Graph189CutSides.connected_after_smaller_deletion T (lt.trans_eq sm)) three point
      (X:=X) (Y:=Y) (filter_subset _ _) (filter_subset _ _) (fun a ha => (mem_filter.mp ha).2)
      (fun a ha => (mem_filter.mp ha).2) kk xx yy)
  obtain ⟨big,privateBound,last⟩ := good
  change 3*k < Y.card at big
  change 9*k+X.card<3*Y.card+15 ∨ X.card+1<2*k ∧ 12*k<2*X.card+3*Y.card+12 at privateBound
  change X.card ≤ k-2 → 6*k+X.card<2*Y.card+2 at last
  have one : (A \ X).card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) x y ne with h|h
    · exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    · exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩)
  have count := card_sdiff_add_card_eq_card (show X⊆A from filter_subset _ _)
  change 3*(k:ℤ) < Y.card ∧ (9*(k:ℤ)-15+X.card<3*(Y.card:ℤ) ∨
    ((A.card:ℤ)<2*k ∧ 12*(k:ℤ)<2*X.card+3*Y.card+12)) ∧
    ∀i∈S,(∀a∈A,k ≤ G.degree a → G.Adj a i) → 6*(k:ℤ)+X.card<2*(Y.card:ℤ)+2
  refine ⟨by omega,?_,?_⟩
  · rcases privateBound with h|⟨h,j⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨by omega,by omega⟩
  · intro i si common
    have limited := Graph189CutColumnCaps.common_below_threshold hc cut
      (fun T lt => Graph189CutSides.connected_after_smaller_deletion T (lt.trans_eq sm))
      (fun v => by simpa only [Nat.add_comm 1] using point v) (X:=X) (Y:=Y) (filter_subset _ _) (filter_subset _ _)
      (t:=1) (by omega) (by change 2*G.secondSmallestDegree+1 < Y.card; dsimp only [k] at big; omega) si
      (fun a ha => common a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
    change X.card+1 < k at limited
    have h := last (by omega)
    omega
end Graph189ThreeOrderWindows
end

section
open SimpleGraph Finset OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ThreeConnectivity
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_ge22 (hc : G.Connected)
    (cap : MaxEvenBound G)
    (lo : 22 ≤ G.secondSmallestDegree) (three : G.vertexConnectivity=3) :
    ∃a b,∃p : G.Walk a b,p.IsHamiltonian := by
  by_cases high : 24 ≤ G.secondSmallestDegree
  · exact traceable_ge24 hc cap high three
  have eq : G.secondSmallestDegree=22 ∨ G.secondSmallestDegree=23 := by omega
  by_contra bad
  obtain ⟨z,least⟩ := G.exists_minimal_degree_vertex
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have deg := Graph189CutSides.connectivity_le_degree (G:=G) z
  have del : ¬∃a b,∃p : (G.induce {v : V | v≠z}).Walk a b,p.IsHamiltonian := by
    rintro ⟨a,b,p,hp⟩
    exact bad (Graph189RootedSplice.traceable_of_hamiltonian_minimum_deletion_unrestricted hc z least.symm
      (by omega) (by omega) point p hp)
  obtain ⟨u,ne⟩ := exists_ne z
  have count : G.secondSmallestDegree < Fintype.card V := by
    rcases degree_pair (G:=G) u z ne with h|h
    · exact lt_of_le_of_lt h (G.degree_lt_card_verts u)
    · exact lt_of_le_of_lt h (G.degree_lt_card_verts z)
  have lower := Graph189LowConnectivityLift.minimum_deletion hc z least.symm (by omega) (by omega) (by omega)
    (Or.inl three) point (by omega) bad del
  rw [three] at lower
  have old : 5*G.secondSmallestDegree ≤ Fintype.card V+11 := by rcases eq with h|h <;> rw [h] at lower ⊢ <;> omega
  have strict := Graph189ThreeStrictFloor.strict hc cap bad three (by omega) old
  apply bad (Graph189ThreeOrderWindows.traceable hc cap three (by omega) (by omega) ?_)
  rcases eq with h|h <;> rw [h] at strict ⊢ <;> norm_num [Graph189ThreeOrderWindows.cutoff] <;> omega
end Graph189ThreeConnectivity
end

section
namespace Graph189FourCutSaturationTable
def level (k x y : ℕ) : ℕ :=
  if 2*k+1 < y then k-2 else
  if 2*k < y ∨ (k < y ∧ 9*k < x+4*y) then k-1 else k
theorem level_order {k x y : ℕ} (xy : x ≤ y) : level k x y ≤ level k y x := by
  unfold level
  split_ifs <;> omega
def Charge (k x y : ℕ) : Prop :=
  let u := level k x y
  let v := level k y x
  x*y+4*x ≤ k*x+x+4*k*v ∨
    x*y+4*x+(v-u)*(y-k-2*v) ≤ k*x+4*u+4*k*v
def Good (k x y : ℕ) : Prop :=
  4*k < y ∧ 16*k+x<4*y+44 ∧ (x ≤ k → 12*k+x<3*y+12)
instance (k x y : ℕ) : Decidable (Charge k x y) := by unfold Charge; infer_instance
instance (k x y : ℕ) : Decidable (Good k x y) := by unfold Good; infer_instance
def start (k x : ℕ) := max x (6*k-24-x)
def row (k x : ℕ) : Bool :=
  (List.range (4*k+x/2+1-start k x)).all fun j =>
    let y := start k x+j
    decide (x*(y+4) ≤ k*x+4*k*(k+1) → (k < x → Charge k x y) → Good k x y)
def valid (k : ℕ) := (List.range (4*k+1)).all (row k)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table : (List.range 3).all (fun i => valid (33+i))=true := by decide
theorem quotas {k x y : ℕ} (lo : 33 ≤ k) (hi : k≤35) (xy : x ≤ y)
    (order : 6*k ≤ x+y+24) (base : x*(y+4) ≤ k*x+4*k*(k+1))
    (charge : k < x → Charge k x y) : Good k x y := by
  have bound : x≤4*k := by
    by_contra! high
    have a := Nat.mul_le_mul_left x (show 4*k+1 ≤ y by omega)
    have b := Nat.mul_le_mul_left k (show 4*k+1 ≤ x by omega)
    nlinarith only [a,b,base,high,Nat.zero_le (k*k)]
  by_cases large : 4*k+x/2 < y
  · unfold Good
    omega
  have h := List.all_eq_true.mp table (k-33) (List.mem_range.mpr (by omega))
  rw [show 33+(k-33)=k by omega] at h
  have hx := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have floor : start k x ≤ y := max_le xy (by omega)
  have iy : y-start k x<4*k+x/2+1-start k x := by omega
  have hy := List.all_eq_true.mp hx (y-start k x) (List.mem_range.mpr iy)
  have e : start k x+(y-start k x)=y := by omega
  simp only [e,decide_eq_true_eq] at hy
  exact hy base charge
end Graph189FourCutSaturationTable
end

section
namespace Graph189FourDegreeTable
open Graph189FourCutSaturationTable
def maxDeg (k : ℕ) := if k=31 then 34 else 36
def rowCap (k : ℕ) := if k=31 then 970 else 1035
theorem single {k a b u v : ℕ} (lo : 31 ≤ k) (hi : k≤32)
    (aMax : a+2 ≤ k) (bMax : b+2 ≤ k) (both : a+b ≤ maxDeg k) (room : u+v ≤ k) :
    a+(a*v+u*b)+(2*b+(if a+4 ≤ k+1 then 2 else 1)*v) ≤ rowCap k := by
  let w : ℕ := if a+4 ≤ k+1 then 2 else 1
  change a+(a*v+u*b)+(2*b+w*v) ≤ rowCap k
  have h : a*v+u*b+w*v ≤ k*max (a+w) b := by
    have one := Nat.mul_le_mul_right v (le_max_left (a+w) b)
    have two := Nat.mul_le_mul_left u (le_max_right (a+w) b)
    have three := Nat.mul_le_mul_right (max (a+w) b) room
    nlinarith only [one,two,three]
  have range : k=31 ∨ k=32 := by omega
  rcases range with rfl|rfl <;> norm_num [maxDeg,rowCap] at both ⊢ <;>
    dsimp only [w] at * <;> split_ifs at * <;> omega
def Necessary (k x y : ℕ) := maxDeg k+2 < x → x*(y+4)+2*y ≤ k*x+4*rowCap k
instance (k x y : ℕ) : Decidable (Necessary k x y) := by unfold Necessary; infer_instance
def floor (k x : ℕ) := max x (6*k-24-x)
def row (k x : ℕ) : Bool :=
  (List.range (4*k+x/2+1-floor k x)).all fun j =>
    let y := floor k x+j
    decide (x*(y+4) ≤ k*x+4*k*(k+1) → (k < x → Charge k x y) → Necessary k x y → Good k x y)
def valid (k : ℕ) := (List.range (4*k+1)).all (row k)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table : valid 31=true ∧ valid 32=true := by decide
theorem quotas {k x y : ℕ} (lo : 31 ≤ k) (hi : k≤32) (xy : x ≤ y)
    (order : 6*k ≤ x+y+24) (base : x*(y+4) ≤ k*x+4*k*(k+1))
    (charge : k < x → Charge k x y) (extra : Necessary k x y) : Good k x y := by
  have bound : x≤4*k := by
    by_contra! high
    have a := Nat.mul_le_mul_left x (show 4*k+1 ≤ y by omega)
    have b := Nat.mul_le_mul_left k (show 4*k+1 ≤ x by omega)
    nlinarith only [a,b,base,high,Nat.zero_le (k*k)]
  by_cases large : 4*k+x/2 < y
  · unfold Good
    omega
  have h : valid k=true := by rcases (show k=31 ∨ k=32 by omega) with rfl|rfl; exact table.1; exact table.2
  have hx := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have start : floor k x ≤ y := max_le xy (by omega)
  have iy : y-floor k x<4*k+x/2+1-floor k x := by omega
  have hy := List.all_eq_true.mp hx (y-floor k x) (List.mem_range.mpr iy)
  have e : floor k x+(y-floor k x)=y := by omega
  simp only [e,decide_eq_true_eq] at hy
  exact hy base charge extra
end Graph189FourDegreeTable
end

section
open SimpleGraph Finset Graph189FourDegreeTable
namespace Graph189FourDegreeWidth
theorem narrow {k n e w : ℤ} (lo : 31 ≤ k) (hi : k≤32) (floor : 6*k-19 ≤ n)
    (ep : 0 ≤ e) (em : e+3≤2*k) (width : 2*(n-2*k)+k*e≤(k+1)*w)
    (budget : w*(n-2*k-e-2) ≤ k*(k+e)) :
    (k=31 → e≤3) ∧ (k=32 → e≤4) := by
  have wp : 0 ≤ w := by
    by_contra! neg
    have := mul_neg_of_pos_of_neg (by omega : 0 < k+1) neg
    have := mul_nonneg (by omega : 0 ≤ k) ep
    omega
  let b := 6*k-19
  have reduced := (mul_le_mul_of_nonneg_left (by dsimp [b]; omega : b-2*k-e-2 ≤ n-2*k-e-2) wp).trans budget
  have witness : 2*(b-2*k)+k*e≤(k+1)*w := by dsimp [b]; omega
  dsimp [b] at reduced witness
  have top : e≤61 := by omega
  clear width budget floor b n
  interval_cases k <;> norm_num at em reduced witness ⊢ <;> interval_cases e <;> omega
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem max_degree (hc : G.Connected) (cap : MaxEvenBound G)
    (bad : ¬Traceable G) (lo : 31 ≤ G.secondSmallestDegree)
    (hi : G.secondSmallestDegree≤32) (floor : 6*G.secondSmallestDegree ≤ Fintype.card V+19) :
    G.maxDegree ≤ maxDeg G.secondSmallestDegree := by
  obtain ⟨ep,_,_,width,budget⟩ := Graph189ActualScalarWidth.bounds hc cap bad (by omega)
  have ceil := Graph189ThirdLayerDegreeCeiling.max_degree hc cap (by omega)
  have h := narrow (k:=(G.secondSmallestDegree:ℤ)) (n:=(Fintype.card V:ℤ))
    (by exact_mod_cast lo) (by exact_mod_cast hi) (by omega) ep
    (by change ((G.maxDegree-G.secondSmallestDegree : ℕ):ℤ)+3≤2*(G.secondSmallestDegree:ℤ); omega)
    width budget
  unfold maxDeg
  split <;> omega
end Graph189FourDegreeWidth
end

section
open SimpleGraph Finset Graph189FourCutSaturationTable
namespace Graph189FourCutSaturationFacts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S X Y : Finset V}
theorem first_column (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (four : S.card=4) (cap : EvenBound G)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b) {i : V} (hi : i∈S) :
    (X.filter (G.Adj i)).card ≤ level G.secondSmallestDegree X.card Y.card := by
  classical
  let k := G.secondSmallestDegree
  have cp (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm] using cap v
  change _ ≤ level k X.card Y.card
  unfold level
  split
  next high =>
    have h := Graph189CutColumnCaps.below_threshold hc cut smaller cp xs ys
      (t:=1) (by omega) high hi
    omega
  next low =>
    split
    next middle =>
      rcases middle with large|⟨many,aboveCutoff⟩
      · have h := Graph189CutColumnCaps.below_threshold hc cut smaller cp xs ys
          (t:=0) (by omega) (by omega) hi
        omega
      · by_contra! full
        have h := Graph189SaturatedOpposite.population hc cut.swap smaller cap ys xs yh xh many hi
          (show G.secondSmallestDegree≤(X.filter (G.Adj i)).card by change k ≤ _; omega)
        change X.card+S.card*Y.card ≤ k+S.card*(2*k) at h
        rw [four] at h
        omega
    next other =>
      obtain ⟨b,bb,bi⟩ := (cut.contacts_of_minimum smaller hi).2
      exact Graph189PortDifference.common_label_capacity hc cut
        (X:=(X.filter (G.Adj i))) ((filter_subset _ _).trans xs)
        (fun v hv => (mem_filter.mp hv).2.symm) bb bi cp
theorem population_data (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (four : S.card=4)
    (cap : EvenBound G)
    (orient : (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
      (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card) :
    let k := G.secondSmallestDegree
    let x := (A.filter (fun a => k ≤ G.degree a)).card
    let y := (B.filter (fun b => k ≤ G.degree b)).card
    (Fintype.card V ≤ x+y+5) ∧ x*(y+4) ≤ k*x+4*k*(k+1) ∧
      (k < x → Charge k x y) := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun a => k ≤ G.degree a)
  let Y := B.filter (fun b => k ≤ G.degree b)
  have xs : X⊆A := filter_subset _ _
  have ys : Y⊆B := filter_subset _ _
  have xh (a : V) (ha : a∈X) : k ≤ G.degree a := (mem_filter.mp ha).2
  have yh (b : V) (hb : b∈Y) : k ≤ G.degree b := (mem_filter.mp hb).2
  have smaller (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have cross := Graph189CrossBoundaryProduct.high_product cut hc smaller cap
  change X.card*Y.card+X.card*S.card ≤ X.card*k+S.card*(k*k)+S.card*k at cross
  rw [four] at cross
  have base : X.card*(Y.card+4) ≤ k*X.card+4*k*(k+1) := by nlinarith only [cross]
  have pop := Graph189MinimumQuotas.high_population_lower cut
  change (Fintype.card V:ℤ)-S.card-1≤(X.card:ℤ)+Y.card at pop
  rw [four] at pop
  have sa (i : V) (iS : i∈S) := first_column hc cut smaller four cap xs ys xh yh iS
  have sb (i : V) (iS : i∈S) := first_column hc cut.swap smaller four cap ys xs yh xh iS
  have lower : Fintype.card V ≤ X.card+Y.card+5 := by omega
  refine ⟨lower,base,fun many => ?_⟩
  have h := Graph189AsymmetricCharge.routeChoices_general hc cut smaller cap xs ys xh yh many
    (level_order (k:=k) orient) sa sb
  simpa [four,Charge,k] using h
theorem quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (four : S.card=4)
    (cap : EvenBound G)
    (lo : 33 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤35)
    (order : 6*G.secondSmallestDegree ≤ Fintype.card V+19)
    (orient : (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
      (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card) :
    let k := G.secondSmallestDegree
    let x := (A.filter (fun a => k ≤ G.degree a)).card
    let y := (B.filter (fun b => k ≤ G.degree b)).card
    Good k x y := by
  obtain ⟨pop,base,charge⟩ := population_data hc cut minimum four cap orient
  exact Graph189FourCutSaturationTable.quotas lo hi orient (by omega) base charge
end Graph189FourCutSaturationFacts
end

section
open Finset SimpleGraph
namespace Graph189FourDegreeColumns
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S X Y : Finset V}
theorem first_sum (cut : Graph189CutSides.CutSides G A B S) (xs : X⊆A) (ys : Y⊆B) (i : V) :
    (X.filter (G.Adj i)).card+(Y.filter (G.Adj i)).card ≤ G.maxDegree := by
  have d := cut.apart.mono ((filter_subset (G.Adj i) X).trans xs) ((filter_subset (G.Adj i) Y).trans ys)
  have inc : X.filter (G.Adj i) ∪ Y.filter (G.Adj i)⊆G.neighborFinset i := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
  have h := card_le_card inc
  rw [card_union_of_disjoint d,G.card_neighborFinset_eq_degree] at h
  exact h.trans (G.degree_le_maxDegree i)
theorem first_bound (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀T : Finset V,T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (four : S.card=4) (cp : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (xs : X⊆A) (ys : Y⊆B) (big : G.maxDegree+2 < Y.card) {i : V} (hi : i∈S) :
    (X.filter (G.Adj i)).card+2 ≤ G.secondSmallestDegree := by
  by_contra! fail
  have h := Graph189AlmostFullColumn.opposite_population hc cut smaller cp xs ys hi
    (t:=1) (by omega) (by omega)
  have degree := first_sum cut xs ys i
  omega
theorem weighted_cover (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card ≤ G.vertexConnectivity) (cap : ∀v,G.distEven v≤1+G.secondSmallestDegree)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀b∈Y,G.secondSmallestDegree ≤ G.degree b) (many : G.secondSmallestDegree < X.card) :
    2*Y.card≤∑ i∈S,(2*(Y.filter (G.Adj i)).card+
      (if (X.filter (G.Adj i)).card+S.card ≤ G.secondSmallestDegree+1 then 2 else 1)*
        (Y.filter (fun b => G.dist i b=2)).card) := by
  classical
  let w (i : V) : ℕ := if (X.filter (G.Adj i)).card+S.card ≤ G.secondSmallestDegree+1 then 2 else 1
  let fee (i b : V) : ℕ := (if G.Adj i b then 2 else 0)+(if G.dist i b=2 then w i else 0)
  have positive (i : V) : 1 ≤ w i := by simp only [w]; split <;> decide
  have row (b : V) (hb : b∈Y) : 2≤∑ i∈S,fee i b := by
    have unit (i : V) (hi : i∈S) := single_le_sum (fun j (_ : j∈S) => Nat.zero_le (fee j b)) hi
    by_cases port : ∃i∈S,G.Adj i b
    · obtain ⟨i,si,ib⟩ := port
      apply le_trans _ (unit i si)
      simp only [fee,if_pos ib]
      omega
    have np (i : V) (si : i∈S) (ib : G.Adj i b) := port ⟨i,si,ib⟩
    obtain ⟨i,si,di⟩ := Graph189ThreeColumns.nonport_second hc cut cap xs xh many (ys hb) (yh b hb) np
    by_cases unique : ∀ j∈S,G.dist j b=2 → i=j
    · have wit : Graph189SoleNearestSides.Witness G B S b i := ⟨ys hb,si,yh b hb,np,di,unique⟩
      have debit := (Graph189SoleNearestSides.debit hc cut.swap minimum
        (fun x => by simpa only [Nat.add_comm] using cap x) wit).1
      have sub := card_le_card (filter_subset_filter (G.Adj i) xs)
      have wi : w i=2 := if_pos (by omega)
      apply le_trans _ (unit i si)
      simp only [fee,if_pos di,wi]
      omega
    push Not at unique
    obtain ⟨j,sj,dj,diff⟩ := unique
    have sub : ({i,j}:Finset V)⊆S := insert_subset si (singleton_subset_iff.mpr sj)
    have h := sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => Nat.zero_le (fee a b))
    apply le_trans _ h
    simp [diff,fee,di,dj]
    have pi := positive i
    have pj := positive j
    omega
  have total := sum_le_sum row
  simp only [sum_const,smul_eq_mul] at total
  rw [Finset.sum_comm] at total
  have col (i : V) : (∑ b∈Y,fee i b)=2*(Y.filter (G.Adj i)).card+
        w i*(Y.filter (fun b => G.dist i b=2)).card := by
    simp only [fee,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
  simp_rw [col] at total
  simpa only [Nat.mul_comm Y.card 2] using total
end Graph189FourDegreeColumns
end

section
open Finset SimpleGraph Graph189FourDegreeTable
namespace Graph189FourDegreeFacts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (four : S.card=4)
    (cap : ∀v,G.distEven v≤1+G.secondSmallestDegree)
    (lo : 31 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤32)
    (mx : G.maxDegree ≤ maxDeg G.secondSmallestDegree)
    (order : 6*G.secondSmallestDegree ≤ Fintype.card V+19)
    (orient : (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
      (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card) :
    let k := G.secondSmallestDegree
    let x := (A.filter (fun a => k ≤ G.degree a)).card
    let y := (B.filter (fun b => k ≤ G.degree b)).card
    Graph189FourCutSaturationTable.Good k x y := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun a => k ≤ G.degree a)
  let Y := B.filter (fun b => k ≤ G.degree b)
  have xs : X⊆A := filter_subset _ _
  have ys : Y⊆B := filter_subset _ _
  have xh (a : V) (ha : a∈X) : k ≤ G.degree a := (mem_filter.mp ha).2
  have yh (b : V) (hb : b∈Y) : k ≤ G.degree b := (mem_filter.mp hb).2
  obtain ⟨pop,base,charge⟩ := Graph189FourCutSaturationFacts.population_data hc cut minimum four cap orient
  change Fintype.card V ≤ X.card+Y.card+5 at pop
  change X.card ≤ Y.card at orient
  apply Graph189FourDegreeTable.quotas lo hi orient (by change 6*G.secondSmallestDegree ≤ X.card+Y.card+24; omega) base charge
  intro many
  change maxDeg k+2 < X.card at many
  change G.maxDegree ≤ maxDeg k at mx
  have cp (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm] using cap v
  have smaller (T : Finset V) (lt : T.card < S.card) := Graph189CutSides.connected_after_smaller_deletion
    (G:=G) T (lt.trans_eq minimum)
  have kx : k < X.card := by dsimp [maxDeg] at many; change k≤32 at hi; split_ifs at many <;> omega
  let a (i : V) := (X.filter (G.Adj i)).card
  let b (i : V) := (Y.filter (G.Adj i)).card
  let u (i : V) := (X.filter (fun x => G.dist i x=2)).card
  let v (i : V) := (Y.filter (fun y => G.dist i y=2)).card
  let f (i : V) := a i+(a i*v i+u i*b i)+(2*b i+(if a i+4 ≤ k+1 then 2 else 1)*v i)
  have combined (i : V) (si : i∈S) : f i ≤ rowCap k :=
    single lo hi
      (Graph189FourDegreeColumns.first_bound hc cut smaller four cp xs ys (by omega) si)
      (Graph189FourDegreeColumns.first_bound hc cut.swap smaller four cp ys xs (by omega) si)
      ((Graph189FourDegreeColumns.first_sum cut xs ys i).trans mx)
      (Graph189PrivateQuota.two_layer_budget G (cp i) _ _
        (cut.apart.mono ((filter_subset _ _).trans xs) ((filter_subset _ _).trans ys))
        (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2))
  have sum := sum_le_sum combined
  simp only [f,sum_add_distrib,sum_const,smul_eq_mul,four] at sum
  have coverage := Graph189FourDegreeColumns.weighted_cover hc cut minimum.le cap xs ys xh yh kx
  rw [four] at coverage
  have raw := Graph189DebitedCutProduct.with_columns hc cut xs ys smaller cap xh yh
  have aeq (i : V) : (X.filter fun x => G.dist x i=1).card=a i := by simp [a,dist_eq_one_iff_adj,G.adj_comm]
  have ueq (i : V) : (X.filter fun x => G.dist x i=2).card=u i := by simp [u,G.dist_comm]
  have beq (i : V) : (Y.filter fun y => G.dist i y=1).card=b i := by simp [b,dist_eq_one_iff_adj]
  simp only [aeq,ueq,beq,four] at raw
  change X.card*Y.card+X.card*4 ≤ X.card*k+(∑ i∈S,a i)+∑ i∈S,(a i*v i+u i*b i) at raw
  change 2*Y.card≤∑ i∈S,(2*b i+(if a i+4 ≤ k+1 then 2 else 1)*v i) at coverage
  simp only [sum_add_distrib] at raw coverage
  change X.card*(Y.card+4)+2*Y.card ≤ k*X.card+4*rowCap k
  rw [Nat.mul_add,Nat.mul_comm k X.card]
  omega
end Graph189FourDegreeFacts
end
