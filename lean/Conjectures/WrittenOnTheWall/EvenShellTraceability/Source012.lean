import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source011

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open Finset SimpleGraph Graph189ExteriorGap Graph189ContactGroupCensus
namespace Graph189RootedSplice
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem omitted_plus_vertices {a b : V} (q : G.Walk a b) (hq : q.IsPath) :
    ((univ : Finset V) \ q.support.toFinset).card+q.support.length=Fintype.card V := by
  have c := card_sdiff_add_card_inter (univ : Finset V) q.support.toFinset
  rwa [univ_inter,List.toFinset_card_of_nodup hq.support_nodup,card_univ] at c
theorem transfer_contacts {a b : V} (q : G.Walk a b)
    (A : Finset ℕ) (uniform : ∀ v : {w : V // w∈((univ : Finset V) \ q.support.toFinset)}, contactPositions q v.val=A)
    {i j : V} (iOff : i∉q.support) (jOff : j∉q.support) {c : V} (member : c∈q.support)
    (edge : G.Adj c i) : G.Adj c j := by
  let x : {w : V // w∈((univ : Finset V) \ q.support.toFinset)} := ⟨i,mem_sdiff.mpr ⟨mem_univ _,fun h => iOff (List.mem_toFinset.mp h)⟩⟩
  let y : {w : V // w∈((univ : Finset V) \ q.support.toFinset)} := ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun h => jOff (List.mem_toFinset.mp h)⟩⟩
  obtain ⟨t,valid,value⟩ := List.mem_iff_getElem.mp member
  have atPos := (get_at q valid).symm.trans value
  have hit : t∈contactPositions q x.val := (mem_contactPositions _ _ _).mpr ⟨valid,by rwa [atPos]⟩
  rw [uniform x,←uniform y] at hit
  have actual := ((mem_contactPositions _ _ _).mp hit).2
  rwa [atPos] at actual
theorem uniform_gap_exclusion : UniformGapExclusion G := by
  classical
  intro root m u k two balanced total cap budget initial setup
  obtain ⟨x,y,p,hp,rootOn,order,longest⟩ := initial
  have uniform {a b : V} (q : G.Walk a b) (hq : q.IsPath) (on : root∈q.support)
      (mx : ∀ {x y}, ∀ s : G.Walk x y, s.IsPath → root∈s.support → s.length ≤ q.length)
      (eq : ((univ : Finset V) \ q.support.toFinset).card=m) :
      ∃ A : Finset ℕ, A.card=u ∧ ∀ v : {w : V // w∈((univ : Finset V) \ q.support.toFinset)}, contactPositions q v.val=A := by
    let E : Finset V := univ \ q.support.toFinset
    obtain ⟨routes,rows⟩ := setup q hq on mx eq
    obtain ⟨j,range,value⟩ := List.mem_iff_getElem.mp on
    let t : Fin q.support.length := ⟨j,range⟩
    have position : q.support[t.val]=root := value
    have num := omitted_plus_vertices q hq
    refine uniform_of_protected_census q hq t (fun r hr member => mx r hr (position ▸ member))
      E (fun w hw h => (mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)) routes u two
      (by change u≤((univ : Finset V) \ q.support.toFinset).card; omega) rows ?_
    change q.support.length+((univ : Finset V) \ q.support.toFinset).card+2 ≤ _
    rw [eq]
    omega
  let E : Finset V := univ \ p.support.toFinset
  have omits (i : V) (h : i∈E) : i∉p.support := fun on =>
    (mem_sdiff.mp h).2 (List.mem_toFinset.mpr on)
  obtain ⟨A,marks,old⟩ := uniform p hp rootOn longest order
  obtain ⟨routes,_⟩ := setup p hp rootOn longest order
  have count : Fintype.card E=m := by rw [Fintype.card_coe]; exact order
  have many : 1<(univ : Finset E).card := by rw [card_univ,count]; omega
  obtain ⟨a,_⟩ := card_pos.mp (by omega : 0<(univ : Finset E).card)
  obtain ⟨b,_,different⟩ := exists_mem_ne many a
  have oldEdge (v : V) (on : v∈p.support) : G.Adj v a.val → G.Adj v b.val :=
    transfer_contacts p A old (omits _ a.property) (omits _ b.property) on
  obtain ⟨i,valid,atRoot⟩ := List.mem_iff_getElem.mp rootOn
  let t : Fin p.support.length := ⟨i,valid⟩
  have location : p.getVert t.val=root := (get_at p valid).symm.trans atRoot
  have num := omitted_plus_vertices p hp
  have room : p.support.length+m+2≤(u+1)*(m+1)+u := by omega
  have rowCount : (contactPositions p a.val).card=u := by rw [old a,marks]
  obtain ⟨I,J,dis,safeI,safeJ⟩ := two_full_gaps_on_protected_path p hp root t location longest
    E m u order two balanced omits a b different.symm routes oldEdge rowCount room
  have alt {c e : V} (q : G.Walk c e) (hq : q.IsPath) (on : root∈q.support) (same : q.length=p.length) :
      ∀ i, i∉q.support → ∀ j, j∉q.support → ∀ w∈q.support, G.Adj w i → G.Adj w j := by
    have longestQ {f g} (s : G.Walk f g) (hs : s.IsPath) (mem : root∈s.support) : s.length ≤ q.length := by
      rw [same]
      exact longest s hs mem
    have sizes := omitted_plus_vertices q hq
    have lp := p.length_support
    have lq := q.length_support
    have eq : ((univ : Finset V) \ q.support.toFinset).card=m := by omega
    obtain ⟨B,_,common⟩ := uniform q hq on longestQ eq
    intro i hi j hj w hw
    exact transfer_contacts q B common hi hj hw
  have measure (g : TightGap p a.val m) (safe : root∉g.block) :=
    full_gap_dist_two p hp root rootOn E m order omits a b different.symm routes oldEdge
      (fun r hr on same => alt r hr on same) g safe
  have excess := even_budget_of_full_gaps p hp a.val m k I J dis (measure I safeI) (measure J safeJ) (cap a.val)
  omega
theorem traceable_of_hamiltonian_minimum_deletion_unrestricted (hc : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b)
    (hr : r.IsHamiltonian) : Traceable G :=
  traceable_of_minimum_deletion_via_uniform_exchange uniform_gap_exclusion hc z least three k5 cap r hr
end Graph189RootedSplice
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189RootedSplice
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189OrdinaryPathGap
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
def Longest {x y : V} (p : G.Walk x y) : Prop :=
  ∀ {a b : V}, ∀ q : G.Walk a b, q.IsPath → q.length ≤ p.length
def Near {x y : V} (p : G.Walk x y) : Prop :=
  Fintype.card V ≤ p.support.length + (G.secondSmallestDegree + 1) / 2 + 1
def CliqueExterior {x y : V} (p : G.Walk x y) : Prop :=
  let E := univ \ p.support.toFinset
  E.card = (G.secondSmallestDegree + 1) / 2 + 1 ∧
    ∀ a ∈ E, ∀ b ∈ E, a ≠ b → G.Adj a b
theorem second_layer_budget (cap : EvenBound G)
    (a : V) : (univ.filter (fun b => G.dist a b = 2)).card ≤ G.secondSmallestDegree := by
  classical
  let T := univ.filter (fun b => G.dist a b = 2)
  have absent : a ∉ T := by simp [T]
  have subset : insert a T ⊆ univ.filter (fun b => Even (G.dist a b)) := by
    intro b hb
    rcases mem_insert.mp hb with rfl | member
    · simp
    · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp member).2]; decide⟩
  have count := card_le_card subset
  rw [card_insert_of_notMem absent] at count
  change T.card + 1 ≤ G.distEven a at count
  have bound := cap a
  change T.card ≤ G.secondSmallestDegree
  omega
theorem high_exterior_neighbor [Nontrivial V]
    (cap : EvenBound G)
    (k5 : 5 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (longest : Longest p)
    {a : V} (outside : a ∉ p.support) (high : G.secondSmallestDegree ≤ G.degree a) :
    ∃ b, b ∉ p.support ∧ G.secondSmallestDegree ≤ G.degree b ∧ G.Adj a b := by
  classical
  by_contra none
  let O := G.neighborFinset a \ p.support.toFinset
  have off {b : V} (hb : b ∈ O) : b ∉ p.support :=
    fun on => (mem_sdiff.mp hb).2 (List.mem_toFinset.mpr on)
  have edge {b : V} (hb : b ∈ O) : G.Adj a b :=
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hb).1
  have low {b : V} (hb : b ∈ O) : G.degree b < G.secondSmallestDegree :=
    Nat.lt_of_not_ge (fun h => none ⟨b,off hb,h,edge hb⟩)
  have one : O.card ≤ 1 := card_le_one_iff.mpr (by
    intro b c hb hc
    by_contra ne
    rcases degree_pair (G:=G) b c ne with h | h
    · exact (not_le_of_gt (low hb)) h
    · exact (not_le_of_gt (low hc)) h)
  have split := card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  rw [G.card_neighborFinset_eq_degree, ← contact_card_neighbors p hp a] at split
  change O.card + (contactPositions p a).card = G.degree a at split
  have quota := second_layer_budget cap a
  by_cases empty : O.card = 0
  · have marks : (contactPositions p a).Nonempty := card_pos.mp (by omega)
    have witness := single_positions_lt_path_shell p hp longest outside marks
    have subset : p.support.toFinset.filter (fun b => G.dist a b = 2) ⊆
        univ.filter (fun b => G.dist a b = 2) :=
      filter_subset_filter _ (subset_univ _)
    have bound := (card_le_card subset).trans quota
    omega
  · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < O.card by omega)
    have bound := cross_contact_degree p hp longest outside (off hb) (edge hb) quota
    rw [← contact_card_neighbors p hp a] at bound
    change (contactPositions p a).card + G.degree b ≤ G.secondSmallestDegree + O.card at bound
    have bMinimum := minimum.trans (G.minDegree_le_degree b)
    omega
theorem near_exterior_clique [Nontrivial V]
    (cap : EvenBound G)
    (k5 : 5 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (longest : Longest p) (near : Near p)
    (highOutside : ∃ a, a ∉ p.support ∧ G.secondSmallestDegree ≤ G.degree a) :
    CliqueExterior p := by
  classical
  let E := univ \ p.support.toFinset
  let h := (G.secondSmallestDegree + 1) / 2
  have outside {a : V} (ha : a ∈ E) : a ∉ p.support :=
    fun on => (mem_sdiff.mp ha).2 (List.mem_toFinset.mpr on)
  have internal {a : V} (ha : a ∈ E) (high : G.secondSmallestDegree ≤ G.degree a) :
      h ≤ (G.neighborFinset a \ p.support.toFinset).card := by
    obtain ⟨b,bOutside,bHigh,ab⟩ := high_exterior_neighbor cap k5 minimum p hp longest (outside ha) high
    have bound := half_degree_outside_longest p hp longest (outside ha) bOutside ab
      (second_layer_budget cap a) bHigh
    dsimp [h]
    omega
  have within (a : V) : G.neighborFinset a \ p.support.toFinset ⊆ E.erase a := by
    intro b hb
    obtain ⟨adj,off⟩ := mem_sdiff.mp hb
    have different := ((G.mem_neighborFinset _ _).mp adj).ne.symm
    exact mem_erase.mpr ⟨different,mem_sdiff.mpr ⟨mem_univ _,off⟩⟩
  have total := card_sdiff_add_card_inter (univ : Finset V) p.support.toFinset
  rw [univ_inter,List.toFinset_card_of_nodup hp.support_nodup,card_univ] at total
  change E.card + p.support.length = Fintype.card V at total
  change Fintype.card V ≤ p.support.length + h + 1 at near
  obtain ⟨a,off,high⟩ := highOutside
  have inE : a ∈ E := mem_sdiff.mpr ⟨mem_univ _,fun hit => off (List.mem_toFinset.mp hit)⟩
  have lower := (internal inE high).trans (card_le_card (within a))
  rw [card_erase_of_mem inE] at lower
  have size : E.card = h + 1 := by omega
  change E.card = h + 1 ∧ _
  refine ⟨size,?_⟩
  have fromHigh {a b : V} (ha : a ∈ E) (hb : b ∈ E) (ne : a ≠ b)
      (high : G.secondSmallestDegree ≤ G.degree a) : G.Adj a b := by
    have count := internal ha high
    have saturated := eq_of_subset_of_card_le (within a) (by
      rw [card_erase_of_mem ha,size]
      omega)
    have hit : b ∈ G.neighborFinset a \ p.support.toFinset :=
      saturated.symm ▸ mem_erase.mpr ⟨ne.symm,hb⟩
    exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hit).1
  intro a ha b hb ne
  rcases degree_pair (G:=G) a b ne with high | high
  · exact fromHigh ha hb ne high
  · exact (fromHigh hb ha ne.symm high).symm
theorem high_omitted_of_nontraceable [Nontrivial V] (hc : G.Connected)
    (cap : EvenBound G)
    (k5 : 5 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (notTraceable : ¬ Traceable G)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (longest : Longest p) :
    ∃ a, a ∉ p.support ∧ G.secondSmallestDegree ≤ G.degree a := by
  classical
  by_contra never
  let E := univ \ p.support.toFinset
  have small (a : V) (ha : a ∈ E) : G.degree a < G.secondSmallestDegree :=
    Nat.lt_of_not_ge (fun high => never ⟨a,fun h => (mem_sdiff.mp ha).2 (List.mem_toFinset.mpr h),high⟩)
  have one : E.card ≤ 1 := card_le_one_iff.mpr (by
    intro a b ha hb
    by_contra different
    rcases degree_pair (G:=G) a b different with high | high
    · exact (not_le_of_gt (small a ha)) high
    · exact (not_le_of_gt (small b hb)) high)
  have total := card_sdiff_add_card_inter (univ : Finset V) p.support.toFinset
  rw [univ_inter,List.toFinset_card_of_nodup hp.support_nodup,card_univ] at total
  change E.card + p.support.length = Fintype.card V at total
  have cap' (a : V) : G.distEven a ≤ G.secondSmallestDegree + 1 := by
    simpa only [Nat.add_comm] using cap a
  have minPoint (a : V) : 3 ≤ G.degree a := minimum.trans (G.minDegree_le_degree a)
  obtain ⟨z,low,a,b,P,hP⟩ := Graph189ExteriorDegreeCycle.near_longest_has_hamiltonian_low_deletion
    p hp longest (by omega) notTraceable k5 cap' minPoint
  have least : G.degree z = G.minDegree := by
    obtain ⟨w,hw⟩ := G.exists_minimal_degree_vertex
    by_cases eq : w = z
    · subst w
      exact hw.symm
    have high := (degree_pair (G:=G) w z eq).resolve_right (not_le_of_gt low)
    have minimal := G.minDegree_le_degree z
    omega
  exact notTraceable (traceable_of_hamiltonian_minimum_deletion_unrestricted hc z least
    (minPoint z) k5 cap' P hP)
theorem ordinary_path_room [Nontrivial V] (hc : G.Connected)
    (cap : EvenBound G)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (clique : CliqueExterior p) :
    p.support.length ≤ (G.secondSmallestDegree/2+1)*(univ \ p.support.toFinset).card +
      2*(G.secondSmallestDegree/2) := by
  classical
  let E := univ \ p.support.toFinset
  let k := G.secondSmallestDegree
  let u := k/2
  change E.card = (k+1)/2+1 ∧ _ at clique
  have size := clique.1
  have allCount := card_sdiff_add_card_inter (univ : Finset V) p.support.toFinset
  rw [univ_inter,List.toFinset_card_of_nodup hp.support_nodup,card_univ] at allCount
  change E.card+p.support.length=Fintype.card V at allCount
  have maximum : (univ.image (distEven G)).max' (by simp) ≤ 1 + k := by
    apply max'_le
    rintro _ hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact cap z
  have upper := Graph189OrderBound.order_le hc maximum
  change Fintype.card V ≤ 1 + G.minDegree + k + (k+1)^2/4 at upper
  obtain ⟨vertex,degree⟩ := Graph189QuadraticOrder.second_attained (G:=G)
  have minBound : G.minDegree ≤ k := (G.minDegree_le_degree vertex).trans_eq degree
  have pathRoom : p.support.length ≤ (u+1)*E.card+2*u := by
    have split := Nat.div_add_mod k 2
    have remain := Nat.mod_lt k (by decide : 0 < 2)
    have factor : k = 2*u + k % 2 := by dsimp [u]; omega
    by_cases parity : k % 2 = 0
    · have eq : k = 2*u := by omega
      have e : E.card = u+1 := by rw [eq] at size; omega
      have square : (k+1)^2/4 = u*(u+1) := by
        rw [eq,show (2*u+1)^2 = 4*(u*(u+1))+1 by ring]
        omega
      rw [square,eq] at upper
      rw [e] at allCount ⊢
      nlinarith
    · have eq : k = 2*u+1 := by omega
      have e : E.card = u+2 := by rw [eq] at size; omega
      have square : (k+1)^2/4 = (u+1)^2 := by
        rw [eq,show (2*u+1+1)^2 = 4*(u+1)^2 by ring]
        omega
      rw [square,eq] at upper
      rw [e] at allCount ⊢
      nlinarith
  exact pathRoom
theorem ordinary_census [Nontrivial V] (hc : G.Connected)
    (cap : EvenBound G)
    (k5 : 5 ≤ G.secondSmallestDegree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (longest : Longest p)
    (clique : CliqueExterior p) :
    let E := univ \ p.support.toFinset
    ∃ A : Finset ℕ, A.card = G.secondSmallestDegree / 2 ∧
      (∀ v : E, contactPositions p v.val ⊆ A) ∧
      ∀ v : E, G.secondSmallestDegree ≤ G.degree v.val → contactPositions p v.val = A := by
  classical
  let E := univ \ p.support.toFinset
  let k := G.secondSmallestDegree
  let u := k / 2
  let H : Finset E := univ.filter fun v => k ≤ G.degree v.val
  let L : Finset E := univ.filter fun v => ¬ k ≤ G.degree v.val
  change E.card = (k+1)/2 + 1 ∧ _ at clique
  have size := clique.1
  have outside (a : V) (ha : a ∈ E) : a ∉ p.support :=
    fun on => (mem_sdiff.mp ha).2 (List.mem_toFinset.mpr on)
  have full : G.induce (E : Set V) = ⊤ := by
    ext a b
    change G.Adj a.val b.val ↔ a ≠ b
    constructor
    · exact fun edge same => edge.ne (congrArg Subtype.val same)
    · exact fun different => clique.2 a.val a.property b.val b.property
        (fun same => different (Subtype.ext same))
  have routes (a b : E) (ne : a ≠ b) :
      ∃ q : (G.induce (E : Set V)).Walk a b, q.IsHamiltonian := by
    rw [full]
    exact Graph189TerminalLeafClosure.complete_prescribed a b ne
  have leastTwo : 2 ≤ u := by dsimp [u,k]; omega
  have enoughSpace : u < E.card := by dsimp [u]; omega
  have lowCount : L.card ≤ 1 := card_le_one_iff.mpr (by
    intro a b ha hb
    by_contra different
    have diff : a.val ≠ b.val := fun e => different (Subtype.ext e)
    rcases degree_pair (G:=G) a.val b.val diff with high | high
    · exact (mem_filter.mp ha).2 high
    · exact (mem_filter.mp hb).2 high)
  have sideCount : H.card + L.card = E.card := by
    have eq := card_filter_add_card_filter_not (s:=(univ : Finset E))
      (p:=fun v => k ≤ G.degree v.val)
    rw [card_univ,Fintype.card_coe] at eq
    exact eq
  have many : u ≤ H.card := by dsimp [u]; omega
  have privateOverflow : 3 ≤ u ∨ u < H.card := by
    have hk : 5 ≤ k := k5
    dsimp [u]
    omega
  have rows (a : E) (ha : a ∈ H) : u ≤ (contactPositions p a.val).card := by
    have high := (mem_filter.mp ha).2
    have subset : G.neighborFinset a.val \ p.support.toFinset ⊆ E.erase a.val := by
      intro b hb
      obtain ⟨adj,off⟩ := mem_sdiff.mp hb
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp adj).ne.symm,
        mem_sdiff.mpr ⟨mem_univ _,off⟩⟩
    have bound := card_le_card subset
    rw [card_erase_of_mem a.property] at bound
    have split := card_sdiff_add_card_inter (G.neighborFinset a.val) p.support.toFinset
    rw [G.card_neighborFinset_eq_degree,←contact_card_neighbors p hp a.val] at split
    dsimp [u]
    omega
  have pathRoom := ordinary_path_room hc cap p hp clique
  obtain ⟨A,count,cover,uniform⟩ := Graph189ContactGroupCensus.uniform_of_ordinary_census
    p hp longest E outside routes H u leastTwo many enoughSpace privateOverflow rows pathRoom
  refine ⟨A,count,cover,?_⟩
  intro v high
  exact uniform v (mem_filter.mpr ⟨mem_univ _,high⟩)
end Graph189OrdinaryPathGap
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189ContactGroupCensus Graph189RootedSplice
namespace Graph189OrdinaryPathGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
theorem find_tight_interval (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (E : Finset V) (m u : ℕ) (size : E.card=m) (two : 2 ≤ u) (positive : 0 < m)
    (outside : ∀ v∈E, v∉p.support) (a b : E) (ne : a≠b)
    (routes : ∀ i j : E, i≠j → ∃ h : (G.induce (E : Set V)).Walk i j, h.IsHamiltonian)
    (uniform : ∀ v∈p.support, G.Adj v a.val → G.Adj v b.val)
    (marks : (contactPositions p a.val).card=u) (room : p.support.length≤(u+1)*m+2*u) :
    ∃ lo hi : ℕ, lo+m=hi ∧ hi ≤ p.support.length ∧
      ∃ J : TightGap p a.val m, J.block=pathSegment p lo hi := by
  classical
  let z := a.val
  have marksPositive : 1≤(contactPositions p z).card := by dsimp [z]; omega
  let A := contactPositions p z
  let d := A.card
  let L := p.support.length
  let mark : Fin d ↪o ℕ := A.orderEmbOfFin rfl
  have real (i : Fin d) : mark i < L ∧ G.Adj (p.getVert (mark i)) z :=
    (mem_contactPositions p z _).mp (A.orderEmbOfFin_mem rfl i)
  let f : ℕ → ℕ
    | 0 => 0
    | j+1 => if h : j < d then mark ⟨j,h⟩+1 else L+1
  let hi (i : Fin (d+1)) := if h : i.val < d then mark ⟨i.val,h⟩ else L
  have successor (i : Fin (d+1)) : f (i.val+1)=hi i+1 := by
    by_cases h : i.val < d <;> simp [f,hi,h]
  have endBound (i : Fin (d+1)) : hi i ≤ L := by
    dsimp [hi]
    split <;> rename_i h
    · exact (real ⟨i.val,h⟩).1.le
    · rfl
  have loBound (i : Fin (d+1)) : f i.val ≤ hi i := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f]
    | succ j =>
      have jd : j < d := by omega
      change f (j+1) ≤ if t : j+1 < d then mark ⟨j+1,t⟩ else L
      simp only [f,dif_pos jd]
      split <;> rename_i h
      · exact mark.strictMono (show (⟨j,jd⟩ : Fin d) < ⟨j+1,h⟩ by exact Nat.lt_succ_self j)
      · exact (real ⟨j,jd⟩).1
  have before (i : Fin (d+1)) (positive : 0 < f i.val) : G.Adj (p.getVert (f i.val-1)) z := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f] at positive
    | succ j =>
      have jd : j < d := by omega
      simpa [f,jd] using (real ⟨j,jd⟩).2
  have after (i : Fin (d+1)) (below : hi i < L) : G.Adj z (p.getVert (hi i)) := by
    by_cases h : i.val < d
    · simpa [hi,h] using (real ⟨i.val,h⟩).2.symm
    · simp [hi,h] at below
  have oneBound (i : Fin (d+1)) : 0 < f i.val ∨ hi i < L := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero =>
      have h : 0 < d := marksPositive
      exact Or.inr (by simpa [hi,h] using (real ⟨0,h⟩).1)
    | succ j =>
      have jd : j < d := by omega
      exact Or.inl (by simp [f,jd])
  have silent (i : Fin (d+1)) (t : ℕ) (lt : f i.val ≤ t) (tr : t < hi i) : ¬G.Adj z (p.getVert t) := by
    intro edge
    have trange : t < p.support.length := tr.trans_le (endBound i)
    have tin : t∈A := (mem_contactPositions p z t).mpr ⟨trange,edge.symm⟩
    let iso := A.orderIsoOfFin (show A.card=d from rfl)
    let pos : Fin d := iso.symm ⟨t,tin⟩
    have value : mark pos=t := congrArg Subtype.val (iso.apply_symm_apply ⟨t,tin⟩)
    by_cases less : pos.val < i.val
    · rcases i with ⟨iv,ir⟩
      cases iv with
      | zero => exact (Nat.not_lt_zero _ less).elim
      | succ j =>
        have jd : j < d := by omega
        have le : pos≤(⟨j,jd⟩ : Fin d) := by change pos.val ≤ j; exact Nat.le_of_lt_succ less
        have bound := mark.monotone le
        change f (j+1) ≤ t at lt
        rw [show f (j+1)=mark ⟨j,jd⟩+1 by simp [f,jd]] at lt
        omega
    · have iRange : i.val < d := by have := pos.isLt; omega
      have le : (⟨i.val,iRange⟩ : Fin d) ≤ pos := by change i.val ≤ pos.val; omega
      have mono := mark.monotone le
      rw [show hi i=mark ⟨i.val,iRange⟩ by simp [hi,iRange]] at tr
      omega
  have dEqual : d=u := marks
  have fStrict (i j : ℕ) (ij : i < j) (endj : j ≤ d+1) : f i < f j := by
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [f]
        split <;> omega
      | succ i =>
        have id : i < d := by omega
        simp only [f,dif_pos id]
        split <;> rename_i h
        · have order := mark.strictMono (show (⟨i,id⟩ : Fin d)<⟨j,h⟩ by change i < j; omega)
          omega
        · have limit := (real ⟨i,id⟩).1
          omega
  let first : Fin d := ⟨0,by omega⟩
  let root := p.getVert (mark first)
  have insideRoot : root∈p.support := p.getVert_mem_support _
  have safe (i : Fin (d+1)) : root∉pathSegment p (f i.val) (hi i) := by
    intro hit
    obtain ⟨j,lo,up,value⟩ := (segment_member p (endBound i) root).mp hit
    exact silent i j lo up (value ▸ (real first).2.symm)
  have full (i : Fin (d+1)) : m ≤ hi i-f i.val := by
    obtain ⟨lc,rc⟩ := coordinate_neighbors p z _ _ (loBound i) (endBound i) (before i) (after i)
    obtain ⟨c,v,r,hr,_,sz,_,_⟩ := full_exterior_splice p hp root insideRoot E m size outside
      a b ne routes uniform _ _ _ (by rw [pathSegment,←List.take_add,Nat.add_sub_of_le (loBound i),List.take_append_drop]) (safe i) lc rc
    have atMost := longest r hr
    have rp := r.length_support
    have pp := p.length_support
    have seg := segment_size p (lo:=f i.val) (endBound i)
    omega
  obtain ⟨i,tight⟩ : ∃ i : Fin (d+1), hi i-f i.val=m := by
    by_contra! fail
    have counts := width_sum f d rfl fStrict
    rw [show f (d+1)=L+1 by simp [f]] at counts
    have upper := sum_le_sum (s:=range (d+1)) (f:=fun _ => m+1)
      (g:=fun i => f (i+1)-f i-1) (fun j hj => by
        let i : Fin (d+1) := ⟨j,mem_range.mp hj⟩
        have bound := full i
        have diff := fail i
        have step := successor i
        change f (j+1)=hi i+1 at step
        change m+1 ≤ f (j+1)-f i.val-1
        omega)
    simp only [sum_const,card_range,Nat.nsmul_eq_mul] at upper
    change L≤(u+1)*m+2*u at room
    rw [dEqual] at counts upper
    nlinarith
  have low := loBound i
  have pos : f i.val < hi i := by omega
  obtain ⟨J,hJ⟩ := gap_from_coordinates p z pos (endBound i)
    (before i) (after i) (oneBound i) (silent i)
  exact ⟨f i.val,hi i,by omega,endBound i,tight ▸ ⟨J,hJ⟩⟩
end Graph189OrdinaryPathGap
end

section
namespace Graph189ExteriorGap
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
theorem double_shift_positions (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (ha : a ∉ p.support) (wide : ∀ i∈contactPositions p a, ∀ j∈contactPositions p a, i < j → i+3 ≤ j) :
    let A := contactPositions p a
    let W := A.image (fun i => i+1) ∪ A.image (fun i => i-1)
    W.card = 2*A.card ∧ ∀ i ∈ W, i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
  classical
  let A := contactPositions p a
  have internal (i : ℕ) (hi : i ∈ A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    exact omitted_contact_internal p hp longest ha ⟨i,ri⟩ (by simpa [get_at] using ci)
  have spaced (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact omitted_contact_spacing p hp longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  let B := A.image (fun i => i-1)
  let F := A.image (fun i => i+1)
  let W := F ∪ B
  have different (i : ℕ) : a ≠ p.getVert i := fun eq => ha (eq ▸ p.getVert_mem_support i)
  have ls := p.length_support
  have via (i j : ℕ) (hi : i < p.support.length) (hj : j ∈ A) (no : i ∉ A)
      (edge : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i) = 2 := by
    have c := ((mem_contactPositions p a j).mp hj).2
    exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hi,h.symm⟩)) c.symm edge
  have valid (i : ℕ) (hi : i ∈ W) : i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
    rcases mem_union.mp hi with h|h
    · obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      have ht := (internal m hm).2
      refine ⟨ht,via _ m ht hm (fun mem => ?_) ((p.adj_getVert_succ (i:=m) (by omega)).symm)⟩
      have := spaced m (m+1) hm mem (by omega)
      omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨positive,back⟩ := internal j hj
      have lim : j-1 < p.support.length := by omega
      refine ⟨lim,via _ j lim hj (fun mem => ?_) ?_⟩
      · have := spaced (j-1) j mem hj (by omega)
        omega
      · have edge := p.adj_getVert_succ (i:=j-1) (by omega)
        rwa [show j-1+1=j by omega] at edge
  have disjoint : Disjoint F B := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,hi,ei⟩ := mem_image.mp hv
    obtain ⟨j,hj,ej⟩ := mem_image.mp hw
    have := (internal j hj).1
    change i+1=v at ei
    change j-1=v at ej
    have := wide i hi j hj (by omega)
    omega
  have predinj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj eq
    have := (internal i hi).1
    have := (internal j hj).1
    change i-1=j-1 at eq
    omega
  refine ⟨?_,valid⟩
  change (F ∪ B).card = 2*A.card
  rw [card_union_of_disjoint disjoint,
    show B = A.image (fun i => i-1) from rfl,card_image_of_injOn predinj,
    show F = A.image (fun i => i+1) from rfl,card_image_of_injective _ (show Function.Injective (fun i : ℕ => i+1) by
      intro i j eq; change i+1=j+1 at eq; omega)]
  omega
end Graph189ExteriorGap
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189RootedSplice
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189OrdinaryPathGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem tight_gap_debit (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (off : a∉p.support) {m u lo hi : ℕ}
    (large : 3 ≤ m) (width : lo+m=hi) (bound : hi ≤ p.support.length)
    (marks : (contactPositions p a).card=u)
    (wide : ∀ i∈contactPositions p a, ∀ j∈contactPositions p a, i < j → i+3 ≤ j)
    (gap : TightGap p a m) (coords : gap.block=pathSegment p lo hi)
    (hits : ∀ v∈gap.block, G.secondSmallestDegree ≤ G.degree v → G.dist a v=2)
    (budget : (univ.filter (fun v => G.dist a v=2)).card ≤ G.secondSmallestDegree) :
    2*u+m ≤ G.secondSmallestDegree+3 := by
  classical
  let A := contactPositions p a
  let W := A.image (fun i => i+1) ∪ A.image (fun i => i-1)
  obtain ⟨sz,valid⟩ := double_shift_positions p hp longest off wide
  change W.card=2*A.card at sz
  have wc : W.card=2*u := sz.trans (congrArg (2*·) marks)
  let I := Ico (lo+1) (hi-1)
  let H := I.filter fun i => G.secondSmallestDegree ≤ G.degree (p.getVert i)
  let L := I.filter fun i => ¬G.secondSmallestDegree ≤ G.degree (p.getVert i)
  have inside {i} (h : i∈I) : lo < i ∧ i+1 < hi := by
    obtain ⟨lower,upper⟩ := mem_Ico.mp h
    omega
  have member {i} (lower : lo ≤ i) (upper : i < hi) : p.getVert i∈gap.block := by
    rw [coords]
    exact (segment_member p bound _).mpr ⟨i,lower,upper,rfl⟩
  have ls := p.length_support
  have low : L.card≤1 := card_le_one_iff.mpr (by
    intro i j ai aj
    obtain ⟨ri,ni⟩ := mem_filter.mp ai
    obtain ⟨rj,nj⟩ := mem_filter.mp aj
    by_contra diff
    have ir := (inside ri).2
    have jr := (inside rj).2
    have ne : p.getVert i≠p.getVert j := fun eq => diff (hp.getVert_injOn
      (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) eq)
    exact (degree_pair (G:=G) _ _ ne).elim ni nj)
  have census : H.card+L.card=I.card := card_filter_add_card_filter_not (fun i => G.secondSmallestDegree ≤ G.degree (p.getVert i))
  have ic : I.card=hi-1-(lo+1) := Nat.card_Ico _ _
  have separate : Disjoint W H := by
    apply Finset.disjoint_left.mpr
    intro i wi ih
    obtain ⟨lt,gt⟩ := inside (mem_filter.mp ih).1
    rcases mem_union.mp wi with plus | minus
    · obtain ⟨j,hj,id⟩ := mem_image.mp plus
      change j+1=i at id
      exact gap.unmarked _ (member (by omega : lo ≤ j) (by omega : j < hi))
        ((mem_contactPositions p a _).mp hj).2.symm
    · obtain ⟨j,hj,id⟩ := mem_image.mp minus
      change j-1=i at id
      exact gap.unmarked _ (member (by omega : lo ≤ j) (by omega : j < hi))
        ((mem_contactPositions p a _).mp hj).2.symm
  have validBoth (i) (h : i∈W∪H) : i < p.support.length ∧ G.dist a (p.getVert i)=2 := by
    rcases mem_union.mp h with w | high
    · exact valid i w
    · obtain ⟨ii,degree⟩ := mem_filter.mp high
      obtain ⟨lt,gt⟩ := inside ii
      exact ⟨by omega,hits _ (member (by omega : lo ≤ i) (by omega : i < hi)) degree⟩
  have inclusion : (W∪H).image p.getVert ⊆ univ.filter (fun v => G.dist a v=2) := by
    intro v hv
    obtain ⟨i,h,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,(validBoth i h).2⟩
  have total := (card_le_card inclusion).trans budget
  have inj : Set.InjOn p.getVert ((W∪H : Finset ℕ) : Set ℕ) := by
    intro i h j t eq
    have first := (validBoth i h).1
    have second := (validBoth j t).1
    exact hp.getVert_injOn (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) eq
  rw [card_image_of_injOn inj,card_union_of_disjoint separate,wc] at total
  omega
end Graph189OrdinaryPathGap
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189RootedSplice
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189OrdinaryPathGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem transfer_to_high (hc : G.Connected)
    (cap : EvenBound G) (k5 : 5 ≤ G.secondSmallestDegree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (longest : Longest p) (clique : CliqueExterior p)
    (a : V) (ha : a∉p.support) (b : V) (hb : b∉p.support) (bh : G.secondSmallestDegree ≤ G.degree b)
    (w : V) (hw : w∈p.support) (wa : G.Adj w a) : G.Adj w b := by
  classical
  let E := univ \ p.support.toFinset
  have member (v : V) (hv : v ∉ p.support) : v ∈ E :=
    mem_sdiff.mpr ⟨mem_univ _,fun h => hv (List.mem_toFinset.mp h)⟩
  let first : E := ⟨a,member a ha⟩
  let second : E := ⟨b,member b hb⟩
  obtain ⟨A,_,cover,rows⟩ := ordinary_census hc cap k5 p hp longest clique
  obtain ⟨i,valid,why⟩ := List.mem_iff_getElem.mp hw
  have atPos := (get_at p valid).symm.trans why
  have hit : i ∈ contactPositions p first.val :=
    (mem_contactPositions p _ i).mpr ⟨valid,by simpa [first,atPos] using wa⟩
  have secondHit : i∈contactPositions p second.val := (rows second bh).symm ▸ cover first hit
  have real := (mem_contactPositions p _ i).mp secondHit
  simpa [second,atPos] using real.2
theorem traceable_of_near_unrestricted (hc : G.Connected)
    (cap : EvenBound G)
    (k6 : 6 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (near : Near p) :
    Traceable G := by
  classical
  have k5 : 5 ≤ G.secondSmallestDegree := by omega
  by_contra fail
  obtain ⟨a,b,P,hP,longest⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) x
  have longestP : Longest P := fun r hr => longest r hr
  have lengthBound := longest p hp
  have pLen := p.length_support
  have PLen := P.length_support
  have nearP : Near P := by
    change Fintype.card V ≤ p.support.length + (G.secondSmallestDegree + 1) / 2 + 1 at near
    change Fintype.card V ≤ P.support.length + (G.secondSmallestDegree + 1) / 2 + 1
    omega
  have clique {u v : V} (r : G.Walk u v) (hr : r.IsPath) (maximal : Longest r)
      (near : Near r) : CliqueExterior r :=
    near_exterior_clique cap k5 minimum r hr maximal near
      (high_omitted_of_nontraceable hc cap k5 minimum fail r hr maximal)
  have cliqueP := clique P hP longestP nearP
  let E := univ \ P.support.toFinset
  let k := G.secondSmallestDegree
  let u := k/2
  have hk : 6 ≤ k := k6
  have size : E.card=(k+1)/2+1 := cliqueP.1
  have outside (v : V) (hv : v∈E) : v∉P.support := fun h =>
    (mem_sdiff.mp hv).2 (List.mem_toFinset.mpr h)
  let H : Finset E := univ.filter fun z => k ≤ G.degree z.val
  let L : Finset E := univ.filter fun z => ¬k ≤ G.degree z.val
  have low : L.card≤1 := card_le_one_iff.mpr (by
    intro v w hv hw
    by_contra diff
    have ne : v.val≠w.val := fun eq => diff (Subtype.ext eq)
    exact (degree_pair (G:=G) _ _ ne).elim (mem_filter.mp hv).2 (mem_filter.mp hw).2)
  have total : H.card+L.card=E.card := by
    have e := card_filter_add_card_filter_not (s:=(univ : Finset E)) (p:=fun v => k ≤ G.degree v.val)
    rwa [card_univ,Fintype.card_coe] at e
  obtain ⟨first,fH,last,lH,ne⟩ := one_lt_card.mp (show 1 < H.card by omega)
  have fh := (mem_filter.mp fH).2
  have lh := (mem_filter.mp lH).2
  have uniform (v : V) (hv : v∈P.support) (adj : G.Adj v first.val) : G.Adj v last.val :=
    transfer_to_high hc cap k5 P hP longestP cliqueP first.val (outside _ first.property)
      last.val (outside _ last.property) lh v hv adj
  have full : G.induce (E : Set V) = ⊤ := by
    ext a b
    change G.Adj a.val b.val ↔ a ≠ b
    constructor
    · exact fun edge same => edge.ne (congrArg Subtype.val same)
    · exact fun different => cliqueP.2 a.val a.property b.val b.property
        (fun same => different (Subtype.ext same))
  have routes (a b : E) (ne : a ≠ b) :
      ∃ q : (G.induce (E : Set V)).Walk a b, q.IsHamiltonian := by
    rw [full]
    exact Graph189TerminalLeafClosure.complete_prescribed a b ne
  obtain ⟨A,cardA,_,rows⟩ := ordinary_census hc cap k5 P hP longestP cliqueP
  have marks := (congrArg Finset.card (rows first fh)).trans cardA
  obtain ⟨lo,hi,width,bound,g,coords⟩ := find_tight_interval P hP longestP E E.card u rfl
    (by dsimp [u]; omega) (by omega) outside first last ne routes uniform marks
    (ordinary_path_room hc cap P hP cliqueP)
  obtain ⟨root,rootBoundary,fromFirst,i,iGap,edge⟩ := g.boundary
  have rootOn : root ∈ P.support := by
    rw [g.split]
    simp only [List.mem_append] at rootBoundary ⊢
    tauto
  have nd := hP.support_nodup
  rw [g.split] at nd
  have rootOutside : root ∉ g.block := by
    intro h
    rcases List.mem_append.mp rootBoundary with l | r
    · exact List.disjoint_left.mp nd.of_append_left.disjoint l h
    · exact List.disjoint_left.mp nd.disjoint (List.mem_append_right _ h) r
  obtain ⟨c,d,Q,hQ,_,lengthQ,omits,stays⟩ := full_exterior_splice P hP root rootOn
    E E.card rfl outside first last ne
    routes uniform g.left g.block g.right g.split rootOutside g.before g.after
  have same : Q.length = P.length := by
    have QLen := Q.length_support
    have size := g.size
    omega
  have longestQ : Longest Q := by
    intro c d r hr
    rw [same]
    exact longestP r hr
  have nearQ : Near Q := by
    have equal : Q.support.length = P.support.length := by
      have QLen := Q.length_support
      omega
    change Fintype.card V ≤ Q.support.length + (G.secondSmallestDegree + 1) / 2 + 1
    rw [equal]
    exact nearP
  have hits (w : V) (hw : w∈g.block) (high : k ≤ G.degree w) : G.dist first.val w=2 := by
    have on : w∈P.support := by simp [g.split,hw]
    have diff : first.val≠w := fun e => outside _ first.property (by simpa [e] using on)
    have cw := transfer_to_high hc cap k5 Q hQ longestQ (clique Q hQ longestQ nearQ)
      i (omits _ iGap) w (omits _ hw) high root (stays _ rootBoundary) edge
    exact two_step_metric diff (g.unmarked _ hw) fromFirst cw.symm
  have wide (i) (ii : i∈contactPositions P first.val) (j) (jj : j∈contactPositions P first.val)
      (lt : i < j) : i+3 ≤ j := by
    obtain ⟨ir,ic⟩ := (mem_contactPositions P _ _).mp ii
    obtain ⟨jr,jc⟩ := (mem_contactPositions P _ _).mp jj
    have right := uniform (P.getVert j) (P.getVert_mem_support j) jc
    have edge := cliqueP.2 _ first.property _ last.property (fun eq => ne (Subtype.ext eq))
    exact adjacent_omitted_contact_spacing P hP longestP (outside _ first.property)
      (outside _ last.property) edge ⟨i,ir⟩ ⟨j,jr⟩ lt
      (by simpa [get_at] using ic) (by simpa [get_at] using right)
  have quota := second_layer_budget cap first.val
  have debit := tight_gap_debit P hP longestP (outside _ first.property) (by omega : 3 ≤ E.card)
    width bound marks wide g coords hits quota
  change 2*(k/2)+E.card ≤ k+3 at debit
  omega
end Graph189OrdinaryPathGap
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure Chosen {a b : V} (p : G.Walk a b) (C : Finset V) (k : ℕ) : Prop where
  path : p.IsPath
  longest : ∀{u v},∀q : G.Walk u v,q.IsPath → q.length ≤ p.length
  connected : (G.induce (C:Set V)).Preconnected
  outside : ∀v∈C,v∉p.support
  closed : ∀x∈C,∀y,G.Adj x y → y∉p.support → y∈C
  high : ∃x∈C,k ≤ G.degree x
  midpoint : ∀x∈C,(G.induce (C.erase x:Set V)).Preconnected →
    ∀t,t∈contactPositions p x → t+2∈contactPositions p x → G.degree (p.getVert (t+1)) < k
theorem choose (hc : G.Connected)
    (cap : MaxEvenBound G)
    (large : 6 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (bad : ¬∃a b,∃p : G.Walk a b,p.IsHamiltonian) :
    ∃a b,∃p : G.Walk a b,∃C,Chosen p C G.secondSmallestDegree := by
  classical
  let k := G.secondSmallestDegree
  have point (v : V) : G.distEven v≤1+k := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have quota (v : V) := Graph189OrdinaryPathGap.second_layer_budget point v
  have unique (x y : V) (hx : G.degree x < k) (hy : G.degree y < k) : x=y := by
    by_contra diff
    exact (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) x y diff).elim
      (Nat.not_le_of_gt hx) (Nat.not_le_of_gt hy)
  obtain ⟨a,b,p,F,path,long,Fdata,best⟩ := exists_optimal G
  let Cands := univ.filter (fun i => ∃v∈F i,k ≤ G.degree v)
  have candidates : Cands.Nonempty := by
    by_contra empty
    have small : p.support.toFinsetᶜ.card≤1 := by
      apply card_le_one.mpr
      intro x hx y hy
      have low (v : V) (hv : v∈p.support.toFinsetᶜ) : G.degree v < k := by
        by_contra! high
        obtain ⟨i,hi⟩ := (Fdata.cover v).mp hv
        exact empty ⟨i,mem_filter.mpr ⟨mem_univ _,v,hi,high⟩⟩
      exact unique _ _ (low _ hx) (low _ hy)
    have size := card_compl_add_card p.support.toFinset
    rw [List.toFinset_card_of_nodup path.support_nodup] at size
    exact bad (Graph189OrdinaryPathGap.traceable_of_near_unrestricted hc point large minimum p path
      (by unfold Graph189OrdinaryPathGap.Near; omega))
  obtain ⟨i,hi,minimal⟩ := Cands.exists_min_image (fun j => (F j).card) candidates
  have least (j : V) (hj : ∃v∈F j,k ≤ G.degree v) : (F i).card≤(F j).card :=
    minimal j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  refine ⟨a,b,p,F i,path,long,Fdata.connected i,?_,?_,(mem_filter.mp hi).2,?_⟩
  · intro v vi on
    exact mem_compl.mp ((Fdata.cover v).mpr ⟨i,vi⟩) (List.mem_toFinset.mpr on)
  · intro x xi y edge off
    obtain ⟨j,yj⟩ := (Fdata.cover y).mp (mem_compl.mpr (fun on => off (List.mem_toFinset.mp on)))
    have eq := same_part Fdata (fun K data => best p path rfl K data) xi yj edge
    exact eq.symm ▸ yj
  intro x xi noncut t left right
  obtain ⟨valid,adj⟩ := (mem_contactPositions p x _).mp right
  exact midpoint_low p path long Fdata best xi noncut least valid
    ((mem_contactPositions p x t).mp left).2 adj quota
    (fun v => minimum.trans (G.minDegree_le_degree v)) unique
end Graph189OptimalExterior
end

section
open SimpleGraph Finset Graph189TwoExteriorLinks Graph189ExteriorGap Graph189OptimalExterior
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem cycle_span {a b r : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (conn : 3 ≤ G.vertexConnectivity) (Z : G.Walk r r) (cycle : Z.IsCycle) (inC : ∀v∈Z.support,v∈C) :
    C.card+2*Z.length+2*((Z.length+1)/2)+5 ≤ Fintype.card V := by
  classical
  let W := Z.support.toFinset
  have outside (v : V) (hw : v∈W) := h.outside _ (inC _ (List.mem_toFinset.mp hw))
  obtain ⟨width,start,join⟩ := cycle_routes Z cycle
  obtain ⟨_,s,hs,sl,_⟩ := start r (List.mem_toFinset.mpr Z.start_mem_support)
  have enough := h.longest s hs
  have ps := p.length_support
  have ss := s.length_support
  have three := cycle.three_le_length
  obtain ⟨A,inj,apart⟩ := arms p h.path W outside 3 conn (by change 3 ≤ Z.support.toFinset.card; omega) (by omega)
  let M := univ.image (fun i : Fin 3 => (A i).mark)
  have number : M.card=3 := by simp [M,card_image_of_injective _ inj]
  let iso := M.orderIsoOfFin number
  let mark := M.orderEmbOfFin number
  have has (j : Fin 3) : ∃i : Fin 3,(A i).mark=mark j := by
    obtain ⟨i,_,e⟩ := mem_image.mp (iso j).property
    exact ⟨i,e⟩
  let idx (i : Fin 3) := (has i).choose
  have eq (i : Fin 3) : (A (idx i)).mark=mark i := (has i).choose_spec
  have lt (i j : Fin 3) (ij : i < j) : (A (idx i)).mark<(A (idx j)).mark := by
    rw [eq,eq]; exact mark.strictMono ij
  have sep (i j : Fin 3) (ij : i < j) : idx i≠idx j := fun e =>
    (lt i j ij).ne (congrArg (fun m => (A m).mark) e)
  obtain ⟨l,g,_⟩ := ordered_positions h.path h.longest outside _ _
    (lt 0 1 (by decide)) (apart _ _ (sep 0 1 (by decide))) start join
  obtain ⟨_,g',suf⟩ := ordered_positions h.path h.longest outside _ _
    (lt 1 2 (by decide)) (apart _ _ (sep 1 2 (by decide))) start join
  have total := card_outside_add_path p h.path C h.outside
  omega
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
structure Limb (G : SimpleGraph V) (C D : Finset V) (w : V) : Prop where
  nonempty : D.Nonempty
  sub : D⊆C
  gate : w∈C
  fresh : w∉D
  remainder : ∃y∈C,y∉D ∧ y≠w
  exits : ∀x∈D,∀y∈C,G.Adj x y → y∈D ∨ y=w
theorem split_away (U : Finset V) (disc : ¬(G.induce (U:Set V)).Preconnected) (z : V) :
    ∃D : Finset V,D⊆U ∧ D.Nonempty ∧ z∉D ∧ (U \ D).Nonempty ∧
      ∀a∈D,∀b∈U,G.Adj a b → b∈D := by
  classical
  let H := G.induce (U:Set V)
  obtain ⟨a,b,noreach⟩ : ∃a b : U,¬H.Reachable a b := by
    by_contra! all
    exact disc all
  let root : U := if h : z∈U then ⟨z,h⟩ else a
  let D := U.filter (fun v => ∀ hv : v∈U,¬H.Reachable root ⟨v,hv⟩)
  have rootOutside : root.val∉D := fun h => (mem_filter.mp h).2 root.property (Reachable.refl _)
  have non : D.Nonempty := by
    by_contra empty
    have all (v : U) : H.Reachable root v := by
      by_contra no
      exact empty ⟨v,mem_filter.mpr ⟨v.property,fun _ => no⟩⟩
    exact noreach ((all a).symm.trans (all b))
  refine ⟨D,filter_subset _ _,non,?_,⟨root.val,mem_sdiff.mpr ⟨root.property,rootOutside⟩⟩,?_⟩
  · intro zd
    have zU := (mem_filter.mp zd).1
    have eq : root.val=z := by simp [root,zU]
    exact rootOutside (eq ▸ zd)
  intro v vd w wu edge
  refine mem_filter.mpr ⟨wu,?_⟩
  intro _ reach
  have fromW : H.Adj ⟨w,wu⟩ ⟨v,(mem_filter.mp vd).1⟩ := edge.symm
  exact (mem_filter.mp vd).2 _ (reach.trans fromW.reachable)
theorem crossing {C T : Finset V} (conn : (G.induce (C:Set V)).Preconnected)
    (sub : T⊆C) (non : T.Nonempty) {v : V} (vc : v∈C) (off : v∉T) :
    ∃x∈T,∃y∈C,y∉T ∧ G.Adj x y := by
  obtain ⟨x,hx⟩ := non
  obtain ⟨p⟩ := conn ⟨x,sub hx⟩ ⟨v,vc⟩
  obtain ⟨i,j,it,jt,edge,_⟩ := Graph189CutSides.walk_exits (fun a : C => a.val∈T) p hx off
  exact ⟨i,it,j,j.property,jt,edge⟩
theorem exists_leaf {C : Finset V} (conn : (G.induce (C:Set V)).Preconnected) (z : V)
    (cut : ∃w∈C,¬(G.induce (C.erase w:Set V)).Preconnected) :
    ∃D : Finset V,∃w,Limb G C D w ∧ z∉D ∧ (G.induce (D:Set V)).Preconnected ∧
      ∀x∈D,(G.induce (C.erase x:Set V)).Preconnected ∧
        (G.induce ((insert w D).erase x:Set V)).Preconnected := by
  classical
  let candidates := univ.filter (fun D : Finset V => z∉D ∧ ∃w,Limb G C D w)
  have start : candidates.Nonempty := by
    obtain ⟨w,wc,disc⟩ := cut
    obtain ⟨T,sub,non,avoid,rest,closed⟩ := split_away _ disc z
    obtain ⟨y,hy⟩ := rest
    refine ⟨T,mem_filter.mpr ⟨mem_univ _,avoid,w,non,fun x hx => (mem_erase.mp (sub hx)).2,wc,
      fun h => (mem_erase.mp (sub h)).1 rfl,?_,?_⟩⟩
    · exact ⟨y,(mem_erase.mp (mem_sdiff.mp hy).1).2,(mem_sdiff.mp hy).2,(mem_erase.mp (mem_sdiff.mp hy).1).1⟩
    intro x xt v vc e
    by_cases eq : v=w
    · exact Or.inr eq
    exact Or.inl (closed x xt v (mem_erase.mpr ⟨eq,vc⟩) e)
  obtain ⟨D,hd,small⟩ := candidates.exists_min_image Finset.card start
  obtain ⟨avoid,w,L⟩ := (mem_filter.mp hd).2
  have minimal {T : Finset V} (sub : T⊆D) (lt : T.card < D.card) {v : V} (t : Limb G C T v) : False :=
    (Nat.not_lt_of_ge (small T (mem_filter.mpr ⟨mem_univ _,fun h => avoid (sub h),v,t⟩))) lt
  obtain ⟨u,uc,uD,uw⟩ := L.remainder
  have smaller {x : V} (xd : x∈D) {T : Finset V} (sub : T⊆D) (non : T.Nonempty) (absent : x∉T)
      (exit : ∀a∈T,∀b∈C,G.Adj a b → b∈T ∨ b=x) : False := by
    have strict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => absent (eq ▸ xd)⟩)
    exact minimal sub strict ⟨non,sub.trans L.sub,L.sub xd,absent,
      ⟨u,uc,fun h => uD (sub h),fun eq => uD (eq ▸ xd)⟩,exit⟩
  refine ⟨D,w,L,avoid,?_,?_⟩
  · by_contra disc
    obtain ⟨T,sub,non,_,rem,closed⟩ := split_away D disc w
    obtain ⟨r,hr⟩ := rem
    have strict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq =>
      (mem_sdiff.mp hr).2 (eq ▸ (mem_sdiff.mp hr).1)⟩)
    apply minimal sub strict (v:=w)
    refine ⟨non,sub.trans L.sub,L.gate,fun h => L.fresh (sub h),⟨u,uc,fun h => uD (sub h),uw⟩,?_⟩
    intro a at_ b bc e
    exact (L.exits a (sub at_) b bc e).imp (fun bd => closed a at_ b bd e) id
  intro x xd
  constructor
  · by_contra disc
    obtain ⟨T,sub,non,wo,_,closed⟩ := split_away _ disc w
    have miss : x∉T := fun h => (mem_erase.mp (sub h)).1 rfl
    obtain ⟨v,vt,y,yc,yt,edge⟩ := crossing conn (fun _ h => (mem_erase.mp (sub h)).2) non (L.sub xd) miss
    have yx : y=x := by by_contra eq; exact yt (closed _ vt _ (mem_erase.mpr ⟨eq,yc⟩) edge)
    have vd : v∈D := (L.exits x xd v (mem_erase.mp (sub vt)).2 (yx ▸ edge.symm)).resolve_right (fun eq => wo (eq ▸ vt))
    apply smaller xd (T:=T∩D) inter_subset_right ⟨v,mem_inter.mpr ⟨vt,vd⟩⟩ (fun h => miss (mem_inter.mp h).1)
    intro a ha b bc e
    by_cases eq : b=x
    · exact Or.inr eq
    have bt := closed _ (mem_inter.mp ha).1 _ (mem_erase.mpr ⟨eq,bc⟩) e
    exact Or.inl (mem_inter.mpr ⟨bt,(L.exits _ (mem_inter.mp ha).2 _ bc e).resolve_right (fun eq => wo (eq ▸ bt))⟩)
  by_contra disc
  obtain ⟨T,sub,non,wo,_,closed⟩ := split_away _ disc w
  have subD : T⊆D := fun y yt => (mem_insert.mp (mem_erase.mp (sub yt)).2).resolve_left (fun eq => wo (eq ▸ yt))
  apply smaller xd subD non (fun h => (mem_erase.mp (sub h)).1 rfl)
  intro a at_ b bc e
  by_cases eq : b=x
  · exact Or.inr eq
  have bi : b∈insert w D := (mem_insert.mpr (L.exits a (subD at_) b bc e).symm)
  exact Or.inl (closed a at_ b (mem_erase.mpr ⟨eq,bi⟩) e)
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem degree_split {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    {x : V} (xc : x∈C) : (contactPositions p x).card+(G.neighborFinset x∩C).card=G.degree x := by
  classical
  have eq : G.neighborFinset x \ p.support.toFinset=G.neighborFinset x∩C := by
    ext v
    constructor
    · intro hv
      obtain ⟨adj,off⟩ := mem_sdiff.mp hv
      exact mem_inter.mpr ⟨adj,h.closed _ xc _ ((G.mem_neighborFinset _ _).mp adj)
        (fun on => off (List.mem_toFinset.mpr on))⟩
    intro hv
    obtain ⟨adj,vc⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨adj,fun on => h.outside _ vc (List.mem_toFinset.mp on)⟩
  rw [contact_card_neighbors p h.path,←eq]
  exact card_inter_add_card_sdiff _ _
theorem local_bounds {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    {x : V} (xc : x∈C) (high : k ≤ G.degree x)
    (noncut : (G.induce (C.erase x:Set V)).Preconnected)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (quota : (univ.filter (fun v => G.dist x v=2)).card ≤ k) :
    let N := G.neighborFinset x∩C
    let X := insert x N
    let R := C.filter (fun v => G.dist x v=2)
    let ε := (p.support.toFinset.filter (fun y => G.degree y < k)).card
    R.card+k≤2*N.card+ε ∧
    ∀y∈X,k ≤ G.degree y →
      k≤(G.neighborFinset y∩X).card+N.card ∧
      k≤(contactPositions p y).card+N.card+R.card := by
  classical
  let N := G.neighborFinset x∩C
  let X := insert x N
  let R := C.filter (fun v => G.dist x v=2)
  let Q := p.support.toFinset.filter (fun v => G.dist x v=2)
  let ε := (p.support.toFinset.filter (fun y => G.degree y < k)).card
  have split := degree_split h xc
  change (contactPositions p x).card+N.card=G.degree x at split
  have shell := shell_count p h.path h.longest (h.outside _ xc) C h.outside quota (h.midpoint x xc noncut)
  change R.card+2*(contactPositions p x).card ≤ k+ε at shell
  have nox : x∉N := fun m => G.irrefl ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have size : X.card=N.card+1 := card_insert_of_notMem nox
  have dis : Disjoint R Q := Finset.disjoint_left.mpr (fun _ r q =>
    h.outside _ (mem_filter.mp r).1 (List.mem_toFinset.mp (mem_filter.mp q).1))
  have within : R∪Q⊆univ.filter (fun v => G.dist x v=2) := by
    intro v m
    rcases mem_union.mp m with r|q
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp r).2⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp q).2⟩
  have total := (card_le_card within).trans quota
  rw [card_union_of_disjoint dis] at total
  refine ⟨by change R.card+k≤2*N.card+ε; omega,?_⟩
  intro y yX yh
  change y∈X at yX
  have yc : y∈C := (mem_insert.mp yX).elim (fun eq => eq ▸ xc) (fun n => (mem_inter.mp n).2)
  have degree := degree_split h yc
  let T := G.neighborFinset y∩X
  have Tsub : T⊆X.erase y := by
    intro v hv
    obtain ⟨adj,vX⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp adj).ne.symm,vX⟩
  have tmax := card_le_card Tsub
  have er := card_erase_add_one yX
  have capacity : T.card ≤ N.card := by omega
  by_cases yx : y=x
  · subst y
    have same : T=N := by ext v; simp [T,X,N]
    change k ≤ T.card+N.card ∧ k≤(contactPositions p x).card+N.card+R.card
    have outside := (high_exterior_half p h.path h.longest (h.outside _ xc) quota high minimum uniqueLow).2
    have partition := card_sdiff_add_card_inter (G.neighborFinset x) p.support.toFinset
    rw [←contact_card_neighbors p h.path x] at partition
    change _+(contactPositions p x).card=G.degree x at partition
    rw [same]
    omega
  have yn : y∈N := (mem_insert.mp yX).resolve_left yx
  have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp yn).1
  have cols := cross_positions_le_path_shell p h.path h.longest (h.outside _ xc) (h.outside _ yc) xy
  change (contactPositions p x).card+(contactPositions p y).card ≤ Q.card at cols
  have cover : G.neighborFinset y∩C⊆T∪R := by
    intro z hz
    obtain ⟨adj,zc⟩ := mem_inter.mp hz
    by_cases zX : z∈X
    · exact mem_union_left _ (mem_inter.mpr ⟨adj,zX⟩)
    have neq : x≠z := by intro e; exact zX (e ▸ mem_insert_self _ _)
    have miss : ¬G.Adj x z := fun e => zX (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,zc⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨zc,two_step_metric neq miss xy ((G.mem_neighborFinset _ _).mp adj).symm⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  change k ≤ T.card+N.card ∧ k≤(contactPositions p y).card+N.card+R.card
  omega
end Graph189OptimalExterior
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem high_core {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    {x : V} (xc : x∈C) (high : k ≤ G.degree x)
    (noncut : (G.induce (C.erase x:Set V)).Preconnected)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (quota : (univ.filter (fun v => G.dist x v=2)).card ≤ k)
    (dense : 3*(G.neighborFinset x∩C).card+3≤2*k) :
    let N := G.neighborFinset x∩C
    let X := insert x N
    let H := X.filter (fun y => k ≤ G.degree y)
    let R := C.filter (fun y => G.dist x y=2)
    N.card ≤ H.card ∧ H⊆C ∧ R.card+k+(X \ H).card≤2*N.card+1 ∧
      (∀y∈H,k≤(contactPositions p y).card+N.card+R.card) ∧
      ∀u v : H,u≠v → ∃q : (G.induce (H:Set V)).Walk u v,q.IsHamiltonian := by
  classical
  let N := G.neighborFinset x∩C
  let X := insert x N
  let H := X.filter (fun y => k ≤ G.degree y)
  let R := C.filter (fun y => G.dist x y=2)
  let D := X \ H
  let L := p.support.toFinset.filter (fun y => G.degree y < k)
  have Xsub : X⊆C := insert_subset xc (inter_subset_right)
  have inX : x∉N := fun m => G.irrefl ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have size : X.card=N.card+1 := card_insert_of_notMem inX
  have e := card_sdiff_add_card_eq_card (show H⊆X from filter_subset _ _)
  change D.card+H.card=X.card at e
  have lowD {y : V} (yd : y∈D) : G.degree y < k := by
    by_contra! hy
    exact (mem_sdiff.mp yd).2 (mem_filter.mpr ⟨(mem_sdiff.mp yd).1,hy⟩)
  have lows : (D∪L).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have low {y : V} (hy : y∈D∪L) : G.degree y < k :=
      (mem_union.mp hy).elim lowD (fun m => (mem_filter.mp m).2)
    exact uniqueLow _ _ (low hu) (low hv)
  have apart : Disjoint D L := Finset.disjoint_left.mpr (fun _ yd yp =>
    h.outside _ (Xsub (mem_sdiff.mp yd).1) (List.mem_toFinset.mp (mem_filter.mp yp).1))
  rw [card_union_of_disjoint apart] at lows
  obtain ⟨radius,neighbors⟩ := local_bounds h xc high noncut minimum uniqueLow quota
  change R.card+k≤2*N.card+L.card at radius
  change N.card ≤ H.card ∧ H⊆C ∧ R.card+k+D.card≤2*N.card+1 ∧ _
  refine ⟨by omega,(filter_subset _ _).trans Xsub,by omega,?_,?_⟩
  · intro y hy
    exact (neighbors y (mem_filter.mp hy).1 (mem_filter.mp hy).2).2
  let J := G.induce (H:Set V)
  have density (v : H) : k ≤ J.degree v + N.card + D.card := by
    have localDegree := (neighbors v.val (mem_filter.mp v.property).1 (mem_filter.mp v.property).2).1
    change k≤(G.neighborFinset v.val∩X).card+N.card at localDegree
    have cover : G.neighborFinset v.val∩X⊆(G.neighborFinset v.val∩H)∪D := by
      intro y hy
      by_cases m : y∈H
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hy).1,m⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hy).2,m⟩)
    have bound := (card_le_card cover).trans (card_union_le _ _)
    have graph : J.degree v=(G.neighborFinset v.val∩H).card := by
      rw [show J.degree v=_ from Graph189ExteriorDegreeCycle.degree_induce_filter (H:Set V) v]
      congr 1
    rw [graph]
    omega
  intro u v diff
  apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=J) le_top _
    (Graph189TerminalLeafClosure.complete_prescribed u v diff)
  intro i j _ _
  change Fintype.card H+1 ≤ J.degree i+J.degree j
  rw [Fintype.card_coe]
  change 3*N.card+3≤2*k at dense
  have di := density i
  have dj := density j
  omega
end Graph189OptimalExterior
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem core_ports {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (H : Finset V) (sub : H⊆C) {s extra : ℕ} (pos : 0 < s) (size : s ≤ H.card)
    (rows : ∀v∈H,s≤(contactPositions p v).card)
    (routes : ∀u v : H,u≠v → ∃q : (G.induce (H:Set V)).Walk u v,q.IsHamiltonian)
    (tails : ∀v∈H,∃w,ExteriorRoute p w v (H.card+extra)) :
    C.card+s+(s+1)*H.card+2*extra ≤ Fintype.card V := by
  classical
  obtain ⟨U,inH,num⟩ := Finset.exists_subset_card_eq size
  obtain ⟨f,row⟩ := hall_on_dense_vertices (contactPositions p) s U num (fun v hv => rows v (inH hv))
  let index : U ↪ Fin p.support.length :=
    ⟨fun v => ⟨f v,((mem_contactPositions p v.val _).mp (row v)).1⟩,
      fun u v e => f.injective (congrArg Fin.val e)⟩
  let M := (univ:Finset U).map index
  have order : M.card=s := by simp [M,num]
  let j := s-1
  have count : M.card=j+1 := by dsimp [j]; omega
  let iso := M.orderIsoOfFin count
  let mark := M.orderEmbOfFin count
  have chosen (i : Fin (j+1)) : ∃v : U,index v=mark i := by
    obtain ⟨v,_,e⟩ := mem_map.mp (iso i).property
    exact ⟨v,e⟩
  let port (i : Fin (j+1)) : H := ⟨(chosen i).choose.val,inH (chosen i).choose.property⟩
  have edge (i : Fin (j+1)) : G.Adj p.support[(mark i).val] (port i).val := by
    rw [get_at]
    have m := (mem_contactPositions p _ _).mp (row (chosen i).choose)
    have eq := congrArg Fin.val (chosen i).choose_spec
    change f (chosen i).choose=(mark i).val at eq
    exact eq ▸ m.2
  have inj : Function.Injective port := by
    intro i l e
    have picks : (chosen i).choose=(chosen l).choose := Subtype.ext (congrArg (fun u:H => u.val) e)
    exact mark.injective ((chosen i).choose_spec.symm.trans ((congrArg index picks).trans (chosen l).choose_spec))
  have inner (i : Fin j) : ExteriorRoute p (port i.castSucc).val (port i.succ).val H.card := by
    obtain ⟨q,hq⟩ := routes _ _ (inj.ne (ne_of_lt i.castSucc_lt_succ))
    exact route_of_induced_hamilton p H (fun v hv => h.outside v (sub hv)) hq
  obtain ⟨w,r⟩ := tails (port (Fin.last j)).val (port (Fin.last j)).property
  obtain ⟨q,hq,off,len⟩ := r
  have after : ExteriorRoute p (port (Fin.last j)).val w (H.card+extra) :=
    ⟨q.reverse,hq.reverse,by simpa using off,by simpa using len⟩
  have bound := exterior_order_with_tails p h.path h.longest C h.outside mark (fun i => (port i).val)
    edge inner (tails (port 0).val (port 0).property) ⟨w,after⟩
  rwa [show j+1=s by omega,show j+2=s+1 by omega] at bound
end Graph189OptimalExterior
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem internal_half {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    {x : V} (xc : x∈C) (high : k ≤ G.degree x) (quota : (univ.filter (fun v => G.dist x v=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) :
    G.degree x≤2*(G.neighborFinset x∩C).card := by
  have half := (high_exterior_half p h.path h.longest (h.outside _ xc) quota high minimum uniqueLow).2
  have parts := card_sdiff_add_card_inter (G.neighborFinset x) p.support.toFinset
  rw [←contact_card_neighbors p h.path x] at parts
  change _+(contactPositions p x).card=G.degree x at parts
  have split := degree_split h xc
  omega
theorem noncut_order {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    {x : V} (xc : x∈C) (high : k ≤ G.degree x)
    (noncut : (G.induce (C.erase x:Set V)).Preconnected)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (quota : (univ.filter (fun v => G.dist x v=2)).card ≤ k) (large : 6 ≤ k)
    (dense : 3*(G.neighborFinset x∩C).card+3≤2*k) :
    let q := (G.neighborFinset x∩C).card
    let r := (C.filter (fun y => G.dist x y=2)).card
    let t := min q (k-q-r)
    C.card+t+(t+1)*q ≤ Fintype.card V ∧ 2*k ≤ t+3*q+1 := by
  classical
  let N := G.neighborFinset x∩C
  let X := insert x N
  let H := X.filter (fun y => k ≤ G.degree y)
  let r := (C.filter (fun y => G.dist x y=2)).card
  let q := N.card
  let t := min q (k-q-r)
  obtain ⟨size,sub,radius,rows,routes⟩ := high_core h xc high noncut minimum uniqueLow quota dense
  change q ≤ H.card at size
  change r+k+(X \ H).card≤2*q+1 at radius
  change 3*q+3≤2*k at dense
  have half := high.trans (internal_half h xc high quota minimum uniqueLow)
  change k≤2*q at half
  have pos : 0 < t := by dsimp [t]; omega
  have enough : t ≤ H.card := (min_le_left _ _).trans size
  have width (v : V) (vh : v∈H) : t≤(contactPositions p v).card := by
    have rwv := rows v vh
    change k≤(contactPositions p v).card+q+r at rwv
    dsimp only [t]; omega
  have tails (v : V) (vh : v∈H) : ∃w,ExteriorRoute p w v (H.card+0) := by
    obtain ⟨u,uh,uv⟩ := exists_mem_ne (s:=H) (a:=v) (by omega : 1 < H.card)
    obtain ⟨z,hz⟩ := routes ⟨u,uh⟩ ⟨v,vh⟩ (fun eq => uv (congrArg Subtype.val eq))
    exact ⟨u,route_of_induced_hamilton p H (fun y hy => h.outside _ (sub hy)) hz⟩
  have order := core_ports h H sub pos enough width routes tails
  have comp := Nat.mul_le_mul_left (t+1) size
  change C.card+t+(t+1)*q ≤ Fintype.card V ∧ 2*k ≤ t+3*q+1
  exact ⟨by omega,by dsimp [t]; omega⟩
end Graph189OptimalExterior
end

section
namespace Graph189RootedOneLow
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
theorem degree_if_confined {r a : V} (P : H.Walk r a) (v : V)
    (mem : v ∈ P.support) (all : ∀ z, H.Adj v z → z∈P.support) : H.degree v < P.support.length := by
  classical
  have cover : H.neighborFinset v ⊆ P.support.toFinset.erase v := by
    intro z hz
    have e := (H.mem_neighborFinset _ _).mp hz
    exact mem_erase.mpr ⟨e.ne.symm,List.mem_toFinset.mpr (all z e)⟩
  have small := card_le_card cover
  rw [H.card_neighborFinset_eq_degree] at small
  have erase := card_erase_add_one (List.mem_toFinset.mpr mem)
  have bound := List.toFinset_card_le P.support
  omega
theorem rooted_path (r : V) {d : ℕ} (start : ∃ b,H.Adj r b)
    (pair : ∀ a b : V, a≠b → d ≤ H.degree a ∨ d ≤ H.degree b) :
    ∃ b, ∃ P : H.Walk r b, P.IsPath ∧ d+1 ≤ P.support.length := by
  classical
  obtain ⟨v,P,hp,maximal⟩ := Graph189RootedPath.exists_rooted_longest H r
  have terminal {a : V} (Q : H.Walk r a) (hq : Q.IsPath) (equal : Q.length=P.length) :
      H.degree a < Q.support.length := by
    apply degree_if_confined (P:=Q) a Q.end_mem_support
    intro t edge
    by_contra no
    have ext := maximal (Q.concat edge) (hq.concat no edge)
    rw [Walk.length_concat,equal] at ext
    omega
  obtain ⟨b,e⟩ := start
  have one := maximal e.toWalk e.isPath_toWalk
  have pos : 0 < P.length := by
    have len1 : 1 ≤ P.length := by simpa using one
    omega
  have nn := Walk.not_nil_iff_lt_length.mpr pos
  have edge := P.adj_penultimate nn
  by_cases high : d ≤ H.degree v
  · exact ⟨v,P,hp,by have := terminal P hp rfl; omega⟩
  have predHigh := (pair v P.penultimate edge.ne.symm).resolve_left high
  by_cases all : ∀ b, H.Adj P.penultimate b → b∈P.support
  · have inside : P.penultimate∈P.support := by
      have h := P.dropLast.end_mem_support
      rw [P.support_dropLast nn] at h
      exact List.mem_of_mem_dropLast h
    have small := degree_if_confined P P.penultimate inside all
    exact ⟨v,P,hp,by omega⟩
  obtain ⟨b,adj⟩ := not_forall.mp all
  have hit : H.Adj P.penultimate b := Classical.byContradiction (fun miss => adj (fun h => (miss h).elim))
  have outside : b∉P.support := fun h => adj (fun _ => h)
  have less : b ≠ v := fun eq => outside (eq.symm ▸ P.end_mem_support)
  have hb := (pair v b less.symm).resolve_left high
  let Q := P.dropLast.concat hit
  have safe : b∉P.dropLast.support := by
    rw [P.support_dropLast nn]
    exact fun h => outside (List.mem_of_mem_dropLast h)
  have hq : Q.IsPath := hp.dropLast.concat safe hit
  have equal : Q.length=P.length := by
    simpa [Q] using P.length_dropLast_add_one nn
  have bound := terminal Q hq equal
  exact ⟨b,Q,hq,by omega⟩
end Graph189RootedOneLow
end

section
open SimpleGraph Finset Graph189ExteriorGap Graph189OptimalExterior
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem two_internal {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    {x : V} (xc : x∈C) (four : 4 ≤ k) (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) :
    2≤(G.neighborFinset x∩C).card := by
  by_cases high : k ≤ G.degree x
  · have half := internal_half h xc high (quota _) minimum uniqueLow
    omega
  obtain ⟨v,vc,vh⟩ := h.high
  have vx : v≠x := fun eq => high (eq ▸ vh)
  obtain ⟨y,ys,z,zc,zs,edge⟩ := crossing h.connected (singleton_subset_iff.mpr xc)
    (singleton_nonempty x) vc (by simpa using vx)
  have sy : y=x := mem_singleton.mp ys
  subst y
  have zh : k ≤ G.degree z := by
    by_contra! low
    exact zs (mem_singleton.mpr (uniqueLow _ _ low (by omega)))
  have sum := adjacent_ambient_degree_sum p h.path h.longest (h.outside _ xc) (h.outside _ zc) edge (quota _)
  have split := degree_split h xc
  have parts := card_sdiff_add_card_inter (G.neighborFinset x) p.support.toFinset
  rw [←contact_card_neighbors p h.path x] at parts
  change _+(contactPositions p x).card=G.degree x at parts
  have min := minimum x
  omega
theorem remainder_route {a b : V} {p : G.Walk a b} {C D : Finset V} {w : V} {k : ℕ}
    (h : Chosen p C k) (L : Limb G C D w) (four : 4 ≤ k)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) :
    let R := C \ insert w D
    (k+1)/2 ≤ R.card ∧
    ∃r∈R,G.Adj w r ∧ ∃y,∃q : G.Walk r y,q.IsPath ∧ (k+1)/2 ≤ q.support.length ∧ ∀v∈q.support,v∈R := by
  classical
  let R := C \ insert w D
  let J := G.induce (R:Set V)
  have sub : R⊆C := sdiff_subset
  have notW : w∉R := fun hw => (mem_sdiff.mp hw).2 (mem_insert_self _ _)
  obtain ⟨u,uc,uD,uw⟩ := L.remainder
  have non : R.Nonempty := ⟨u,mem_sdiff.mpr ⟨uc,fun m => (mem_insert.mp m).elim uw uD⟩⟩
  have boundary {v y : V} (vr : v∈R) (yc : y∈C) (edge : G.Adj v y) : y∈R ∨ y=w := by
    by_cases eq : y=w
    · exact Or.inr eq
    refine Or.inl (mem_sdiff.mpr ⟨yc,fun m => ?_⟩)
    have yd := (mem_insert.mp m).resolve_left eq
    exact (mem_sdiff.mp vr).2 (mem_insert.mpr (L.exits _ yd _ (sub vr) edge.symm).symm)
  have loss (v : R) : (G.neighborFinset v.val∩C).card ≤ J.degree v+1 := by
    have cover : G.neighborFinset v.val∩C⊆insert w (G.neighborFinset v.val∩R) := by
      intro y hy
      obtain ⟨adj,yc⟩ := mem_inter.mp hy
      exact mem_insert.mpr ((boundary v.property yc ((G.mem_neighborFinset _ _).mp adj)).elim
        (fun yr => Or.inr (mem_inter.mpr ⟨adj,yr⟩)) Or.inl)
    have graph : J.degree v=(G.neighborFinset v.val∩R).card := by
      rw [show J.degree v=_ from Graph189ExteriorDegreeCycle.degree_induce_filter (R:Set V) v]
      congr 1
    rw [graph]
    exact (card_le_card cover).trans (card_insert_le _ _)
  obtain ⟨r,rr,y,yc,yo,e⟩ := crossing h.connected sub non L.gate notW
  have yw := (boundary rr yc e).resolve_left yo
  have minr := two_internal h (sub rr) four quota minimum uniqueLow
  have deg := loss ⟨r,rr⟩
  change (G.neighborFinset r∩C).card ≤ J.degree ⟨r,rr⟩+1 at deg
  have neigh : ∃v : R,J.Adj ⟨r,rr⟩ v := by
    have pos : 0 < J.degree ⟨r,rr⟩ := by omega
    obtain ⟨v,hv⟩ := card_pos.mp pos
    exact ⟨v,(J.mem_neighborFinset _ _).mp hv⟩
  have pair {i : R} (high : k ≤ G.degree i.val) : (k+1)/2-1 ≤ J.degree i := by
    have half := internal_half h (sub i.property) high (quota _) minimum uniqueLow
    have step := loss i
    omega
  obtain ⟨v,q,hq,len⟩ := Graph189RootedOneLow.rooted_path (H:=J) ⟨r,rr⟩ neigh (d:=(k+1)/2-1) (by
    intro i j ne
    by_cases hi : k ≤ G.degree i.val
    · exact Or.inl (pair hi)
    apply Or.inr (pair ?_)
    by_contra! low
    exact ne (Subtype.ext (uniqueLow _ _ (by omega) low)))
  let emb := (Embedding.induce (G:=G) (R:Set V)).toHom
  let s : G.Walk r v.val := q.map emb
  have path : s.IsPath := hq.map Subtype.val_injective
  have sizeBound := hq.support_nodup.length_le_card
  have inside {z : V} (zs : z∈s.support) : z∈R := by
    rw [show s.support=q.support.map emb from Walk.support_map _ _] at zs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp zs
    exact i.property
  have sl : s.support.length=q.support.length := by rw [show s.support=q.support.map emb from Walk.support_map _ _,List.length_map]
  change (k+1)/2 ≤ R.card ∧ _
  change q.support.length ≤ Fintype.card R at sizeBound
  rw [Fintype.card_coe] at sizeBound
  exact ⟨by omega,r,rr,yw ▸ e.symm,v.val,s,path,by omega,fun z hz => inside hz⟩
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem short_routes {C D : Finset V} {w : V} (L : Limb G C D w)
    (dense : ∀x∈D,D.card+3≤2*(G.neighborFinset x∩C).card) :
    ∀x y : D,x≠y → ∃q : (G.induce (D:Set V)).Walk x y,q.IsHamiltonian := by
  classical
  let H := G.induce (D:Set V)
  have localDegree (v : D) : D.card+1≤2*H.degree v := by
    have cover : G.neighborFinset v.val∩C⊆insert w (G.neighborFinset v.val∩D) := by
      intro z hz
      obtain ⟨adj,zc⟩ := mem_inter.mp hz
      exact mem_insert.mpr ((L.exits _ v.property _ zc ((G.mem_neighborFinset _ _).mp adj)).elim
        (fun zd => Or.inr (mem_inter.mpr ⟨adj,zd⟩)) Or.inl)
    have count := (card_le_card cover).trans (card_insert_le _ _)
    have eq : H.degree v=(G.neighborFinset v.val∩D).card := by
      rw [show H.degree v=_ from Graph189ExteriorDegreeCycle.degree_induce_filter (D:Set V) v]
      congr 1
    have deg := dense _ v.property
    omega
  intro x y ne
  apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=H) le_top _
    (Graph189TerminalLeafClosure.complete_prescribed x y ne)
  intro i j _ _
  change Fintype.card D+1 ≤ H.degree i+H.degree j
  rw [Fintype.card_coe]
  have := localDegree i
  have := localDegree j
  omega
theorem extended_tails {a b : V} {p : G.Walk a b} {C D : Finset V} {w : V} {k : ℕ}
    (h : Chosen p C k) (L : Limb G C D w)
    (noncut : ∀x∈D,(G.induce ((insert w D).erase x:Set V)).Preconnected)
    (wide : 1 < D.card) (routes : ∀u v : D,u≠v → ∃q : (G.induce (D:Set V)).Walk u v,q.IsHamiltonian)
    (four : 4 ≤ k) (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) :
    ∀x∈D,∃y,ExteriorRoute p y x (D.card+(1+(k+1)/2)) := by
  classical
  let R := C \ insert w D
  obtain ⟨_,r,rr,wr,z,Q,hQ,len,inside⟩ := remainder_route h L four quota minimum uniqueLow
  intro x xd
  have wx : w≠x := fun eq => L.fresh (eq ▸ xd)
  obtain ⟨v,vd,vx⟩ := Finset.exists_mem_ne wide x
  have vw : v≠w := fun eq => L.fresh (eq ▸ vd)
  let B := (insert w D).erase x
  have wb : w∈B := mem_erase.mpr ⟨wx,mem_insert_self _ _⟩
  have vb : v∈B := mem_erase.mpr ⟨vx,mem_insert_of_mem vd⟩
  obtain ⟨s,sw,u,ub,uw,e⟩ := crossing (noncut x xd) (singleton_subset_iff.mpr wb)
    (singleton_nonempty w) vb (by simpa using vw)
  have se : s=w := mem_singleton.mp sw
  subst s
  have ud : u∈D := (mem_insert.mp (mem_erase.mp ub).2).resolve_left (fun eq => uw (mem_singleton.mpr eq))
  obtain ⟨A,ha⟩ := routes ⟨x,xd⟩ ⟨u,ud⟩ (fun eq => (mem_erase.mp ub).1 (congrArg (fun i:D => i.val) eq).symm)
  let emb := (Embedding.induce (G:=G) (D:Set V)).toHom
  let path : G.Walk x u := A.map emb
  have simple : path.IsPath := ha.isPath.map Subtype.val_injective
  have pathD {v : V} (vP : v∈path.support) : v∈D := by
    rw [show path.support=A.support.map emb from Walk.support_map _ _] at vP
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp vP
    exact d.property
  let tail : G.Walk x z := path.append (Walk.cons e.symm (Walk.cons wr Q))
  have support : tail.support=path.support++w::Q.support := by
    rw [show tail=path.append _ from rfl,Walk.support_append]
    rfl
  have wrOff : w∉Q.support := fun hv => (mem_sdiff.mp (inside _ hv)).2 (mem_insert_self _ _)
  have nt : tail.IsPath := Walk.IsPath.mk' (by
    rw [support]
    apply List.Nodup.append simple.support_nodup (List.nodup_cons.mpr ⟨wrOff,hQ.support_nodup⟩)
    apply List.disjoint_left.mpr
    intro v hv ht
    rcases List.mem_cons.mp ht with eq|qv
    · exact L.fresh (eq ▸ pathD hv)
    exact (mem_sdiff.mp (inside _ qv)).2 (mem_insert_of_mem (pathD hv)))
  have tailC {v : V} (vt : v∈tail.support) : v∈C := by
    rw [support] at vt
    rcases List.mem_append.mp vt with pv|tv
    · exact L.sub (pathD pv)
    rcases List.mem_cons.mp tv with eq|qv
    · exact eq ▸ L.gate
    exact (mem_sdiff.mp (inside _ qv)).1
  have off : List.Disjoint tail.support p.support := List.disjoint_left.mpr (fun _ ht => h.outside _ (tailC ht))
  have length : path.support.length=D.card := by
    rw [show path.support=A.support.map emb from Walk.support_map _ _,List.length_map,ha.length_support]
    simp
  have total : D.card+(1+(k+1)/2) ≤ tail.support.length := by
    rw [support,List.length_append,List.length_cons,length]
    omega
  exact ⟨z,tail.reverse,nt.reverse,by simpa using off,by simpa using total⟩
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem two_contacts {a b : V} {p : G.Walk a b} {C D : Finset V} {w : V} {k extra : ℕ}
    (h : Chosen p C k) (L : Limb G C D w) (conn : 3 ≤ G.vertexConnectivity)
    (wide : 2 ≤ D.card) (routes : ∀u v : D,u≠v → ∃q : (G.induce (D:Set V)).Walk u v,q.IsHamiltonian)
    (tails : ∀x∈D,∃y,ExteriorRoute p y x (D.card+extra)) :
    C.card+2+3*D.card+2*extra ≤ Fintype.card V := by
  classical
  have doff (v : V) (vd : v∈D) := h.outside v (L.sub vd)
  obtain ⟨v,vd,u,ud,vu⟩ := one_lt_card.mp (by omega : 1 < D.card)
  obtain ⟨q,hq⟩ := routes ⟨v,vd⟩ ⟨u,ud⟩ (fun eq => vu (congrArg (fun i : D => i.val) eq))
  obtain ⟨s,hs,_,len⟩ := route_of_induced_hamilton p D doff hq
  have long := h.longest s hs
  have sl := s.length_support
  have pl := p.length_support
  have room : 2 ≤ p.support.toFinset.card := by rw [List.toFinset_card_of_nodup h.path.support_nodup]; omega
  have bound (x : V) (xd : x∈D) (y : V) (yo : y∉D) (e : G.Adj x y) :
      y∈p.support.toFinset ∨ y∈({w}:Finset V) := by
    by_cases yp : y∈p.support
    · exact Or.inl (List.mem_toFinset.mpr yp)
    have yc := h.closed x (L.sub xd) y e yp
    exact Or.inr (mem_singleton.mpr ((L.exits x xd y yc e).resolve_left yo))
  obtain ⟨M,on,many,f,edges⟩ := matching_at_buffered_boundary (G:=G) p.support.toFinset D {w}
    (Finset.disjoint_left.mpr (fun _ yp yd => doff _ yd (List.mem_toFinset.mp yp)))
    (by simpa using h.outside w L.gate) (by simpa using L.fresh) bound room wide
    (fun cut lt => Graph189CutSides.connected_after_smaller_deletion cut (by simp at lt; omega))
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq many
  obtain ⟨marks,iso,values⟩ := vertex_positions_equiv p S (fun v vs => List.mem_toFinset.mp (on (sub vs)))
  have two : marks.card=1+1 := by
    have e := Fintype.card_congr iso
    simpa only [Fintype.card_coe,size] using e
  let index := marks.orderIsoOfFin two
  let mark := marks.orderEmbOfFin two
  let landing (i : Fin 2) : M := ⟨(iso (index i)).val,sub (iso (index i)).property⟩
  let port (i : Fin 2) := f (landing i)
  have touch (i : Fin 2) : G.Adj p.support[(mark i).val] (port i).val := by
    rw [show p.support[(mark i).val]=(iso (index i)).val from values (index i)]
    exact edges (landing i)
  have inj : Function.Injective port := by
    intro i j eq
    apply index.injective
    apply iso.injective
    exact Subtype.ext (congrArg (fun v:M => v.val) (f.injective eq))
  have gap (i : Fin 1) : ExteriorRoute p (port i.castSucc).val (port i.succ).val D.card := by
    obtain ⟨z,hz⟩ := routes _ _ (inj.ne (ne_of_lt i.castSucc_lt_succ))
    exact route_of_induced_hamilton p D doff hz
  obtain ⟨v,r,hr,off,rl⟩ := tails (port (Fin.last 1)).val (port (Fin.last 1)).property
  have after : ExteriorRoute p (port (Fin.last 1)).val v (D.card+extra) :=
    ⟨r.reverse,hr.reverse,by simpa using off,by simpa using rl⟩
  exact exterior_order_with_tails p h.path h.longest C h.outside mark (fun i => (port i).val)
    touch gap (tails (port 0).val (port 0).property) ⟨v,after⟩
theorem product_bound {k d : ℕ} (lo : 7 ≤ k) (hi : k≤21)
    (half : k≤2*d) (small : d+2 < k) :
    5*k-5 < d+1+(k+1)/2+(k-d)+(k-d+1)*d+2*(1+(k+1)/2) := by
  have table : (List.range 15).all (fun t => let k := 7+t
    (List.range k).all (fun d => decide (k≤2*d → d+2 < k →
      5*k-5 < d+1+(k+1)/2+(k-d)+(k-d+1)*d+2*(1+(k+1)/2))))=true := by decide
  have row := List.all_eq_true.mp table (k-7) (List.mem_range.mpr (by omega))
  rw [show 7+(k-7)=k by omega] at row
  exact of_decide_eq_true (List.all_eq_true.mp row d (List.mem_range.mpr (by omega))) half small
theorem no_short_leaf {a b : V} {p : G.Walk a b} {C D : Finset V} {w : V} {k : ℕ}
    (h : Chosen p C k) (L : Limb G C D w) (conn : 3 ≤ G.vertexConnectivity)
    (noncut : ∀x∈D,(G.induce ((insert w D).erase x:Set V)).Preconnected)
    (high : ∀x∈D,k ≤ G.degree x) (dense : ∀x∈D,D.card+3≤2*(G.neighborFinset x∩C).card)
    (lo : 7 ≤ k) (hi : k≤21) (order : Fintype.card V≤5*k-5)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) : False := by
  classical
  let hhalf := (k+1)/2
  have capD (x : V) (xd : x∈D) : (G.neighborFinset x∩C).card ≤ D.card := by
    have sub : G.neighborFinset x∩C⊆(insert w D).erase x := by
      intro y hy
      obtain ⟨adj,yc⟩ := mem_inter.mp hy
      have e := (G.mem_neighborFinset _ _).mp adj
      exact mem_erase.mpr ⟨e.ne.symm,mem_insert.mpr (L.exits _ xd _ yc e).symm⟩
    have h := card_le_card sub
    have m := card_erase_add_one (show x∈insert w D from mem_insert_of_mem xd)
    rw [card_insert_of_notMem L.fresh] at m
    omega
  obtain ⟨x,xd⟩ := L.nonempty
  have half := internal_half h (L.sub xd) (high _ xd) (quota _) minimum uniqueLow
  have hx := high _ xd
  have bound := capD _ xd
  have size : k≤2*D.card := by omega
  have routes := short_routes L dense
  have tails := extended_tails h L noncut (by omega) routes (by omega) quota minimum uniqueLow
  have R := (remainder_route h L (by omega) quota minimum uniqueLow).1
  have compare := card_sdiff_add_card_eq_card (insert_subset L.gate L.sub)
  rw [card_insert_of_notMem L.fresh] at compare
  change (k+1)/2≤(C \ insert w D).card at R
  have bigC : D.card+1+(k+1)/2 ≤ C.card := by omega
  by_cases big : k ≤ D.card+2
  · have count := two_contacts h L conn (by omega) routes tails
    omega
  have width (y : V) (yd : y∈D) : k-D.card≤(contactPositions p y).card := by
    have degree := degree_split h (L.sub yd)
    have min := high y yd
    have max := capD y yd
    omega
  have count := core_ports h D L.sub (s:=k-D.card) (by omega) (by omega) width routes tails
  have lower := product_bound lo hi size (by omega)
  omega
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem large_leaf_arithmetic {k q m n c s : ℕ} (lo : 7 ≤ k) (hi : k≤21)
    (half : k≤2*q) (leaf : 2*q+(k+1)/2 ≤ m+1) (cycle : 2*q ≤ c+1)
    (links : m+2*c+2*((c+1)/2)+5 ≤ n) (ord : n≤5*k-5)
    (core : 3*q+3≤2*k → m+s+(s+1)*q ≤ n ∧ 2*k ≤ s+3*q+1) : False := by
  let b := 2*q-1+(k+1)/2
  let t := 2*k-(3*q+1)
  have table : (List.range 15).all (fun j => let k := 7+j
    (List.range (k+1)).all (fun q =>
      let b := 2*q-1+(k+1)/2
      let t := 2*k-(3*q+1)
      decide (k≤2*q → 5*k-5 < b+2*(2*q-1)+2*q+5 ∨
        3*q+3≤2*k ∧ 5*k-5 < b+t+(t+1)*q)))=true := by decide
  have row := List.all_eq_true.mp table (k-7) (List.mem_range.mpr (by omega))
  rw [show 7+(k-7)=k by omega] at row
  have idx : q < k+1 := by omega
  have cell := List.all_eq_true.mp row q (List.mem_range.mpr idx)
  have v := of_decide_eq_true cell half
  change 5*k-5 < b+2*(2*q-1)+2*q+5 ∨ 3*q+3≤2*k ∧ 5*k-5 < b+t+(t+1)*q at v
  have bm : b ≤ m := by dsimp [b]; omega
  rcases v with v|⟨dense,v⟩
  · omega
  obtain ⟨bound,ts⟩ := core dense
  have low : t ≤ s := by dsimp [t]; omega
  have prod := Nat.mul_le_mul_right q (show t+1 ≤ s+1 by omega)
  omega
theorem no_long_leaf_cycle {a b : V} {p : G.Walk a b} {C D : Finset V} {w x : V} {k : ℕ}
    (h : Chosen p C k) (L : Limb G C D w) (conn : 3 ≤ G.vertexConnectivity)
    (xd : x∈D) (high : k ≤ G.degree x) (noncut : (G.induce (C.erase x:Set V)).Preconnected)
    (large : 2*(G.neighborFinset x∩C).card ≤ D.card+2)
    {z : V} (Z : G.Walk z z) (cycle : Z.IsCycle) (inside : ∀v∈Z.support,v∈C)
    (long : 2*(G.neighborFinset x∩C).card ≤ Z.length+1)
    (lo : 7 ≤ k) (hi : k≤21) (order : Fintype.card V≤5*k-5)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) : False := by
  classical
  let q := (G.neighborFinset x∩C).card
  let r := (C.filter (fun y => G.dist x y=2)).card
  let s := min q (k-q-r)
  have half := high.trans (internal_half h (L.sub xd) high (quota _) minimum uniqueLow)
  have ra := (remainder_route h L (by omega) quota minimum uniqueLow).1
  change (k+1)/2≤(C \ insert w D).card at ra
  have compare := card_sdiff_add_card_eq_card (insert_subset L.gate L.sub)
  rw [card_insert_of_notMem L.fresh] at compare
  apply large_leaf_arithmetic (s:=s) lo hi half (by omega) long (cycle_span h conn Z cycle inside) order
  exact fun dense => noncut_order h (L.sub xd) high noncut minimum uniqueLow (quota _) (by omega) dense
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem bonus_vertex {a b : V} {p : G.Walk a b} {C H : Finset V} {k : ℕ}
    (h : Chosen p C k) (two : ∀v∈C,(G.induce (C.erase v:Set V)).Preconnected)
    (sub : H⊆C) (proper : H.card < C.card) (wide : 1 < H.card)
    (routes : ∀u v : H,u≠v → ∃q : (G.induce (H:Set V)).Walk u v,q.IsHamiltonian) :
    ∀x∈H,∃y,ExteriorRoute p y x (H.card+1) := by
  classical
  intro x xh
  obtain ⟨v,vc,vh⟩ := Finset.exists_mem_notMem_of_card_lt_card proper
  obtain ⟨u,uh,ux⟩ := Finset.exists_mem_ne wide x
  have vx : v≠x := fun eq => vh (eq ▸ xh)
  obtain ⟨i,ih,z,zc,zh,edge⟩ := crossing (two x (sub xh))
    (show H.erase x⊆C.erase x from erase_subset_erase _ sub)
    ⟨u,mem_erase.mpr ⟨ux,uh⟩⟩ (mem_erase.mpr ⟨vx,vc⟩) (fun m => vh (mem_erase.mp m).2)
  have iz : i≠x := (mem_erase.mp ih).1
  have zo : z∉H := fun m => zh (mem_erase.mpr ⟨(mem_erase.mp zc).1,m⟩)
  obtain ⟨q,hq⟩ := routes ⟨x,xh⟩ ⟨i,(mem_erase.mp ih).2⟩ (fun eq => iz (congrArg (fun t:H => t.val) eq).symm)
  let emb := (Embedding.induce (G:=G) (H:Set V)).toHom
  let s : G.Walk x i := q.map emb
  have inside {v : V} (vs : v∈s.support) : v∈H := by
    rw [show s.support=q.support.map emb from Walk.support_map _ _] at vs
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp vs
    exact u.property
  have path : s.IsPath := hq.isPath.map Subtype.val_injective
  have route := path.concat (fun mem => zo (inside mem)) edge
  have off : List.Disjoint (s.concat edge).support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    rw [Walk.support_concat] at hv
    rcases List.mem_append.mp hv with m|m
    · exact h.outside _ (sub (inside m))
    exact (List.mem_singleton.mp m) ▸ h.outside _ (mem_erase.mp zc).2
  have len : (s.concat edge).support.length=H.card+1 := by
    rw [Walk.support_concat,List.length_append,show s.support=q.support.map emb from Walk.support_map _ _,
      List.length_map,hq.length_support]
    simp
  exact ⟨z,(s.concat edge).reverse,route.reverse,by
    rw [Walk.support_reverse]
    exact List.disjoint_left.mpr (fun _ hv => List.disjoint_left.mp off (List.mem_reverse.mp hv)),by simpa using len.ge⟩
theorem arithmetic {k q m n c : ℕ} (lo : 7 ≤ k) (hi : k≤21) (half : k≤2*q)
    (large : 2*q ≤ m) (cy : 2*q ≤ c) (span : m+2*c+2*((c+1)/2)+5 ≤ n) (ord : n≤5*k-5)
    (core : 3*q+3≤2*k → ∃e≤1,
      let t := 2*k-(3*q+1)+e
      m+t+(t+1)*(q+1-e)+2 ≤ n) : False := by
  have table : (List.range 15).all (fun j => let k := 7+j
    (List.range (k+1)).all (fun q => decide (k≤2*q → 5*k-5<8*q+5 ∨
      3*q+3≤2*k ∧ ∀e : Fin 2,let t := 2*k-(3*q+1)+e.val
        5*k-5<2*q+t+(t+1)*(q+1-e.val)+2)))=true := by decide
  have row := List.all_eq_true.mp table (k-7) (List.mem_range.mpr (by omega))
  rw [show 7+(k-7)=k by omega] at row
  have test := of_decide_eq_true (List.all_eq_true.mp row q (List.mem_range.mpr (by omega))) half
  rcases test with no|⟨dense,tiny⟩
  · omega
  obtain ⟨e,small,bound⟩ := core dense
  have bad := tiny ⟨e,by omega⟩
  change 5*k-5<2*q+(2*k-(3*q+1)+e)+(2*k-(3*q+1)+e+1)*(q+1-e)+2 at bad
  omega
theorem no_large_component {a b x z : V} {p : G.Walk a b} {C : Finset V} {k : ℕ}
    (h : Chosen p C k) (conn : 3 ≤ G.vertexConnectivity)
    (two : ∀v∈C,(G.induce (C.erase v:Set V)).Preconnected)
    (xc : x∈C) (high : k ≤ G.degree x) (large : 2*(G.neighborFinset x∩C).card ≤ C.card)
    (Z : G.Walk z z) (cycle : Z.IsCycle) (inside : ∀v∈Z.support,v∈C)
    (long : 2*(G.neighborFinset x∩C).card ≤ Z.length)
    (lo : 7 ≤ k) (hi : k≤21) (order : Fintype.card V≤5*k-5)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) : False := by
  classical
  let N := G.neighborFinset x∩C
  let q := N.card
  let X := insert x N
  let H := X.filter (fun v => k ≤ G.degree v)
  let e := (X \ H).card
  let r := (C.filter (fun v => G.dist x v=2)).card
  have half := high.trans (internal_half h xc high (quota _) minimum uniqueLow)
  change k≤2*q at half
  change 2*q ≤ C.card at large
  apply arithmetic lo hi half large long (cycle_span h conn Z cycle inside) order
  intro dense
  obtain ⟨wide,sub,radius,rows,routes⟩ := high_core h xc high (two x xc) minimum uniqueLow (quota _) dense
  change q ≤ H.card at wide
  change r+k+e≤2*q+1 at radius
  have sum := card_sdiff_add_card_eq_card (show H⊆X from filter_subset _ _)
  change e+H.card=X.card at sum
  have nox : x∉N := fun m => G.irrefl ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have sz : X.card=q+1 := card_insert_of_notMem nox
  let t := 2*k-(3*q+1)+e
  have tpos : 0 < t := by dsimp [t]; omega
  have enough : t ≤ H.card := by dsimp [t]; omega
  have contact (y : V) (yh : y∈H) : t≤(contactPositions p y).card := by
    have bound := rows y yh
    change k≤(contactPositions p y).card+q+r at bound
    dsimp [t]; omega
  have tail := bonus_vertex (H:=H) h two sub (show H.card < C.card by omega) (show 1 < H.card by omega) routes
  have bound := core_ports h H sub tpos enough contact routes tail
  have hs : q+1-e=H.card := by omega
  refine ⟨e,by omega,?_⟩
  change C.card+t+(t+1)*(q+1-e)+2 ≤ Fintype.card V
  simpa only [hs,Nat.mul_one] using bound
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset
namespace Graph189TerminalLeafClosure
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem prescribed_avoiding_low_neighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (z u v : V) (distinct : u≠v) (low_degree : 2 ≤ G.degree z)
    (high : ∀ a, a≠z → Fintype.card V+1 ≤ 2*G.degree a)
    (avoids : ¬(G.Adj z u ∧ G.Adj z v)) : ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  let W := Finset.univ.erase z
  let H := G⊔fillInside W
  have inc : G ≤ H := le_sup_left
  apply prescribed_of_supergraph inc
  · intro a b adj missing
    rcases adj with h | h
    · exact (missing h).elim
    · have := high a (Finset.mem_erase.mp h.1).1
      have := high b (Finset.mem_erase.mp h.2.1).1
      omega
  have same (a : V) (h : H.Adj z a) : G.Adj z a := by
    rcases h with h | h
    · exact h
    · exact (Finset.notMem_erase _ _ h.1).elim
  by_cases all : ∀ t, t≠z → H.Adj z t
  · have eq : H=⊤ := by
      apply le_antisymm le_top
      intro a b hab
      have ab := (top_adj _ _).mp hab
      by_cases az : a=z
      · subst a
        exact all b ab.symm
      by_cases bz : b=z
      · subst b
        exact (all a az).symm
      · exact Or.inr ⟨by simp [W,az],by simp [W,bz],ab⟩
    rw [eq]
    exact complete_prescribed u v distinct
  push Not at all
  obtain ⟨q,qz,qmiss⟩ := all
  obtain ⟨t,tz,missing,incident⟩ : ∃ t, t≠z ∧ ¬H.Adj z t ∧
      ((z=u ∨ z=v) ∨ (t=u ∨ t=v)) := by
    by_cases zu : z=u
    · exact ⟨q,qz,qmiss,Or.inl (Or.inl zu)⟩
    by_cases zv : z=v
    · exact ⟨q,qz,qmiss,Or.inl (Or.inr zv)⟩
    by_cases hn : H.Adj z u
    · exact ⟨v,Ne.symm zv,fun hv => avoids ⟨same u hn,same v hv⟩,Or.inr (Or.inr rfl)⟩
    · exact ⟨u,Ne.symm zu,hn,Or.inr (Or.inl rfl)⟩
  have tW : t∈W := by simp [W,tz]
  have subset : W.erase t ⊆ H.neighborFinset t := by
    intro a ha
    obtain ⟨diff,inside⟩ := Finset.mem_erase.mp ha
    exact (H.mem_neighborFinset _ _).mpr (Or.inr ⟨tW,inside,diff.symm⟩)
  have d := Finset.card_le_card subset
  rw [Finset.card_erase_of_mem tW,SimpleGraph.card_neighborFinset_eq_degree] at d
  have wc : W.card=Fintype.card V-1 := by simp [W,Finset.card_erase_of_mem]
  have dz := low_degree.trans (degree_le_of_le (v:=z) inc)
  let J := H⊔edge z t
  have hj : H ≤ J := le_sup_left
  have gain := add_edge_degree_gain H tz.symm missing
  have z3 : 3 ≤ J.degree z := by change 3≤(H⊔edge z t).degree z; omega
  have large := J.degree_lt_card_verts z
  have hjhigh (a : V) (az : a≠z) : Fintype.card V+1≤2*J.degree a := by
    have := high a az
    have := degree_le_of_le (v:=a) (inc.trans hj)
    omega
  apply prescribed_of_incident_edge tz.symm missing incident (by omega)
  apply exterior_one_low z u v distinct _ hjhigh
  intro a
  by_cases az : a=z
  · subst a
    exact z3
  · have := hjhigh a az
    omega
end Graph189TerminalLeafClosure
end

section
open SimpleGraph Finset
namespace Graph189TerminalLeafClosure
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem prescribed_between_low_neighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (z u v : V) (distinct : u≠v) (two : G.degree z=2)
    (high : ∀ a, a≠z → Fintype.card V+1 ≤ 2*G.degree a)
    (zu : G.Adj z u) (zv : G.Adj z v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.support.length+1=Fintype.card V ∧
      ∀ a, a∈q.support ↔ a≠z := by
  classical
  obtain ⟨p,hp⟩ := prescribed_avoiding_low_neighbors z z v zv.ne (by omega) high
    (fun h => h.1.ne rfl)
  have nn := Walk.not_nil_of_ne (p:=p) zv.ne
  have pair : ({u,v} : Finset V)=G.neighborFinset z := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr zu
      · exact (G.mem_neighborFinset _ _).mpr zv
    · simp [G.card_neighborFinset_eq_degree,two,distinct]
  have firstAdj := (G.mem_neighborFinset _ _).mpr (p.adj_snd nn)
  rw [←pair] at firstAdj
  have full := hp.length_support
  have parts := Walk.cons_support_tail nn
  have len : p.tail.support.length+1=Fintype.card V := by
    rw [←parts] at full
    exact full
  have ends : p.snd=u := by
    rcases Finset.mem_insert.mp firstAdj with hu | hv
    · exact hu
    · have hv' := Finset.mem_singleton.mp hv
      have nilLen := (hp.isPath.tail.nil_iff_eq.mpr hv').length_eq_zero
      have sz := p.tail.length_support
      have large := G.degree_lt_card_verts z
      omega
  refine ⟨p.tail.copy ends rfl,(Walk.isPath_copy _ _ _).mpr hp.isPath.tail,?_,?_⟩
  · simpa only [Walk.support_copy] using len
  · intro a
    rw [Walk.support_copy]
    have nd := hp.isPath.support_nodup
    rw [←parts] at nd
    constructor
    · intro mem eq
      exact (List.nodup_cons.mp nd).1 (eq ▸ mem)
    · intro diff
      have coverage := hp.mem_support a
      rw [←parts] at coverage
      exact (List.mem_cons.mp coverage).resolve_left diff
end Graph189TerminalLeafClosure
end

section
open SimpleGraph Finset
open scoped BigOperators
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
theorem longest_variable_route_order (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    {j left right : ℕ} (sizes : ℕ → ℕ) (mark : Fin (j+1) ↪o Fin p.support.length)
    (port : Fin (j+1) → V) (contacts : ∀ i, G.Adj p.support[(mark i).val] (port i))
    (inner : ∀ i : Fin j, ExteriorRoute p (port i.castSucc) (port i.succ) (sizes i.val))
    (before : ∃ a, ExteriorRoute p a (port 0) left)
    (after : ∃ b, ExteriorRoute p (port (Fin.last j)) b right) :
    left + j + (∑ i∈Finset.range j, sizes i) + 1 + right ≤ p.support.length := by
  obtain ⟨a,q,hq,hdis,hlen⟩ := before
  have hfirst := prefix_of_detour p hp longest (mark 0) q hq hdis (contacts 0).symm
  obtain ⟨b,r,hr,hother,hend⟩ := after
  have hlast := suffix_of_detour p hp longest (mark (Fin.last j)) r hr hother (contacts _)
  have spread (i : Fin j) : (mark i.castSucc).val+1+sizes i.val ≤ (mark i.succ).val := by
    obtain ⟨t,ht,hd,hm⟩ := inner i
    have bound := interval_of_detour p hp longest _ _ (mark.strictMono i.castSucc_lt_succ)
      t ht hd (contacts _) (contacts _).symm
    omega
  have positions : ∀ i : Fin (j+1), left+i.val+(∑ h∈Finset.range i.val, sizes h) ≤ (mark i).val := by
    intro i
    induction i using Fin.induction with
    | zero => simpa using hlen.trans hfirst
    | succ i ih =>
      have step := spread i
      simp only [Fin.val_succ,Fin.val_castSucc,Finset.sum_range_succ] at ih ⊢
      omega
  have h := positions (Fin.last j)
  simp only [Fin.val_last] at h
  omega
theorem near_core_order [Fintype V] [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (W : Finset V) (outside : ∀ v∈W, v∉p.support)
    {j m : ℕ} (mark : Fin (j+1) ↪o Fin p.support.length) (port : Fin (j+1) → V)
    (contacts : ∀ i, G.Adj p.support[(mark i).val] (port i))
    (exception : ℕ) (inner : ∀ i : Fin j, ExteriorRoute p (port i.castSucc) (port i.succ)
      (if i.val=exception then m-1 else m))
    (before : ∃ a, ExteriorRoute p a (port 0) m)
    (after : ∃ b, ExteriorRoute p (port (Fin.last j)) b m) :
    W.card+(j+1)+(j+2)*m ≤ Fintype.card V+1 := by
  let cost := fun i : ℕ => if i=exception then m-1 else m
  have plen := longest_variable_route_order p hp longest cost mark port contacts inner before after
  have total := card_outside_add_path p hp W outside
  have parts : (∑ _i∈Finset.range j, m) ≤
      ∑ i∈Finset.range j, (cost i + (if i=exception then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases eq : i=exception
    · simp [cost,eq]
      omega
    · simp [cost,eq]
  rw [Finset.sum_add_distrib] at parts
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Finset.sum_ite_eq',
    Finset.mem_range] at parts
  split at parts <;> simp only [Nat.succ_mul] <;> omega
end Graph189ExteriorGap
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
omit [Fintype V] [DecidableEq V] in
theorem bad_indices_eq {j : ℕ} (f : Fin (j+1) ↪ V) (u v : V) {i l : Fin j}
    (hi : f i.castSucc=u ∧ f i.succ=v ∨ f i.castSucc=v ∧ f i.succ=u)
    (hl : f l.castSucc=u ∧ f l.succ=v ∨ f l.castSucc=v ∧ f l.succ=u) : i=l := by
  have parallel (h : f i.castSucc=f l.castSucc) : i=l :=
    Fin.ext (congrArg (fun k : Fin (j+1) => k.val) (f.injective h))
  have cross (h₁ : f i.castSucc=f l.succ) (h₂ : f i.succ=f l.castSucc) : False := by
    have e₁ := congrArg Fin.val (f.injective h₁)
    have e₂ := congrArg Fin.val (f.injective h₂)
    simp only [Fin.val_succ,Fin.val_castSucc] at e₁ e₂
    omega
  rcases hi with h | h <;> rcases hl with k | k
  · exact parallel (h.1.trans k.1.symm)
  · exact (cross (h.1.trans k.2.symm) (h.2.trans k.1.symm)).elim
  · exact (cross (h.1.trans k.2.symm) (h.2.trans k.1.symm)).elim
  · exact parallel (h.1.trans k.1.symm)
theorem exterior_order_one_exceptional_pair (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (W : Finset V) (outside : ∀ v∈W, v∉p.support)
    {j m : ℕ} (mark : Fin (j+1) ↪o Fin p.support.length) (port : Fin (j+1) ↪ V)
    (contacts : ∀ i, G.Adj p.support[(mark i).val] (port i)) (u v : V)
    (fallback : ∀ i : Fin j, ExteriorRoute p (port i.castSucc) (port i.succ) (m-1))
    (regular : ∀ i : Fin j, ¬(port i.castSucc=u ∧ port i.succ=v ∨ port i.castSucc=v ∧ port i.succ=u) →
      ExteriorRoute p (port i.castSucc) (port i.succ) m)
    (before : ∃ a, ExteriorRoute p a (port 0) m)
    (after : ∃ b, ExteriorRoute p (port (Fin.last j)) b m) :
    W.card+(j+1)+(j+2)*m ≤ Fintype.card V+1 := by
  classical
  let bad := fun i : Fin j => port i.castSucc=u ∧ port i.succ=v ∨ port i.castSucc=v ∧ port i.succ=u
  have one : ∃ t : ℕ, ∀ i : Fin j, bad i → i.val=t := by
    by_cases ex : ∃ i, bad i
    · obtain ⟨i,hi⟩ := ex
      exact ⟨i.val,fun l hl => congrArg Fin.val (bad_indices_eq port u v hl hi)⟩
    · exact ⟨j,fun i hi => (ex ⟨i,hi⟩).elim⟩
  obtain ⟨t,unique⟩ := one
  apply near_core_order p hp longest W outside mark port contacts t _ before after
  intro i
  by_cases eq : i.val=t
  · simpa [eq] using fallback i
  · simpa [eq] using regular i (fun h => eq (unique i h))
end Graph189ExteriorGap
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap Graph189TerminalLeafClosure
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure ComponentRoutes {a b : V} (p : G.Walk a b) (C : Finset V) where
  first : V
  second : V
  tails : ∀x∈C,∃y,ExteriorRoute p y x C.card
  short : ∀x y : C,x≠y → ExteriorRoute p x.val y.val (C.card-1)
  full : ∀x y : C,x≠y → ¬(x.val=first ∧ y.val=second ∨ x.val=second ∧ y.val=first) →
    ExteriorRoute p x.val y.val C.card
omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
theorem weaken {a b i j : V} {p : G.Walk a b} {m : ℕ} (route : ExteriorRoute p i j m) :
    ExteriorRoute p i j (m-1) := by
  obtain ⟨q,hq,off,len⟩ := route
  exact ⟨q,hq,off,by omega⟩
theorem dense_component_routes {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (lo : 7 ≤ k) (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (dense : ∀v∈C,k ≤ G.degree v → C.card+1≤2*(G.neighborFinset v∩C).card) :
    Nonempty (ComponentRoutes p C) := by
  classical
  let J := G.induce (C:Set V)
  have calcDegree (v : C) : J.degree v=(G.neighborFinset v.val∩C).card := by
    rw [show J.degree v=_ from Graph189ExteriorDegreeCycle.degree_induce_filter (C:Set V) v]
    congr 1
  obtain ⟨x,xc,xhigh⟩ := h.high
  have half := xhigh.trans (internal_half h xc xhigh (quota _) minimum uniqueLow)
  have lim := J.degree_lt_card_verts (⟨x,xc⟩ : C)
  change J.degree ⟨x,xc⟩ < Fintype.card C at lim
  rw [Fintype.card_coe,calcDegree] at lim
  change (G.neighborFinset x∩C).card < C.card at lim
  have many : 4 ≤ C.card := by omega
  obtain ⟨z,others⟩ : ∃z : C,∀v : C,v≠z → Fintype.card C+1≤2*J.degree v := by
    by_cases low : ∃z∈C,G.degree z < k
    · obtain ⟨z,zc,zlow⟩ := low
      refine ⟨⟨z,zc⟩,fun v ne => ?_⟩
      rw [Fintype.card_coe,calcDegree]
      apply dense _ v.property
      by_contra! miss
      exact ne (Subtype.ext (uniqueLow _ _ miss zlow))
    refine ⟨⟨x,xc⟩,fun v _ => ?_⟩
    rw [Fintype.card_coe,calcDegree]
    exact dense _ v.property (Nat.le_of_not_lt (fun m => low ⟨_,v.property,m⟩))
  have dz : 2 ≤ J.degree z := by
    rw [calcDegree]; exact two_internal h z.property (by omega) quota minimum uniqueLow
  have tail (v : C) : ∃w,ExteriorRoute p w v.val C.card := by
    by_cases eq : v=z
    · subst v
      obtain ⟨u,hu⟩ := card_pos.mp (show 0<(J.neighborFinset z).card by change 0 < J.degree z; omega)
      have e := (J.mem_neighborFinset _ _).mp hu
      obtain ⟨q,hq⟩ := prescribed_avoiding_low_neighbors z u z e.ne.symm dz others (fun t => J.irrefl t.2)
      exact ⟨u.val,route_of_induced_hamilton p C h.outside hq⟩
    obtain ⟨q,hq⟩ := prescribed_avoiding_low_neighbors z z v (Ne.symm eq) dz others (fun t => J.irrefl t.1)
    exact ⟨z.val,route_of_induced_hamilton p C h.outside hq⟩
  by_cases three : 3 ≤ J.degree z
  · have all (u v : C) (ne : u≠v) : ExteriorRoute p u.val v.val C.card := by
      obtain ⟨q,hq⟩ := exterior_one_low (G:=J) z u v ne (by
        intro i
        by_cases eq : i=z
        · exact eq ▸ three
        have o := others i eq
        rw [Fintype.card_coe] at o
        omega) others
      exact route_of_induced_hamilton p C h.outside hq
    exact ⟨⟨z.val,z.val,fun u uc => tail ⟨u,uc⟩,fun u v ne => weaken (all u v ne),fun u v ne _ => all u v ne⟩⟩
  have two : J.degree z=2 := by omega
  obtain ⟨s,t,st,pair⟩ := card_eq_two.mp (show (J.neighborFinset z).card=2 from two)
  have special (u v : C) (ne : u≠v) (zu : J.Adj z u) (zv : J.Adj z v) :
      u.val=s.val ∧ v.val=t.val ∨ u.val=t.val ∧ v.val=s.val := by
    have us := (J.mem_neighborFinset _ _).mpr zu
    have vs := (J.mem_neighborFinset _ _).mpr zv
    rw [pair] at us vs
    simp only [mem_insert,mem_singleton] at us vs
    rcases us with rfl|rfl <;> rcases vs with rfl|rfl <;> simp_all
  refine ⟨⟨s.val,t.val,fun v vc => tail ⟨v,vc⟩,?_,?_⟩⟩
  · intro u v ne
    by_cases both : J.Adj z u ∧ J.Adj z v
    · obtain ⟨q,hq,len,_⟩ := prescribed_between_low_neighbors z u v ne two others both.1 both.2
      let emb := (Embedding.induce (G:=G) (C:Set V)).toHom
      refine ⟨q.map emb,hq.map Subtype.val_injective,?_,?_⟩
      · rw [List.disjoint_left]
        intro w hit
        change w∈(q.map emb).support at hit
        rw [Walk.support_map] at hit
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hit
        exact h.outside _ v.property
      change q.support.length+1=Fintype.card C at len
      rw [Fintype.card_coe] at len
      change C.card-1≤(q.map emb).support.length
      rw [Walk.support_map,List.length_map]
      omega
    obtain ⟨q,hq⟩ := prescribed_avoiding_low_neighbors z u v ne dz others both
    exact weaken (route_of_induced_hamilton p C h.outside hq)
  intro u v ne good
  obtain ⟨q,hq⟩ := prescribed_avoiding_low_neighbors z u v ne dz others (fun both => good (special u v ne both.1 both.2))
  exact route_of_induced_hamilton p C h.outside hq
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] in
theorem near_match_with_omissions {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (r : ComponentRoutes p C) (W : Finset V) (outside : ∀v∈W,v∉p.support) (M : Finset (Fin p.support.length)) (nonempty : M.Nonempty)
    (f : M ↪ C) (edges : ∀i : M,G.Adj p.support[i.val.val] (f i).val) :
    W.card+(M.card+1)*C.card+M.card ≤ Fintype.card V+1 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : ℕ,M.card=j+1 := ⟨M.card-1,by have := card_pos.mpr nonempty; omega⟩
  let iso := M.orderIsoOfFin hj
  let mark := M.orderEmbOfFin hj
  let port := iso.toEquiv.toEmbedding.trans f
  let lift : C ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let assigned := port.trans lift
  have adj (i : Fin (j+1)) : G.Adj p.support[(mark i).val] (assigned i) := edges (iso i)
  have ne (i : Fin j) : port i.castSucc≠port i.succ := port.injective.ne (ne_of_lt i.castSucc_lt_succ)
  obtain ⟨w,q,hq,off,len⟩ := r.tails (port (Fin.last j)).val (port (Fin.last j)).property
  have after : ExteriorRoute p (port (Fin.last j)).val w C.card :=
    ⟨q.reverse,hq.reverse,by simpa using off,by simpa using len⟩
  have bound := exterior_order_one_exceptional_pair p h.path h.longest W outside mark assigned adj
    r.first r.second (fun i => r.short _ _ (ne i)) (fun i good => r.full _ _ (ne i) good)
    (r.tails (port 0).val (port 0).property) ⟨w,after⟩
  rw [hj]
  simp only [Nat.add_mul,Nat.one_mul] at bound ⊢
  omega
omit [Nontrivial V] in
theorem near_match_order {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (r : ComponentRoutes p C) (M : Finset (Fin p.support.length)) (nonempty : M.Nonempty)
    (f : M ↪ C) (edges : ∀i : M,G.Adj p.support[i.val.val] (f i).val) :
    (M.card+2)*C.card+M.card ≤ Fintype.card V+1 := by
  have bound := near_match_with_omissions h r C h.outside M nonempty f edges
  simp only [Nat.add_mul,Nat.one_mul] at bound ⊢
  omega
omit [Nontrivial V] in
theorem dense_component_size {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (r : ComponentRoutes p C) (many : 3 ≤ C.card) (upper : Fintype.card V≤5*k-5) (lo : 7 ≤ k)
    (conn : ∀cut : Finset V,cut.card<3 → (G.induce {z : V|z∉cut}).Connected) :
    C.card+2 ≤ k := by
  classical
  obtain ⟨x,xc,_⟩ := h.high
  obtain ⟨w,q,hq,_,len⟩ := r.tails x xc
  have longest := h.longest q hq
  rw [Walk.length_support] at len
  have smallP : 3 ≤ p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup h.path.support_nodup,Walk.length_support]
    omega
  obtain ⟨A,inP,wide,f,edge⟩ := matching_at_component_boundary p.support.toFinset C
    (disjoint_left.mpr (fun v vp vc => h.outside v vc (List.mem_toFinset.mp vp)))
    (fun v vc u out e => List.mem_toFinset.mpr (by by_contra miss; exact out (h.closed v vc u e miss)))
    smallP many conn
  obtain ⟨M,eq,eval⟩ := vertex_positions_equiv p A (fun v hv => List.mem_toFinset.mp (inP hv))
  have size : M.card=A.card := by simpa using Fintype.card_congr eq
  have bound := near_match_order h r M (card_pos.mp (by omega)) (eq.toEmbedding.trans f) (by
    intro i
    rw [eval]
    exact edge (eq i))
  have product := Nat.mul_le_mul_right C.card (show 5 ≤ M.card+2 by omega)
  omega
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem dense_exterior_census {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ}
    (h : Chosen p C k) (r : ComponentRoutes p C) (small : C.card+2 ≤ k)
    (lo : 7 ≤ k) (upper : Fintype.card V≤5*k-5)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (gap : p.support.length+(k+1)/2+1 < Fintype.card V) :
    let H := C.filter (fun v => k ≤ G.degree v)
    let s := k+1-C.card
    let E := p.support.toFinsetᶜ
    s < H.card ∧ E.card ≤ C.card+3 ∧ (∀v∈E, v∉C → G.degree v < k) ∧
    5*k-8 ≤ Fintype.card V ∧ Fintype.card V+1<(s+3)*C.card+s+1 := by
  classical
  let H := C.filter (fun v => k ≤ G.degree v)
  let m := C.card
  let s := k+1-m
  let E := p.support.toFinsetᶜ
  change s < H.card ∧ E.card ≤ m+3 ∧ _ ∧ _ ∧ _
  have LH : (C \ H).card≤1 := card_le_one_iff.mpr (by
    intro u v hu hv
    have low {w : V} (hw : w∈C \ H) : G.degree w < k :=
      Nat.lt_of_not_ge (fun high => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,high⟩))
    exact uniqueLow _ _ (low hu) (low hv))
  have Hsub : H⊆C := filter_subset _ _
  have parts := card_sdiff_add_card_eq_card Hsub
  change (C \ H).card+H.card=m at parts
  obtain ⟨x,xc,xh⟩ := h.high
  have half := xh.trans (internal_half h xc xh (quota _) minimum uniqueLow)
  have lowQ : (G.neighborFinset x∩C).card < m := by
    have sub : G.neighborFinset x∩C ⊆ C.erase x := fun v hv => mem_erase.mpr
      ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1).ne.symm,(mem_inter.mp hv).2⟩
    have := card_le_card sub
    have := card_erase_add_one xc
    dsimp [m]; omega
  change m+2 ≤ k at small
  have sum : m+s=k+1 := by dsimp [s]; omega
  have many : s ≤ H.card := by omega
  have three : 3 ≤ s := by omega
  have pos : 5 ≤ m := by omega
  let links (v : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)
  have rows (v : V) (vh : v∈H) : s≤(links v).card := by
    have hv := mem_filter.mp vh
    have bound := Graph189DenseExteriorOrder.neighbors_on_path p C
      (fun x xc y e out => by by_contra miss; exact out (h.closed x xc y e miss)) hv.1
    change G.degree v+1 ≤ m+(links v).card at bound
    omega
  obtain ⟨M,count,f,edges⟩ := Graph189ExteriorAttachment.marks_of_many_neighbors p H s many rows
  let inc : H ↪ C := ⟨fun v => ⟨v.val,Hsub v.property⟩,fun u v eq => Subtype.ext (congrArg (fun q:C => q.val) eq)⟩
  have off (v : V) (ve : v∈E) : v∉p.support := fun on => (mem_compl.mp ve) (List.mem_toFinset.mpr on)
  have need := near_match_with_omissions h r E off M (card_pos.mp (by omega)) (f.trans inc) edges
  rw [count] at need
  change E.card+(s+1)*m+s ≤ Fintype.card V+1 at need
  have inE : C⊆E := fun v vc => mem_compl.mpr (fun on => h.outside _ vc (List.mem_toFinset.mp on))
  have CE : m ≤ E.card := card_le_card inE
  have arith : 5*k≤(s+2)*m+s+7 := by
    have prod' := Int.mul_nonneg (show 0≤(s:ℤ)-3 by omega) (show 0≤(m:ℤ)-4 by omega)
    zify at sum ⊢
    nlinarith only [sum,prod']
  have pack : E.card ≤ m+3 ∧ 5*k-8 ≤ Fintype.card V ∧ Fintype.card V+1<(s+3)*m+s+1 := by
    simp only [Nat.add_mul,Nat.one_mul] at need arith ⊢
    omega
  have spare := card_sdiff_add_card_eq_card inE
  have tiny : (E \ C).card≤3 := by change (E \ C).card+m=E.card at spare; omega
  have noExtra (v : V) (ve : v∈E) (vc : v∉C) : G.degree v < k := by
    by_contra! high
    have halfV := (high_exterior_half p h.path h.longest (off _ ve) (quota _) high minimum uniqueLow).2
    have sub : G.neighborFinset v \ p.support.toFinset ⊆ E \ C := by
      intro w hw
      have m := mem_sdiff.mp hw
      have adj := (G.mem_neighborFinset _ _).mp m.1
      exact mem_sdiff.mpr ⟨mem_compl.mpr m.2,fun wc => vc (h.closed w wc v adj.symm (off _ ve))⟩
    have := card_le_card sub
    omega
  refine ⟨?_,pack.1,noExtra,pack.2⟩
  by_contra! fail
  have all : E=C := by
    apply Subset.antisymm _ inE
    intro w we
    by_contra wc
    obtain ⟨v,vs⟩ := card_pos.mp (show 0<(C \ H).card by omega)
    have low : G.degree v < k := Nat.lt_of_not_ge (fun vh => (mem_sdiff.mp vs).2
      (mem_filter.mpr ⟨(mem_sdiff.mp vs).1,vh⟩))
    exact wc ((uniqueLow w v (noExtra w we wc) low).symm ▸ (mem_sdiff.mp vs).1)
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup h.path.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  rw [all] at total
  change p.support.length+m=Fintype.card V at total
  omega
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem common_contacts {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ}
    (h : Chosen p C k) (r : ComponentRoutes p C) {s : ℕ} (pos : 0 < s)
    (H : Finset V) (sub : H⊆C) (many : s < H.card)
    (rows : ∀v∈H,s≤((univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)).card)
    (upper : Fintype.card V+1<(s+3)*C.card+s+1) :
    ∃A : Finset (Fin p.support.length), A.card=s ∧
      (∀v∈H,∀i : Fin p.support.length, G.Adj p.support[i.val] v ↔ i∈A) ∧
      (∀v∈C,∀i : Fin p.support.length, G.Adj p.support[i.val] v → i∈A) := by
  classical
  let N (v : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)
  let A := H.biUnion N
  let inc : H ↪ C := ⟨fun v => ⟨v.val,sub v.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun v:C => v.val) eq)⟩
  have exclude (M : Finset (Fin p.support.length)) (size : M.card=s+1) (f : M ↪ C)
      (edge : ∀i : M,G.Adj p.support[i.val.val] (f i).val) : False := by
    have bound := near_match_order h r M (card_pos.mp (by omega)) f edge
    rw [size,show s+1+2=s+3 by omega] at bound
    omega
  have small : A.card ≤ s := by
    by_contra! wide
    obtain ⟨M,size,f,edge⟩ := Graph189ExteriorAttachment.extra_port p H s many rows wide
    exact exclude M size (f.trans inc) edge
  have incl (v : V) (vh : v∈H) : N v⊆A := fun i hi => mem_biUnion.mpr ⟨v,vh,hi⟩
  have same (v : V) (vh : v∈H) : N v=A :=
    eq_of_subset_of_card_le (incl v vh) (small.trans (rows v vh))
  obtain ⟨w,wh⟩ := card_pos.mp (show 0 < H.card by omega)
  have card : A.card=s := le_antisymm small ((rows w wh).trans (card_le_card (incl w wh)))
  have all (v : V) (vh : v∈H) (i : Fin p.support.length) : G.Adj p.support[i.val] v ↔ i∈A := by
    rw [←same v vh]; simp [N]
  refine ⟨A,card,all,?_⟩
  intro v vc i e
  by_contra out
  have vh : v∉H := fun hv => out ((all v hv i).mp e)
  obtain ⟨M,size,f,edge⟩ := Graph189ExteriorAttachment.marks_of_many_neighbors p H s many.le rows
  have ma : M⊆A := fun j hj => (all (f ⟨j,hj⟩).val (f ⟨j,hj⟩).property j).mp (edge ⟨j,hj⟩)
  have off : i∉M := fun mem => out (ma mem)
  let B := insert i M
  have rest (j : B) (ne : j.val≠i) : j.val∈M := (mem_insert.mp j.property).resolve_left ne
  let assign (j : B) : C := if eq : j.val=i then ⟨v,vc⟩ else inc (f ⟨j.val,rest j eq⟩)
  have inject : Function.Injective assign := by
    intro j l eq
    by_cases ji : j.val=i <;> by_cases li : l.val=i
    · exact Subtype.ext (ji.trans li.symm)
    · have vals := congrArg (fun t:C => t.val) eq
      simp only [assign,dif_pos ji,dif_neg li] at vals
      exact False.elim (vh (vals.symm ▸ (f ⟨l.val,rest l li⟩).property))
    · have vals := congrArg (fun t:C => t.val) eq
      simp only [assign,dif_neg ji,dif_pos li] at vals
      exact False.elim (vh (vals ▸ (f ⟨j.val,rest j ji⟩).property))
    · simp only [assign,dif_neg ji,dif_neg li] at eq
      exact Subtype.ext (congrArg (fun t:M => t.val) (f.injective (inc.injective eq)))
  apply exclude B (by simp [B,off,size]) ⟨assign,inject⟩
  intro j
  by_cases eq : j.val=i
  · change G.Adj p.support[j.val.val] (assign j).val
    simpa [assign,eq] using e
  change G.Adj p.support[j.val.val] (assign j).val
  simp only [assign,dif_neg eq]
  exact edge ⟨j.val,rest j eq⟩
end Graph189ExteriorLeaf
end
