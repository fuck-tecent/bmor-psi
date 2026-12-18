import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source015

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
namespace Graph189CompletionLinked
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
theorem minimum_fixed (w : V) (minw : G.degree w=G.minDegree) {z : V}
    (C : (completeAt G w).Walk z z) (hc : C.IsCycle)
    (maximal : ∀ v (R : (completeAt G w).Walk v v), R.IsCycle → R.length ≤ C.length)
    (notTrace : ¬Traceable G)
    (notH : ¬∃ a b, ∃ p : (G.induce {x : V | x ≠ w}).Walk a b, p.IsHamiltonian)
    (cap : EvenBoundRight G)
    {l : ℕ} (three : 3 ≤ l) (ratio : 3*l ≤ G.secondSmallestDegree+2)
    (low : 2*l+2 ≤ G.secondSmallestDegree) (gap : 6 ≤ G.secondSmallestDegree) :
    Graph189LinkedExterior.Linked ((completeAt G w).induce {t : V | t∉C.support}) l := by
  have h (a : {x : V | x ≠ w}) : G.secondSmallestDegree ≤ G.degree a.val := by
    rcases degree_pair (G:=G) a.val w a.property with high|high
    · exact high
    · rw [minw] at high
      exact high.trans (G.minDegree_le_degree a.val)
  apply completion w C hc maximal cap h three ratio low (by omega)
  intro u v p hp longest
  exact minimum_deletion_exterior_edge w minw p hp longest notTrace notH (by omega) cap
theorem minimum (w : V) (minw : G.degree w=G.minDegree) {z : V}
    (C : (completeAt G w).Walk z z) (hc : C.IsCycle)
    (maximal : ∀ v (R : (completeAt G w).Walk v v), R.IsCycle → R.length ≤ C.length)
    (notTrace : ¬Traceable G)
    (notH : ¬∃ a b, ∃ p : (G.induce {x : V | x ≠ w}).Walk a b, p.IsHamiltonian)
    (cap : EvenBoundRight G)
    {s : ℕ} (hs : 5 ≤ s) (hk : 26 ≤ G.secondSmallestDegree) (ratio : 3*s < G.secondSmallestDegree) :
    Graph189LinkedExterior.Linked ((completeAt G w).induce {t : V | t∉C.support}) s := by
  exact minimum_fixed w minw C hc maximal notTrace notH cap (by omega) (by omega) (by omega) (by omega)
theorem minimum_lift (w : V) (minw : G.degree w=G.minDegree) {z : V}
    (C : (completeAt G w).Walk z z) (hc : C.IsCycle)
    (maximal : ∀ v (R : (completeAt G w).Walk v v), R.IsCycle → R.length ≤ C.length)
    (notTrace : ¬Traceable G)
    (notH : ¬∃ a b, ∃ p : (G.induce {x : V | x ≠ w}).Walk a b, p.IsHamiltonian)
    (cap : EvenBoundRight G)
    {s : ℕ} (hs : 5 ≤ s) (hk : 26 ≤ G.secondSmallestDegree) (ratio : 3*s < G.secondSmallestDegree) :
    Graph189LinkedExterior.Linked ((completeAt G w).induce {t : V | t∉C.support}) (s+1) := by
  exact minimum_fixed w minw C hc maximal notTrace notH cap (by omega) (by omega) (by omega) (by omega)
theorem critical (w : V) {z : V}
    (C : (completeAt G w).Walk z z) (hc : C.IsCycle)
    (maximal : ∀ v (R : (completeAt G w).Walk v v), R.IsCycle → R.length ≤ C.length)
    (notTrace : ¬Traceable G)
    (cap : EvenBoundRight G)
    {s : ℕ} (hs : 5 ≤ s) (hk : 26 ≤ G.secondSmallestDegree) (ratio : 3*s < G.secondSmallestDegree)
    (enough : G.secondSmallestDegree+2*s+2≤2*G.minDegree) :
    Graph189LinkedExterior.Linked ((completeAt G w).induce {t : V | t∉C.support}) (s+1) := by
  have md (a : {x : V | x ≠ w}) : G.minDegree ≤ G.degree a.val := G.minDegree_le_degree a.val
  apply completion w C hc maximal cap md (by omega) (by omega) (by omega) (by omega)
  intro u v p hp longest
  have half (a : V) : G.secondSmallestDegree < 2*G.degree a := by
    have := G.minDegree_le_degree a
    omega
  have paths := high_min_all_paths_gap notTrace (by omega) cap half
  have missing := deletion_gap w p hp paths
  by_contra! independent
  have small := independent_omits_at_most_two w p hp longest independent (by omega) cap
  omega
end Graph189CompletionLinked
end

section
namespace Graph189ConeLinkedOrder
open SimpleGraph Finset Graph189ExteriorDegreeCycle Graph189UniversalCycle
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem order (K : SimpleGraph V) [DecidableRel K.Adj] (r : V) {l d : ℕ}
    (two : 2 ≤ l) (lower : l ≤ d) (minimum : d ≤ K.minDegree) (conn : l ≤ K.vertexConnectivity)
    (witness : ∀ a, ∀ C : K.Walk a a, C.IsCycle →
       (∀ v (R : K.Walk v v), R.IsCycle → R.length ≤ C.length) →
       Graph189LinkedExterior.Linked (K.induce {v : V | v∉C.support}) l) :
    (l+1)*(d-l+2)-1 ≤ Fintype.card V := by
  classical
  obtain ⟨u,R,hR,_⟩ := cycle_of_degree (G:=K) r (d:=2) (by decide)
    (fun v => two.trans (lower.trans (minimum.trans (K.minDegree_le_degree v))))
  obtain ⟨a,C,hC,longest⟩ := exists_longest_cycle K ⟨u,R,hR⟩
  have h := OMA.BondyK.graph189_order_of_linked (by omega : 1 ≤ l) (lower.trans minimum)
    (fun T small => Graph189CutSides.connected_after_smaller_deletion T (small.trans_le conn))
    C hC longest (witness a C hC longest)
  have monotone := Nat.mul_le_mul_left (l+1)
    (show d-l+2 ≤ K.minDegree-l+2 by omega)
  omega
theorem minimum (w : V) (minw : G.degree w=G.minDegree)
    (notTrace : ¬Traceable G)
    (notH : ¬∃ a b, ∃ p : (G.induce {x : V | x≠w}).Walk a b,p.IsHamiltonian)
    (cap : EvenBoundRight G)
    (hs : 5 ≤ G.vertexConnectivity) (hk : 26 ≤ G.secondSmallestDegree)
    (ratio : 3*G.vertexConnectivity < G.secondSmallestDegree)
    {l : ℕ} (which : l=G.vertexConnectivity ∨ l=G.vertexConnectivity+1)
    (conn : l≤(completeAt G w).vertexConnectivity) :
    (l+1)*(G.secondSmallestDegree-l+2)-1 ≤ Fintype.card V := by
  apply order (completeAt G w) w (by rcases which with eq|eq <;> omega)
    (by rcases which with eq|eq <;> omega) (secondDegree_le_completeAt_minDegree (G:=G) w minw) conn
  intro a C hc longest
  rcases which with eq|eq
  · subst l
    exact Graph189CompletionLinked.minimum w minw C hc longest notTrace notH cap hs hk ratio
  · subst l
    exact Graph189CompletionLinked.minimum_lift w minw C hc longest notTrace notH cap hs hk ratio
theorem critical (notTrace : ¬Traceable G)
    (cap : EvenBoundRight G)
    (hs : 5 ≤ G.vertexConnectivity) (hk : 26 ≤ G.secondSmallestDegree)
    (ratio : 3*G.vertexConnectivity < G.secondSmallestDegree)
    (room : G.vertexConnectivity < Fintype.card V-1)
    (critical : 3*G.vertexConnectivity<2*(G.minDegree+1))
    (enough : G.secondSmallestDegree+2*G.vertexConnectivity+2≤2*G.minDegree) :
    (G.vertexConnectivity+2)*(G.minDegree-(G.vertexConnectivity+1)+2)-1 ≤ Fintype.card V := by
  classical
  obtain ⟨w,conn⟩ := Graph189CriticalConnectivity.exists_completion room critical
  apply order (completeAt G w) w (l:=G.vertexConnectivity+1) (by omega) (by omega)
    (minDegree_le_completeAt (G:=G) w) conn
  exact fun _ C hc max => Graph189CompletionLinked.critical w C hc max notTrace cap hs hk ratio enough
end Graph189ConeLinkedOrder
end

section
namespace Graph189NearViaLinked
open Finset SimpleGraph Graph189EffectiveDeficit Graph189ExteriorDegreeCycle Graph189UniversalCycle
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem signed_order {l f n : ℕ} (lf : l ≤ f)
    (h : (l+1)*(f-l+2)-1 ≤ n) : ((l:ℤ)+1)*((f:ℤ)-l+2)-1 ≤ n := by
  have raw : (l+1)*(f-l+2) ≤ n+1 := by omega
  have cast : ((l:ℤ)+1)*((↑(f-l) : ℤ)+2)≤(n:ℤ)+1 := by exact_mod_cast raw
  rw [Nat.cast_sub lf] at cast
  omega
theorem traceable_or_minimum_deletion (hc : G.Connected)
    (cap : MaxEvenBound G)
    (hs : 5 ≤ G.vertexConnectivity) (hk : 26 ≤ G.secondSmallestDegree)
    (ratio : 3*G.vertexConnectivity < G.secondSmallestDegree)
    :
    (Traceable G) ∨
    ∃ z : V, G.degree z=G.minDegree ∧
      ∃ a b, ∃ p : (G.induce {v : V | v≠z}).Walk a b, p.IsHamiltonian := by
  classical
  let s := G.vertexConnectivity
  let k := G.secondSmallestDegree
  let f := G.minDegree
  let n := Fintype.card V
  let d := effectiveDeficit G
  have hsN : 5 ≤ s := hs
  have hkN : 26 ≤ k := hk
  have sr : 3*s < k := ratio
  obtain ⟨w,wm⟩ := G.exists_minimal_degree_vertex
  have minw : G.degree w=G.minDegree := wm.symm
  have maxk := (secondDegree_le_completeAt_minDegree (G:=G) w minw).trans
    ((completeAt G w).minDegree_le_degree w)
  rw [completeAt_degree_self] at maxk
  have room : s < n-1 := by change k ≤ n-1 at maxk; omega
  have deletion (z : V) : (G.induce {v : V | v≠z}).Connected := by
    have equal : {v : V | v∉({z} : Finset V)} = {v : V | v≠z} := by
      ext v
      simp only [Set.mem_ofPred_eq,Finset.mem_singleton]
    rw [← equal]
    exact Graph189CutSides.connected_after_smaller_deletion (G:=G) ({z} : Finset V)
      (by simp; omega : ({z} : Finset V).card < G.vertexConnectivity)
  have point (v : V) : G.distEven v ≤ k+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    change _≤1+k at h
    omega
  by_cases trace : Traceable G
  · exact Or.inl trace
  by_cases H : ∃ a b, ∃ p : (G.induce {v : V | v≠w}).Walk a b, p.IsHamiltonian
  · exact Or.inr ⟨w,minw,H⟩
  left
  apply Graph189StructuralConclusion.traceable_of_structural_lower_bounds hc cap deletion hs hk ratio
  · have h := Graph189ConeLinkedOrder.minimum w minw trace H point hs hk ratio (Or.inl rfl)
        (completeAt_connectivity (G:=G) w)
    exact signed_order (by change s ≤ k; omega) h
  · change 3*(s:ℤ)<2*((k:ℤ)-d-1) → 2*(s:ℤ)≤(k:ℤ)-2*d-2 →
        4*(n:ℤ)<(k:ℤ)*(k-1) → ((s:ℤ)+2)*((k:ℤ)-d-s+1)-1 ≤ n
    intro critical enough _
    by_cases matchLow : (k:ℤ)-d ≤ f
    · have c : 3*G.vertexConnectivity<2*(G.minDegree+1) := by change 3*s<2*(f+1); omega
      have e : G.secondSmallestDegree+2*G.vertexConnectivity+2≤2*G.minDegree := by
        change k+2*s+2≤2*f; omega
      have h := Graph189ConeLinkedOrder.critical trace point hs hk ratio room c e
      have lifted := signed_order (by change s+1 ≤ f; omega) h
      change ((↑(s+1) : ℤ)+1)*((f:ℤ)-↑(s+1)+2)-1 ≤ n at lifted
      push_cast at lifted
      have cmp := mul_le_mul_of_nonneg_left matchLow (show 0≤(s:ℤ)+2 by positivity)
      nlinarith only [lifted,cmp]
    · have low : f < k := by omega
      have absent : ¬carriesLow G := by
        intro witness
        have hd : d=k-f := by simp [d,effectiveDeficit,witness,k,f]
        omega
      have dz : d=0 := by simp [d,effectiveDeficit,absent]
      have free (T : Finset V) (sz : T.card=G.vertexConnectivity) (wt : w∈T) :
          (G.induce {v : V | v∉T}).Connected := by
        by_contra bad
        have survives : ∃ v, v∉T := by
          by_contra! all
          have eq := eq_univ_iff_forall.mpr all
          rw [eq,card_univ] at sz
          change s < n-1 at room
          change n=s at sz
          omega
        obtain ⟨A,B,sides⟩ := Graph189CutSides.exists_cutSides_of_disconnected T survives bad
        exact absent ⟨A,B,T,w,sides,sz,wt,by rw [minw]; exact low⟩
      have conn := completeAt_connectivity_add_one w room free
      have h := Graph189ConeLinkedOrder.minimum w minw trace H point hs hk ratio (Or.inr rfl) conn
      have lifted := signed_order (by change s+1 ≤ k; omega) h
      change ((↑(s+1) : ℤ)+1)*((k:ℤ)-↑(s+1)+2)-1 ≤ n at lifted
      push_cast at lifted
      rw [dz]
      push_cast
      nlinarith only [lifted]
end Graph189NearViaLinked
end

section
open SimpleGraph Finset Graph189ExteriorDegreeCycle Graph189UniversalCycle
namespace Graph189Structural
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (hc : G.Connected)
    (cap : MaxEvenBound G)
    (hs : 5 ≤ G.vertexConnectivity) (hk : 26 ≤ G.secondSmallestDegree)
    (ratio : 3*G.vertexConnectivity < G.secondSmallestDegree)
    :
    Traceable G := by
  rcases Graph189NearViaLinked.traceable_or_minimum_deletion hc cap hs hk ratio with done|near
  · exact done
  · obtain ⟨z,least,x,y,q,hq⟩ := near
    apply Graph189RootedSplice.traceable_of_near_spanning hc cap _ hs hk ratio z least q hq
    intro v
    have equal : {u : V | u∉({v} : Finset V)} = {u : V | u≠v} := by
      ext u
      simp
    rw [←equal]
    exact Graph189CutSides.connected_after_smaller_deletion (G:=G) ({v} : Finset V)
      (by simp; omega : ({v} : Finset V).card < G.vertexConnectivity)
end Graph189Structural
end

section
namespace Graph189ThirdConnectivity
open SimpleGraph Finset Graph189ExteriorDegreeCycle Graph189UniversalCycle
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (hc : G.Connected)
    (cap : MaxEvenBound G)
    (hk : 19 ≤ G.secondSmallestDegree) (high : G.secondSmallestDegree≤3*G.vertexConnectivity) :
    Traceable G := by
  classical
  by_contra fail
  let k := G.secondSmallestDegree
  let l := (k+2)/3
  let n := Fintype.card V
  change 19 ≤ k at hk
  change k≤3*G.vertexConnectivity at high
  have ll : k≤3*l := by dsimp [l]; omega
  have lu : 3*l ≤ k+2 := by dsimp [l]; omega
  have lc : l ≤ G.vertexConnectivity := by omega
  have point (w : V) : G.distEven w ≤ G.secondSmallestDegree+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ w))).trans cap
    omega
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have least : G.degree z=G.minDegree := hz.symm
  have order : (l+1)*(k-l+2)-1 ≤ n := by
    by_cases near : ∃ a b, ∃ p : (G.induce {w : V | w≠z}).Walk a b,p.IsHamiltonian
    · obtain ⟨a,b,p,hp⟩ := near
      obtain ⟨x,y,q,hq,on,maximal⟩ := Graph189RootedSplice.exists_longest_containing G z
      have sd : G.vertexConnectivity ≤ G.degree z := Graph189RootedSplice.connectivity_le_degree z
      obtain ⟨du,_,bound⟩ := Graph189RootedSplice.rooted_matching_cone_order hc z least
        (by omega) (by change 5 ≤ k; omega) fail point p hp q hq on maximal
      exact bound l (lc.trans (sd.trans du))
    · apply Graph189ConeLinkedOrder.order (completeAt G z) z (by omega : 2 ≤ l) (by omega : l ≤ k)
        (secondDegree_le_completeAt_minDegree (G:=G) z least) (lc.trans (completeAt_connectivity z))
      intro a C hC longest
      exact Graph189CompletionLinked.minimum_fixed z least C hC longest fail near point
        (by omega : 3 ≤ l) lu (by omega : 2*l+2 ≤ k) (by omega : 6 ≤ k)
  have zord : ((l:ℤ)+1)*((k:ℤ)-l+2)-1 ≤ n := by
    have b : (l+1)*(k-l+2) ≤ n+1 := by omega
    have c : ((l:ℤ)+1)*((↑(k-l) : ℤ)+2)≤(n:ℤ)+1 := by exact_mod_cast b
    rw [Nat.cast_sub (by omega : l ≤ k)] at c
    omega
  have degree : (19:ℤ) ≤ k := by exact_mod_cast hk
  have llZ : (k:ℤ)≤3*l := by exact_mod_cast ll
  have luZ : 3*(l:ℤ) ≤ k+2 := by exact_mod_cast lu
  have strong := Graph189ThirdWidth.room_at_third degree llZ luZ zord
  have har : 4*k+2 ≤ n := by exact_mod_cast strong
  obtain ⟨e0,e2,_,lo,hi⟩ := Graph189ActualScalarWidth.bounds hc cap fail har
  exact Graph189ThirdWidth.impossible_at_third degree llZ luZ zord e0 e2 lo hi
end Graph189ThirdConnectivity
end

section
namespace Graph189LargeDegree
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (hc : G.Connected)
    (cap : MaxEvenBound G)
    (high : 26 ≤ G.secondSmallestDegree) (connected : 5 ≤ G.vertexConnectivity) :
    Traceable G := by
  rcases lt_or_ge (3*G.vertexConnectivity) G.secondSmallestDegree with low|large
  · exact Graph189Structural.traceable hc cap connected high low
  · exact Graph189ThirdConnectivity.traceable hc cap (by omega) large
end Graph189LargeDegree
end

section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189FiveConnectivity
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem low_width {n e w : ℤ} (lower : 139 ≤ n) (ep : 0 ≤ e) (em : e≤47)
    (ore : n≤76+25*e) (width : 2*(n-50)+25*e≤26*w)
    (budget : w*(n-50-e-2)≤25*(25+e)) : False := by
  have wp : 0 ≤ w := by omega
  have cap := (mul_le_mul_of_nonneg_left (by omega : 139-50-e-2 ≤ n-50-e-2) wp).trans budget
  have wit : 2*(139-50)+25*e≤26*w := by omega
  interval_cases e <;> omega
theorem traceable_low (hc : G.Connected)
    (cap : MaxEvenBound G)
    (k25 : G.secondSmallestDegree=25) (five : G.vertexConnectivity=5)
    (S : Finset V) (size : S.card=G.vertexConnectivity)
    (cut : ¬(G.induce {u : V | u∉S}).Connected)
    {z : V} (inside : z∈S) (low : G.degree z < G.secondSmallestDegree) :
    ∃a b, ∃p : G.Walk a b,p.IsHamiltonian := by
  classical
  by_contra bad
  have upper (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using upper v
  have base := Graph189RotationLinked.base_order bad point (l:=5) (by decide) five.ge (by omega)
  rw [k25] at base
  have remain : ∃v,v∉S := by
    by_contra! full
    rw [eq_univ_iff_forall.mpr full,card_univ] at size
    omega
  obtain ⟨A,B,sides⟩ := Graph189CutSides.exists_cutSides_of_disconnected S remain cut
  have smaller (T : Finset V) (ht : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (ht.trans_eq size)
  obtain ⟨_,_,_,_,_,_,r,_,_,rs,_,debit⟩ := sides.low_cut_deficit hc smaller upper inside low
  rw [k25] at debit
  have degree : G.degree z=24 := by omega
  have minimum : G.minDegree=24 := by
    obtain ⟨w,hw⟩ := G.exists_minimal_degree_vertex
    by_cases same : z=w
    · rwa [←same,degree] at hw
    rcases degree_pair (G:=G) z w same with h|h
    · omega
    have := G.minDegree_le_degree z
    omega
  have lower := Graph189ArbitraryHalfExterior.critical_bondy_order bad point
    (by omega) (by omega) (by omega) (by omega)
  rw [five,minimum] at lower
  have ceiling := Graph189ThirdLayerDegreeCeiling.max_degree hc cap (by omega)
  rw [k25] at ceiling
  obtain ⟨ep,_,ore,wide,budget⟩ := Graph189ActualScalarWidth.bounds hc cap bad (by omega)
  rw [k25] at ep ore wide budget
  apply low_width (n:=(Fintype.card V : ℤ)) (e:=((G.maxDegree-25 : ℕ):ℤ))
    (w:=(Graph189RootWidth.width (Fintype.card V) 25 G.maxDegree : ℤ))
    (by omega) ep (by omega)
  · norm_num at ore ⊢; exact ore
  · norm_num at wide ⊢; exact wide
  · norm_num at budget ⊢; exact budget
theorem traceable_ge25 (hc : G.Connected)
    (cap : MaxEvenBound G)
    (large : 25 ≤ G.secondSmallestDegree) (conn : 5 ≤ G.vertexConnectivity) :
    ∃a b, ∃p : G.Walk a b,p.IsHamiltonian := by
  by_cases big : 26 ≤ G.secondSmallestDegree
  · exact Graph189LargeDegree.traceable hc cap big conn
  have k25 : G.secondSmallestDegree=25 := by omega
  by_cases six : 6 ≤ G.vertexConnectivity
  · exact Graph189HighConnectivityQuarter.traceable_six hc cap (by omega) (by omega) six
  have five : G.vertexConnectivity=5 := by omega
  by_contra bad
  have lifted := Graph189OnePortCover.additional_index_of_exclusion hc cap (by omega) (by omega)
    (fun S size cut z zin low => traceable_low hc cap k25 five S size cut zin low) bad
  rw [five,k25] at lifted
  obtain ⟨ep,em,_,width,budget⟩ := Graph189ActualScalarWidth.bounds hc cap bad (by omega)
  rw [k25] at ep em width budget
  exact Graph189SixIndexOrder.impossible (k:=25) (by decide) (by decide)
    (by omega : 7*((25:ℤ)-4)-1≤(Fintype.card V:ℤ)) ep em width budget
end Graph189FiveConnectivity
end

section
open Finset SimpleGraph Graph189UniversalCycle
namespace Graph189FiveConnectivity
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem no_width {k n e w : ℤ} (left : 18 ≤ k) (right : k≤24)
    (ord : 7*k-30 ≤ n) (ep : 0 ≤ e) (em : e+3≤2*k)
    (ore : n≤3*k+1+k*e) (width : 2*(n-2*k)+k*e≤(k+1)*w)
    (budget : w*(n-2*k-e-2) ≤ k*(k+e)) : False := by
  have wp : 0 ≤ w := by
    by_contra! neg
    have := mul_neg_of_pos_of_neg (by omega : 0 < k+1) neg
    have := mul_nonneg (by omega : 0 ≤ k) ep
    omega
  let b := 7*k-30
  have reduced := (mul_le_mul_of_nonneg_left (by dsimp [b]; omega : b-2*k-e-2 ≤ n-2*k-e-2) wp).trans budget
  have witness : 2*(b-2*k)+k*e≤(k+1)*w := by dsimp [b]; omega
  have base : b≤3*k+1+k*e := ord.trans ore
  dsimp [b] at reduced witness base
  clear ord width budget ore b n
  have emax : e≤45 := by omega
  interval_cases k <;> norm_num at em reduced witness base <;> interval_cases e <;> omega
theorem lower_five (hc : G.Connected)
    (cap : MaxEvenBound G)
    (five : G.vertexConnectivity=5) (range : 18 ≤ G.secondSmallestDegree)
    (bad : ¬∃ x y, ∃p : G.Walk x y,p.IsHamiltonian) :
    7*G.secondSmallestDegree ≤ Fintype.card V+30 := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  change 18 ≤ k at range
  change 7*k ≤ n+30
  have upper (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using upper v
  have floor := Graph189RotationLinked.base_order bad point (l:=5) (by decide) five.ge (by change 11 ≤ k; omega)
  change 6*(k-5+2) ≤ n+1 at floor
  have room : G.vertexConnectivity < Fintype.card V-1 := by change _ < n-1; omega
  obtain ⟨z,least⟩ := G.exists_minimal_degree_vertex
  have degree := Graph189CutSides.connectivity_le_degree (G:=G) z
  have weighted (gap : k ≤ G.minDegree+4) : 6*k+G.minDegree < n+30 := by
    have h := Graph189WeightedCriticalOrder.order bad point (by omega)
      (by change 2*G.vertexConnectivity+5 ≤ k; omega) room (by omega)
      (by change k+6≤2*G.minDegree; omega)
    rwa [five] at h
  by_cases high : k ≤ G.minDegree+1
  · have h := weighted (by omega)
    omega
  by_cases free : ∀T : Finset V,T.card=G.vertexConnectivity → z∈T →
      (G.induce {v : V | v∉T}).Connected
  · have conn := completeAt_connectivity_add_one z room free
    have del : ¬∃ a b, ∃p : (G.induce {v : V | v≠z}).Walk a b,p.IsHamiltonian := by
      rintro ⟨a,b,p,hp⟩
      exact bad (Graph189RootedSplice.traceable_of_hamiltonian_minimum_deletion_unrestricted
        hc z least.symm (by omega) (by change 5 ≤ k; omega) point p hp)
    have bound := Graph189RotationLinked.minimum_order z least.symm bad del point (l:=6) (by decide)
      (by rwa [five] at conn) (by change 13 ≤ k; omega)
    change 7*(k-6+2)-1 ≤ n at bound
    omega
  push Not at free
  obtain ⟨S,size,inside,cut⟩ := free
  have remain : ∃v,v∉S := by
    by_contra! full
    rw [eq_univ_iff_forall.mpr full,card_univ] at size
    change n=G.vertexConnectivity at size
    omega
  obtain ⟨A,B,sides⟩ := Graph189CutSides.exists_cutSides_of_disconnected S remain cut
  have smaller (T : Finset V) (h : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_eq size)
  obtain ⟨r,rs,deficit,debit⟩ :=
    sides.strict_low_cut hc smaller upper inside (by change G.degree z < k; omega)
  change k-G.degree z+1 ≤ r at deficit
  change n+k*(k-G.degree z)<2*k+(k+1)*r at debit
  have low := weighted (by omega)
  have maximum := Nat.mul_le_mul_left (k+1) (by omega : r≤5)
  have gap := Nat.mul_le_mul_left (k-1) (show 2 ≤ k-G.degree z by omega)
  have identity : k*(k-G.degree z)=(k-1)*(k-G.degree z)+(k-G.degree z) := by
    calc
      _ = (k-1+1)*(k-G.degree z) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ = _ := by ring
  omega
theorem traceable_ge18 (hc : G.Connected)
    (cap : MaxEvenBound G)
    (range : 18 ≤ G.secondSmallestDegree) (conn : 5 ≤ G.vertexConnectivity) :
    ∃a b, ∃p : G.Walk a b,p.IsHamiltonian := by
  by_cases big : 25 ≤ G.secondSmallestDegree
  · exact traceable_ge25 hc cap big conn
  by_cases six : 6 ≤ G.vertexConnectivity
  · by_cases start : 19 ≤ G.secondSmallestDegree
    · exact Graph189HighConnectivityQuarter.traceable_six hc cap start (by omega) six
    exact Graph189SevenIndexTraceable.traceable_sector hc cap (Or.inr ⟨rfl,by omega,by omega⟩) six
  by_contra bad
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  have ord := lower_five hc cap (by omega) range bad
  change 7*k ≤ n+30 at ord
  change 18 ≤ k at range
  change ¬25 ≤ k at big
  have ceiling := Graph189ThirdLayerDegreeCeiling.max_degree hc cap (by change 5*k+2 < n; omega)
  change G.maxDegree+3≤3*k at ceiling
  obtain ⟨ep,_,ore,width,budget⟩ := Graph189ActualScalarWidth.bounds hc cap bad (by change 4*k+2 ≤ n; omega)
  exact no_width (k:=(k:ℤ)) (n:=(n:ℤ)) (by exact_mod_cast range) (by omega)
    (by omega) ep (by change ((G.maxDegree-k : ℕ):ℤ)+3≤2*(k:ℤ); omega) ore width budget
end Graph189FiveConnectivity
end

section
open SimpleGraph Finset
namespace Graph189WidthSectors
def test (b k e : ℕ) : Bool :=
  let w := Graph189RootWidth.width b k (k+e)
  let L := b-(k+e)-k-2
  let t := (b-2*k+k)/(k+1)
  let m := min e (w+1-t)
  decide (w*L ≤ k*(k+e) ∧ (w-k)*L ≤ k*k ∧ b≤3*k+1+(k-2)*e ∧ (w-k)*L ≤ k*(2*k-e-1) ∧
    (m+t ≤ w+1 → 2*k+(k+1)*(t-1) < b → (k*w+m*t)*L ≤ k*(k*(k+e))))
def clearAt (b k : ℕ) : Bool :=
  (List.range (2*k+1-(if 5*k+2 < b then 3 else 0))).all fun e => !(test b k e)
def base4 (k : ℕ) := 6*k-(if 24 ≤ k then 19 else 20)
def base5 (k : ℕ) := 7*k-31
def base6 (k : ℕ) := 7*k-29
theorem checked :
    ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30].all fun k => clearAt (base4 k) k)=true ∧
    ([15,16,17].all fun k => clearAt (base5 k) k)=true ∧
    ([14,15,16,17].all fun k => clearAt (base6 k) k)=true := by decide
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem exclude (hc : G.Connected)
    (cap : MaxEvenBound G)
    (bad : ¬∃ a b,∃p : G.Walk a b,p.IsHamiltonian)
    {b : ℕ} (ord : b ≤ Fintype.card V) (hk : 3 ≤ G.secondSmallestDegree)
    (table : clearAt b G.secondSmallestDegree=true) : False := by
  let k := G.secondSmallestDegree
  let e := G.maxDegree-k
  have fit := Graph189MatchedFloor.necessary hc cap bad ord hk
  change Graph189MatchedFloor.Fits b k e at fit
  obtain ⟨first,second,ore,_⟩ := fit
  have w := (Graph189MatchedRootWidth.width_admissible b k (k+e)).1
  have v := (Nat.mul_le_mul_right (b-(k+e)-k-2) w).trans first
  have v' := (Nat.mul_le_mul_right (b-(k+e)-k-2) (Nat.sub_le_sub_right w k)).trans second
  have oreN : b≤3*k+1+(k-2)*e := by
    have h : ((k-2:ℕ):ℤ)=(k:ℤ)-2 := by change 3 ≤ k at hk; omega
    exact_mod_cast (show (b:ℤ)≤3*(k:ℤ)+1+((k-2:ℕ):ℤ)*(e:ℤ) by rwa [h])
  have ke : k+e=G.maxDegree := by
    have low : k ≤ G.maxDegree := by
      obtain ⟨a,z,ne⟩ := exists_pair_ne V
      rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a z ne with h|h
      · exact h.trans (G.degree_le_maxDegree a)
      · exact h.trans (G.degree_le_maxDegree z)
    dsimp [e]; omega
  let W := Graph189RootWidth.width b k (k+e)
  let t := (b-2*k+k)/(k+1)
  let m := min e (W+1-t)
  have paid (fit : m+t ≤ W+1) (floor : 2*k+(k+1)*(t-1) < b) :
      (k*W+m*t)*(b-(k+e)-k-2) ≤ k*(k*(k+e)) := by
    have result := Graph189PaidRootWidth.bound hc cap ord (w:=W) (by dsimp [W]; rw [ke])
      fit (min_le_left e _) floor
    rw [ke]
    exact result
  have limit := Graph189MatchedFloor.column hc cap ord
  change (Graph189RootWidth.width b k G.maxDegree-k)*(b-G.maxDegree-k-2) ≤ k*(2*k-e-1) at limit
  have testYes : test b k e=true := decide_eq_true ⟨v,v',oreN,by rwa [ke],paid⟩
  have lim := Graph189DegreeCeiling.maxDegree_le_three_mul_secondSmallestDegree hc
    (fun v => (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap)
  have idx : e<2*k+1-(if 5*k+2 < b then 3 else 0) := by
    dsimp only [e]
    change G.maxDegree≤3*k at lim
    split_ifs with big
    · have h := Graph189ThirdLayerDegreeCeiling.max_degree hc cap (big.trans_le ord)
      change G.maxDegree+3≤3*k at h
      omega
    omega
  have no := List.all_eq_true.mp table e (List.mem_range.mpr idx)
  change (!test b k e)=true at no
  simp [testYes] at no
theorem four (hc : G.Connected)
    (cap : MaxEvenBound G)
    (conn : G.vertexConnectivity=4) (lo : 15 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤30) :
    ∃a b,∃p : G.Walk a b,p.IsHamiltonian := by
  by_contra bad
  let k := G.secondSmallestDegree
  have f := (Graph189FourFiveFloor.order hc cap bad (Or.inl ⟨conn,by omega⟩)).1 conn
  change 6*k ≤ Fintype.card V+20 ∧ _ at f
  have lower : base4 k ≤ Fintype.card V := by unfold base4; split_ifs with h <;> grind
  apply exclude hc cap bad lower (by omega)
  apply List.all_eq_true.mp checked.1 k
  change 15 ≤ k at lo
  change k≤30 at hi
  simp; omega
theorem five (hc : G.Connected)
    (cap : MaxEvenBound G)
    (conn : 5 ≤ G.vertexConnectivity) (lo : 15 ≤ G.secondSmallestDegree) :
    ∃a b,∃p : G.Walk a b,p.IsHamiltonian := by
  by_cases high : 18 ≤ G.secondSmallestDegree
  · exact Graph189FiveConnectivity.traceable_ge18 hc cap high conn
  by_contra bad
  let k := G.secondSmallestDegree
  change 15 ≤ k at lo
  change ¬18 ≤ k at high
  by_cases eq : G.vertexConnectivity=5
  · have f := (Graph189FourFiveFloor.order hc cap bad (Or.inr ⟨eq,lo⟩)).2 eq
    apply exclude hc cap bad (b:=base5 k) (by unfold base5; omega) (by change 3 ≤ k; omega)
    apply List.all_eq_true.mp checked.2.1 k
    simp; omega
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have f := Graph189RotationLinked.base_order bad point (l:=6) (by decide) (by omega) (by change 13 ≤ k; omega)
  change 7*(k-6+2) ≤ Fintype.card V+1 at f
  apply exclude hc cap bad (b:=base6 k) (by unfold base6; omega) (by change 3 ≤ k; omega)
  apply List.all_eq_true.mp checked.2.2 k
  simp; omega
end Graph189WidthSectors
end

section
open Finset SimpleGraph
namespace Graph189LastCliqueOrders
def possible (k e : ℕ) : Bool :=
  let b := 5*k-4
  let w := Graph189RootWidth.width b k (k+e)
  let L := b-(k+e)-k-2
  let t := (b-2*k+k)/(k+1)
  let m := min e (w+1-t)
  decide (Graph189MatchedFloor.Fits b k e ∧ (w-k)*L ≤ k*(2*k-e-1) ∧
    (m+t ≤ w+1 → 2*k+(k+1)*(t-1) < b → (k*w+m*t)*L ≤ k*(k*(k+e))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem table : (List.range 15).all (fun j =>
    let k := 7+j
    (List.range (2*k+1)).all (fun e => !possible k e))=true := by decide
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (hc : G.Connected)
    (cap : MaxEvenBound G)
    (lo : 7 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤21)
    (floor : 5*G.secondSmallestDegree-4 ≤ Fintype.card V) :
    ∃a b,∃p : G.Walk a b,p.IsHamiltonian := by
  by_contra bad
  let k := G.secondSmallestDegree
  let d := G.maxDegree
  let e := d-k
  let b := 5*k-4
  have dk : k ≤ d := by
    obtain ⟨v,z,vz⟩ := exists_pair_ne V
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) v z vz with h|h
    · exact h.trans (G.degree_le_maxDegree _)
    · exact h.trans (G.degree_le_maxDegree _)
  have ke : k+e=d := by dsimp [e]; omega
  have lim := Graph189DegreeCeiling.maxDegree_le_three_mul_secondSmallestDegree hc
    (fun v => (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap)
  change d≤3*k at lim
  change 7 ≤ k at lo
  change k≤21 at hi
  have row := List.all_eq_true.mp table (k-7) (List.mem_range.mpr (by omega))
  rw [show 7+(k-7)=k by omega] at row
  have no := List.all_eq_true.mp row e (List.mem_range.mpr (by dsimp [e]; omega))
  have fit := Graph189MatchedFloor.necessary hc cap bad floor (by omega : 3 ≤ k)
  have col := Graph189MatchedFloor.column hc cap floor
  let w := Graph189RootWidth.width b k (k+e)
  let t := (b-2*k+k)/(k+1)
  let m := min e (w+1-t)
  have paid (size : m+t ≤ w+1) (count : 2*k+(k+1)*(t-1) < b) :
      (k*w+m*t)*(b-(k+e)-k-2) ≤ k*(k*(k+e)) := by
    have h := Graph189PaidRootWidth.bound hc cap floor (w:=w) (by dsimp [w]; rw [ke])
      size (min_le_left e _) count
    rw [ke]
    exact h
  have column : (w-k)*(b-(k+e)-k-2) ≤ k*(2*k-e-1) := by
    dsimp only [w]; rw [ke]; exact col
  have yes : possible k e=true := decide_eq_true ⟨fit,column,paid⟩
  simp [yes] at no
end Graph189LastCliqueOrders
end

section
open SimpleGraph Finset OMA.BondyK
namespace Graph189BondyEquality
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {c d k : ℕ} {f : ℕ→V} {H D : Finset V}
structure Layout (G : SimpleGraph V) [DecidableRel G.Adj] (c k d : ℕ) (f : ℕ→V)
    (H : Finset V) (s : ℕ→ℕ) : Prop where
  sorted : ∀ i j, i < j → j ≤ k → s i < s j
  period : s k=s 0+c
  anchor_count : ((Finset.range k).image (fun j => f (s j))).card=k
  outside : ∀ x ∈ H, ∀ t, f t ≠ x
  size : H.card+k=d+1
  neighbors : ∀ x∈H, G.neighborFinset x=H.erase x ∪ (Finset.range k).image (fun j => f (s j))
  successors : ∀ j < k, G.degree (f (s j+1))=d
theorem separator_neighbors {v : V} (hD : Cy G c f) (hC : Comp G f H)
    (sub : D⊆H) {S : Finset V} (meet : Sep G D ((range c).image f) S)
    (outside : v∈D) (free : v∉S) (size : S.card=k)
    (low : ∀ x, d ≤ G.degree x) (count : H.card+k=d+1) :
    S⊆(range c).image f ∧ ∀ x∈H, G.neighborFinset x=H.erase x ∪S := by
  classical
  let T := (G.neighborFinset v) \ H
  have ts : T⊆S := by
    intro y hy
    obtain ⟨edge,off⟩ := mem_sdiff.mp hy
    have e := (G.mem_neighborFinset _ _).mp edge
    obtain ⟨i,hi⟩ := (hC.cl v (sub outside) y e).resolve_left off
    have m := hD.mem_cset i
    rw [hi] at m
    have path : ABP G D ((range c).image f) [v,y] :=
      ⟨by simpa using e.ne,by simp [e],⟨v,outside,rfl⟩,⟨y,m,rfl⟩⟩
    obtain ⟨x,hx,hS⟩ := meet _ path
    rcases (show x=v ∨ x=y by simpa using hx) with rfl|rfl
    · exact (free hS).elim
    · exact hS
  have cut : T=S := by
    apply eq_of_subset_of_card_le ts
    have subset : G.neighborFinset v ∩ H ⊆ H.erase v := by
      intro x hx
      obtain ⟨hv,hh⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hv).ne.symm,hh⟩
    have upper := card_le_card subset
    rw [card_erase_of_mem (sub outside)] at upper
    have part := card_sdiff_add_card_inter (G.neighborFinset v) H
    rw [G.card_neighborFinset_eq_degree] at part
    have positive := card_pos.mpr ⟨v,sub outside⟩
    have dv := low v
    change T.card+_= _ at part
    omega
  have ons : S⊆(range c).image f := by
    rw [←cut]
    intro y hy
    obtain ⟨edge,off⟩ := mem_sdiff.mp hy
    obtain ⟨i,hi⟩ := (hC.cl v (sub outside) y ((G.mem_neighborFinset _ _).mp edge)).resolve_left off
    exact hi ▸ hD.mem_cset i
  have apart : Disjoint H S := by
    apply Finset.disjoint_left.mpr
    intro y hy ys
    obtain ⟨i,_,eq⟩ := mem_image.mp (ons ys)
    exact hC.off y hy i eq
  refine ⟨ons,?_⟩
  intro x xH
  have inc : G.neighborFinset x⊆H.erase x∪S := by
    intro y hy
    have edge := (G.mem_neighborFinset _ _).mp hy
    by_cases inside : y∈H
    · exact mem_union_left _ (mem_erase.mpr ⟨edge.ne.symm,inside⟩)
    obtain ⟨i,eq⟩ := (hC.cl x xH y edge).resolve_left inside
    have on : y∈(range c).image f := eq ▸ hD.mem_cset i
    obtain ⟨X,nd,chain,members,first,last⟩ := hC.conn v (sub outside) x xH
    have absent : y∉X := fun m => inside (members y m)
    have path : ABP G D ((range c).image f) (X++[y]) := by
      refine ⟨List.nodup_append.mpr ⟨nd,by simp,?_⟩,List.isChain_append.mpr ⟨chain,by simp,?_⟩,
        ⟨v,outside,?_⟩,⟨y,on,?_⟩⟩
      · intro a ha b hb eq
        have be : b=y := by simpa using hb
        exact absent ((eq.trans be) ▸ ha)
      · intro a ha b hb
        have ax : x=a := by simpa [last] using ha
        have by' : y=b := by simpa using hb
        simpa only [ax,by'] using edge
      · simp [List.head?_append,first]
      · simp [List.getLast?_append]
    obtain ⟨q,hq,qs⟩ := meet _ path
    rcases List.mem_append.mp hq with qx|qy
    · exact (Finset.disjoint_left.mp apart (members q qx) qs).elim
    · have eq : q=y := by simpa using qy
      exact mem_union_right _ (eq ▸ qs)
  apply eq_of_subset_of_card_le inc
  rw [card_union_of_disjoint (apart.mono_left (erase_subset _ _)),card_erase_of_mem xH,
    size,G.card_neighborFinset_eq_degree]
  have := low x
  have positive := card_pos.mpr ⟨x,xH⟩
  omega
theorem linked_layout (hD : Cy G c f) (hC : Comp G f H) (hδ : ∀ x, d ≤ G.degree x)
    (hk : 1 ≤ k) (eqn : Fintype.card V+k*k=(k+1)*d+k+1) (hK : KSep G k)
    (hDH : D⊆H) (hDk : k+1 ≤ D.card)
    (hDl : ∀ x∈D, ∀ y∈D, x≠y → ∃ X, HP G D x y X ∧ k ≤ X.length) :
    ∃ s, Layout G c k d f H s := by
  set Cs := (Finset.range c).image f with hCs
  have hsepk := sep_ge hD hC hK hDH hDk
  have hHD : D.card ≤ H.card := Finset.card_le_card hDH
  have hk1 : k * (k - 1) + k = k * k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp; ring
  by_cases h : ∀ S : Finset V, (∀ l, ABP G D Cs l → ∃ x ∈ l, x ∈ S) → k + 1 ≤ S.card
  · obtain ⟨P, hP, hdisj⟩ := menger_trim D Cs (k + 1) h
    obtain ⟨s, hs, hsq, hatt, hph, -⟩ := ends_sorted hD hC hDH hDl (by omega) P hP hdisj
    have := succ_deg hD hC (q := k + 1) (by omega) hs hsq hatt
      (fun i hi j hj hij => by simpa using hph i hi j hj hij)
    have hsum : (k + 1) * d ≤ ∑ i ∈ Finset.range (k + 1), G.degree (f (s i + 1)) := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range (k + 1)) => hδ (f (s i + 1)))
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using this
    have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    exfalso
    nlinarith
  · push Not at h
    obtain ⟨S, hS, hSk⟩ := h
    have hSc : S.card = k := le_antisymm (by omega) (hsepk S hS)
    obtain ⟨P, hP, hdisj⟩ := menger_trim D Cs k (fun S' hS' => hsepk S' hS')
    obtain ⟨s, hs, hsq, hatt, hph, hend⟩ := ends_sorted hD hC hDH hDl hk P hP hdisj
    have hmeet : ∀ i, ∃ x ∈ P i, x ∈ S := fun i => hS _ (hP i).1
    choose σ hσP hσS using hmeet
    have σinj : Function.Injective σ := by
      intro i j hij; by_contra hne; exact hdisj i j hne _ (hσP i) (hij ▸ hσP j)
    have himg : Finset.univ.image σ = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hσS i
      · rw [Finset.card_image_of_injective _ σinj, hSc]; simp
    have onP : ∀ x ∈ S, ∃ i, x ∈ P i := by
      intro x hx; rw [← himg] at hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, hσP i⟩
    obtain ⟨v, hvD, hvS⟩ : ∃ v ∈ D, v ∉ S := by
      by_contra h'; push Not at h'
      have := Finset.card_le_card (show D ⊆ S from h'); omega
    have hvH := hDH hvD
    have hN : ∀ t, G.Adj v (f t) → ∃ j < k, f t = f (s j) := by
      intro t hvt
      have hl : ABP G D Cs [v, f t] := ⟨by simp; intro h; exact hC.off v hvH t h.symm,
        by simp [hvt], ⟨v, hvD, rfl⟩, ⟨f t, hD.mem_cset t, rfl⟩⟩
      obtain ⟨x, hx, hxS⟩ := hS _ hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd hxS hvS
      · obtain ⟨i, hi⟩ := onP _ hxS
        obtain ⟨j, hj, hjl⟩ := hend i
        refine ⟨j, hj, ?_⟩
        have hne : P i ≠ [] := by intro h; rw [h] at hi; simp at hi
        have hsplit := List.dropLast_append_getLast hne
        rw [← hsplit] at hi
        rcases List.mem_append.mp hi with h1 | h1
        · exact absurd (hD.mem_cset t) ((hP i).2.2 _ h1)
        · simp at h1
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at hjl
          simp at hjl; rw [h1, hjl]
    have hv := vert_deg hD hC hvH hN
    have hsd := succ_deg hD hC (q := k) hk hs hsq hatt
      (fun i hi j hj hij => (hph i hi j hj hij).mono (by omega))
    have hsum : k * d ≤ ∑ i ∈ Finset.range k, G.degree (f (s i + 1)) := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range k) => hδ (f (s i + 1)))
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using this
    have hvd := hδ v
    have size : H.card+k=d+1 := by nlinarith
    have succ (i : ℕ) (hi : i < k) : G.degree (f (s i+1))=d := by
      by_contra bad
      have str : (∑ _j ∈ Finset.range k, d) < ∑ j ∈ Finset.range k, G.degree (f (s j+1)) := by
        apply Finset.sum_lt_sum (fun j _ => hδ (f (s j+1)))
        exact ⟨i,mem_range.mpr hi,lt_of_le_of_ne (hδ _) (Ne.symm bad)⟩
      simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at str
      nlinarith
    obtain ⟨ons,all⟩ := separator_neighbors hD hC hDH hS hvD hvS hSc hδ size
    let A := (range k).image (fun i => f (s i))
    have con : S⊆A := by
      intro y ys
      obtain ⟨m,_,ym⟩ := mem_image.mp (ons ys)
      have vm : y∈G.neighborFinset v := by rw [all v hvH]; exact mem_union_right _ ys
      have e : G.Adj v (f m) := ym.symm ▸ (G.mem_neighborFinset _ _).mp vm
      obtain ⟨j,hj,eq⟩ := hN m e
      exact mem_image.mpr ⟨j,mem_range.mpr hj,eq.symm.trans ym⟩
    have bound : A.card ≤ k := (card_image_le).trans_eq (card_range k)
    have same := eq_of_subset_of_card_le con (by omega)
    refine ⟨s,hs,hsq,?_,hC.off,size,?_,succ⟩
    · exact (congrArg Finset.card same).symm.trans hSc
    · intro x hx
      exact (all x hx).trans (congrArg (fun T => H.erase x ∪T) same)
theorem equality_layout_of_linked
    (hk : 1 ≤ k) (kd : k ≤ d) (min : d ≤ G.minDegree)
    (order : Fintype.card V=(k+1)*(d-k+2)-1)
    (deletion : ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle)
    (longest : ∀ b (Q : G.Walk b b), Q.IsCycle → Q.length ≤ C.length)
    (linked : Graph189LinkedExterior.Linked (G.induce (offWalk C)) k) :
    ∃ H s, Layout G C.length k d (cyc C) H s := by
  classical
  have eqn : Fintype.card V+k*k=(k+1)*d+k+1 := by
    obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le kd
    rw [he,Nat.add_sub_cancel_left] at order
    rw [he]
    have pos : 1≤(k+1)*(e+2) := Nat.mul_pos (by omega) (by omega)
    have n : Fintype.card V+1=(k+1)*(e+2) := by omega
    nlinarith
  let L : Set ℕ := {m | ∃ b, ∃ q : G.Walk b b, q.IsCycle ∧ q.length=m}
  have mem : C.length∈L := ⟨a,C,hC,rfl⟩
  have upper : ∀ m∈L, m ≤ C.length := by
    rintro m ⟨b,q,hq,rfl⟩
    exact longest b q hq
  have hlong : C.length=G.circumference :=
    (le_csSup ⟨C.length,upper⟩ mem).antisymm (csSup_le ⟨_,mem⟩ upper)
  obtain ⟨D,size,paths⟩ := linked
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have hD := cy_of C hC hlong
  have hsupp := mem_support_cyc C hC
  have mem_s : ∀ y, y ∈ offWalk C ↔ y ∉ C.support := fun y => Iff.rfl
  classical
  obtain ⟨H, hH⟩ : ∃ H : Finset V, H = Finset.univ.filter
      (fun y => ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩) := ⟨_, rfl⟩
  have memH : ∀ y, y ∈ H ↔ ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩ := by
    intro y; simp [hH]
  have hComp : Comp G (cyc C) H := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx t ht
      obtain ⟨hxs, -⟩ := (memH x).mp hx
      exact (mem_s x).mp hxs ((hsupp x).mpr ⟨t, ht⟩)
    · intro x hx y hxy
      obtain ⟨hxs, hr⟩ := (memH x).mp hx
      by_cases hy : y ∈ C.support
      · exact Or.inr ((hsupp y).mp hy)
      · left
        have hys : y ∈ offWalk C := (mem_s y).mpr hy
        exact (memH y).mpr ⟨hys, hr.trans (Adj.reachable (G := G.induce (offWalk C))
          (u := ⟨x, hxs⟩) (v := ⟨y, hys⟩) hxy)⟩
    · intro x hx y hy
      obtain ⟨hxs, hrx⟩ := (memH x).mp hx
      obtain ⟨hys, hry⟩ := (memH y).mp hy
      obtain ⟨w⟩ := hrx.symm.trans hry
      obtain ⟨p, hp⟩ := w.toPath
      refine ⟨p.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
      · exact hp.support_nodup.map Subtype.val_injective
      · exact (List.isChain_map Subtype.val).mpr p.isChain_adj_support
      · intro z hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact (memH z').mpr ⟨z'.2, hrx.trans (reach_mem p hz')⟩
      · rw [← p.cons_tail_support, List.map_cons, List.head?_cons]
      · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
          Walk.getLast_support]; rfl
  have hKs : KSep G k := by
    intro S hS X hXS hXcl hXne y hyS hyX
    obtain ⟨x, hx⟩ := hXne
    have hconn := deletion S (by omega)
    obtain ⟨w⟩ := hconn.preconnected ⟨x, hXS x hx⟩ ⟨y, hyS⟩
    have key : ∀ (p q : ((S : Set V)ᶜ : Set V)) (w : (G.induce ((S : Set V)ᶜ)).Walk p q),
        p.1 ∈ X → q.1 ∈ X := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p0 p1 q h w ih =>
        intro hp
        exact ih (hXcl _ hp _ h (fun h' => p1.2 h'))
    exact hyX (key _ _ w hx)
  let e : offWalk C ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let M := D.map e
  have sub : M⊆H := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    apply (memH _).mpr
    refine ⟨y.property,?_⟩
    by_cases eq : u=y
    · subst y
      exact SimpleGraph.Reachable.refl _
    · obtain ⟨p,_,_,_⟩ := paths u hu y hy eq
      exact ⟨p⟩
  have msize : k+1 ≤ M.card := by simpa [M] using size
  refine ⟨H,?_⟩
  apply linked_layout hD hComp (fun x => min.trans (G.minDegree_le_degree x)) hk eqn hKs sub msize
  intro x hx y hy ne
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨p,hp,plen,within⟩ := paths v hv w hw (fun same => ne (congrArg e same))
  refine ⟨p.support.map Subtype.val,?_,by simpa only [List.length_map] using plen⟩
  refine ⟨hp.support_nodup.map Subtype.val_injective,
    (List.isChain_map Subtype.val).mpr p.isChain_adj_support,?_,?_,?_⟩
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact Finset.mem_map.mpr ⟨b,within b hb,rfl⟩
  · change (p.support.map Subtype.val).head?=some v.val
    rw [← p.cons_tail_support, List.map_cons, List.head?_cons]
  · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
        Walk.getLast_support]
    rfl
end Graph189BondyEquality
end

section
open Finset SimpleGraph OMA.BondyK
namespace Graph189BondyEquality
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem cycle_covers_with_exterior {c l d : ℕ} {f : ℕ → V} {H : Finset V} {s : ℕ → ℕ}
    (cycle : Cy G c f) (layout : Layout G c l d f H s)
    (two : 2 ≤ l) (ld : l ≤ d)
    (order : Fintype.card V = (l+1)*(d-l+2)-1) :
    c+H.card=Fintype.card V := by
  classical
  let anchors := (range l).image (fun j => f (s j))
  let L := H.toList
  let m := H.card
  have size : m+l=d+1 := layout.size
  have positive : 0 < m := by omega
  have listLength : L.length=m := length_toList _
  have listNodup : L.Nodup := nodup_toList _
  have listNe : L≠[] := List.length_pos_iff.mp (by omega)
  have off (x : V) (hx : x∈L) (j : ℕ) : f j≠x :=
    layout.outside x (mem_toList.mp hx) j
  have attached {x a : V} (hx : x∈H) (ha : a∈anchors) : G.Adj x a := by
    apply (G.mem_neighborFinset _ _).mp
    rw [layout.neighbors x hx]
    exact mem_union_right _ ha
  have internal {x y : V} (hx : x∈H) (hy : y∈H) (ne : x≠y) : G.Adj x y := by
    apply (G.mem_neighborFinset _ _).mp
    rw [layout.neighbors x hx]
    exact mem_union_left _ (mem_erase.mpr ⟨ne.symm,hy⟩)
  have chain : L.IsChain G.Adj :=
    List.Pairwise.isChain (listNodup.imp_of_mem (fun {_ _} hx hy ne =>
      internal (mem_toList.mp hx) (mem_toList.mp hy) ne))
  have offList : OffL G f L := ⟨listNe,listNodup,chain,off⟩
  have anchor_mem (j : ℕ) (hj : j ≤ l) : f (s j)∈anchors := by
    by_cases equal : j=l
    · subst j
      rw [layout.period,cycle.per]
      exact mem_image_of_mem _ (mem_range.mpr (by omega))
    · exact mem_image_of_mem _ (mem_range.mpr (by omega))
  have gap (i : ℕ) (hi : i < l) : m+1 ≤ s (i+1)-s i := by
    let j := s (i+1)-s i
    have lt := layout.sorted i (i+1) (by omega) (by omega)
    have left : s 0 ≤ s i := by
      by_cases zero : i=0
      · simp [zero]
      · exact (layout.sorted 0 i (by omega) (by omega)).le
    have right : s (i+1) ≤ s l := by
      by_cases last : i+1=l
      · simp [last]
      · exact (layout.sorted (i+1) l (by omega) le_rfl).le
    rw [layout.period] at right
    have finish : s i+j=s (i+1) := by dsimp [j]; omega
    have head (x : V) (hx : x∈L.head?) : G.Adj (f (s i)) x :=
      (attached (mem_toList.mp (List.mem_of_mem_head? hx)) (anchor_mem i hi.le)).symm
    have tail (x : V) (hx : x∈L.getLast?) : G.Adj x (f (s i+j)) := by
      rw [finish]
      exact attached (mem_toList.mp (List.mem_of_mem_getLast? hx)) (anchor_mem (i+1) (by omega))
    have bound := R1 cycle offList (b:=s i) (j:=j)
      (by dsimp [j]; omega) (by dsimp [j]; omega) head tail
    rwa [listLength] at bound
  have accumulated : ∀ j, j ≤ l → s 0+j*(m+1) ≤ s j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro upper
      have previous := ih (by omega : j ≤ l)
      have nextGap := gap j (by omega)
      rw [Nat.succ_mul]
      omega
  have arcs := accumulated l le_rfl
  rw [layout.period] at arcs
  have fullNodup : (L++up f 0 c).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨listNodup,nodup_up cycle le_rfl,?_⟩
    intro x hx y hy equal
    obtain ⟨j,_,_,eq⟩ := mem_up.mp hy
    exact off x hx j (eq.trans equal.symm)
  have cardinal := fullNodup.length_le_card
  rw [List.length_append,listLength,up_length] at cardinal
  have sizeRewrite : d-l+2=m+1 := by omega
  rw [sizeRewrite,Nat.add_mul,one_mul] at order
  omega
end Graph189BondyEquality
end

section
open SimpleGraph Finset Graph189UniversalCycle OMA.BondyK
namespace Graph189BondyEquality
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem genuine_edges (w v : V) {d : ℕ} (lower : d ≤ G.degree v)
    (tight : (completeAt G w).degree v=d) :
    ∀ x : V, (completeAt G w).Adj v x → G.Adj v x := by
  classical
  let K := completeAt G w
  have inc : G.neighborFinset v⊆K.neighborFinset v := by
    intro a ha
    exact (K.mem_neighborFinset _ _).mpr (Or.inl ((G.mem_neighborFinset _ _).mp ha))
  have eq := eq_of_subset_of_card_le inc (by
    rw [G.card_neighborFinset_eq_degree,K.card_neighborFinset_eq_degree]
    exact tight.le.trans lower)
  intro x adj
  apply (G.mem_neighborFinset _ _).mp
  rw [eq]
  exact (K.mem_neighborFinset _ _).mpr adj
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem chain_of_all_edges {X : List V} (nd : X.Nodup)
    (all : ∀ x∈X, ∀ y∈X, x≠y → G.Adj x y) : X.IsChain G.Adj := by
  induction X with
  | nil => simp
  | cons x X ih =>
    cases X with
    | nil => simp
    | cons y Y =>
      have n := List.nodup_cons.mp nd
      apply List.IsChain.cons_cons
      · exact all x (by simp) y (by simp) (fun eq => n.1 (by simp [eq]))
      · exact ih n.2 (fun a ha b hb => all a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem original_chain {c : ℕ} {f : ℕ→V} (t : ℕ)
    (edges : ∀ (i : ℕ) (_ : t ≤ i) (_ : i + 1 < t + c), G.Adj (f i) (f (i + 1))) :
    (up f t c).IsChain G.Adj := by
  have build (b n : ℕ) (lo : t ≤ b) (hi : b+n ≤ t+c) : (up f b n).IsChain G.Adj := by
    induction n generalizing b with
    | zero => simp [up]
    | succ n ih =>
      cases n with
      | zero => simp [up]
      | succ n =>
        have tail := ih (b+1) (by omega) (by omega)
        simp only [up,List.range'_succ,List.map_cons] at tail ⊢
        exact List.IsChain.cons_cons (edges b lo (by omega)) tail
  exact build t c le_rfl le_rfl
theorem traceable_of_equality_census [Nontrivial V]
    (w : V) {c k d : ℕ} {f : ℕ→V} {H : Finset V} {s : ℕ→ℕ}
    (cycle : Cy (completeAt G w) c f) (data : Layout (completeAt G w) c k d f H s)
    (offDegree : ∀ v : V, v≠w → d ≤ G.degree v) (kd : k ≤ d)
    (room : d+2 ≤ Fintype.card V) (census : c+H.card=Fintype.card V) :
    Traceable G := by
  classical
  let K := completeAt G w
  let A := (range k).image (fun i => f (s i))
  have sc : A.card=k := data.anchor_count
  have size := data.size
  have dis : Disjoint H A := by
    apply Finset.disjoint_left.mpr
    intro v hv av
    obtain ⟨i,_,eq⟩ := mem_image.mp av
    exact data.outside v hv (s i) eq
  have exact_degree (v : V) (hv : v∈H) : K.degree v=d := by
    have neighbors := data.neighbors v hv
    change K.neighborFinset v=H.erase v ∪A at neighbors
    rw [←K.card_neighborFinset_eq_degree,neighbors,card_union_of_disjoint (dis.mono_left (erase_subset _ _)),
      card_erase_of_mem hv,sc]
    have positive := card_pos.mpr ⟨v,hv⟩
    omega
  have outside : w∉H := by
    intro inH
    have dw := exact_degree w inH
    change (completeAt G w).degree w=d at dw
    rw [completeAt_degree_self] at dw
    omega
  have real (v : V) (h : v∈H) := genuine_edges w v (offDegree v (fun eq => outside (eq ▸ h)))
    (exact_degree v h)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < H.card by omega)
  have wa : w∈A := by
    have vw : K.Adj v w := Or.inr ⟨Or.inr rfl,fun eq => outside (eq ▸ hv)⟩
    have n := (K.mem_neighborFinset _ _).mpr vw
    rw [data.neighbors v hv] at n
    exact (mem_union.mp n).resolve_left (fun h => outside (mem_erase.mp h).2)
  obtain ⟨j,hj,head⟩ := mem_image.mp wa
  have jlt := mem_range.mp hj
  let t := s j
  have first : f t=w := head
  have cc := cycle.three
  have next : f (t+1)≠w := by
    rw [← first]
    exact cycle.ne_of_window (b:=t) (by omega) (by omega) (by omega) (by omega) (by omega)
  have firstEdge : G.Adj (f t) (f (t+1)) :=
    (genuine_edges w (f (t+1)) (offDegree _ next) (data.successors j jlt) _ (cycle.adj t).symm).symm
  have chain := original_chain (G:=G) (f:=f) (c:=c) t (by
    intro i lo hi
    by_cases eq : i=t
    · simpa [eq] using firstEdge
    rcases cycle.adj i with adj|⟨on,_⟩
    · exact adj
    rcases on with h|h
    · exact (cycle.ne_of_window (b:=t) lo (by omega) (by omega) (by omega) eq (h.trans first.symm)).elim
    · exact (cycle.ne_of_window (b:=t) (by omega) hi (by omega) (by omega) (by omega) (h.trans first.symm)).elim)
  let T := up f t c
  let F := H.toList
  have fx : F.Nodup := H.nodup_toList
  have tx : T.Nodup := nodup_up cycle le_rfl
  have mark : T.head?=some w := by
    obtain ⟨b,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
    simp only [T,eq,up_head,first]
  have inF (x : V) : x∈F ↔ x∈H := mem_toList
  have disjoint : List.Disjoint F T := by
    rw [List.disjoint_left]
    intro x xf xt
    obtain ⟨i,_,_,hi⟩ := mem_up.mp xt
    exact data.outside x ((inF _).mp xf) i hi
  have combo : (F++T).IsChain G.Adj := by
    apply List.isChain_append.mpr
    refine ⟨chain_of_all_edges fx ?_,chain,?_⟩
    · intro x hx y hy ne
      have h := (inF _).mp hx
      apply real x h
      apply (K.mem_neighborFinset _ _).mp
      rw [data.neighbors x h]
      exact mem_union_left _ (mem_erase.mpr ⟨ne.symm,(inF _).mp hy⟩)
    · intro x hx y hy
      have h : x∈H := (inF _).mp (List.mem_of_getLast? hx)
      have wy : w=y := by simpa [mark] using hy
      subst y
      apply real x h
      exact Or.inr ⟨Or.inr rfl,fun eq => outside (eq ▸ h)⟩
  have nd : (F++T).Nodup := List.nodup_append.mpr ⟨fx,tx,by rintro a ha b hb rfl; exact List.disjoint_left.mp disjoint ha hb⟩
  have len : (F++T).length=Fintype.card V := by simpa [F,T,up,Nat.add_comm] using census
  generalize e : F++T=L at combo nd len
  cases L with
  | nil =>
    simp only [List.length_nil] at len
    have pos : 0 < Fintype.card V := Fintype.card_pos
    omega
  | cons u l =>
    obtain ⟨y,p,supp,_⟩ := walk_of_chain l u combo
    have hp : p.IsPath := Walk.IsPath.mk' (by rw [supp];exact nd)
    have span : p.support.toFinset=univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,supp,List.toFinset_card_of_nodup nd]; exact len.ge)
    refine ⟨u,y,p,hp.isHamiltonian_of_mem ?_⟩
    intro x
    apply List.mem_toFinset.mp
    rw [span]
    exact mem_univ _
end Graph189BondyEquality
end

section
open SimpleGraph Finset Graph189UniversalCycle OMA.BondyK
namespace Graph189BondyEquality
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_of_linked_equality (w : V) {k d : ℕ} (two : 2 ≤ k) (kd : k ≤ d)
    (high : ∀ v, v≠w → d ≤ G.degree v) (min : d≤(completeAt G w).minDegree)
    (conn : k≤(completeAt G w).vertexConnectivity)
    (order : Fintype.card V=(k+1)*(d-k+2)-1)
    {a : V} (C : (completeAt G w).Walk a a) (hC : C.IsCycle)
    (longest : ∀ b (Q : (completeAt G w).Walk b b), Q.IsCycle → Q.length ≤ C.length)
    (linked : Graph189LinkedExterior.Linked ((completeAt G w).induce (offWalk C)) k) :
    Traceable G := by
  classical
  obtain ⟨H,s,data⟩ := equality_layout_of_linked (by omega) kd min order
    (fun S small => Graph189CutSides.connected_after_smaller_deletion S (small.trans_le conn))
    C hC longest linked
  let L : Set ℕ := {m | ∃ u, ∃ q : (completeAt G w).Walk u u, q.IsCycle ∧ q.length=m}
  have mem : C.length∈L := ⟨a,C,hC,rfl⟩
  have upper : ∀ m∈L, m ≤ C.length := by rintro _ ⟨u,q,hq,rfl⟩; exact longest u q hq
  have circ : C.length=(completeAt G w).circumference :=
    (le_csSup ⟨C.length,upper⟩ mem).antisymm (csSup_le ⟨_,mem⟩ upper)
  have hD := cy_of C hC circ
  have census := cycle_covers_with_exterior hD data two kd order
  have room : d+2 ≤ Fintype.card V := by
    obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le kd
    rw [he,Nat.add_sub_cancel_left] at order
    rw [he]
    have positive : 1≤(k+1)*(e+2) := Nat.mul_pos (by omega) (by omega)
    have n : Fintype.card V+1=(k+1)*(e+2) := by omega
    nlinarith
  exact traceable_of_equality_census w hD data high kd room census
end Graph189BondyEquality
end

section
open SimpleGraph Finset Graph189UniversalCycle Graph189ExteriorDegreeCycle
open OMA.BondyK OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ThreeStrictFloor
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem strict (hc : G.Connected)
    (cap : MaxEvenBound G)
    (bad : ¬∃a b,∃p : G.Walk a b,p.IsHamiltonian)
    (three : G.vertexConnectivity=3) (large : 15 ≤ G.secondSmallestDegree)
    (old : 5*G.secondSmallestDegree ≤ Fintype.card V+11) : 5*G.secondSmallestDegree ≤ Fintype.card V+10 := by
  classical
  by_contra! boundary
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  change 15 ≤ k at large
  change 5*k ≤ n+11 at old
  change n+10<5*k at boundary
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have cp (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by simpa only [Nat.add_comm 1] using point v
  have room : G.vertexConnectivity < n-1 := by omega
  have eq : n=(4+1)*(k-4+2)-1 := by omega
  have finish (w : V) (high : ∀v,v≠w → k ≤ G.degree v) (min : k≤(completeAt G w).minDegree)
      (conn : 4≤(completeAt G w).vertexConnectivity)
      (link : ∀a,∀C : (completeAt G w).Walk a a,C.IsCycle →
        (∀b,∀Q : (completeAt G w).Walk b b,Q.IsCycle → Q.length ≤ C.length) →
          Graph189LinkedExterior.Linked ((completeAt G w).induce (offWalk C)) 4) : False := by
    let K := completeAt G w
    have deg (a : V) : 2 ≤ K.degree a := by have h := min.trans (K.minDegree_le_degree a); omega
    obtain ⟨a,R,hR,_⟩ := cycle_of_degree (G:=K) w (d:=2) (by decide) deg
    obtain ⟨a,C,hC,longest⟩ := exists_longest_cycle K ⟨a,R,hR⟩
    exact bad (Graph189BondyEquality.traceable_of_linked_equality w (by decide : 2≤4) (by omega) high min conn eq
      C hC longest (link a C hC longest))
  obtain ⟨z,least⟩ := G.exists_minimal_degree_vertex
  by_cases tied : k ≤ G.minDegree
  · obtain ⟨w,conn⟩ := Graph189CriticalConnectivity.exists_completion (G:=G) room (by omega)
    apply finish w (fun v _ => tied.trans (G.minDegree_le_degree v)) (tied.trans (minDegree_le_completeAt w)) (by omega)
    intro a C hC longest
    obtain ⟨core⟩ := Graph189ArbitraryHalfExterior.completion_core w C hC longest bad
      (by change 8 ≤ k; omega) (by change k+6≤2*G.minDegree; omega) cp
    have linked := Graph189RotationLinked.of_minimum (G:=core.graph) core.root (by decide : 3≤4)
      (fun v => (show 4≤(G.secondSmallestDegree-3)/2 by change 4≤(k-3)/2; omega).trans (core.degree v))
    exact Graph189LinkedExterior.map core.hom core.injective linked
  have free : ∀T : Finset V,T.card=G.vertexConnectivity → z∈T → (G.induce {v : V | v∉T}).Connected := by
    intro T sz zin
    by_contra cut
    have live : ∃v,v∉T := by
      by_contra! full
      rw [eq_univ_iff_forall.mpr full,card_univ] at sz
      change n=G.vertexConnectivity at sz
      omega
    obtain ⟨A,B,sides⟩ := Graph189CutSides.exists_cutSides_of_disconnected T live cut
    obtain ⟨r,rs,_,debit⟩ := sides.strict_low_cut hc
      (fun U lt => Graph189CutSides.connected_after_smaller_deletion U (lt.trans_eq sz)) point zin
      (by change G.degree z < k; omega)
    change n+k*(k-G.degree z)<2*k+(k+1)*r at debit
    have hi := Nat.mul_le_mul_left (k+1) (by omega : r≤3)
    have lo := Nat.mul_le_mul_left k (show 1 ≤ k-G.degree z by omega)
    omega
  apply finish z (fun v ne => (degree_pair (G:=G) v z ne).resolve_right (by change ¬k ≤ G.degree z; omega))
    (secondDegree_le_completeAt_minDegree z least.symm) (by have h := completeAt_connectivity_add_one z room free; omega)
  intro a C hC longest
  have degree := Graph189CutSides.connectivity_le_degree (G:=G) z
  have del : ¬∃a b,∃p : (G.induce {v : V | v≠z}).Walk a b,p.IsHamiltonian := by
    rintro ⟨a,b,p,hp⟩
    exact bad (Graph189RootedSplice.traceable_of_hamiltonian_minimum_deletion_unrestricted hc z least.symm
      (by omega) (by change 5 ≤ k; omega) cp p hp)
  obtain ⟨core⟩ := minimum_completion_exterior_core z least.symm C hC longest bad del cp (by change 5 ≤ k; omega)
  have linked := Graph189RotationLinked.of_minimum (G:=core.graph) core.root (by decide : 3≤4)
    (fun v => (by omega : 4≤(k-1)/2).trans (core.degree v))
  exact Graph189LinkedExterior.map core.hom core.injective linked
end Graph189ThreeStrictFloor
end

section
open SimpleGraph Finset
namespace Graph189ThreeCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem numerical {x y k : ℤ} (degree : 26 ≤ k) (nonnegative : 0 ≤ x) (orientation : x ≤ y)
    (total : 5*k-6 ≤ x+y) (product : x*y ≤ k*x+3*k*k) : x ≤ k+3 ∧ 4*k-9 ≤ y := by
  have yy := mul_nonneg nonnegative (sub_nonneg.mpr orientation)
  have upper : 2*x ≤ 5*k := by
    by_contra! high
    have h := mul_nonneg (show 0 ≤ 2*x-5*k by omega) (show 0 ≤ 2*x+3*k by omega)
    nlinarith only [product,yy,h,sq_nonneg (k-1),degree]
  have small : x ≤ k+3 := by
    by_contra! high
    have h := mul_nonneg (show 0 ≤ x-k-4 by omega) (show 0 ≤ 3*k-10-x by omega)
    have p := mul_nonneg nonnegative (show 0 ≤ x+y-5*k+6 by omega)
    nlinarith only [h,p,product,degree]
  exact ⟨small,by omega⟩
end Graph189ThreeCut
end

section
open SimpleGraph Finset
namespace Graph189CrossBoundaryProduct
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
omit [Fintype V] in
theorem counted_pairs (hc : G.Connected) (A B S : Finset V)
    (source : Disjoint A S) (target : Disjoint B S)
    (diam : ∀ x ∈ A, ∀ y ∈ B, G.dist x y ≤ 4)
    (through : ∀ x ∈ A, ∀ y ∈ B, ∃ i ∈ S, G.dist x y = G.dist x i + G.dist i y)
    : A.card * B.card ≤ (∑ x ∈ A, (B.filter (fun y => Even (G.dist x y))).card) + ∑ i ∈ S,
      ((A.filter (fun x => G.dist x i = 1)).card * (B.filter (fun y => G.dist i y = 2)).card +
       (A.filter (fun x => G.dist x i = 2)).card * (B.filter (fun y => G.dist i y = 1)).card) := by
  classical
  let EvenRow (x : V) := B.filter (fun y => Even (G.dist x y))
  let Cross (i : V) :=
    (A.filter (fun x => G.dist x i = 1) ×ˢ B.filter (fun y => G.dist i y = 2)) ∪
    (A.filter (fun x => G.dist x i = 2) ×ˢ B.filter (fun y => G.dist i y = 1))
  have covered : A ×ˢ B ⊆ (A.biUnion (fun x => {x} ×ˢ EvenRow x)) ∪ S.biUnion Cross := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    by_cases parity : Even (G.dist x y)
    · apply mem_union_left
      exact mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hy,parity⟩⟩⟩
    · obtain ⟨i,hi,route⟩ := through x hx y hy
      have left : G.dist x i ≠ 0 := fun eq => Finset.disjoint_left.mp source hx ((hc.dist_eq_zero_iff.mp eq).symm ▸ hi)
      have right : G.dist i y ≠ 0 := fun eq => Finset.disjoint_left.mp target hy ((hc.dist_eq_zero_iff.mp eq) ▸ hi)
      have hd := diam x hx y hy
      rw [Nat.even_iff] at parity
      have routeChoices : (G.dist x i = 1 ∧ G.dist i y = 2) ∨
          (G.dist x i = 2 ∧ G.dist i y = 1) := by omega
      apply mem_union_right
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      rcases routeChoices with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,h₁⟩, mem_filter.mpr ⟨hy,h₂⟩⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,h₁⟩, mem_filter.mpr ⟨hy,h₂⟩⟩)
  rw [← card_product]
  apply le_trans (card_le_card covered)
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add
  · apply le_trans card_biUnion_le
    simp [EvenRow]
  · apply le_trans card_biUnion_le
    apply Finset.sum_le_sum
    intro i hi
    simpa only [Cross, card_product] using
      (card_union_le
        (A.filter (fun x => G.dist x i = 1) ×ˢ B.filter (fun y => G.dist i y = 2))
        (A.filter (fun x => G.dist x i = 2) ×ˢ B.filter (fun y => G.dist i y = 1)))
theorem charged_cut [DecidableRel G.Adj] (hc : G.Connected) (A B S : Finset V)
    (separate : Disjoint A B) (source : Disjoint A S) (target : Disjoint B S)
    (diam : ∀ x ∈ A, ∀ y ∈ B, G.dist x y ≤ 4)
    (cut : ∀ x ∈ A, ∀ y ∈ B, ∀ p : G.Walk x y, ∃ i ∈ S, i ∈ p.support)
    (wa : ∀ i ∈ S, ∃ w, G.Adj w i ∧ w ∉ A ∧ ∀ v ∈ A, ¬G.Adj w v)
    (wb : ∀ i ∈ S, ∃ w, G.Adj w i ∧ w ∉ B ∧ ∀ v ∈ B, ¬G.Adj w v)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1)
    (debit : ∀ x∈A, (B.filter (fun y => Even (G.dist x y))).card+S.card ≤ k+(S.filter (G.Adj x)).card) :
    A.card*B.card + A.card*S.card ≤ A.card*k + S.card*(k*k) + S.card*k := by
  classical
  let E (w : V) := (univ.filter (fun v => Even (G.dist w v))).erase w
  have quota (w : V) : (E w).card ≤ k := by
    have mem : w ∈ univ.filter (fun v => Even (G.dist w v)) := by simp
    have h := cap w
    change (univ.filter (fun v => Even (G.dist w v))).card ≤ k+1 at h
    unfold E
    rw [card_erase_of_mem mem]
    omega
  have pairQuota (i : V) (T : Finset V)
      (witness : ∃ w, G.Adj w i ∧ w ∉ T ∧ ∀ v ∈ T, ¬G.Adj w v) :
      (T.filter (fun v => G.dist i v = 1)).card ≤ k := by
    obtain ⟨w,hwi,hw,hn⟩ := witness
    apply (card_le_card (t := E w) ?_).trans (quota w)
    intro v hv
    obtain ⟨hm,hiv⟩ := mem_filter.mp hv
    have bound := hc.dist_triangle (u:=w) (v:=i) (w:=v)
    rw [dist_eq_one_iff_adj.mpr hwi, hiv] at bound
    have distinct : v ≠ w := fun e => hw (e ▸ hm)
    have nz : G.dist w v ≠ 0 := fun e => distinct (hc.dist_eq_zero_iff.mp e).symm
    have noedge : G.dist w v ≠ 1 := fun e => hn v hm (dist_eq_one_iff_adj.mp e)
    have hd : G.dist w v = 2 := by omega
    exact mem_erase.mpr ⟨distinct, mem_filter.mpr ⟨mem_univ _, by simp [hd]⟩⟩
  have through (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :
      ∃ i ∈ S, G.dist x y = G.dist x i + G.dist i y := by
    obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
    obtain ⟨i,hi,hm⟩ := cut x hx y hy p
    refine ⟨i,hi,?_⟩
    have eq := congrArg SimpleGraph.Walk.length (Walk.take_spec p hm)
    rw [Walk.length_append] at eq
    have h₁ := G.dist_le (p.takeUntil i hm)
    have h₂ := G.dist_le (p.dropUntil i hm)
    have h₃ := hc.dist_triangle (u:=x) (v:=i) (w:=y)
    omega
  let R (x : V) := (B.filter (fun y => Even (G.dist x y))).card
  let labels (x : V) := S.filter (G.Adj x)
  have edges : (∑ x ∈ A, (labels x).card) = ∑ i ∈ S, (A.filter (fun x => G.Adj x i)).card := by
    simp only [labels, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have edge_budget : (∑ i ∈ S, (A.filter (fun x => G.Adj x i)).card) ≤ S.card*k := by
    calc
      _ ≤ ∑ _i ∈ S,k := Finset.sum_le_sum fun i hi => by
        simpa only [dist_comm (u:=i), dist_eq_one_iff_adj] using pairQuota i A (wa i hi)
      _ = _ := by simp
  have even_charge := Finset.sum_le_sum debit
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at even_charge
  have cover := counted_pairs hc A B S source target diam through
  have odd_charge : (∑ i ∈ S,
      ((A.filter (fun x => G.dist x i = 1)).card * (B.filter (fun y => G.dist i y = 2)).card +
      (A.filter (fun x => G.dist x i = 2)).card * (B.filter (fun y => G.dist i y = 1)).card)) ≤
      S.card*(k*k) := by
    calc _ ≤ ∑ _ ∈ S, k*k := by
            apply Finset.sum_le_sum
            intro i hi
            let U := A.filter (fun x => G.dist x i = 2)
            let W := B.filter (fun y => G.dist i y = 2)
            have dis : Disjoint U W :=
              separate.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have both : U.card+W.card ≤ k := by
              rw [← card_union_of_disjoint dis]
              apply (card_le_card (t := E i) ?_).trans (quota i)
              intro z hz
              rcases mem_union.mp hz with a | b
              · obtain ⟨hzA,h⟩ := mem_filter.mp a
                have hd : G.dist i z = 2 := dist_comm.trans h
                have hne : z ≠ i := fun e => disjoint_left.mp source (e ▸ hzA) hi
                exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, by simp [hd]⟩⟩
              · obtain ⟨hzB,h⟩ := mem_filter.mp b
                have hne : z ≠ i := fun e => disjoint_left.mp target (e ▸ hzB) hi
                exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, by simp [h]⟩⟩
            have a₁ : (A.filter (fun x => G.dist x i = 1)).card ≤ k := by
              simpa only [dist_comm (u:=i)] using pairQuota i A (wa i hi)
            have b₁ := pairQuota i B (wb i hi)
            calc _ ≤ k * W.card + U.card * k :=
                    Nat.add_le_add (Nat.mul_le_mul_right _ a₁) (Nat.mul_le_mul_left _ b₁)
                 _ = (U.card + W.card)*k := by rw [Nat.add_mul, Nat.mul_comm k W.card, Nat.add_comm]
                 _ ≤ k*k := Nat.mul_le_mul_right k both
         _ = _ := by simp
  rw [←edges] at edge_budget
  change (∑ x ∈ A,R x)+A.card*S.card ≤ A.card*k+(∑ x ∈ A, (labels x).card) at even_charge
  change A.card*B.card ≤ (∑ x ∈ A,R x)+_ at cover
  omega
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {A B S : Finset V} [Nontrivial V] [DecidableRel G.Adj]
theorem high_product (sides : Graph189CutSides.CutSides G A B S) (hc : G.Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : EvenBound G) :
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card *
      (B.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card +
        (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card * S.card ≤
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card * G.secondSmallestDegree +
      S.card * (G.secondSmallestDegree * G.secondSmallestDegree) + S.card * G.secondSmallestDegree := by
  classical
  let H (v : V) := G.secondSmallestDegree ≤ G.degree v
  let X := A.filter H
  let Y := B.filter H
  have left : X ⊆ A := filter_subset _ _
  have right : Y ⊆ B := filter_subset _ _
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm 1] using cap v
  refine charged_cut hc X Y S (sides.apart.mono left right)
    (sides.left_cut.mono_left left) (sides.right_cut.mono_left right) ?_ ?_ ?_ ?_ _ cap' ?_
  · intro x hx y hy
    have upper := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u := x) (v := y)).trans
      (diameter_le_five hc cap)
    have notfive : G.dist x y ≠ 5 := by
      intro d
      rcases five_endpoints hc cap' x y d with h | h
      · exact (not_lt_of_ge (mem_filter.mp hx).2) h
      · exact (not_lt_of_ge (mem_filter.mp hy).2) h
    omega
  · exact fun _ hx _ hy p => sides.meets (left hx) (right hy) p
  · intro i hi
    obtain ⟨b,hb,e⟩ := (sides.contacts_of_minimum smaller hi).2
    exact ⟨b,e,fun h => disjoint_left.mp sides.apart (left h) hb,
      fun x hx ex => sides.no_cross x (left hx) b hb ex.symm⟩
  · intro i hi
    obtain ⟨a,ha,e⟩ := (sides.contacts_of_minimum smaller hi).1
    exact ⟨a,e,fun h => disjoint_left.mp sides.apart ha (right h),
      fun y hy => sides.no_cross a ha y (right hy)⟩
  · exact fun x hx => Graph189BoundaryDebit.even_quota hc sides smaller cap' right (left hx)
end Graph189CrossBoundaryProduct
end

section
namespace Graph189ThreeCutThresholds
structure Window where
  k : ℕ
  n : ℕ
  cap : ℕ
  deriving DecidableEq
def windows : List Window := [
  ⟨9,45,11⟩, ⟨10,50,12⟩, ⟨11,54,14⟩, ⟨12,59,15⟩, ⟨13,63,17⟩,
  ⟨14,68,18⟩, ⟨15,72,20⟩, ⟨16,77,20⟩, ⟨17,81,22⟩, ⟨18,86,23⟩,
  ⟨19,90,25⟩, ⟨20,95,26⟩, ⟨21,100,27⟩, ⟨22,104,29⟩, ⟨23,109,30⟩,
  ⟨24,114,31⟩, ⟨25,119,31⟩, ⟨26,123,33⟩, ⟨27,128,34⟩, ⟨28,132,36⟩,
  ⟨29,137,37⟩, ⟨30,142,38⟩, ⟨31,146,40⟩, ⟨32,151,41⟩, ⟨33,156,42⟩,
  ⟨34,160,44⟩, ⟨35,165,45⟩, ⟨36,170,45⟩, ⟨37,174,47⟩]
def valid (w : Window) : Bool :=
  let k : ℤ := w.k
  let h := (w.n:ℤ)-4
  let c : ℤ := w.cap
  let a := c+1
  let b := h-(k-3)-a
  let q := 3*k*(k+1)
  let m := min k c
  decide (4*w.k+4 < w.n ∧ k-3 ≤ b ∧ q < a*b ∧ q < b*(b-(k-3)) ∧
    3*k < h-c ∧ 9*k-15+c<3*(h-c) ∧ 6*k+m<2*(h-m))
theorem checked : windows.all valid = true := by decide
def Certified (k n : ℕ) : Prop := ∃ w∈windows, w.k=k ∧ w.n ≤ n
theorem order_room {k n : ℕ} (region : Certified k n) : 4*k+4 < n := by
  obtain ⟨w,hw,rfl,order⟩ := region
  have h := List.all_eq_true.mp checked w hw
  simp only [valid,decide_eq_true_eq] at h
  exact h.1.trans_le order
theorem numerical {x y : ℤ} {k n : ℕ} (region : Certified k n)
    (hx : 0 ≤ x) (orientation : x ≤ y) (total : (n:ℤ)-4 ≤ x+y)
    (product : x*y+3*x≤(k:ℤ)*x+3*k*(k+1)) :
    3*(k:ℤ) < y ∧ 9*(k:ℤ)-15+x<3*y ∧ (x ≤ k → 6*(k:ℤ)+x<2*y) := by
  obtain ⟨w,hw,rfl,order⟩ := region
  let k : ℤ := w.k
  let h := (w.n:ℤ)-4
  let c : ℤ := w.cap
  let b := h-(k-3)-(c+1)
  have cert := List.all_eq_true.mp checked w hw
  simp only [valid,decide_eq_true_eq] at cert
  change _ ∧ k-3 ≤ b ∧ 3*k*(k+1)<(c+1)*b ∧ 3*k*(k+1) < b*(b-(k-3)) ∧
    3*k < h-c ∧ 9*k-15+c<3*(h-c) ∧ 6*k+min k c<2*(h-min k c) at cert
  obtain ⟨_,bk,left,right,big,single,residual⟩ := cert
  have sum : h ≤ x+y := by dsimp [h]; omega
  change x*y+3*x ≤ k*x+3*k*(k+1) at product
  have xx := mul_le_mul_of_nonneg_left orientation hx
  have xb : x ≤ b := by
    by_contra! high
    have h1 := mul_nonneg (sub_nonneg.mpr high.le) (sub_nonneg.mpr bk)
    have h2 := mul_nonneg hx (sub_nonneg.mpr high.le)
    nlinarith only [h1,h2,right,xx,product]
  have small : x ≤ c := by
    by_contra! high
    have h1 := mul_nonneg (show 0 ≤ x-(c+1) by omega) (sub_nonneg.mpr xb)
    have h2 := mul_nonneg hx (sub_nonneg.mpr sum)
    dsimp only [b] at h1 left
    nlinarith only [h1,h2,left,product]
  change 3*k < y ∧ 9*k-15+x<3*y ∧ (x ≤ k → 6*k+x<2*y)
  refine ⟨by omega,by omega,?_⟩
  intro low
  have bound := le_min low small
  omega
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (three : S.card=3)
    (cap : EvenBound G)
    (region : Certified G.secondSmallestDegree (Fintype.card V))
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
  have prod := Graph189CrossBoundaryProduct.high_product cut hc
    (fun T short => Graph189CutSides.connected_after_smaller_deletion (G:=G) T (short.trans_eq minimum)) cap
  change X.card*Y.card+X.card*S.card ≤ X.card*k+S.card*(k*k)+S.card*k at prod
  rw [three] at prod
  have prodI : (X.card:ℤ)*Y.card+(X.card:ℤ)*3≤(X.card:ℤ)*k+3*((k:ℤ)*k)+3*k := by exact_mod_cast prod
  have total := Graph189MinimumQuotas.high_population_lower cut
  change (Fintype.card V:ℤ)-S.card-1≤(X.card:ℤ)+Y.card at total
  rw [three] at total
  exact numerical (x:=(X.card:ℤ)) (y:=(Y.card:ℤ)) region (Int.natCast_nonneg X.card)
    (show (X.card:ℤ) ≤ Y.card by exact_mod_cast orient) (by omega) (by
      change (X.card:ℤ)*Y.card+3*X.card ≤ (k:ℤ)*X.card+3*k*(k+1)
      nlinarith only [prodI])
end Graph189ThreeCutThresholds
end

section
namespace Graph189ThreePrivateDensity
open Graph189PrivateQuota Graph189PositiveEvenCut
open Finset SimpleGraph
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V} {A B S : Finset V}
theorem private_distance (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x y i : V} (hx : x ∈ A) (hy : y ∈ B) (hmax : G.dist x y ≤ 4)
    (one : ∀ j ∈ S, G.Adj x j → j = i)
    (nonport : ∀ j ∈ S, ¬G.Adj y j) (notTwo : G.dist i y ≠ 2) : Even (G.dist x y) := by
  classical
  by_contra hodd
  have noOne : G.dist x y ≠ 1 := fun h => sides.no_cross x hx y hy (dist_eq_one_iff_adj.mp h)
  have d3 : G.dist x y = 3 := by rw [Nat.even_iff] at hodd; omega
  obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨j,hj,hmem⟩ := sides.meets hx hy p
  have lengths := congrArg SimpleGraph.Walk.length (Walk.take_spec p hmem)
  rw [Walk.length_append] at lengths
  have left := G.dist_le (p.takeUntil j hmem)
  have right := G.dist_le (p.dropUntil j hmem)
  have tri := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  have xj0 : G.dist x j ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.left_cut hx ((hc.dist_eq_zero_iff.mp h).symm ▸ hj)
  have jy0 : G.dist j y ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.right_cut hy ((hc.dist_eq_zero_iff.mp h) ▸ hj)
  have jy1 : G.dist j y ≠ 1 := fun h => nonport j hj (dist_eq_one_iff_adj.mp h).symm
  have xj1 : G.dist x j = 1 := by omega
  have ji := one j hj (dist_eq_one_iff_adj.mp xj1)
  apply notTwo
  rw [←ji]
  omega
variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
theorem quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : EvenBoundRight G)
    (contacts : ∀ i ∈ S, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a).card ≤ 1)
    (debit : ∀ a ∈ A,
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).filter
        (fun v => Even (G.dist a v))).card + S.card ≤
        G.secondSmallestDegree + (Graph189PortLabels.support G S a).card)
    (three : S.card=3)
    (depth : ∀ {a u : V}, a∈A → G.secondSmallestDegree ≤ G.degree a → u∈A →
      G.secondSmallestDegree ≤ G.degree u → a≠u → ¬G.Adj a u → G.dist a u=2) :
    2*(A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+
      3*(B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+12 ≤ 12*G.secondSmallestDegree := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  let P := Y.filter (fun v => ∃ i ∈ S, G.Adj v i)
  let N := Y \ P
  let QA (i : V) := X.filter (G.Adj i)
  let QB (i : V) := Y.filter (G.Adj i)
  let Z (i : V) := N.filter (fun v => G.dist i v = 2)
  let EA (i : V) := X.filter (fun v => G.dist i v = 2)
  let T (a : V) := X.filter (fun u => u=a ∨ G.Adj a u)
  let r := k+1-S.card
  have xs : X ⊆ A := filter_subset _ _
  have ys : Y ⊆ B := filter_subset _ _
  have ps : P ⊆ Y := filter_subset _ _
  have ns : N ⊆ Y := sdiff_subset
  have Sne : S.Nonempty := by
    obtain ⟨a,ha⟩ := sides.left_nonempty
    obtain ⟨b,hb⟩ := sides.right_nonempty
    obtain ⟨p⟩ := hc a b
    obtain ⟨i,hi,_⟩ := sides.meets ha hb p
    exact ⟨i,hi⟩
  have nonport (y : V) (hy : y ∈ N) (i : V) (hi : i ∈ S) : ¬G.Adj y i := by
    intro h
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨ns hy,i,hi,h⟩)
  have labels_unique (a : V) (ha : a ∈ X) {i j : V} (hi : i ∈ S) (hj : j ∈ S)
      (ai : G.Adj a i) (aj : G.Adj a j) : i = j :=
    card_le_one_iff.mp (privatePorts a (xs ha) (mem_filter.mp ha).2)
      (mem_filter.mpr ⟨hi,ai⟩) (mem_filter.mpr ⟨hj,aj⟩)
  have degree_pair_bound (a : V) (ha : a ∈ X) (b : V) (hb : b ∈ Y) : G.dist a b ≤ 4 := by
    have c' (v : V) : G.distEven v ≤ 1+k := by simpa only [k,Nat.add_comm 1] using cap v
    have top := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=a) (v:=b)).trans
      (diameter_le_five hc c')
    have n5 : G.dist a b ≠ 5 := by
      intro eq
      rcases five_endpoints hc cap a b eq with h | h
      · exact (not_lt_of_ge (mem_filter.mp ha).2) h
      · exact (not_lt_of_ge (mem_filter.mp hb).2) h
    omega
  have representative (i : V) (hi : i ∈ S) : ∃ a ∈ X, G.Adj a i := by
    obtain ⟨a,ha,hk,edge⟩ := contacts i hi
    exact ⟨a,mem_filter.mpr ⟨ha,hk⟩,edge⟩
  have s_le : S.card ≤ k+1 := by
    obtain ⟨i,hi⟩ := Sne
    obtain ⟨a,ha,_⟩ := representative i hi
    have hd := debit a (xs ha)
    have hp := privatePorts a (xs ha) (mem_filter.mp ha).2
    change _ + S.card ≤ k + _ at hd
    omega
  have rEq : r + S.card = k+1 := Nat.sub_add_cancel s_le
  have qBport (i : V) (hi : i ∈ S) : QB i ⊆ P := by
    intro y hy
    obtain ⟨hY,edge⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hY,i,hi,edge.symm⟩
  have opposite_row (i : V) (hi : i ∈ S) : (QB i).card ≤ r ∧
      (QB i).card + N.card + X.card ≤ 2*k+(QA i).card := by
    obtain ⟨a,ha,ai⟩ := representative i hi
    let E := Y.filter (fun v => Even (G.dist a v))
    have hquota := debit a (xs ha)
    have hprivate := privatePorts a (xs ha) (mem_filter.mp ha).2
    change E.card + S.card ≤ k + _ at hquota
    have Ecap : E.card ≤ r := by omega
    have port_even : QB i ⊆ E := by
      intro y hy
      obtain ⟨hY,edge⟩ := mem_filter.mp hy
      have ay : a ≠ y := by
        rintro rfl
        exact Finset.disjoint_left.mp sides.apart (xs ha) (ys hY)
      exact mem_filter.mpr ⟨hY,by simp [exact_two hc ai edge ay (sides.no_cross a (xs ha) y (ys hY))]⟩
    have nonport_even : N \ Z i ⊆ E := by
      intro y hy
      obtain ⟨hn,notZ⟩ := mem_sdiff.mp hy
      have hY := ns hn
      exact mem_filter.mpr ⟨hY,private_distance hc sides (xs ha) (ys hY)
        (degree_pair_bound a ha y hY) (fun j hj aj => labels_unique a ha hj hi aj ai)
        (nonport y hn) (fun d => notZ (mem_filter.mpr ⟨hn,d⟩))⟩
    have dis : Disjoint (QB i) (N \ Z i) := by
      rw [Finset.disjoint_left]
      intro y hy hn
      exact (mem_sdiff.mp (mem_sdiff.mp hn).1).2 (qBport i hi hy)
    have cross := card_le_card (union_subset port_even nonport_even)
    rw [card_union_of_disjoint dis] at cross
    have eq := card_sdiff_add_card_eq_card (filter_subset (fun v => G.dist i v = 2) N)
    change (N \ Z i).card+(Z i).card=N.card at eq
    have tsplit := card_sdiff_add_card_eq_card (show T a⊆X from filter_subset _ _)
    have nonnear : X \ T a ⊆ evenOthers G a := by
      intro u hu
      obtain ⟨ux,absent⟩ := mem_sdiff.mp hu
      have outside : ¬(u=a ∨ G.Adj a u) := fun h => absent (mem_filter.mpr ⟨ux,h⟩)
      have ne : u≠a := fun h => outside (Or.inl h)
      have no : ¬G.Adj a u := fun h => outside (Or.inr h)
      have hd := depth (xs ha) (mem_filter.mp ha).2 (xs ux) (mem_filter.mp ux).2 ne.symm no
      exact mem_even_others ne (by simp [hd])
    have evrow : E⊆evenOthers G a := by
      intro v hv
      have ne : v≠a := fun e => Finset.disjoint_left.mp sides.apart (xs ha) (e ▸ ys (mem_filter.mp hv).1)
      exact mem_even_others ne (mem_filter.mp hv).2
    have disA : Disjoint (X \ T a) E :=
      sides.apart.mono (sdiff_subset.trans xs) ((filter_subset _ _).trans ys)
    have allEven := (card_le_card (union_subset nonnear evrow)).trans (even_others_card (cap a))
    rw [card_union_of_disjoint disA] at allEven
    have tnear : T a⊆QA i ∪ EA i := by
      intro u hu
      obtain ⟨huX,close⟩ := mem_filter.mp hu
      by_cases edge : G.Adj i u
      · exact mem_union_left _ (mem_filter.mpr ⟨huX,edge⟩)
      rcases close with eq | au
      · exact (edge (eq ▸ ai.symm)).elim
      have ne : i≠u := fun eq => disjoint_left.mp sides.left_cut (xs huX) (eq ▸ hi)
      exact mem_union_right _ (mem_filter.mpr ⟨huX,exact_two hc ai.symm au ne edge⟩)
    have counts := (card_le_card tnear).trans (card_union_le _ _)
    have ez : Disjoint (EA i) (Z i) := sides.apart.mono
      ((filter_subset _ _).trans xs) ((filter_subset _ _).trans (ns.trans ys))
    have quota := two_layer_budget G (cap i) (EA i) (Z i) ez
      (fun _ hv => (mem_filter.mp hv).2) (fun _ hz => (mem_filter.mp hz).2)
    exact ⟨(card_le_card port_even).trans Ecap,by omega⟩
  have A_sum : ∑ i ∈ S, (QA i).card ≤ X.card := by
    have hdis : (S : Set V).PairwiseDisjoint QA := by
      intro i hi j hj hne
      change Disjoint (QA i) (QA j)
      rw [Finset.disjoint_left]
      intro a hai haj
      obtain ⟨ha,ia⟩ := mem_filter.mp hai
      exact hne (labels_unique a ha hi hj ia.symm (mem_filter.mp haj).2.symm)
    have hsub : S.biUnion QA ⊆ X := by
      intro a ha
      obtain ⟨i,_,hai⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp hai).1
    rw [← card_biUnion hdis]
    exact card_le_card hsub
  have ports : P.card ≤ ∑ i ∈ S, (QB i).card := by
    have hsub : P ⊆ S.biUnion QB := by
      intro y hy
      obtain ⟨hY,i,hi,edge⟩ := mem_filter.mp hy
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hY,edge.symm⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  have portsCap : P.card ≤ S.card*r := ports.trans (by
    calc
      ∑ i ∈ S, (QB i).card ≤ ∑ _i ∈ S, r := Finset.sum_le_sum fun i hi => (opposite_row i hi).1
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul])
  have rows : (∑ i∈S,(QB i).card)+S.card*(N.card+X.card) ≤ S.card*(2*k)+∑ i∈S,(QA i).card := by
    calc
      _ = ∑ i∈S,((QB i).card+(N.card+X.card)) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ i∈S,(2*k+(QA i).card) := Finset.sum_le_sum fun i hi => by
        have h := (opposite_row i hi).2
        omega
      _ = _ := by simp [Finset.sum_add_distrib]
  have part := card_sdiff_add_card_eq_card ps
  change N.card+P.card=Y.card at part
  rw [three] at rows portsCap rEq
  change 2*X.card+3*Y.card+12≤12*k
  omega
theorem dense_depth (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (small : A.card<2*G.secondSmallestDegree)
    (privatePorts : ∀ a∈A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a).card≤1) {a v : V}
    (aa : a∈A) (ah : G.secondSmallestDegree ≤ G.degree a)
    (va : v∈A) (vh : G.secondSmallestDegree ≤ G.degree v)
    (ne : a≠v) (no : ¬G.Adj a v) : G.dist a v=2 := by
  classical
  let U (w : V) := A ∩ G.neighborFinset w
  have internal (w : V) (m : w∈A) (h : G.secondSmallestDegree ≤ G.degree w) :
      G.secondSmallestDegree≤(U w).card+1 := by
    have sub : G.neighborFinset w⊆U w ∪ Graph189PortLabels.support G S w := by
      intro u hu
      have wu := (G.mem_neighborFinset w u).mp hu
      rcases cut.cover u with ua | ub | us
      · exact mem_union_left _ (mem_inter.mpr ⟨ua,hu⟩)
      · exact (cut.no_cross w m u ub wu).elim
      · exact mem_union_right _ (mem_filter.mpr ⟨us,wu⟩)
    have size := (card_le_card sub).trans (card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree] at size
    have labels := privatePorts w m h
    omega
  have manyA := internal a aa ah
  have manyV := internal v va vh
  by_cases overlap : (U a ∩ U v).Nonempty
  · obtain ⟨w,hw⟩ := overlap
    exact Graph189PrivateQuota.exact_two hc
      ((G.mem_neighborFinset a w).mp (mem_inter.mp (mem_inter.mp hw).1).2)
      ((G.mem_neighborFinset v w).mp (mem_inter.mp (mem_inter.mp hw).2).2).symm ne no
  have both : Disjoint (U a) (U v) :=
    disjoint_left.mpr fun _ ha hv => overlap ⟨_,mem_inter.mpr ⟨ha,hv⟩⟩
  have card := card_union_of_disjoint both
  have av : a∉U a ∪ U v := by
    intro ha
    rcases mem_union.mp ha with ha | ha
    · exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp (mem_inter.mp ha).2)
    · exact no ((G.mem_neighborFinset v a).mp (mem_inter.mp ha).2).symm
  have vv : v∉U a ∪ U v := by
    intro hv
    rcases mem_union.mp hv with hv | hv
    · exact no ((G.mem_neighborFinset a v).mp (mem_inter.mp hv).2)
    · exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (mem_inter.mp hv).2)
  have incl : insert a (insert v (U a∪U v))⊆A :=
    insert_subset aa (insert_subset va (union_subset inter_subset_left inter_subset_left))
  have count := card_le_card incl
  rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim ne av),card_insert_of_notMem vv,card] at count
  omega
theorem dense_private_quota (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (three : S.card=3) (small : A.card<2*G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    (contacts : ∀ i∈S, ∃ a∈A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (privatePorts : ∀ a∈A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a).card≤1) :
    2*(A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+
      3*(B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+12 ≤ 12*G.secondSmallestDegree :=
  quota hc cut cap contacts privatePorts
    (fun a aa => Graph189BoundaryDebit.even_quota hc cut smaller cap (filter_subset _ _) aa)
    three (dense_depth hc cut small privatePorts)
end Graph189ThreePrivateDensity
end

section
open Finset SimpleGraph
namespace Graph189ThreeDensityWindow
def row (k x : ℕ) : Bool :=
  let y := max x (5*k-15-x)
  decide (k*x+3*(k*k)+3*k < x*y+3*x ∨
    (3*k < y ∧
      (9*k+x<3*y+15 ∨ (x+2≤2*k ∧ 12*k<2*x+3*y+12)) ∧
      (x ≤ k → 6*k+x<2*y)))
theorem table : [33,34,35,36].all (fun k =>
    (List.range (3*k+1)).all (row k))=true := by decide
theorem numerical {k x y : ℕ} (lo : 33 ≤ k) (hi : k≤36)
    (orient : x ≤ y) (sum : 5*k ≤ x+y+15)
    (product : x*y+3*x ≤ k*x+3*(k*k)+3*k) :
    3*k < y ∧ (9*k+x<3*y+15 ∨ (x+2≤2*k ∧ 12*k<2*x+3*y+12)) ∧
    (x ≤ k → 6*k+x<2*y) := by
  have small : x<3*k+1 := by
    by_contra! large
    have ybig : 3*k ≤ y := by omega
    have l := Nat.mul_le_mul_left x ybig
    have r := Nat.mul_le_mul_left k large
    nlinarith [l,r,Nat.mul_le_mul_left k (show 1 ≤ k by omega)]
  have entry : k∈[33,34,35,36] := by
    interval_cases k <;> decide
  have valid := List.all_eq_true.mp (List.all_eq_true.mp table k entry) x (List.mem_range.mpr small)
  change decide (_ ∨ _) = true at valid
  have weak : max x (5*k-15-x) ≤ y := max_le orient (by omega)
  have prod := Nat.mul_le_mul_left x weak
  rcases of_decide_eq_true valid with no | ⟨many,wide,last⟩
  · omega
  · refine ⟨by omega,?_,fun xk => by have := last xk; omega⟩
    rcases wide with a | ⟨b,c⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨b,by omega⟩
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
theorem quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (sm : S.card=G.vertexConnectivity) (three : S.card=3)
    (cap : EvenBound G)
    (lo : 33 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤36)
    (floor : 5*G.secondSmallestDegree ≤ Fintype.card V+11)
    (orient : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ≤
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card) :
    let k : ℤ := G.secondSmallestDegree
    let x : ℤ := (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
    let y : ℤ := (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
    3*k < y ∧ (9*k-15+x<3*y ∨ ((A.card:ℤ)<2*k ∧ 12*k<2*x+3*y+12)) ∧
      (x ≤ k → 6*k+x<2*y) := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  have prod := Graph189CrossBoundaryProduct.high_product cut hc
    (fun T lt => Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq sm)) cap
  change X.card*Y.card+X.card*S.card ≤ X.card*k+S.card*(k*k)+S.card*k at prod
  rw [three] at prod
  have total := Graph189MinimumQuotas.high_population_lower cut
  change (Fintype.card V:ℤ)-S.card-1≤(X.card:ℤ)+Y.card at total
  rw [three] at total
  have one : (A\X).card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) x y ne with h|h
    · exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    · exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩)
  have all := card_sdiff_add_card_eq_card (show X⊆A from filter_subset _ _)
  change 5*k ≤ Fintype.card V+11 at floor
  have data := numerical (k:=k) (x:=X.card) (y:=Y.card) lo hi orient (by omega)
    (by simpa only [Nat.mul_comm] using prod)
  change 3*(k:ℤ) < Y.card ∧ (9*(k:ℤ)-15+X.card<3*(Y.card:ℤ) ∨
    ((A.card:ℤ)<2*k ∧ 12*(k:ℤ)<2*X.card+3*Y.card+12)) ∧
    ((X.card:ℤ) ≤ k → 6*(k:ℤ)+X.card<2*(Y.card:ℤ))
  obtain ⟨big,mid,last⟩ := data
  refine ⟨by omega,?_,fun small => by have := last (by omega); omega⟩
  rcases mid with s|⟨l,r⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega,by omega⟩
end Graph189ThreeDensityWindow
end

section
namespace Graph189TwoResidual
open Graph189PrivateQuota
open Finset SimpleGraph
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V} {A B S : Finset V}
theorem private_distance (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {C : Finset V} {x y i : V} (hx : x ∈ A) (hy : y ∈ B) (hmax : G.dist x y ≤ 4)
    (one : ∀ j ∈ S, j ∉ C → G.Adj x j → j = i)
    (nonport : ∀ j ∈ S, ¬G.Adj y j) (missCommon : ∀ j ∈ C, G.dist j y ≠ 2)
    (notTwo : G.dist i y ≠ 2) : Even (G.dist x y) := by
  classical
  by_contra hodd
  have noOne : G.dist x y ≠ 1 := fun h => sides.no_cross x hx y hy (dist_eq_one_iff_adj.mp h)
  have d3 : G.dist x y = 3 := by rw [Nat.even_iff] at hodd; omega
  obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨j,hj,hmem⟩ := sides.meets hx hy p
  have lengths := congrArg SimpleGraph.Walk.length (Walk.take_spec p hmem)
  rw [Walk.length_append] at lengths
  have left := G.dist_le (p.takeUntil j hmem)
  have right := G.dist_le (p.dropUntil j hmem)
  have tri := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  have xj0 : G.dist x j ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.left_cut hx ((hc.dist_eq_zero_iff.mp h).symm ▸ hj)
  have jy0 : G.dist j y ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.right_cut hy ((hc.dist_eq_zero_iff.mp h) ▸ hj)
  have jy1 : G.dist j y ≠ 1 := fun h => nonport j hj (dist_eq_one_iff_adj.mp h).symm
  have xj1 : G.dist x j = 1 := by omega
  have jy2 : G.dist j y = 2 := by omega
  have njC : j ∉ C := fun hjC => missCommon j hjC jy2
  have ji := one j hj njC (dist_eq_one_iff_adj.mp xj1)
  apply notTwo
  rw [←ji]
  omega
variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
theorem strict_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (C : Finset V) (csub : C ⊆ S) (remain : (S \ C).Nonempty)
    (cap : EvenBoundRight G)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (common : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → ∀ i ∈ C, G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (debit : ∀ a ∈ A,
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).filter
        (fun v => Even (G.dist a v))).card + S.card ≤
        G.secondSmallestDegree + (Graph189PortLabels.support G S a).card)
    (three : S.card=3) (one : C.card=1) (enough : 2 ≤ G.secondSmallestDegree) :
    2*(B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+2≤
      6*G.secondSmallestDegree+(A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  let D := S \ C
  let P := Y.filter (fun v => ∃ i ∈ S, G.Adj v i)
  let PC := P.filter (fun v => ∃ i ∈ C, G.Adj v i)
  let PD := P \ PC
  let N := Y \ P
  let GN := N.filter (fun v => ∀ i ∈ C, G.dist i v ≠ 2)
  let HN := N \ GN
  let QB (i : V) := PD.filter (G.Adj i)
  let Z (i : V) := GN.filter (fun v => G.dist i v = 2)
  let r := k+1-D.card
  have xs : X ⊆ A := filter_subset _ _
  have ys : Y ⊆ B := filter_subset _ _
  have ps : P ⊆ Y := filter_subset _ _
  have pcs : PC ⊆ P := filter_subset _ _
  have pds : PD ⊆ P := sdiff_subset
  have ns : N ⊆ Y := sdiff_subset
  have gs : GN ⊆ N := filter_subset _ _
  have dsum : D.card + C.card = S.card := card_sdiff_add_card_eq_card csub
  have nonport (y : V) (hy : y ∈ N) (i : V) (hi : i ∈ S) : ¬G.Adj y i := by
    intro h
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨ns hy,i,hi,h⟩)
  have labels_unique (a : V) (ha : a ∈ X) {i j : V} (hi : i ∈ D) (hj : j ∈ D)
      (ai : G.Adj a i) (aj : G.Adj a j) : i = j :=
    card_le_one_iff.mp (privatePorts a (xs ha) (mem_filter.mp ha).2)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hi).1,ai⟩,(mem_sdiff.mp hi).2⟩)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hj).1,aj⟩,(mem_sdiff.mp hj).2⟩)
  have support_size (a : V) (ha : a ∈ X) : (Graph189PortLabels.support G S a).card ≤ C.card+1 :=
    support_card_le (privatePorts a (xs ha) (mem_filter.mp ha).2)
  have degree_pair_bound (a : V) (ha : a ∈ X) (b : V) (hb : b ∈ Y) : G.dist a b ≤ 4 := by
    have c' (v : V) : G.distEven v ≤ 1+k := by simpa only [Nat.add_comm] using cap v
    have top := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=a) (v:=b)).trans
      (diameter_le_five hc c')
    have n5 : G.dist a b ≠ 5 := by
      intro eq
      rcases five_endpoints hc cap a b eq with h | h
      · exact (not_lt_of_ge (mem_filter.mp ha).2) h
      · exact (not_lt_of_ge (mem_filter.mp hb).2) h
    omega
  have representative (i : V) (hi : i ∈ D) : ∃ a ∈ X, G.Adj a i := by
    obtain ⟨a,ha,hk,edge⟩ := contacts i hi
    exact ⟨a,mem_filter.mpr ⟨ha,hk⟩,edge⟩
  have d_le : D.card ≤ k+1 := by
    obtain ⟨i,hi⟩ := remain
    obtain ⟨a,ha,_⟩ := representative i hi
    have hd := debit a (xs ha)
    have hp := support_size a ha
    omega
  have rEq : r + D.card = k+1 := Nat.sub_add_cancel d_le
  have opposite_row (i : V) (hi : i ∈ D) : (QB i).card ≤ r ∧
      PC.card + (QB i).card + GN.card ≤ r + (Z i).card := by
    obtain ⟨a,ha,ai⟩ := representative i hi
    let E := Y.filter (fun v => Even (G.dist a v))
    have hquota := debit a (xs ha)
    have hprivate := support_size a ha
    change E.card + S.card ≤ k + _ at hquota
    have Ecap : E.card ≤ r := by omega
    have sees (y : V) (hy : y ∈ Y) {j : V} (aj : G.Adj a j) (jy : G.Adj j y) : y ∈ E := by
      have ay : a ≠ y := by
        rintro rfl
        exact Finset.disjoint_left.mp sides.apart (xs ha) (ys hy)
      exact mem_filter.mpr ⟨hy,by simp [exact_two hc aj jy ay (sides.no_cross a (xs ha) y (ys hy))]⟩
    have common_even : PC ⊆ E := by
      intro y hy
      obtain ⟨hP,j,hj,edge⟩ := mem_filter.mp hy
      exact sees y (ps hP) (common a (xs ha) (mem_filter.mp ha).2 j hj) edge.symm
    have port_even : QB i ⊆ E := by
      intro y hy
      obtain ⟨hP,edge⟩ := mem_filter.mp hy
      exact sees y (ps (pds hP)) ai edge
    have nonport_even : GN \ Z i ⊆ E := by
      intro y hy
      obtain ⟨hg,notZ⟩ := mem_sdiff.mp hy
      obtain ⟨hn,ncommon⟩ := mem_filter.mp hg
      have hY := ns hn
      exact mem_filter.mpr ⟨hY,private_distance hc sides (xs ha) (ys hY)
        (degree_pair_bound a ha y hY) (fun j hj jn aj => labels_unique a ha (mem_sdiff.mpr ⟨hj,jn⟩) hi aj ai)
        (nonport y hn) ncommon (fun d => notZ (mem_filter.mpr ⟨hg,d⟩))⟩
    have dis1 : Disjoint PC (QB i) := by
      rw [Finset.disjoint_left]
      intro y hy hq
      exact (mem_sdiff.mp (mem_filter.mp hq).1).2 hy
    have dis2 : Disjoint (PC ∪ QB i) (GN \ Z i) := by
      rw [Finset.disjoint_left]
      intro y hy hn
      apply (mem_sdiff.mp (gs (mem_sdiff.mp hn).1)).2
      exact (mem_union.mp hy).elim (fun hc => pcs hc) (fun hq => pds (mem_filter.mp hq).1)
    have h := (card_le_card (union_subset (union_subset common_even port_even) nonport_even)).trans Ecap
    rw [card_union_of_disjoint dis2,card_union_of_disjoint dis1] at h
    have eq := card_sdiff_add_card_eq_card (filter_subset (fun v => G.dist i v = 2) GN)
    exact ⟨(card_le_card port_even).trans Ecap,by change (GN \ Z i).card + (Z i).card = GN.card at eq; omega⟩
  have ports : PD.card ≤ ∑ i ∈ D, (QB i).card := by
    have hsub : PD ⊆ D.biUnion QB := by
      intro y hy
      obtain ⟨hP,notC⟩ := mem_sdiff.mp hy
      obtain ⟨_,i,hi,edge⟩ := mem_filter.mp hP
      have ni : i ∉ C := fun hC => notC (mem_filter.mpr ⟨hP,i,hC,edge⟩)
      exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,ni⟩,mem_filter.mpr ⟨hy,edge.symm⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  have portsCap : PD.card ≤ D.card*r := ports.trans (by
    calc
      ∑ i ∈ D, (QB i).card ≤ ∑ _i ∈ D, r := Finset.sum_le_sum fun i hi => (opposite_row i hi).1
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul])
  have zSum : ∑ i ∈ D, (Z i).card ≤ X.card+D.card*(C.card+1) :=
    residual_even_windows hc sides C cap contacts privatePorts Z
      (fun _ _ y hy => ys (ns (gs (mem_filter.mp hy).1)))
      (fun _ _ _ hy => (mem_filter.mp hy).2)
  have rows : (∑ i ∈ D, (QB i).card) + D.card*(PC.card+GN.card) ≤
      D.card*r + ∑ i ∈ D, (Z i).card := by
    calc
      _ = ∑ i ∈ D, ((QB i).card+(PC.card+GN.card)) := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
      _ ≤ ∑ i ∈ D, (r+(Z i).card) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := (opposite_row i hi).2
        omega
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
  have nearCommon : HN.card ≤ C.card*k := by
    let T (i : V) := HN.filter (fun v => G.dist i v = 2)
    have incl : HN ⊆ C.biUnion T := by
      intro y hy
      obtain ⟨hn,ng⟩ := mem_sdiff.mp hy
      have h : ∃ i ∈ C, G.dist i y = 2 := by
        by_contra hnone
        exact ng (mem_filter.mpr ⟨hn,fun i hi he => hnone ⟨i,hi,he⟩⟩)
      obtain ⟨i,hi,edge⟩ := h
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hy,edge⟩⟩
    have bound (i : V) : (T i).card ≤ k := by
      simpa using two_layer_budget G (cap i) (T i) ∅ (disjoint_empty_right _)
        (fun v hv => (mem_filter.mp hv).2) (by simp)
    calc
      HN.card ≤ (C.biUnion T).card := card_le_card incl
      _ ≤ ∑ i ∈ C, (T i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ C, k := Finset.sum_le_sum fun i _ => bound i
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul]
  have net : PD.card + D.card*(PC.card+GN.card) ≤ D.card*r + X.card+D.card*(C.card+1) := by omega
  have partP : PD.card + PC.card = P.card := card_sdiff_add_card_eq_card pcs
  have partN : HN.card + GN.card = N.card := card_sdiff_add_card_eq_card gs
  have partY : N.card + P.card = Y.card := card_sdiff_add_card_eq_card ps
  have splitting : PD.card + (PC.card+GN.card) + HN.card = Y.card := by omega
  obtain ⟨i,ci⟩ := card_eq_one.mp one
  have iC : i∈C := ci ▸ mem_singleton_self _
  have H2 (y : V) (hy : y∈HN) : G.dist i y=2 := by
    obtain ⟨hn,ng⟩ := mem_sdiff.mp hy
    by_contra no
    exact ng (mem_filter.mpr ⟨hn,fun j hj => by
      have ji := mem_singleton.mp (ci ▸ hj)
      simpa only [ji] using no⟩)
  have spare (z : V) (zh : z∉HN) (z2 : G.dist i z=2) : HN.card+1 ≤ k := by
    have dis : Disjoint HN {z} := disjoint_singleton_right.mpr zh
    have h := two_layer_budget G (cap i) HN {z} dis H2 (fun v hv => mem_singleton.mp hv ▸ z2)
    simpa using h
  have save : PD.card=0 ∨ HN.card+1 ≤ k := by
    by_cases zero : PD.card=0
    · exact Or.inl zero
    right
    by_contra! full
    obtain ⟨v,vp⟩ := card_pos.mp (show 0 < PD.card by omega)
    have between (j : V) (dj : j∈D) : G.Adj i j := by
      obtain ⟨a,xa,aj⟩ := representative j dj
      have ai := common a (xs xa) (mem_filter.mp xa).2 i iC
      by_contra missing
      have distinct : i≠j := fun eq => (mem_sdiff.mp dj).2 (eq ▸ iC)
      have z2 := exact_two hc ai.symm aj distinct missing
      have jnot : j∉HN := fun jn => disjoint_left.mp sides.right_cut
        (ys (ns (mem_sdiff.mp jn).1)) (mem_sdiff.mp dj).1
      have h := spare j jnot z2
      omega
    obtain ⟨vP,vC⟩ := mem_sdiff.mp vp
    obtain ⟨vY,j,js,vj⟩ := mem_filter.mp vP
    have jc : j∉C := fun h => vC (mem_filter.mpr ⟨vP,j,h,vj⟩)
    have vnot : v∉HN := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 vP
    have iv : i≠v := fun eq => disjoint_left.mp sides.right_cut (ys vY) (eq ▸ csub iC)
    have no : ¬G.Adj i v := fun h => vC (mem_filter.mpr ⟨vP,i,iC,h.symm⟩)
    have z2 := exact_two hc (between j (mem_sdiff.mpr ⟨js,jc⟩)) vj.symm iv no
    have h := spare v vnot z2
    omega
  have two : D.card=2 := by omega
  rw [two] at net portsCap rEq
  rw [one] at net nearCommon
  change 2*Y.card+2≤6*k+X.card
  change 2 ≤ k at enough
  rcases save with low|spare <;> omega
end Graph189TwoResidual
end

section
open SimpleGraph Finset Graph189PositiveEvenCut
namespace Graph189FourCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {i v : V}
theorem private_recut (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (point : ∀x,G.distEven x≤1+G.secondSmallestDegree)
    (order : 4*G.secondSmallestDegree+S.card+1 ≤ Fintype.card V)
    (vb : v∈B) (high : G.secondSmallestDegree ≤ G.degree v) (support : S.filter (G.Adj v)={i})
    (many : G.secondSmallestDegree+1 ≤ S.card+(A∩G.neighborFinset i).card)
    (uniform : ∀ W F T : Finset V, Graph189CutSides.CutSides G W F T → T.card=G.vertexConnectivity →
      (W.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card≤
      (F.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card →
      ∀ y∈W,G.secondSmallestDegree ≤ G.degree y → 2≤(T.filter (G.Adj y)).card) : False := by
  classical
  let k := G.secondSmallestDegree
  have sm (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  obtain ⟨W,F,T,cut,sz,layout,_,_,vw,tag⟩ := sides.private_port_recut sm vb support (point v) many
  have mark : i∈S.filter (G.Adj v) := support ▸ mem_singleton_self i
  obtain ⟨si,vi⟩ := mem_filter.mp mark
  obtain ⟨a,aa,ai⟩ := (sides.contacts_of_minimum sm si).1
  let P := B.filter (G.Adj i)
  have port : P⊆evenOthers G a := by
    intro x xP
    obtain ⟨xb,ix⟩ := mem_filter.mp xP
    have dist := Graph189PortDifference.cross_two hc sides aa xb ai ix
    exact mem_even_others (fun e => disjoint_left.mp sides.apart aa (e ▸ xb)) (by rw [dist]; decide)
  have bound (u : V) : (evenOthers G u).card ≤ k := even_others_card (by simpa only [Nat.add_comm] using point u)
  have cover : W⊆P∪evenOthers G i := by
    intro x xw
    rw [layout] at xw
    rcases mem_insert.mp xw with rfl|inside
    · exact mem_union_left _ (mem_filter.mpr ⟨vb,vi.symm⟩)
    obtain ⟨xb,vx⟩ := mem_inter.mp inside
    by_cases ix : G.Adj i x
    · exact mem_union_left _ (mem_filter.mpr ⟨xb,ix⟩)
    have diff : x≠i := fun e => disjoint_left.mp sides.right_cut xb (e.symm ▸ si)
    have low := (hc i x).one_lt_dist_of_ne_of_not_adj diff.symm ix
    have upper := G.dist_le (Walk.cons vi.symm (Walk.cons ((G.mem_neighborFinset _ _).mp vx) Walk.nil))
    change G.dist i x≤2 at upper
    exact mem_union_right _ (mem_even_others diff (by rw [show G.dist i x=2 by omega]; decide))
  have lim := (card_le_card cover).trans (card_union_le _ _)
  have pmax := (card_le_card port).trans (bound a)
  have emax := bound i
  change 4*k+S.card+1 ≤ Fintype.card V at order
  have orientation := cut.high_orientation (by omega)
  have neq := uniform W F T cut (sz.trans minimum) orientation v vw high
  rw [tag,card_singleton] at neq
  omega
end Graph189FourCut
end
