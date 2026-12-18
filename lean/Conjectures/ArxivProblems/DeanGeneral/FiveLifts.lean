import Conjectures.ArxivProblems.DeanGeneral.FiveBlocks

/- Open Math Agents #72641, ivillar and contributors, Apache 2.0. Adapted for modulus five. -/
section M3
namespace DeanK5
open SimpleGraph
section Families
variable {V W : Type} {G : SimpleGraph V}
def AdmH (G : SimpleGraph V) (x y : V) (q : ℕ) (S : Set V) : Prop :=
  ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
    ∀ i : Fin q,∃ p : G.Walk x y,p.IsPath∧p.length=a+i.val*d∧∀ v∈p.support,v∈S
theorem AdmH.mono {x y : V} {q : ℕ} {S T : Set V} (h : AdmH G x y q S) (hST : S⊆T) :
    AdmH G x y q T:=by
  obtain ⟨a,d,ha,hd,h⟩:=h
  exact ⟨a,d,ha,hd,fun i=>(h i).elim fun p hp=>⟨p,hp.1,hp.2.1,fun v hv =>
    hST (hp.2.2 v hv)⟩⟩
theorem qx7 {H : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) {x y : W}
    {q : ℕ} (h : Adm0 H x y q) : AdmH G (f x) (f y) q (Set.range f):=by
  obtain ⟨a,d,ha,hd,h⟩:=h
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=h i
  refine ⟨p.map f,qb8 f hf hp,by rw [Walk.length_map,hl],fun v hv=>?_⟩
  rw [Walk.support_map,List.mem_map] at hv
  obtain ⟨w,-,rfl⟩:=hv
  exact ⟨w,rfl⟩
theorem AdmH.false (hG : Nf0 G) {x y : V} {A₁ A₂ : Set V}
    (h₁ : AdmH G x y 3 (insert x (insert y A₁))) (h₂ : AdmH G x y 3 (insert x (insert y A₂)))
    (hA : Disjoint A₁ A₂) : False:=by
  obtain ⟨a₁,d₁,ha₁,hd₁,h₁⟩:=h₁
  obtain ⟨a₂,d₂,ha₂,hd₂,h₂⟩:=h₂
  choose P hP using h₁
  choose Q hQ using h₂
  refine qe0 hG (b:=0) (by norm_num) (by norm_num) (by norm_num)
    hd₁ hd₂ P Q (fun i=>⟨(hP i).1,(hP i).2.1⟩) (fun j=>⟨(hQ j).1,(hQ j).2.1⟩)
    (fun i j v hv hw=>?_) (fun i j=>by rw [(hP i).2.1,(hQ j).2.1];omega)
  have h1:=(hP i).2.2 v hv
  have h2:=(hQ j).2.2 v hw
  simp only [Set.mem_insert_iff] at h1 h2
  by_contra hne
  push Not at hne
  exact Set.disjoint_left.mp hA ((h1.resolve_left hne.1).resolve_left hne.2)
    ((h2.resolve_left hne.1).resolve_left hne.2)
end Families
section Restore
variable {V W : Type}
theorem qan4 [Fintype W] (h : 3 < Fintype.card W) (a b c : W) :
    ∃ v,v≠a∧v≠b∧v≠c:=by
  classical
  obtain ⟨v,-,hv⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={a,b,c})
    (t:=Finset.univ) (by rw [Finset.card_univ];exact lt_of_le_of_lt Finset.card_le_three h)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
  exact ⟨v,hv.1,hv.2.1,hv.2.2⟩
theorem qak1 (coy : COYFive) [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {x y : W} (hr : Rt0 H x y) (hW : 4≤ Fintype.card W) {q : ℕ} (hq1 : 1≤ q) (hq4 : q≤ 4)
    {Z : Finset W} (_hxZ : x∉Z) (_hyZ : y∉Z) (hq : ∀ v,v≠x→ v≠y→ q≤ H.degree v)
    (hq' : ∀ v,v≠x→ v≠y→ v∉Z→ q+1≤ H.degree v) :
    (Z.card≤ 1→ Adm0 H x y q) ∧
      (2≤ Z.card→ Adm0 (av0 H Z) (some x) (some y) q):=by
  refine ⟨fun hZ=>?_,fun hZ=>?_⟩
  · have : Nonempty W:=⟨x⟩
    obtain ⟨a,ha⟩:=Finset.card_le_one_iff_subset_singleton.mp hZ
    obtain ⟨w,hwx,hwy,hwa⟩:=qan4 (by omega) x y a
    refine coy W H x y (some a) q hq1 hq4 hr
      ⟨w,hwx,hwy,fun h=>hwa (Option.some_injective _ h).symm⟩
      fun v hvx hvy hva=>hq' v hvx hvy fun hv=>hva ?_
    rw [Finset.mem_singleton.mp (ha hv)]
  · obtain ⟨w,hwx,hwy⟩:=qf8 (by omega) x y
    refine coy (Option W) (av0 H Z) (some x) (some y) (some none) q hq1 hq4
      (qt6 hr hZ) ⟨some w,by simpa using hwx,by simpa using hwy,by simp⟩ ?_
    rintro (_|v) hvx hvy hvn
    · exact absurd rfl hvn
    · rw [qi2]
      have hvx' : v≠x:=fun h=>hvx (h ▸ rfl)
      have hvy' : v≠y:=fun h=>hvy (h ▸ rfl)
      split_ifs with hvZ
      · exact Nat.add_le_add_right (hq v hvx' hvy') 1
      · exact (hq' v hvx' hvy' hvZ).trans (Nat.le_add_right _ _)
variable {B : SimpleGraph V}
theorem qq2 [DecidableEq V] (coy : COYFive) {X : Finset V}
    {H : SimpleGraph (X : Set V)} [DecidableRel H.Adj] (hHB : H≤ B.induce (X : Set V))
    {x y : (X : Set V)} (hr : Rt0 H x y) (hX : 4≤ X.card) {q : ℕ} (hq1 : 1≤ q)
    (hq4 : q≤ 4) {Z : Finset (X : Set V)} (hxZ : x∉Z) (hyZ : y∉Z)
    (hq : ∀ v,v≠x→ v≠y→ q≤ H.degree v)
    (hq' : ∀ v,v≠x→ v≠y→ v∉Z→ q+1≤ H.degree v) {c : Option V}
    (hcX : ∀ cv,c=some cv→ cv∉X) (hcZ : ∀ v∈Z,∃ cv,c=some cv∧B.Adj cv v.1) :
    AdmH B x.1 y.1 q ((X : Set V)∪{v|2≤ Z.card∧c=some v}):=by
  obtain ⟨h1,h2⟩:=qak1 coy hr (by simpa using hX) hq1 hq4 hxZ hyZ hq hq'
  by_cases hZ : 2≤ Z.card
  · obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0 < Z.card)
    obtain ⟨cv,hcv,-⟩:=hcZ z hz
    have hadj : ∀ v∈Z,B.Adj cv v.1:=fun v hv=>by
      obtain ⟨cv',hcv',h⟩:=hcZ v hv
      obtain rfl : cv=cv':=Option.some_injective _ (hcv.symm.trans hcv')
      exact h
    let f : av0 H Z →g B:=⟨fun o=>o.elim cv Subtype.val,fun {a b} h=>by
      rcases a with _|a <;> rcases b with _|b
      exacts [absurd h adjoin_not_adj_none,hadj b h,(hadj a h).symm,hHB h]⟩
    have hf : Function.Injective f:=by
      rintro (_|a) (_|b) h
      · rfl
      · exact (hcX cv hcv (by rw [show cv=b.1 from h];exact b.2)).elim
      · exact (hcX cv hcv (by rw [← show a.1=cv from h];exact a.2)).elim
      · exact congrArg some (Subtype.ext h)
    refine (qx7 f hf (h2 hZ)).mono ?_
    rintro _ ⟨_|v,rfl⟩
    · exact Or.inr ⟨hZ,hcv⟩
    · exact Or.inl v.2
  · refine (qx7 ((Embedding.induce (X : Set V)).toHom.comp (Hom.ofLE hHB))
      (fun a b h=>Subtype.ext h) (h1 (by omega))).mono ?_
    rintro _ ⟨v,rfl⟩
    exact Or.inl v.2
theorem qa5 [DecidableRel B.Adj] (X : Finset V) (v : (X : Set V)) :
    (B.induce (X : Set V)).degree v=(X.filter (B.Adj v.1)).card:=by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _=>w.1) (fun w hw=>?_) (fun a _ b _ h=>Subtype.ext h)
    (fun b hb=>?_)
  · rw [mem_neighborFinset] at hw
    exact Finset.mem_filter.mpr ⟨w.2,hw⟩
  · obtain ⟨hbX,hb⟩:=Finset.mem_filter.mp hb
    exact ⟨⟨b,hbX⟩,(mem_neighborFinset _ _ _).mpr hb,rfl⟩
theorem qc3 [DecidableRel B.Adj] {X : Finset V} {v : V} (hv : v∈X) :
    (X.filter (B.Adj v)).card < X.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v,hv,B.irrefl⟩)
theorem qb5 [Fintype V] [DecidableRel B.Adj] (v : V) :
    B.degree v=(Finset.univ.filter (B.Adj v)).card:=by
  rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
theorem qal8 [DecidableEq V] [DecidableRel B.Adj] (coy : COYFive) {X : Finset V} {x y : V}
    (hx : x∈X) (hy : y∈X) (hr : Rt0 (B.induce (X : Set V)) ⟨x,hx⟩ ⟨y,hy⟩)
    {Z : Finset V} {c : Option V} (hZ : ∀ v∈Z,v∈X∧v≠x∧v≠y)
    (hcX : ∀ cv,c=some cv→ cv∉X) (hcZ : ∀ v∈Z,∃ cv,c=some cv∧B.Adj cv v)
    (h3 : ∀ v∈X,v≠x→ v≠y→ 3≤ (X.filter (B.Adj v)).card)
    (h4 : ∀ v∈X,v≠x→ v≠y→ v∉Z→ 4≤ (X.filter (B.Adj v)).card) :
    AdmH B x y 3 ((X : Set V)∪{v|2≤ Z.card∧c=some v}):=by
  set Z' : Finset (X : Set V):=Finset.univ.filter fun v=>v.1∈Z with hZ'
  have hcard : Z'.card=Z.card:=Finset.card_bij (fun v _=>v.1)
    (fun v hv=>(Finset.mem_filter.mp hv).2) (fun a _ b _ h=>Subtype.ext h)
    (fun b hb=>⟨⟨b,(hZ b hb).1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩)
  have hne : ∀ {v : (X : Set V)} {a : V} {ha : a∈X},v≠⟨a,ha⟩→ v.1≠a :=
    fun h h'=>h (Subtype.ext h')
  obtain ⟨w,hwx,hwy⟩:=qf8 hr.2.1 ⟨x,hx⟩ ⟨y,hy⟩
  have hX : 4≤ X.card:=by
    have:=h3 w.1 w.2 (hne hwx) (hne hwy)
    have:=qc3 (B:=B) w.2
    omega
  have h:=qq2 coy le_rfl hr hX (q:=3) (by norm_num) (by norm_num) (Z:=Z')
    (fun h=>(hZ x (Finset.mem_filter.mp h).2).2.1 rfl)
    (fun h=>(hZ y (Finset.mem_filter.mp h).2).2.2 rfl)
    (fun v h1 h2=>by rw [qa5];exact h3 v.1 v.2 (hne h1) (hne h2))
    (fun v h1 h2 h3'=>by
      rw [qa5]
      exact h4 v.1 v.2 (hne h1) (hne h2) fun h =>
        h3' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    hcX (fun v hv=>hcZ v.1 (Finset.mem_filter.mp hv).2)
  rwa [hcard] at h
end Restore
section Sides
variable {V : Type} {B : SimpleGraph V}
theorem qf9 {T C : Finset V} (hl : Lk0 B T) (hCT : C⊆T) {c u : V} (hc : c∈C)
    (hu : u∈T) (huC : u∉C) : ∃ a∈C,∃ d∈T,d∉C∧B.Adj a d:=by
  by_contra hno
  push Not at hno
  obtain ⟨p,hp⟩:=hl c (hCT hc) u hu
  exact huC (qb9 (D:=fun w=>w∉T) (fun a ha w hw=>(em (w∈T)).imp
    (fun hwT=>not_not.mp fun hwC=>hno a ha w hwT hwC hw) id) p hc
    (fun a ha h=>h (hp a ha)) u p.end_mem_support)
theorem qi7 (Y : Finset V) {u : V} (hu : u∈Y) :
    ∃ Q⊆Y,(∀ a,a∈Q↔Rc0 B Y u a)∧Lk0 B Q ∧
      ∀ q∈Q,∀ d∈Y,B.Adj q d→ d∈Q:=by
  classical
  have hcl : ∀ q∈Y.filter (Rc0 B Y u),∀ d∈Y,B.Adj q d→ d∈Y.filter (Rc0 B Y u) :=
    fun q hq d hd h=>Finset.mem_filter.mpr ⟨hd,(Finset.mem_filter.mp hq).2.trans
      (Rc0.adj (Finset.mem_filter.mp hq).1 hd h)⟩
  refine ⟨_,Finset.filter_subset _ _,fun a=>⟨fun h=>(Finset.mem_filter.mp h).2,
    fun h=>Finset.mem_filter.mpr ⟨h.right_mem,h⟩⟩,qa4 u fun a ha=>?_,hcl⟩
  obtain ⟨p,hp⟩:=(Finset.mem_filter.mp ha).2
  exact ⟨p,qb9 (D:=fun w=>w∉Y) (fun q hq w hw=>(em (w∈Y)).imp
    (fun h=>hcl q hq w h hw) id) p (Finset.mem_filter.mpr ⟨hu,Rc0.refl hu⟩)
    (fun a ha h=>h (hp a ha))⟩
theorem qad6 [DecidableEq V] {X K Y Q : Finset V} {x y : V}
    (hY : ∀ d,d∈Y↔d∈X∧d≠x∧d≠y∧d∉K) (hQY : Q⊆Y)
    (hQcl : ∀ q∈Q,∀ d∈Y,B.Adj q d→ d∈Q) (hQne : Q.Nonempty)
    (hl : Lk0 B (X\insert y K)) (hx : x∈X) (hxy : x≠y) (hxK : x∉K) :
    ∃ q∈Q,B.Adj x q:=by
  obtain ⟨q₀,hq₀⟩:=hQne
  have hsub : Q⊆X\insert y K:=fun q hq=>by
    obtain ⟨h1,-,h2,h3⟩:=(hY q).mp (hQY hq)
    simp [h1,h2,h3]
  obtain ⟨a,ha,d,hd,hdQ,had⟩:=qf9 hl hsub hq₀
    (by simp [hx,hxy,hxK] : x∈X\insert y K) (fun h=>((hY x).mp (hQY h)).2.1 rfl)
  by_cases hdx : d=x
  · exact ⟨a,ha,hdx ▸ had.symm⟩
  · simp only [Finset.mem_sdiff,Finset.mem_insert,not_or] at hd
    exact absurd (hQcl a ha d ((hY d).mpr ⟨hd.1,hdx,hd.2.1,hd.2.2⟩) had) hdQ
theorem qaj4 [DecidableEq V] [DecidableRel B.Adj] (coy : COYFive) {X K Y Q : Finset V}
    {x y : V} {c : Option V} (hx : x∈X) (hy : y∈X) (hxy : x≠y) (hxK : x∉K)
    (hyK : y∉K) (hK1 : K.card≤ 1) (hY : ∀ d,d∈Y↔d∈X∧d≠x∧d≠y∧d∉K)
    (hl : ∀ w,Lk0 B (X\insert w K)) (hQY : Q⊆Y) (hQ : Lk0 B Q) (hQne : Q.Nonempty)
    (hQcl : ∀ q∈Q,∀ d∈Y,B.Adj q d→ d∈Q)
    (hδ : ∀ v∈Q,4≤ (X.filter (B.Adj v)).card)
    (hcX : ∀ cv,c=some cv→ cv∉insert x (insert y Q))
    (hcZ : ∀ v∈Q,(X.filter (B.Adj v)).card≤ 4→ (∃ k∈K,B.Adj v k) →
      ∃ cv,c=some cv∧B.Adj cv v) :
    AdmH B x y 3 (insert x (insert y ((Q : Set V)∪{v|c=some v}))):=by
  have hQ' : ∀ q∈Q,q∈X∧q≠x∧q≠y∧q∉K:=fun q hq=>(hY q).mp (hQY hq)
  have hcl : ∀ q∈Q,∀ d∈X,B.Adj q d→ d=x∨d=y∨d∈Q∨d∈K:=by
    intro q hq d hd h
    by_contra hn
    push Not at hn
    exact hn.2.2.1 (hQcl q hq d ((hY d).mpr ⟨hd,hn.1,hn.2.1,hn.2.2.2⟩) h)
  have hxQ : x∉Q:=fun h=>(hQ' x h).2.1 rfl
  have hyQ : y∉Q:=fun h=>(hQ' y h).2.2.1 rfl
  have hcut : ∀ w∈Q,∀ C⊆Q.erase w,C.Nonempty →
      (∀ a∈C,∀ d∈Q.erase w,B.Adj a d→ d∈C)→ ∃ a∈C,B.Adj a x∨B.Adj a y:=by
    intro w hw C hC hCne hCcl
    by_contra hno
    push Not at hno
    obtain ⟨c₀,hc₀⟩:=hCne
    have hsub : C⊆X\insert w K:=fun a ha=>by
      have h1:=hC ha
      obtain ⟨h2,-,-,h3⟩:=hQ' a (Finset.mem_of_mem_erase h1)
      simp [h2,h3,Finset.ne_of_mem_erase h1]
    obtain ⟨a,ha,d,hd,hdC,had⟩:=qf9 (hl w) hsub hc₀
      (by simp [hx,hxK,show x≠w from fun h=>hxQ (h ▸ hw)] : x∈X\insert w K)
      (fun h=>hxQ (Finset.mem_of_mem_erase (hC h)))
    simp only [Finset.mem_sdiff,Finset.mem_insert,not_or] at hd
    rcases hcl a (Finset.mem_of_mem_erase (hC ha)) d hd.1 had with h|h|hdQ|hdK
    · exact (hno a ha).1 (h ▸ had)
    · exact (hno a ha).2 (h ▸ had)
    · exact hdC (hCcl a ha d (Finset.mem_erase.mpr ⟨hd.2.1,hdQ⟩) had)
    · exact hd.2.2 hdK
  have hr:=rooted_delEdge_iff.mp (qak0 hxy hxQ hyQ hQ
    (qad6 hY hQY hQcl hQne (hl y) hx hxy hxK)
    (qad6 (fun d=>by rw [hY d];tauto) hQY hQcl hQne (hl x) hy hxy.symm hyK)
    hcut (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hmem : ∀ v∈insert x (insert y Q),v≠x→ v≠y→ v∈Q:=fun v hv h1 h2=>by
    simp only [Finset.mem_insert] at hv
    tauto
  have hside : ∀ v∈Q,(X.filter (B.Adj v)).card ≤
      ((insert x (insert y Q)).filter (B.Adj v)).card+(K.filter (B.Adj v)).card :=
    fun v hv=>by
      refine (Finset.card_le_card fun d hd=>?_).trans (Finset.card_union_le _ _)
      obtain ⟨hdX,hvd⟩:=Finset.mem_filter.mp hd
      rcases hcl v hv d hdX hvd with rfl|rfl|h|h
      · simp [hvd]
      · simp [hvd]
      · simp [h,hvd]
      · simp [h,hvd]
  refine (qal8 coy _ _ hr (c:=c)
    (Z:=Q.filter fun v=>(X.filter (B.Adj v)).card≤ 4∧∃ k∈K,B.Adj v k)
    (fun v hv=>have hv:=(Finset.mem_filter.mp hv).1
      ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv),(hQ' v hv).2.1,(hQ' v hv).2.2.1⟩)
    hcX (fun v hv=>hcZ v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2.1
      (Finset.mem_filter.mp hv).2.2)
    (fun v hv h1 h2=>?_) (fun v hv h1 h2 hvZ=>?_)).mono ?_
  · have:=hside v (hmem v hv h1 h2)
    have:=hδ v (hmem v hv h1 h2)
    have:=(Finset.card_filter_le K (B.Adj v)).trans hK1
    omega
  · have hvQ:=hmem v hv h1 h2
    have hs:=hside v hvQ
    have:=hδ v hvQ
    have:=(Finset.card_filter_le K (B.Adj v)).trans hK1
    rcases (K.filter (B.Adj v)).eq_empty_or_nonempty with h|⟨k,hk⟩
    · rw [h,Finset.card_empty] at hs
      omega
    · have : ¬ (X.filter (B.Adj v)).card≤ 4:=fun h' =>
        hvZ (Finset.mem_filter.mpr ⟨hvQ,h',k,Finset.mem_filter.mp hk⟩)
      omega
  · intro v hv
    simp only [Set.mem_union,Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe,
      Set.mem_ofPred_eq] at hv ⊢
    tauto
theorem qao9 [DecidableEq V] [DecidableRel B.Adj] (coy : COYFive) (hB : Nf0 B)
    {X K : Finset V} {x y : V} {e c : Option V} (hx : x∈X) (hy : y∈X) (hxy : x≠y)
    (hxK : x∉K) (hyK : y∉K) (he : ∀ k,e=some k↔k∈K) (hKX : K⊆X)
    (hcX : ∀ cv,c=some cv→ cv∉X) (hl : ∀ w,Lk0 B (X\insert w K))
    (hδ : ∀ v∈X,v≠x→ v≠y→ v∉K→ 4≤ (X.filter (B.Adj v)).card)
    (hD : ∀ v∈X,(X.filter (B.Adj v)).card≤ 4→ (∃ k∈K,B.Adj v k) →
      ∃ cv,c=some cv∧B.Adj cv v)
    (hcut : ¬ Lk0 B (X\insert x (insert y K))) : False:=by
  have hY : ∀ d,d∈X\insert x (insert y K)↔d∈X∧d≠x∧d≠y∧d∉K :=
    fun d=>by simp
  have hK1 : K.card≤ 1:=Finset.card_le_one.mpr fun a ha b hb =>
    Option.some_injective _ (((he a).mpr ha).symm.trans ((he b).mpr hb))
  simp only [Lk0,not_forall] at hcut
  obtain ⟨u,hu,v,hv,huv⟩:=hcut
  obtain ⟨Q₁,hQ₁Y,hQ₁r,hQ₁,hQ₁cl⟩:=qi7 (B:=B) _ hu
  obtain ⟨Q₂,hQ₂Y,hQ₂r,hQ₂,hQ₂cl⟩:=qi7 (B:=B) _ hv
  have hQ : ∀ {Q},Q⊆X\insert x (insert y K)→ ∀ w∈Q,w∈X∧w≠x∧w≠y∧w∉K :=
    fun hQY w hw=>(hY w).mp (hQY hw)
  have hδQ : ∀ {Q},Q⊆X\insert x (insert y K)→ ∀ w∈Q,4≤ (X.filter (B.Adj w)).card :=
    fun hQY w hw=>have h:=hQ hQY w hw;hδ w h.1 h.2.1 h.2.2.1 h.2.2.2
  have h₁:=qaj4 coy (c:=e) hx hy hxy hxK hyK hK1 hY hl hQ₁Y hQ₁
    ⟨u,(hQ₁r u).mpr (Rc0.refl hu)⟩ hQ₁cl (hδQ hQ₁Y) (fun k hk h=>by
      have hkK:=(he k).mp hk
      simp only [Finset.mem_insert] at h
      rcases h with rfl|rfl|h
      exacts [hxK hkK,hyK hkK,(hQ hQ₁Y k h).2.2.2 hkK])
    (fun w _ _ ⟨k,hk,hwk⟩=>⟨k,(he k).mpr hk,hwk.symm⟩)
  have h₂:=qaj4 coy (c:=c) hx hy hxy hxK hyK hK1 hY hl hQ₂Y hQ₂
    ⟨v,(hQ₂r v).mpr (Rc0.refl hv)⟩ hQ₂cl (hδQ hQ₂Y) (fun cv hcv h=>hcX cv hcv (by
      simp only [Finset.mem_insert] at h
      rcases h with rfl|rfl|h
      exacts [hx,hy,(hQ hQ₂Y cv h).1]))
    (fun w hw=>hD w (hQ hQ₂Y w hw).1)
  refine h₁.false hB h₂ (Set.disjoint_left.mpr fun a ha hb=>?_)
  simp only [Set.mem_union,Finset.mem_coe,Set.mem_ofPred_eq] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact huv (((hQ₁r a).mp ha).trans ((hQ₂r a).mp hb).symm)
  · exact hcX a hb (hQ hQ₁Y a ha).1
  · exact (hQ hQ₂Y a hb).2.2.2 ((he a).mp ha)
  · exact hcX a hb (hKX ((he a).mp ha))
theorem qak3 [DecidableEq V] [DecidableRel B.Adj] (coy : COYFive) (hB : Nf0 B)
    {U : Finset V} {c : Option V} (hcU : ∀ cv,c=some cv→ cv∉U)
    (hδ : ∀ v∈U,4≤ (U.filter (B.Adj v)).card)
    (hD : ∀ v∈U,(U.filter (B.Adj v)).card≤ 4→ ∃ cv,c=some cv∧B.Adj cv v)
    (L2 : ∀ T : Finset V,T.card < 2→ Lk0 B (U\T)) :
    ∀ T : Finset V,T.card < 4→ Lk0 B (U\T):=by
  have reduce : ∀ {k : ℕ},(∀ T : Finset V,T.card < k→ Lk0 B (U\T)) →
      ∀ T : Finset V,T.card≤ k→ ¬ T⊆U→ Lk0 B (U\T):=by
    intro k hk T hT hTU
    obtain ⟨t,htT,htU⟩:=Finset.not_subset.mp hTU
    have : U\T=U\T.erase t:=by
      ext a
      simp only [Finset.mem_sdiff,Finset.mem_erase,not_and]
      exact ⟨fun h=>⟨h.1,fun _=>h.2⟩,fun h=>⟨h.1,h.2 fun hat=>htU (hat ▸ h.1)⟩⟩
    rw [this]
    exact hk _ (by rw [Finset.card_erase_of_mem htT];have:=Finset.card_pos.mpr ⟨t,htT⟩;omega)
  have L3 : ∀ T : Finset V,T.card < 3→ Lk0 B (U\T):=by
    intro T hT
    by_cases hTU : T⊆U
    · rcases (by omega : T.card < 2∨T.card=2) with h|h
      · exact L2 T h
      · obtain ⟨x,y,hxy,rfl⟩:=Finset.card_eq_two.mp h
        by_contra hno
        exact qao9 coy hB (K:=∅) (e:=none) (c:=none) (hTU (by simp)) (hTU (by simp)) hxy
          (by simp) (by simp) (by simp) (Finset.empty_subset _) (by simp)
          (fun w=>L2 _ (by simp)) (fun v hv _ _ _=>hδ v hv) (by simp) (by simpa using hno)
    · exact reduce L2 T (by omega) hTU
  intro T hT
  by_cases hTU : T⊆U
  · rcases (by omega : T.card < 3∨T.card=3) with h|h
    · exact L3 T h
    · obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩:=Finset.card_eq_three.mp h
      by_contra hno
      exact qao9 coy hB (K:={z}) (e:=some z) (c:=c) (hTU (by simp)) (hTU (by simp)) hxy
        (by simpa using hxz) (by simpa using hyz)
        (fun k=>by rw [Option.some_inj,Finset.mem_singleton,eq_comm])
        (Finset.singleton_subset_iff.mpr (hTU (by simp))) hcU
        (fun w=>L3 _ (Finset.card_le_two.trans_lt (by norm_num))) (fun v hv _ _ _=>hδ v hv)
        (fun v hv h _=>hD v hv h) hno
  · exact reduce L3 T (by omega) hTU
theorem kConn_induce_iff [DecidableEq V] {U : Finset V} {k : ℕ} :
    Kc0 (B.induce (U : Set V)) k ↔
      k < U.card∧∀ T : Finset V,T.card < k→ Lk0 B (U\T):=by
  have hc : Fintype.card (U : Set V)=U.card:=by simp
  rw [kConn_iff_linked,hc]
  refine and_congr_right fun _=>⟨fun h T hT u hu v hv=>?_,fun h T hT u hu v hv=>?_⟩
  · have hu':=Finset.mem_sdiff.mp hu
    have hv':=Finset.mem_sdiff.mp hv
    have hT' : (Finset.univ.filter fun a : (U : Set V)=>a.1∈T).card < k :=
      lt_of_le_of_lt (Finset.card_le_card_of_injOn Subtype.val
        (fun a ha=>(Finset.mem_filter.mp ha).2) (fun a _ b _ h=>Subtype.ext h)) hT
    exact (h _ hT' ⟨u,hu'.1⟩ (by simp [hu'.2]) ⟨v,hv'.1⟩ (by simp [hv'.2])).map
      (Embedding.induce (G:=B) _).toHom fun a ha=>Finset.mem_sdiff.mpr ⟨a.2,fun h' =>
        Finset.mem_compl.mp ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)⟩
  · have hT' : (T.map (Function.Embedding.subtype _)).card < k:=by rwa [Finset.card_map]
    have hm : ∀ a : (U : Set V),a∉T→ a.1∈U\T.map (Function.Embedding.subtype _) :=
      fun a ha=>Finset.mem_sdiff.mpr ⟨a.2,fun h=>by
        obtain ⟨b,hb,hba⟩:=Finset.mem_map.mp h
        exact ha (Subtype.ext hba ▸ hb)⟩
    obtain ⟨p,hp⟩:=h _ hT' u.1 (hm u (Finset.mem_compl.mp hu)) v.1
      (hm v (Finset.mem_compl.mp hv))
    obtain ⟨q,-,hq⟩:=qv2 (Embedding.induce (U : Set V)) p u v rfl rfl fun a ha =>
      ⟨⟨a,(Finset.mem_sdiff.mp (hp a ha)).1⟩,rfl⟩
    refine ⟨q,fun a ha=>Finset.mem_compl.mpr fun haT=>?_⟩
    have : a.1∈p.support:=by
      rw [← hq]
      exact List.mem_map_of_mem ha
    exact (Finset.mem_sdiff.mp (hp _ this)).2 (Finset.mem_map_of_mem _ haT)
end Sides
structure H40 {V : Type} [Fintype V] [DecidableEq V] (B : SimpleGraph V)
    [DecidableRel B.Adj] where
  U : Finset V
  c : Option V
  hc_not_mem : ∀ v,c=some v→ v∉U
  hc_compl : ∀ v,v∈U∨c=some v
  hconn4 : Kc0 (B.induce (U : Set V)) 4
  hdeg4 : ∀ v : (U : Set V),4≤ (B.induce (U : Set V)).degree v
  D : Finset (U : Set V)
  hD_def : ∀ v : (U : Set V),v∈D↔(B.induce (U : Set V)).degree v=4
  hD_card : D.card≤ 4
  hD_adj : ∀ v∈D,∃ cv,c=some cv∧B.Adj cv v.val
  hdeg5_off_D : ∀ v : (U : Set V),v∉D→ 5≤ (B.induce (U : Set V)).degree v
section Host
variable {V : Type} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
theorem qw4 (coy : COYFive) (hB : Nf0 B) {U : Finset V} {c : Option V}
    (hcU : ∀ v,c=some v→ v∉U) (hcomp : ∀ v,v∈U∨c=some v) (hUne : U.Nonempty)
    (hδ : ∀ v∈U,4≤ (U.filter (B.Adj v)).card)
    (hD : ∀ v∈U,(U.filter (B.Adj v)).card≤ 4→ ∃ cv,c=some cv∧B.Adj cv v)
    (hDc : (U.filter fun v=>(U.filter (B.Adj v)).card≤ 4).card≤ 4)
    (L2 : ∀ T : Finset V,T.card < 2→ Lk0 B (U\T)) : Nonempty (H40 B):=by
  have hU5 : 4 < U.card:=by
    obtain ⟨v,hv⟩:=hUne
    have:=hδ v hv
    have:=qc3 (B:=B) hv
    omega
  refine ⟨⟨U,c,hcU,hcomp,kConn_induce_iff.mpr ⟨hU5,qak3 coy hB hcU hδ hD L2⟩,
    fun v=>by rw [qa5];exact hδ v.1 v.2,
    Finset.univ.filter fun v=>(B.induce (U : Set V)).degree v=4,fun v=>by simp,
    ?_,fun v hv=>?_,fun v hv=>?_⟩⟩
  · refine le_trans (Finset.card_le_card_of_injOn (fun v=>v.1) (fun v hv=>?_)
      (fun a _ b _ h=>Subtype.ext h)) hDc
    have h4:=(Finset.mem_filter.mp hv).2
    rw [qa5] at h4
    exact Finset.mem_filter.mpr ⟨v.2,h4.le⟩
  · have h4:=(Finset.mem_filter.mp hv).2
    rw [qa5] at h4
    exact hD v.1 v.2 h4.le
  · have h4:=hδ v.1 v.2
    have hne : (B.induce (U : Set V)).degree v≠4:=fun h =>
      hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rw [qa5] at hne ⊢
    omega
theorem qap5 (coy : COYFive) (B : SimpleGraph V) [DecidableRel B.Adj] (h2 : Kc0 B 2)
    (hB : Nf0 B) (hdeg : ∃ opt : Option V,∀ v : V,opt≠some v→ 5≤ B.degree v) :
    Nonempty (H40 B):=by
  have hB2 : ∀ T : Finset V,T.card < 2→ Lk0 B (Finset.univ\T):=fun T hT=>by
    have:=(kConn_iff_linked.mp h2).2 T hT
    rwa [Finset.compl_eq_univ_sdiff] at this
  have hdf:=qb5 (B:=B)
  have hne : (Finset.univ : Finset V).Nonempty:=Finset.univ_nonempty_iff.mpr
    (Fintype.card_pos_iff.mp (by have:=h2.1;omega))
  by_cases hall : ∀ v,5≤ B.degree v
  · have h5 : ∀ v,5≤ (Finset.univ.filter (B.Adj v)).card:=fun v=>hdf v ▸ hall v
    refine qw4 coy hB (U:=Finset.univ) (c:=none) (fun v h=>absurd h (by simp))
      (fun v=>Or.inl (Finset.mem_univ v)) hne (fun v _=>(h5 v).trans' (by norm_num))
      (fun v _ h=>absurd (h5 v) (by omega)) ?_ hB2
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ h=>absurd (h5 v)
      (by omega))]
    exact Nat.zero_le _
  push Not at hall
  obtain ⟨cv,hcv⟩:=hall
  obtain ⟨opt,hopt⟩:=hdeg
  have hoc : opt=some cv:=by
    by_contra h
    exact absurd (hopt cv h) (by omega)
  have h5 : ∀ v,v≠cv→ 5≤ (Finset.univ.filter (B.Adj v)).card:=fun v hv =>
    hdf v ▸ hopt v (by rw [hoc];exact fun h=>hv (Option.some_injective _ h).symm)
  have hsub : ∀ v,Finset.univ.filter (B.Adj v) ⊆
      insert cv ((Finset.univ.erase cv).filter (B.Adj v)):=fun v a ha=>by
    by_cases hac : a=cv
    · exact hac ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (by simpa [hac] using ha)
  have hlow : ∀ v,v≠cv→ ((Finset.univ.erase cv).filter (B.Adj v)).card≤ 4 →
      B.Adj cv v:=fun v hv h=>by
    by_contra hadj
    have hsub' : Finset.univ.filter (B.Adj v)⊆(Finset.univ.erase cv).filter (B.Adj v) :=
      fun a ha=>by
        have:=(Finset.mem_filter.mp ha).2
        simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true]
        exact ⟨fun h=>hadj (h ▸ this.symm),this⟩
    have:=(h5 v hv).trans (Finset.card_le_card hsub')
    omega
  refine qw4 coy hB (U:=Finset.univ.erase cv) (c:=some cv)
    (fun v h=>by rw [Option.some_inj] at h;simp [h])
    (fun v=>(em (v=cv)).elim (fun h=>Or.inr (by rw [h])) fun h=>Or.inl (by simp [h]))
    ⟨_,Finset.mem_erase.mpr ⟨(qf8 h2.1 cv cv).choose_spec.1,Finset.mem_univ _⟩⟩
    (fun v hv=>?_) (fun v hv h=>⟨cv,rfl,hlow v (Finset.ne_of_mem_erase hv) h⟩) ?_ ?_
  · have:=(h5 v (Finset.ne_of_mem_erase hv)).trans
      ((Finset.card_le_card (hsub v)).trans (Finset.card_insert_le _ _))
    omega
  · refine le_trans (Finset.card_le_card fun v hv=>?_) ((hdf cv).symm.le.trans (by omega))
    obtain ⟨hv,h⟩:=Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlow v (Finset.ne_of_mem_erase hv) h⟩
  · intro T hT
    have hUT : Finset.univ.erase cv\T=Finset.univ\insert cv T:=by
      ext a
      simp
    rw [hUT]
    by_contra hno
    have hc2 : 2≤ (insert cv T).card:=by
      by_contra h
      exact hno (hB2 _ (by omega))
    have hcT : cv∉T:=fun h=>by
      rw [Finset.insert_eq_of_mem h] at hc2
      omega
    rw [Finset.card_insert_of_notMem hcT] at hc2
    obtain ⟨w,rfl⟩:=Finset.card_eq_one.mp (by omega : T.card=1)
    exact qao9 coy hB (K:=∅) (e:=none) (c:=none) (Finset.mem_univ cv)
      (Finset.mem_univ w) (fun h=>hcT (by simp [h])) (by simp) (by simp) (by simp)
      (Finset.empty_subset _) (by simp) (fun w=>hB2 _ (by simp))
      (fun v _ hv _ _=>(h5 v hv).trans' (by norm_num)) (by simp) (by simpa using hno)
namespace H40
variable (h : H40 B)
theorem card_U : 5≤ h.U.card:=(kConn_induce_iff.mp h.hconn4).1
theorem linked : ∀ T : Finset V,T.card < 4→ Lk0 B (h.U\T) :=
  (kConn_induce_iff.mp h.hconn4).2
theorem qam7 (hc : h.c=none) : h.D=∅ :=
  Finset.eq_empty_of_forall_notMem fun v hv=>by
    obtain ⟨cv,hcv,-⟩:=h.hD_adj v hv
    simp [hc] at hcv
theorem restore_on_sub (coy : COYFive) {X : Finset V} (hXU : X⊆h.U) {x y : V} (hx : x∈X)
    (hy : y∈X) (hr : Rt0 (B.induce (X : Set V)) ⟨x,hx⟩ ⟨y,hy⟩) {Z : Finset V}
    (hZ : ∀ v∈Z,v∈X∧v≠x∧v≠y)
    (hZD : ∀ v (hv : v∈h.U),v∈Z→ (⟨v,hv⟩ : (h.U : Set V))∈h.D)
    (h3 : ∀ v∈X,v≠x→ v≠y→ 3≤ (X.filter (B.Adj v)).card)
    (h4 : ∀ v∈X,v≠x→ v≠y→ v∉Z→ 4≤ (X.filter (B.Adj v)).card) :
    AdmH B x y 3 ((X : Set V)∪{v|2≤ Z.card∧h.c=some v}) :=
  qal8 coy hx hy hr hZ (fun cv hcv hX=>h.hc_not_mem cv hcv (hXU hX))
    (fun v hv=>h.hD_adj _ (hZD v (hXU (hZ v hv).1) hv)) h3 h4
end H40
end Host
theorem qh6 (coy : COYFive) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmin : 5≤ G.minDegree) (hG : Nf0 G) :
    ∃ E : Finset V,Nf0 (G.induce (E : Set V))∧Nonempty (H40 (G.induce (E : Set V))):=by
  rcases isEmpty_or_nonempty V with hV|⟨⟨v₀⟩⟩
  · simp at hmin
  have hd : ∀ v,5≤ (Finset.univ.filter (G.Adj v)).card:=fun v =>
    qb5 (B:=G) v ▸ hmin.trans (G.minDegree_le_degree v)
  obtain ⟨w₀,hw₀⟩:=Finset.card_pos.mp (by have:=hd v₀;omega :
    0 < (Finset.univ.filter (G.Adj v₀)).card)
  have hw₀Y : w₀∈Finset.univ.erase v₀:=by simp [(Finset.mem_filter.mp hw₀).2.ne.symm]
  obtain ⟨C,hCY,hCr,-,hCcl⟩:=qi7 (B:=G) _ hw₀Y
  obtain ⟨E,b,hE,-,-⟩:=qc8 (G:=G) C v₀
    (fun h=>Finset.notMem_erase v₀ _ (hCY h)) ⟨w₀,(hCr w₀).mpr (Rc0.refl hw₀Y)⟩
    fun c hc w hw=>(em (w=v₀)).symm.imp (fun hwv=>hCcl c hc w (by simp [hwv]) hw) id
  have hfE : ∀ v∈E,v≠b→ E.filter (G.Adj v)=Finset.univ.filter (G.Adj v) :=
    fun v hv hvb=>by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h=>h.2,fun h=>⟨hE.2.2.1 v hv hvb a h,h⟩⟩
  obtain ⟨i,hiE,hib⟩:=Finset.exists_mem_ne (show 1 < E.card by have:=hE.2.1;omega) b
  have hE6 : 6≤ E.card:=by
    have:=qc3 (B:=G) hiE
    rw [hfE i hiE hib] at this
    have:=hd i
    omega
  refine ⟨E,qk1 _ hG,qap5 coy _ (hE.2.2.2.resolve_left (by omega))
    (qk1 _ hG) ⟨some ⟨b,hE.1⟩,fun v hv=>?_⟩⟩
  rw [qa5,hfE v.1 v.2 fun h=>hv (congrArg some (Subtype.ext h)).symm]
  exact hd v.1
end DeanK5
end M3
section M4
namespace DeanK5
open SimpleGraph
theorem qae3 {V : Type} {B : SimpleGraph V} (hB : Nf0 B)
    {x y z u v : V} (hxy : B.Adj x y) (hyz : B.Adj y z) (hzu : B.Adj z u)
    (huv : B.Adj u v) (hvx : B.Adj v x) (hn : [x,y,z,u,v].Nodup) : False:=by
  let w:=Walk.cons hvx (Walk.cons hxy (Walk.cons hyz (Walk.cons hzu huv.toWalk)))
  have hw : w.IsCycle:=Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨Walk.IsPath.mk' hn,by change 3≤ 5;decide⟩
  exact hB _ w hw (by change 5∣5;decide)
section Host
variable {V : Type} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
theorem qaf5 (coy : COYFive) (hB : Nf0 B) (h : H40 B)
    {x y a b : V} (hx : x∈h.U) (hy : y∈h.U) (ha : a∈h.U) (hb : b∈h.U)
    (hxb : x≠b) (hxy : B.Adj x y) (hxa : B.Adj x a) (hya : B.Adj y a)
    (hyb : B.Adj y b) (hab : B.Adj a b) : False:=by
  classical
  let T : Finset V:={a,b}
  let X:=h.U\T
  have hTU : T⊆h.U:=Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have hT : T.card=2:=by simp [T,hab.ne]
  have hxX : x∈X:=by simp [X,T,hx,hxa.ne,hxb]
  have hyX : y∈X:=by simp [X,T,hy,hya.ne,hyb.ne]
  have hXU : X⊆h.U:=Finset.sdiff_subset
  have hnotBoth (w : V) (hw : w∈X) (hwx : w≠x) (hwy : w≠y) :
      ¬ (B.Adj w a∧B.Adj w b):=by
    rintro ⟨hwa,hwb⟩
    exact qae3 hB hxy hyb hwb.symm hwa hxa.symm (by
      simp [hxy.ne,hxb,Ne.symm hwx,hxa.ne,hyb.ne,Ne.symm hwy,hya.ne,hwb.ne.symm,
        hab.ne.symm,hwa.ne])
  have hU:=h.card_U
  by_cases hsmall : h.U.card=5
  · have complete (u : V) (hu : u∈h.U) (v : V) (hv : v∈h.U) (hne : u≠v) :
        B.Adj u v:=by
      have hdeg:=h.hdeg4 ⟨u,hu⟩
      rw [qa5] at hdeg
      have he : h.U.filter (B.Adj u)=h.U.erase u :=
        Finset.eq_of_subset_of_card_le
          (fun w hw=>Finset.mem_erase.mpr
            ⟨(Finset.mem_filter.mp hw).2.ne.symm,(Finset.mem_filter.mp hw).1⟩)
          (by simpa [Finset.card_erase_of_mem hu,hsmall] using hdeg)
      exact (Finset.mem_filter.mp (he.symm ▸ Finset.mem_erase.mpr ⟨hne.symm,hv⟩)).2
    have hfour : ({x,y,a,b} : Finset V).card=4:=by
      simp [Finset.card_insert_of_notMem,hxy.ne,hxa.ne,hxb,hya.ne,hyb.ne,hab.ne]
    obtain ⟨w,hw,hn⟩:=Finset.exists_mem_notMem_of_card_lt_card (t:=h.U) (by rw [hfour,hsmall];decide)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    exact hnotBoth w (by simp [X,T,hw,hn.2.2.1,hn.2.2.2]) hn.1 hn.2.1
      ⟨complete w hw a ha hn.2.2.1,complete w hw b hb hn.2.2.2⟩
  have hX : 4≤ X.card:=by
    change 4≤ (h.U\T).card
    rw [Finset.card_sdiff_of_subset hTU,hT]
    omega
  have hr : Rt0 (B.induce (X : Set V)) ⟨x,hxX⟩ ⟨y,hyX⟩:=by
    apply qb4 hxy.ne (by omega) _ hxX hyX
    intro w _
    have he : X.erase w=h.U\(insert w T):=by
      ext v
      simp [X,and_left_comm]
    rw [he]
    exact (h.linked _ (lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega))).mono_graph le_sup_left
  let Z:=X.filter fun v=>v≠x∧v≠y∧(∃ hv : v∈h.U,(⟨v,hv⟩ : (h.U : Set V))∈h.D)
  have hZ (v : V) (hv : v∈Z):=Finset.mem_filter.mp hv
  have hloss (v : V) (hv : v∈X) (hvx : v≠x) (hvy : v≠y) :
      (h.U.filter (B.Adj v)).card≤ (X.filter (B.Adj v)).card+1:=by
    have he : (h.U.filter (B.Adj v)).filter (fun w=>w∉T)=X.filter (B.Adj v):=by
      ext w
      simp [X,and_right_comm]
    have hn : (T.filter (B.Adj v)).card≤ 1:=by
      apply Finset.card_le_one_iff.mpr
      intro u w hu hw
      obtain ⟨hu,hadju⟩:=Finset.mem_filter.mp hu
      obtain ⟨hw,hadjw⟩:=Finset.mem_filter.mp hw
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hu hw
      rcases hu with rfl|rfl <;> rcases hw with rfl|rfl
      · rfl
      · exact (hnotBoth v hv hvx hvy ⟨hadju,hadjw⟩).elim
      · exact (hnotBoth v hv hvx hvy ⟨hadjw,hadju⟩).elim
      · rfl
    have he' : ((h.U.filter (B.Adj v)).filter fun w=>¬ w∉T)=T.filter (B.Adj v):=by
      ext w
      simp only [Finset.mem_filter,not_not]
      exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨hTU h.1,h.2⟩,h.1⟩⟩
    have hc:=Finset.card_filter_add_card_filter_not (s:=h.U.filter (B.Adj v)) (·∉T)
    rw [he,he'] at hc
    omega
  have hpaths:=h.restore_on_sub coy hXU hxX hyX hr (Z:=Z)
    (fun v hv=>⟨(hZ v hv).1,(hZ v hv).2.1,(hZ v hv).2.2.1⟩)
    (fun v _ hv=>(hZ v hv).2.2.2.elim fun _ hD=>hD)
    (fun v hv hvx hvy=>by
      have hd:=h.hdeg4 ⟨v,hXU hv⟩
      rw [qa5] at hd
      change _≤ (h.U.filter (B.Adj v)).card at hd
      have:=hloss v hv hvx hvy
      omega)
    (fun v hv hvx hvy hvZ=>by
      have hd:=h.hdeg5_off_D ⟨v,hXU hv⟩ (fun hD =>
        hvZ (Finset.mem_filter.mpr ⟨hv,hvx,hvy,hXU hv,hD⟩))
      rw [qa5] at hd
      change _≤ (h.U.filter (B.Adj v)).card at hd
      have:=hloss v hv hvx hvy
      omega)
  obtain ⟨m,d,hm,hd,hpaths⟩:=hpaths
  choose P hP using hpaths
  let Q : Fin 3→ B.Walk x y :=
    ![hxy.toWalk,Walk.cons hxa hya.symm.toWalk,Walk.cons hxa (Walk.cons hab hyb.symm.toWalk)]
  have hQpath (i : Fin 3) : (Q i).IsPath:=by
    fin_cases i <;>
      simp [Q,Walk.isPath_def,hxy.ne,hxa.ne,hxb,hya.ne.symm,
        hab.ne,hyb.ne.symm]
  have hQlen (i : Fin 3) : (Q i).length=i.val+1:=by fin_cases i <;> rfl
  refine qe4 hB P Q (fun i=>(hP i).1) hQpath ?_ ?_ ?_ ?_
  · intro i j v hv hw
    have hv':=(hP i).2.2 v hv
    have hnot : v∉T:=by
      rcases hv' with hv'|⟨_,hc⟩
      · exact (Finset.mem_sdiff.mp hv').2
      · intro hvT
        exact h.hc_not_mem v hc (by
          simp only [T,Finset.mem_insert,Finset.mem_singleton] at hvT
          rcases hvT with rfl|rfl <;> assumption)
    fin_cases j <;> simp [Q] at hw <;>
      simp_all [T]
  · intro i j
    rw [(hP i).2.1,hQlen]
    omega
  · intro i j hij
    apply qg4 hd m 0
    change (P i).length % 5=(P j).length % 5 at hij
    simpa only [Nat.add_zero,(hP i).2.1,(hP j).2.1] using hij
  · intro i j hij
    change (Q i).length % 5=(Q j).length % 5 at hij
    rw [hQlen,hQlen] at hij
    have hi:=i.isLt
    have hj:=j.isLt
    exact Fin.ext (by omega)
theorem qad3 {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {S : Finset W}
    [DecidableRel (cs0 G S).Adj] (v : ((S : Set W)ᶜ : Set W))
    (hunique : ∀ a∈S,∀ b∈S,G.Adj v.1 a→ G.Adj v.1 b→ a=b) :
    (cs0 G S).degree (some v)=G.degree v.1:=by
  classical
  symm
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  let f (a : W):=if ha : a∈S then none else some (⟨a,ha⟩ : ((S : Set W)ᶜ : Set W))
  refine Finset.card_bij (fun a _=>f a) ?_ ?_ ?_
  · intro a ha
    rw [mem_neighborFinset] at ha ⊢
    by_cases h : a∈S
    · rw [show f a=none by simp [f,h]]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,h,ha⟩
    · simpa [f,h,cs0] using ha
  · intro a ha b hb hab
    rw [mem_neighborFinset] at ha hb
    by_cases haS : a∈S <;> by_cases hbS : b∈S
    · exact hunique a haS b hbS ha hb
    · simp [f,haS,hbS] at hab
    · simp [f,haS,hbS] at hab
    · simpa [f,haS,hbS] using hab
  · intro o ho
    rw [mem_neighborFinset] at ho
    rcases o with _|a
    · obtain ⟨b,hb,hadj⟩:=(Finset.mem_filter.mp ho).2
      exact ⟨b,(mem_neighborFinset _ _ _).mpr hadj,by simp [f,hb]⟩
    · have ha : a.1∉S:=a.2
      exact ⟨a.1,(mem_neighborFinset _ _ _).mpr ho,by simp [f,ha]⟩
omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
theorem qs1 (hB : Nf0 B) {p e t : V}
    (hep : B.Adj e p) (het : B.Adj e t) (htp : B.Adj t p)
    {w : B.Walk e p} (hw : w.IsPath) (hlen : 2≤ w.length) (ht : t∉w.support) :
    (¬ 5∣w.length+1)∧(¬ 5∣w.length+2):=by
  let long:=Walk.cons het htp.toWalk
  have hlong : long.IsPath:=by
    simp [long,Walk.isPath_def,het.ne,hep.ne,htp.ne]
  refine ⟨qc4 hB hw hep.isPath_toWalk (fun v _ hv=>?_) (by
    change 3≤ w.length+1
    omega),qc4 hB hw hlong (fun v hv hv'=>?_) (by
    change 3≤ w.length+2
    omega)⟩
  · simpa using hv
  · change v∈[e,t,p] at hv'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv'
    rcases hv' with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact (ht hv).elim
    · exact Or.inr rfl
theorem qm7 (hB : Nf0 B) {p q r : V}
    (hpq : B.Adj p q) (hpr : B.Adj p r) (hqr : B.Adj q r)
    {hp : p∈(({q,r} : Finset V) : Set V)ᶜ}
    (hpaths : Adm0 (cs0 B ({q,r} : Finset V)) none (some ⟨p,hp⟩) 4) :
    False:=by
  obtain ⟨a,d,ha,hd,hpaths⟩:=hpaths
  have hbad (i : Fin 4) : (¬ 5∣a+i.val*d+1)∧(¬ 5∣a+i.val*d+2):=by
    obtain ⟨w,hw,hlen⟩:=hpaths i
    obtain ⟨e,he,w',hw',hlen',htail⟩:=qv9 hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rw [hlen] at hlen'
    have hav : ∀ b∈({q,r} : Finset V),b≠e→ b∉w'.support:=by
      intro b hb hbe hbw
      rw [← Walk.cons_tail_support w',List.mem_cons] at hbw
      exact htail b (hbw.resolve_left hbe) hb
    rcases he with rfl|rfl
    · simpa only [hlen'] using qs1 hB hpq.symm hqr hpr.symm hw' (by omega)
        (hav r (by simp) hqr.ne.symm)
    · simpa only [hlen'] using qs1 hB hpr.symm hqr.symm hpq.symm hw' (by omega)
        (hav q (by simp) hqr.ne)
  have h0:=hbad 0
  have h1:=hbad 1
  have h2:=hbad 2
  have h3:=hbad 3
  rcases hd with rfl|rfl <;> norm_num at h0 h1 h2 h3 <;> omega
end Host
theorem qan2 (coy : COYFive) {V : Type} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] (hB : Nf0 B) (h : H40 B) :
    3∉(B.induce (h.U : Set V)).cycleLengths:=by
  classical
  intro hcycle
  let J:=B.induce (h.U : Set V)
  obtain ⟨s,hs⟩:=(is3Clique_iff_exists_cycle_length_three (G:=J)).mpr hcycle
  obtain ⟨p,q,r,hpq,hpr,hqr,-⟩:=is3Clique_iff.mp hs
  let S : Finset (h.U : Set V):={q,r}
  let Q:=((S : Set (h.U : Set V))ᶜ : Set (h.U : Set V))
  let p' : Q:=⟨p,by
    change p∉S
    simp [S,hpq.ne,hpr.ne]⟩
  let K:=cs0 J S
  let H:=de0 K (some p') none
  let : DecidableRel K.Adj:=by unfold K cs0;infer_instance
  let : DecidableRel H.Adj:=by unfold H de0;infer_instance
  have hS : S.card=2:=by simp [S,hqr.ne]
  have hQ2 : Kc0 (J.induce ((S : Set (h.U : Set V))ᶜ)) 2 :=
    qh5 (k:=2) (r:=2) S (by omega) h.hconn4
  have hK2 : Kc0 K 2 :=
    qy7 (qy6 (by decide) h.hconn4) ⟨q,by simp [S]⟩
      (qy6 (by decide) hQ2)
  have hr : Rt0 H (some p') none :=
    rooted_delEdge_iff.mpr ⟨by simp,hK2.1,fun U hU =>
      (hK2.2 U hU).mono (fun _ _ hab=>Or.inl hab)⟩
  have hcard : 4≤ Fintype.card (Option Q):=by
    have hc : 2 < Fintype.card Q:=hQ2.1
    rw [Fintype.card_option]
    omega
  have hdeg (v : Q) (hv : v≠p') : H.degree (some v)=J.degree v.1:=by
    have hadj (o : Option Q) : H.Adj (some v) o↔K.Adj (some v) o:=by
      simp [H,de0,edge_adj,hv]
    have hsame : H.neighborFinset (some v)=K.neighborFinset (some v):=by
      ext o
      simpa only [mem_neighborFinset] using hadj o
    rw [← card_neighborFinset_eq_degree,hsame,card_neighborFinset_eq_degree]
    apply qad3
    intro a ha b hb hva hvb
    have hne : p.val≠v.1.val:=fun he=>hv (Subtype.ext (Subtype.ext he.symm))
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rfl
    · exact (qaf5 coy hB h p.2 a.2 b.2 v.1.2 hne hpq hpr hqr hva.symm hvb.symm).elim
    · exact (qaf5 coy hB h p.2 b.2 a.2 v.1.2 hne hpq hpr hqr hvb.symm hva.symm).elim
    · rfl
  let Z : Finset (Option Q):=Finset.univ.filter fun o =>
    o.elim False fun v=>v≠p'∧v.1∈h.D
  have hZ (v : Q) : some v∈Z↔v≠p'∧v.1∈h.D:=by simp [Z]
  have hnZ : none∉Z:=by simp [Z]
  obtain ⟨hbase,hrestored⟩:=qak1 coy hr hcard (q:=4) (by decide) (by decide)
    (fun hmem=>(hZ p').mp hmem |>.1 rfl) hnZ
    (by
      rintro (_|v) hv hn
      · exact (hn rfl).elim
      · rw [hdeg v (fun he=>hv (congrArg some he))]
        exact h.hdeg4 v.1)
    (by
      rintro (_|v) hv hn hz
      · exact (hn rfl).elim
      · have hv' : v≠p':=fun he=>hv (congrArg some he)
        rw [hdeg v hv']
        exact h.hdeg5_off_D v.1 fun hD=>hz ((hZ v).mpr ⟨hv',hD⟩))
  let T : Finset V:={q.val,r.val}
  let L:=cs0 B T
  let g (v : Q) : ((T : Set V)ᶜ : Set V):=⟨v.1.val,by
    have hn : v.1∉S:=v.2
    change v.1.val∉T
    simpa only [S,T,Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff] using hn⟩
  have hg : Function.Injective g:=by
    intro a b he
    have he':=congrArg Subtype.val he
    change a.1.val=b.1.val at he'
    exact Subtype.ext (Subtype.ext he')
  have hattach (v : Q) (hv : ∃ a∈S,J.Adj v.1 a) : L.Adj none (some (g v)):=by
    obtain ⟨a,ha,hadj⟩:=hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.val,?_,hadj⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> simp [T]
  let f : H →g L:=⟨Option.map g,fun {a b} hab=>by
    have hk : K.Adj a b:=hab.1
    rcases a with _|a <;> rcases b with _|b
    · exact hk
    · exact hattach b (Finset.mem_filter.mp hk).2
    · exact (hattach a (Finset.mem_filter.mp hk).2).symm
    · exact hk⟩
  have hf : Function.Injective f:=by
    rintro (_|a) (_|b) he
    · rfl
    · cases he
    · cases he
    · exact congrArg some (hg (Option.some.inj he))
  apply qm7 hB (show B.Adj p.val q.val from hpq)
    (show B.Adj p.val r.val from hpr) (show B.Adj q.val r.val from hqr)
    (hp:=(g p').2)
  apply qg1
  by_cases hz : Z.card≤ 1
  · exact qj2 f hf (hbase hz)
  have hbig : 2≤ Z.card:=by omega
  obtain ⟨o,ho⟩:=Finset.card_pos.mp (by omega : 0 < Z.card)
  have hex : ∃ cv,h.c=some cv:=by
    rcases o with _|v
    · exact (hnZ ho).elim
    · obtain ⟨cv,hc,-⟩:=h.hD_adj v.1 ((hZ v).mp ho).2
      exact ⟨cv,hc⟩
  obtain ⟨cv,hc⟩:=hex
  have hcv:=h.hc_not_mem cv hc
  let c' : ((T : Set V)ᶜ : Set V):=⟨cv,by
    change cv∉T
    intro hmem
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with rfl|rfl
    · exact hcv q.2
    · exact hcv r.2⟩
  have hcAdj (o : Option Q) (ho : o∈Z) : L.Adj (some c') (f o):=by
    rcases o with _|v
    · exact (hnZ ho).elim
    · obtain ⟨cv',hc',hadj⟩:=h.hD_adj v.1 ((hZ v).mp ho).2
      obtain rfl:=Option.some.inj (hc'.symm.trans hc)
      exact hadj
  let F : av0 H Z →g L:=⟨fun o=>o.elim (some c') f,fun {a b} hab=>by
    rcases a with _|a <;> rcases b with _|b
    · exact (adjoin_not_adj_none hab).elim
    · exact hcAdj b hab
    · exact (hcAdj a hab).symm
    · exact f.map_adj hab⟩
  have hcf (o : Option Q) : some c'≠f o:=by
    rcases o with _|v
    · simp [f]
    · intro he
      have he':=congrArg Subtype.val (Option.some.inj he)
      change cv=v.1.val at he'
      exact hcv (he' ▸ v.1.2)
  have hF : Function.Injective F:=by
    rintro (_|a) (_|b) he
    · rfl
    · exact (hcf b he).elim
    · exact (hcf a he.symm).elim
    · exact congrArg some (hf he)
  exact qj2 F hF (hrestored hbig)
end DeanK5
end M4
