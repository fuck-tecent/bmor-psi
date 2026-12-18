import Conjectures.ArxivProblems.DeanGeneral.ThreeWalks

/- Open Math Agents #72641, ivillar and contributors, Apache 2.0. Adapted for modulus five. -/
section M0
namespace DeanK5
open SimpleGraph
def Kc0 {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ S : Finset V,S.card < k →
      (G.induce ((S : Set V)ᶜ)).Connected
def Rt0 {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) : Prop :=
  x≠y∧Kc0 (G ⊔ SimpleGraph.edge x y) 2
def Adm0 {V : Type} (G : SimpleGraph V) (x y : V) (q : ℕ) : Prop :=
  ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
    ∀ i : Fin q,∃ p : G.Walk x y,p.IsPath∧p.length=a+i.val*d
def qal2 {V : Type} (G : SimpleGraph V) (x y : V) (q : ℕ) : Prop :=
  ∃ a d : ℕ,1≤ a∧(d=1∨d=2) ∧
    ∀ i : Fin q,∃ p : G.Walk x y,p.IsPath∧p.length=a+i.val*d
def COYFive : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (z : Option V) (q : ℕ),
    1≤ q→ q≤ 4→ Rt0 G x y →
    (∃ v : V,v≠x∧v≠y∧z≠some v) →
    (∀ v : V,v≠x→ v≠y→ z≠some v→ q+1≤ G.degree v) →
    Adm0 G x y q
def Nf0 {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V,∀ w : G.Walk v v,w.IsCycle→ ¬ 5∣w.length
variable {V W : Type} {G : SimpleGraph V}
theorem qf7 {v : V} {w : G.Walk v v} (hw : w.IsCycle) :
    w.length∈G.cycleLengths :=
  ⟨v,w,hw,rfl⟩
theorem noFive_iff_cycleLengths : Nf0 G↔∀ m∈G.cycleLengths,¬ 5∣m:=by
  constructor
  · rintro h m ⟨v,w,hw,rfl⟩
    exact h v w hw
  · intro h v w hw
    exact h _ (qf7 hw)
theorem qaf7 {H : SimpleGraph W} (f : H →g G) (hf : Function.Injective f)
    (hG : Nf0 G) : Nf0 H:=by
  intro v w hw
  have h:=hG (f v) (w.map f) ((Walk.isCycle_map_iff_of_injective hf).mpr hw)
  rwa [Walk.length_map] at h
theorem qaa4 {H : SimpleGraph W} (f : H ↪g G) (hG : Nf0 G) : Nf0 H :=
  qaf7 f.toHom f.injective hG
theorem qaq7 {H : SimpleGraph V} (h : H≤ G) (hG : Nf0 G) : Nf0 H :=
  qaf7 (SimpleGraph.Hom.ofLE h) (fun _ _ hab=>hab) hG
theorem qk1 (s : Set V) (hG : Nf0 G) : Nf0 (G.induce s) :=
  qaa4 (SimpleGraph.Embedding.induce s) hG
theorem qb8 {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : (p.map f).IsPath :=
  (Walk.isPath_map_iff_of_injective hf).mpr hp
theorem qan9 {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) : (p.map f).IsCycle :=
  (Walk.isCycle_map_iff_of_injective hf).mpr hp
theorem qao0 {H : SimpleGraph W} (f : G →g H) {u v : V} (p : G.Walk u v) :
    (p.map f).length=p.length :=
  Walk.length_map f p
theorem qan8 {H : SimpleGraph W} (f : G →g H) {u v : V} (p : G.Walk u v) :
    (p.map f).support=p.support.map f :=
  Walk.support_map f p
theorem qd3 (s : Set V) {u v : s} {p : (G.induce s).Walk u v}
    (hp : p.IsPath) :
    ∃ q : G.Walk u v,q.IsPath∧q.length=p.length ∧
      q.support=p.support.map Subtype.val∧∀ a∈q.support,a∈s:=by
  let e : G.induce s ↪g G:=SimpleGraph.Embedding.induce s
  obtain ⟨q,hq,hl,hs⟩ : ∃ q : G.Walk u v,q.IsPath∧q.length=p.length ∧
      q.support=p.support.map Subtype.val :=
    ⟨p.map e.toHom,qb8 _ e.injective hp,Walk.length_map _ _,
      Walk.support_map _ _⟩
  refine ⟨q,hq,hl,hs,fun a ha=>?_⟩
  rw [hs,List.mem_map] at ha
  obtain ⟨b,-,rfl⟩:=ha
  exact b.property
theorem qy4 {u v : V} (h : G.Reachable u v) : ∃ p : G.Walk u v,p.IsPath :=
  h.exists_isPath
theorem qz1 {u v : V} (w : G.Walk u v) :
    ∃ p : G.Walk u v,p.IsPath∧p.support⊆w.support∧p.length≤ w.length:=by
  classical
  exact ⟨w.bypass,w.bypass_isPath,w.support_bypass_subset_support,
    w.length_bypass_le_length⟩
theorem qo4 [Fintype V] {x y : V} (h : Rt0 G x y) : Rt0 G y x:=by
  obtain ⟨hne,hk⟩:=h
  refine ⟨hne.symm,?_⟩
  rwa [SimpleGraph.edge_comm]
theorem qn4 {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u∉p.support.tail∧p.support.tail.Nodup:=by
  have h:=hp.support_nodup
  rw [← Walk.cons_tail_support] at h
  exact List.nodup_cons.mp h
theorem qd0 {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u∉p.support.tail :=
  (qn4 hp).1
theorem qg5 {u v w : V} {p : G.Walk u v} (hw : w∈p.support)
    (hu : w≠u) (hv : w≠v) : w∈p.support.tail.dropLast:=by
  cases p with
  | nil =>
    rw [Walk.support_nil,List.mem_singleton] at hw
    exact absurd hw hu
  | cons h p' =>
    rw [Walk.support_cons,List.mem_cons] at hw
    rw [Walk.support_cons,List.tail_cons]
    rcases hw with rfl|hw
    · exact absurd rfl hu
    · rw [← Walk.dropLast_support_concat,List.mem_append,List.mem_singleton] at hw
      exact hw.resolve_right hv
theorem qa3 {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath) (hpq : ∀ a,a∈p.support→ a∈q.support→ a=v) :
    (p.append q).IsPath∧(p.append q).length=p.length+q.length ∧
      (p.append q).support=p.support ++ q.support.tail:=by
  refine ⟨?_,Walk.length_append p q,Walk.support_append p q⟩
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
  refine ⟨hp.support_nodup,(qn4 hq).2,?_⟩
  intro a ha hb
  have hav:=hpq a ha (List.mem_of_mem_tail hb)
  subst hav
  exact qd0 hq hb
theorem qf0 {u v w : V} (h : G.Adj u v) {p : G.Walk v w}
    (hp : p.IsPath) (hu : u∉p.support) :
    (Walk.cons h p).IsPath∧(Walk.cons h p).length=p.length+1 :=
  ⟨(Walk.cons_isPath_iff h p).mpr ⟨hp,hu⟩,Walk.length_cons h p⟩
theorem qn6 {u v w : V} {p : G.Walk u v} (hp : p.IsPath)
    (h : G.Adj v w) (hw : w∉p.support) :
    (p.concat h).IsPath∧(p.concat h).length=p.length+1 :=
  ⟨hp.concat hw h,Walk.length_concat p h⟩
theorem qn1 {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (hint : ∀ v,v∈p.support→ v∈q.support→ v=x∨v=y)
    (hlen : 3≤ p.length+q.length) :
    (p.append q.reverse).IsCycle∧p.length+q.length∈G.cycleLengths:=by
  have hc : (p.append q.reverse).IsCycle:=by
    refine hp.isCycle_append hq.reverse ?_ ?_
    · intro v hv1 hv2
      have hv2' : v∈q.support:=by
        have h:=List.mem_of_mem_tail hv2
        rwa [Walk.support_reverse,List.mem_reverse] at h
      rcases hint v (List.mem_of_mem_tail hv1) hv2' with rfl|rfl
      · exact qd0 hp hv1
      · exact qd0 hq.reverse hv2
    · rw [Walk.length_reverse]
      omega
  refine ⟨hc,?_⟩
  have h:=qf7 hc
  rwa [Walk.length_append,Walk.length_reverse] at h
theorem qc4 (hG : Nf0 G) {x y : V} {p q : G.Walk x y} (hp : p.IsPath)
    (hq : q.IsPath) (hint : ∀ v,v∈p.support→ v∈q.support→ v=x∨v=y)
    (hlen : 3≤ p.length+q.length) : ¬ 5∣p.length+q.length :=
  noFive_iff_cycleLengths.mp hG _ (qn1 hp hq hint hlen).2
theorem qq4 {d : ℕ} (hd : d=1∨d=2) (a : ℕ) :
    ∃ i : Fin 5,5∣a+i.val*d:=by
  rcases hd with rfl|rfl
  · exact ⟨⟨(5 - a % 5) % 5,by omega⟩,by dsimp only;omega⟩
  · exact ⟨⟨(5 - a % 5)*3 % 5,by omega⟩,by dsimp only;omega⟩
theorem qai8 {p q d₁ d₂ : ℕ} (hp : 1≤ p) (hq : 1≤ q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2) :
    ∃ d : ℕ,(d=1∨d=2)∧∀ k : ℕ,k < p+q - 1 →
      ∃ i j : ℕ,i < p∧j < q∧i*d₁+j*d₂=k*d:=by
  rcases hd₁ with rfl|rfl <;> rcases hd₂ with rfl|rfl
  · refine ⟨1,Or.inl rfl,fun k hk=>?_⟩
    by_cases h : k < p
    · exact ⟨k,0,h,hq,by omega⟩
    · exact ⟨p - 1,k - (p - 1),by omega,by omega,by omega⟩
  · by_cases hp1 : p=1
    · subst hp1
      exact ⟨2,Or.inr rfl,fun k hk=>⟨0,k,by omega,by omega,by omega⟩⟩
    · refine ⟨1,Or.inl rfl,fun k hk=>?_⟩
      by_cases h : k / 2 < q
      · exact ⟨k % 2,k / 2,by omega,h,by omega⟩
      · exact ⟨k - 2*(q - 1),q - 1,by omega,by omega,by omega⟩
  · by_cases hq1 : q=1
    · subst hq1
      exact ⟨2,Or.inr rfl,fun k hk=>⟨k,0,by omega,by omega,by omega⟩⟩
    · refine ⟨1,Or.inl rfl,fun k hk=>?_⟩
      by_cases h : k / 2 < p
      · exact ⟨k / 2,k % 2,h,by omega,by omega⟩
      · exact ⟨p - 1,k - 2*(p - 1),by omega,by omega,by omega⟩
  · refine ⟨2,Or.inr rfl,fun k hk=>?_⟩
    by_cases h : k < p
    · exact ⟨k,0,h,hq,by omega⟩
    · exact ⟨p - 1,k - (p - 1),by omega,by omega,by omega⟩
theorem qi9 {p q d₁ d₂ : ℕ} (hp : 1≤ p) (hq : 1≤ q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2) (a₁ a₂ : ℕ) :
    ∃ a d : ℕ,a₁+a₂≤ a∧(d=1∨d=2) ∧
      ∀ k : Fin (p+q - 1),∃ (i : Fin p) (j : Fin q),
        (a₁+i.val*d₁)+(a₂+j.val*d₂)=a+k.val*d:=by
  obtain ⟨d,hd,h⟩:=qai8 hp hq hd₁ hd₂
  refine ⟨a₁+a₂,d,le_rfl,hd,fun k=>?_⟩
  obtain ⟨i,j,hi,hj,hij⟩:=h k.val k.isLt
  exact ⟨⟨i,hi⟩,⟨j,hj⟩,by dsimp only;omega⟩
theorem qi3 {p q d₁ d₂ : ℕ} (hp : 1≤ p) (hq : 1≤ q) (hpq : 6≤ p+q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2) (a₁ a₂ b : ℕ) :
    ∃ (i : Fin p) (j : Fin q),5∣(a₁+i.val*d₁)+(a₂+j.val*d₂)+b:=by
  obtain ⟨a,d,-,hd,h⟩:=qi9 hp hq hd₁ hd₂ a₁ a₂
  obtain ⟨k,hk⟩:=qq4 hd (a+b)
  obtain ⟨i,j,hij⟩:=h ⟨k.val,by omega⟩
  refine ⟨i,j,?_⟩
  rw [hij]
  show 5∣a+k.val*d+b
  omega
theorem qk5 {p q d₁ d₂ : ℕ} (hp : 2≤ p) (hq : 2≤ q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2) (hne : d₁≠d₂)
    (hlarge : 5≤ p+2*q - 2∨5≤ 2*p+q - 2) (a₁ a₂ b : ℕ) :
    ∃ (i : Fin p) (j : Fin q),5∣(a₁+i.val*d₁)+(a₂+j.val*d₂)+b:=by
  have h5 : 5≤ p+q:=by omega
  obtain ⟨k,hk⟩:=qq4 (Or.inl rfl) (a₁+a₂+b)
  have hk5:=k.isLt
  rcases hd₁ with rfl|rfl <;> rcases hd₂ with rfl|rfl
  · exact absurd rfl hne
  · by_cases h : k.val / 2 < q
    · exact ⟨⟨k.val % 2,by omega⟩,⟨k.val / 2,h⟩,by dsimp only;omega⟩
    · exact ⟨⟨k.val - 2*(q - 1),by omega⟩,⟨q - 1,by omega⟩,by dsimp only;omega⟩
  · by_cases h : k.val / 2 < p
    · exact ⟨⟨k.val / 2,h⟩,⟨k.val % 2,by omega⟩,by dsimp only;omega⟩
    · exact ⟨⟨p - 1,by omega⟩,⟨k.val - 2*(p - 1),by omega⟩,by dsimp only;omega⟩
  · exact absurd rfl hne
theorem qg4 {d : ℕ} (hd : d=1∨d=2) (a b : ℕ) :
    Function.Injective (fun i : Fin 3=>(a+i.val*d+b) % 5):=by
  intro i j h
  have h' : (a+i.val*d+b) % 5=(a+j.val*d+b) % 5:=h
  have hi:=i.isLt
  have hj:=j.isLt
  apply Fin.ext
  rcases hd with rfl|rfl <;> omega
theorem qn0 (f g : Fin 3→ ℕ) (b : ℕ)
    (hf : Function.Injective (fun i=>f i % 5))
    (hg : Function.Injective (fun j=>g j % 5)) :
    ∃ i j : Fin 3,5∣f i+g j+b:=by
  have hg' : Function.Injective (fun j=>(5 - (g j+b) % 5) % 5):=by
    intro j j' h
    have h' : (5 - (g j+b) % 5) % 5=(5 - (g j'+b) % 5) % 5:=h
    apply hg
    show g j % 5=g j' % 5
    omega
  have hA : (Finset.univ.image (fun i=>f i % 5)).card=3:=by
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  have hB : (Finset.univ.image (fun j=>(5 - (g j+b) % 5) % 5)).card=3:=by
    rw [Finset.card_image_of_injective _ hg',Finset.card_univ,Fintype.card_fin]
  have hsub : Finset.univ.image (fun i=>f i % 5) ∪
      Finset.univ.image (fun j=>(5 - (g j+b) % 5) % 5)⊆Finset.range 5:=by
    intro r hr
    simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hr
    rw [Finset.mem_range]
    rcases hr with ⟨i,rfl⟩|⟨j,rfl⟩ <;> omega
  have hne : (Finset.univ.image (fun i=>f i % 5) ∩
      Finset.univ.image (fun j=>(5 - (g j+b) % 5) % 5)).Nonempty:=by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1:=Finset.card_union_add_card_inter (Finset.univ.image (fun i=>f i % 5))
      (Finset.univ.image (fun j=>(5 - (g j+b) % 5) % 5))
    have h2:=Finset.card_le_card hsub
    rw [h,Finset.card_empty,hA,hB] at h1
    rw [Finset.card_range] at h2
    omega
  obtain ⟨r,hr⟩:=hne
  simp only [Finset.mem_inter,Finset.mem_image,Finset.mem_univ,true_and] at hr
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩:=hr
  exact ⟨i,j,by omega⟩
theorem qt8 (f g : Fin 3→ ℕ)
    (hf : Function.Injective (fun i=>f i % 5))
    (hg : Function.Injective (fun j=>g j % 5)) :
    ∃ i j : Fin 3,5∣f i+g j:=by
  simpa using qn0 f g 0 hf hg
theorem qe0 (hG : Nf0 G) {x y : V}
    {p q a₁ a₂ d₁ d₂ b : ℕ} (hp : 1≤ p) (hq : 1≤ q) (hpq : 6≤ p+q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2)
    (P : Fin p→ G.Walk x y) (Q : Fin q→ G.Walk x y)
    (hP : ∀ i,(P i).IsPath∧(P i).length=a₁+i.val*d₁)
    (hQ : ∀ j,(Q j).IsPath∧(Q j).length=a₂+j.val*d₂+b)
    (hint : ∀ i j v,v∈(P i).support→ v∈(Q j).support→ v=x∨v=y)
    (hlen : ∀ i j,3≤ (P i).length+(Q j).length) : False:=by
  obtain ⟨i,j,h⟩:=qi3 hp hq hpq hd₁ hd₂ a₁ a₂ b
  apply qc4 hG (hP i).1 (hQ j).1 (hint i j) (hlen i j)
  rw [(hP i).2,(hQ j).2]
  omega
theorem qe4 (hG : Nf0 G) {x y : V}
    (f g : Fin 3→ G.Walk x y) (hf : ∀ i,(f i).IsPath) (hg : ∀ j,(g j).IsPath)
    (hint : ∀ i j v,v∈(f i).support→ v∈(g j).support→ v=x∨v=y)
    (hlen : ∀ i j,3≤ (f i).length+(g j).length)
    (hfi : Function.Injective (fun i=>(f i).length % 5))
    (hgi : Function.Injective (fun j=>(g j).length % 5)) : False:=by
  obtain ⟨i,j,h⟩ :=
    qt8 (fun i=>(f i).length) (fun j=>(g j).length) hfi hgi
  exact qc4 hG (hf i) (hg j) (hint i j) (hlen i j) h
theorem qg1 {x y : V} {q : ℕ} (h : Adm0 G x y q) :
    Adm0 G y x q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  exact ⟨p.reverse,hp.reverse,by rw [Walk.length_reverse,hl]⟩
theorem qc0 {x y : V} {q q' : ℕ} (hq : q'≤ q) (h : Adm0 G x y q) :
    Adm0 G x y q':=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  exact ⟨a,d,ha,hd,fun i=>hP (Fin.castLE hq i)⟩
theorem qj2 {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {x y : V} {q : ℕ} (h : Adm0 G x y q) : Adm0 H (f x) (f y) q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  exact ⟨p.map f,qb8 f hf hp,by rw [Walk.length_map,hl]⟩
theorem qp2 {H : SimpleGraph V} (hle : H≤ G) {x y : V} {q : ℕ}
    (h : Adm0 H x y q) : Adm0 G x y q :=
  qj2 (SimpleGraph.Hom.ofLE hle) (fun _ _ hab=>hab) h
theorem qae8 {x y : V} {q : ℕ} (h : Adm0 G x y q) :
    qal2 G x y q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  exact ⟨a,d,by omega,hd,hP⟩
end DeanK5
end M0
section M1
namespace Dt
open SimpleGraph
variable {V : Type} {J : SimpleGraph V}
abbrev Gir (J : SimpleGraph V):=∀ n∈J.cycleLengths,6≤ n∧n≠10
def TracePath (J : SimpleGraph V) (f : ℕ→ V) (n : ℕ) : Prop :=
  (∀ k < n,J.Adj (f k) (f (k+1)))∧Set.InjOn f (Set.Iic n)
theorem TracePath.restrict {f : ℕ→ V} {n s t : ℕ}
    (p : TracePath J f n) (hs : s≤ t) (ht : t≤ n) : TracePath J (fun k=>f (s+k)) (t-s):=by
  refine ⟨fun k hk=>p.1 (s+k) (by omega),?_⟩
  intro k hk l hl h
  change k≤ t-s at hk
  change l≤ t-s at hl
  have:=p.2 (show s+k≤ n by omega) (show s+l≤ n by omega) h
  omega
structure Route (J : SimpleGraph V) (A : Set V) (a b : V) (n : ℕ) where
  walk : J.Walk a b
  simple : walk.IsPath
  length : walk.length=n
  within : ∀ x∈walk.support,x∈A
namespace Route
variable {A B : Set V} {a b c x y : V} {n m : ℕ}
def ofTrace (f : ℕ→ V) (h : TracePath J f n) (ha : f 0=a) (hb : f n=b)
    (hm : ∀ k≤ n,f k∈A) : Route J A a b n:=by
  let l:=List.ofFn fun k : Fin (n+1)=>f k
  have hn : l≠[]:=by simp [l]
  have hc : l.IsChain J.Adj:=List.isChain_ofFn.mpr fun k hk=>h.1 k (by omega)
  refine ⟨(Walk.ofSupport l hn hc).copy ?_ ?_,?_,?_,?_⟩
  · simpa [l,List.head_ofFn] using ha
  · simpa only [l,List.getLast_ofFn,Nat.add_sub_cancel] using hb
  · rw [Walk.isPath_def,Walk.support_copy,Walk.support_ofSupport]
    exact List.nodup_ofFn_ofInjective fun i j e=>Fin.ext (h.2 (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) e)
  · simp [l]
  · simp only [Walk.support_copy,Walk.support_ofSupport,l,List.mem_ofFn]
    rintro x ⟨k,rfl⟩
    exact hm k (by omega)
def cast (p : Route J A a b n) (ha : a=x) (hb : b=y) (hn : n=m) : Route J A x y m :=
  ha ▸ hb ▸ hn ▸ p
def mono (p : Route J A a b n) (h : A⊆B) : Route J B a b n :=
  { p with within:=fun x hx=>h (p.within x hx) }
def f (p : Route J A a b n):=p.walk.getVert
theorem path (p : Route J A a b n) : TracePath J p.f n:=by
  rcases p with ⟨w,hw,rfl,_⟩
  exact ⟨fun _=>w.adj_getVert_succ,hw.getVert_injOn⟩
theorem first (p : Route J A a b n) : p.f 0=a:=p.walk.getVert_zero
theorem last (p : Route J A a b n) : p.f n=b:=by
  exact (congrArg p.walk.getVert p.length.symm).trans p.walk.getVert_length
theorem mem (p : Route J A a b n) (k : ℕ) (hk : k≤ n) : p.f k∈A :=
  p.within _ (Walk.mem_support_iff_exists_getVert.mpr ⟨k,rfl,by simpa only [p.length] using hk⟩)
theorem ne (p : Route J A a b n) (hn : 0 < n) : a≠b:=by
  intro e
  have:=p.path.2 (show n≤ n from le_rfl) (Nat.zero_le _) (p.last.trans (e.symm.trans p.first.symm))
  omega
def reverse (p : Route J A a b n) : Route J A b a n :=
  ⟨p.walk.reverse,p.simple.reverse,by simp [p.length],fun x hx=>p.within x (by simpa using hx)⟩
theorem not_tail (p : Route J A a b n) : a∉p.walk.support.tail:=by
  have h:=p.simple.support_nodup
  rw [← p.walk.cons_tail_support,List.nodup_cons] at h
  exact h.1
def join (p : Route J A a b n) (q : Route J B b c m)
    (h : ∀ x∈A,x∈B→ x=b) : Route J (A∪B) a c (n+m) where
  walk:=p.walk.append q.walk
  length:=by simp [p.length,q.length]
  simple:=by
    rw [Walk.isPath_def,Walk.support_append,List.nodup_append]
    refine ⟨p.simple.support_nodup,q.simple.support_nodup.tail,?_⟩
    rintro x hx _ hy rfl
    exact q.not_tail (h _ (p.within _ hx) (q.within _ (List.mem_of_mem_tail hy)) ▸ hy)
  within:=by
    simp only [Walk.support_append,List.mem_append]
    rintro x (hx|hx)
    · exact Or.inl (p.within x hx)
    · exact Or.inr (q.within x (List.mem_of_mem_tail hx))
theorem cycle (p : Route J A a b n) (q : Route J B b a m) (hlen : 3≤ n+m)
    (h : ∀ x∈A,x∈B→ x=a∨x=b) : n+m∈J.cycleLengths:=by
  refine ⟨a,p.walk.append q.walk,p.simple.isCycle_append q.simple ?_ ?_,by simp [p.length,q.length]⟩
  · refine List.disjoint_left.mpr (fun x hx hy=>?_)
    rcases h x (p.within x (List.mem_of_mem_tail hx)) (q.within x (List.mem_of_mem_tail hy)) with rfl|rfl
    · exact p.not_tail hx
    · exact q.not_tail hy
  · rw [p.length,q.length]
    omega
def edge (h : J.Adj a b) : Route J ({a,b} : Set V) a b 1 :=
  ⟨.cons h .nil,by simp [Walk.isPath_def,h.ne],rfl,by simp⟩
def via (h : J.Adj a b) (h' : J.Adj b c) (hne : a≠c) :
    Route J ({a,b,c} : Set V) a c 2 :=
  ((edge h).join (edge h') (by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro x (rfl|rfl) (h₁|h₂) <;> simp_all)).mono (by simp [Set.insert_subset_iff])
end Route
def qar7 {P : Fin 3→ Type} (p : P 0) (q : P 1) (r : P 2) (i : Fin 3) : P i:=by
  refine Fin.cases p (fun j=>?_) i
  refine Fin.cases q (fun k=>?_) j
  exact Fin.cases r (fun z=>z.elim0) k
structure Theta (J : SimpleGraph V) where
  a : V
  b : V
  l : Fin 3→ ℕ
  p : ∀ i,Route J Set.univ a b (l i)
  pos : ∀ i,0 < l i
  two : ∀ i j,i≠j→ 3≤ l i+l j
  cross : ∀ i j,i≠j→ ∀ x∈(p i).walk.support,x∈(p j).walk.support→ x=a∨x=b
namespace Theta
variable (T : Theta J)
def f (i : Fin 3):=(T.p i).f
theorem start (i : Fin 3) : T.f i 0=T.a:=(T.p i).first
theorem stop (i : Fin 3) : T.f i (T.l i)=T.b:=(T.p i).last
theorem adj (i : Fin 3) : ∀ k < T.l i,J.Adj (T.f i k) (T.f i (k+1)) :=
  (T.p i).path.1
theorem a_ne_b : T.a≠T.b:=(T.p 0).ne (T.pos 0)
def verts [DecidableEq V] : Finset V :=
  Finset.univ.biUnion fun i=>(T.p i).walk.support.toFinset
def len:=T.l 0+T.l 1+T.l 2
def IsMin:=∀ U : Theta J,T.len≤ U.len
def Edge (x y : V) : Prop :=
  ∃ i,∃ k < T.l i,(T.f i k=x∧T.f i (k+1)=y)∨(T.f i k=y∧T.f i (k+1)=x)
abbrev Ind [DecidableEq V] : Prop:=∀ x∈T.verts,∀ y∈T.verts,J.Adj x y→ T.Edge x y
def rev : Theta J where
  a:=T.b
  b:=T.a
  l:=T.l
  p i:=(T.p i).reverse
  pos:=T.pos
  two:=T.two
  cross i j h x hx hy:=(T.cross i j h x (by simpa [Route.reverse] using hx)
    (by simpa [Route.reverse] using hy)).symm
theorem qam9 : T.rev.l=T.l:=rfl
theorem qar9 (i : Fin 3) (k : ℕ) : T.rev.f i k=T.f i (T.l i-k):=by
  simp [rev,f,Route.f,Route.reverse,Walk.getVert_reverse,(T.p i).length]
theorem rev_verts [DecidableEq V] : T.rev.verts=T.verts:=by
  ext x
  simp [rev,verts,Route.reverse]
variable {T}
theorem IsMin.rev (h : T.IsMin) : T.rev.IsMin:=h
theorem qw3 {i : Fin 3} {k m : ℕ} (hk : k≤ T.l i) (hm : m≤ T.l i)
    (h : T.f i k=T.f i m) : k=m:=(T.p i).path.2 hk hm h
theorem qaq9 {i : Fin 3} {k : ℕ} (hk : k≤ T.l i) (h : T.f i k=T.a) : k=0 :=
  qw3 hk (Nat.zero_le _) (h.trans (T.start i).symm)
theorem qap3 {i : Fin 3} {k : ℕ} (hk : k≤ T.l i) (h : T.f i k=T.b) : k=T.l i :=
  qw3 hk le_rfl (h.trans (T.stop i).symm)
theorem qab1 {i : Fin 3} {k : ℕ} (hk : k≤ T.l i) :
    T.f i k∈(T.p i).walk.support :=
  Walk.mem_support_iff_exists_getVert.mpr ⟨k,rfl,by simpa only [(T.p i).length] using hk⟩
theorem qam1 {i j : Fin 3} (hij : i≠j) {k m : ℕ} (hk : k≤ T.l i) (hm : m≤ T.l j)
    (h : T.f i k=T.f j m) : (k=0∧m=0)∨(k=T.l i∧m=T.l j):=by
  rcases T.cross i j hij _ (qab1 hk) (h ▸ qab1 hm) with e|e
  · exact Or.inl ⟨qaq9 hk e,qaq9 hm (h.symm.trans e)⟩
  · exact Or.inr ⟨qap3 hk e,qap3 hm (h.symm.trans e)⟩
theorem inj (i j : Fin 3) (k m : ℕ) (hk : k≤ T.l i) (hm : m≤ T.l j)
    (h : T.f i k=T.f j m) : (i=j∧k=m)∨(k=0∧m=0)∨(k=T.l i∧m=T.l j):=by
  by_cases e : i=j
  · subst j
    exact Or.inl ⟨rfl,qw3 hk hm h⟩
  · exact Or.inr (qam1 e hk hm h)
theorem mem_verts [DecidableEq V] {x : V} : x∈T.verts↔∃ i k,k≤ T.l i∧T.f i k=x:=by
  simp [verts,Walk.mem_support_iff_exists_getVert,f,Route.f,Route.length,and_comm]
theorem f_mem [DecidableEq V] {i : Fin 3} {k : ℕ} (hk : k≤ T.l i) : T.f i k∈T.verts :=
  mem_verts.2 ⟨i,k,hk,rfl⟩
theorem qar5 [DecidableEq V] : T.a∈T.verts:=by
  rw [← T.start 0]
  exact f_mem (Nat.zero_le _)
theorem qas2 [DecidableEq V] : T.b∈T.verts:=by
  rw [← T.stop 0]
  exact f_mem le_rfl
theorem third (i j : Fin 3) (hij : i≠j) :
    ∃ k : Fin 3,k≠i∧k≠j∧∀ m : Fin 3,m=i∨m=j∨m=k:=by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> decide
theorem len_eq {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    T.l i+T.l j+T.l k=T.len:=by
  unfold len
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;> omega
def span (T : Theta J) (i : Fin 3) (s t : ℕ) : Set V :=
  {x|∃ k,s≤ k∧k≤ t∧k≤ T.l i∧T.f i k=x}
theorem span_mem [DecidableEq V] {i : Fin 3} {s t : ℕ} :
    T.span i s t⊆(T.verts : Set V):=by
  rintro _ ⟨k,_,_,hk,rfl⟩
  exact f_mem hk
def seg (T : Theta J) (i : Fin 3) {s t : ℕ} (hst : s≤ t) (ht : t≤ T.l i) :
    Route J (T.span i s t) (T.f i s) (T.f i t) (t-s) :=
  Route.ofTrace _ ((T.p i).path.restrict hst ht) rfl (congrArg (T.f i) (by omega))
    (fun k hk=>⟨s+k,by omega,by omega,by omega,rfl⟩)
def pre (T : Theta J) (i : Fin 3) {t : ℕ} (ht : t≤ T.l i) :
    Route J (T.span i 0 t) T.a (T.f i t) t :=
  (T.seg i (Nat.zero_le _) ht).cast (T.start i) rfl (Nat.sub_zero _)
def post (T : Theta J) (i : Fin 3) {s : ℕ} (hs : s≤ T.l i) :
    Route J (T.span i s (T.l i)) (T.f i s) T.b (T.l i-s) :=
  (T.seg i hs le_rfl).cast rfl (T.stop i) rfl
def arm (T : Theta J) (i : Fin 3) :
    Route J (T.span i 0 (T.l i)) T.a T.b (T.l i) :=
  (T.pre i le_rfl).cast rfl (T.stop i) rfl
end Theta
namespace Theta
def rim [DecidableEq V] (T : Theta J) (a b : V) : Set V :=
  {x|x=a∨x=b∨x∉T.verts}
end Theta
namespace Theta
variable (T : Theta J)
theorem armCycle {i j : Fin 3} (hij : i≠j) : T.l i+T.l j∈J.cycleLengths :=
  (T.arm i).cycle (T.arm j).reverse (T.two i j hij) (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })
theorem girthArms (hg : Gir J) {i j : Fin 3} (hij : i≠j) : 6≤ T.l i+T.l j :=
  (hg _ (T.armCycle hij)).1
end Theta
def Theta.ofRoutes {A B C : Set V} {a b : V} {l m n : ℕ}
    (p : Route J A a b l) (q : Route J B a b m) (r : Route J C a b n)
    (hp : 0 < l) (hq : 0 < m) (hr : 0 < n)
    (h₁ : 3≤ l+m) (h₂ : 3≤ l+n) (h₃ : 3≤ m+n)
    (hpq : ∀ x∈A,x∈B→ x=a∨x=b)
    (hpr : ∀ x∈A,x∈C→ x=a∨x=b)
    (hqr : ∀ x∈B,x∈C→ x=a∨x=b) : Theta J:=by
  let arm : (i : Fin 3)→ Route J Set.univ a b (![l,m,n] i) :=
    qar7 (p.mono (Set.subset_univ _)) (q.mono (Set.subset_univ _)) (r.mono (Set.subset_univ _))
  refine ⟨a,b,![l,m,n],arm,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simpa
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  · intro i j hij x hx hy
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact hpq x (p.within x hx) (q.within x hy)
    · exact hpr x (p.within x hx) (r.within x hy)
    · exact hpq x (p.within x hy) (q.within x hx)
    · exact hqr x (q.within x hx) (r.within x hy)
    · exact hpr x (p.within x hy) (r.within x hx)
    · exact hqr x (q.within x hy) (r.within x hx)
namespace Theta
variable {T : Theta J}
theorem qap6 {x y : V} (h : T.Edge x y) : T.Edge y x:=by
  obtain ⟨i,k,hk,h⟩:=h
  exact ⟨i,k,hk,h.symm⟩
variable [DecidableEq V]
abbrev Detour (T : Theta J) (x y : V) (d : ℕ) :=
  Route J (T.rim x y) x y d
def qao6 {x y : V} {d : ℕ} (R : T.Detour x y d) :
    T.Detour y x d :=
  R.reverse.mono fun _ h=>h.elim (Or.inr ∘ Or.inl) (Or.imp_right Or.inr)
theorem qaf6 (hg : Gir J) (hmin : T.IsMin) {i : Fin 3} {s t d : ℕ}
    (hst : s < t) (ht : t≤ T.l i) (hd : 0 < d) (hd' : d≤ 2)
    (R : T.Detour (T.f i s) (T.f i t) d)
    (hE : d=1→ ¬ T.Edge (T.f i s) (T.f i t)) : False:=by
  have h₃ : 3≤ t-s+d:=by
    by_contra h
    exact hE (by omega) ⟨i,s,by omega,Or.inl ⟨rfl,congrArg (T.f i) (by omega)⟩⟩
  have hl:=(hg _ ((T.seg i hst.le ht).cycle R.reverse h₃ (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only }))).1
  obtain ⟨j,hji,_,_⟩:=third i (i+1) (by fin_cases i <;> decide)
  obtain ⟨k,hki,hkj,_⟩:=third i j hji.symm
  have hsum:=T.len_eq hji.symm hki.symm hkj.symm
  let p:=((T.pre i (show s≤ T.l i by omega)).join R (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })).join
    (T.post i ht) (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })
  have hpair (j : Fin 3) : 3≤ s+d+(T.l i-t)+T.l j:=by
    have:=T.pos j
    by_contra h
    apply hE (by omega)
    have hs : s=0:=by omega
    have ht' : t=T.l i:=by omega
    have hj : T.l j=1:=by omega
    exact ⟨j,0,by omega,Or.inl ⟨by rw [hs,T.start,T.start],
      by rw [ht',T.stop,← hj,Nat.zero_add,T.stop]⟩⟩
  have h:=hmin (ofRoutes p (T.arm j) (T.arm k) (by omega) (T.pos j) (T.pos k)
    (hpair j) (hpair k) (T.two j k hkj.symm)
    (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only }) (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only }) (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only }))
  change T.len≤ s+d+(T.l i-t)+T.l j+T.l k at h
  omega
theorem qaq6 (hg : Gir J) (hmin : T.IsMin) {i : Fin 3} {s t d : ℕ}
    (hs : s≤ T.l i) (ht : t≤ T.l i) (hd : 0 < d) (hd' : d≤ 2)
    (R : T.Detour (T.f i s) (T.f i t) d)
    (hE : d=1→ ¬ T.Edge (T.f i s) (T.f i t)) : False:=by
  have hne : s≠t:=fun h=>R.ne hd (congrArg (T.f i) h)
  rcases lt_or_gt_of_ne hne with h|h
  · exact qaf6 hg hmin h ht hd hd' R hE
  · exact qaf6 hg hmin h hs hd hd' (qao6 R) (fun hd e=>hE hd (qap6 e))
theorem qw9 (hmin : T.IsMin) {i j : Fin 3} (hij : i≠j) {s t d : ℕ}
    (hs₀ : 0 < s) (hs : s < T.l i) (ht₀ : 0 < t) (ht : t < T.l j) (hd : 0 < d)
    (R : T.Detour (T.f i s) (T.f j t) d) : s≤ d:=by
  obtain ⟨k,hki,hkj,_⟩:=third i j hij
  have hsum:=T.len_eq hij hki.symm hkj.symm
  let p:=(T.pre j ht.le).reverse.join (T.arm k) (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })
  let q:=R.reverse.join (T.post i hs.le) (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })
  have h:=hmin (ofRoutes (T.post j ht.le) p q (by omega) (by have:=T.pos k;omega)
    (by omega) (by have:=T.two j k hkj.symm;omega) (by omega) (by have:=T.pos k;omega)
    (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only }) (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only }) (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only }))
  change T.len≤ T.l j-t+(t+T.l k)+(d+(T.l i-s)) at h
  omega
theorem qaj2 (hg : Gir J) {i j : Fin 3} (hij : i≠j) {s t d : ℕ}
    (hs₀ : 0 < s) (hs : s < T.l i) (ht₀ : 0 < t) (ht : t < T.l j) (hd : 0 < d)
    (R : T.Detour (T.f i s) (T.f j t) d) : 6≤ s+d+t:=by
  let q:=R.join (T.pre j ht.le).reverse (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })
  have h:=(hg _ ((T.pre i hs.le).cycle q (by omega) (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only }))).1
  omega
def qan5 {i j : Fin 3} (hij : i≠j) (hi : T.l i=4) (hj : T.l j=4)
    (R : T.Detour (T.f i 2) (T.f j 2) 2) : Theta J :=
  let p:=(T.pre i (t:=2) (by omega)).reverse.join (T.pre j (t:=2) (by omega))
    (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })
  let q:=(T.post i (s:=2) (by omega)).join (T.post j (s:=2) (by omega)).reverse
    (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })
  ofRoutes p (q.cast rfl rfl (by omega : (T.l i-2)+(T.l j-2)=4)) R
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only }) (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only }) (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq,Theta.rim];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })
theorem minRoute (hg : Gir J) (hmin : T.IsMin) {i j : Fin 3} {s t d : ℕ}
    (hs : s≤ T.l i) (ht : t≤ T.l j) (hd : 0 < d) (hd' : d≤ 2)
    (R : T.Detour (T.f i s) (T.f j t) d)
    (hE : d=1→ ¬ T.Edge (T.f i s) (T.f j t)) :
    d=2∧i≠j∧s=2∧t=2∧T.l i=4∧T.l j=4 ∧
      ∀ k,k≠i→ k≠j→ T.l k=2:=by
  by_cases hij : i=j
  · subst j
    exact (qaq6 hg hmin hs ht hd hd' R hE).elim
  have hstart (i j : Fin 3) : T.f i 0=T.f j 0:=(T.start i).trans (T.start j).symm
  have hstop (i j : Fin 3) : T.f i (T.l i)=T.f j (T.l j):=(T.stop i).trans (T.stop j).symm
  have move {x y : V} (hx : T.f i s=x) (hy : T.f j t=y) :
      T.Detour x y d:=hx ▸ hy ▸ R
  have same {k : Fin 3} {u v : ℕ} (hu : u≤ T.l k) (hv : v≤ T.l k)
      (e₁ : T.f i s=T.f k u) (e₂ : T.f j t=T.f k v) : False :=
    qaq6 hg hmin hu hv hd hd' (move e₁ e₂) (by simpa only [← e₁,← e₂] using hE)
  have hs₀ : 0 < s:=by
    by_contra h
    obtain rfl : s=0:=by omega
    exact same (Nat.zero_le _) ht (hstart i j) rfl
  have hs' : s < T.l i:=by
    by_contra h
    obtain rfl : s=T.l i:=by omega
    exact same le_rfl ht (hstop i j) rfl
  have ht₀ : 0 < t:=by
    by_contra h
    obtain rfl : t=0:=by omega
    exact same hs (Nat.zero_le _) rfl (hstart j i)
  have ht' : t < T.l j:=by
    by_contra h
    obtain rfl : t=T.l j:=by omega
    exact same hs le_rfl rfl (hstop j i)
  have e₁ : T.f i s=T.rev.f i (T.l i-s):=by rw [qar9];congr 1;omega
  have e₂ : T.f j t=T.rev.f j (T.l j-t):=by rw [qar9];congr 1;omega
  have R' : T.rev.Detour (T.rev.f i (T.l i-s)) (T.rev.f j (T.l j-t)) d :=
    (move e₁ e₂).mono (by simp [rim,rev_verts])
  have c₁:=qw9 hmin hij hs₀ hs' ht₀ ht' hd R
  have c₂:=qw9 hmin (Ne.symm hij) ht₀ ht' hs₀ hs' hd (qao6 R)
  have c₃:=qw9 hmin.rev hij (by omega) (by rw [qam9];omega) (by omega) (by rw [qam9];omega) hd R'
  have c₄:=qw9 hmin.rev (Ne.symm hij) (by omega) (by rw [qam9];omega) (by omega) (by rw [qam9];omega) hd
    (qao6 R')
  have c₅:=qaj2 hg hij hs₀ hs' ht₀ ht' hd R
  have c₆:=qaj2 hg hij (by omega) (by rw [qam9];omega) (by omega) (by rw [qam9];omega) hd R'
  obtain ⟨hd₂,hs₂,ht₂,hi,hj⟩ : d=2∧s=2∧t=2∧T.l i=4∧T.l j=4:=by omega
  subst d s t
  refine ⟨rfl,hij,rfl,rfl,hi,hj,fun k hki hkj=>?_⟩
  have h:=hmin (qan5 hij hi hj R)
  change T.len≤ 10 at h
  have:=T.len_eq hij hki.symm hkj.symm
  have:=T.girthArms hg hki.symm
  omega
end Theta
def Route.inside {A B : Set V} {a b : V} {n : ℕ}
    (p : Route J A a b n) (ha : a∈B) (hb : b∈B) (h : A⊆B) :
    (J.induce B).Walk ⟨a,ha⟩ ⟨b,hb⟩ :=
  p.walk.induce B fun _ hx=>h (p.within _ hx)
theorem Route.inside_spec {A B : Set V} {a b : V} {n : ℕ}
    (p : Route J A a b n) (ha : a∈B) (hb : b∈B) (h : A⊆B) :
    (p.inside ha hb h).IsPath∧(p.inside ha hb h).length=n:=by
  have hm:=Walk.map_induce p.walk (fun _ hx=>h (p.within _ hx))
  exact ⟨Walk.IsPath.of_map (f:=(Embedding.induce B).toHom) (hm ▸ p.simple),
    (Walk.length_map ..).symm.trans ((congrArg Walk.length hm).trans p.length)⟩
namespace Theta
variable [DecidableEq V] (T : Theta J)
theorem connFrom (S : Set V) (small : S.Subsingleton) (ha : T.a∉S) :
    (J.induce ((T.verts : Set V)\S)).Connected:=by
  let A:=(T.verts : Set V)\S
  change (J.induce A).Connected
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨T.a,qar5,ha⟩,?_⟩
  rintro ⟨x,hx,hxs⟩
  obtain ⟨i,k,hk,rfl⟩:=mem_verts.1 hx
  by_cases h : ∃ m≤ k,T.f i m∈S
  · obtain ⟨m,hm,hmS⟩:=h
    have hm₀ : 0 < m:=by
      by_contra h
      exact ha (by simpa [show m=0 by omega,T.start] using hmS)
    have hmk : m < k:=lt_of_le_of_ne hm (fun h=>hxs (h ▸ hmS))
    have hb : T.b∉S:=fun h=>by
      have:=qap3 (T:=T) (hm.trans hk) (small hmS h)
      omega
    have hji : i+1≠i:=by fin_cases i <;> decide
    have h₁ : T.span (i+1) 0 (T.l (i+1))⊆(T.verts : Set V)\S:=by
      rintro y ⟨q,_,_,hq,rfl⟩
      refine ⟨f_mem hq,fun hqS=>?_⟩
      rcases qam1 hji hq (hm.trans hk) (small hqS hmS) with h|h <;> omega
    have h₂ : T.span i k (T.l i)⊆(T.verts : Set V)\S:=by
      rintro y ⟨q,hq,_,hql,rfl⟩
      refine ⟨f_mem hql,fun hqS=>?_⟩
      have:=qw3 hql (hm.trans hk) (small hqS hmS)
      omega
    exact ⟨((T.arm (i+1)).inside (B:=A) ⟨qar5,ha⟩ ⟨qas2,hb⟩ h₁).append
      ((T.post i hk).inside (B:=A) ⟨hx,hxs⟩ ⟨qas2,hb⟩ h₂).reverse⟩
  · exact ⟨(T.pre i hk).inside (B:=A) ⟨qar5,ha⟩ ⟨hx,hxs⟩
      (by rintro _ ⟨m,_,hm,hml,rfl⟩;exact ⟨f_mem hml,fun hmS=>h ⟨m,hm,hmS⟩⟩)⟩
theorem conn (S : Set V) (small : S.Subsingleton) :
    (J.induce ((T.verts : Set V)\S)).Connected:=by
  by_cases ha : T.a∈S
  · rw [← T.rev_verts]
    exact T.rev.connFrom S small (fun hb=>T.a_ne_b (small ha hb))
  · exact T.connFrom S small ha
theorem large (hg : Gir J) : 2 < T.verts.card:=by
  have:=T.girthArms hg (show (0 : Fin 3)≠1 by decide)
  obtain ⟨i,hi⟩ : ∃ i,3≤ T.l i:=by
    by_cases h : 3≤ T.l 0
    · exact ⟨0,h⟩
    · exact ⟨1,by omega⟩
  refine Finset.two_lt_card_iff.mpr ⟨T.f i 0,T.f i 1,T.f i 2,
    f_mem (by omega),f_mem (by omega),f_mem (by omega),?_,?_,?_⟩ <;>
    (intro h;have:=qw3 (by omega) (by omega) h;omega)
theorem deg [Fintype V] [DecidableRel J.Adj] (hI : T.Ind) {x : V} (hx : x∈T.verts) :
    (J.neighborFinset x∩T.verts).card≤ 3:=by
  obtain ⟨i,s,hs,rfl⟩:=mem_verts.1 hx
  let f : Fin 3→ V:=if s=0 then fun j=>T.f j 1 else
    if s=T.l i then fun j=>T.f j (T.l j-1) else ![T.f i (s-1),T.f i (s+1),T.f i s]
  refine (Finset.card_le_card (t:=Finset.univ.image f) ?_).trans (Finset.card_image_le.trans (by simp))
  intro y hy
  simp only [Finset.mem_inter,mem_neighborFinset] at hy
  obtain ⟨j,k,hk,h⟩:=hI _ hx y hy.2 hy.1
  have candidate {v : V} (j : Fin 3) (h : f j=v) : v∈Finset.univ.image f :=
    Finset.mem_image.mpr ⟨j,by simp,h⟩
  have hpos:=T.pos i
  have hinj:=T.inj j i
  by_cases h₀ : s=0
  · have h₁ : T.f j 1∈Finset.univ.image f:=candidate j (by simp [f,h₀])
    grind only
  by_cases h₁ : s=T.l i
  · have h₂ : T.f j (T.l j-1)∈Finset.univ.image f:=candidate j (by simp only [f,ite_eq_right h₀,ite_eq_left h₁])
    grind only
  have hpre : T.f i (s-1)∈Finset.univ.image f:=candidate 0 (by simp [f,h₀,h₁])
  have hpost : T.f i (s+1)∈Finset.univ.image f:=candidate 1 (by simp [f,h₀,h₁])
  grind only
end Theta
def qao1 {a b : V} (p : J.Walk a b) (hp : p.IsPath) {s t : ℕ}
    (hst : s≤ t) (ht : t≤ p.length) :
    Route J {x|∃ k,s≤ k∧k≤ t∧p.getVert k=x}
      (p.getVert s) (p.getVert t) (t-s) :=
  Route.ofTrace _ ((show TracePath J p.getVert p.length from
    ⟨fun _=>p.adj_getVert_succ,hp.getVert_injOn⟩).restrict hst ht)
    rfl (congrArg p.getVert (by omega)) (fun k hk=>⟨s+k,by omega,by omega,rfl⟩)
theorem qak7 [Fintype V] [DecidableEq V] [DecidableRel J.Adj] [Nonempty V]
    (hdeg : ∀ v,4≤ J.degree v) : Nonempty (Theta J):=by
  obtain ⟨a,b,p,hp,hmax⟩:=Walk.exists_isPath_forall_isPath_length_le_length J
  have hnb (y : V) (hy : y∈(J.neighborFinset a).erase (p.getVert 1)) :
      ∃ k,2≤ k∧k≤ p.length∧p.getVert k=y∧J.Adj (p.getVert 0) y:=by
    simp only [Finset.mem_erase,mem_neighborFinset] at hy
    have hm : y∈p.support:=by
      by_contra hm
      have:=hmax y b (.cons hy.2.symm p) (hp.cons hm)
      simp at this
    obtain ⟨k,he,hk⟩:=Walk.mem_support_iff_exists_getVert.mp hm
    have hk₀ : k≠0:=fun h=>hy.2.ne (by simpa [h] using he)
    have hk₁ : k≠1:=fun h=>hy.1 (by simpa [h] using he.symm)
    exact ⟨k,by omega,hk,he,by simpa using hy.2⟩
  have hcard:=Finset.pred_card_le_card_erase (s:=J.neighborFinset a) (a:=p.getVert 1)
  rw [card_neighborFinset_eq_degree] at hcard
  have hd:=hdeg a
  obtain ⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp (by omega : 1 < ((J.neighborFinset a).erase (p.getVert 1)).card)
  obtain ⟨i,hi,hi',rfl,ei⟩:=hnb x hx
  obtain ⟨j,hj,hj',rfl,ej⟩:=hnb y hy
  suffices key : ∀ {i j},2≤ i→ i < j→ j≤ p.length →
      J.Adj (p.getVert 0) (p.getVert i)→ J.Adj (p.getVert 0) (p.getVert j)→ Nonempty (Theta J) by
    rcases lt_or_gt_of_ne (show i≠j from fun h=>hxy (congrArg p.getVert h)) with h|h
    · exact key hi h hj' ei ej
    · exact key hj h hi' ej ei
  intro i j hi hij hj ei ej
  let P:=qao1 p hp (Nat.zero_le i) (show i≤ p.length by omega)
  let Q:=Route.edge ei
  let R:=(Route.edge ej).join (qao1 p hp hij.le hj).reverse (by
    intro x hx hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    obtain ⟨k,hk,hkj,he⟩:=hy
    rcases hx with rfl|rfl
    · have:=hp.getVert_injOn (show k≤ p.length by omega) (show 0≤ p.length by omega) he
      omega
    · rfl)
  refine ⟨Theta.ofRoutes P Q R (by omega) (by decide) (by omega) (by omega) (by omega) (by omega)
    (fun _ _ h=>h) ?_ (fun _ h _=>h)⟩
  intro x hx hy
  obtain ⟨k,_,hki,rfl⟩:=hx
  rcases hy with h|⟨l,hil,hlj,he⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with h|h
    · exact Or.inl h
    · have:=hp.getVert_injOn (show k≤ p.length by omega) hj h
      omega
  · have:=hp.getVert_injOn (show l≤ p.length by omega) (show k≤ p.length by omega) he
    exact Or.inr (congrArg p.getVert (by omega))
theorem qaq3 [Fintype V] [DecidableEq V] [DecidableRel J.Adj] [Nonempty V]
    (hdeg : ∀ v,4≤ J.degree v) : ∃ T : Theta J,T.IsMin:=by
  classical
  obtain ⟨T⟩:=qak7 hdeg
  have h : ∃ n,∃ T : Theta J,T.len=n:=⟨T.len,T,rfl⟩
  obtain ⟨T,hT⟩:=Nat.find_spec h
  exact ⟨T,fun U=>hT ▸ Nat.find_min' h ⟨U,rfl⟩⟩
abbrev Routes (J : SimpleGraph V) (A : Set V) :=
  ∃ x y : V,x≠y∧∃ n : Fin 3→ ℕ,Function.Injective (fun i=>n i % 5) ∧
    Nonempty (∀ i,Route J A x y (n i))
theorem qaf2 {A : Set V} {x y : V} {l m n : ℕ}
    (p : Route J A x y l) (q : Route J A x y m) (r : Route J A x y n) (hp : 0 < l)
    (h₁ : l % 5≠m % 5) (h₂ : l % 5≠n % 5) (h₃ : m % 5≠n % 5) : Routes J A:=by
  refine ⟨x,y,p.ne hp,![l,m,n],?_,⟨?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
  · exact qar7 p q r
abbrev PathResidues (J : SimpleGraph V) (U : Set V) :=
  ∃ x y : U,x≠y∧∃ p : Fin 3→ (J.induce U).Walk x y,
    (∀ i,(p i).IsPath)∧Function.Injective (fun i=>(p i).length % 5)
theorem Routes.paths {A B : Set V} (H : Routes J A) (h : A⊆B) : PathResidues J B:=by
  obtain ⟨x,y,hxy,n,hn,⟨p⟩⟩:=H
  have hx : x∈B:=h ((p 0).first ▸ (p 0).mem 0 (Nat.zero_le _))
  have hy : y∈B:=h ((p 0).last ▸ (p 0).mem _ le_rfl)
  refine ⟨⟨x,hx⟩,⟨y,hy⟩,fun e=>hxy (congrArg Subtype.val e),
    fun i=>(p i).inside hx hy h,fun i=>((p i).inside_spec hx hy h).1,?_⟩
  intro i j e
  apply hn
  simpa only [(p i).inside_spec hx hy h |>.2,(p j).inside_spec hx hy h |>.2] using e
namespace Theta
variable [DecidableEq V] (T : Theta J)
theorem twoResidues {i j k : Fin 3} (hij : i≠j) (hik : i≠k)
    (hi : 3≤ T.l i) (e : T.l i % 5=T.l j % 5) (hne : T.l k % 5≠T.l i % 5) :
    Routes J (T.verts : Set V):=by
  have step (c : ℕ) (hc : c < T.l i)
      (h₁ : (T.l i-c) % 5≠(c+T.l j) % 5) (h₂ : (T.l i-c) % 5≠(c+T.l k) % 5)
      (h₃ : (c+T.l j) % 5≠(c+T.l k) % 5) : Routes J (T.verts : Set V):=by
    let p:=(T.pre i hc.le).reverse
    exact qaf2 ((T.post i hc.le).mono T.span_mem)
      ((p.join (T.arm j) (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })).mono (Set.union_subset T.span_mem T.span_mem))
      ((p.join (T.arm k) (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })).mono (Set.union_subset T.span_mem T.span_mem))
      (by omega) h₁ h₂ h₃
  by_cases h : (T.l i-1) % 5=(1+T.l k) % 5
  · exact step 2 (by omega) (by omega) (by omega) (by omega)
  · exact step 1 (by omega) (by omega) h (by omega)
theorem allResidues {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : 3≤ T.l i) (hj : 3≤ T.l j) (e₁ : T.l i % 5=T.l j % 5) (e₂ : T.l j % 5=T.l k % 5) :
    Routes J (T.verts : Set V):=by
  let a:=(T.pre i (t:=1) (by omega)).reverse
  let b:=T.post i (s:=1) (by omega)
  let c:=(T.post j (s:=2) (by omega)).reverse
  let d:=T.pre j (t:=2) (by omega)
  let p:=b.join c (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })
  let q:=(a.join (T.arm k) (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })).join c (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })
  let r:=(b.join (T.arm k).reverse (by classical { intro x;simp only [Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })).join d (by classical { intro x;simp only [Set.mem_union,Theta.span,Set.mem_ofPred_eq];intro hx hy;have hi:=T.inj;have hs:=T.start;have ht:=T.stop;have hm (i : Fin 3) (k : ℕ) (hk : k≤ T.l i) : T.f i k∈T.verts:=T.f_mem hk;grind only })
  exact qaf2 (p.mono (Set.union_subset T.span_mem T.span_mem))
    (q.mono (Set.union_subset (Set.union_subset T.span_mem T.span_mem) T.span_mem))
    (r.mono (Set.union_subset (Set.union_subset T.span_mem T.span_mem) T.span_mem))
    (by omega) (by omega) (by omega) (by omega)
theorem residues (hg : Gir J) : Routes J (T.verts : Set V):=by
  by_cases h : Function.Injective (fun i=>T.l i % 5)
  · exact ⟨T.a,T.b,T.a_ne_b,T.l,h,⟨fun i=>(T.arm i).mono T.span_mem⟩⟩
  obtain ⟨i,j,e,hij⟩ : ∃ i j,T.l i % 5=T.l j % 5∧i≠j:=by
    by_contra H
    exact h fun i j e=>by_contra fun h=>H ⟨i,j,e,h⟩
  obtain ⟨k,hki,hkj,_⟩:=third i j hij
  have:=T.girthArms hg hij
  have:=T.girthArms hg hki
  have:=T.girthArms hg hkj
  by_cases ek : T.l k % 5=T.l i % 5
  · by_cases hi : 3≤ T.l i
    · by_cases hj : 3≤ T.l j
      · exact T.allResidues hij hki.symm hkj.symm hi hj e (by omega)
      · exact T.allResidues hki.symm hij hkj hi (by omega) ek.symm (by omega)
    · exact T.allResidues hkj.symm hij.symm hki (by omega) (by omega) (by omega) ek
  · by_cases hi : 3≤ T.l i
    · exact T.twoResidues hij hki.symm hi e ek
    · exact T.twoResidues hij.symm hkj.symm (by omega) e.symm (by omega)
end Theta
def kn (v : Fin 10) : List (Fin 10) :=
  ![[1,5,8],[0,2],[1,3,9],[2,4],[3,7,8],[0,6],[5,7,9],[4,6],[0,4],[2,6]] v
def qao4 : ℕ→ Fin 10→ List (List (Fin 10))
  | 0,a=>[[a]]
  | n+1,a=>(kn a).flatMap fun b =>
      (qao4 n b).filterMap fun p=>if a∈p then none else some (a :: p)
def Certificate (a b : Fin 10) (n : ℕ) (p : List (Fin 10)) : Prop :=
  p[0]! = a∧p[n]! = b∧(∀ i : Fin n,p[i.val+1]!∈kn p[i.val]!) ∧
    ∀ i j : Fin (n+1),p[i.val]! = p[j.val]!→ i=j
instance (a b : Fin 10) (n : ℕ) (p : List (Fin 10)) :
    Decidable (Certificate a b n p):=by unfold Certificate;infer_instance
theorem qao3 : ∀ a b : Fin 10,a≠b→ b∉kn a →
    ∃ n∈([2,3,4] : List ℕ),∃ p∈qao4 n a,Certificate a b n p:=by decide
theorem qak2 : ∀ a b : Fin 10,a≠b →
    ∃ n∈([1,2,3,8] : List ℕ),∃ p∈qao4 n a,Certificate a b n p:=by decide
theorem qar3 : ∀ a : Fin 10,(kn a).toFinset.card≤ 3:=by decide
def Certificate.route {a b : Fin 10} {n : ℕ} {p : List (Fin 10)}
    (h : Certificate a b n p) (f : Fin 10→ V) (hf : Function.Injective f)
    (hE : ∀ i j,j∈kn i→ J.Adj (f i) (f j)) :
    Route J (Set.range f) (f a) (f b) n :=
  Route.ofTrace (fun k=>f p[k]!)
    ⟨fun k hk=>hE _ _ (h.2.2.1 ⟨k,hk⟩),fun i hi j hj he =>
      congrArg Fin.val (h.2.2.2 ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩ (hf he))⟩
    (congrArg f h.1) (congrArg f h.2.1) (fun k _=>⟨p[k]!,rfl⟩)
def qn5 (T : Theta J) (i j k : Fin 3) (w : V) (x : Fin 10) : V :=
  if x.val≤ 4 then T.f i x.val else if x.val≤ 7 then T.f j (x.val-4)
  else if x.val=8 then T.f k 1 else w
namespace Theta
variable [DecidableEq V] {T : Theta J} {i j k : Fin 3} {w : V}
theorem klabel_inj (hij : i≠j) (hki : k≠i) (hkj : k≠j)
    (hi : T.l i=4) (hj : T.l j=4) (hk : T.l k=2) (hw : w∉T.verts) :
    Function.Injective (qn5 T i j k w):=by
  intro x y h
  apply Fin.ext
  have hx:=x.isLt
  have hy:=y.isLt
  have hinj:=T.inj
  have hm (r : Fin 3) (s : ℕ) (hs : s≤ T.l r) : T.f r s∈T.verts:=f_mem hs
  simp only [qn5] at h
  split_ifs at h <;> grind only
omit [DecidableEq V] in
theorem klabel_edges (hi : T.l i=4) (hj : T.l j=4) (hk : T.l k=2)
    (h₁ : J.Adj (T.f i 2) w) (h₂ : J.Adj w (T.f j 2)) :
    ∀ x y,y∈kn x→ J.Adj (qn5 T i j k w x) (qn5 T i j k w y):=by
  have ja : T.f j 0=T.f i 0:=(T.start j).trans (T.start i).symm
  have jb : T.f j 4=T.f i 4:=by simpa only [hi,hj] using (T.stop j).trans (T.stop i).symm
  have ka : T.f k 0=T.f i 0:=(T.start k).trans (T.start i).symm
  have kb : T.f k 2=T.f i 4:=by rw [← hk,T.stop,← hi,T.stop]
  have hi':=T.adj i
  have hj':=T.adj j
  have hk':=T.adj k
  have hs (u v : V) : J.Adj u v→ J.Adj v u:=Adj.symm
  intro x y h
  fin_cases x <;> fin_cases y
  all_goals try (exfalso;revert h;decide)
  all_goals
    norm_num [qn5]
    grind only
theorem klabel_cover (hcov : ∀ r,r=i∨r=j∨r=k)
    (hi : T.l i=4) (hj : T.l j=4) (hk : T.l k=2) :
    Set.range (qn5 T i j k w)=↑(insert w T.verts):=by
  ext v
  constructor
  · rintro ⟨r,rfl⟩
    rw [Finset.mem_coe,Finset.mem_insert]
    unfold qn5
    split_ifs <;> first|exact Or.inl rfl|exact Or.inr (f_mem (by omega))
  · simp only [Finset.mem_coe,Finset.mem_insert,mem_verts]
    rintro (rfl|⟨r,m,hm,rfl⟩)
    · exact ⟨9,rfl⟩
    rcases hcov r with e|e|e <;> subst r
    · exact ⟨⟨m,by omega⟩,by simp [qn5,show m≤ 4 by omega]⟩
    · by_cases h₀ : m=0
      · exact ⟨0,by simp [qn5,h₀,T.start]⟩
      by_cases h₄ : m=4
      · exact ⟨4,by simpa [qn5,h₄,hi,hj] using (T.stop i).trans (T.stop j).symm⟩
      exact ⟨⟨m+4,by omega⟩,by simp [qn5,show ¬m+4≤ 4 by omega,show m+4≤ 7 by omega]⟩
    · have : m≤ 2:=by omega
      interval_cases m
      · exact ⟨0,by simp [qn5,T.start]⟩
      · exact ⟨8,rfl⟩
      · exact ⟨4,by simpa [qn5,hi,hk] using (T.stop i).trans (T.stop k).symm⟩
end Theta
theorem qap0 [Fintype V] [DecidableEq V] [DecidableRel J.Adj] (hg : Gir J)
    (U : Finset V) (f : Fin 10→ V) (hf : Function.Injective f) (hU : Set.range f=↑U)
    (hE : ∀ a b,b∈kn a→ J.Adj (f a) (f b)) :
    (∀ x∈U,(J.neighborFinset x∩U).card≤ 3) ∧
    ∀ z,z∉U→ (J.neighborFinset z∩U).card≤ 1:=by
  constructor
  · intro x hx
    obtain ⟨a,rfl⟩ : x∈Set.range f:=hU.symm ▸ hx
    refine (Finset.card_le_card (t:=(kn a).toFinset.image f) ?_).trans
      (Finset.card_image_le.trans (qar3 a))
    intro y hy
    simp only [Finset.mem_inter,mem_neighborFinset] at hy
    obtain ⟨b,rfl⟩ : y∈Set.range f:=hU.symm ▸ hy.2
    refine Finset.mem_image.mpr ⟨b,List.mem_toFinset.mpr ?_,rfl⟩
    by_contra hn
    obtain ⟨n,hn',p,_,hp⟩:=qao3 a b (fun h=>hy.1.ne (congrArg f h)) hn
    simp at hn'
    have:=(hg _ ((hp.route f hf hE).cycle (Route.edge hy.1.symm) (by omega)
      (by intro y _ hy;simpa [or_comm] using hy))).1
    omega
  · intro z hz
    by_contra h
    obtain ⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp (by omega : 1 < (J.neighborFinset z∩U).card)
    simp only [Finset.mem_inter,mem_neighborFinset] at hx hy
    obtain ⟨a,rfl⟩ : x∈Set.range f:=hU.symm ▸ hx.2
    obtain ⟨b,rfl⟩ : y∈Set.range f:=hU.symm ▸ hy.2
    obtain ⟨n,hn,p,_,hp⟩:=qak2 a b (fun e=>hxy (congrArg f e))
    simp at hn
    have hc:=(hp.route f hf hE).cycle (Route.via hy.1.symm hx.1 hxy.symm) (by omega) (by
      intro v hv hv'
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv'
      rcases hv' with rfl|rfl|rfl
      · exact Or.inr rfl
      · exact (hz (show _∈(U : Set V) by rwa [← hU])).elim
      · exact Or.inl rfl)
    obtain ⟨h₁,h₂⟩:=hg _ hc
    omega
theorem qal0 {A B : Set V} (hA : (J.induce A).Connected) (hAB : A⊆B)
    (hB : ∀ x∈B,x∈A∨∃ y∈A,J.Adj x y) : (J.induce B).Connected:=by
  obtain ⟨v⟩:=hA.nonempty
  have hreach : ∀ (y : V) (hy : y∈A),
      (J.induce B).Reachable ⟨v.1,hAB v.2⟩ ⟨y,hAB hy⟩:=by
    intro y hy
    exact (hA.preconnected v ⟨y,hy⟩).map (J.induceHomOfLE hAB).toHom
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨v.1,hAB v.2⟩,?_⟩
  rintro ⟨x,hx⟩
  rcases hB x hx with h|⟨y,hy,hxy⟩
  · exact hreach x h
  · exact (hreach y hy).trans (Adj.reachable (induce_adj.2 hxy.symm))
theorem qaq1 [DecidableEq V] (T : Theta J) {w x y : V}
    (hx : x∈T.verts) (hy : y∈T.verts) (hne : x≠y)
    (ex : J.Adj w x) (ey : J.Adj w y) (S : Finset V) (hS : S.card < 2) :
    (J.induce ((↑(insert w T.verts) : Set V)\↑S)).Connected:=by
  have hs : (S : Set V).Subsingleton:=Finset.card_le_one.mp (by omega)
  refine qal0 (T.conn ↑S hs) (fun v hv=>⟨Finset.mem_insert_of_mem hv.1,hv.2⟩) ?_
  intro z hz
  rcases Finset.mem_insert.mp hz.1 with rfl|hT
  · by_cases h : x∈S
    · exact Or.inr ⟨y,⟨hy,fun h'=>hne (hs h h')⟩,ey⟩
    · exact Or.inr ⟨x,⟨hx,h⟩,ex⟩
  · exact Or.inl ⟨hT,hz.2⟩
theorem Theta.induced [DecidableEq V] {T : Theta J} (hg : Gir J) (hmin : T.IsMin) :
    T.Ind:=by
  intro x hx y hy h
  by_contra he
  obtain ⟨i,s,hs,rfl⟩:=T.mem_verts.mp hx
  obtain ⟨j,t,ht,rfl⟩:=T.mem_verts.mp hy
  let p:=(Route.edge h).mono (B:=T.rim (T.f i s) (T.f j t))
    (by simp [Theta.rim,Set.insert_subset_iff])
  have h:=(T.minRoute hg hmin hs ht (by decide) (by decide) p (fun _=>he)).1
  omega
theorem thetaCore_H2 :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (J : SimpleGraph V)
      [DecidableRel J.Adj],
      (∀ v,4≤ J.degree v) →
      (∀ S : Finset V,S.card < 2→ (J.induce ((S : Set V)ᶜ)).Connected) →
      (∀ n∈({3,4,5,10} : Finset ℕ),n∉J.cycleLengths) →
      ∃ U : Finset V,2 < U.card ∧
        (∀ S : Finset V,S.card < 2 →
          (J.induce ((U : Set V)\(S : Set V))).Connected) ∧
        (∀ v∈U,(J.neighborFinset v∩U).card≤ 3) ∧
        (∀ v,v∉U→ (J.neighborFinset v∩U).card≤ 1) ∧
        ∃ x y : (U : Set V),x≠y ∧
          ∃ p : Fin 3→ (J.induce (U : Set V)).Walk x y,
            (∀ i,(p i).IsPath)∧Function.Injective (fun i=>(p i).length % 5):=by
  intro V _ _ J _ hdeg hconn hcyc
  have hg : Gir J:=by
    rintro n ⟨v,p,hp,rfl⟩
    have hl:=hp.three_le_length
    have hm : p.length∈J.cycleLengths:=⟨v,p,hp,rfl⟩
    refine ⟨?_,fun h=>hcyc _ (by simp [h]) hm⟩
    by_contra h
    rcases (show p.length=3∨p.length=4∨p.length=5 by omega) with e|e|e <;>
      exact hcyc _ (by simp [e]) hm
  have : Nonempty V:=by
    obtain ⟨v⟩:=(hconn ∅ (by simp)).nonempty
    exact ⟨v.val⟩
  obtain ⟨T,hmin⟩:=qaq3 hdeg
  by_cases h : ∃ w,w∉T.verts∧1 < (J.neighborFinset w∩T.verts).card
  · obtain ⟨w,hw,hn⟩:=h
    obtain ⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp hn
    simp only [Finset.mem_inter,mem_neighborFinset] at hx hy
    have hc:=qaq1 T hx.2 hy.2 hne hx.1 hy.1
    obtain ⟨i,s,hs,rfl⟩:=T.mem_verts.mp hx.2
    obtain ⟨j,t,ht,rfl⟩:=T.mem_verts.mp hy.2
    let p:=(Route.via hx.1.symm hy.1 hne).mono (B:=T.rim (T.f i s) (T.f j t))
      (by simp [Theta.rim,Set.insert_subset_iff,hw])
    obtain ⟨_,hij,rfl,rfl,hi,hj,hl⟩:=T.minRoute hg hmin hs ht (by decide) le_rfl p (by omega)
    obtain ⟨k,hki,hkj,hcov⟩:=Theta.third i j hij
    have hk:=hl k hki hkj
    obtain ⟨hd,he⟩:=qap0 hg _ _ (T.klabel_inj hij hki hkj hi hj hk hw)
      (T.klabel_cover hcov hi hj hk) (T.klabel_edges hi hj hk hx.1.symm hy.1)
    have hsub:=Finset.subset_insert w T.verts
    exact ⟨insert w T.verts,(T.large hg).trans_le (Finset.card_le_card hsub),hc,hd,he,
      (T.residues hg).paths hsub⟩
  · exact ⟨T.verts,T.large hg,fun S hS=>T.conn ↑S (Finset.card_le_one.mp (by omega)),
      fun _ hx=>T.deg (T.induced hg hmin) hx,fun w hw=>Nat.le_of_not_gt (fun h'=>h ⟨w,hw,h'⟩),
      (T.residues hg).paths subset_rfl⟩
end Dt
end M1
