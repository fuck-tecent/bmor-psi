import Mathlib
import Conjectures.Erdos.P104.Part001

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open Finset
open scoped Classical
namespace RC
variable{L:Type*}[Field L][CharZero L]
def Anc(S:Fset L)(x:L):Prop:=IsAlgebraic (Algebra.adjoin ℚ (S:Set L)) x
def dim(S:Fset L):ℕ:=((AlgebraicIndependent.matroid ℚ L).eRk (S:Set L)).toNat
lemma ancEq(S:Fset L):
  {x | Anc S x}=(AlgebraicIndependent.matroid ℚ L).closure S:=by
 rw[AlgebraicIndependent.matroid_closure_eq]
 rfl
lemma ancOfMem{S:Fset L}{x:L}(h:x∈S):Anc S x:=by
 change x∈{y | Anc S y}
 rw[ancEq]
 exact(AlgebraicIndependent.matroid ℚ L).subset_closure S (by simp) h
lemma Anc.transfer{S T:Fset L}{x:L}
  (h:Anc S x)(g:∀y∈S,Anc T y):Anc T x:=IsAlgebraic.adjoin_of_forall_isAlgebraic (fun y hy=>g y hy.1) h
lemma Anc.mono{S T:Fset L}{x:L}(h:Anc S x)(hST:S⊆T):Anc T x:=h.transfer fun _ hy=>ancOfMem (hST hy)
lemma ancCountable(S:Fset L):Set.Countable {x | Anc S x}:=by
 have hc:Countable (Algebra.adjoin ℚ (S:Set L)):=by
  have:Countable (MvPolynomial ↥(S:Set L) ℚ):=
   Countable.of_equiv _ (MvPolynomial.basisMonomials _ ℚ).repr.toEquiv.symm
  rw[Algebra.adjoin_eq_range]
  exact Set.countable_range _
 exact Algebraic.countable _ L
lemma rankFin(S:Fset L):
  (AlgebraicIndependent.matroid ℚ L).eRk (S:Set L)≠⊤:=by simp
lemma dimCard(S:Fset L):dim S<=S.card:=by
 simpa[dim] using ENat.toNat_le_toNat ((AlgebraicIndependent.matroid ℚ L).eRk_le_encard (S:Set L)) (by simp)
lemma dimLe{S T:Fset L} (h:∀x∈S,Anc T x):dim S<=dim T:=by
 let M:=AlgebraicIndependent.matroid ℚ L
 exact ENat.toNat_le_toNat ((M.eRk_mono (by
  unfold M
  rw[←ancEq]
  exact fun x hx=>h x hx)).trans_eq (M.eRk_closure_eq T)) (rankFin T)
lemma dimMono{S T:Fset L}(h:S⊆T):dim S<=dim T:=dimLe fun _ hx=>ancOfMem (h hx)
lemma dimSubmod(S T:Fset L):dim (S∩T)+dim (S∪T)<=dim S+dim T:=by
 have he:=(AlgebraicIndependent.matroid ℚ L).eRk_inter_add_eRk_union_le (S:Set L) (T:Set L)
 rw[←coe_inter,←coe_union] at he
 have h:=ENat.toNat_le_toNat he (by simp)
 rwa[ENat.toNat_add (rankFin _) (rankFin _),
  ENat.toNat_add (rankFin _) (rankFin _)] at h
lemma dimSubadd(S T:Fset L):dim (S∪T)<=dim S+dim T:=(Nat.le_add_left _ _).trans (dimSubmod S T)
lemma dimInsert{S:Fset L} {x:L} (h:¬Anc S x):
  dim (insert x S)=dim S+1:=by
 have he:x∈(AlgebraicIndependent.matroid ℚ L).E \
   (AlgebraicIndependent.matroid ℚ L).closure S:=by
  rw[←ancEq]
  exact⟨by simp,h⟩
 unfold dim
 rw[coe_insert,Matroid.eRk_insert_eq_add_one he,ENat.toNat_add (rankFin S) (by simp)]
 simp
lemma ancOfDim{S T:Fset L}(hST:S⊆T)(hr:dim T<=dim S)
  {x:L}(hx:x∈T):Anc S x:=by
 by_contra hn
 have h:=dimMono (insert_subset hx hST)
 rw[dimInsert hn] at h
 omega
variable{τ:L ≃+* L}
omit [CharZero L] in
lemma OnUnit.symm{x u:L} (h:OnUnit τ x u):OnUnit τ u x:=by
 unfold OnUnit at *
 rw[←neg_sub x u,←neg_sub (τ x) (τ u),neg_mul_neg,h]
omit [CharZero L] in
lemma onUnitProd{x y u:L}(h:OnUnit τ x u)(k:OnUnit τ y u):
  (x-u)*(y-u)*(τ x-τ y)=y-x:=by
 unfold OnUnit at *
 linear_combination (y-u)*h-(x-u)*k
lemma onUnitAnc{S:Fset L} {x y u:L} (hxy:x≠y) (hx:Anc S x) (hy:Anc S y)
  (hx':Anc S (τ x)) (hy':Anc S (τ y)) (h:OnUnit τ x u) (k:OnUnit τ y u):
  Anc S u:=by
 unfold Anc at *
 have he:(x-u)*(y-u)=(y-x)/(τ x-τ y):=
  (eq_div_iff (sub_ne_zero.mpr (τ.injective.ne hxy))).mpr (onUnitProd h k)
 have hc:(u-(x+y)/2)^2=(x-y)^2/4+(y-x)/(τ x-τ y):=by
  rw[←he]
  ring
 have hc2:IsAlgebraic (Algebra.adjoin ℚ (S:Set L)) (2:L):=by
  simpa using isAlgebraic_natCast (R:=Algebra.adjoin ℚ (S:Set L)) (A:=L) 2
 have hc4:IsAlgebraic (Algebra.adjoin ℚ (S:Set L)) (4:L):=by
  simpa using isAlgebraic_natCast (R:=Algebra.adjoin ℚ (S:Set L)) (A:=L) 4
 have h₁:IsAlgebraic (Algebra.adjoin ℚ (S:Set L)) (u-(x+y)/2):=by
  apply IsAlgebraic.of_pow (n:=2) (by decide)
  rw[hc,div_eq_mul_inv,div_eq_mul_inv (y-x)]
  exact((((hx.sub hy).pow _).mul hc4.inv)).add
   ((hy.sub hx).mul (hx'.sub hy').inv)
 simpa only[←div_eq_mul_inv,sub_add_cancel] using h₁.add ((hx.add hy).mul hc2.inv)
def Knows(τ:L ≃+* L)(S:Fset L)(x:L):Prop:=Anc S x∧Anc S (τ x)
lemma Knows.other{S:Fset L}{x y u:L}(hx:Knows τ S x)(hy:Knows τ S y)
  (hxy:x≠y)(h:OnUnit τ x u)(k:OnUnit τ y u):
  Knows τ S u:=by
 have hu:=onUnitAnc hxy hx.1 hy.1 hx.2 hy.2 h k
 refine⟨hu,?_⟩
 have he:τ u=τ x-(x-u)⁻¹:=by
  rw[←(eq_inv_of_mul_eq_one_right h)]
  ring
 rw[he]
 exact IsAlgebraic.sub hx.2 (IsAlgebraic.inv (IsAlgebraic.sub hx.1 hu))
end RC
namespace RC.HugeTable
variable{L:Type*}[Field L][CharZero L]{τ:L ≃+* L}
variable(T:HugeTable L τ){D I J:Fset ℝ}{S:Fset L}
def sls(D I:Fset ℝ):Fset L:=(D.image fun a=>T.a (insert a I))∪(D.image fun a=>T.b (insert a I)) ∪
  (D.offDiag.image fun p=>T.c (insert p.1 (insert p.2 I)))
def bundle(D I:Fset ℝ):Fset L:=T.sls D I∪(T.sls D I).image τ
omit [CharZero L] in
lemma bundleSt(ht:Function.Involutive τ)(D I:Fset ℝ):
  ∀x∈T.bundle D I,τ x∈T.bundle D I:=by
 intro x hx
 rcases mem_union.mp hx with hx | hx
 ·exact memUnR _ (inImgOf _ hx)
 obtain⟨y,hy,rfl⟩:=inImg.mp hx
 rw[ht y]
 exact memUnL _ hy
def KA(D:Fset ℝ)(S:Fset L)(I:Fset ℝ):=∀a∈D,Knows τ S (T.a (insert a I))
def KB(D:Fset ℝ)(S:Fset L)(I:Fset ℝ):=∀a∈D,Knows τ S (T.b (insert a I))
def KC(D:Fset ℝ)(S:Fset L)(I:Fset ℝ):=∀a∈D,∀b∈D,a≠b->Knows τ S (T.c (insert a (insert b I)))
def All(D:Fset ℝ)(S:Fset L)(I:Fset ℝ):=∀x∈T.bundle D I,Anc S x
lemma all_iff:T.All D S I↔T.KA D S I∧T.KB D S I∧T.KC D S I:=by
 constructor
 ·intro h
  have hg (x)(hx:x∈T.sls D I):Knows τ S x:=
   ⟨h _ (memUnL _ hx),h _ (memUnR _ (inImgOf _ hx))⟩
  refine⟨fun a ha=>hg _ (memUnL _ (memUnL _ (inImgOf _ ha))),
   fun a ha=>hg _ (memUnL _ (memUnR _ (inImgOf _ ha))),?_⟩
  intro a ha b hb hn
  have hmem:(a,b)∈D.offDiag:=mem_offDiag.mpr ⟨ha,hb,hn⟩
  exact hg _ (memUnR _ (inImgOf _ hmem))
 ·rintro⟨ha,hb,hc⟩
  have hg (x)(hx:x∈T.sls D I):Knows τ S x:=by
   rcases mem_union.mp hx with hx | hx
   ·rcases mem_union.mp hx with hx | hx
    ·obtain⟨a,h,rfl⟩:=inImg.mp hx
     exact ha a h
    obtain⟨b,h,rfl⟩:=inImg.mp hx
    exact hb b h
   ·obtain⟨⟨a,b⟩,h,rfl⟩:=inImg.mp hx
    obtain⟨h₁,h₂,h₃⟩:=mem_offDiag.mp h
    exact hc a h₁ b h₂ h₃
  intro x hx
  rcases mem_union.mp hx with hx | hx
  ·exact(hg x hx).1
  obtain⟨y,hy,rfl⟩:=inImg.mp hx
  exact(hg y hy).2
lemma known(h:T.bundle D I⊆S):T.All D S I:=fun _ hx=>ancOfMem (h hx)
structure Apart(D I J:Fset ℝ):Prop where
 left:Disjoint D I
 right:Disjoint D J
 sep:Disjoint I J
lemma Apart.swap(h:Apart D I J):Apart D J I:=⟨h.right,h.left,h.sep.symm⟩
lemma Apart.shift(h:Apart D I J) {a b:ℝ} (ha:a∈D) (hb:b∈D)
  (hne:a≠b):Disjoint (insert a I) (insert b J):=by
 refine disjoint_insert_left.mpr ⟨?_,disjoint_insert_right.mpr
  ⟨disjoint_left.mp h.left hb,h.sep⟩⟩
 simp[hne,disjoint_left.mp h.right ha]
lemma shiftsNe{a b:ℝ}(ha:a∈D)(hd:Disjoint D I)(hn:a≠b):
  insert a I≠insert b I:=by
 intro he
 exact disjoint_left.mp hd ha ((mem_insert.mp (he ▸ mem_insert_self a I)).resolve_left hn)
lemma choices(hD:D.card=3){a:ℝ}(ha:a∈D):
  ∃b∈D,∃c∈D,a≠b∧a≠c∧b≠c:=by
 have hc:1<(D.erase a).card:=by simp[card_erase_of_mem ha,hD]
 obtain⟨b,hb,c,hc',hne⟩:=one_lt_card.mp hc
 exact⟨b,mem_of_mem_erase hb,c,mem_of_mem_erase hc',(ne_of_mem_erase hb).symm,
  (ne_of_mem_erase hc').symm,hne⟩
omit [CharZero L] in
lemma cell(h:Apart D I J) {a b:ℝ} (ha:a∈D) (hb:b∈D) (hne:a≠b):
  OnUnit τ (T.a (insert a I)) (T.z (insert a I) (insert b J)) ∧
  OnUnit τ (T.b (insert b J)) (T.z (insert a I) (insert b J)) ∧
  OnUnit τ (T.c (insert a (insert b (I∪J)))) (T.z (insert a I) (insert b J)):=by
 simpa[insert_union,union_insert,insert_comm] using T.incidence _ _ (h.shift ha hb hne)
lemma recoverC(h:Apart D I J) (hA:T.KA D S I) (hB:T.KB D S J):
  T.KC D S (I∪J):=by
 intro a ha b hb hn
 let⟨a₁,b₁,c₁⟩:=T.cell h ha hb hn
 let⟨a₂,b₂,c₂⟩:=T.cell h hb ha hn.symm
 rw[insert_comm b a] at c₂
 exact ((hA a ha).other (hB b hb) (T.sep _ _).1 a₁ b₁).other ((hA b hb).other (hB a ha) (T.sep _ _).1 a₂ b₂) (fun e=>shiftsNe ha h.left hn
  (T.iz (h.shift ha hb hn) (h.shift hb ha hn.symm) e).1) c₁.symm c₂.symm
section
variable(hD:D.card=3)(h:Apart D I J)
include hD h
lemma recoverA (hB:T.KB D S J)
  (hC:T.KC D S (I∪J)):T.KA D S I:=by
 intro a ha
 let⟨b,hb,c,hc,hab,hac,hbc⟩:=choices hD ha
 let⟨a₁,b₁,c₁⟩:=T.cell h ha hb hab
 let⟨a₂,b₂,c₂⟩:=T.cell h ha hc hac
 exact ((hB b hb).other (hC a ha b hb hab) (T.sep _ _).2.2 b₁ c₁).other ((hB c hc).other (hC a ha c hc hac) (T.sep _ _).2.2 b₂ c₂) (fun e=>shiftsNe hb h.right hbc
  (T.iz (h.shift ha hb hab) (h.shift ha hc hac) e).2) a₁.symm a₂.symm
lemma recoverB (hA:T.KA D S I)
  (hC:T.KC D S (I∪J)):T.KB D S J:=by
 intro a ha
 let⟨b,hb,c,hc,hab,hac,hbc⟩:=choices hD ha
 let⟨a₁,b₁,c₁⟩:=T.cell h hb ha hab.symm
 let⟨a₂,b₂,c₂⟩:=T.cell h hc ha hac.symm
 exact ((hA b hb).other (hC b hb a ha hab.symm) (T.sep _ _).2.1 a₁ c₁).other ((hA c hc).other (hC c hc a ha hac.symm) (T.sep _ _).2.1 a₂ c₂) (fun e=>shiftsNe hb h.left hbc
  (T.iz (h.shift hb ha hab.symm) (h.shift hc ha hac.symm) e).1) b₁.symm b₂.symm
lemma allUnion(hf:T.All D S ∅)
  (hi:T.All D S I)(hj:T.All D S J):T.All D S (I∪J):=by
 obtain⟨ha,hb,_⟩:=T.all_iff.mp hf
 have hc:=T.recoverC h (T.all_iff.mp hi).1 (T.all_iff.mp hj).2.1
 have h₁:Apart D (I∪J) ∅:=⟨(disjoint_union_right.mpr ⟨h.left,h.right⟩),by simp,by simp⟩
 refine T.all_iff.mpr ⟨T.recoverA hD h₁ hb ?_,T.recoverB hD h₁.swap ha ?_,hc⟩
 ·simpa only[union_empty] using hc
 ·simpa only[empty_union] using hc
lemma allRight(hf:T.All D S ∅)
  (hi:T.All D S I)(hu:T.All D S (I∪J)):T.All D S J:=by
 let⟨hai,hbi,_⟩:=T.all_iff.mp hi
 have hc:=(T.all_iff.mp hu).2.2
 have hb:=T.recoverB hD h hai hc
 rw[union_comm] at hc
 have ha:=T.recoverA hD h.swap hbi hc
 refine T.all_iff.mpr ⟨ha,hb,?_⟩
 simpa using T.recoverC (⟨h.right,by simp,by simp⟩) ha (T.all_iff.mp hf).2.1
lemma allLeft(hf:T.All D S ∅)
  (hj:T.All D S J)(hu:T.All D S (I∪J)):T.All D S I:=by
 rw[union_comm] at hu
 exact T.allRight hD h.swap hf hj hu
end
end RC.HugeTable
namespace RC
variable{L:Type*}[Field L][CharZero L]
section
lemma dimGain{K K':Fset L}(h:K⊆K')(X:Fset L):
  dim (K'∪X)+dim K<=dim K'+dim (K∪X):=by
 have he:K'∪(K∪X)=K'∪X:=by rw[←union_assoc,union_eq_left.mpr h]
 have h₁:=dimSubmod K' (K∪X)
 rw[he] at h₁
 rw[add_comm]
 exact(add_le_add_left (dimMono (subset_inter h subUnL)) _).trans h₁
lemma dimGainBd{K K' X:Fset L}{d:ℕ}(h:K⊆K')
  (hk:dim (K∪X)<=dim K+d):dim (K'∪X)<=dim K'+d:=by
 have he:=dimGain h X
 omega
def Stable(τ:L ≃+* L)(K:Fset L):Prop:=∀x∈K,τ x∈K
omit [CharZero L] in
lemma Stable.union{τ:L ≃+* L}{K V:Fset L}(h:Stable τ K)(h':Stable τ V):
  Stable τ (K∪V):=by
 intro x hx
 rcases mem_union.mp hx with hx | hx
 ·exact memUnL _ (h x hx)
 ·exact memUnR _ (h' x hx)
namespace HugeTable
variable{τ:L ≃+* L}(T:HugeTable L τ)
def Avoid(B:Set ℝ)(I:Fset ℝ):=I.Nonempty∧∀x∈I,x∉B
lemma Avoid.mono{B B':Set ℝ}{I:Fset ℝ}(h:Avoid B I)(h':B'⊆B):Avoid B' I:=⟨h.1,fun x hx hm=>h.2 x hx (h' hm)⟩
lemma Avoid.disj{B:Set ℝ}{D I:Fset ℝ}(h:Avoid B I)
  (hD:(D:Set ℝ)⊆B):Disjoint D I:=disjoint_left.mpr fun {x} hx hi=>h.2 x hi (hD hx)
lemma Avoid.union{B:Set ℝ} {I J:Fset ℝ} (hi:Avoid B I) (hj:Avoid B J):
  Avoid B (I∪J):=by
 refine⟨hi.1.mono subUnL,fun x hx=>?_⟩
 exact(mem_union.mp hx).elim (hi.2 x) (hj.2 x)
lemma avoidEx{B:Set ℝ}(h:B.Countable):∃I,Avoid B I:=by
 have h':∃x:ℝ,x∉B:=by
  by_contra! h'
  exact Set.not_countable_univ (h.mono fun x _=>h' x)
 obtain⟨x,hx⟩:=h'
 exact⟨{x},singleton_nonempty _,by simpa using hx⟩
lemma guard{α:Type*}(K:Fset L)(f:α->L)(g:α->Fset ℝ)
  (h:Inj f):
  ∃B:Set ℝ,B.Countable∧∀i,Anc K (f i)->(g i:Set ℝ)⊆B:=by
 refine⟨⋃ i∈(f ⁻¹' {x | Anc K x}),(g i:Set ℝ),((ancCountable K).preimage h).biUnion (fun i _=>(g i).countable_toSet),?_⟩
 exact fun i hi x hx=>Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩
structure Guarded(K:Fset L)(B:Set ℝ):Prop where
 a:∀I,Anc K (T.a I)->(I:Set ℝ)⊆B
 b:∀I,Anc K (T.b I)->(I:Set ℝ)⊆B
 c:∀I,Anc K (T.c I)->(I:Set ℝ)⊆B
 z:∀I J,Disjoint I J->Anc K (T.z I J)->((I∪J:Fset ℝ):Set ℝ)⊆B
lemma guardAll(K:Fset L):∃B:Set ℝ,B.Countable∧T.Guarded K B:=by
 have⟨A,ha,ha'⟩:=guard K T.a id T.ia
 have⟨B,hb,hb'⟩:=guard K T.b id T.ib
 have⟨C,hc,hc'⟩:=guard K T.c id T.ic
 let Q:={p:Fset ℝ×Fset ℝ // Disjoint p.1 p.2}
 let f:Q->L:=fun p=>T.z p.val.1 p.val.2
 have⟨Z,hz,hz'⟩:=guard K f (fun p=>p.val.1∪p.val.2) (by
  intro p q e
  have⟨hi,hj⟩:=T.iz p.property q.property e
  exact Subtype.ext (Prod.ext hi hj))
 refine⟨A∪B∪C∪Z,((ha.union hb).union hc).union hz,?_⟩
 exact⟨fun i h x hx=>.inl (.inl (.inl (ha' i h hx))),
  fun i h x hx=>.inl (.inl (.inr (hb' i h hx))),
  fun i h x hx=>.inl (.inr (hc' i h hx)),
  fun i j hd h x hx=>.inr (hz' ⟨(i,j),hd⟩ h hx)⟩
lemma Guarded.mono{T:HugeTable L τ}{K:Fset L}{B B':Set ℝ}
  (h:T.Guarded K B)(h':B⊆B'):T.Guarded K B':=⟨fun i hi=>(h.a i hi).trans h',fun i hi=>(h.b i hi).trans h',
  fun i hi=>(h.c i hi).trans h',fun i j hd hi=>(h.z i j hd hi).trans h'⟩
def Cap(D:Fset ℝ)(K:Fset L)(B:Set ℝ)(d:ℕ):=∀I,Avoid B I->dim (K∪T.bundle D I)<=dim K+d
def Attain(D:Fset ℝ)(d:ℕ):=∃(K:Fset L)(B:Set ℝ),Stable τ K∧T.bundle D ∅⊆K ∧
  B.Countable∧(D:Set ℝ)⊆B∧T.Cap D K B d
structure Bas(D:Fset ℝ)(K:Fset L)(B:Set ℝ)(d:ℕ):Prop where
 stable:Stable τ K
 init:T.bundle D ∅⊆K
 small:B.Countable
 reserve:(D:Set ℝ)⊆B
 cap:T.Cap D K B d
 guarded:T.Guarded K B
 minimal:∀d',T.Attain D d'->d<=d'
lemma basEx(ht:Function.Involutive τ){D:Fset ℝ}(hd:D.card=3):
  ∃K B d,T.Bas D K B d:=by
 have he:∃d,T.Attain D d:=by
  refine⟨24,T.bundle D ∅,D,T.bundleSt ht D ∅,Subset.rfl,
   D.countable_toSet,Subset.rfl,fun I _=>?_⟩
  exact(dimSubadd _ _).trans (Nat.add_le_add_left
   ((dimCard _).trans ((by
    have h:(T.sls D I).card<=12:=by
     refine(card_union_le _ _).trans (add_le_add
      ((card_union_le _ _).trans (add_le_add card_image_le card_image_le)) card_image_le |>.trans ?_)
     simp[offDiag_card,hd]
    exact(card_union_le _ _).trans ((add_le_add h (card_image_le.trans h)).trans le_rfl)))) _)
 obtain⟨K,B,hk,hl,hb,hr,hc⟩:=Nat.find_spec he
 obtain⟨B',hb',hg⟩:=T.guardAll K
 exact⟨K,B∪B',Nat.find he,hk,hl,hb.union hb',hr.trans Set.subset_union_left,
  fun I hi=>hc I (hi.mono Set.subset_union_left),
  hg.mono Set.subset_union_right,fun _=>Nat.find_min' he⟩
variable{T:HugeTable L τ}{D:Fset ℝ}{K:Fset L}{B:Set ℝ}{d:ℕ}
lemma Bas.pick(h:T.Bas D K B d) {K':Fset L} (hk:K⊆K') (hs:Stable τ K')
  (J:Fset ℝ):∃I,Avoid B I∧Disjoint J I ∧
   dim (K'∪T.bundle D I)=dim K'+d:=by
 let B':=B∪(J:Set ℝ)
 have hc:B'.Countable:=h.small.union J.countable_toSet
 have hb:B⊆B':=Set.subset_union_left
 have ht (I) (hi:Avoid B' I):dim (K'∪T.bundle D I)<=dim K'+d:=
  dimGainBd hk (h.cap I (hi.mono hb))
 by_contra! hne
 have hn (I) (hi:Avoid B' I):dim (K'∪T.bundle D I)<dim K'+d:=
  lt_of_le_of_ne (ht I hi) (hne I (hi.mono hb) (hi.disj Set.subset_union_right))
 have hl:d<=d-1:=by
  refine h.minimal _ ⟨K',B',hs,h.init.trans hk,hc,h.reserve.trans hb,fun I hi=>?_⟩
  have:=hn I hi
  omega
 let⟨I,hi⟩:=avoidEx hc
 have he:=hn I hi
 have hm:=dimMono (show K'⊆K'∪T.bundle D I from subUnL)
 omega
structure Blocks(K:Fset L)(B:Set ℝ)(D I J H:Fset ℝ)(d:ℕ):Prop where
 good:T.Bas D K B d
 first:Avoid B I
 second:Avoid B J
 third:Avoid B H
 apart:Disjoint I J
 last:Disjoint (I∪J) H
 full:dim (K∪T.bundle D I∪T.bundle D J∪T.bundle D H)=dim K+3*d
end HugeTable
end
section
def Cov(X S:Fset L):=∀x∈X,Anc S x
namespace Cov
variable{X Y S S':Fset L}
lemma ofSub(h:X⊆S):Cov X S:=fun _ hx=>ancOfMem (h hx)
lemma mono(h:Cov X S)(h':S⊆S'):Cov X S':=fun x hx=>(h x hx).mono h'
lemma union(h:Cov X S) (h':Cov Y S):Cov (X∪Y) S:=
 fun x hx=>(mem_union.mp hx).elim (h x) (h' x)
end Cov
structure Tripod(K X Y P:Fset L):Prop where
 xy:Cov P (K∪X∪Y)
 xp:Cov Y (K∪X∪P)
 yp:Cov X (K∪Y∪P)
namespace Tripod
variable{K X Y P S:Fset L}
section
variable(h:Tripod K X Y P)
include h
lemma symm:Tripod K Y X P:=by
 refine⟨?_,h.yp,h.xp⟩
 rw[union_right_comm]
 exact h.xy
end
end Tripod
structure Diagram(L:Type*)[Field L][CharZero L](τ:L ≃+* L) where
 K:Fset L
 X:Fset L
 Y:Fset L
 Z:Fset L
 P:Fset L
 V:Fset L
 W:Fset L
 Q:Fset L
 d:ℕ
 x:L
 y:L
 p:L
 u:L
 kStable:Stable τ K
 zStable:Stable τ Z
 xmem:x∈X
 ymem:y∈Y
 pmem:p∈P
 xmem':τ x∈X
 ymem':τ y∈Y
 pmem':τ p∈P
 freshX:¬Anc K x
 freshY:¬Anc K y
 freshP:¬Anc K p
 freshU:¬Anc K u
 distinct:x≠y∧x≠p∧y≠p
 hit:OnUnit τ x u∧OnUnit τ y u∧OnUnit τ p u
 xy:Tripod K X Y P
 xz:Tripod K X Z V
 yz:Tripod K Y Z W
 pz:Tripod K P Z Q
 vy:Tripod K V Y Q
 wx:Tripod K W X Q
 capX:dim (K∪X)<=dim K+d
 capY:dim (K∪Y)<=dim K+d
 capZ:dim (K∪Z)<=dim K+d
 capP:dim (K∪P)<=dim K+d
 capV:dim (K∪V)<=dim K+d
 capW:dim (K∪W)<=dim K+d
 capQ:dim (K∪Q)<=dim K+d
 full:dim (K∪X∪Y∪Z)=dim K+3*d
namespace HugeTable
variable{τ:L ≃+* L}{T:HugeTable L τ}{D I J H:Fset ℝ}
 {K:Fset L}{B:Set ℝ}{d:ℕ}
lemma Bas.tripod(h:T.Bas D K B d) (hd:D.card=3) (hi:Avoid B I)
  (hj:Avoid B J) (hij:Disjoint I J):
  Tripod K (T.bundle D I) (T.bundle D J) (T.bundle D (I∪J)):=by
 have ha:Apart D I J:=⟨hi.disj h.reserve,hj.disj h.reserve,hij⟩
 have h₀ (X Y:Fset L):T.All D (K∪X∪Y) ∅:=
  T.known (h.init.trans (subUnL.trans subUnL))
 exact⟨T.allUnion hd ha (h₀ _ _) (T.known (subUnR.trans subUnL))
   (T.known subUnR),
  T.allRight hd ha (h₀ _ _) (T.known (subUnR.trans subUnL))
   (T.known subUnR),
  T.allLeft hd ha (h₀ _ _) (T.known (subUnR.trans subUnL))
   (T.known subUnR)⟩
lemma Avoid.outside{J:Fset ℝ}(h:Avoid B I)(hj:I⊆J):¬(J:Set ℝ)⊆B:=by
 obtain⟨x,hx⟩:=h.1
 exact fun hs=>h.2 x hx (hs (hj hx))
set_option maxHeartbeats 600000 in
def Blocks.diagram(h:T.Blocks K B D I J H d) (ht:Function.Involutive τ) (hd:D.card=3)
  {a b:ℝ} (ha:a∈D) (hb:b∈D) (hab:a≠b):Diagram L τ:=by
 let i:=insert a I
 let j:=insert b J
 let p:=insert a (insert b (I∪J))
 have g:=h.good
 have ap:Apart D I J:=⟨h.first.disj g.reserve,h.second.disj g.reserve,h.apart⟩
 have hi:T.a i∈T.bundle D I:=
  memUnL _ (memUnL _ (memUnL _ (inImgOf _ ha)))
 have hj:T.b j∈T.bundle D J:=
  memUnL _ (memUnL _ (memUnR _ (inImgOf _ hb)))
 have hw:(a,b)∈D.offDiag:=mem_offDiag.mpr ⟨ha,hb,hab⟩
 have hp:T.c p∈T.bundle D (I∪J):=
  memUnL _ (memUnR _ (inImgOf _ hw))
 have hk:=h.first.union h.second
 have hxz:=h.first.union h.third
 have hyz:=h.second.union h.third
 have hl:=disjoint_union_left.mp h.last
 have hix:Disjoint (I∪H) J:=disjoint_union_left.mpr ⟨h.apart,hl.2.symm⟩
 have hjy:Disjoint (J∪H) I:=disjoint_union_left.mpr ⟨h.apart.symm,hl.1.symm⟩
 have hu:i∪j=p:=by simp only[i,j,p,insert_union,union_insert,insert_comm]
 have ho:¬(p:Set ℝ)⊆B:=
  hk.outside ((subset_insert _ _).trans (subset_insert _ _))
 have ho':¬((i∪j:Fset ℝ):Set ℝ)⊆B:=by rw[hu];exact ho
 refine⟨K,T.bundle D I,T.bundle D J,T.bundle D H,T.bundle D (I∪J),
  T.bundle D (I∪H),T.bundle D (J∪H),T.bundle D (I∪J∪H),d,
  T.a i,T.b j,T.c p,T.z i j,g.stable,T.bundleSt ht D H,hi,hj,hp,
  T.bundleSt ht _ _ _ hi,T.bundleSt ht _ _ _ hj,T.bundleSt ht _ _ _ hp,
  fun e=>h.first.outside (subset_insert _ _) (g.guarded.a i e),
  fun e=>h.second.outside (subset_insert _ _) (g.guarded.b j e),
  fun e=>ho (g.guarded.c p e),fun e=>ho' (g.guarded.z i j (ap.shift ha hb hab) e),
  ⟨(T.sep i j).1,(T.sep i p).2.1,(T.sep j p).2.2⟩,T.cell ap ha hb hab,
  g.tripod hd h.first h.second h.apart,g.tripod hd h.first h.third hl.1,
  g.tripod hd h.second h.third hl.2,g.tripod hd hk h.third h.last,?_,?_,
  g.cap _ h.first,g.cap _ h.second,g.cap _ h.third,g.cap _ hk,g.cap _ hxz,
  g.cap _ hyz,g.cap _ (hk.union h.third),h.full⟩
 ·rw[union_right_comm I J H]
  exact g.tripod hd hxz h.second hix
 ·rw[union_comm I J,union_right_comm J I H]
  exact g.tripod hd hyz h.first hjy
lemma diagramEx(T:HugeTable L τ) (ht:Function.Involutive τ):
  Nonempty (Diagram L τ):=by
 let D:Fset ℝ:={0,1,2}
 have hd:D.card=3:=by norm_num[D,Finset.card_insert_of_notMem]
 obtain⟨K,B,d,h⟩:=T.basEx ht hd
 obtain⟨I,J,H,hb⟩:∃I J H,T.Blocks K B D I J H d:=by
  obtain⟨I,hi,_,h₁⟩:=h.pick Subset.rfl h.stable ∅
  have hs:=h.stable.union (show Stable τ (T.bundle D I) from T.bundleSt ht D I)
  obtain⟨J,hj,hij,h₂⟩:=h.pick subUnL hs I
  have hs':=hs.union (show Stable τ (T.bundle D J) from T.bundleSt ht D J)
  obtain⟨H,hh,hijh,h₃⟩:=h.pick (subUnL.trans subUnL) hs' (I∪J)
  exact⟨I,J,H,h,hi,hj,hh,hij,hijh,by omega⟩
 exact⟨hb.diagram ht hd (a:=0) (b:=1) (by simp[D]) (by simp[D]) zero_ne_one⟩
end HugeTable
end
end RC
end

section
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace RC
variable{L:Type*}[Field L][CharZero L]
lemma algebraicIndependentOfDim{S:Fset L}(h:dim S=S.card):
  AlgebraicIndependent ℚ ((↑):↥(S:Set L)->L):=by
 apply AlgebraicIndependent.matroid_indep_iff.mp
 rw[Matroid.indep_iff_eRk_eq_encard_of_finite S.finite_toSet]
 have h':=congrArg (Nat.cast:ℕ->ℕ∞) h
 unfold dim at h'
 rw[ENat.natCast_toNat (rankFin S)] at h'
 simpa using h'
lemma smoothAdjoin(S:Set L):
  Algebra.FormallySmooth (Algebra.adjoin ℚ S) L:=by
 let R:=Algebra.adjoin ℚ S
 let K:=IntermediateField.adjoin ℚ S
 have:Algebra.FormallySmooth R K:=
  Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R)
 have:Algebra.FormallySmooth K L:=by
  obtain⟨B,hB⟩:=exists_isTranscendenceBasis K L
  have:=hB.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hB.1
 exact Algebra.FormallySmooth.comp R K L
open TrivSqZeroExt in
lemma liftDeriv(R:Subalgebra ℚ L)
  [Algebra.FormallySmooth R L](φ:R →ₐ[ℚ] TrivSqZeroExt L L)
  (hφ:∀a:R,(φ a).fst=(a:L)):
  ∃D:Derivation ℚ L L,∀a:R,D a=(φ a).snd:=by
 let _:Algebra R (TrivSqZeroExt L L):=φ.toRingHom.toAlgebra
 let g:TrivSqZeroExt L L →ₐ[R] L:=
  {(fstHom ℚ L L).toRingHom with commutes':=hφ}
 have hg:Function.Surjective g:=fun x=>⟨inl x,rfl⟩
 have hk:IsNilpotent (RingHom.ker g):=⟨2,kerIdeal_sq L L⟩
 let F:=Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R L) g hg hk
 have hF (x:L):(F x).fst=x:=
  Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R L) g hg hk x
 let d:L →ₗ[ℚ] L:=
  ((sndHom L L).toAddMonoidHom.comp F.toRingHom.toAddMonoidHom).toRatLinearMap
 have h1:d 1=0:=by
  change(F 1).snd=0
  rw[map_one]
  rfl
 have hm (x y:L):d (x*y)=x•d y+y•d x:=by
  change(F (x*y)).snd=x•(F y).snd+y•(F x).snd
  rw[map_mul,snd_mul,hF,hF,op_smul_eq_smul]
 refine⟨⟨d,h1,hm⟩,fun a=>?_⟩
 change(F (algebraMap R L a)).snd=(φ a).snd
 rw[F.commutes]
 rfl
lemma exDerivOfIndependent{ι:Type*}{v:ι->L}
  (hv:AlgebraicIndependent ℚ v)(f:ι->L):
  ∃D:Derivation ℚ L L,∀i,D (v i)=f i:=by
 let R:=Algebra.adjoin ℚ (Set.range v)
 have:Algebra.FormallySmooth R L:=smoothAdjoin _
 let M:ι->TrivSqZeroExt L L:=fun i=>⟨v i,f i⟩
 let H:MvPolynomial ι ℚ →ₐ[ℚ] TrivSqZeroExt L L:=MvPolynomial.aeval M
 let φ:R →ₐ[ℚ] TrivSqZeroExt L L:=H.comp hv.aevalEquiv.symm.toAlgHom
 have hX (i:ι):H (MvPolynomial.X i)=M i:=MvPolynomial.aeval_X M i
 have hH:(TrivSqZeroExt.fstHom ℚ L L).comp H=MvPolynomial.aeval v:=by
  apply MvPolynomial.algHom_ext
  intro i
  rw[AlgHom.comp_apply,hX,MvPolynomial.aeval_X]
  rfl
 have hφ (a:R):(φ a).fst=(a:L):=by
  obtain⟨p,rfl⟩:=hv.aevalEquiv.surjective a
  change(H (hv.aevalEquiv.symm (hv.aevalEquiv p))).fst=_
  rw[AlgEquiv.symm_apply_apply,hv.aevalEquiv_apply_coe]
  exact DFunLike.congr_fun hH p
 obtain⟨D,hD⟩:=liftDeriv R φ hφ
 refine⟨D,fun i=>?_⟩
 have hi:=hD (hv.aevalEquiv (MvPolynomial.X i))
 change D (hv.aevalEquiv (MvPolynomial.X i):L) =
  (H (hv.aevalEquiv.symm (hv.aevalEquiv (MvPolynomial.X i)))).snd at hi
 rw[hv.aevalEquiv_apply_coe,MvPolynomial.aeval_X,AlgEquiv.symm_apply_apply,hX] at hi
 exact hi
lemma exDerivOfDim{S:Fset L} (h:dim S=S.card) (f:L->L):
  ∃D:Derivation ℚ L L,∀x∈S,D x=f x:=by
 obtain⟨D,hD⟩:=
  exDerivOfIndependent (algebraicIndependentOfDim h) (fun x=>f x)
 exact⟨D,fun x hx=>hD ⟨x,hx⟩⟩
open Polynomial in
lemma derivAncAux(D:Derivation ℚ L L) (E:Subfield L)
  (P:L->Prop) (h0:P 0) (ha:∀a b,P a->P b->P (a+b))
  (hm:∀a b,a∈E->P b->P (a*b))
  {S:Fset L} {x:L} (hS:∀y∈S,y∈E∧P (D y))
  (hx:Anc S x) (hxe:x∈E):P (D x):=by
 let F:=IntermediateField.adjoin ℚ (S:Set L)
 have hc:∀y∈F,y∈E∧P (D y):=by
  intro y hy
  refine IntermediateField.adjoin_induction ℚ
   (motive:=fun z _=>z∈E∧P (D z)) hS ?_ ?_ ?_ ?_ hy
  ·intro r
   rw[D.map_algebraMap,eq_ratCast]
   exact⟨SubfieldClass.ratCast_mem E r,h0⟩
  ·rintro a b _ _ ⟨ae,ap⟩ ⟨be,bp⟩
   rw[map_add]
   exact⟨E.add_mem ae be,ha _ _ ap bp⟩
  ·rintro a _ ⟨ae,ap⟩
   rw[D.leibniz_inv,smEqMul]
   exact⟨E.inv_mem ae,hm _ _ (E.neg_mem (E.pow_mem (E.inv_mem ae) _)) ap⟩
  ·rintro a b _ _ ⟨ae,ap⟩ ⟨be,bp⟩
   rw[D.leibniz,smEqMul,smEqMul]
   exact⟨E.mul_mem ae be,ha _ _ (hm _ _ ae bp) (hm _ _ be ap)⟩
 have hp (p:F[X]):
   aeval x p∈E∧P (D (aeval x p)-aeval x (derivative p)*D x):=by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
   rw[map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
   exact⟨E.add_mem hf.1 hg.1,ha _ _ hf.2 hg.2⟩
  | monomial n a =>
   have h:=hc a a.property
   change algebraMap F L a∈E∧P (D (algebraMap F L a)) at h
   rw[aeval_monomial,derivative_monomial,aeval_monomial,
    map_mul (algebraMap F L),map_natCast,
    D.leibniz,D.leibniz_pow,smEqMul,smEqMul,smEqMul,nsmul_eq_mul]
   refine⟨E.mul_mem h.1 (E.pow_mem hxe _),?_⟩
   convert hm _ _ (E.pow_mem hxe n) h.2 using 1
   ring
 have hxF:IsAlgebraic F x:=
  IsAlgebraic.extendScalars (FaithfulSMul.algebraMap_injective ..) hx
 let p:=minpoly F x
 have hpx:aeval x p=0:=minpoly.aeval F x
 have hn:aeval x (derivative p)≠0:=
  (minpoly.irreducible hxF.isIntegral).separable.aeval_derivative_ne_zero hpx
 have h:=(hp p).2
 rw[hpx,map_zero,zero_sub,←neg_mul] at h
 have hg:=hm _ _ (E.inv_mem (E.neg_mem (hp (derivative p)).1)) h
 rwa[inv_mul_cancel_left₀ (neg_ne_zero.mpr hn)] at hg
lemma derivZeroOfAnc(D:Derivation ℚ L L)
  {S:Fset L}{x:L}(hS:∀y∈S,D y=0)(hx:Anc S x):D x=0:=derivAncAux D ⊤ (·=0) rfl
  (by intro a b ha hb;rw[ha,hb,add_zero])
  (by intro a b _ hb;rw[hb,mul_zero])
  (fun y hy=>⟨by simp,hS y hy⟩) hx (by simp)
lemma derivEqOfAnc(D D':Derivation ℚ L L)
  {S:Fset L} {x:L} (hS:∀y∈S,D y=D' y) (hx:Anc S x):
  D x=D' x:=by
 apply sub_eq_zero.mp
 exact derivZeroOfAnc (D-D') (fun y hy=>sub_eq_zero.mpr (hS y hy)) hx
lemma derivMemOfAnc(D:Derivation ℚ L L) (E:Subfield L)
  {S:Fset L} {x:L} (hSE:∀y∈S,y∈E) (hS:∀y∈S,D y∈E)
  (hx:Anc S x) (hxe:x∈E):D x∈E:=
 derivAncAux D E (·∈E) E.zero_mem (fun _ _=>E.add_mem)
  (fun _ _=>E.mul_mem) (fun y hy=>⟨hSE y hy,hS y hy⟩) hx hxe
end RC
end

section
open Finset
section
open scoped Classical
namespace RC
variable{L:Type*}[Field L][CharZero L]
variable{K X Y S T:Fset L}{x:L}
lemma dimEmpty:dim (∅:Fset L)=0:=Nat.eq_zero_of_le_zero (dimCard _)
lemma dimInterchange(X Y:Fset L) (hx:Cov X Y) (hy:Cov Y X):
  dim X=dim Y:=le_antisymm (dimLe hx) (dimLe hy)
structure BasisAt(K X S:Fset L):Prop where
 sub:S⊆X
 covers:Cov X (K∪S)
 size:dim (K∪S)=dim K+S.card
lemma basisAtEx(K X:Fset L):∃S,BasisAt K X S:=by induction X using Finset.induction_on with
 | empty=>exact⟨∅,Subset.rfl,Cov.ofSub (empty_subset _),by simp⟩
 | @insert x X hx ih =>
  obtain⟨S,hS⟩:=ih
  by_cases h:Anc (K∪S) x
  ·refine⟨S,hS.sub.trans (subset_insert _ _),?_,hS.size⟩
   intro y hy
   rcases mem_insert.mp hy with rfl | hy
   ·exact h
   ·exact hS.covers y hy
  ·have hnot:x∉S:=fun he=>hx (hS.sub he)
   refine⟨insert x S,insert_subset_insert x hS.sub,?_,?_⟩
   ·rw[union_insert]
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    ·exact ancOfMem (mem_insert_self _ _)
    ·exact(hS.covers y hy).mono (subset_insert _ _)
   ·rw[union_insert,dimInsert h,hS.size,card_insert_of_notMem hnot,add_assoc]
lemma BasisAt.rank(h:BasisAt K X S):dim (K∪X)=dim K+S.card:=by
 rw[←h.size]
 exact dimInterchange _ _ ((Cov.ofSub subUnL).union h.covers)
  (Cov.ofSub (union_subset_union_right h.sub))
lemma BasisAt.disjoint(h:BasisAt K X S):Disjoint K S:=by
 have he:=dimSubadd K (S \ K)
 rw[union_comm,sdiff_union_self_eq_union,union_comm,h.size] at he
 have hm:=dimCard (S \ K)
 rw[←rootSdiffEqSelfIffDisjoint]
 apply Finset.eq_of_subset_of_card_le sdiff_subset
 omega
def Free(K X Y:Fset L):=dim (K∪X∪Y)+dim K=dim (K∪X)+dim (K∪Y)
lemma Free.symm(h:Free K X Y):Free K Y X:=by
 unfold Free at *
 rwa[union_right_comm,add_comm (dim (K∪Y))]
lemma Free.basis(h:Free K X Y) (hy:BasisAt K Y T):BasisAt (K∪X) Y T:=by
 have hs:K∪T⊆K∪X∪T:=union_subset_union_left subUnL
 refine⟨hy.sub,hy.covers.mono hs,?_⟩
 have he:=dimInterchange (K∪X∪Y) (K∪X∪T)
  ((Cov.ofSub subUnL).union (hy.covers.mono hs))
  (Cov.ofSub (union_subset_union_right hy.sub))
 unfold Free at h
 have h₁:=hy.rank
 omega
lemma BasisAt.prescribe(h:BasisAt K X S) (D:Derivation ℚ L L) (v:L->L):
  ∃D':Derivation ℚ L L,(∀x∈K,D' x=D x)∧(∀x∈S,D' x=v x):=by
 have⟨B,hB⟩:=basisAtEx ∅ K
 have hc:Cov K B:=by simpa using hB.covers
 have hk:dim K=B.card:=by simpa only[empty_union,dimEmpty,zero_add] using hB.rank
 have hs:dim (B∪S)=(B∪S).card:=by
  have hh:=dimInterchange (B∪S) (K∪S)
   (Cov.ofSub (union_subset_union_left hB.sub))
   ((hc.mono subUnL).union (Cov.ofSub subUnR))
  rw[hh,h.size,hk,card_union_of_disjoint (Disjoint.mono_left hB.sub h.disjoint)]
 have⟨D',hg⟩:=exDerivOfDim hs (fun x=>if x∈S then v x else D x)
 refine⟨D',fun x hx=>derivEqOfAnc D' D ?_ (hc x hx),fun x hx=>?_⟩
 ·intro y hy
  rw[hg y (memUnL _ hy),if_neg (disjoint_left.mp h.disjoint (hB.sub hy))]
 ·rw[hg x (memUnR _ hx),if_pos hx]
lemma prescribeOne(h:¬Anc K x):
  ∃D:Derivation ℚ L L,(∀y∈K,D y=0)∧D x=1:=by
 have hs:BasisAt K {x} {x}:=by
  refine⟨Subset.rfl,Cov.ofSub subUnR,?_⟩
  rw[union_singleton,dimInsert h,card_singleton]
 obtain⟨D,h₁,h₂⟩:=hs.prescribe 0 (fun _=>1)
 exact⟨D,h₁,h₂ x (mem_singleton_self _)⟩
lemma Free.move(h:Free K X Y)(F:Derivation ℚ L L)(hk:∀x∈K,F x=0):∃D:Derivation ℚ L L,(∀x∈K∪X,D x=0)∧(∀x∈Y,D x=F x):=by
 obtain⟨S,hS⟩:=basisAtEx K Y
 obtain⟨D',h₁,h₂⟩:=(h.basis hS).prescribe 0 F
 refine⟨D',h₁,fun x hx=>derivEqOfAnc D' F ?_ (hS.covers x hx)⟩
 intro y hy
 exact(mem_union.mp hy).elim (fun h=>(h₁ y (memUnL _ h)).trans ((fun x hx=>(hk x hx).symm) y h)) (h₂ y)
lemma Free.fresh(h:Free K X Y) (hx:Anc (K∪Y) x) (hx':¬Anc K x):
  ¬Anc (K∪X) x:=by
 intro ha
 have⟨F,hF,hxF⟩:=prescribeOne hx'
 have⟨D,hD,he⟩:=h.move F hF
 have he':D x=F x:=by
  apply derivEqOfAnc D F _ hx
  intro y hy
  exact(mem_union.mp hy).elim
   (fun h=>(hD y (memUnL _ h)).trans (hF y h).symm) (he y)
 exact zero_ne_one ((derivZeroOfAnc D hD ha).symm.trans (he'.trans hxF))
lemma freeOfGain(h:dim (K∪X)+dim (K∪Y)<=dim (K∪X∪Y)+dim K):Free K X Y:=le_antisymm (dimGain subUnL Y) h
structure Joint(K X Y Z:Fset L)(d:ℕ):Prop where
 left:dim (K∪X)<=dim K+d
 middle:dim (K∪Y)<=dim K+d
 right:dim (K∪Z)<=dim K+d
 joint:dim (K∪X∪Y∪Z)=dim K+3*d
namespace Joint
variable{Z P:Fset L}{d:ℕ}
section
variable(h:Joint K X Y Z d)
include h
lemma swap:Joint K Y X Z d:=by
 refine⟨h.middle,h.left,h.right,?_⟩
 rw[union_right_comm K Y X,h.joint]
lemma rev:Joint K X Z Y d:=by
 refine⟨h.left,h.right,h.middle,?_⟩
 rw[union_right_comm,h.joint]
lemma change(r:Tripod K X Y P)
  (hp:dim (K∪P)<=dim K+d):Joint K X P Z d:=by
 refine⟨h.left,hp,h.right,?_⟩
 rw[←h.joint]
 apply dimInterchange
 ·exact(((Cov.ofSub subUnL).union r.xy).mono subUnL).union
   (Cov.ofSub subUnR)
 ·exact(((Cov.ofSub subUnL).union r.xp).mono subUnL).union
   (Cov.ofSub subUnR)
lemma outer:Free K (X∪Y) Z:=by
 apply freeOfGain
 rw[←union_assoc,h.joint]
 have h₁:=dimGainBd subUnL h.middle (K':=K∪X)
 have:=h.left
 have:=h.right
 omega
lemma pair:Free K X Y:=by
 have he:=dimGainBd (subUnL.trans subUnL) h.right
  (K':=K∪X∪Y)
 rw[h.joint] at he
 apply freeOfGain
 have:=h.left
 have:=h.middle
 omega
lemma inner:Free (K∪X) Y Z:=by
 apply freeOfGain
 rw[h.joint]
 have h₁:=dimGainBd subUnL h.middle (K':=K∪X)
 have h₂:=dimGainBd subUnL h.right (K':=K∪X)
 have:=h.left
 omega
end
end Joint
namespace Diagram
variable{τ:L ≃+* L}(F:Diagram L τ)
lemma xyz:Joint F.K F.X F.Y F.Z F.d:=⟨F.capX,F.capY,F.capZ,F.full⟩
lemma xpz:Joint F.K F.X F.P F.Z F.d:=F.xyz.change F.xy F.capP
lemma ypz:Joint F.K F.Y F.P F.Z F.d:=F.xyz.swap.change F.xy.symm F.capP
lemma xvy:Joint F.K F.X F.V F.Y F.d:=F.xyz.rev.change F.xz F.capV
lemma ywx:Joint F.K F.Y F.W F.X F.d:=F.xyz.swap.rev.change F.yz F.capW
lemma zvy:Joint F.K F.Z F.V F.Y F.d:=F.xyz.rev.swap.change F.xz.symm F.capV
lemma zwx:Joint F.K F.Z F.W F.X F.d:=F.xyz.swap.rev.swap.change F.yz.symm F.capW
lemma pqx:Joint F.K F.P F.Q F.X F.d:=F.xpz.swap.rev.change F.pz F.capQ
lemma xFresh:¬Anc (F.K∪F.Z) F.x:=F.xyz.rev.swap.pair.fresh
 (ancOfMem (memUnR _ F.xmem)) F.freshX
lemma yFresh:¬Anc (F.K∪F.Z) F.y:=F.xyz.swap.rev.swap.pair.fresh
 (ancOfMem (memUnR _ F.ymem)) F.freshY
lemma pFresh:¬Anc (F.K∪F.Z) F.p:=F.xpz.swap.rev.swap.pair.fresh
 (ancOfMem (memUnR _ F.pmem)) F.freshP
end Diagram
end RC
end
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace RC
variable{L:Type*}[Field L][CharZero L]
def fieldOf(S:Fset L):Subfield L:=(algebraicClosure (IntermediateField.adjoin ℚ (S:Set L)) L).toSubfield
variable{S T:Fset L}{x:L}
lemma memFldOf:x∈fieldOf S↔Anc S x:=by
 change x∈algebraicClosure (IntermediateField.adjoin ℚ (S:Set L)) L↔_
 rw[mem_algebraicClosure_iff]
 refine⟨fun h=>?_,fun h=>IsAlgebraic.extendScalars (FaithfulSMul.algebraMap_injective ..) h⟩
 let R:=Algebra.adjoin ℚ (S:Set L)
 let F:=IntermediateField.adjoin ℚ (S:Set L)
 have:Algebra.IsAlgebraic R F:=by infer_instance
 exact h.restrictScalars R
lemma inFldOf(h:x∈S):x∈fieldOf S:=memFldOf.mpr (ancOfMem h)
lemma Cov.fldLe(h:Cov S T):fieldOf S<=fieldOf T:=fun _ hx=>memFldOf.mpr ((memFldOf.mp hx).transfer h)
lemma fldOfMono(h:S⊆T):fieldOf S<=fieldOf T:=(Cov.ofSub h).fldLe
lemma Anc.algOver(h:Anc S x)(E:Subfield L)(he:∀y∈S,y∈E):
  IsAlgebraic E x:=by
 exact IsAlgebraic.ringHom_of_comp_eq ((Algebra.adjoin ℚ (S:Set L)).val.toRingHom.codRestrict E (by
  rintro⟨y,hh⟩
  change y∈E
  induction hh using Algebra.adjoin_induction with
  | mem a h=>exact he a h
  | algebraMap r=>exact SubfieldClass.ratCast_mem E r
  | add _ _ _ _ ha hb=>exact E.add_mem ha hb
  | mul _ _ _ _ ha hb=>exact E.mul_mem ha hb)) (RingHom.id L) h
  (fun a b e=>Subtype.ext (congrArg (fun z:E=>(z:L)) e)) rfl
lemma Anc.ofAlg(E:Subfield L)(he:E<=fieldOf S)(hx:IsAlgebraic E x):
  Anc S x:=by
 let f:=Subfield.inclusion he
 have hh:IsAlgebraic (fieldOf S) x:=
  IsAlgebraic.ringHom_of_comp_eq f (RingHom.id L) hx f.injective rfl
 change IsAlgebraic (algebraicClosure (IntermediateField.adjoin ℚ (S:Set L)) L) x at hh
 exact memFldOf.mp (mem_algebraicClosure_iff.mpr (hh.restrictScalars
  (IntermediateField.adjoin ℚ (S:Set L))))
lemma ClosedIff(S:Fset L)(x:L):IsAlgebraic (fieldOf S) x↔Anc S x:=⟨Anc.ofAlg _ le_rfl,fun h=>h.algOver _ (fun _=>inFldOf)⟩
end RC
end

section
open scoped Classical
namespace RC
variable{L:Type*}[Field L][IsAlgClosed L][Uncountable L]
open Cardinal in
lemma extendCountable{R S:Subring L} [Countable R] [Countable S] (e:R ≃+* S):
  ∃f:L ≃+* L,∀x:R,f (x:L)=(e x:L):=by
 obtain⟨U,hu⟩:=exists_isTranscendenceBasis R L
 obtain⟨V,hv⟩:=exists_isTranscendenceBasis S L
 have he:=IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
  _ hu mk_le_aleph0 aleph0_lt_mk
 have he':=IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
  _ hv mk_le_aleph0 aleph0_lt_mk
 obtain⟨i⟩:=Cardinal.eq.mp (he.symm.trans he')
 let B:=Algebra.adjoin R (Set.range ((↑):U->L))
 let C:=Algebra.adjoin S (Set.range ((↑):V->L))
 let g:B ≃+* C:=hu.1.aevalEquiv.symm.toRingEquiv.trans
  ((MvPolynomial.mapEquiv U e).trans
   ((MvPolynomial.renameEquiv S i).toRingEquiv.trans hv.1.aevalEquiv.toRingEquiv))
 let:IsAlgClosure B L:=IsAlgClosed.isAlgClosure_of_transcendence_basis _ hu
 let:IsAlgClosure C L:=IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
 have hg (x:R):g (algebraMap R B x)=algebraMap S C (e x):=by
  change hv.1.aevalEquiv ((MvPolynomial.renameEquiv S i)
   ((MvPolynomial.mapEquiv U e) (hu.1.aevalEquiv.symm (algebraMap R B x))))=_
  rw[AlgEquiv.commutes,MvPolynomial.mapEquiv_apply,MvPolynomial.algebraMap_eq,
   MvPolynomial.map_C,←MvPolynomial.algebraMap_eq,AlgEquiv.commutes,AlgEquiv.commutes]
  rfl
 refine⟨IsAlgClosure.equivOfEquiv L L g,fun x=>?_⟩
 have hh:=IsAlgClosure.equivOfEquiv_algebraMap L L g (algebraMap R B x)
 rw[hg] at hh
 exact hh
open Polynomial in
lemma moveOfMinpoly(E:Subfield L)[Countable E]{x y:L}
  (h:minpoly E x=minpoly E y):
  ∃f:L ≃+* L,(∀a∈E,f a=a)∧f x=y:=by
 let p:E[X] →+* L:=(aeval x).toRingHom
 let q:E[X] →+* L:=(aeval y).toRingHom
 have he:RingHom.ker p=RingHom.ker q:=by
  ext z
  change aeval x z=0↔aeval y z=0
  rw[←minpoly.dvd_iff,←minpoly.dvd_iff,h]
 let e:p.range ≃+* q.range:=p.quotientKerEquivRange.symm.trans
  ((Ideal.quotEquivOfEq he).trans q.quotientKerEquivRange)
 have:Countable E[X]:=Countable.of_equiv _ (Polynomial.basisMonomials E).repr.toEquiv.symm
 have hc:Countable p.range:=Set.countable_range p
 have hc':Countable q.range:=Set.countable_range q
 obtain⟨f,hf⟩:=extendCountable e
 have hp (z:E[X]):f (aeval x z)=aeval y z:=by
  have hh:=hf (p.quotientKerEquivRange (Ideal.Quotient.mk _ z))
  unfold e at hh
  rw[RingEquiv.trans_apply,RingEquiv.symm_apply_apply] at hh
  exact hh
 refine⟨f,fun a ha=>?_,?_⟩
 ·have:=hp (C ⟨a,ha⟩)
  rw[aeval_C,aeval_C] at this
  exact this
 ·simpa only[aeval_X] using hp X
lemma moveOfTrans(E:Subfield L)[Countable E]{x y:L}
  (hx:Transcendental E x)(hy:Transcendental E y):∃f:L ≃+* L,(∀a∈E,f a=a)∧f x=y:=moveOfMinpoly E ((minpoly.eq_zero (fun h=>hx h.isAlgebraic)).trans (minpoly.eq_zero (fun h=>hy h.isAlgebraic)).symm)
instance fldOfCountable[CharZero L](S:Fset L):Countable (fieldOf S):=by
 change Set.Countable (fieldOf S:Set L)
 exact(ancCountable S).mono (fun _ hx=>memFldOf.mp hx)
omit [IsAlgClosed L][Uncountable L] in
open IntermediateField in
lemma countableAdjoinSet(E:Subfield L)[Countable E]{S:Set L}(hs:S.Countable):
  Countable (adjoin E S).toSubfield:=by
 have:Countable S:=hs
 have:Countable (MvPolynomial S E):=
  Countable.of_equiv _ (MvPolynomial.basisMonomials S E).repr.toEquiv.symm
 let v:S->L:=Subtype.val
 change Set.Countable ((adjoin E S):Set L)
 refine(Set.countable_range (fun p:MvPolynomial S E×MvPolynomial S E =>
  MvPolynomial.aeval v p.1/MvPolynomial.aeval v p.2)).mono ?_
 intro y hy
 obtain⟨p,q,h⟩:=(mem_adjoin_iff E y).mp hy
 exact⟨(p,q),h.symm⟩
open IntermediateField in
instance countableAdjoinOne(E:Subfield L)[Countable E](x:L):Countable (E⟮x⟯:IntermediateField E L).toSubfield:=countableAdjoinSet E (Set.countable_singleton x)
open IntermediateField in
instance countableAdjoinTwo(E:Subfield L)[Countable E](x y:L):Countable (E⟮x,y⟯:IntermediateField E L).toSubfield:=countableAdjoinSet E ((Set.countable_singleton y).insert x)
end RC
end

section
open Finset
open scoped Classical
namespace RC
variable{L:Type*}[Field L][CharZero L]
section
def Kills(D:Derivation ℚ L L)(S:Fset L):=∀x∈S,D x=0
def EqualOn(D D':Derivation ℚ L L)(S:Fset L):=∀x∈S,D x=D' x
variable{K X Y Z V S T:Fset L}{D D':Derivation ℚ L L}
lemma Kills.of_cover(h:Kills D S)(hc:Cov T S):Kills D T:=fun x hx=>derivZeroOfAnc D h (hc x hx)
lemma Kills.sub(h:Kills D S)(h':T⊆S):Kills D T:=fun x hx=>h x (h' hx)
lemma Kills.union(h:Kills D S) (h':Kills D T):Kills D (S∪T):=
 fun x hx=>(mem_union.mp hx).elim (h x) (h' x)
lemma Kills.same(h:Kills D S)(h':Kills D' S):EqualOn D D' S:=fun x hx=>(h x hx).trans (h' x hx).symm
lemma EqualOn.of_cover(h:EqualOn D D' S)(hc:Cov T S):EqualOn D D' T:=fun x hx=>derivEqOfAnc D D' h (hc x hx)
lemma EqualOn.union(h:EqualOn D D' S) (h':EqualOn D D' T):EqualOn D D' (S∪T):=
 fun x hx=>(mem_union.mp hx).elim (h x) (h' x)
lemma dsum(f:L->Derivation ℚ L L)(T:Fset L)(x:L):(∑ i∈T,f i) x=∑ i∈T,f i x:=by induction T using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih=>rw[sum_insert hi,sum_insert hi,Derivation.add_apply,ih]
lemma someVel(rel:Tripod K X Z V) (free:Free K X V)
  (basis:BasisAt K Z T) (D A:L->Derivation ℚ L L)
  (kill:∀i,Kills (D i) (K∪X))
  (delta:∀i,∀z∈T,D i z=if i=z then 1 else 0)
  (zero:∀i,Kills (A i) (K∪Z))
  (matchV:∀i,EqualOn (A i) (D i) V)
  {x:L} (hx:x∈X) (hn:¬Anc (K∪Z) x):
  ∃i∈T,A i x≠0:=by
 by_contra! h
 have⟨G,hG,hxG⟩:=prescribeOne hn
 have⟨H,hH,hGH⟩:=free.move G (fun y hy=>hG y (memUnL _ hy))
 let D':=∑ i∈T,H i•D i
 let A':=∑ i∈T,H i•A i
 have he (y):D' y=∑ i∈T,H i*D i y:=by
  simp only[D',dsum,Derivation.smul_apply,smEqMul]
 have ha (y):A' y=∑ i∈T,H i*A i y:=by
  simp only[A',dsum,Derivation.smul_apply,smEqMul]
 have h₀:EqualOn D' H (K∪X):=by
  intro y hy
  rw[he,hH y hy]
  exact sum_eq_zero fun i _=>by rw[kill i y hy,mul_zero]
 have h₁:EqualOn D' H Z:=by
  apply EqualOn.of_cover _ basis.covers
  intro y hy
  rcases mem_union.mp hy with hy | hy
  ·exact h₀ y (memUnL _ hy)
  rw[he]
  simp[delta _ y hy,hy]
 have h₂:EqualOn A' G (K∪Z):=by
  intro y hy
  rw[ha,hG y hy]
  exact sum_eq_zero fun i _=>by rw[zero i y hy,mul_zero]
 have hh:=((h₂.union (by
  intro y hy
  rw[←hGH y hy,←((h₀.union h₁).of_cover rel.xy) y hy,ha,he]
  exact sumExt rfl fun i _=>by rw[matchV i y hy])).of_cover rel.yp) x hx
 rw[ha,hxG] at hh
 exact zero_ne_one ((sum_eq_zero (s:=T) (f:=fun i=>H i*A i x)
  fun i hi=>by rw[h i hi,mul_zero]).symm.trans hh)
namespace Diagram
variable{τ:L ≃+* L}(F:Diagram L τ)
structure Drive where
 d0:Derivation ℚ L L
 d1:Derivation ℚ L L
 d2:Derivation ℚ L L
 k0:Kills d0 (F.K∪(F.X∪F.Y))
 k1:Kills d1 (F.K∪F.Z∪F.Y)
 k2:Kills d2 (F.K∪F.Z∪F.X)
 agr1:EqualOn d1 d0 F.V
 agr2:EqualOn d2 d0 F.W
 base:∀z∈F.Z,d0 z∈fieldOf (F.K∪F.Z)
lemma directions(hT:BasisAt F.K F.Z T) (i:L):
  ∃G:F.Drive,∀z∈T,G.d0 z=if i=z then 1 else 0:=by
 let⟨D,hD,hv⟩:=(F.xyz.outer.basis hT).prescribe 0 (fun z=>if i=z then 1 else 0)
 have hz:Kills D (F.K∪(F.X∪F.Y)):=hD
 have hk:Kills D F.K:=hz.sub subUnL
 let⟨A,hA,hV⟩:=F.zvy.rev.outer.move D hk
 let⟨B,hB,hW⟩:=F.zwx.rev.outer.move D hk
 rw[←union_assoc] at hA hB
 refine⟨⟨D,A,B,hz,hA,hB,hV,hW,?_⟩,hv⟩
 intro z hz'
 let E:=fieldOf (F.K∪F.Z)
 refine derivMemOfAnc D E (fun _ hx=>inFldOf ((union_subset_union_right hT.sub) hx)) ?_
  (hT.covers z hz') (inFldOf (memUnR _ hz'))
 intro x hx
 rcases mem_union.mp hx with hx | hx
 ·rw[hk x hx]
  exact E.zero_mem
 ·rw[hv x hx]
  split
  ·exact E.one_mem
  ·exact E.zero_mem
namespace Drive
variable{F}(G:F.Drive)
lemma kK:Kills G.d0 F.K:=G.k0.sub subUnL
lemma kX:Kills G.d0 F.X:=G.k0.sub (subUnL.trans subUnR)
lemma kY:Kills G.d0 F.Y:=G.k0.sub (subUnR.trans subUnR)
lemma kP:Kills G.d0 F.P:=((G.kK.union G.kX).union G.kY).of_cover F.xy.xy
lemma z1:Kills G.d1 (F.K∪F.Z):=G.k1.sub subUnL
lemma z2:Kills G.d2 (F.K∪F.Z):=G.k2.sub subUnL
lemma q1:EqualOn G.d1 G.d0 F.Q:=by
 exact((((G.z1.sub subUnL).same G.kK).union G.agr1).union ((G.k1.sub subUnR).same G.kY)).of_cover F.vy.xy
lemma q2:EqualOn G.d2 G.d0 F.Q:=by
 exact((((G.z2.sub subUnL).same G.kK).union G.agr2).union ((G.k2.sub subUnR).same G.kX)).of_cover F.wx.xy
lemma p12:EqualOn G.d1 G.d2 F.P:=((G.z1.same G.z2).union ((fun x hx=>(G.q1 x hx).trans (G.q2 x hx).symm))).of_cover F.pz.yp
def plus(H:F.Drive) (n:ℕ):F.Drive where
 d0:=G.d0+(n:L)•H.d0
 d1:=G.d1+(n:L)•H.d1
 d2:=G.d2+(n:L)•H.d2
 k0 x h:=by simp[Derivation.add_apply,Derivation.smul_apply,G.k0 x h,H.k0 x h]
 k1 x h:=by simp[Derivation.add_apply,Derivation.smul_apply,G.k1 x h,H.k1 x h]
 k2 x h:=by simp[Derivation.add_apply,Derivation.smul_apply,G.k2 x h,H.k2 x h]
 agr1 x h:=by simp only[Derivation.add_apply,Derivation.smul_apply,G.agr1 x h,H.agr1 x h]
 agr2 x h:=by simp only[Derivation.add_apply,Derivation.smul_apply,G.agr2 x h,H.agr2 x h]
 base x h:=by
  rw[Derivation.add_apply,Derivation.smul_apply,smEqMul]
  exact Subfield.add_mem _ (G.base x h) (Subfield.mul_mem _ (natCast_mem _ _) (H.base x h))
end Drive
lemma zerosFin(a b:L) (h:a≠0∨b≠0):
  {n:ℕ | a+(n:L)*b=0}.Finite:=by
 apply Set.Subsingleton.finite
 intro m hm n hn
 change a+(m:L)*b=0 at hm
 change a+(n:L)*b=0 at hn
 by_cases hb:b=0
 ·simp[hb] at hm
  exact(h.elim (fun ha=>ha hm) (fun h=>h hb)).elim
 exact Nat.cast_inj.mp (mul_right_cancel₀ hb (add_left_cancel (hm.trans hn.symm)))
lemma exDrive:
  ∃G:F.Drive,G.d1 F.x≠0∧G.d2 F.y≠0∧G.d1 F.p≠0:=by
 let⟨T,ht⟩:=basisAtEx F.K F.Z
 choose G hG using F.directions ht
 let⟨i,_,hi⟩:=someVel F.xz F.xvy.pair ht (fun i=>(G i).d0)
  (fun i=>(G i).d1) (fun i=>(G i).kK.union (G i).kX) hG
  (fun i=>(G i).z1) (fun i=>(G i).agr1) F.xmem F.xFresh
 let⟨j,_,hj⟩:=someVel F.yz F.ywx.pair ht (fun i=>(G i).d0)
  (fun i=>(G i).d2) (fun i=>(G i).kK.union (G i).kY) hG
  (fun i=>(G i).z2) (fun i=>(G i).agr2) F.ymem F.yFresh
 let⟨k,_,hk⟩:=someVel F.pz F.pqx.pair ht (fun i=>(G i).d0)
  (fun i=>(G i).d1) (fun i=>(G i).kK.union (G i).kP) hG
  (fun i=>(G i).z1) (fun i=>(G i).q1) F.pmem F.pFresh
 let⟨m,hm⟩:=((zerosFin _ ((G j).d1 F.x) (Or.inl hi)).union
  (zerosFin ((G i).d2 F.y) _ (Or.inr hj))).exists_notMem
 let H:=(G i).plus (G j) m
 let⟨n,hn⟩:=(((zerosFin _ ((G k).d1 F.x) (Or.inl (fun h=>hm (.inl h)))).union
  (zerosFin _ ((G k).d2 F.y) (Or.inl (fun h=>hm (.inr h))))).union
  (zerosFin (H.d1 F.p) _ (Or.inr hk))).exists_notMem
 exact⟨H.plus (G k) n,fun h=>hn (.inl (.inl h)),fun h=>hn (.inl (.inr h)),
  fun h=>hn (.inr h)⟩
end Diagram
end
section
def Preserves(D:Derivation ℚ L L)(A:Subfield L):=∀x∈A,D x∈A
lemma Preserves.neg{D:Derivation ℚ L L}{A:Subfield L}(h:Preserves D A):Preserves (-D) A:=fun x hx=>A.neg_mem (h x hx)
lemma Kills.field{D:Derivation ℚ L L}{S:Fset L}(h:Kills D S):∀x∈fieldOf S,D x=0:=fun _ hx=>derivZeroOfAnc D h (memFldOf.mp hx)
lemma Preserves.sub{D D':Derivation ℚ L L} {A:Subfield L} (h:Preserves D A)
  (h':Preserves D' A):Preserves (D-D') A:=
 fun x hx=>A.sub_mem (h x hx) (h' x hx)
lemma Kills.preserves{D:Derivation ℚ L L}{S:Fset L}(h:Kills D S):
  Preserves D (fieldOf S):=by
 intro x hx
 rw[h.field x hx]
 exact(fieldOf S).zero_mem
lemma preservesFldOf{D:Derivation ℚ L L} {V S:Fset L} (hv:Cov S V)
  (h:∀x∈V,x∈fieldOf S∧D x∈fieldOf S):Preserves D (fieldOf S):=by
 intro x hx
 exact derivMemOfAnc D _ (fun y hy=>(h y hy).1) (fun y hy=>(h y hy).2)
  ((memFldOf.mp hx).transfer hv) hx
lemma preservesSide{K X Z V:Fset L}{D A:Derivation ℚ L L}
  (ht:Tripod K X Z V)(hk:Kills D K)(hx:Kills D X)
  (hz:∀z∈Z,D z∈fieldOf (K∪Z))(ha:Kills A (K∪Z))(he:EqualOn A D V):
  Preserves A (fieldOf (K∪Z∪X)):=by
 let E:=fieldOf (K∪Z∪X)
 have hc:fieldOf (K∪Z)<=E:=fldOfMono subUnL
 have hd:Preserves D E:=by
  refine preservesFldOf (Cov.ofSub Subset.rfl) ?_
  intro x h
  refine⟨inFldOf h,?_⟩
  rcases mem_union.mp h with h | h
  ·rcases mem_union.mp h with h | h
   ·rw[hk x h];exact E.zero_mem
   ·exact hc (hz x h)
  ·rw[hx x h];exact E.zero_mem
 refine preservesFldOf ((Cov.ofSub subUnL).union ht.yp) ?_
 intro x h
 rcases mem_union.mp h with h | h
 ·rw[ha x h]
  exact⟨hc (inFldOf h),E.zero_mem⟩
 ·have hh:x∈E:=memFldOf.mpr (ht.symm.xy x h)
  rw[he x h]
  exact⟨hh,hd x hh⟩
structure Ct(S:Fset L)(τ:L ≃+* L)(u:L) where
 vars:Fset L
 x:L
 spd:L
 xmem:x∈vars
 wmem:τ x∈vars
 fresh:¬Anc S x
 hit:OnUnit τ x u
 mvng:spd≠0
variable{S:Fset L}{τ:L ≃+* L}{u:L}
def Ct.fld(A:Ct S τ u):=fieldOf (S∪A.vars)
lemma Ct.xIn(A:Ct S τ u):A.x∈A.fld:=inFldOf (memUnR _ A.xmem)
lemma Ct.wIn(A:Ct S τ u):τ A.x∈A.fld:=inFldOf (memUnR _ A.wmem)
lemma Ct.constants(A:Ct S τ u):fieldOf S<=A.fld:=fldOfMono subUnL
structure Link(A B C:Ct S τ u):Prop where
 free:Free S A.vars B.vars
 cover:Cov C.vars (S∪A.vars∪B.vars)
 ne:A.x≠B.x
 vary:∃D:Derivation ℚ L L,Preserves D A.fld∧Preserves D B.fld ∧
  (∀x∈C.fld,D x=0)∧D A.x=A.spd∧D B.x=-B.spd
structure Trio(A B C:Ct S τ u):Prop where
 stable:Stable τ S
 fresh:¬Anc S u
 ab:Link A B C
 ac:Link A C B
 bc:Link B C A
variable{A B C:Ct S τ u}
lemma Link.reverse(h:Link A B C):Link B A C:=by
 refine⟨h.free.symm,?_,h.ne.symm,?_⟩
 ·rw[union_right_comm];exact h.cover
 ·obtain⟨D,h₁,h₂,h₃,h₄,h₅⟩:=h.vary
  exact⟨-D,h₂.neg,h₁.neg,fun x hx=>by rw[Derivation.neg_apply,h₃ x hx,neg_zero],
   by rw[Derivation.neg_apply,h₅,neg_neg],by rw[Derivation.neg_apply,h₄]⟩
lemma Trio.swap(h:Trio A B C):Trio B A C:=⟨h.stable,h.fresh,h.ab.reverse,h.bc,h.ac⟩
lemma Trio.flip(h:Trio A B C):Trio A C B:=⟨h.stable,h.fresh,h.ac,h.ab,h.bc.reverse⟩
lemma Link.algebraic(h:Link A B C):∀x∈C.fld,
  IsAlgebraic (A.fld ⊔ B.fld:Subfield L) x:=by
 intro x hx
 apply((memFldOf.mp hx).transfer ((Cov.ofSub (subUnL.trans subUnL)).union h.cover)).algOver
 intro y hy
 rcases mem_union.mp hy with hy | hy
 ·exact(show A.fld<=A.fld ⊔ B.fld from le_sup_left) (inFldOf hy)
 ·exact(show B.fld<=A.fld ⊔ B.fld from le_sup_right) (inFldOf (memUnR _ hy))
lemma Trio.center(h:Trio A B C):u∈(A.fld ⊔ B.fld:Subfield L) ⊔ C.fld:=by
 let E:=(A.fld ⊔ B.fld:Subfield L) ⊔ C.fld
 have hA:A.fld<=E:=le_sup_left.trans le_sup_left
 have hB:B.fld<=E:=le_sup_right.trans le_sup_left
 have hC:C.fld<=E:=le_sup_right
 have eq {x y:L} (hne:x≠y) (hx:OnUnit τ x u) (hy:OnUnit τ y u):
   (y-x)/(τ x-τ y)=(x-u)*(y-u):=by
  exact(div_eq_iff (sub_ne_zero.mpr (τ.injective.ne hne))).mpr (onUnitProd hx hy).symm
 have h₁:=E.div_mem (E.sub_mem (hB B.xIn) (hA A.xIn)) (E.sub_mem (hA A.wIn) (hB B.wIn))
 have h₂:=E.div_mem (E.sub_mem (hC C.xIn) (hA A.xIn)) (E.sub_mem (hA A.wIn) (hC C.wIn))
 rw[eq h.ab.ne A.hit B.hit] at h₁
 rw[eq h.ac.ne A.hit C.hit] at h₂
 have hx:=E.div_mem (E.sub_mem h₁ h₂) (E.sub_mem (hB B.xIn) (hC C.xIn))
 rw[←mul_sub,subSubR,mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.bc.ne)] at hx
 simpa using E.sub_mem (hA A.xIn) hx
lemma Cov.enlarge{K X Y Z V:Fset L}(h:Cov V (K∪X∪Y)):Cov V (K∪Z∪X∪Y):=h.mono (union_subset_union_left (union_subset_union_left subUnL))
set_option maxHeartbeats 600000 in
lemma Diagram.contacts(F:Diagram L τ):
  ∃S u,∃A B C:Ct S τ u,Trio A B C:=by
 obtain⟨G,hx,hy,hp⟩:=F.exDrive
 let S:=F.K∪F.Z
 let a:Ct S τ F.u:=
  ⟨F.X,F.x,G.d1 F.x,F.xmem,F.xmem',F.xFresh,F.hit.1,hx⟩
 let b:Ct S τ F.u:=
  ⟨F.Y,F.y,G.d2 F.y,F.ymem,F.ymem',F.yFresh,F.hit.2.1,hy⟩
 let c:Ct S τ F.u:=
  ⟨F.P,F.p,-G.d1 F.p,F.pmem,F.pmem',F.pFresh,F.hit.2.2,neg_ne_zero.mpr hp⟩
 have ha:Preserves G.d1 a.fld:=preservesSide F.xz G.kK G.kX G.base G.z1 G.agr1
 have hb:Preserves G.d2 b.fld:=preservesSide F.yz G.kK G.kY G.base G.z2 G.agr2
 have hc:Preserves G.d1 c.fld:=preservesSide F.pz G.kK G.kP G.base G.z1 G.q1
 have hc':Preserves G.d2 c.fld:=preservesSide F.pz G.kK G.kP G.base G.z2 G.q2
 refine⟨S,F.u,a,b,c,F.kStable.union F.zStable,(by
  apply F.xyz.outer.symm.fresh _ F.freshU
  have hx:F.X⊆F.K∪(F.X∪F.Y):=subUnL.trans subUnR
  have hy:F.Y⊆F.K∪(F.X∪F.Y):=subUnR.trans subUnR
  exact onUnitAnc F.distinct.1 (ancOfMem (hx F.xmem)) (ancOfMem (hy F.ymem))
   (ancOfMem (hx F.xmem')) (ancOfMem (hy F.ymem')) F.hit.1 F.hit.2.1),
  ⟨F.xyz.rev.swap.inner,F.xy.xy.enlarge,F.distinct.1,?_⟩,
  ⟨F.xpz.rev.swap.inner,F.xy.xp.enlarge,F.distinct.2.1,?_⟩,
  ⟨F.ypz.rev.swap.inner,F.xy.yp.enlarge,F.distinct.2.2,?_⟩⟩
 ·have hh:Kills (G.d1-G.d2) (S∪F.P):=by
   intro x h
   exact sub_eq_zero.mpr (((G.z1.same G.z2).union G.p12) x h)
  refine⟨G.d1-G.d2,ha.sub G.k2.preserves,G.k1.preserves.sub hb,hh.field,?_,?_⟩
  ·change G.d1 F.x-G.d2 F.x=G.d1 F.x
   rw[G.k2 _ (memUnR _ F.xmem),sub_zero]
  ·change G.d1 F.y-G.d2 F.y=-G.d2 F.y
   rw[G.k1 _ (memUnR _ F.ymem),zero_sub]
 ·exact⟨G.d1,ha,hc,G.k1.field,rfl,(neg_neg _).symm⟩
 ·exact⟨G.d2,hb,hc',G.k2.field,rfl,(G.p12 F.p F.pmem).symm.trans (neg_neg _).symm⟩
end
section
def Fixes(S:Fset L)(f:L ≃+* L):=∀a∈fieldOf S,f a=a
variable{S T X Y:Fset L}{f g:L ≃+* L}{x:L}
lemma Fixes.on(h:Fixes S f):∀a∈S,f a=a:=fun _ hx=>h _ (inFldOf hx)
lemma Fixes.sub(h:Fixes T f)(h':S⊆T):Fixes S f:=fun _ hx=>h _ (fldOfMono h' hx)
lemma Fixes.trans(h:Fixes S f)(k:Fixes S g):Fixes S (f.trans g):=fun a ha=>(congrArg g (h a ha)).trans (k a ha)
lemma Fixes.symm(h:Fixes S f):Fixes S f.symm:=fun a ha=>f.symm_apply_eq.mpr (h a ha).symm
lemma Fixes.image(h:Fixes S f):S.image f=S:=(image_congr h.on).trans image_id
lemma Anc.map(h:Anc S x) (f:L ≃+* L):Anc (S.image f) (f x):=by
 let E:=fieldOf (S.image f)
 rw[←ClosedIff]
 exact IsAlgebraic.ringHom_of_comp_eq ((f.toRingHom.comp (Algebra.adjoin ℚ (S:Set L)).val.toRingHom).codRestrict E (by
  rintro⟨y,hh⟩
  change f y∈E
  induction hh using Algebra.adjoin_induction with
  | mem a ha=>exact inFldOf (inImgOf f (show a∈S from ha))
  | algebraMap r=>rw[eq_ratCast,map_ratCast];exact SubfieldClass.ratCast_mem E r
  | add _ _ _ _ ha hb=>rw[map_add];exact E.add_mem ha hb
  | mul _ _ _ _ ha hb=>rw[map_mul];exact E.mul_mem ha hb)) f h
  (fun a b e=>Subtype.ext (f.injective (congrArg (fun z:E=>(z:L)) e))) rfl
lemma ancMapIff(f:L ≃+* L):
  Anc (S.image f) (f x)↔Anc S x:=by
 refine⟨fun h=>?_,fun h=>h.map f⟩
 simpa[image_image,Function.comp_def] using h.map f.symm
lemma dimMapLe(f:L ≃+* L) (T:Fset L):dim (T.image f)<=dim T:=by
 obtain⟨B,hB⟩:=basisAtEx ∅ T
 have hc:Cov T B:=by simpa using hB.covers
 have hr:dim T=B.card:=by simpa only[empty_union,dimEmpty,zero_add] using hB.rank
 rw[hr]
 refine le_trans (b:=dim (B.image f)) (dimLe ?_) ((dimCard _).trans card_image_le)
 intro x hx
 obtain⟨a,ha,rfl⟩:=inImg.mp hx
 exact(hc a ha).map f
lemma Fixes.rank(h:Fixes S f)(X:Fset L):
  dim (S∪X.image f)=dim (S∪X):=by
 have hh:dim ((S∪X).image f)=dim (S∪X):=by
  refine le_antisymm (dimMapLe _ _) ?_
  simpa[image_image,Function.comp_def] using dimMapLe f.symm ((S∪X).image f)
 rwa[image_union,h.image] at hh
lemma Fixes.anc(h:Fixes S f) (X:Fset L) (x:L):
  Anc (S∪X.image f) (f x)↔Anc (S∪X) x:=by
 have hh:=ancMapIff (S:=S∪X) (x:=x) f
 rwa[image_union,h.image] at hh
lemma dimInsertOfAnc(h:Anc S x):dim (insert x S)=dim S:=by
 apply dimInterchange _ _ _ (Cov.ofSub (subset_insert _ _))
 intro y hy
 rcases mem_insert.mp hy with rfl | hy
 ·exact h
 ·exact ancOfMem hy
lemma Free.restrict(h:Free S T X)(hY:Y⊆T):Free S Y X:=by
 apply freeOfGain
 have:=dimGain (union_subset_union_right hY:S∪Y⊆S∪T) X
 unfold Free at h
 omega
lemma freshElement[Uncountable L](S:Fset L):∃x,¬Anc S x:=by
 by_contra! h
 exact Set.not_countable_univ ((ancCountable S).mono fun x _=>h x)
variable[IsAlgClosed L][Uncountable L]
lemma independentImg(S T X:Fset L):∃f:L ≃+* L,Fixes S f∧Free S T (X.image f):=by
 induction X using Finset.induction_on with
 | empty=>exact⟨RingEquiv.refl _,fun _ _=>rfl,by simp[Free]⟩
 | @insert x X hx ih =>
  have⟨f,hf,h⟩:=ih
  by_cases ha:Anc (S∪X.image f) (f x)
  ·refine⟨f,hf,?_⟩
   unfold Free
   rw[image_insert,union_insert,union_insert,dimInsertOfAnc ha,dimInsertOfAnc (ha.mono (show S∪X.image f⊆S∪T∪X.image f from
    union_subset_union_left subUnL))]
   exact h
  have⟨y,hy⟩:=freshElement (S∪T∪X.image f)
  have hy':¬Anc (S∪X.image f) y:=
   fun h'=>hy (h'.mono (union_subset_union_left subUnL))
  have⟨g,hg,hxy⟩:=moveOfTrans (fieldOf (S∪X.image f))
   (fun he=>ha ((ClosedIff _ _).mp he)) (fun he=>hy' ((ClosedIff _ _).mp he))
  have hg':Fixes (S∪X.image f) g:=hg
  refine⟨f.trans g,hf.trans (hg'.sub subUnL),?_⟩
  have he:X.image (f.trans g)=X.image f:=by
   apply image_congr
   exact fun a ha=>hg'.on _ (memUnR _ (inImgOf f ha))
  unfold Free at *
  rw[image_insert,RingEquiv.trans_apply,hxy,he,union_insert,union_insert,dimInsert hy,
   dimInsert hy']
  omega
end
end RC
end

section
open scoped Classical
namespace RC
variable{L:Type*}[Field L]
section
variable[CharZero L]
lemma exNonzeroSolutionOfMemSpan
  (D:Derivation ℚ L L) (E:Subfield L)
  (hE:∀x∈E,D x∈E) {s:Set L} (hD:∀x∈s,D x=0)
  {r a b:L} (hr:r∈Submodule.span E s) (hr0:r≠0)
  (ha:a∈E) (hb:b∈E) (h:a*D r-b*r=0):
  ∃c∈E,c≠0∧a*D c-b*c=0:=by
 have⟨B,hB,hspan,hli⟩:=exists_linearIndependent E s
 rw[←hspan] at hr
 have⟨f,hf⟩:=(Finsupp.mem_span_iff_linearCombination E B r).mp hr
 have hsum:∑ i∈f.support,(f i:L)*(i:L)=r:=hf
 let g:B->E:=fun i =>
  ⟨a*D (f i)-b*(f i:L),E.sub_mem
   (E.mul_mem ha (hE _ (f i).property)) (E.mul_mem hb (f i).property)⟩
 have hfn:f≠0:=by
  intro he
  rw[he,map_zero] at hf
  exact hr0 hf.symm
 have⟨i,hi⟩:=Finsupp.support_nonempty_iff.mpr hfn
 have hgi:=linearIndependent_iff'.mp hli f.support g (by
  calc
   _=a*D (∑ i∈f.support,(f i:L)*(i:L)) -
     b*(∑ i∈f.support,(f i:L)*(i:L)):=by
    rw[map_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply sumExt rfl
    intro i _
    change(a*D (f i)-b*(f i:L))*(i:L)=_
    rw[D.leibniz,hD _ (hB i.property),smEqMul,smEqMul]
    ring
   _=0:=by rw[hsum];exact h) i hi
 refine⟨(f i:L),(f i).property,?_,congrArg (fun x:E=>(x:L)) hgi⟩
 exact fun hc=>Finsupp.mem_support_iff.mp hi (Subtype.ext hc)
lemma exSqFac(D:Derivation ℚ L L) (E F:Subfield L)
  (hE:∀x∈E,D x∈E) (hF:∀x∈F,D x=0)
  (halg:∀x∈F,IsAlgebraic E x) {h r:L} (hh:h∈E) (hh0:h≠0)
  (hr:r∈E ⊔ F) (hrh:r^2=h):
  ∃c∈E,c≠0∧D (h/c^2)=0:=by
 have hr0:r≠0:=by
  intro he
  exact hh0 (by rw[←hrh,he];simp)
 have heq:(h+h)*D r-D h*r=0:=by
  rw[←hrh,pow_two,D.leibniz,smEqMul]
  ring
 obtain⟨c,hc,hc0,hce⟩:=exNonzeroSolutionOfMemSpan D E hE hF
  ((by
   let A:=IntermediateField.adjoin E (F:Set L)
   have hc:E ⊔ F<=A.toSubfield:=sup_le
    (fun x hx=>A.algebraMap_mem ⟨x,hx⟩) (IntermediateField.subset_adjoin E _)
   have ha:r∈A.toSubalgebra.toSubmodule:=hc hr
   have he:Submonoid.closure (F:Set L)=F.toSubring.toSubmonoid:=
    Submonoid.closure_eq _
   unfold A at ha
   rw[IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg,
    Algebra.adjoin_eq_span,he] at ha
   exact ha)) hr0 (E.add_mem hh hh) (hE h hh) heq
 refine⟨c,hc,hc0,?_⟩
 rw[D.leibniz_div,smEqMul,smEqMul,smEqMul,pow_two c,D.leibniz,
  smEqMul]
 apply mul_eq_zero_of_right
 linear_combination -c*hce
end
section
def pairRing(A B:Subfield L):Subring L:=Subring.closure ((A:Set L)∪(B:Set L))
lemma pairRingLeft{A B:Subfield L}{x:L}(h:x∈A):x∈pairRing A B:=Subring.subset_closure (Or.inl h:x∈(A:Set L)∪(B:Set L))
lemma pairRingRight{A B:Subfield L}{x:L}(h:x∈B):x∈pairRing A B:=Subring.subset_closure (Or.inr h:x∈(A:Set L)∪(B:Set L))
lemma pairRingLe(A B:Subfield L):pairRing A B<=(A ⊔ B:Subfield L).toSubring:=Subring.closure_le.mpr <| Set.union_subset
  (show A<=(A ⊔ B:Subfield L) from le_sup_left)
  (show B<=(A ⊔ B:Subfield L) from le_sup_right)
lemma memSupPairIff{A B:Subfield L} {x:L}:
  x∈A ⊔ B↔∃a∈pairRing A B,∃b∈pairRing A B,a/b=x:=by
 constructor
 ·intro hx
  apply Subfield.mem_closure_iff.mp
  exact(show A ⊔ B<=Subfield.closure ((A:Set L)∪(B:Set L)) from
   sup_le (fun _ h=>Subfield.subset_closure (Or.inl h))
    (fun _ h=>Subfield.subset_closure (Or.inr h))) hx
 ·rintro⟨a,ha,b,hb,rfl⟩
  exact(A ⊔ B:Subfield L).div_mem (pairRingLe A B ha) (pairRingLe A B hb)
variable[CharZero L]
lemma derivPairRing(D:Derivation ℚ L L) {A B:Subfield L}
  (hA:∀x∈A,D x∈A) (hB:∀x∈B,D x∈B):
  ∀x∈pairRing A B,D x∈pairRing A B:=by
 intro x hx
 let R:=pairRing A B
 refine Subring.closure_induction (p:=fun y _=>D y∈R) ?_ ?_ ?_ ?_ ?_ ?_ hx
 ·rintro y (ha | hb)
  ·exact pairRingLeft (hA y ha)
  ·exact pairRingRight (hB y hb)
 ·rw[map_zero]
  exact R.zero_mem
 ·rw[D.map_one_eq_zero]
  exact R.zero_mem
 ·intro a b _ _ ha hb
  rw[map_add]
  exact R.add_mem ha hb
 ·intro a _ ha
  rw[map_neg]
  exact R.neg_mem ha
 ·intro a b ha hb hda hdb
  rw[D.leibniz,smEqMul,smEqMul]
  exact R.add_mem (R.mul_mem ha hdb) (R.mul_mem hb hda)
lemma derivPairSup(D:Derivation ℚ L L) {A B:Subfield L}
  (hR:∀x∈pairRing A B,D x∈pairRing A B):
  ∀x∈A ⊔ B,D x∈A ⊔ B:=by
 intro x hx
 obtain⟨a,ha,b,hb,rfl⟩:=memSupPairIff.mp hx
 let E:=A ⊔ B
 have he:∀y∈pairRing A B,y∈E:=fun _ h=>pairRingLe A B h
 rw[D.leibniz_div,smEqMul,smEqMul,smEqMul]
 exact E.mul_mem (E.pow_mem (E.inv_mem (he b hb)) _)
  (E.sub_mem (E.mul_mem (he b hb) (he _ (hR a ha))) (E.mul_mem (he a ha) (he _ (hR b hb))))
structure Specializes(D:Derivation ℚ L L)(R:Subring L)(σ:L->L):Prop where
 one:σ 1=1
 add:∀x∈R,∀y∈R,σ (x+y)=σ x+σ y
 mul:∀x∈R,∀y∈R,σ (x*y)=σ x*σ y
 stable:∀x∈R,D x∈R
structure JetEval(D:Derivation ℚ L L)(R:Subring L)(σ:L->L):Prop
  extends Specializes D R σ where
 detects:∀x∈R,x≠0->∃n:ℕ,σ (D^[n] x)≠0
def VanishesBefore(D:Derivation ℚ L L)(σ:L->L)(x:L)(n:ℕ):Prop:=∀j<n,σ (D^[j] x)=0
def JetOrder(D:Derivation ℚ L L)(σ:L->L)(x:L)(n:ℕ):Prop:=VanishesBefore D σ x n∧σ (D^[n] x)≠0
variable{D:Derivation ℚ L L}{R:Subring L}{σ:L->L}
 {x y:L}{m n:ℕ}
lemma VanishesBefore.step(h:VanishesBefore D σ x m):
  VanishesBefore D σ (D x) (m-1):=by
 intro j hj
 rw[←Function.iterate_succ_apply]
 exact h _ (by omega)
lemma vanishZero:VanishesBefore D σ x 0:=by
 intro j hj
 omega
namespace Specializes
section
variable(e:Specializes D R σ)
include e
lemma zero:σ 0=0:=by
 simpa using (e.add 0 R.zero_mem 0 R.zero_mem).symm
lemma sub(hx:x∈R)(hy:y∈R):σ (x-y)=σ x-σ y:=by rw[eq_sub_iff_add_eq,←e.add _ (R.sub_mem hx hy) _ hy,sub_add_cancel]
lemma four:σ 4=4:=by
 have h (n:ℕ):σ (n:L)=n:=by
  induction n with
  | zero=>simpa using e.zero
  | succ n ih=>rw[Nat.cast_succ,e.add _ (natCast_mem R n) _ R.one_mem,ih,e.one]
 simpa using h 4
lemma iterateMem(hx:x∈R)(n:ℕ):D^[n] x∈R:=by induction n with
 | zero=>exact hx
 | succ n ih=>rw[Function.iterate_succ_apply'];exact e.stable _ ih
lemma prodStep (hx:x∈R) (hy:y∈R) (k:ℕ):
  σ (D^[k+1] (x*y))=σ (D^[k] (x*D y))+σ (D^[k] (D x*y)):=by
 have hadd (a b:L) j:D^[j] (a+b)=D^[j] a+D^[j] b:=by
  induction j with
  | zero=>rfl
  | succ j ih=>simp
 rw[Function.iterate_succ_apply,D.leibniz,smEqMul,smEqMul,
  mul_comm y (D x),hadd]
 exact e.add _ (e.iterateMem (R.mul_mem hx (e.stable _ hy)) _)
  _ (e.iterateMem (R.mul_mem (e.stable _ hx) hy) _)
lemma beforeMul (hx:x ∈ R) (hy:y ∈ R)
  (hm:VanishesBefore D σ x m) (hn:VanishesBefore D σ y n):
  VanishesBefore D σ (x*y) (m+n):=by
 intro k hk
 induction k generalizing x y m n with
 | zero =>
  rw[Function.iterate_zero_apply,e.mul _ hx _ hy]
  by_cases h:0 < m
  ·exact mul_eq_zero_of_left (hm 0 h) _
  ·exact mul_eq_zero_of_right _ (hn 0 (by omega))
 | succ k ih =>
  rw[e.prodStep hx hy,ih hx (e.stable _ hy) hm hn.step (by omega),
   ih (e.stable _ hx) hy hm.step hn (by omega),add_zero]
lemma leadingMul (hx:x∈R) (hy:y∈R)
  (hm:VanishesBefore D σ x m) (hn:VanishesBefore D σ y n)
  (k:ℕ) (hk:k=m+n):
  σ (D^[k] (x*y))=(k.choose m:L)*σ (D^[m] x)*σ (D^[n] y):=by
 induction k generalizing x y m n with
 | zero =>
  obtain⟨rfl,rfl⟩:m=0∧n=0:=by omega
  simpa using e.mul _ hx _ hy
 | succ k ih =>
  rw[e.prodStep hx hy]
  cases m <;> cases n
  ·omega
  ·rename_i n
   have hn':VanishesBefore D σ (D y) n:=hn.step
   rw[ih hx (e.stable _ hy) hm hn' (by omega),
    e.beforeMul (e.stable _ hx) hy vanishZero hn k (by omega),
    Function.iterate_succ_apply,Nat.choose_zero_right,Nat.choose_zero_right,add_zero]
  ·rename_i m
   have hm':VanishesBefore D σ (D x) m:=hm.step
   rw[e.beforeMul hx (e.stable _ hy) hm vanishZero k (by omega),
    ih (e.stable _ hx) hy hm' hn (by omega),Function.iterate_succ_apply,zero_add]
   obtain rfl:k=m:=by omega
   rw[Nat.choose_self,Nat.choose_self]
  ·rename_i m n
   have hm':VanishesBefore D σ (D x) m:=hm.step
   have hn':VanishesBefore D σ (D y) n:=hn.step
   rw[ih hx (e.stable _ hy) hm hn' (by omega),
    ih (e.stable _ hx) hy hm' hn (by omega),Nat.choose_succ_succ,Nat.cast_add]
   simp
   ring
lemma order_mul (hx:x∈R) (hy:y∈R)
  (hm:JetOrder D σ x m) (hn:JetOrder D σ y n):
  JetOrder D σ (x*y) (m+n):=by
 refine⟨e.beforeMul hx hy hm.1 hn.1,?_⟩
 rw[e.leadingMul hx hy hm.1 hn.1 _ rfl]
 exact mul_ne_zero (mul_ne_zero
  (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m n)).ne') hm.2) hn.2
lemma orderSq (hx:x∈R) (hm:JetOrder D σ x m):
  JetOrder D σ (x^2) (m+m):=by
 rw[pow_two]
 exact e.order_mul hx hx hm hm
end
end Specializes
namespace JetEval
lemma orderEx(e:JetEval D R σ)(hx:x∈R)(hne:x≠0):
  ∃m,JetOrder D σ x m:=by
 have h:=e.detects x hx hne
 exact⟨Nat.find h,(fun _ hj=>not_not.mp (Nat.find_min h hj)),Nat.find_spec h⟩
lemma orderEqOfConstFac(e:JetEval D R σ)(hx:x∈R)(hy:y∈R)
  (hm:JetOrder D σ x m)(hn:JetOrder D σ y n)
  {c:L}(hc:D c=0)(h:x=c*y):m=n:=by
 have hk k:D^[k] x=c*D^[k] y:=by
  induction k with
  | zero=>exact h
  | succ k ih =>
   rw[Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
    D.leibniz,hc,smul_zero,add_zero,smEqMul]
 have hcross:σ (D^[m] x)*σ (D^[n] y)=σ (D^[n] x)*σ (D^[m] y):=by
  rw[←e.mul _ (e.iterateMem hx _) _ (e.iterateMem hy _),
   ←e.mul _ (e.iterateMem hx _) _ (e.iterateMem hy _),hk,hk,mul_right_comm]
 obtain⟨hx',hy'⟩:=mul_ne_zero_iff.mp (hcross ▸ mul_ne_zero hm.2 hn.2)
 exact le_antisymm (le_of_not_gt fun hlt=>hx' (hm.1 _ hlt))
  (le_of_not_gt fun hlt=>hy' (hn.1 _ hlt))
end JetEval
variable{A B:Subfield L}
lemma JetEval.derivZeroOfSqFac
  (e:JetEval D (pairRing A B) σ) {q c:L}
  (hq:q∈pairRing A B) (hz:σ q=0)
  (hc:c∈A ⊔ B) (hc0:c≠0) (hd:D ((q-4)/q/c^2)=0):
  σ (D q)=0:=by
 by_contra hn
 have hq0:q≠0:=by
  intro he
  exact hn (by rw[he,map_zero,e.zero])
 obtain⟨a,ha,b,hb,rfl⟩:=memSupPairIff.mp hc
 obtain⟨ha0,hb0⟩:=div_ne_zero_iff.mp hc0
 obtain⟨m,hm⟩:=e.orderEx ha ha0
 obtain⟨n,hν⟩:=e.orderEx hb hb0
 let R:=pairRing A B
 have h4:=ofNat_mem R 4
 have hor:JetOrder D σ q 1:=by
  refine⟨?_,hn⟩
  intro j hj
  obtain rfl:j=0:=by omega
  exact hz
 have hsub:JetOrder D σ (q-4) 0:=by
  refine⟨vanishZero,?_⟩
  rw[Function.iterate_zero_apply,e.sub hq h4,hz,e.four]
  norm_num
 have ht:=e.orderEqOfConstFac
  (R.mul_mem (R.sub_mem hq h4) (R.pow_mem hb 2)) (R.mul_mem hq (R.pow_mem ha 2))
  (e.order_mul (R.sub_mem hq h4) (R.pow_mem hb 2) hsub (e.orderSq hb hν))
  (e.order_mul hq (R.pow_mem ha 2) hor (e.orderSq ha hm)) hd (by
   field_simp)
 omega
lemma JetEval.opposition(e:JetEval D (pairRing A B) σ)
  (F:Subfield L) (hF:∀t∈F,D t=0) (halg:∀t∈F,IsAlgebraic (A ⊔ B:Subfield L) t)
  {x x' y y' u v:L} (hx:x∈A) (hx':x'∈A) (hy:y∈B) (hy':y'∈B)
  (hu:u∈(A ⊔ B:Subfield L) ⊔ F)
  (hxy:x≠y) (hxU:(x-u)*(x'-v)=1) (hyU:(y-u)*(y'-v)=1)
  (hz:σ x=σ y) (hw:σ x'≠σ y'):
  σ (D (x-y))=0:=by
 let R:=pairRing A B
 let E:=A ⊔ B
 let q:=(x-y)*(x'-y')
 let r:=((x-u)+(y-u))/(x-y)
 have he:E<=E ⊔ F:=le_sup_left
 have ha:A<=E:=le_sup_left
 have hb:B<=E:=le_sup_right
 have hr:r∈E ⊔ F:=by
  have hu':x∈E ⊔ F:=he (ha hx)
  have hv':y∈E ⊔ F:=he (hb hy)
  exact(E ⊔ F:Subfield L).div_mem
   (add_mem (sub_mem hu' hu) (sub_mem hv' hu)) (sub_mem hu' hv')
 have hxy':x'≠y':=fun h=>hw (congrArg σ h)
 have hq0:q≠0:=mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxy')
 have hz0:σ (x-y)=0:=by
  rw[e.sub (pairRingLeft hx) (pairRingRight hy),hz,sub_self]
 have hw0:σ (x'-y')≠0:=by
  rw[e.sub (pairRingLeft hx') (pairRingRight hy')]
  exact sub_ne_zero.mpr hw
 have hp:x-y∈R:=R.sub_mem (pairRingLeft hx) (pairRingRight hy)
 have hp':x'-y'∈R:=R.sub_mem (pairRingLeft hx') (pairRingRight hy')
 have hqR:q∈R:=R.mul_mem hp hp'
 have hzq:σ q=0:=by
  rw[e.mul _ hp _ hp',hz0,zero_mul]
 have hq4:q-4≠0:=by
  intro h
  apply absurd hzq
  rw[sub_eq_zero.mp h,e.four]
  norm_num
 have hqE:q∈E:=pairRingLe A B hqR
 obtain⟨c,hc,hc0,hd⟩:=exSqFac D E F
  (derivPairSup D e.stable) hF halg
  (E.div_mem (E.sub_mem hqE (ofNat_mem E 4)) hqE) (div_ne_zero hq4 hq0)
  hr ((by
   have hp:(x-u)*(y-u)*(x'-y')=y-x:=by
    linear_combination (y-u)*hxU-(x-u)*hyU
   rw[div_pow]
   apply(div_eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hxy))
    (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxy'))).mpr
   linear_combination 4*(x-y)*hp))
 have h:=e.derivZeroOfSqFac hqR hzq hc hc0 hd
 unfold q at h
 rw[D.leibniz,smEqMul,smEqMul,
  e.add _ (R.mul_mem hp (e.stable _ hp')) _ (R.mul_mem hp' (e.stable _ hp)),
  e.mul _ hp _ (e.stable _ hp'),e.mul _ hp' _ (e.stable _ hp),
  hz0,zero_mul,zero_add] at h
 exact(mul_eq_zero.mp h).resolve_left hw0
end
end RC
end

section
open Finset
open scoped Classical
namespace RC
section
variable{L:Type*}[Field L][CharZero L]
variable{S X Y:Fset L}
lemma Free.separate(h:Free S X Y) {z:L}
  (hz:z∈fieldOf (S∪X)) (hz':z ∉ fieldOf S):
  ∃D:Derivation ℚ L L,D z=1 ∧
   (∀a∈fieldOf (S∪X),D a∈fieldOf (S∪X)) ∧
   (∀b∈fieldOf (S∪Y),D b=0):=by
 let⟨F,hF,hzF⟩:=prescribeOne (show ¬Anc S z from mt memFldOf.mpr hz')
 let⟨T,hT⟩:=basisAtEx (insert z S) X
 let⟨G,hG,hGT⟩:=hT.prescribe F (fun _=>0)
 have hGS (a:L) (ha:a∈S):G a=0:=
  (hG a (mem_insert_of_mem ha)).trans (hF a ha)
 have hGz:=(hG z (mem_insert_self _ _)).trans hzF
 let⟨D,hD,hDX⟩:=h.symm.move G hGS
 have he (a:L) (ha:a∈fieldOf (S∪X)):D a=G a:=by
  apply derivEqOfAnc D G _ (memFldOf.mp ha)
  intro x hx
  exact(mem_union.mp hx).elim
   (fun h=>(hD x (memUnL _ h)).trans (hGS x h).symm) (hDX x)
 refine⟨D,(he z hz).trans hGz,?_,fun b hb=>derivZeroOfAnc D hD (memFldOf.mp hb)⟩
 intro a ha
 rw[he a ha]
 apply derivMemOfAnc G _ _ _ ((memFldOf.mp ha).transfer ((Cov.ofSub ((subset_insert _ _).trans subUnL)).union hT.covers)) ha
 ·intro x hx
  rcases mem_union.mp hx with hx | hx
  ·rcases mem_insert.mp hx with rfl | hx
   ·exact hz
   ·exact inFldOf (memUnL _ hx)
  ·exact inFldOf (memUnR _ (hT.sub hx))
 ·intro x hx
  rcases mem_union.mp hx with hx | hx
  ·rcases mem_insert.mp hx with rfl | hx
   ·rw[hGz]
    exact one_mem _
   ·rw[hGS x hx]
    exact zero_mem _
  ·rw[hGT x hx]
   exact zero_mem _
variable(φ ψ:L ≃+* L)
lemma Free.evalRel(h:Free S X Y)
  (hfix:∀a∈fieldOf S,φ a=ψ a)
  {ι:Type*} (s:Fset ι)
  (a:ι->fieldOf (S∪X)) (b:ι->fieldOf (S∪Y))
  (hr:∑ i∈s,(a i:L)*(b i:L)=0):
  ∑ i∈s,φ (a i)*ψ (b i)=0:=by
 induction s using Finset.strongInductionOn generalizing a with
 | _ s ih =>
  have shorter (c:ι->fieldOf (S∪X)) (j:ι) (hj:j∈s)
    (hj0:(c j:L)=0) (hc:∑ i∈s,(c i:L)*(b i:L)=0):
    ∑ i∈s,φ (c i)*ψ (b i)=0:=by
   rw[←sum_erase_add _ _ hj,hj0,zero_mul,add_zero] at hc
   rw[←sum_erase_add _ _ hj,hj0,map_zero,zero_mul,add_zero]
   exact ih _ (erase_ssubset hj) c hc
  by_cases hz:∀j∈s,(a j:L)=0
  ·exact sum_eq_zero fun j hj=>by rw[hz j hj,map_zero,zero_mul]
  push Not at hz
  have⟨j,hj,hj0⟩:=hz
  let c:ι->fieldOf (S∪X):=fun i=>a i/a j
  have hcj:(c j:L)=1:=div_self hj0
  have hc:∑ i∈s,(c i:L)*(b i:L)=0:=by
   simp only[c,Subfield.coe_div,div_mul_eq_mul_div,←sum_div,hr,zero_div]
  suffices he:∑ i∈s,φ (c i)*ψ (b i)=0 by
   simp only[c,Subfield.coe_div,map_div₀,div_mul_eq_mul_div,←sum_div] at he
   exact(div_eq_zero_iff.mp he).resolve_right ((map_ne_zero_iff φ φ.injective).mpr hj0)
  by_cases hconst:∀i∈s,(c i:L)∈fieldOf S
  ·calc
    _=∑ i∈s,ψ ((c i:L)*(b i:L)):=by
     exact sumExt rfl fun i hi=>by rw[map_mul,hfix _ (hconst i hi)]
    _=0:=by rw[←map_sum,hc,map_zero]
  push Not at hconst
  have⟨k,hk,hkn⟩:=hconst
  have⟨D,hk1,hD,hDb⟩:=h.separate (c k).property hkn
  let d:ι->fieldOf (S∪X):=fun i=>⟨D (c i),hD _ (c i).property⟩
  have hd:∑ i∈s,(d i:L)*(b i:L)=0:=by
   have hh:=congrArg D hc
   rw[map_sum,map_zero] at hh
   refine Eq.trans (sumExt rfl fun i _=>?_) hh
   rw[D.leibniz,hDb _ (b i).property,smul_zero,zero_add,smEqMul,mul_comm]
  have hd':=shorter d j hj (by change D (c j)=0;rw[hcj,D.map_one_eq_zero]) hd
  have hdiff:=shorter (fun i=>c i-c k*d i) k hk (by
   change(c k:L)-c k*D (c k)=0
   rw[hk1,mul_one,sub_self]) (by
   simp only[Subfield.coe_sub,Subfield.coe_mul,sub_mul,mul_assoc,
    sum_sub_distrib,←mul_sum,hc,hd,mul_zero,sub_zero])
  simpa only[Subfield.coe_sub,Subfield.coe_mul,map_sub,map_mul,sub_mul,mul_assoc,
   sum_sub_distrib,←mul_sum,hd',mul_zero,sub_zero] using hdiff
def Realizes(A B:Subfield L)(x y:L):Prop:=∃(ι:Type)(s:Fset ι)(a:ι->A)(b:ι->B),
  ∑ i∈s,(a i:L)*(b i:L)=x∧∑ i∈s,φ (a i)*ψ (b i)=y
namespace Realizes
variable{φ ψ:L ≃+* L}{A B:Subfield L}{x x' y y':L}
section
omit [CharZero L]
lemma of_left(ha:x∈A):Realizes φ ψ A B x (φ x):=by refine⟨Unit,{()},fun _=>⟨x,ha⟩,fun _=>1,?_,?_⟩ <;> simp
lemma of_right(hb:x∈B):Realizes φ ψ A B x (ψ x):=by refine⟨Unit,{()},fun _=>1,fun _=>⟨x,hb⟩,?_,?_⟩ <;> simp
section
variable(h:Realizes φ ψ A B x y)
include h
lemma add (h':Realizes φ ψ A B x' y'):
  Realizes φ ψ A B (x+x') (y+y'):=by
 obtain⟨ι,s,a,b,rfl,rfl⟩:=h
 obtain⟨κ,t,c,d,rfl,rfl⟩:=h'
 refine⟨ι ⊕ κ,s.disjSum t,Sum.elim a c,Sum.elim b d,?_,?_⟩ <;> rw[sum_disjSum] <;> rfl
lemma neg:Realizes φ ψ A B (-x) (-y):=by
 obtain⟨ι,s,a,b,rfl,rfl⟩:=h
 exact⟨ι,s,fun i=>-a i,b,by simp,by simp⟩
lemma mul (h':Realizes φ ψ A B x' y'):
  Realizes φ ψ A B (x*x') (y*y'):=by
 obtain⟨ι,s,a,b,rfl,rfl⟩:=h
 obtain⟨κ,t,c,d,rfl,rfl⟩:=h'
 refine⟨ι × κ,s ×ˢ t,fun p=>a p.1*c p.2,fun p=>b p.1*d p.2,?_,?_⟩ <;>
  rw[sum_mul] <;> simp[sum_product,Subfield.coe_mul,map_mul,mul_sum] <;>
  exact sumExt rfl fun i _=>sumExt rfl fun j _=>by ring
end
lemma exOfMem(φ ψ:L ≃+* L)(hx:x∈pairRing A B):
  ∃y,Realizes φ ψ A B x y:=by
 refine Subring.closure_induction (p:=fun z _=>∃y,Realizes φ ψ A B z y)
  ?_ ?_ ?_ ?_ ?_ ?_ hx
 ·rintro a (ha | ha)
  ·exact⟨_,of_left ha⟩
  ·exact⟨_,of_right ha⟩
 ·exact⟨_,of_left A.zero_mem⟩
 ·exact⟨_,of_left A.one_mem⟩
 ·rintro _ _ _ _ ⟨u,hu⟩ ⟨v,hv⟩
  exact⟨_,hu.add hv⟩
 ·rintro _ _ ⟨u,hu⟩
  exact⟨_,hu.neg⟩
 ·rintro _ _ _ _ ⟨u,hu⟩ ⟨v,hv⟩
  exact⟨_,hu.mul hv⟩
end
end Realizes
lemma Free.pairEval(h:Free S X Y)
  (hφ:∀a∈fieldOf S,φ a=a) (hψ:∀a∈fieldOf S,ψ a=a):
  ∃σ:L->L,σ 1=1 ∧
   (∀x∈pairRing (fieldOf (S∪X)) (fieldOf (S∪Y)),
    ∀y∈pairRing (fieldOf (S∪X)) (fieldOf (S∪Y)),σ (x+y)=σ x+σ y) ∧
   (∀x∈pairRing (fieldOf (S∪X)) (fieldOf (S∪Y)),
    ∀y∈pairRing (fieldOf (S∪X)) (fieldOf (S∪Y)),σ (x*y)=σ x*σ y) ∧
   (∀x∈fieldOf (S∪X),σ x=φ x)∧(∀x∈fieldOf (S∪Y),σ x=ψ x):=by
 let A:=fieldOf (S∪X)
 let B:=fieldOf (S∪Y)
 let R:=pairRing A B
 have hfix (a:L) (ha:a∈fieldOf S):φ a=ψ a:=(hφ a ha).trans (hψ a ha).symm
 choose! σ hσ using fun (x:L) (hx:x∈R)=>Realizes.exOfMem φ ψ hx
 have he {x y:L} (hx:x∈R) (hy:Realizes φ ψ A B x y):σ x=y:=by
   obtain⟨ι,s,a,b,hr,he⟩:=(hσ x hx).add hy.neg
   rw[add_neg_cancel] at hr
   apply sub_eq_zero.mp
   rw[sub_eq_add_neg,←he]
   exact h.evalRel φ ψ hfix s a b hr
 refine⟨σ,?_,?_,?_,?_,?_⟩
 ·exact(he R.one_mem (Realizes.of_left A.one_mem)).trans (map_one φ)
 ·exact fun x hx y hy=>he (R.add_mem hx hy) ((hσ x hx).add (hσ y hy))
 ·exact fun x hx y hy=>he (R.mul_mem hx hy) ((hσ x hx).mul (hσ y hy))
 ·exact fun _ hx=>he (pairRingLeft hx) (Realizes.of_left hx)
 ·exact fun _ hx=>he (pairRingRight hx) (Realizes.of_right hx)
end
section
open Polynomial in
lemma splitPower{A:Type*}[CommRing A](p:A[X])(hp:p≠0):
  ∃(m:ℕ)(b:A[X])(a:A),a≠0∧p=X^m*(X*b+C a):=by
 obtain⟨q,hq,hn⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
 rw[map_zero,sub_zero] at hq hn
 exact⟨_,q.divX,q.coeff 0,mt X_dvd_iff.mpr hn,by rw[X_mul_divX_add];exact hq⟩
variable{L:Type*}[Field L][CharZero L]
lemma memberEval{A:Subalgebra ℚ L} {R:Subring L} (h:∀a∈A,a∈R)
  {x:L} (hx:x∈R) (p:Polynomial A):Polynomial.aeval x p∈R:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add];exact R.add_mem hp hq
 | monomial n a =>
  rw[Polynomial.aeval_monomial]
  exact R.mul_mem (h a a.property) (R.pow_mem hx n)
open Polynomial in
lemma multipleOfAnc{S:Fset L}{R:Subring L}
  (hs:∀a∈Algebra.adjoin ℚ (S:Set L),a∈R)
  {x:L}(hx:x∈R)(hx0:x≠0)(ha:Anc S x):
  ∃a∈Algebra.adjoin ℚ (S:Set L),a≠0∧∃b∈R,a=x*b:=by
 obtain⟨p,hp,he⟩:=ha
 obtain⟨m,b,a,ha,rfl⟩:=splitPower p hp
 rw[map_mul,map_pow,aeval_X,map_add,map_mul,aeval_X,aeval_C] at he
 have he':=(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx0)
 refine⟨a,a.property,fun e=>ha (Subtype.ext e),-aeval x b,R.neg_mem (memberEval hs hx b),?_⟩
 rw[mul_neg]
 exact eq_neg_of_add_eq_zero_right he'
lemma adjoinIn{R:Subring L}(hq:∀r:ℚ,(r:L)∈R)
  {T:Fset L}(ht:∀a∈T,a∈R):∀a∈Algebra.adjoin ℚ (T:Set L),a∈R:=by
 intro a ha
 induction ha using Algebra.adjoin_induction with
 | mem a ha=>exact ht a ha
 | algebraMap r=>rw[eq_ratCast];exact hq r
 | add _ _ _ _ ha hb=>exact R.add_mem ha hb
 | mul _ _ _ _ ha hb=>exact R.mul_mem ha hb
lemma adjoinStep{T:Fset L}{d a:L}
  (ha:a∈Algebra.adjoin ℚ ((insert d T:Fset L):Set L)):
  ∃p:Polynomial (Algebra.adjoin ℚ (T:Set L)),Polynomial.aeval d p=a:=by
 let A:=Algebra.adjoin ℚ (T:Set L)
 suffices hh:a∈Algebra.adjoin A ({d}:Set L) by
  rwa[Algebra.adjoin_singleton_eq_range_aeval] at hh
 let B:=Algebra.adjoin A ({d}:Set L)
 have he (y)(hy:y∈A):y∈B:=B.algebraMap_mem ⟨y,hy⟩
 induction ha using Algebra.adjoin_induction with
 | mem a ha =>
  rcases mem_insert.mp ha with rfl | ha
  ·exact Algebra.subset_adjoin (Set.mem_singleton _)
  ·exact he a (Algebra.subset_adjoin ha)
 | algebraMap r=>exact he _ (A.algebraMap_mem r)
 | add _ _ _ _ ha hb=>exact B.add_mem ha hb
 | mul _ _ _ _ ha hb=>exact B.mul_mem ha hb
variable{D:Derivation ℚ L L}{R:Subring L}{σ:L->L}
namespace Specializes
variable(e:Specializes D R σ)
include e in
lemma evalGenerators{T:Fset L}(ht:∀a∈T,a∈R)
  (hq:∀r:ℚ,(r:L)∈R∧σ (r:L)=(r:L))
  (p:MvPolynomial ↥(T:Set L) ℚ):MvPolynomial.aeval (Subtype.val:↥(T:Set L)->L) p∈R ∧
  σ (MvPolynomial.aeval (Subtype.val:↥(T:Set L)->L) p) =
   MvPolynomial.aeval (σ∘Subtype.val:↥(T:Set L)->L) p:=by induction p using MvPolynomial.induction_on with
 | C a=>simpa[MvPolynomial.aeval_C] using hq a
 | add p q hp hq =>
  rw[map_add,map_add,e.add _ hp.1 _ hq.1,hp.2,hq.2]
  exact⟨R.add_mem hp.1 hq.1,rfl⟩
 | mul_X p i hp =>
  rw[map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X,
   e.mul _ hp.1 _ (ht i i.property),hp.2]
  exact⟨R.mul_mem hp.1 (ht i i.property),rfl⟩
include e in
lemma liftRank(F:Fset L) (hf:∀a∈F,a∈R)
  (hq:∀r:ℚ,(r:L)∈R∧σ (r:L)=(r:L)):
  ∃T⊆F,dim T=dim (F.image σ) ∧
   ∀a∈Algebra.adjoin ℚ (T:Set L),a≠0->σ a≠0:=by
 obtain⟨U,hu⟩:=basisAtEx ∅ (F.image σ)
 have he (u) (hu':u∈U):∃t,t∈F∧σ t=u:=inImg.mp (hu.sub hu')
 choose! g hg using he
 let T:=U.image g
 have ht:T⊆F:=image_subset_iff.mpr fun a ha=>(hg a ha).1
 have hi {x:L} (h:x∈T):σ x∈U∧g (σ x)=x:=by
  obtain⟨u,hu,rfl⟩:=inImg.mp h
  rw[(hg u hu).2]
  exact⟨hu,rfl⟩
 have hu':dim U=U.card:=by simpa only[dimEmpty,empty_union,zero_add] using hu.size
 have hu'':dim (F.image σ)=U.card:=by
  simpa only[dimEmpty,empty_union,zero_add] using hu.rank
 let v:↥(T:Set L)->L:=Subtype.val
 let w:↥(T:Set L)->↥(U:Set L):=fun x=>⟨σ x,(hi x.property).1⟩
 have hw:Inj w:=by
  intro x y he
  exact Subtype.ext ((hi x.property).2.symm.trans ((congrArg g (congrArg Subtype.val he)).trans (hi y.property).2))
 have hs:AlgebraicIndependent ℚ (σ∘v):=(algebraicIndependentOfDim hu').comp w hw
 have hv:AlgebraicIndependent ℚ v:=by
  apply algebraicIndependent_iff.mpr
  intro p hp
  apply algebraicIndependent_iff.mp hs
  rw[←(e.evalGenerators (T:=T) (fun _ hx=>hf _ (ht hx)) hq p).2]
  change σ (MvPolynomial.aeval v p)=0
  rw[hp,e.zero]
 refine⟨T,ht,?_,?_⟩
 ·have hh:(AlgebraicIndependent.matroid ℚ L).Indep (T:Set L):=
   AlgebraicIndependent.matroid_indep_iff.mpr hv
  have hg':Set.InjOn g U:=fun a ha b hb he =>
   (hg a ha).2.symm.trans ((congrArg σ he).trans (hg b hb).2)
  unfold dim
  rw[hh.eRk_eq_encard]
  simp only[Set.encard_coe_eq_coe_finsetCard,ENat.toNat_natCast]
  exact(card_image_of_injOn hg').trans hu''.symm
 ·intro a ha hn hh
  rw[Algebra.adjoin_eq_range] at ha
  obtain⟨p,rfl⟩:=ha
  exact hn (by rw[(algebraicIndependent_iff.mp hs p (((e.evalGenerators (T:=T) (fun _ hx=>hf _ (ht hx)) hq p).2).symm.trans hh)),map_zero])
include e in
lemma orderPower{x:L}(hx:x∈R)(h:JetOrder D σ x 1)(m:ℕ):JetOrder D σ (x^m) m:=by induction m with
 | zero =>
  rw[pow_zero]
  exact⟨vanishZero,show σ 1≠0 from e.one.trans_ne one_ne_zero⟩
 | succ m ih =>
  rw[pow_succ]
  exact e.order_mul (R.pow_mem hx m) hx ih h
open Polynomial in
include e in
lemma orderAdjoin{T:Fset L} {d:L} (hd:d∈R) (h:JetOrder D σ d 1)
  (hs:∀a∈Algebra.adjoin ℚ (T:Set L),a∈R)
  (hs':∀a∈Algebra.adjoin ℚ (T:Set L),a≠0->σ a≠0)
  {x:L} (hx:x∈Algebra.adjoin ℚ ((insert d T:Fset L):Set L)) (hx0:x≠0):
  ∃m,JetOrder D σ x m:=by
 obtain⟨p,rfl⟩:=adjoinStep hx
 have hp:p≠0:=fun he=>hx0 (by rw[he,map_zero])
 obtain⟨m,b,a,ha,rfl⟩:=splitPower p hp
 rw[map_mul,map_pow,aeval_X,map_add,map_mul,aeval_X,aeval_C]
 have hb:=memberEval hs hd b
 have hc:(a:L)∈R:=hs _ a.property
 have hv:σ (d*aeval d b+(a:L))≠0:=by
  rw[e.add _ (R.mul_mem hd hb) _ hc,e.mul _ hd _ hb,show σ d=0 from h.1 0 (by decide),
   zero_mul,zero_add]
  exact hs' _ a.property (fun e=>ha (Subtype.ext e))
 exact⟨m+0,e.order_mul (R.pow_mem hd m) (R.add_mem (R.mul_mem hd hb) hc)
  (e.orderPower hd h m) (show JetOrder D σ (d*aeval d b+(a:L)) 0 from⟨vanishZero,hv⟩)⟩
include e in
lemma detectsOfRank(F:Fset L) (hf:∀a∈F,a∈R)
  (hq:∀r:ℚ,(r:L)∈R∧σ (r:L)=(r:L))
  (hr:∀x∈R,Anc F x)
  (hl:dim F<=dim (F.image σ)+1)
  {d:L} (hd:d∈R) (h:JetOrder D σ d 1):
  JetEval D R σ:=by
 obtain⟨T,ht,he,hs⟩:=e.liftRank F hf hq
 have ht':=adjoinIn (R:=R) (fun r=>(hq r).1) (T:=T) (fun _ hx=>hf _ (ht hx))
 have hd0:d≠0:=by
  rintro rfl
  have hh:σ (D 0)≠0:=h.2
  exact hh (by rw[map_zero,e.zero])
 have hna:¬Anc T d:=by
  intro ha
  obtain⟨a,ha,ha0,b,hb,rfl⟩:=multipleOfAnc ht' hd hd0 ha
  exact hs _ ha ha0 (by rw[e.mul _ hd _ hb,show σ d=0 from h.1 0 (by decide),zero_mul])
 have hc:Cov F (insert d T):=by
  intro x hx
  refine ancOfDim (insert_subset_insert d ht) ?_ (mem_insert_of_mem hx)
  have hF:Cov (insert d F) F:=by
   intro y hy
   rcases mem_insert.mp hy with rfl | hy
   ·exact hr _ hd
   exact ancOfMem hy
  rw[dimInsert hna,he]
  exact(dimLe hF).trans hl
 have hi:∀x∈insert d T,x∈R:=by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  ·exact hd
  ·exact hf x (ht hx)
 have ht'':=adjoinIn (fun r=>(hq r).1) hi
 refine⟨e,fun x hx hn=>?_⟩
 obtain⟨a,ha,ha0,b,hb,hb'⟩:=multipleOfAnc ht'' hx hn ((hr x hx).transfer hc)
 obtain⟨m,hm⟩:=e.orderAdjoin hd h ht' hs ha ha0
 by_contra! hen
 have hlower:VanishesBefore D σ x (m+1):=fun j _=>hen j
 exact hm.2 (by rw[hb'];exact e.beforeMul hx hb hlower vanishZero m (by omega))
end Specializes
end
variable{L:Type*}[Field L][CharZero L]
variable{S:Fset L}{τ:L ≃+* L}{u z:L}
 {A B C:Ct S τ u}{f g:L ≃+* L}
lemma imgRankBd(h:Link A B C) (hf:Fixes S f) (hg:Fixes S g)
  (hx:f A.x=z) (hy:g B.x=z)
  (hi:Free (insert z S) (A.vars.image f) (B.vars.image g)):
  dim (S∪A.vars∪B.vars)<=dim (S∪A.vars.image f∪B.vars.image g)+1:=by
 have ha:=inImg.mpr ⟨A.x,A.xmem,hx⟩
 have hb:=inImg.mpr ⟨B.x,B.xmem,hy⟩
 have hx':insert z S∪A.vars.image f=S∪A.vars.image f:=by
  rw[insert_union,insert_eq_of_mem (memUnR _ ha)]
 have hy':insert z S∪B.vars.image g=S∪B.vars.image g:=by
  rw[insert_union,insert_eq_of_mem (memUnR _ hb)]
 have h₀:=h.free
 unfold Free at hi h₀
 rw[hx',hy',hf.rank,hg.rank] at hi
 have hz:¬Anc S z:=by
  have hh:=ancMapIff (S:=S) (x:=A.x) f
  rw[hf.image,hx] at hh
  exact fun h=>A.fresh (hh.mp h)
 rw[dimInsert hz] at hi
 omega
lemma pairGenerators(A B:Ct S τ u):
  ∀x∈S∪A.vars∪B.vars,x∈pairRing A.fld B.fld:=by
 intro x hx
 rcases mem_union.mp hx with hx | hx
 ·exact pairRingLeft (inFldOf hx)
 ·exact pairRingRight (inFldOf (memUnR _ hx))
lemma pairCov(A B:Ct S τ u):
  ∀x∈pairRing A.fld B.fld,Anc (S∪A.vars∪B.vars) x:=by
 exact fun _ hx=>memFldOf.mp ((sup_le (fldOfMono subUnL)
   (fldOfMono (union_subset (subUnL.trans subUnL) subUnR))) (pairRingLe _ _ hx))
set_option maxHeartbeats 600000 in
lemma Trio.opposite(h:Trio A B C) (hf:Fixes S f) (hg:Fixes S g)
  (hx:f A.x = z) (hy:g B.x = z)
  (hi:Free (insert z S) (A.vars.image f) (B.vars.image g))
  (hw:f (τ A.x) ≠ g (τ B.x)):f A.spd = -g B.spd:=by
 obtain⟨D,h₁,h₂,h₃,h₄,h₅⟩:=h.ab.vary
 obtain⟨σ,hone,hadd,hmul,hA,hB⟩:=h.ab.free.pairEval f g hf hg
 let R:=pairRing A.fld B.fld
 have hs:Specializes D R σ:=
  ⟨hone,hadd,hmul,derivPairRing D (A:=A.fld) (B:=B.fld) h₁ h₂⟩
 have hz:σ A.x = σ B.x:=by rw[hA _ A.xIn,hB _ B.xIn,hx,hy]
 have hw':σ (τ A.x) ≠ σ (τ B.x):=by rwa[hA _ A.wIn,hB _ B.wIn]
 have hed:σ (D (A.x-B.x)) = f A.spd - -g B.spd:=by
  rw[map_sub,hs.sub (pairRingLeft (h₁ _ A.xIn)) (pairRingRight (h₂ _ B.xIn)),
   hA _ (h₁ _ A.xIn),hB _ (h₂ _ B.xIn),h₄,h₅,map_neg]
 by_contra hn
 have hm:JetOrder D σ (A.x-B.x) 1:=by
  refine⟨?_,show σ (D (A.x-B.x))≠0 from hed.trans_ne (sub_ne_zero.mpr hn)⟩
  intro k hk
  obtain rfl:k=0:=by omega
  rw[Function.iterate_zero_apply,hs.sub (pairRingLeft A.xIn) (pairRingRight B.xIn),
   hz,sub_self]
 have hi':dim (S ∪ A.vars ∪ B.vars) <= dim ((S ∪ A.vars ∪ B.vars).image σ)+1:=by
  have ha:(S ∪ A.vars).image σ=(S ∪ A.vars).image f:=
   image_congr (fun _ hx => hA _ (inFldOf hx))
  have hb:B.vars.image σ = B.vars.image g:=
   image_congr (fun _ hx => hB _ (inFldOf (memUnR _ hx)))
  rw[image_union,ha,hb,image_union,hf.image]
  exact imgRankBd h.ab hf hg hx hy hi
 have hq (q:ℚ):(q:L) ∈ R ∧ σ (q:L) = q:=by
  have hq:(q:L) ∈ A.fld:=SubfieldClass.ratCast_mem A.fld q
  exact⟨pairRingLeft hq,(hA _ hq).trans (map_ratCast _ _)⟩
 have hj:=hs.detectsOfRank _ (pairGenerators A B) hq (pairCov A B) hi'
  (R.sub_mem (pairRingLeft A.xIn) (pairRingRight B.xIn)) hm
 have ho:=hj.opposition C.fld h₃ h.ab.algebraic A.xIn A.wIn B.xIn B.wIn
  h.center h.ab.ne A.hit B.hit hz hw'
 exact hm.2 ho
def Ct.fiber(A:Ct S τ u)(z:L):Set L:={w | ∃f:L ≃+* L,Fixes S f∧f A.x=z∧f (τ A.x)=w}
lemma Ct.selfFiber(A:Ct S τ u):τ A.x∈A.fiber A.x:=⟨RingEquiv.refl _,fun _ _=>rfl,rfl,rfl⟩
lemma Ct.fiberSame{w:L} (ha:w∈A.fiber z) (hb:w∈B.fiber z):
  A.fiber=B.fiber:=by
 let⟨f,hf,hx,hw⟩:=ha
 let⟨g,hg,hy,hv⟩:=hb
 funext t
 ext s
 constructor
 ·rintro⟨r,hr,rfl,rfl⟩
  exact⟨(g.trans f.symm).trans r,(hg.trans hf.symm).trans hr,congrArg r (by simp[hy,←hx]),congrArg r (by simp[hv,←hw])⟩
 ·rintro⟨r,hr,rfl,rfl⟩
  exact⟨(f.trans g.symm).trans r,(hf.trans hg.symm).trans hr,congrArg r (by simp[hx,←hy]),congrArg r (by simp[hw,←hv])⟩
variable[IsAlgClosed L][Uncountable L]
lemma Ct.fiberNe(A:Ct S τ u) (hz:¬Anc S z):(A.fiber z).Nonempty:=by
 obtain⟨f,hf,h⟩:=moveOfTrans (fieldOf S) (x:=A.x) (y:=z)
  (fun h=>A.fresh ((ClosedIff _ _).mp h)) (fun h=>hz ((ClosedIff _ _).mp h))
 exact⟨_,f,hf,h,rfl⟩
lemma independentPick{w:L} (hw:w∈A.fiber z) (T:Fset L):
  ∃f:L ≃+* L,Fixes S f∧f A.x=z∧Free (insert z S) T (A.vars.image f) ∧
   (f (τ A.x)=w∨f (τ A.x) ∉ T):=by
 obtain⟨g,hg,hx,rfl⟩:=hw
 obtain⟨r,hr,h⟩:=independentImg (insert z S) T (A.vars.image g)
 have he:A.vars.image (g.trans r)=(A.vars.image g).image r:=by
  rw[image_image];rfl
 refine⟨g.trans r,hg.trans (hr.sub (subset_insert _ _)),(congrArg r hx).trans (hr.on _ (mem_insert_self _ _)),he.symm ▸ h,?_⟩
 by_cases ha:Anc (insert z S) (g (τ A.x))
 ·exact Or.inl (hr _ (memFldOf.mpr ha))
 ·right
  have hh:=hr.anc ∅ (g (τ A.x))
  simp only[image_empty,union_empty] at hh
  exact fun h'=>h.fresh (ancOfMem (memUnR _ (inImgOf _ (inImgOf _ A.wmem)))) (mt hh.mp ha)
   (ancOfMem (memUnR _ h'))
lemma Trio.noDistinct(h:Trio A B C) {a b c:L}
  (ha:a∈A.fiber z) (hb:b∈B.fiber z) (hc:c∈C.fiber z)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c):False:=by
 obtain⟨f,hf,hx,rfl⟩:=ha
 obtain⟨g,hg,hy,hg',hg''⟩:=independentPick hb (insert c (A.vars.image f))
 have h₁:f (τ A.x)∈A.vars.image f:=inImgOf f A.wmem
 have hg₂:g (τ B.x)≠c:=by
  rcases hg'' with he | he
  ·exact he.trans_ne hbc
  ·exact fun h=>he (h.symm ▸ mem_insert_self c _)
 obtain⟨r,hr,hz,hr',hr''⟩:=independentPick hc (A.vars.image f∪B.vars.image g)
 have hr₁:f (τ A.x)≠r (τ C.x):=by
  rcases hr'' with he | he
  ·exact hac.trans_eq he.symm
  ·exact fun h=>he (h ▸ memUnL _ h₁)
 have hr₂:g (τ B.x)≠r (τ C.x):=by
  rcases hr'' with he | he
  ·exact hg₂.trans_eq he.symm
  ·exact fun h=>he (h ▸ memUnR _ (inImgOf g B.wmem))
 have he:2*f A.spd=0:=by linear_combination (h.opposite hf hg hx hy (hg'.restrict (subset_insert _ _)) (by
  rcases hg'' with he | he
  ·exact hab.trans_eq he.symm
  ·exact fun h=>he (h ▸ mem_insert_of_mem h₁)))+(h.flip.opposite hf hr hx hz (hr'.restrict subUnL) hr₁)-(h.swap.flip.opposite hg hr hy hz (hr'.restrict subUnR) hr₂)
 exact((map_ne_zero f).mpr A.mvng) ((mul_eq_zero.mp he).resolve_left (by norm_num))
lemma Trio.sameSpd{A' B':Ct S τ u}
  (h:Trio A B C) (h':Trio A' B' C)
  (hf:Fixes S f) (hg:Fixes S g)
  (hx:f A.x=g A'.x) (hw:f (τ A.x)=g (τ A'.x))
  (hr:∃w∈C.fiber (g A'.x),g (τ A'.x)≠w):f A.spd=g A'.spd:=by
 let⟨w,hm,hn⟩:=hr
 let⟨r,hf',hz,hy,hy'⟩:=independentPick hm (A.vars.image f∪A'.vars.image g)
 have he:g (τ A'.x)≠r (τ C.x):=by
  rcases hy' with he | he
  ·exact hn.trans_eq he.symm
  ·exact fun h=>he (h ▸ memUnR _ (inImgOf g A'.wmem))
 exact (h.flip.opposite hf hf' hx hz (hy.restrict subUnL) (hw.trans_ne he)).trans (h'.flip.opposite hg hf' rfl hz (hy.restrict subUnR) he).symm
end RC
end

section
open Polynomial IntermediateField
open scoped Classical Polynomial.Bivariate
namespace RC.Curve
section
lemma primitiveModel{R F:Type*}[CommRing R][IsDomain R]
  [NormalizedGCDMonoid R][Field F][Algebra R F][IsFractionRing R F]
  (p:F[X])(hp:p≠0):
  ∃q:R[X],q.IsPrimitive∧∃c:F,c≠0∧q.map (algebraMap R F)=C c*p:=by
 let q:=IsLocalization.integerNormalization (nonZeroDivisors R) p
 let f:=algebraMap R F
 have hf:=IsFractionRing.injective R F
 have hd:f q.content≠0:=
  (map_ne_zero_iff f hf).mpr (mt content_eq_zero_iff.mp (mt (IsLocalization.integerNormalization_eq_zero_iff le_rfl p).mp hp))
 let⟨b,hb,h⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
 change q.map f=b•p at h
 rw[←algebraMap_smul F,smul_eq_C_mul,q.eq_C_content_mul_primPart,
  Polynomial.map_mul,map_C] at h
 refine⟨q.primPart,q.isPrimitive_primPart,f b/f q.content,div_ne_zero ((map_ne_zero_iff f hf).mpr (nonZeroDivisors.ne_zero hb)) hd,?_⟩
 apply mul_left_cancel₀ (show C (f q.content)≠0 from C_ne_zero.mpr hd)
 rw[←mul_assoc,←C_mul,mul_div_cancel₀ _ hd]
 exact h
section General
variable{K L:Type*}[Field K][Field L][Algebra K L]{x w:L}
def atFst (K : Type*) [Field K] [Algebra K L] (x : L) : K[X] →+* K⟮x⟯ :=
  (aeval (R := K) (AdjoinSimple.gen K x)).toRingHom
lemma atFstVal (x : L) (r : K[X]) : (atFst K x r : L) = aeval x r := by
  exact (aeval_algHom_apply K⟮x⟯.val (AdjoinSimple.gen K x) r).symm
lemma atFstInj(hx:Transcendental K x):Inj (atFst K x):=by
 intro r s h
 apply transcendental_iff_injective.mp hx
 rw[←atFstVal,←atFstVal,h]
lemma atFstFrac (hx : Transcendental K x) :
    letI := (atFst K x).toAlgebra
    IsFractionRing K[X] K⟮x⟯ := by
  let := (atFst K x).toAlgebra
  have : FaithfulSMul K[X] K⟮x⟯ :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (atFstInj hx)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨r,s,h⟩ := (mem_adjoin_simple_iff K (z : L)).mp z.property
  refine ⟨r,s,Subtype.ext ?_⟩
  change (z : L) = (atFst K x r : L) / (atFst K x s : L)
  rw [atFstVal,atFstVal,h]
lemma aevalAtFst(x w:L)(p:K[X][Y]):aeval w (p.map (atFst K x))=aevalAeval x w p:=by induction p using Polynomial.induction_on' with
 | add p q hp hq=>rw[Polynomial.map_add,map_add,map_add,hp,hq]
 | monomial n r =>
  rw[←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
   map_mul,map_mul,aeval_C,aevalAeval_C,map_pow,map_pow,aeval_X,aevalAeval_Y]
  rw[←atFstVal]
  rfl
structure Equation (x w : L) (p : K[X][Y]) : Prop where
  tx : Transcendental K x
  aw : IsAlgebraic K⟮x⟯ w
  ne : p ≠ 0
  degree : p.natDegree = (minpoly K⟮x⟯ w).natDegree
  vanishes : aevalAeval x w p = 0
  divides : ∀ q : K[X][Y], aevalAeval x w q = 0 → p ∣ q
  roots : ∀ b : L, aevalAeval x b p = 0 → minpoly K⟮x⟯ w = minpoly K⟮x⟯ b
lemma equationEx (hx : Transcendental K x) (hw : IsAlgebraic K⟮x⟯ w) :
    ∃ p : K[X][Y], Equation x w p := by
  let := (atFst K x).toAlgebra
  have : IsFractionRing K[X] K⟮x⟯ := atFstFrac hx
  let⟨p,hp,c,hc,he⟩ := primitiveModel (R := K[X]) _ (minpoly.ne_zero hw.isIntegral)
  change p.map (atFst K x) = C c * minpoly K⟮x⟯ w at he
  refine ⟨p,hx,hw,hp.ne_zero,?_,?_,?_,?_⟩
  · rw [← natDegree_map_eq_of_injective (atFstInj hx),he,natDegree_C_mul hc]
  · rw [← aevalAtFst,he,map_mul,minpoly.aeval,mul_zero]
  · intro q hq
    rw [← aevalAtFst,← minpoly.dvd_iff] at hq
    let⟨r,hr⟩ := hq
    apply (hp.dvd_iff_fraction_map_dvd_fraction_map K⟮x⟯).mpr
    change p.map (atFst K x) ∣ q.map (atFst K x)
    refine ⟨C c⁻¹ * r,?_⟩
    rw [hr,he,← mul_assoc,mul_right_comm (C c),← C_mul,mul_inv_cancel₀ hc,C_1,one_mul]
  · intro b hb
    rw [← aevalAtFst,he,map_mul,aeval_C] at hb
    exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hw.isIntegral)
      ((mul_eq_zero.mp hb).resolve_left ((map_ne_zero_iff (algebraMap K⟮x⟯ L)
        (algebraMap K⟮x⟯ L).injective).mpr hc)) (minpoly.monic hw.isIntegral)
lemma swapCoeff(p:K[X][Y])(i j:ℕ):((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp[map_add,coeff_add,hp,hq]
 | monomial n r =>
  induction r using Polynomial.induction_on' with
  | add p q hp hq=>simp[map_add,coeff_add,hp,hq]
  | monomial m a =>
   rw[Bivariate.swap_monomial_monomial]
   by_cases h:m=i <;> by_cases k:n=j <;> simp[coeff_monomial,h,k]
lemma coeffDeg(p:K[X][Y])(i:ℕ):
  (p.coeff i).natDegree<=(Bivariate.swap p).natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw[←swapCoeff,coeff_eq_zero_of_natDegree_lt hj,coeff_zero]
def twist(e:K ≃+* K):K[X][Y] ≃+* K[X][Y]:=Bivariate.swap.toRingEquiv.trans (mapEquiv (mapEquiv e))
lemma twistCoeff(e:K ≃+* K)(p:K[X][Y])(i j:ℕ):
  ((twist e p).coeff i).coeff j=e ((p.coeff j).coeff i):=by
 change(((Bivariate.swap p).map (mapEquiv e).toRingHom).coeff i).coeff j=_
 rw[coeff_map]
 change(((Bivariate.swap p).coeff i).map e.toRingHom).coeff j=_
 rw[coeff_map,swapCoeff]
 rfl
lemma twistTwice(e:K ≃+* K)(he:Function.Involutive e)(p:K[X][Y]):
  twist e (twist e p)=p:=by
 ext i j
 rw[twistCoeff,twistCoeff,he]
lemma transport(e:K ≃+* K) (τ:L ≃+* L)
  (he:∀a:K,algebraMap K L (e a)=τ (algebraMap K L a)) (x w:L) (p:K[X][Y]):
  aevalAeval (τ x) (τ w) (mapEquiv (mapEquiv e) p)=τ (aevalAeval x w p):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,hp,hq]
 | monomial n r =>
  induction r using Polynomial.induction_on' with
  | add p q hp hq=>simp only[map_add,hp,hq]
  | monomial m a =>
   rw[←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial]
   simp only[mapEquiv_apply,map_C,map_X,
    RingEquiv.coe_toRingHom,map_mul,map_pow,aevalAeval_C,aevalAeval_Y,aeval_C,
    aeval_X,he]
end General
variable{L:Type*}[Field L]{K:Subfield L}{τ:L ≃+* L}{x:L}
def conjugateBas(hτ:Function.Involutive τ)(hK:∀a∈K,τ a∈K):K ≃+* K where
 toFun a:=⟨τ a,hK _ a.property⟩
 invFun a:=⟨τ a,hK _ a.property⟩
 left_inv _:=Subtype.ext (hτ _)
 right_inv _:=Subtype.ext (hτ _)
 map_mul' _ _:=Subtype.ext (map_mul τ _ _)
 map_add' _ _:=Subtype.ext (map_add τ _ _)
lemma aevalTwist(hτ:Function.Involutive τ) (hK:∀a∈K,τ a∈K)
  (a b:L) (p:K[X][Y]):
  aevalAeval (τ b) (τ a) (twist (conjugateBas hτ hK) p)=τ (aevalAeval a b p):=by
 let e:=conjugateBas hτ hK
 change aevalAeval (τ b) (τ a) (mapEquiv (mapEquiv e) (Bivariate.swap p))=_
 rw[transport e τ (fun _=>rfl),Bivariate.aevalAeval_swap]
lemma aevalFix(f:L ≃+* L) (hK:∀a∈K,f a=a) (a b:L) (p:K[X][Y]):
  aevalAeval (f a) (f b) p=f (aevalAeval a b p):=by
 let e:=RingEquiv.refl K
 have ht:=transport e f (fun a=>(hK _ a.property).symm) a b p
 have hh:mapEquiv (mapEquiv e) p=p:=by
  ext i j
  rw[mapEquiv_apply,coeff_map,RingEquiv.coe_toRingHom,mapEquiv_apply,coeff_map]
  rfl
 rwa[hh] at ht
variable{p:K[X][Y]}
section
variable(h:Equation x (τ x) p)(hτ:Function.Involutive τ)(hK:∀a∈K,τ a∈K)
include h hτ hK
lemma Equation.twistDvd:
  p∣twist (conjugateBas hτ hK) p:=by
 apply h.divides
 have hh:=aevalTwist hτ hK x (τ x) p
 rwa[hτ,h.vanishes,map_zero] at hh
lemma Equation.swapDeg:
  (Bivariate.swap p).natDegree=p.natDegree:=by
 let e:=conjugateBas hτ hK
 have he:Function.Involutive e:=fun _=>Subtype.ext (hτ _)
 have hn:twist e p≠0:=(map_ne_zero_iff (twist e) (twist e).injective).mpr h.ne
 have hd:p ∣ twist e p:=h.twistDvd hτ hK
 have hd':=map_dvd (twist e) hd
 rw[twistTwice e he] at hd'
 rw[←(fun p=>natDegree_map_eq_of_injective (f:=(mapEquiv e).toRingHom) (mapEquiv e).injective _)]
 exact le_antisymm (natDegree_le_of_dvd hd' h.ne) (natDegree_le_of_dvd hd hn)
lemma Equation.conjugateCt
  {a b:L} (hab:aevalAeval a b p=0):aevalAeval (τ b) (τ a) p=0:=by
 have hd:=map_dvd (aevalAeval a b) (h.twistDvd hτ hK)
 rw[hab,zero_dvd_iff] at hd
 have hh:=aevalTwist hτ hK (τ b) (τ a) p
 rw[hτ,hτ,hd] at hh
 exact τ.injective (hh.symm.trans (map_zero τ).symm)
end
end
section
variable{K L:Type*}[Field K][Field L][Algebra K L]
def weight(v:L)(n i:ℕ):L[X]:=(C v*X+1)^i*X^(n-i)
def cut(p:K[X][Y])(u v:L):L[X]:=∑ i∈Finset.range (p.natDegree+1),
  taylor u ((p.coeff i).map (algebraMap K L))*weight v p.natDegree i
lemma wtEval{t v w:L}(ht:t*(w-v)=1){n i:ℕ}(hi:i<=n):
  eval t (weight v n i)=t^n*w^i:=by
 have he:v*t+1=w*t:=by linear_combination -ht
 rw[weight,eval_mul,eval_pow,eval_add,eval_mul,eval_C,eval_X,eval_one,
  he,eval_pow,eval_X,mul_pow,mul_assoc,←pow_add,Nat.add_sub_of_le hi,mul_comm]
lemma evalExpansion(p:K[X][Y])(x w:L):
  aevalAeval x w p =
   ∑ i∈Finset.range (p.natDegree+1),aeval x (p.coeff i)*w^i:=by
 conv_lhs=>rw[p.as_sum_range_C_mul_X_pow]
 simp
lemma cutEval(p:K[X][Y])(u:L){t v w:L}(ht:t*(w-v)=1):
  eval t (cut p u v)=t^p.natDegree*aevalAeval (t+u) w p:=by
 rw[cut,eval_finsetSum,evalExpansion,Finset.mul_sum]
 refine sumExt rfl fun i hi=>?_
 rw[eval_mul,taylor_eval,eval_map_algebraMap,wtEval ht (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_left_comm]
lemma cutEvalZero(p:K[X][Y])(u v:L):
  eval 0 (cut p u v)=aeval u p.leadingCoeff:=by
 rw[cut,eval_finsetSum,Finset.sum_eq_single p.natDegree]
 ·simp[weight,taylor_eval,eval_map_algebraMap,coeff_natDegree]
 ·intro i hi hne
  have hi':=Finset.mem_range.mp hi
  rw[eval_mul,weight,eval_mul,eval_pow,eval_pow,eval_X,zero_pow (by omega),mul_zero,mul_zero]
 ·intro h
  exact(h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
lemma linDeg(v:L):(C v*X+1).natDegree<=1:=natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X.le)
  (by rw[natDegree_one];exact Nat.zero_le _)
lemma powDeg(v:L)(i:ℕ):((C v*X+1)^i).natDegree<=i:=natDegree_pow_le.trans ((Nat.mul_le_mul_left i (linDeg v)).trans (Nat.mul_one i).le)
lemma wtDeg(v:L){n i:ℕ}(hi:i<=n):
  (weight v n i).natDegree<=n:=by
 refine natDegree_mul_le.trans ?_
 rw[natDegree_X_pow]
 have:=powDeg v i
 omega
lemma wtCoeff(v:L) {n i:ℕ} (hi:i<=n):
  (weight v n i).coeff n=v^i:=by
 have he:=coeff_mul_add_eq_of_natDegree_le (powDeg v i)
  (natDegree_X_pow (R:=L) (n-i)).le
 have hp:=coeff_pow_of_natDegree_le (m:=i) (linDeg v)
 rw[Nat.mul_one,coeff_add,coeff_C_mul_X,coeff_one] at hp
 rw[Nat.add_sub_of_le hi,coeff_X_pow_self,mul_one,hp] at he
 simpa[weight,if_true,one_ne_zero,if_false,add_zero] using he
lemma taylorBd(p:K[X][Y])(i:ℕ)(u:L):
  (taylor u ((p.coeff i).map (algebraMap K L))).natDegree <=
   (Bivariate.swap p).natDegree:=by
 rw[natDegree_taylor,natDegree_map_eq_of_injective (algebraMap K L).injective]
 exact coeffDeg p i
lemma taylorTop(f:L[X])(u:L){m:ℕ}(hm:f.natDegree <= m):
  (taylor u f).coeff m = f.coeff m:=by
 rcases hm.eq_or_lt with he | hl
 ·rw[←he,coeff_taylor_natDegree,coeff_natDegree]
 ·rw[coeff_eq_zero_of_natDegree_lt hl,coeff_eq_zero_of_natDegree_lt
   (show(taylor u f).natDegree < m by rwa[natDegree_taylor])]
lemma cutTop(p:K[X][Y]) (u v:L):
  (cut p u v).coeff ((Bivariate.swap p).natDegree+p.natDegree) =
   aeval v (Bivariate.swap p).leadingCoeff:=by
 have hh:(Bivariate.swap p).leadingCoeff.natDegree<p.natDegree+1:=by
  have:=coeffDeg (Bivariate.swap p) (Bivariate.swap p).natDegree
  rw[coeff_natDegree,Bivariate.swap_swap_apply] at this
  exact Nat.lt_succ_of_le this
 conv_rhs=>rw[as_sum_range_C_mul_X_pow' _ hh]
 rw[cut,finsetSum_coeff,map_sum]
 refine sumExt rfl fun i hi=>?_
 have hi':=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 have he:=taylorBd p i u
 rw[coeff_mul_add_eq_of_natDegree_le he (wtDeg v hi'),wtCoeff v hi']
 rw[natDegree_taylor] at he
 rw[taylorTop _ u he,coeff_map,map_mul,map_pow,aeval_C,aeval_X,←coeff_natDegree,
  swapCoeff]
lemma cutDeg{p:K[X][Y]}(hp:p≠0)(u:L){v:L}(hv:Transcendental K v):
  (cut p u v).natDegree=(Bivariate.swap p).natDegree+p.natDegree:=by
 apply natDegree_eq_of_le_of_coeff_ne_zero ((by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact natDegree_mul_le.trans (Nat.add_le_add (taylorBd p i u)
   (wtDeg v (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))))
 rw[cutTop]
 intro he
 have hl:=transcendental_iff_injective.mp hv (he.trans (map_zero (aeval v)).symm)
 exact leadingCoeff_ne_zero.mpr ((map_ne_zero_iff Bivariate.swap
  Bivariate.swap.injective).mpr hp) hl
lemma cutNonzero{p:K[X][Y]}(hp:p≠0){u:L}(hu:Transcendental K u)(v:L):
  eval 0 (cut p u v)≠0:=by
 rw[cutEvalZero]
 intro he
 exact leadingCoeff_ne_zero.mpr hp
  (transcendental_iff_injective.mp hu (he.trans (map_zero (aeval u)).symm))
lemma mapCut{M:Type*} [Field M] [Algebra K M] (f:L →ₐ[K] M)
  (p:K[X][Y]) (u v:L):
  (cut p u v).map f.toRingHom=cut p (f u) (f v):=by
 have he:f.toRingHom.comp (algebraMap K L)=algebraMap K M:=
  RingHom.ext fun a=>f.commutes a
 simp only[cut,weight,taylor_apply,Polynomial.map_sum,Polynomial.map_mul,
  Polynomial.map_comp,Polynomial.map_map,he,Polynomial.map_add,map_C,map_X,Polynomial.map_pow,
  Polynomial.map_one]
 rfl
lemma algebraicCt {p : K[X][Y]} (hp : p ≠ 0) {x w u v : L}
    (hu : Transcendental K u) (hx : aevalAeval x w p = 0)
    (hit : (x-u)*(w-v) = 1) : IsAlgebraic K⟮u,v⟯ x := by
  let E := K⟮u,v⟯
  let a : E := ⟨u,mem_adjoin_pair_left K u v⟩
  let b : E := ⟨v,mem_adjoin_pair_right K u v⟩
  have he : (cut p a b).map (algebraMap E L) = cut p u v := mapCut E.val p a b
  have hn : cut p a b ≠ 0 := by
    intro hz
    rw [hz,Polynomial.map_zero] at he
    exact cutNonzero hp hu v (he ▸ eval_zero)
  have ht : IsAlgebraic E (x-u) := by
    refine ⟨cut p a b,hn,?_⟩
    rw [← eval_map_algebraMap,he,cutEval p u hit,sub_add_cancel,hx,mul_zero]
  have ha : IsAlgebraic E u := isAlgebraic_algebraMap (A := L) a
  simpa only [sub_add_cancel] using ht.add ha
end
end RC.Curve
end

section
open Finset IntermediateField
open scoped Classical
namespace RC
variable{L:Type*}[Field L][CharZero L]
section
variable{S:Fset L}{τ:L ≃+* L}{u z:L}
 {A B C:Ct S τ u}{f g:L ≃+* L}{x y:L}
lemma ancExtension(T:Fset L) (U:Set L) (hu:(T:Set L)=U) (x:L):
  Anc (S∪T) x↔IsAlgebraic (IntermediateField.adjoin (fieldOf S) U) x:=by
 subst U
 let E:=IntermediateField.adjoin (fieldOf S) (T:Set L)
 constructor
 ·intro h
  apply h.algOver E.toSubfield
  intro y hy
  rcases mem_union.mp hy with hy | hy
  ·exact E.algebraMap_mem ⟨y,inFldOf hy⟩
  ·exact IntermediateField.subset_adjoin _ _ hy
 intro h
 apply Anc.ofAlg E.toSubfield _ h
 apply adjoin_le_subfield
 ·rintro a ⟨x,rfl⟩
  exact fldOfMono subUnL x.property
 ·exact fun _ hy=>inFldOf (memUnR _ hy)
lemma ancExtensionOne (x y : L) :
    Anc (insert x S) y ↔ IsAlgebraic (fieldOf S)⟮x⟯ y := by
  simpa only [coe_singleton,union_singleton] using ancExtension (S := S) {x} {x} (by simp) y
lemma ancExtensionTwo (x y z : L) :
    Anc (insert x (insert y S)) z ↔ IsAlgebraic (fieldOf S)⟮x,y⟯ z := by
  simpa only [coe_insert,coe_singleton,union_insert,union_singleton] using
    ancExtension (S := S) {x,y} {x,y} (by simp) z
lemma Ct.trans(A:Ct S τ u):Transcendental (fieldOf S) A.x:=fun h=>A.fresh ((ClosedIff _ _).mp h)
def Ct.isCurve(A:Ct S τ u):=Anc (insert A.x S) (τ A.x)
def Ct.degree (A : Ct S τ u) :=
  (minpoly (fieldOf S)⟮A.x⟯ (τ A.x)).natDegree
lemma Ct.atCtr(ha:A.isCurve)(hu:¬Anc S u):
  Anc (insert u (insert (τ u) S)) A.x:=by
 obtain⟨p,hp⟩:=Curve.equationEx A.trans ((ancExtensionOne _ _).mp ha)
 exact(ancExtensionTwo _ _ _).mpr (Curve.algebraicCt hp.ne
  (fun h=>hu ((ClosedIff _ _).mp h)) hp.vanishes A.hit)
lemma Ct.fiberHasDeg (ha : A.isCurve) :
    IsAlgebraic (fieldOf S)⟮A.x⟯ (τ A.x) := (ancExtensionOne _ _).mp ha
lemma Ct.posDeg(ha:A.isCurve):0<A.degree:=minpoly.natDegree_pos (Ct.fiberHasDeg ha).isIntegral
variable[IsAlgClosed L][Uncountable L]
lemma Ct.curveOfFin(h:(A.fiber A.x).Finite):A.isCurve:=by
 by_contra hn
 let⟨w,hw⟩:=freshElement (insert A.x S∪h.toFinset)
 let⟨f,hf,hx⟩:=moveOfTrans (fieldOf (insert A.x S)) (x:=τ A.x) (y:=w)
  (fun h=>hn ((ClosedIff _ _).mp h)) (fun h=>(fun hh=>hw (hh.mono subUnL)) ((ClosedIff _ _).mp h))
 have hg:Fixes (insert A.x S) f:=hf
 exact hw (ancOfMem (memUnR _ (h.mem_toFinset.mpr (⟨f,hg.sub (subset_insert _ _),hg.on _ (mem_insert_self _ _),hx⟩))))
lemma orbitCard(E:Subfield L)[Countable E]{w:L}(hi:IsAlgebraic E w):
  {y | ∃f:L ≃+* L,(∀a∈E,f a=a)∧f w=y}.ncard=(minpoly E w).natDegree:=by
 let p:=minpoly E w
 have eq:{y | ∃f:L ≃+* L,(∀a∈E,f a=a)∧f w=y}=p.rootSet L:=by
  ext y
  rw[Polynomial.mem_rootSet_of_ne (show p≠0 from minpoly.ne_zero hi.isIntegral)]
  constructor
  ·rintro⟨f,hf,rfl⟩
   let r:L →ₐ[E] L:={f.toRingHom with commutes':=fun a=>hf _ a.property}
   have he':minpoly E (f w)=p:=minpoly.algHom_eq r f.injective _
   rw[←he']
   exact minpoly.aeval _ _
  ·intro hy
   have he:p=minpoly E y:=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi.isIntegral) hy
     (minpoly.monic hi.isIntegral)
   exact moveOfMinpoly E he
 rw[eq]
 change Nat.card (p.rootSet L)=_
 rw[Nat.card_eq_fintype_card]
 exact Polynomial.card_rootSet_eq_natDegree (minpoly.irreducible hi.isIntegral).separable
  (IsAlgClosed.splits _)
lemma Ct.degree_eq (ha : A.isCurve) :
    (A.fiber A.x).ncard = A.degree := by
  let E := (fieldOf S)⟮A.x⟯
  have eq : A.fiber A.x =
      {w | ∃ f : L ≃+* L, (∀ a ∈ E.toSubfield, f a = a) ∧ f (τ A.x) = w} := by
    ext w
    constructor
    · rintro ⟨f,hf,hx,rfl⟩
      refine ⟨f,?_,rfl⟩
      intro a he
      change a ∈ E at he
      induction he using IntermediateField.adjoin_induction with
      | mem a ha => rw [Set.mem_singleton_iff.mp ha,hx]
      | algebraMap a => exact hf _ a.property
      | add _ _ _ _ h₁ h₂ => rw [map_add,h₁,h₂]
      | inv _ _ h => rw [map_inv₀,h]
      | mul _ _ _ _ h₁ h₂ => rw [map_mul,h₁,h₂]
    · rintro ⟨f,hf,hx⟩
      exact ⟨f,fun a h => hf _ (E.algebraMap_mem ⟨a,h⟩),
        hf _ (mem_adjoin_simple_self _ _),hx⟩
  rw [eq]
  exact orbitCard E.toSubfield (w := τ A.x) (Ct.fiberHasDeg ha)
lemma Trio.repeated(h:Trio A B C):
  ∃P Q R:Ct S τ u,Trio P Q R∧P.fiber=Q.fiber:=by
 let⟨b,hb⟩:=B.fiberNe A.fresh
 let⟨c,hc⟩:=C.fiberNe A.fresh
 have ha:=A.selfFiber
 by_cases hab:τ A.x=b
 ·rw[←hab] at hb
  exact⟨A,B,C,h,Ct.fiberSame ha hb⟩
 by_cases hac:τ A.x=c
 ·rw[←hac] at hc
  exact⟨A,C,B,h.flip,Ct.fiberSame ha hc⟩
 by_cases hbc:b=c
 ·rw[←hbc] at hc
  exact⟨B,C,A,h.swap.flip,Ct.fiberSame hb hc⟩
 exact(h.noDistinct ha hb hc hab hac hbc).elim
lemma Trio.fiberSmall(h:Trio A B C) (he:A.fiber=B.fiber):
  (A.fiber A.x).Finite∧(A.fiber A.x).ncard<=2 ∧
  (A.fiber≠C.fiber->(A.fiber A.x).ncard<=1):=by
 have ha:=A.selfFiber
 by_cases hs:∀b∈A.fiber A.x,b=τ A.x
 ·have hs':A.fiber A.x={τ A.x}:=Set.eq_singleton_iff_unique_mem.mpr ⟨ha,hs⟩
  rw[hs']
  simp
 push Not at hs
 obtain⟨b,hb,hb'⟩:=hs
 have hb₁:b∈B.fiber A.x:=he ▸ hb
 obtain⟨c,hc⟩:=C.fiberNe A.fresh
 have he':A.fiber=C.fiber:=by
  by_cases h₁:τ A.x=c
  ·exact Ct.fiberSame (h₁ ▸ ha) hc
  by_cases h₂:b=c
  ·exact Ct.fiberSame (h₂ ▸ hb) hc
  exact(h.noDistinct ha hb₁ hc hb'.symm h₁ h₂).elim
 have hs:A.fiber A.x={τ A.x,b}:=by
  ext d
  simp
  refine⟨fun hd=>?_,fun hd=>hd.elim (fun h=>h.symm ▸ ha) (fun h=>h.symm ▸ hb)⟩
  by_contra! hne
  exact h.noDistinct ha hb₁ (he' ▸ hd) hb'.symm hne.1.symm hne.2.symm
 rw[hs,Set.ncard_pair hb'.symm]
 exact⟨(Set.finite_singleton _).insert _,le_rfl,fun hn=>(hn he').elim⟩
lemma Trio.smallCurve(h:Trio A B C)(he:A.fiber=B.fiber):
  A.isCurve∧A.degree<=2∧(A.fiber≠C.fiber->A.degree=1):=by
 let⟨hf,hn,h₁⟩:=h.fiberSmall he
 have ha:=Ct.curveOfFin hf
 rw[Ct.degree_eq ha] at hn h₁
 exact⟨ha,hn,fun h=>le_antisymm (h₁ h) (Ct.posDeg ha)⟩
end
section
variable{S:Fset L}{τ:L ≃+* L}{u:L}
 {A B C:Ct S τ u}{f g:L ≃+* L}{x y v w:L}
def ct(S:Fset L)(τ:L ≃+* L)(u:L):Fset L:=insert u (insert (τ u) S)
omit [CharZero L] in
lemma ctBas(S:Fset L)(τ:L ≃+* L)(u:L):S⊆ct S τ u:=(subset_insert _ _).trans (subset_insert _ _)
lemma Link.freshOver(h:Link A B C):¬Anc (ct S τ A.x) B.x:=by
 intro ha
 exact h.free.fresh (ancOfMem (memUnR _ B.xmem)) B.fresh (ha.mono (insert_subset (memUnR _ A.xmem)
   (insert_subset (memUnR _ A.wmem) subUnL)))
omit [CharZero L] in
lemma sndCtr(hit:(x-u)*(w-v)=1):v=w-(x-u)⁻¹:=by grind
omit [CharZero L] in
lemma sndPt(hit:(x-u)*(w-v)=1):w=v+(x-u)⁻¹:=by grind
lemma Ct.sndAnc(h:Anc (ct S τ u) A.x):Anc (ct S τ u) (τ A.x):=by
 rw[sndPt A.hit]
 exact IsAlgebraic.add (ancOfMem (mem_insert_of_mem (mem_insert_self _ _))) (IsAlgebraic.inv (IsAlgebraic.sub h (ancOfMem (mem_insert_self _ _))))
lemma Trio.overCt (h : Trio A B C) (hb : B.isCurve) :
    Transcendental (fieldOf S)⟮A.x,τ A.x⟯ u := by
  intro hu
  have hu' := (ancExtensionTwo (S := S) _ _ _).mpr hu
  have hx : Anc (ct S τ A.x) A.x := ancOfMem (mem_insert_self _ _)
  have hv : Anc (ct S τ A.x) (τ u) := by
    rw [sndCtr A.hit]
    exact IsAlgebraic.sub (ancOfMem (mem_insert_of_mem (mem_insert_self _ _))) (IsAlgebraic.inv (IsAlgebraic.sub hx hu'))
  apply h.ab.freshOver
  apply (Ct.atCtr hb h.fresh).transfer
  intro x hm
  rcases mem_insert.mp hm with rfl | hm
  · exact hu'
  rcases mem_insert.mp hm with rfl | hm
  · exact hv
  · exact ancOfMem (ctBas _ _ _ hm)
lemma Trio.curveIfAlgebraic(h:Trio A B C) (ha:A.isCurve)
  (hc:Anc (ct S τ u) C.x):C.isCurve:=by
 by_contra hn
 have hh:=h.ac.reverse.freshOver
 have hl:dim (insert A.x (ct S τ C.x))=dim S+3:=by
  rw[dimInsert hh,ct,insert_comm,dimInsert hn,dimInsert C.fresh]
 have hcov:Cov (insert A.x (ct S τ C.x)) (ct S τ u):=by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  ·exact Ct.atCtr ha h.fresh
  rcases mem_insert.mp hx with rfl | hx
  ·exact hc
  rcases mem_insert.mp hx with rfl | hx
  ·exact Ct.sndAnc hc
  ·exact ancOfMem (ctBas _ _ _ hx)
 have h₁:=(dimLe hcov).trans ((by
  have hi (x:L)(X:Fset L):dim (insert x X)<=dim X+1:=by
   by_cases h:Anc X x
   ·rw[dimInsertOfAnc h];omega
   ·exact(dimInsert h).le
  exact(hi u (insert (τ u) S)).trans (Nat.add_le_add_right (hi (τ u) S) 1)))
 omega
structure FixCtr(S:Fset L)(τ:L ≃+* L)(u:L)(f:L ≃+* L):Prop where
 fix:Fixes S f
 first:f u=u
 second:f (τ u)=τ u
section
variable(h:FixCtr S τ u f)
include h
lemma FixCtr.trans(h':FixCtr S τ u g):FixCtr S τ u (f.trans g):=⟨h.fix.trans h'.fix,(congrArg g h.first).trans h'.first,
  (congrArg g h.second).trans h'.second⟩
lemma FixCtr.image:(ct S τ u).image f=ct S τ u:=by simp[ct,image_insert,h.first,h.second,h.fix.image]
lemma FixCtr.carries (ha:Anc (ct S τ u) x):
  Anc (ct S τ u) (f x):=by
 have he:=ha.map f
 rwa[h.image] at he
lemma FixCtr.hit(A:Ct S τ u):
  (f A.x-u)*(f (τ A.x)-τ u)=1:=by
 have he:=congrArg f A.hit
 rwa[map_mul,map_sub,map_sub,h.first,h.second,map_one] at he
lemma FixCtr.sndImg(he:f A.x=B.x):
  f (τ A.x)=τ B.x:=by
 have hh:=h.hit A
 rw[he] at hh
 exact(sndPt hh).trans (sndPt B.hit).symm
end
def transportD(f:L ≃+* L)(D:Derivation ℚ L L):Derivation ℚ L L:=by
 let d:L →ₗ[ℚ] L:=(f.toAddMonoidHom.comp
  (D.toLinearMap.toAddMonoidHom.comp f.symm.toAddMonoidHom)).toRatLinearMap
 refine⟨d,?_,?_⟩
 ·change f (D (f.symm 1))=0
  rw[map_one,D.map_one_eq_zero,map_zero]
 ·intro x y
  change f (D (f.symm (x*y)))=x•f (D (f.symm y))+y•f (D (f.symm x))
  rw[map_mul,D.leibniz,smEqMul,smEqMul,map_add,map_mul,map_mul,
   f.apply_symm_apply,f.apply_symm_apply]
  rfl
lemma transportDApply(f:L ≃+* L)(D:Derivation ℚ L L)(x:L):
  transportD f D (f x)=f (D x):=by
 change f (D (f.symm (f x)))=_
 rw[f.symm_apply_apply]
lemma fixTan(D:Derivation ℚ L L)(hx:D x=0)(hw:D w=0)
  (hu:(x-u)*(w-v)=1):D u+(x-u)^2*D v=0:=by
 have he:=congrArg D hu
 rw[D.leibniz,map_sub,map_sub,hx,hw,D.map_one_eq_zero,smEqMul,smEqMul] at he
 linear_combination -(x-u)*he-D u*hu
lemma fixCtr(D:Derivation ℚ L L){w':L}
  (hx:D x=0)(hw:D w=0)(hy:D y=0)(hw':D w'=0)
  (hu:(x-u)*(w-v)=1)(hu':(y-u)*(w'-v)=1)(hne:x≠y):
  D u=0∧D v=0:=by
 have ha:=fixTan D hx hw hu
 have he:(x-y)*(x+y-(u+u))*D v=0:=by linear_combination ha-(fixTan D hy hw' hu')
 by_cases hv:D v=0
 ·rw[hv,mul_zero,add_zero] at ha
  exact⟨ha,hv⟩
 have he':=(mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hv)).resolve_left
  (sub_ne_zero.mpr hne)
 have he'':=congrArg D he'
 rw[map_sub,map_add,map_add,hx,hy,map_zero] at he''
 have hy':D u=0:=by
  have hh:(2:L)*D u=0:=by linear_combination -he''
  exact(mul_eq_zero.mp hh).resolve_left (by norm_num)
 rw[hy',zero_add] at ha
 exact False.elim ((mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul_eq_one hu)) hv) ha)
variable{D E:Derivation ℚ L L}
lemma agreesCurve(ha:A.isCurve)(hD:Kills D S)(hE:Kills E S)
  (he:D A.x=E A.x):D (τ A.x)=E (τ A.x):=by
 apply derivEqOfAnc D E _ ha
 intro x hx
 rcases mem_insert.mp hx with rfl | hx
 ·exact he
 ·exact hD.same hE _ hx
lemma Link.agreesCtr(h:Link A B C) (ha:A.isCurve) (hb:B.isCurve)
  (hD:Kills D S) (hE:Kills E S) (he:D A.x=E A.x) (he':D B.x=E B.x):
  EqualOn D E (ct S τ u):=by
 obtain⟨hu,hv⟩:=fixCtr (D-E) (sub_eq_zero.mpr he)
  (sub_eq_zero.mpr (agreesCurve ha hD hE he)) (sub_eq_zero.mpr he')
  (sub_eq_zero.mpr (agreesCurve hb hD hE he')) A.hit B.hit h.ne
 intro x hx
 rcases mem_insert.mp hx with rfl | hx
 ·exact sub_eq_zero.mp hu
 rcases mem_insert.mp hx with rfl | hx
 ·exact sub_eq_zero.mp hv
 ·exact hD.same hE _ hx
lemma Kills.ofTwo{D:Derivation ℚ L L}(h:Kills D S)(hu:D u=0)
  (hv:D (τ u)=0):Kills D (ct S τ u):=by
 intro x hx
 rcases mem_insert.mp hx with rfl | hx
 ·exact hu
 rcases mem_insert.mp hx with rfl | hx
 ·exact hv
 ·exact h x hx
lemma Trio.collision{P Q R:Ct S τ u} (h:Trio A B C) (h':Trio P Q R)
  (ha:A.isCurve) (hb:B.isCurve) (hf:FixCtr S τ u f)
  (hp:f P.x=A.x) (hq:f Q.x=B.x) (hr:f R.x≠C.x)
  (hs:f P.spd=A.spd) (hs':f Q.spd=B.spd):
  f R.x+C.x=u+u∧¬Anc (ct S τ u) R.x:=by
 let⟨D,_,_,hd,hd₁,hd₂⟩:=h.ab.vary
 let⟨D',_,_,hd',h₁,h₂⟩:=h'.ab.vary
 let E:=transportD f D'
 have hk:Kills D S:=fun x hx=>hd x (C.constants (inFldOf hx))
 have he:EqualOn D E (ct S τ u):=by
  refine h.ab.agreesCtr ha hb hk (by
   intro x hx
   have he:=transportDApply f D' x
   rw[hf.fix.on x hx,hd' _ (R.constants (inFldOf hx)),map_zero] at he
   exact he) ?_ ?_
  ·rw[hd₁,←hp,show E (f P.x)=f (D' P.x) from transportDApply f D' _,h₁,hs]
  ·rw[hd₂,←hq,show E (f Q.x)=f (D' Q.x) from transportDApply f D' _,h₂,map_neg,hs']
 have hn:D u=0->D (τ u)=0->False:=by
  intro hu hv
  exact A.mvng (hd₁.symm.trans (derivZeroOfAnc D (hk.ofTwo hu hv) (Ct.atCtr ha h.fresh)))
 have hc:=hd _ C.xIn
 have hw:=hd _ C.wIn
 have hcx:E (f R.x)=0:=by
  rw[show E (f R.x)=f (D' R.x) from transportDApply f D' _,hd' _ R.xIn,map_zero]
 have hcw:E (f (τ R.x))=0:=by
  rw[show E (f (τ R.x))=f (D' (τ R.x)) from transportDApply f D' _,hd' _ R.wIn,map_zero]
 constructor
 ·have h₃:=fixTan D hc hw C.hit
  have h₄:=fixTan E hcx hcw (hf.hit R)
  rw[←he u (mem_insert_self _ _),←he (τ u) (mem_insert_of_mem (mem_insert_self _ _))] at h₄
  by_cases hv:D (τ u)=0
  ·rw[hv,mul_zero,add_zero] at h₃
   exact(hn h₃ hv).elim
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp (by
   linear_combination h₄-h₃)).resolve_right hv)).resolve_left
   (sub_ne_zero.mpr hr))
 ·intro hm
  let⟨hu,hv⟩:=fixCtr D ((derivEqOfAnc D E he (hf.carries hm)).trans hcx) ((derivEqOfAnc D E he (hf.carries (Ct.sndAnc hm))).trans hcw) hc hw (hf.hit R) C.hit hr
  exact hn hu hv
end
end RC
end

end
