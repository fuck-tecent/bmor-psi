import Conjectures.Cuts.Refutea161d96f049cc6cfb30c85c2.Part003

section
section
namespace GS
open scoped BigOperators Pointwise
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G]
section Finite
variable[Fintype G]
theorem ta (A:Finset G)(t:G):
   (Finset.univ.filter (fun x:G=>x-t∈A)).card=A.card:=by
 have Ht:Finset.univ.filter (fun x:G=>x-t∈A)=
     A.image (fun a=>a+t):=by
   ext x
   simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
   constructor
   · intro hx
     exact ⟨x-t,hx,sub_add_cancel x t⟩
   · rintro ⟨a,ha,rfl⟩
     simpa using ha
 rw [Ht]
 exact Finset.card_image_of_injective _ (fun a b h=>add_right_cancel h)
theorem srC(A T:Finset G):
  (∑x:G,rC A T x)=A.card*T.card:=by
 classical
 calc
  (∑x:G,rC A T x)=
    ∑x:G,∑t∈T,if x-t∈A then(1:ℕ) else 0:=by
   simp only[rC,Finset.card_eq_sum_ones,Finset.sum_filter]
  _=∑t∈T,∑x:G,if x-t∈A then(1:ℕ) else 0:=
   Finset.sum_comm
  _=∑_t∈T,A.card:=by
   apply Finset.sum_congr rfl
   intro t ht
   rw[←Finset.sum_filter]
   simpa using ta A t
  _=A.card*T.card:=by simp[Nat.mul_comm]
end Finite
end GS
end
section
namespace GS.Integration
open scoped Pointwise
open Filter Topology
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
noncomputable def rT (A T:Finset G)(M:ℝ):Finset G:=by
 classical
 exact Finset.univ.filter (fun x=>M<(rC A T x:ℝ))
theorem Ta(A T:Finset G)(M:ℝ)(x:G):
  x∈rT A T M↔M<(rC A T x:ℝ):=by
 classical
 simp[rT]
end GS.Integration
end
section
namespace GS.RG
open scoped BigOperators Pointwise
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def oS (T D:Finset G)(u:G):Finset G:=
 T.filter (fun t=>t-u∈D)
abbrev IA(D:Finset G)(x t q:G):Prop:=
 t+q-x∈D
theorem ic{G:Type*}[AddCommGroup G](D:Finset G)(x t q:G):
  IA D x t q↔IA D x q t:=by
 simp[IA,add_comm]
theorem sco(A T D:Finset G):
  (∑u∈A,(oS T D u).card)=
   ∑t∈T,rC A D t:=by
 classical
 calc
  _=∑u∈A,∑t∈T,if t-u∈D then(1:ℕ) else 0:=by
   simp only[oS,Finset.card_eq_sum_ones,Finset.sum_filter]
  _=∑t∈T,∑u∈A,if t-u∈D then(1:ℕ) else 0:=
   Finset.sum_comm
  _=∑t∈T,rC D A t:=by
   simp only[rC,Finset.card_eq_sum_ones,Finset.sum_filter]
  _=_:=by
   apply Finset.sum_congr rfl
   intro t Ht
   exact rp D A t
theorem SU{A T D:Finset G}{K:ℕ}
  (hK:∀ t∈T,rC A D t<=K):
  (∑u∈A,(oS T D u).card)<=T.card*K:=by
 rw[sco]
 calc
  _<=∑_t∈T,K:=Finset.sum_le_sum hK
  _=_:=by simp
variable[Fintype G]
def lT (A T D:Finset G):Finset G:=
 Finset.univ.filter (fun x=>
  ∃ t∈T,x-t∈A/\IA D x t t)
def lC (A T D:Finset G):Finset G:=
 T.biUnion (fun t=>
  (D.filter (fun d=>t-d∈A)).image (fun d=>t+t-d))
theorem LP (A T D:Finset G):
   lT A T D⊆lC A T D:=by
 intro x hx
 rcases (Finset.mem_filter.mp hx).2 with ⟨t,ht,Hx,hal⟩
 apply Finset.mem_biUnion.mpr
 refine ⟨t,ht,Finset.mem_image.mpr ?_⟩
 refine ⟨t+t-x,Finset.mem_filter.mpr ⟨hal,?_⟩,?_⟩
 · have heq:t - (t+t-x)=x-t:=by abel
   rwa [heq]
 · abel
theorem clT {A T D:Finset G}{K:ℕ}
  (hK:∀ t∈T,rC A D t<=K):
  (lT A T D).card<=T.card*K:=by
 calc
  _<=(lC A T D).card:=Finset.card_le_card (LP A T D)
  _<=∑t∈T,
    ((D.filter (fun d=>t-d∈A)).image (fun d=>t+t-d)).card:=
   Finset.card_biUnion_le
  _<=∑t∈T,rC A D t:=by
   apply Finset.sum_le_sum
   intro t Ht
   exact Finset.card_image_le
  _<=∑_t∈T,K:=Finset.sum_le_sum hK
  _=_:=by simp
def cu (A T:Finset G)(d₁ d₂:G):Finset G:=
 T.filter (fun q=>q-d₁∈A/\q-d₂∈A)
def wT (A T D:Finset G):Finset G:=
 Finset.univ.filter (fun x=>
  ∃ q∈T,x-q∈A/\
   ∃ tt1∈T,x-tt1∈A/\
    ∃ T2∈T,x-T2∈A/\tt1≠T2/\
     IA D x tt1 q/\IA D x T2 q)
def wC (A T D:Finset G):Finset G:=
 A.biUnion (fun v=>
  (oS T D v).biUnion (fun t=>
   (D.erase (t-v)).biUnion (fun d=>
    (cu A T (t-v) d).image (fun q=>v+q))))
theorem Wc (A T D:Finset G):
   wT A T D⊆wC A T D:=by
 intro x hx
 rcases (Finset.mem_filter.mp hx).2 with
   ⟨q,hq,Hx,tt1,Ht,HX,T2,HT,hH2,HN,h₁,h₂⟩
 let v:=x-q
 have hv:v∈A:=Hx
 have hh1:tt1-v∈D:=by
   have heq:tt1-v=tt1+q-x:=by dsimp [v];abel
   rw [heq]
   exact h₁
 have hh2:T2-v∈D:=by
   have heq:T2-v=T2+q-x:=by dsimp [v];abel
   rw [heq]
   exact h₂
 have Hn:T2-v≠tt1-v:=by
   intro heq
   apply HN
   have had:=congrArg (fun z:G=>z+v) heq.symm
   simpa only [sub_add_cancel] using had
 apply Finset.mem_biUnion.mpr
 refine ⟨v,hv,Finset.mem_biUnion.mpr ?_⟩
 refine ⟨tt1,Finset.mem_filter.mpr ⟨Ht,hh1⟩,Finset.mem_biUnion.mpr ?_⟩
 refine ⟨T2-v,Finset.mem_erase.mpr ⟨Hn,hh2⟩,Finset.mem_image.mpr ?_⟩
 refine ⟨q,Finset.mem_filter.mpr ⟨hq,?_⟩,?_⟩
 · constructor
   · have heq:q - (tt1-v)=x-tt1:=by dsimp [v];abel
     rwa [heq]
   · have heq:q - (T2-v)=x-T2:=by dsimp [v];abel
     rwa [heq]
 · dsimp [v]
   exact sub_add_cancel x q
theorem we {A T D:Finset G} {K J:ℕ}
  (hK:∀ t∈T,rC A D t<=K)
  (hJ:∀ d₁∈D,∀ d₂∈D,d₁≠d₂->(cu A T d₁ d₂).card<=J):
  (wT A T D).card<=(T.card*K)*(D.card*J):=by
 apply (Finset.card_le_card (Wc A T D)).trans
 apply Finset.card_biUnion_le.trans
 apply le_trans _ (Nat.mul_le_mul_right (D.card*J) (SU hK))
 rw [Finset.sum_mul]
 apply Finset.sum_le_sum
 intro v _
 apply Finset.card_biUnion_le_card_mul
 intro t ht
 apply (Finset.card_biUnion_le_card_mul _ _ J ?_).trans (Nat.mul_le_mul_right _ Finset.card_erase_le)
 intro d hd
 obtain ⟨Hn,hd⟩:=Finset.mem_erase.mp hd
 exact Finset.card_image_le.trans (hJ _ (Finset.mem_filter.mp ht).2 _ hd Hn.symm)
theorem nm {A T D:Finset G}{x t:G}
  (hx:x∉lT A T D)(ht:t∈T)(Hx:x-t∈A):
  ¬ IA D x t t:=by
 intro h
 apply hx
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht,Hx,h⟩
theorem uo
  {A T D:Finset G}{x q tt1 T2:G}
  (hx:x∉wT A T D)
  (hq:q∈T)(Hx:x-q∈A)
  (Ht:tt1∈T)(HX:x-tt1∈A)
  (HT:T2∈T)(hh2:x-T2∈A)
  (h₁:IA D x tt1 q)(h₂:IA D x T2 q):
  tt1=T2:=by
 by_contra Hn
 apply hx
 exact Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,q,hq,Hx,tt1,Ht,HX,
   T2,HT,hh2,Hn,h₁,h₂⟩
theorem Ba {A T D:Finset G} {K J:ℕ}
  (hK:∀ t∈T,rC A D t<=K)
  (hJ:∀ d₁∈D,∀ d₂∈D,d₁≠d₂->
   (cu A T d₁ d₂).card<=J):
  (lT A T D∪wT A T D).card<=
   (T.card*K)*(1+D.card*J):=by
 calc
  _<=(lT A T D).card+(wT A T D).card:=
   Finset.card_union_le _ _
  _<=T.card*K+(T.card*K)*(D.card*J):=
   Nat.add_le_add (clT hK) (we hK hJ)
  _=_:=by ring
end GS.RG
end
section
namespace GS.SP
open scoped BigOperators Pointwise Classical
universe u v w
section La
variable{α:Type u}[DecidableEq α]
theorem ba (T:Finset α)(θ:ℝ)
  (f g:Finset α->ℝ):
  bm T θ (fun S=>f S+g S)=
   bm T θ f+bm T θ g:=by
 simp only [bm,mul_add,Finset.sum_add_distrib]
end La
end GS.SP
end
section
namespace GS.RM
open scoped BigOperators Pointwise Classical
open GS.SP
universe u v w
section Sx
variable{α:Type u}{ι:Type v}[DecidableEq α]
noncomputable def sD(I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(θ:ℝ)(B:Finset α):ℝ:=by
 classical
 exact∑i∈I,if B⊆support i then weight i*θ^(support i \ B).card else 0
noncomputable def sE(I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(θ:ℝ)(W:Finset α):ℝ:=
 ∑i∈I,weight i*θ^(support i \ W).card
theorem sX (I:Finset ι)
  (support:ι->Finset α) (weight:ι->ℝ) {θ:ℝ}
  (Ht:0<=θ) (hw:∀ i∈I,0<=weight i) (W:Finset α):
  sE I support weight θ W<=
   ∑ B∈W.powerset,sD I support weight θ B:=by
 classical
 unfold sE sD
 rw [Finset.sum_comm]
 apply Finset.sum_le_sum
 intro i hi
 have hme:support i∩W∈W.powerset:=
  Finset.mem_powerset.mpr Finset.inter_subset_right
 have hn (B:Finset α) (_:B∈W.powerset):
   0<=(if B⊆support i then weight i*θ^(support i \ B).card else 0):=by
  split_ifs
  · exact mul_nonneg (hw i hi) (pow_nonneg Ht _)
  · exact le_rfl
 simpa only [if_pos Finset.inter_subset_left,Finset.sdiff_inter_self_left] using
  (Finset.single_le_sum
   (f:=fun B:Finset α=>
    if B⊆support i then weight i*θ^(support i \ B).card else 0) hn hme)
theorem sx (I:Finset ι)
  (support:ι->Finset α)(weight:ι->ℝ){θ:ℝ}
  (Ht:0<=θ)(hw:∀ i∈I,0<=weight i)
  (W:Finset α)(μ:ℕ->ℝ)
  (Hu:∀ B∈W.powerset,sD I support weight θ B<=μ B.card):
  sE I support weight θ W<=
   ∑j∈Finset.range (W.card+1),(W.card.choose j:ℝ)*μ j:=by
 calc
  sE I support weight θ W<=
    ∑B∈W.powerset,sD I support weight θ B:=
   sX I support weight Ht hw W
  _<=∑B∈W.powerset,μ B.card:=Finset.sum_le_sum Hu
  _=∑j∈Finset.range (W.card+1),(W.card.choose j:ℝ)*μ j:=by
   rw [Finset.sum_powerset]
   apply Finset.sum_congr rfl
   intro j _
   rw [Finset.sum_powersetCard]
   simp [nsmul_eq_mul]
theorem SX (I:Finset ι)
  (support:ι->Finset α) (weight:ι->ℝ) {θ:ℝ}
  (Ht:0<=θ) (hw:∀ i∈I,0<=weight i)
  (W:Finset α) (N:ℕ) (Hw:W.card<=N) (μ:ℕ->ℝ)
  (Hu:∀ j,0<=μ j)
  (HU:∀ B,sD I support weight θ B<=μ B.card):
  sE I support weight θ W<=
   ∑ j∈Finset.range (N+1),(N.choose j:ℝ)*μ j:=by
 calc
  sE I support weight θ W<=
    ∑ j∈Finset.range (W.card+1),(W.card.choose j:ℝ)*μ j:=
   sx I support weight Ht hw W μ (fun B _=>HU B)
  _<=∑ j∈Finset.range (W.card+1),(N.choose j:ℝ)*μ j:=by
   apply Finset.sum_le_sum
   intro j _
   apply mul_le_mul_of_nonneg_right _ (Hu j)
   exact_mod_cast Nat.choose_le_choose j Hw
  _<=∑ j∈Finset.range (N+1),(N.choose j:ℝ)*μ j:=by
   apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ Hw))
   intro j _ _
   exact mul_nonneg (Nat.cast_nonneg _) (Hu j)
theorem scp(I:Finset ι)
   (support:ι->Finset α)(weight:ι->ℝ)(W S:Finset α)(q:ℕ):
   (if W⊆S then(cS I support weight S)^(q+1) else 0)=
     ∑i∈I,weight i*
       (if W∪support i⊆S then(cS I support weight S)^q else 0):=by
 classical
 by_cases hW:W⊆S
 · rw[if_pos hW]
   simp only[Finset.union_subset_iff,hW,true_and,pow_succ]
   simp only[cS]
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro i _
   by_cases hi:support i⊆S<;>simp[hi,mul_comm]
 · simp[hW,Finset.union_subset_iff]
theorem BE (T:Finset α)
  (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
  (IT:∀ i∈I,support i⊆T) {θ K:ℝ}
  (Ht:0<=θ) (hK:0<=K) (hw:∀ i∈I,0<=weight i)
  (L q:ℕ) (hsi:∀ i∈I,(support i).card<=L)
  (hext:∀ W:Finset α,W.card<=L*q->sE I support weight θ W<=K):
  bm T θ (fun S=>(cS I support weight S)^q)<=K^q:=by
 classical
 let X:=cS I support weight
 suffices bound:∀ z (W:Finset α),W⊆T->W.card+L*z<=L*q->
   bm T θ (fun S=>if W⊆S then X S^z else 0)<=θ^W.card*K^z by
  simpa [X] using bound q ∅ (Finset.empty_subset T) (by simp)
 intro z
 induction z with
 | zero=>intro W hW _;simp [Bs hW θ]
 | succ z ih=>
  intro W hW Hr
  simp_rw [X,scp,bs,BM]
  calc
   _<=∑ i∈I,weight i*(θ^(W∪support i).card*K^z):=by
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    apply ih _ (Finset.union_subset hW (IT i hi))
    rw [Nat.mul_succ] at Hr
    have:=Finset.card_union_le W (support i)
    have:=hsi i hi
    omega
   _=θ^W.card*sE I support weight θ W*K^z:=by
    simp only [sE,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.union_comm,← Finset.card_sdiff_add_card,pow_add]
    ring
   _<=θ^W.card*K^(z+1):=by
    rw [pow_succ',← mul_assoc]
    gcongr
    exact hext W (by omega)
theorem Rl (T:Finset α)
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (IT:∀ i∈I,support i⊆T) {θ:ℝ} (Ht:0<=θ)
   (hw:∀ i∈I,0<=weight i) (L q:ℕ) (hq:1<=q)
   (hsi:∀ i∈I,(support i).card<=L) (μ:ℕ->ℝ)
   (Hu:∀ j,0<=μ j) (Hr:∀ j,L<j->μ j=0)
   (HU:∀ B,sD I support weight θ B<=μ B.card):
   bm T θ (fun S=>(cS I support weight S)^q)<=
     (∑ j∈Finset.range (L+1),((L*q).choose j:ℝ)*μ j)^q:=by
 have Lq:L<=L*q:=by nlinarith
 have hsum:
     (∑ j∈Finset.range (L*q+1),((L*q).choose j:ℝ)*μ j)=
       ∑ j∈Finset.range (L+1),((L*q).choose j:ℝ)*μ j:=by
   symm
   apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ Lq))
   intro j _ hj
   have Hj:L<j:=by
     have hn:¬j<L+1:=fun h=>hj (Finset.mem_range.mpr h)
     omega
   rw [Hr j Hj,mul_zero]
 refine BE T I support weight IT Ht ?_ hw L q hsi ?_
 · apply Finset.sum_nonneg
   intro j _
   exact mul_nonneg (Nat.cast_nonneg _) (Hu j)
 · intro W hW
   rw [← hsum]
   exact SX I support weight Ht hw W (L*q)
     hW μ Hu HU
end Sx
end GS.RM
end
section
namespace GS.DS
open scoped BigOperators
universe u v w
theorem cSn{α:Type u}{ι:Type v}
  (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)
  (hw:∀ i∈I,0<=weight i)(B:Finset α):
  0<=cS I support weight B:=by
 classical
 apply Finset.sum_nonneg
 intro i hi
 split_ifs<;>simp_all
end GS.DS
end
section
namespace GS.CM
open scoped BigOperators Pointwise
universe u v
section Additive
variable{G:Type u}[AddCommGroup G][DecidableEq G]
theorem ni
  {A B:Finset G} {J:ℕ} (hAB:A⊆B)
  (hB:NB B J):NB A J:=by
 intro d hd
 apply le_trans (Finset.card_le_card ?_) (hB d hd)
 intro a ha
 rcases Finset.mem_filter.mp ha with ⟨haA,hhA⟩
 exact Finset.mem_filter.mpr ⟨hAB haA,hAB hhA⟩
section Finite
variable[Fintype G]
theorem mX {G:Type*}[AddCommGroup G][DecidableEq G]
  {A D:Finset G}{b:ℕ}(h:Ml A D 6 b):
  ∃ E:Finset G,E⊆A/\E.card<=b/\
   ∀ x:G,rC (A \ E) D x<=5:=by
 rcases h with ⟨E,hEA,HB,hE⟩
 exact ⟨E,hEA,HB,fun x=>Nat.le_of_lt_succ (hE x)⟩
theorem ctc
   {A:Finset G} {J:ℕ} (hA:NB A J)
   {s t:G} (Ht:s≠t):
   (Finset.univ.filter (fun x:G=>x - s∈A/\x - t∈A)).card<=J:=by
 classical
 let sources:=Finset.univ.filter (fun x:G=>x - s∈A/\x - t∈A)
 let Im:=A.filter (fun a=>a+(s - t)∈A)
 have Hr:sources.card<=Im.card:=by
   apply Finset.card_le_card_of_injOn (fun x:G=>x - s)
   · intro x hx
     have Hx:=(Finset.mem_filter.mp hx).2
     apply Finset.mem_filter.mpr
     refine ⟨Hx.1,?_⟩
     have heq:(x - s)+(s - t)=x - t:=by abel
     rw [heq]
     exact Hx.2
   · intro x hx y hy HX
     have heq:=congrArg (fun z:G=>z+s) HX
     simpa only [sub_add_cancel] using heq
 exact le_trans Hr (hA (s - t) (sub_ne_zero.mpr Ht))
theorem Fc
  {A:Finset G} {J:ℕ} (hA:NB A J)
  (T:Finset G) {s t:G} (Ht:s≠t):
  (T.filter (fun x=>x - s∈A/\x - t∈A)).card<=J:=by
 apply le_trans (Finset.card_le_card ?_) (ctc hA Ht)
 intro x hx
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,(Finset.mem_filter.mp hx).2⟩
end Finite
end Additive
end GS.CM
end
section
namespace GS.RS
open scoped BigOperators Pointwise
section ND
variable{V ι:Type*}[DecidableEq V][DecidableEq ι]
theorem NC {ι:Type*}[DecidableEq ι]
   (I:Finset ι)(support:ι->Finset V)(d:ℕ)(θ:ℝ)
   (HR:∀ i∈I,(support i).card=d)(Ht:θ≠0)
   (B:Finset V):
   RM.sD I support (fun _=>(θ^d)⁻¹) θ B=
     (θ^B.card)⁻¹*((I.filter (fun i=>B⊆support i)).card:ℝ):=by
 classical
 unfold RM.sD
 have HT (i:ι)(hi:i∈I):
     (if B⊆support i then (θ^d)⁻¹*θ^(support i \ B).card else 0)=
       (if B⊆support i then (θ^B.card)⁻¹ else 0):=by
   by_cases hB:B⊆support i
   · simp only [if_pos hB]
     have Hr:B.card+(support i \ B).card=d:=by
       rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card hB,HR i hi]
     have hp:θ^d=θ^B.card*θ^(support i \ B).card:=by
       rw [←pow_add,Hr]
     rw [hp]
     have h₁:θ^B.card≠0:=pow_ne_zero _ Ht
     have h₂:θ^(support i \ B).card≠0:=pow_ne_zero _ Ht
     field_simp
   · simp only [if_neg hB]
 calc
   _=∑i∈I,if B⊆support i then (θ^B.card)⁻¹ else 0:=
     Finset.sum_congr rfl HT
   _=∑_i∈I.filter (fun i=>B⊆support i),(θ^B.card)⁻¹:=by
     rw [Finset.sum_filter]
   _=((I.filter (fun i=>B⊆support i)).card:ℝ)*(θ^B.card)⁻¹:=by
     simp [nsmul_eq_mul]
   _=_:=mul_comm _ _
end ND
section CW
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def lR (X:Finset G)(rW:G->Finset (Finset G)):
  Finset (G × Finset G):=
 X.biUnion (fun x=>(rW x).image (fun Q=>(x,Q)))
theorem ML {G:Type*}[AddCommGroup G][DecidableEq G]{X:Finset G}{rW:G->Finset (Finset G)}
   {x:G}{Q:Finset G}:
   (x,Q)∈lR X rW↔x∈X/\Q∈rW x:=by
 constructor
 · intro h
   rcases Finset.mem_biUnion.mp h with ⟨y,hy,hQ⟩
   rcases Finset.mem_image.mp hQ with ⟨R,hR,heq⟩
   cases heq
   exact ⟨hy,hR⟩
 · rintro ⟨hx,hQ⟩
   exact Finset.mem_biUnion.mpr ⟨x,hx,
     Finset.mem_image.mpr ⟨Q,hQ,rfl⟩⟩
theorem cR {G:Type*}[AddCommGroup G][DecidableEq G](X:Finset G)(rW:G->Finset (Finset G)):
  (lR X rW).card=∑x∈X,(rW x).card:=by
 have Hj:(X:Set G).PairwiseDisjoint
   (fun x=>(rW x).image (fun Q=>(x,Q))):=by
  intro x Hx y _hy HY
  apply Finset.disjoint_left.mpr
  intro p HX Hy
  rcases Finset.mem_image.mp HX with ⟨Q,_hQ,Hq⟩
  rcases Finset.mem_image.mp Hy with ⟨R,_hR,Hr⟩
  exact HY (congrArg Prod.fst (Hq.trans Hr.symm))
 rw [lR,Finset.card_biUnion Hj]
 apply Finset.sum_congr rfl
 intro x Hx
 exact Finset.card_image_of_injective _
  (fun Q R h=>(Prod.mk.inj h).2)
theorem Fl (X:Finset G)(rW:G->Finset (Finset G))
  (P:G × Finset G->Prop)[DecidablePred P]:
  (lR X rW).filter P=
   lR X (fun x=>(rW x).filter (fun Q=>P (x,Q))):=by
 ext ⟨x,Q⟩
 simp [ML,and_assoc]
def ch (X:Finset G)(W:G->Finset G)(d:ℕ):
  Finset (G × Finset G):=
 lR X (fun x=>(W x).powersetCard d)
theorem Mm{X:Finset G}{W:G->Finset G}
  {d:ℕ}{i:G × Finset G}:
  i∈ch X W d↔i.1∈X/\i.2⊆W i.1/\i.2.card=d:=by
 rcases i with⟨x,Q⟩
 simp[ch,ML]
theorem ccS{X:Finset G}{W:G->Finset G}{d M:ℕ}
  (hM:∀ x∈X,(W x).card=M):
  (ch X W d).card=X.card*M.choose d:=by
 rw[ch,cR]
 calc
  _=∑_x∈X,M.choose d:=by
   apply Finset.sum_congr rfl
   intro x hx
   rw[Finset.card_powersetCard,hM x hx]
  _=_:=by simp
theorem CE {G:Type*}[AddCommGroup G][DecidableEq G](W B:Finset G)(d:ℕ)(hBd:B.card<=d):
   ((W.powersetCard d).filter (fun Q=>B⊆Q)).card=
     if B⊆W then (W.card-B.card).choose (d-B.card) else 0:=by
 by_cases Hw:B⊆W
 · rw [if_pos Hw]
   exact Finset.card_filter_powersetCard_subset B W d Hw hBd
 · rw [if_neg Hw]
   apply Finset.card_eq_zero.mpr
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro Q hQ
   obtain ⟨Hq,BQ⟩:=Finset.mem_filter.mp hQ
   exact Hw (BQ.trans (Finset.mem_powersetCard.mp Hq).1)
theorem cx {X:Finset G}{W:G->Finset G}
  {d M:ℕ}(hM:∀ x∈X,(W x).card=M)
  (B:Finset G)(hBd:B.card<=d):
  ((ch X W d).filter (fun i=>B⊆i.2)).card=
   (X.filter (fun x=>B⊆W x)).card*(M-B.card).choose (d-B.card):=by
 rw [ch,Fl,cR]
 calc
  _=∑x∈X,if B⊆W x then (M-B.card).choose (d-B.card) else 0:=by
   apply Finset.sum_congr rfl
   intro x hx
   rw [CE (W x) B d hBd,hM x hx]
  _=∑_x∈X.filter (fun x=>B⊆W x),
    (M-B.card).choose (d-B.card):=by rw [Finset.sum_filter]
  _=_:=by simp
theorem cRC {A X B:Finset G}{W:G->Finset G}
   (hA:∀ x∈X,∀ t∈W x,x-t∈A){t:G}(ht:t∈B):
   (X.filter (fun x=>B⊆W x)).card<=A.card:=by
 apply Finset.card_le_card_of_injOn (fun x=>x-t)
 · intro x hx
   obtain ⟨Hx,Hw⟩:=Finset.mem_filter.mp hx
   exact hA x Hx t (Hw ht)
 · intro x _hx y Hy HX
   exact sub_left_inj.mp HX
theorem crc {A X B:Finset G}{W:G->Finset G}
  {J:ℕ}(hA:∀ x∈X,∀ t∈W x,x-t∈A)
  (hJ:∀ t q:G,t≠q->
   (X.filter (fun x=>x-t∈A/\x-q∈A)).card<=J)
  (hB:2<=B.card):
  (X.filter (fun x=>B⊆W x)).card<=J:=by
 obtain ⟨t,ht,q,hq,Ht⟩:=Finset.one_lt_card.mp (by omega:1<B.card)
 calc
  _<=(X.filter (fun x=>x-t∈A/\x-q∈A)).card:=by
   apply Finset.card_le_card
   intro x hx
   obtain ⟨Hx,Hw⟩:=Finset.mem_filter.mp hx
   exact Finset.mem_filter.mpr
    ⟨Hx,hA x Hx t (Hw ht),hA x Hx q (Hw hq)⟩
  _<=_:=hJ t q Ht
noncomputable def cB
  (a J M d NI:ℕ)(θ:ℝ)(j:ℕ):ℝ:=
 if j=0 then NI else
  if j<=d then (θ^j)⁻¹*
   (((if j=1 then a else J)*(M-j).choose (d-j):ℕ):ℝ)
  else 0
theorem cD(a J M d NI j:ℕ){θ:ℝ}
  (Ht:0<=θ):0<=cB a J M d NI θ j:=by
 unfold cB
 split_ifs<;>positivity
theorem cSD(a J M d NI j:ℕ)(θ:ℝ)
  (hj:d<j):cB a J M d NI θ j=0:=by
 simp[cB,show j≠0 by omega,show ¬ j<=d by omega]
theorem De [Fintype G]
   {A X:Finset G} {W:G->Finset G} {I:Finset (G × Finset G)}
   {d M J:ℕ} (hI:I⊆ch X W d)
   (hM:∀ x∈X,(W x).card=M)
   (hA:∀ x∈X,∀ t∈W x,x - t∈A)
   (hJ:CM.NB A J)
   (B:Finset G) {θ:ℝ} (Ht:0<θ):
   RM.sD I (fun i=>i.2) (fun _=>(θ^d)⁻¹) θ B<=
     cB A.card J M d I.card θ B.card:=by
 have hd (i) (hi:i∈I):i.2.card=d:=(Mm.mp (hI hi)).2.2
 rw [NC I _ d θ hd Ht.ne']
 by_cases h₀:B.card=0
 · simp [Finset.card_eq_zero.mp h₀,cB]
 by_cases hb:B.card<=d
 · simp only [cB,if_neg h₀,if_pos hb]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   apply Nat.cast_le.mpr
   apply (Finset.card_le_card (Finset.filter_subset_filter (fun i:G × Finset G=>B⊆i.2) hI)).trans
   rw [cx hM B hb]
   apply Nat.mul_le_mul_right
   split_ifs with h₁
   · obtain ⟨t,ht⟩:=Finset.card_pos.mp (by omega:0<B.card)
     exact cRC hA ht
   · exact crc hA
       (fun _ _ h=>CM.Fc hJ X h) (by omega)
 · have empty:I.filter (fun i=>B⊆i.2)=∅:=by
     apply Finset.eq_empty_iff_forall_notMem.mpr
     intro i hi
     obtain ⟨hi,hs⟩:=Finset.mem_filter.mp hi
     exact hb ((Finset.card_le_card hs).trans_eq (hd i hi))
   simp [empty,cB,h₀,hb]
end CW
end GS.RS
end
section
namespace GS.RS
open scoped BigOperators Pointwise
section AT
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def iS (x:G)(Q:Finset G):Finset G:=
 Q.image (fun t=>x-t)
theorem miS{x u:G}{Q:Finset G}:
  u∈iS x Q↔∃ t∈Q,x-t=u:=by
 simp[iS]
theorem mIS{x u:G}{Q:Finset G}:
   u∈iS x Q↔x-u∈Q:=by
 rw[miS]
 constructor
 · rintro⟨t,ht,rfl⟩
   simpa using ht
 · intro ht
   exact⟨x-u,ht,by simp⟩
theorem iI{x:G}{Q B:Finset G}:
  iS x Q⊆B↔∀ t∈Q,x-t∈B:=by
 exact Finset.image_subset_iff
theorem cI(x:G)(Q:Finset G):
  (iS x Q).card=Q.card:=by
 apply Finset.card_image_of_injective
 intro a b hab
 exact sub_right_inj.mp hab
def Fr (T D:Finset G)(x:G)(Q:Finset G):Finset G:=
 T.filter (fun v=>∃ t∈Q,v - (x-t)∈D)
theorem MF{T D Q:Finset G}{x v:G}:
  v∈Fr T D x Q↔
   v∈T/\∃ t∈Q,v -(x-t)∈D:=by
 simp[Fr]
theorem FB(T D:Finset G)(x:G)(Q:Finset G):
  Fr T D x Q⊆T:=by
 exact Finset.filter_subset _ _
theorem Fb (T D:Finset G)(x:G)(Q:Finset G):
  Fr T D x Q=
   Q.biUnion (fun t=>T.filter (fun v=>v - (x-t)∈D)):=by
 ext v
 simp only [MF,Finset.mem_biUnion,Finset.mem_filter]
 aesop
theorem cfS {T D Q:Finset G} {x:G} {R:ℝ}
  (hR:∀ t∈Q,((T.filter (fun v=>v - (x - t)∈D)).card:ℝ)<=R):
  ((Fr T D x Q).card:ℝ)<=(Q.card:ℝ)*R:=by
 rw [Fb]
 have Hr:=Finset.card_biUnion_le
  (s:=Q) (t:=fun t=>T.filter (fun v=>v - (x - t)∈D))
 have hcast:
   ((Q.biUnion (fun t=>T.filter (fun v=>v - (x - t)∈D))).card:ℝ)<=
    ∑ t∈Q,((T.filter (fun v=>v - (x - t)∈D)).card:ℝ):=by
  exact_mod_cast Hr
 calc
  _<=∑ t∈Q,((T.filter (fun v=>v - (x - t)∈D)).card:ℝ):=hcast
  _<=∑ _t∈Q,R:=Finset.sum_le_sum hR
  _=_:=by simp [nsmul_eq_mul]
theorem Mi
   {A E0 S D:Finset G}{u:G}(hu:u∈A):
   u∈pI A E0 S D↔
     u∈E0\/∃ s∈S,s-u∈D:=by
 constructor
 · intro h
   rcases Finset.mem_union.mp h with hE0 | hAS
   · exact Or.inl hE0
   · rcases Finset.mem_sub.mp (Finset.mem_inter.mp hAS).2 with
       ⟨s,hs,d,hd,heq⟩
     refine Or.inr ⟨s,hs,?_⟩
     have hsd:s-u=d:=by rw [←heq];abel
     simpa only [hsd] using hd
 · rintro (hE0 | ⟨s,hs,hsD⟩)
   · exact Finset.mem_union.mpr (Or.inl hE0)
   · apply Finset.mem_union.mpr
     apply Or.inr
     exact Finset.mem_inter.mpr
       ⟨hu,Finset.mem_sub.mpr ⟨s,hs,s-u,hsD,by abel⟩⟩
theorem fa {A E0 T S D:Finset G}{u:G}
   (Ht:S⊆T)(Hu:u∈A)(he0:u∉E0):
   u∉pI A E0 S D↔
     Disjoint (RG.oS T D u) S:=by
 constructor
 · intro Hr
   apply Finset.disjoint_left.mpr
   intro q Hv Hq
   apply Hr
   apply (Mi Hu).mpr
   exact Or.inr ⟨q,Hq,(Finset.mem_filter.mp Hv).2⟩
 · intro Hj huP
   rcases (Mi Hu).mp huP with HU | ⟨q,Hq,HQ⟩
   · exact he0 HU
   · have Hv:q∈RG.oS T D u:=
       Finset.mem_filter.mpr ⟨Ht Hq,HQ⟩
     exact Finset.disjoint_left.mp Hj Hv Hq
theorem RQ (B S:Finset G)(x:G)(d:ℕ):
   (S.powersetCard d).filter (fun Q=>iS x Q⊆B)=
     (S.filter (fun t=>x-t∈B)).powersetCard d:=by
 ext Q
 simp only [Finset.mem_filter,Finset.mem_powersetCard]
 constructor
 · rintro ⟨⟨Hq,Hr⟩,hB⟩
   refine ⟨?_,Hr⟩
   intro t ht
   exact Finset.mem_filter.mpr
     ⟨Hq ht,iI.mp hB t ht⟩
 · rintro ⟨hQ,Hr⟩
   refine ⟨⟨?_,Hr⟩,iI.mpr ?_⟩
   · intro t ht
     exact (Finset.mem_filter.mp (hQ ht)).1
   · intro t ht
     exact (Finset.mem_filter.mp (hQ ht)).2
theorem cRS (B S:Finset G)(x:G)(d:ℕ):
  ((S.powersetCard d).filter (fun Q=>iS x Q⊆B)).card=
   (rC B S x).choose d:=by
 rw [RQ,Finset.card_powersetCard]
 rfl
variable[Fintype G]
def fF (S:Finset G)(d:ℕ):Finset (G × Finset G):=
 Finset.univ ×ˢ (S.powersetCard d)
theorem MA{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G]{S Q:Finset G}{d:ℕ}{x:G}:
  (x,Q)∈fF S d↔Q⊆S/\Q.card=d:=by
 simp[fF]
theorem Ft{S:Finset G}{d:ℕ}{i:G × Finset G}
  (hi:i∈fF S d):
  (iS i.1 i.2).card=d:=by
 rw[cI]
 exact(MA.mp hi).2
theorem cY{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G](S:Finset G)(d:ℕ):
  (fF S d).card=Fintype.card G*S.card.choose d:=by
 simp[fF]
theorem ft (B S:Finset G) (d:ℕ) (w:ℝ):
  cS (fF S d)
    (fun i=>iS i.1 i.2) (fun _=>w) B=
   w*∑ x:G,((rC B S x).choose d:ℝ):=by
 classical
 have Hr (x:G):
   (∑ Q∈S.powersetCard d,if iS x Q⊆B then w else 0)=
    ((rC B S x).choose d:ℝ)*w:=by
  calc
   _=∑ _Q∈(S.powersetCard d).filter (fun Q=>iS x Q⊆B),w:=by
    rw [Finset.sum_filter]
   _=(((S.powersetCard d).filter
     (fun Q=>iS x Q⊆B)).card:ℝ)*w:=by
    simp [nsmul_eq_mul]
   _=_:=by rw [cRS]
 unfold cS fF
 rw [Finset.sum_product]
 simp_rw [Hr]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro x Hx
 exact mul_comm _ _
end AT
section SSM
variable{V ι:Type*}[DecidableEq V][DecidableEq ι]
noncomputable def St(θ:ℝ)(d:ℕ)
  (Q An S:Finset V):ℝ:=
 if Q⊆S/\Disjoint An S then(θ^d)⁻¹ else 0
noncomputable def sA (I:Finset ι)
  (positive An:ι->Finset V) (d:ℕ) (θ:ℝ) (S:Finset V):ℝ:=
 ∑ i∈I,St θ d (positive i) (An i) S
theorem msa {T Q An:Finset V}{d:ℕ}{θ:ℝ}
  (Hq:Q⊆T)(Hv:An⊆T)(QV:Disjoint Q An)
  (Hr:Q.card=d)(Ht:θ≠0):
  bm T θ (St θ d Q An)=
   (1-θ)^An.card:=by
 calc
  _=(θ^d)⁻¹*bm T θ
    (fun S=>if Q⊆S/\Disjoint An S then 1 else 0):=by
   rw [←SP.BM]
   apply SP.bc
   intro S hhS
   by_cases h:Q⊆S/\Disjoint An S<;>simp [St,h]
  _=(θ^d)⁻¹*(θ^Q.card*(1-θ)^An.card):=by
   rw [SP.bB Hq Hv QV]
  _=_:=by
   rw [Hr,←mul_assoc]
   simp [pow_ne_zero d Ht]
theorem msA {ι:Type*} [DecidableEq ι] (T:Finset V) (I:Finset ι)
  (positive An:ι->Finset V) (d:ℕ) (θ:ℝ)
  (hvalid:∀ i∈I,positive i⊆T/\An i⊆T/\
   Disjoint (positive i) (An i)/\(positive i).card=d)
  (Ht:θ≠0):
  bm T θ
    (fun S=>∑ i∈I,St θ d (positive i) (An i) S)=
   ∑ i∈I,(1 - θ)^(An i).card:=by
 rw [SP.bs]
 apply Finset.sum_congr rfl
 intro i hi
 obtain ⟨hp,ha,hpa,hd⟩:=hvalid i hi
 exact msa hp ha hpa hd Ht
theorem MW (T:Finset V) (I:Finset ι)
  (positive An:ι->Finset V) (d:ℕ) (R θ:ℝ)
  (hvalid:∀ i∈I,positive i⊆T/\An i⊆T/\
   Disjoint (positive i) (An i)/\(positive i).card=d)
  (hR:∀ i∈I,((An i).card:ℝ)<=R)
  (Ht:0<θ) (hT1:θ<=1):
  (I.card:ℝ)*(1 - R*θ)<=
   bm T θ
    (fun S=>∑ i∈I,St θ d (positive i) (An i) S):=by
 rw [msA T I positive An d θ hvalid (ne_of_gt Ht)]
 calc
  _=∑ _i∈I,(1 - R*θ):=by simp [nsmul_eq_mul,mul_sub]
  _<=∑ i∈I,(1 - θ)^(An i).card:=by
   apply Finset.sum_le_sum
   intro i hi
   have hp:1 - ((An i).card:ℝ)*θ<=
     (1 - θ)^(An i).card:=by
    have h:=one_add_mul_le_pow (a:=-θ) (by linarith) (An i).card
    simpa only [mul_neg,sub_eq_add_neg] using h
   have Hr:=mul_le_mul_of_nonneg_right (hR i hi) (le_of_lt Ht)
   linarith
end SSM
section CO
variable{V ι:Type*}[DecidableEq V][DecidableEq ι]
open SP RM
open scoped Classical
theorem sas {ι:Type*}[DecidableEq ι](I:Finset ι)
  (positive An:ι->Finset V)(d:ℕ){θ:ℝ}
  (Ht:0<=θ)(S:Finset V):
  0<=sA I positive An d θ S:=by
 apply Finset.sum_nonneg
 intro i _hi
 unfold St
 split_ifs
 · exact inv_nonneg.mpr (pow_nonneg Ht d)
 · exact le_rfl
theorem sAS {ι:Type*}[DecidableEq ι](I:Finset ι)
   (positive An:ι->Finset V)(d:ℕ){θ:ℝ}
   (Ht:0<=θ)(S:Finset V):
   sA I positive An d θ S<=
     cS I positive (fun _=>(θ^d)⁻¹) S:=by
 classical
 unfold sA cS
 apply Finset.sum_le_sum
 intro i _hi
 by_cases hp:positive i⊆S
 · by_cases ha:Disjoint (An i) S
   · simp [St,hp,ha]
   · simp [St,hp,ha,inv_nonneg.mpr (pow_nonneg Ht d)]
 · simp [St,hp]
theorem SQ
  (T:Finset V)(I:Finset ι)(positive An:ι->Finset V)
  (d:ℕ){θ:ℝ}(Ht:0<=θ)(hT1:θ<=1)
  (IT:∀ i∈I,positive i⊆T)
  (Hr:∀ i∈I,(positive i).card<=d)
  (μ:ℕ->ℝ)(HU:∀ j,0<=μ j)
  (HR:∀ j,d<j->μ j=0)
  (Hu:∀ B,sD I positive (fun _=>(θ^d)⁻¹) θ B<=μ B.card):
  bm T θ
    (fun S=>(sA I positive An d θ S)^2)<=
   (∑j∈Finset.range (d+1),((d*2).choose j:ℝ)*μ j)^2:=by
 calc
  _<=bm T θ
    (fun S=>(cS I positive (fun _=>(θ^d)⁻¹) S)^2):=by
   apply Bm T Ht hT1
   intro S _hS
   exact pow_le_pow_left₀
    (sas I positive An d Ht S)
    (sAS I positive An d Ht S) 2
  _<=_:=Rl T I positive (fun _=>(θ^d)⁻¹)
   IT Ht (fun _i _hi=>inv_nonneg.mpr (pow_nonneg Ht d))
   d 2 (by omega) Hr μ HU HR Hu
theorem MS (T:Finset V)(θ a:ℝ)
  (f:Finset V->ℝ):
  bm T θ (fun S=>(f S-a)^2)=
   bm T θ (fun S=>(f S)^2) -
    2*a*bm T θ f+a^2:=by
 calc
  _=bm T θ
    (fun S=>(f S)^2+(-2*a)*f S+a^2):=by
   apply bc
   intro S _hS
   ring
  _=_:=by
   rw [ba,ba,BM,
    Bc]
   ring
theorem mSA
  (T:Finset V) (I:Finset ι) (positive An:ι->Finset V)
  (d:ℕ) (R:ℝ) {θ:ℝ} (Ht:0<θ) (hT1:θ<=1)
  (hvalid:∀ i∈I,positive i⊆T/\An i⊆T/\
   Disjoint (positive i) (An i)/\(positive i).card=d)
  (hR:∀ i∈I,((An i).card:ℝ)<=R)
  (μ:ℕ->ℝ) (HU:∀ j,0<=μ j)
  (HR:∀ j,d<j->μ j=0)
  (Hu:∀ B,sD I positive (fun _=>(θ^d)⁻¹) θ B<=μ B.card):
  bm T θ
    (fun S=>(sA I positive An d θ S - (I.card:ℝ))^2)<=
   (∑ j∈Finset.range (d+1),((d*2).choose j:ℝ)*μ j)^2 -
    (I.card:ℝ)^2+2*(I.card:ℝ)^2*R*θ:=by
 have Hr:(I.card:ℝ)*(1 - R*θ)<=
   bm T θ (sA I positive An d θ):=
  MW T I positive An d R θ hvalid hR Ht hT1
 have Hn:=SQ T I positive An d
  (le_of_lt Ht) hT1 (fun i hi=>(hvalid i hi).1)
  (fun i hi=>le_of_eq (hvalid i hi).2.2.2) μ HU HR Hu
 rw [MS]
 have hca:(0:ℝ)<=I.card:=Nat.cast_nonneg _
 have HT:=mul_le_mul_of_nonneg_left Hr (by positivity:0<=2*(I.card:ℝ))
 nlinarith
theorem Sm (T:Finset V){θ:ℝ}
  (Ht:0<=θ)(hT1:θ<=1)(f:Finset V->ℝ)(t:ℝ)
  (hf:∀ S,S⊆T->0<=f S):
  t*bm T θ (fun S=>if t<f S then 1 else 0)<=
   bm T θ f:=by
 have Hn:∀ S,S⊆T->
   t*(if t<f S then 1 else 0)<=f S:=by
  intro S hS
  by_cases ht:t<f S
  · simpa only [if_pos ht,mul_one] using le_of_lt ht
  · simpa only [if_neg ht,mul_zero] using hf S hS
 have hm:=Bm T Ht hT1 Hn
 rwa [BM] at hm
theorem tA {ι:Type*}[DecidableEq ι]
  (T:Finset V)(I:Finset ι)(support:ι->Finset V)(weight:ι->ℝ)
  {θ t:ℝ}(Ht:0<=θ)(hT1:θ<=1)(ht:0<t)
  (IT:∀ i∈I,support i⊆T)(hw:∀ i∈I,0<=weight i)
  (d q:ℕ)(hq:1<=q)(hd:∀ i∈I,(support i).card<=d)
  (μ:ℕ->ℝ)(HU:∀ j,0<=μ j)
  (Hr:∀ j,d<j->μ j=0)
  (Hu:∀ B,sD I support weight θ B<=μ B.card):
  bm T θ
    (fun S=>if t<cS I support weight S then 1 else 0)<=
   ((∑j∈Finset.range (d+1),((d*q).choose j:ℝ)*μ j)/t)^q:=by
 have Hn (S:Finset V):0<=cS I support weight S:=by
  unfold cS
  apply Finset.sum_nonneg
  intro i hi
  split_ifs
  · exact hw i hi
  · exact le_rfl
 have HN:∀ S,S⊆T->
   t^q*(if t<cS I support weight S then 1 else 0)<=
    (cS I support weight S)^q:=by
  intro S _hS
  by_cases h:t<cS I support weight S
  · simpa only [if_pos h,mul_one] using pow_le_pow_left₀ ht.le h.le q
  · simpa only [if_neg h,mul_zero] using pow_nonneg (Hn S) q
 have hm:=Bm T Ht hT1 HN
 rw [BM] at hm
 have hr:=Rl T I support weight IT Ht hw d q hq hd
  μ HU Hr Hu
 have hm':=le_trans hm hr
 rw [div_pow]
 apply (le_div_iff₀ (pow_pos ht q)).mpr
 simpa only [mul_comm] using hm'
theorem MN (T:Finset V)(θ:ℝ):
  bm T θ (fun S=>(S.card:ℝ))=(T.card:ℝ)*θ:=by
 have Hr (S:Finset V)(Ht:S⊆T):
   (S.card:ℝ)=∑t∈T,if ({t}:Finset V)⊆S then 1 else 0:=by
  have HT:T.filter (fun t=>t∈S)=S:=by
   ext t
   simp only [Finset.mem_filter]
   exact ⟨fun h=>h.2,fun h=>⟨Ht h,h⟩⟩
  symm
  simp only [Finset.singleton_subset_iff]
  rw [←Finset.sum_filter,HT]
  simp
 calc
  _=bm T θ
    (fun S=>∑t∈T,if ({t}:Finset V)⊆S then 1 else 0):=
   bc T θ Hr
  _=∑t∈T,
    bm T θ (fun S=>if ({t}:Finset V)⊆S then 1 else 0):=
   bs T θ T _
  _=∑_t∈T,θ:=by
   apply Finset.sum_congr rfl
   intro t ht
   simpa using Bs (Finset.singleton_subset_iff.mpr ht) θ
  _=_:=by simp [nsmul_eq_mul]
theorem gA (T:Finset V){θ a t:ℝ}
   (hθ:0<=θ)(hT1:θ<=1)(HT:t<=a)(f:Finset V->ℝ):
   (a-t)^2*bm T θ (fun S=>if f S<t then 1 else 0)<=
     bm T θ (fun S=>(f S-a)^2):=by
 have Hn:∀ S,S⊆T->
     (a-t)^2*(if f S<t then 1 else 0)<=(f S-a)^2:=by
   intro S _hS
   by_cases h:f S<t
   · rw [if_pos h,mul_one]
     have hga:0<=a-t:=sub_nonneg.mpr HT
     have Ht:a-t<=a-f S:=by linarith
     have hp:=pow_le_pow_left₀ hga Ht 2
     nlinarith
   · rw [if_neg h,mul_zero]
     exact sq_nonneg _
 have hm:=Bm T hθ hT1 Hn
 simpa only [BM] using hm
end CO
section AS
variable{G:Type*}[AddCommGroup G][DecidableEq G]
open RG
theorem tT [Fintype G]
   {A W T D:Finset G} {x:G} {d:ℕ}
   (hd:2<=d) (WT:W⊆T) (Hw:∀ t∈W,x - t∈A)
   (Hx:x∉lT A T D) (HX:x∉wT A T D):
   2*((W.powersetCard d).filter
       (fun Q=>¬ Disjoint Q (Fr T D x Q))).card<=
     W.card*(W.card - 2).choose (d - 2):=by
 classical
 let bd:=(W.powersetCard d).filter (fun Q=>¬ Disjoint Q (Fr T D x Q))
 let ts (t:G) (Q:Finset G):=t∈Q/\∃ q∈Q,IA D x q t
 have unique {t q r:G} (ht:t∈W) (hq:q∈W) (hr:r∈W):=
   uo HX (WT ht) (Hw t ht) (WT hq)
     (Hw q hq) (WT hr) (Hw r hr)
 have two (Q:Finset G) (hQ:Q∈bd):2<=(W.filter (fun t=>ts t Q)).card:=by
   obtain ⟨Hr,hba⟩:=Finset.mem_filter.mp hQ
   have HB:=(Finset.mem_powersetCard.mp Hr).1
   obtain ⟨q,hq,Hq⟩:=Finset.not_disjoint_iff.mp hba
   obtain ⟨_,t,ht,h⟩:=MF.mp Hq
   have rel:IA D x q t:=by
     rwa [IA,← show q - (x - t)=q+t - x by abel]
   have diff:q≠t:=by
     rintro rfl
     exact nm Hx (WT (HB hq)) (Hw q (HB hq)) rel
   exact Finset.one_lt_card.mpr ⟨q,Finset.mem_filter.mpr
     ⟨HB hq,hq,t,ht,(ic D x q t).mp rel⟩,
     t,Finset.mem_filter.mpr ⟨HB ht,ht,q,hq,rel⟩,diff⟩
 have fiber (t:G) (ht:t∈W):
     (bd.filter (ts t)).card<=(W.card - 2).choose (d - 2):=by
   by_cases h:∃ q∈W,IA D x q t
   · obtain ⟨q,hq,ha⟩:=h
     have HQ:q≠t:=by
       rintro rfl
       exact nm Hx (WT hq) (Hw q hq) ha
     have hs:({q,t}:Finset G)⊆W:=Finset.insert_subset hq (Finset.singleton_subset_iff.mpr ht)
     have hc:({q,t}:Finset G).card=2:=by simp [HQ]
     have bound:=Finset.card_filter_powersetCard_subset {q,t} W d hs (hc ▸ hd)
     rw [hc] at bound
     rw [← bound]
     apply Finset.card_le_card
     intro Q hQ
     obtain ⟨hb,Ht,r,hr,HR⟩:=Finset.mem_filter.mp hQ
     have Hr:=(Finset.mem_filter.mp hb).1
     have eq:=unique ht ((Finset.mem_powersetCard.mp Hr).1 hr) hq HR ha
     exact Finset.mem_filter.mpr ⟨Hr,Finset.insert_subset (eq ▸ hr) (Finset.singleton_subset_iff.mpr Ht)⟩
   · suffices bd.filter (ts t)=∅ by simp [this]
     apply Finset.eq_empty_iff_forall_notMem.mpr
     intro Q hQ
     obtain ⟨hb,_,q,hq,ha⟩:=Finset.mem_filter.mp hQ
     exact h ⟨q,(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).1 hq,ha⟩
 calc
   2*bd.card=∑ _∈bd,2:=by simp [Nat.mul_comm]
   _<=∑ Q∈bd,(W.filter (fun t=>ts t Q)).card:=Finset.sum_le_sum two
   _=∑ t∈W,(bd.filter (ts t)).card:=by
     simp only [Finset.card_filter]
     rw [Finset.sum_comm]
   _<=∑ _∈W,(W.card - 2).choose (d - 2):=Finset.sum_le_sum fiber
   _=_:=by simp
end AS
section VS
variable{G:Type*}[AddCommGroup G][DecidableEq G]
open RG
def vS (T D X:Finset G)(W:G->Finset G)(d:ℕ):
  Finset (G × Finset G):=
 (ch X W d).filter
  (fun i=>Disjoint i.2 (Fr T D i.1 i.2))
theorem mv {T D X:Finset G}{W:G->Finset G}
  {d:ℕ}{i:G × Finset G}:
  i∈vS T D X W d↔
   i∈ch X W d/\Disjoint i.2 (Fr T D i.1 i.2):=by
 exact Finset.mem_filter
theorem vs(T D X:Finset G)(W:G->Finset G)(d:ℕ):
 vS T D X W d⊆ch X W d:=Finset.filter_subset _ _
theorem vd {T D X:Finset G}{W:G->Finset G}
  {d:ℕ}(Hw:∀ x∈X,W x⊆T):
  ∀ i∈vS T D X W d,i.2⊆T/\
   Fr T D i.1 i.2⊆T/\
   Disjoint i.2 (Fr T D i.1 i.2)/\i.2.card=d:=by
 intro i hi
 have hi':=mv.mp hi
 have Hr:=Mm.mp hi'.1
 exact ⟨Hr.2.1.trans (Hw i.1 Hr.1),FB T D i.1 i.2,
  hi'.2,Hr.2.2⟩
theorem vB {T D X:Finset G}
  {W:G->Finset G} {d:ℕ} {R:ℝ}
  (hR:∀ x∈X,∀ t∈W x,((oS T D (x - t)).card:ℝ)<=R):
  ∀ i∈vS T D X W d,
   ((Fr T D i.1 i.2).card:ℝ)<=(d:ℝ)*R:=by
 intro i hi
 have Hr:=Mm.mp (mv.mp hi).1
 have hb:=cfS
  (T:=T) (D:=D) (Q:=i.2) (x:=i.1)
  (fun t ht=>hR i.1 Hr.1 t (Hr.2.1 ht))
 simpa only [Hr.2.2] using hb
variable[Fintype G]
theorem tL
  {A T D X:Finset G} {W:G->Finset G} {d M:ℕ}
  (hd:2<=d) (hM:∀ x∈X,(W x).card=M)
  (WT:∀ x∈X,W x⊆T)
  (Hw:∀ x∈X,∀ t∈W x,x - t∈A)
  (hLO:∀ x∈X,x∉lT A T D)
  (HW:∀ x∈X,x∉wT A T D):
  2*((ch X W d).filter
   (fun i=>¬ Disjoint i.2 (Fr T D i.1 i.2))).card<=
    X.card*M*(M - 2).choose (d - 2):=by
 rw [ch,Fl,cR,Finset.mul_sum]
 calc
  _<=∑ _x∈X,M*(M - 2).choose (d - 2):=by
   apply Finset.sum_le_sum
   intro x hx
   have h:=tT hd (WT x hx)
    (Hw x hx) (hLO x hx) (HW x hx)
   simpa only [hM x hx] using h
  _=_:=by simp [Nat.mul_assoc]
theorem vb
  {A T D X:Finset G}{W:G->Finset G}{d M:ℕ}
  (hd:2<=d)(hM:∀ x∈X,(W x).card=M)
  (WT:∀ x∈X,W x⊆T)
  (Hw:∀ x∈X,∀ t∈W x,x-t∈A)
  (hLO:∀ x∈X,x∉lT A T D)
  (HW:∀ x∈X,x∉wT A T D):
  2*(X.card*M.choose d)<=
   2*(vS T D X W d).card+
    X.card*M*(M-2).choose (d-2):=by
 have Hr:=Finset.card_filter_add_card_filter_not
  (s:=ch X W d)
  (fun i=>Disjoint i.2 (Fr T D i.1 i.2))
 have HB:=tL hd hM WT Hw hLO HW
 have Ht:=ccS (d:=d) hM
 change (vS T D X W d).card+
  ((ch X W d).filter
   (fun i=>¬ Disjoint i.2 (Fr T D i.1 i.2))).card=
  (ch X W d).card at Hr
 nlinarith
theorem vq
  {A T D X:Finset G}{W:G->Finset G}{d M:ℕ}
  (hd:2<=d)(hM:∀ x∈X,(W x).card=M)
  (WT:∀ x∈X,W x⊆T)
  (Hw:∀ x∈X,∀ t∈W x,x-t∈A)
  (hLO:∀ x∈X,x∉lT A T D)
  (HW:∀ x∈X,x∉wT A T D)
  (hsm:2*M*(M-2).choose (d-2)<=M.choose d):
  3*(X.card*M.choose d)<=4*(vS T D X W d).card:=by
 have hbound:=vb hd hM WT Hw hLO HW
 have hSM:=Nat.mul_le_mul_left X.card hsm
 nlinarith
theorem vl
   {A T D X:Finset G} {W:G->Finset G} {d M J:ℕ} {R θ:ℝ}
   (hM:∀ x∈X,(W x).card=M)
   (WT:∀ x∈X,W x⊆T)
   (Hw:∀ x∈X,∀ t∈W x,x - t∈A)
   (hJ:CM.NB A J)
   (hR:∀ x∈X,∀ t∈W x,((oS T D (x - t)).card:ℝ)<=R)
   (Ht:0<θ) (hT1:θ<=1):
   let I:=vS T D X W d
   let μ:=cB A.card J M d I.card θ
   bm T θ (fun S=>
       (sA I (fun i=>i.2)
         (fun i=>Fr T D i.1 i.2) d θ S - (I.card:ℝ))^2)<=
     (∑ j∈Finset.range (d+1),((d*2).choose j:ℝ)*μ j)^2 -
       (I.card:ℝ)^2+2*(I.card:ℝ)^2*((d:ℝ)*R)*θ:=by
 dsimp only
 apply mSA T (vS T D X W d)
   (fun i=>i.2) (fun i=>Fr T D i.1 i.2) d ((d:ℝ)*R)
   Ht hT1 (vd WT) (vB hR)
 · intro j
   exact cD _ _ _ _ _ _ Ht.le
 · intro j hj
   exact cSD _ _ _ _ _ _ _ hj
 · intro B
   exact De (vs T D X W d)
     hM Hw hJ B Ht
end VS
section SFS
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def sf (T D X:Finset G)(W:G->Finset G)(d:ℕ)
  (S:Finset G):Finset (G × Finset G):=
 (vS T D X W d).filter
  (fun i=>i.2⊆S/\Disjoint (Fr T D i.1 i.2) S)
theorem mT {T D X S:Finset G}{W:G->Finset G}
  {d:ℕ}{i:G × Finset G}:
  i∈sf T D X W d S↔
   i∈vS T D X W d/\
    i.2⊆S/\Disjoint (Fr T D i.1 i.2) S:=by
 exact Finset.mem_filter
theorem sFS
  {A E0 T D X S:Finset G}{W:G->Finset G}{d:ℕ}
  (Ht:S⊆T)
  (Hn:∀ x∈X,∀ t∈W x,x-t∈A \ E0):
  ∀ i∈sf T D X W d S,
   iS i.1 i.2⊆A \ pI A E0 S D:=by
 intro i hi
 obtain ⟨hv,_,Hr⟩:=mT.mp hi
 have row:=Mm.mp (mv.mp hv).1
 apply iI.mpr
 intro t ht
 obtain ⟨ha,he⟩:=Finset.mem_sdiff.mp (Hn i.1 row.1 t (row.2.1 ht))
 refine Finset.mem_sdiff.mpr ⟨ha,fun hp=>?_⟩
 rcases (Mi ha).mp hp with h | ⟨s,hs,h⟩
 · exact he h
 · exact Finset.disjoint_left.mp Hr (MF.mpr ⟨Ht hs,t,ht,h⟩) hs
theorem sfs
  {A E0 T D X S:Finset G} {W:G->Finset G} {d:ℕ}
  (Ht:S⊆T)
  (Hn:∀ x∈X,∀ t∈W x,x - t∈A \ E0) (θ:ℝ):
  sA (vS T D X W d) (fun i=>i.2)
    (fun i=>Fr T D i.1 i.2) d θ S=
   cS (sf T D X W d S)
    (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹)
    (A \ pI A E0 S D):=by
 classical
 calc
  _=∑ _i∈sf T D X W d S,(θ^d)⁻¹:=by
   unfold sA sf
   rw [Finset.sum_filter]
   rfl
  _=_:=by
   unfold cS
   apply Finset.sum_congr rfl
   intro i hi
   exact (if_pos (sFS Ht Hn i hi)).symm
theorem Sfs [Fintype G]
  (T D X S:Finset G)(W:G->Finset G)(d:ℕ):
  sf T D X W d S⊆fF S d:=by
 intro i hi
 have hi':=mT.mp hi
 have Hr:=Mm.mp (mv.mp hi'.1).1
 exact MA.mpr ⟨hi'.2.1,Hr.2.2⟩
end SFS
section RRR
variable{G:Type*}[AddCommGroup G][DecidableEq G]
open RG
theorem rU (A E T:Finset G) (x:G):
  rC A T x<=
   rC (A \ E) T x+rC E T x:=by
 have HB:T.filter (fun t=>x - t∈A)⊆
   T.filter (fun t=>x - t∈A \ E)∪T.filter (fun t=>x - t∈E):=by
  intro t ht
  obtain ⟨Ht,HX⟩:=Finset.mem_filter.mp ht
  by_cases Hx:x - t∈E
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Ht,Hx⟩))
  · exact Finset.mem_union.mpr (Or.inl
    (Finset.mem_filter.mpr ⟨Ht,Finset.mem_sdiff.mpr ⟨HX,Hx⟩⟩))
 exact le_trans (Finset.card_le_card HB) (Finset.card_union_le _ _)
variable[Fintype G]
theorem clR {A E T X:Finset G}{M:ℕ}
  (Hr:∀ x∈X,2*M<=rC A T x):
  ((X.filter (fun x=>rC (A \ E) T x<M)).card)*M<=
   E.card*T.card:=by
 let bd:=X.filter (fun x=>rC (A \ E) T x<M)
 have HR:∀ x∈bd,M<=rC E T x:=by
  intro x hx
  have Hx:=Finset.mem_filter.mp hx
  have h₁:=Hr x Hx.1
  have h₂:=rU A E T x
  omega
 calc
  _=∑_x∈bd,M:=by simp [bd]
  _<=∑x∈bd,rC E T x:=Finset.sum_le_sum HR
  _<=∑x:G,rC E T x:=
   Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  _=_:=srC E T
theorem EW
  (A E T X Bad:Finset G) (M n:ℕ) (hM:0<M)
  (HR:∀ x∈X,2*M<=rC A T x)
  (hro:(n+Bad.card)*M+E.card*T.card<=X.card*M):
  ∃ X':Finset G,X'⊆X/\X'.card=n/\
   ∃ W:G->Finset G,∀ x∈X',x∉Bad/\W x⊆T/\
    (∀ t∈W x,x - t∈A \ E)/\(W x).card=M:=by
 classical
 let low:=X.filter (fun x=>rC (A \ E) T x<M)
 let high:=X.filter (fun x=>M<=rC (A \ E) T x)
 have Ht:high.card+low.card=X.card:=by
  simpa only [high,low,not_le] using
   Finset.card_filter_add_card_filter_not (s:=X) (p:=fun x=>M<=rC (A \ E) T x)
 have Hv:high.card<=(high \ Bad).card+Bad.card:=Finset.card_le_card_sdiff_add_card
 have hLO:low.card*M<=E.card*T.card:=clR HR
 have Hn:n*M<=(high \ Bad).card*M:=by
  nlinarith [Nat.mul_le_mul_right M Hv]
 obtain ⟨Y,hY,Hr⟩:=Finset.exists_subset_card_eq (Nat.le_of_mul_le_mul_right Hn hM)
 have rW (x) (hx:x∈Y):=Finset.exists_subset_card_eq
  ((Finset.mem_filter.mp (Finset.mem_sdiff.mp (hY hx)).1).2:
   M<=(T.filter (fun t=>x-t∈A \ E)).card)
 choose! W hW hM' using rW
 refine ⟨Y,hY.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _)),Hr,W,?_⟩
 intro x hx
 exact ⟨(Finset.mem_sdiff.mp (hY hx)).2,(hW x hx).trans (Finset.filter_subset _ _),
  fun t ht=>(Finset.mem_filter.mp (hW x hx ht)).2,hM' x hx⟩
end RRR
section DR
variable{ι V:Type*}[DecidableEq ι][DecidableEq V]
def sv (I:Finset ι)(support:ι->Finset V)
  (B:Finset V):Finset ι:=
 I.filter (fun i=>support i⊆B)
theorem MV{ι:Type*}[DecidableEq ι]{I:Finset ι}{support:ι->Finset V}
  {B:Finset V}{i:ι}:
  i∈sv I support B↔i∈I/\support i⊆B:=by
 simp[sv]
theorem cSS {ι:Type*}[DecidableEq ι]
   (I:Finset ι)(support:ι->Finset V)(weight:ι->ℝ)
   {B U:Finset V}(Hu:B⊆U):
   cS (sv I support U) support weight B=
     cS I support weight B:=by
 classical
 unfold sv cS
 rw [Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro i _hi
 by_cases hB:support i⊆B
 · have hU:support i⊆U:=hB.trans Hu
   simp [hB,hU]
 · simp [hB]
theorem cSM{ι:Type*}[DecidableEq ι]{I J:Finset ι}(IJ:I⊆J)
  (support:ι->Finset V)(weight:ι->ℝ)
  (hw:∀ i∈J,0<=weight i)(B:Finset V):
  cS I support weight B<=cS J support weight B:=by
 classical
 unfold cS
 apply Finset.sum_le_sum_of_subset_of_nonneg IJ
 intro i hi Hn
 split_ifs
 · exact hw i hi
 · exact le_rfl
noncomputable def si(I:Finset ι)(support:ι->Finset V)
  (weight:ι->ℝ)(u:V):ℝ:=
 ∑i∈I,if u∈support i then weight i else 0
theorem cSl {ι:Type*} [DecidableEq ι]
   (I:Finset ι) (support:ι->Finset V) (weight:ι->ℝ)
   (B E:Finset V) (hw:∀ i∈I,0<=weight i):
   cS I support weight B<=
     cS I support weight (B \ E)+
       ∑ u∈E,si I support weight u:=by
 classical
 unfold cS si
 rw [Finset.sum_comm (s:=E),← Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro i hi
 have nonneg (v:V):0<=(if v∈support i then weight i else 0):=by
   split_ifs<;>first | exact hw i hi | exact le_rfl
 have hsum:=Finset.sum_nonneg (s:=E) (fun v _=>nonneg v)
 by_cases Hn:support i⊆B
 · by_cases Hr:Disjoint (support i) E
   · simpa [Hn,Finset.subset_sdiff,Hr] using hsum
   · obtain ⟨u,hu,Hu⟩:=Finset.not_disjoint_iff.mp Hr
     simpa [Hn,Finset.subset_sdiff,Hr,hu] using
       Finset.single_le_sum (f:=fun v=>if v∈support i then weight i else 0)
         (fun v _=>nonneg v) Hu
 · simpa [Hn,Finset.subset_sdiff] using hsum
theorem RV
  (I:Finset ι)(support:ι->Finset V)(weight:ι->ℝ)
  (B:Finset V)(b:ℕ)(a K:ℝ)
  (hw:∀ i∈I,0<=weight i)(ha:0<a)
  (HT:a/2<=cS I support weight B)
  (hK:∀ u∈B,si I support weight u<=K)
  (Ht:(b:ℝ)*K<=a/8)(Hk:0<=K):
  ∀ E⊆B,E.card<=b->
   a/4<cS I support weight (B \ E):=by
 intro E hEB HB
 have h:=Finset.sum_le_sum (fun u hu=>hK u (hEB hu))
 simp only [Finset.sum_const,nsmul_eq_mul] at h
 have hc:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr HB:(E.card:ℝ)<=b) Hk
 linarith [cSl I support weight B E hw]
end DR
section Os
variable{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G]
theorem Sv
  {A E0 T D X S:Finset G} {W:G->Finset G} {d b:ℕ} {θ a K:ℝ}
  (hST:S⊆T)
  (Hn:∀ x∈X,∀ t∈W x,x - t∈A \ E0)
  (hθ:0<=θ) (ha:0<a)
  (Ht:a/2<=sA (vS T D X W d)
   (fun i=>i.2) (fun i=>Fr T D i.1 i.2) d θ S)
  (hK:∀ u∈A \ pI A E0 S D,
   si (sf T D X W d S)
    (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹) u<=K)
  (HB:(b:ℝ)*K<=a/8) (Hk:0<=K):
  ∀ E⊆A \ pI A E0 S D,E.card<=b->
   a/4<(θ^d)⁻¹*∑ x:G,
    ((rC ((A \ pI A E0 S D) \ E) S x).choose d:ℝ):=by
 have hw:=inv_nonneg.mpr (pow_nonneg hθ d)
 rw [sfs hST Hn θ] at Ht
 intro E hE he
 rw [← ft]
 exact (RV _ _ _ _ b a K (fun _ _=>hw) ha Ht hK
  HB Hk E hE he).trans_le
   (cSM (Sfs T D X S W d)
    _ _ (fun _ _=>hw) _)
end Os
section OT
variable{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G]
open DS
def fU (U S:Finset G) (d:ℕ):Finset (G × Finset G):=
 sv (fF S d) (fun i=>iS i.1 i.2) U
theorem mU{U S:Finset G}{d:ℕ}
  {i:G × Finset G}:
  i∈fU U S d↔
   i∈fF S d/\iS i.1 i.2⊆U:=by
 exact MV
theorem fv {U B S:Finset G}
  (d:ℕ) (w:ℝ) (Hu:B⊆U):
  cS (fU U S d)
    (fun i=>iS i.1 i.2) (fun _=>w) B=
   w*∑ x:G,((rC B S x).choose d:ℝ):=by
 rw [fU,cSS
  (fF S d) (fun i=>iS i.1 i.2) (fun _=>w) Hu]
 exact ft B S d w
theorem Mv (U S:Finset G) (n d:ℕ)
  (hn:n<=U.card) (w:ℝ) (hw:0<=w):
  uM (eS U n)
    (cS (fU U S d)
     (fun i=>iS i.1 i.2) (fun _=>w))<=
   (Fintype.card G:ℝ)*(S.card.choose d:ℝ)*w*
    ((n:ℝ)/(U.card:ℝ))^d:=by
 classical
 let I:=fU U S d
 let ρ:ℝ:=(n:ℝ)/(U.card:ℝ)
 have hρ:0<=ρ:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 have Ht (i:G × Finset G) (hi:i∈I):
   uP (eS U n) (fun B=>iS i.1 i.2⊆B)<=ρ^d:=by
  have hi':=mU.mp hi
  have hc:=Ft hi'.1
  simpa only [hc] using EP U
   (iS i.1 i.2) n hi'.2 hn
 have Hr:I.card<=Fintype.card G*S.card.choose d:=by
  calc
   I.card<=(fF S d).card:=Finset.card_filter_le _ _
   _=_:=cY S d
 have HR:(I.card:ℝ)<=(Fintype.card G:ℝ)*(S.card.choose d:ℝ):=by
  exact_mod_cast Hr
 rw [uS]
 calc
  _<=∑ _i∈I,w*ρ^d:=by
   apply Finset.sum_le_sum
   intro i hi
   exact mul_le_mul_of_nonneg_left (Ht i hi) hw
  _=(I.card:ℝ)*(w*ρ^d):=by simp [nsmul_eq_mul]
  _<=((Fintype.card G:ℝ)*(S.card.choose d:ℝ))*(w*ρ^d):=
   mul_le_mul_of_nonneg_right HR (mul_nonneg hw (pow_nonneg hρ d))
  _=_:=by dsimp [ρ];ring
theorem ot (U S:Finset G) (n d b:ℕ)
  (hn:n<=U.card) (w q:ℝ) (hw:0<=w) (hq:0<q):
  uP (eS U n)
    (fun B=>∀ E⊆B,E.card<=b->
     q<w*∑ x:G,((rC (B \ E) S x).choose d:ℝ))<=
   (((Fintype.card G:ℝ)*(S.card.choose d:ℝ)*w*
    ((n:ℝ)/(U.card:ℝ))^d)/q)^(b/d):=by
 classical
 let I:=fU U S d
 let support:G × Finset G->Finset G:=fun i=>iS i.1 i.2
 have Hsu:∀ i∈I,support i⊆U:=
  fun i hi=>(mU.mp hi).2
 have hd:∀ i∈I,(support i).card<=d:=
  fun i hi=>le_of_eq (Ft (mU.mp hi).1)
 have HB:d*(b/d)<=b:=by
  simpa only [Nat.mul_comm] using Nat.div_mul_le_self b d
 have Hn:0<=uM (eS U n)
   (cS I support (fun _=>w)):=by
  apply Un
  intro B _hB
  exact cSn I support (fun _=>w) (fun _i _hi=>hw) B
 calc
  _<=uP (eS U n)
    (fun B=>∀ E⊆B,E.card<=d*(b/d)->
     q<cS I support (fun _=>w) (B \ E)):=by
   apply um
   intro B hB hro E hEB Hr
   have Hu:=(Ms.mp hB).1
   have HR:B \ E⊆U:=Finset.sdiff_subset.trans Hu
   have heq:=fv (S:=S) d w HR
   rw [heq]
   exact hro E hEB (Hr.trans HB)
  _<=(uM (eS U n) (cS I support (fun _=>w))/q)^
    (b/d):=wb U n hn I support (fun _=>w) Hsu
     (fun _i _hi=>hw) d hd (b/d) q hq
  _<=_:=by
   apply pow_le_pow_left₀ (div_nonneg Hn hq.le)
   exact div_le_div_of_nonneg_right (Mv U S n d hn w hw) hq.le
end OT
end GS.RS
end
section
namespace GS.rb
open scoped BigOperators
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def rS (S:Finset G)(W:G->Finset G)(d:ℕ):
  Finset (G × Finset G):=
 (RS.ch S (fun t=>W t∩S) d).filter (fun i=>i.1∈i.2)
theorem mR{S:Finset G}{W:G->Finset G}{d:ℕ}
  {i:G × Finset G}:
  i∈rS S W d↔
   i.1∈S/\i.2⊆W i.1∩S/\i.2.card=d/\i.1∈i.2:=by
 simp only[rS,Finset.mem_filter,RS.Mm]
 tauto
theorem Rd{S:Finset G}{W:G->Finset G}{d:ℕ}
  {i:G × Finset G}(hi:i∈rS S W d):i.2⊆S:=
 (mR.mp hi).2.1.trans Finset.inter_subset_right
theorem cX
  (S:Finset G)(W:G->Finset G)(d:ℕ)(B:Finset G):
  ((rS S W d).filter (fun i=>B⊆i.2)).card=
   ∑t∈S,(((W t∩S).powersetCard d).filter
    (fun Q=>insert t B⊆Q)).card:=by
 have heq:(rS S W d).filter (fun i=>B⊆i.2)=
   RS.lR S (fun t=>((W t∩S).powersetCard d).filter
    (fun Q=>insert t B⊆Q)):=by
  ext ⟨t,Q⟩
  simp only [Finset.mem_filter,mR,RS.ML,
   Finset.mem_powersetCard,Finset.insert_subset_iff]
  tauto
 rw [heq,RS.cR]
theorem lE {V B:Finset G}{d M:ℕ}
  (hV:V.card<=M)(hBd:B.card<=d):
  ((V.powersetCard d).filter (fun Q=>B⊆Q)).card<=
   (M-B.card).choose (d-B.card):=by
 rw [RS.CE V B d hBd]
 split_ifs
 · exact Nat.choose_le_choose _ (Nat.sub_le_sub_right hV _)
 · exact Nat.zero_le _
theorem ze {G:Type*}[AddCommGroup G][DecidableEq G]{V B:Finset G}{d:ℕ}
  (hBd:d<B.card):
  ((V.powersetCard d).filter (fun Q=>B⊆Q)).card=0:=by
 apply Finset.card_eq_zero.mpr
 apply Finset.eq_empty_iff_forall_notMem.mpr
 intro Q hQ
 obtain ⟨Hq,BQ⟩:=Finset.mem_filter.mp hQ
 have hc:=Finset.card_le_card BQ
 rw [(Finset.mem_powersetCard.mp Hq).2] at hc
 omega
theorem EX
   {S:Finset G}{W:G->Finset G}{d M:ℕ}
   (hM:∀ t∈S,(W t).card<=M)
   (B:Finset G)(hBd:B.card<=d):
   ((rS S W d).filter (fun i=>B⊆i.2)).card<=
     B.card*(M-B.card).choose (d-B.card)+
       if B.card<d then
         (S.filter (fun t=>B⊆W t)).card*
           (M - (B.card+1)).choose (d - (B.card+1))
       else 0:=by
 classical
 let c:=(M-B.card).choose (d-B.card)
 let e:=(M - (B.card+1)).choose (d - (B.card+1))
 have row (t)(ht:t∈S):
     (((W t∩S).powersetCard d).filter (fun Q=>insert t B⊆Q)).card<=
       (if t∈B then c else 0)+if B.card<d/\B⊆W t then e else 0:=by
   have cP:=(Finset.card_le_card (Finset.inter_subset_left (s₂:=S))).trans (hM t ht)
   by_cases hm:t∈B
   · simp only [if_pos hm,Finset.insert_eq_of_mem hm]
     exact (lE cP hBd).trans (Nat.le_add_right _ _)
   rw [if_neg hm,Nat.zero_add]
   have hc:=Finset.card_insert_of_notMem hm
   by_cases hd:B.card<d
   · have hi:(insert t B).card<=d:=by omega
     by_cases hb:B⊆W t
     · simpa [hd,hb,hc,e] using lE cP hi
     · have hn:¬ insert t B⊆W t∩S:=fun h=>
         hb ((Finset.subset_insert _ _).trans (h.trans Finset.inter_subset_left))
       simp [hd,hb,RS.CE _ _ _ hi,hn]
   · simp [hd,ze (show d<(insert t B).card by omega)]
 have Hr:(S∩B).card<=B.card:=Finset.card_le_card Finset.inter_subset_right
 rw [cX]
 apply (Finset.sum_le_sum row).trans
 rw [Finset.sum_add_distrib]
 by_cases hd:B.card<d<;>
   simpa [hd,←Finset.sum_filter,c,e] using Nat.mul_le_mul_right c Hr
theorem crS {S:Finset G} {W:G->Finset G} {d M:ℕ}
   (hM:∀ t∈S,(W t).card<=M):
   (rS S W d).card<=S.card*(M - 1).choose (d - 1):=by
 have hc:=EX hM (∅:Finset G) (Nat.zero_le d)
 by_cases hd:0<d
 · simpa [hd] using hc
 · have hz:(rS S W d).card<=0:=by simpa [hd] using hc
   exact hz.trans (Nat.zero_le _)
theorem Of
  {S B:Finset G}{W:G->Finset G}{d M R:ℕ}
  (hM:∀ t∈S,(W t).card<=M)(hBd:B.card<=d)
  (hR:(S.filter (fun t=>B⊆W t)).card<=R):
  ((rS S W d).filter (fun i=>B⊆i.2)).card<=
   B.card*(M-B.card).choose (d-B.card)+
    if B.card<d then R*(M - (B.card+1)).choose (d - (B.card+1))
    else 0:=by
 apply (EX hM B hBd).trans
 apply Nat.add_le_add_left
 split_ifs
 · exact Nat.mul_le_mul_right _ hR
 · exact le_rfl
theorem OV
  {S T A B:Finset G}{W:G->Finset G}{u q:G}{R:ℕ}
  (hST:S⊆T)(hA:∀ t∈S,∀ q∈W t,u+t-q∈A)
  (hq:q∈B)(hR:(T.filter (fun t=>u+t-q∈A)).card<=R):
  (S.filter (fun t=>B⊆W t)).card<=R:=by
 apply le_trans (Finset.card_le_card ?_) hR
 intro t ht
 obtain ⟨Ht,Hw⟩:=Finset.mem_filter.mp ht
 exact Finset.mem_filter.mpr ⟨hST Ht,hA t Ht q (Hw hq)⟩
theorem cer
   {S A B:Finset G} {W:G->Finset G} {u:G} {J:ℕ}
   (hA:∀ t∈S,∀ q∈W t,u+t - q∈A)
   (hJ:CM.NB A J) (hB:2<=B.card):
   (S.filter (fun t=>B⊆W t)).card<=J:=by
 obtain ⟨q1,Hq,q2,HQ,Hn⟩:=
   Finset.one_lt_card.mp (by omega:1<B.card)
 have hc:(S.filter (fun t=>B⊆W t)).card<=
     (A.filter (fun a=>a+(q1 - q2)∈A)).card:=by
   apply Finset.card_le_card_of_injOn (fun t=>u+t - q1)
   · intro t ht
     obtain ⟨Ht,Hw⟩:=Finset.mem_filter.mp ht
     apply Finset.mem_filter.mpr
     refine ⟨hA t Ht q1 (Hw Hq),?_⟩
     have heq:(u+t - q1)+(q1 - q2)=u+t - q2:=by abel
     rw [heq]
     exact hA t Ht q2 (Hw HQ)
   · intro t _ht s _hs HT
     exact add_left_cancel (sub_left_inj.mp HT)
 exact hc.trans (hJ (q1 - q2) (sub_ne_zero.mpr Hn))
def Rb (nR Q J M d j:ℕ):ℕ:=
 if j=0 then nR*(M-1).choose (d-1) else
  if j<=d then
   j*(M-j).choose (d-j)+
    (if j<d then (if j=1 then Q else J)*
     (M - (j+1)).choose (d - (j+1)) else 0)
  else 0
theorem Cx
   {S A:Finset G}{W:G->Finset G}{I:Finset (G × Finset G)}
   {u:G}{d M Q J:ℕ}(hI:I⊆rS S W d)
   (hM:∀ t∈S,(W t).card<=M)
   (hA:∀ t∈S,∀ q∈W t,u+t-q∈A)
   (hQ:∀ q∈S,(S.filter (fun t=>u+t-q∈A)).card<=Q)
   (hJ:CM.NB A J)(B:Finset G):
   (I.filter (fun i=>B⊆i.2)).card<=
     Rb S.card Q J M d B.card:=by
 classical
 have HB:I.filter (fun i=>B⊆i.2)⊆
     (rS S W d).filter (fun i=>B⊆i.2):=by
   intro i hi
   obtain ⟨hiI,hBi⟩:=Finset.mem_filter.mp hi
   exact Finset.mem_filter.mpr ⟨hI hiI,hBi⟩
 by_cases hB0:B.card=0
 · have Ht:B=∅:=Finset.card_eq_zero.mp hB0
   simpa [Ht,Rb] using
     (Finset.card_le_card hI).trans (crS hM)
 · by_cases hBd:B.card<=d
   · by_cases hBS:B⊆S
     · have hca:(S.filter (fun t=>B⊆W t)).card<=
           if B.card=1 then Q else J:=by
         by_cases hB1:B.card=1
         · rw [if_pos hB1]
           obtain ⟨q,hq⟩:=Finset.card_pos.mp (by omega:0<B.card)
           exact OV (Finset.Subset.refl S)
             hA hq (hQ q (hBS hq))
         · rw [if_neg hB1]
           exact cer hA hJ (by omega)
       exact (Finset.card_le_card HB).trans (by
         simpa only [Rb,if_neg hB0,if_pos hBd] using
           Of hM hBd hca)
     · have hz:I.filter (fun i=>B⊆i.2)=∅:=by
         apply Finset.eq_empty_iff_forall_notMem.mpr
         intro i hi
         obtain ⟨hiI,hBi⟩:=Finset.mem_filter.mp hi
         exact hBS (hBi.trans (Rd (hI hiI)))
       rw [hz,Finset.card_empty]
       exact Nat.zero_le _
   · have hz:I.filter (fun i=>B⊆i.2)=∅:=by
       apply Finset.eq_empty_iff_forall_notMem.mpr
       intro i hi
       obtain ⟨hiI,hBi⟩:=Finset.mem_filter.mp hi
       have hc:=Finset.card_le_card hBi
       rw [(mR.mp (hI hiI)).2.2.1] at hc
       exact hBd hc
     simp [hz,Rb,hB0,hBd]
noncomputable def rB
  (nR Q J M d:ℕ)(θ:ℝ)(j:ℕ):ℝ:=
 (θ^j)⁻¹*(Rb nR Q J M d j:ℝ)
theorem De
  {S A:Finset G} {W:G->Finset G} {I:Finset (G × Finset G)}
  {u:G} {d M Q J:ℕ} (hI:I⊆rS S W d)
  (hM:∀ t∈S,(W t).card<=M)
  (hA:∀ t∈S,∀ q∈W t,u+t - q∈A)
  (hQ:∀ q∈S,(S.filter (fun t=>u+t - q∈A)).card<=Q)
  (hJ:CM.NB A J)
  (B:Finset G) {θ:ℝ} (Ht:0<θ):
  RM.sD I (fun i=>i.2) (fun _=>(θ^d)⁻¹) θ B<=
   rB S.card Q J M d θ B.card:=by
 rw [RS.NC I (fun i=>i.2) d θ
  (fun i hi=>(mR.mp (hI hi)).2.2.1) (ne_of_gt Ht)]
 apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg Ht.le _))
 exact_mod_cast Cx hI hM hA hQ hJ B
end GS.rb
end
section
namespace GS.RS
open scoped BigOperators Pointwise Classical
open SP rb
section RRA
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def Es(T D:Finset G)(u:G):Finset G:=
 T \ RG.oS T D u
theorem mG{T D:Finset G}{u q:G}:
  q∈Es T D u↔q∈T/\q-u∉D:=by
 simp only[Es,Finset.mem_sdiff,RG.oS,
  Finset.mem_filter]
 tauto
theorem ES(T D:Finset G)(u:G):
 Es T D u⊆T:=Finset.sdiff_subset
theorem EL {T D S:Finset G}{u:G}
  (Ht:S⊆T)(Hv:Disjoint (RG.oS T D u) S):
  S⊆Es T D u:=by
 intro q Hq
 exact Finset.mem_sdiff.mpr
  ⟨Ht Hq,fun HQ=>Finset.disjoint_left.mp Hv HQ Hq⟩
def rR (X:Finset G)(W:G->Finset G)(u t:G):Finset G:=
 if u+t∈X then W (u+t) else ∅
theorem Mw {X:Finset G}{W:G->Finset G}{u t q:G}:
  q∈rR X W u t↔u+t∈X/\q∈W (u+t):=by
 by_cases h:u+t∈X<;>simp [rR,h]
theorem rRc {X:Finset G}{W:G->Finset G}{M:ℕ}
  (hM:∀ x∈X,(W x).card=M)(u t:G):
  (rR X W u t).card<=M:=by
 by_cases h:u+t∈X
 · simp [rR,h,hM (u+t) h]
 · simp [rR,h]
theorem gE {A X:Finset G}{W:G->Finset G}
  (hA:∀ x∈X,∀ q∈W x,x-q∈A)(u t:G):
  ∀ q∈rR X W u t,u+t-q∈A:=by
 intro q hq
 obtain ⟨hx,Hw⟩:=Mw.mp hq
 exact hA (u+t) hx q Hw
theorem Ec {A T D:Finset G}{Q:ℕ}
  (hQ:∀ v:G,v∉D->(T.filter (fun t=>t-v∈A)).card<=Q)
  (u:G):
  ∀ q∈Es T D u,
   ((Es T D u).filter (fun t=>u+t-q∈A)).card<=Q:=by
 intro q hq
 have Hq:=mG.mp hq
 calc
  _<=(T.filter (fun t=>t - (q-u)∈A)).card:=by
   apply Finset.card_le_card
   intro t ht
   obtain ⟨Ht,HT⟩:=Finset.mem_filter.mp ht
   refine Finset.mem_filter.mpr ⟨ES T D u Ht,?_⟩
   have heq:t - (q-u)=u+t-q:=by abel
   rwa [heq]
  _<=_:=hQ (q-u) Hq.2
theorem rn (nR Q J M d j:ℕ) {θ:ℝ}
  (Ht:0<=θ):0<=rB nR Q J M d θ j:=by
 exact mul_nonneg (inv_nonneg.mpr (pow_nonneg Ht _)) (Nat.cast_nonneg _)
theorem RL(nR Q J M d j:ℕ)(θ:ℝ)
  (hj:d<j):rB nR Q J M d θ j=0:=by
 simp[rB,Rb,show j≠0 by omega,
  show ¬ j<=d by omega]
theorem de {n1 n2:ℕ}(hn:n1<=n2)
   (Q J M d j:ℕ){θ:ℝ}(Ht:0<=θ):
   rB n1 Q J M d θ j<=
     rB n2 Q J M d θ j:=by
 have hc:Rb n1 Q J M d j<=
     Rb n2 Q J M d j:=by
   by_cases hj:j=0
   · simp only [Rb,if_pos hj]
     exact Nat.mul_le_mul_right _ hn
   · simp only [Rb,if_neg hj,le_refl]
 apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg Ht _))
 exact_mod_cast hc
theorem Eb
  {A T D X:Finset G} {W:G->Finset G} {M d Q J nR:ℕ}
  (hT:T.card<=nR) (hM:∀ x∈X,(W x).card=M)
  (hA:∀ x∈X,∀ q∈W x,x - q∈A)
  (hQ:∀ v:G,v∉D->(T.filter (fun t=>t - v∈A)).card<=Q)
  (hJ:CM.NB A J)
  (u:G) (B:Finset G) {θ:ℝ} (Ht:0<θ):
  RM.sD
    (rS (Es T D u) (rR X W u) d)
    (fun i=>i.2) (fun _=>(θ^d)⁻¹) θ B<=
   rB nR Q J M d θ B.card:=by
 have hc:(Es T D u).card<=nR:=
  (Finset.card_le_card (ES T D u)).trans hT
 exact (rb.De
  (Finset.Subset.refl _) (fun t HT=>rRc hM u t)
  (fun t HT=>gE hA u t)
  (Ec hQ u) hJ B Ht).trans
   (de hc Q J M d B.card Ht.le)
theorem sIc {G:Type*}[AddCommGroup G][DecidableEq G]{ι:Type*}[DecidableEq ι]
  (I:Finset ι)(support:ι->Finset G)(w:ℝ)(u:G):
  si I support (fun _=>w) u=
   ((I.filter (fun i=>u∈support i)).card:ℝ)*w:=by
 unfold si
 rw [←Finset.sum_filter]
 simp [nsmul_eq_mul]
theorem cQ {G:Type*}[AddCommGroup G][DecidableEq G]{ι:Type*}[DecidableEq ι]
  (I:Finset ι)(support:ι->Finset G)(w:ℝ)(S:Finset G):
  cS I support (fun _=>w) S=
   ((I.filter (fun i=>support i⊆S)).card:ℝ)*w:=by
 classical
 unfold cS
 calc
  _=∑_i∈I.filter (fun i=>support i⊆S),w:=by
   rw [Finset.sum_filter]
   apply Finset.sum_congr rfl
   intro i _hi
   by_cases h:support i⊆S<;>simp [h]
  _=_:=by simp [nsmul_eq_mul]
theorem sil
   {T D X S:Finset G} {W:G->Finset G} {d:ℕ} {u:G} {θ:ℝ}
   (hSE:S⊆Es T D u) (hθ:0<=θ):
   si (sf T D X W d S)
       (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹) u<=
     cS (rS (Es T D u) (rR X W u) d)
       (fun i=>i.2) (fun _=>(θ^d)⁻¹) S:=by
 classical
 rw [sIc,cQ]
 have hc:
     ((sf T D X W d S).filter
       (fun i=>u∈iS i.1 i.2)).card<=
     ((rS (Es T D u) (rR X W u) d).filter
       (fun i=>i.2⊆S)).card:=by
   apply Finset.card_le_card_of_injOn (fun i:G × Finset G=>(i.1 - u,i.2))
   · intro i hi
     obtain ⟨hiF,hiu⟩:=Finset.mem_filter.mp hi
     have hi':=mT.mp hiF
     have Hr:=Mm.mp (mv.mp hi'.1).1
     have HR:i.1 - u∈i.2:=mIS.mp hiu
     have Ht:u+(i.1 - u)=i.1:=by abel
     apply Finset.mem_filter.mpr
     refine ⟨mR.mpr ⟨hSE (hi'.2.1 HR),?_,Hr.2.2,HR⟩,
       hi'.2.1⟩
     intro q hq
     apply Finset.mem_inter.mpr
     refine ⟨Mw.mpr ?_,hSE (hi'.2.1 hq)⟩
     simpa only [Ht] using And.intro Hr.1 (Hr.2.1 hq)
   · intro i _hi j Hj hij
     change (i.1 - u,i.2)=(j.1 - u,j.2) at hij
     exact Prod.ext (sub_left_inj.mp (Prod.mk.inj hij).1) (Prod.mk.inj hij).2
 apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg hθ _))
 exact_mod_cast hc
end RRA
section CCI
variable{G:Type*}[AddCommGroup G][DecidableEq G]
theorem sj {G:Type*}[AddCommGroup G][DecidableEq G]{T V:Finset G}(Hv:V⊆T)
  {θ:ℝ}(hθ:0<=θ)(hT1:θ<=1)(event:Finset G->Prop):
  bm T θ (fun S=>if Disjoint V S/\event S then 1 else 0)<=
   bm (T \ V) θ (fun S=>if event S then 1 else 0):=by
 have heq:
   bm T θ (fun S=>if Disjoint V S/\event S then 1 else 0)=
    (1-θ)^V.card*
     bm (T \ V) θ (fun S=>if event S then 1 else 0):=by
  calc
   _=bm T θ
     (fun S=>if Disjoint V S then (if event S then 1 else 0) else 0):=by
    apply bc
    intro S _hS
    by_cases hv:Disjoint V S<;>by_cases he:event S<;>simp [hv,he]
   _=_:=bA Hv θ _
 have Ht:(1-θ)^V.card<=1:=by
  have h:=pow_le_pow_left₀ (by linarith:0<=1-θ)
   (by linarith:1-θ<=1) V.card
  simpa using h
 have Hn:0<=bm (T \ V) θ (fun S=>if event S then 1 else 0):=by
  apply br _ hθ hT1
  intro S _hS
  split_ifs<;>norm_num
 rw [heq]
 simpa only [one_mul] using mul_le_mul_of_nonneg_right Ht Hn
theorem fii
   {A E0 T D X:Finset G} {W:G->Finset G}
   {M d Q J nR z:ℕ} {θ t:ℝ}
   (hT:T.card<=nR) (hM:∀ x∈X,(W x).card=M)
   (hA:∀ x∈X,∀ q∈W x,x - q∈A)
   (hQ:∀ v:G,v∉D->(T.filter (fun s=>s - v∈A)).card<=Q)
   (hJ:CM.NB A J)
   (Ht:0<θ) (hT1:θ<=1) (ht:0<t) (hz:1<=z)
   {u:G} (hu:u∈A \ E0):
   bm T θ (fun S=>
     if u∉pI A E0 S D/\
         t<si (sf T D X W d S)
           (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹) u
       then 1 else 0)<=
     ((∑ j∈Finset.range (d+1),((d*z).choose j:ℝ)*
       rB nR Q J M d θ j)/t)^z:=by
 let V:=RG.oS T D u
 let E:=Es T D u
 let I:=rS E (rR X W u) d
 let Z:=cS I (fun i=>i.2) (fun _=>(θ^d)⁻¹)
 have VT:V⊆T:=Finset.filter_subset _ _
 have Hn:∀ S,S⊆T->
     (if u∉pI A E0 S D/\
         t<si (sf T D X W d S)
           (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹) u then (1:ℝ) else 0)<=
       (if Disjoint V S/\t<Z S then 1 else 0):=by
   intro S hST
   by_cases HB:u∉pI A E0 S D/\
       t<si (sf T D X W d S)
         (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹) u
   · have Hv:Disjoint V S:=
       (fa hST (Finset.mem_sdiff.mp hu).1
         (Finset.mem_sdiff.mp hu).2).mp HB.1
     have hSE:=EL hST Hv
     have hdo:=sil (d:=d) (W:=W) (X:=X) hSE Ht.le
     have hHI:t<Z S:=HB.2.trans_le hdo
     simp only [if_pos HB,if_pos (And.intro Hv hHI),le_refl]
   · rw [if_neg HB]
     split_ifs<;>norm_num
 calc
   _<=bm T θ (fun S=>if Disjoint V S/\t<Z S then 1 else 0):=
     Bm T Ht.le hT1 Hn
   _<=bm E θ (fun S=>if t<Z S then 1 else 0):=
     sj VT Ht.le hT1 (fun S=>t<Z S)
   _<=_:=by
     apply tA E I (fun i=>i.2) (fun _=>(θ^d)⁻¹)
       Ht.le hT1 ht
       (fun _i hi=>Rd hi)
       (fun _i _hi=>inv_nonneg.mpr (pow_nonneg Ht.le d)) d z hz
       (fun _i hi=>le_of_eq (mR.mp hi).2.2.1)
     · intro j
       exact rn _ _ _ _ _ _ Ht.le
     · intro j hj
       exact RL _ _ _ _ _ _ _ hj
     · intro B
       exact Eb hT hM hA hQ hJ u B Ht
end CCI
section SSS
variable{G:Type*}[AddCommGroup G][DecidableEq G]
theorem eSS {G:Type*}[AddCommGroup G][DecidableEq G]
   (T U:Finset G){θ:ℝ}(hθ:0<=θ)(hT1:θ<=1)
   (score:Finset G->ℝ)(IL:G->Finset G->ℝ)
   (free:G->Finset G->Prop)[∀ u S,Decidable (free u S)](a ssC K:ℝ)
   (hfa:bm T θ (fun S=>if score S<a then 1 else 0)+
     bm T θ (fun S=>if ssC<(S.card:ℝ) then 1 else 0)+
     (∑u∈U,bm T θ
       (fun S=>if free u S/\K<IL u S then 1 else 0))<1):
   ∃ S⊆T,a<=score S/\(S.card:ℝ)<=ssC/\
     ∀ u∈U,free u S->IL u S<=K:=by
 by_contra HN
 have HT:∀ S,S⊆T->(1:ℝ)<=
     (if score S<a then 1 else 0)+
       (if ssC<(S.card:ℝ) then 1 else 0)+
       ∑u∈U,if free u S/\K<IL u S then 1 else 0:=by
   intro S Ht
   have hsum:(0:ℝ)<=∑u∈U,
       if free u S/\K<IL u S then 1 else 0:=by
     apply Finset.sum_nonneg
     intro u Hu
     split_ifs<;>norm_num
   have Hh0:(0:ℝ)<=if ssC<(S.card:ℝ) then 1 else 0:=by
     split_ifs<;>norm_num
   by_cases hy:score S<a
   · rw [if_pos hy]
     linarith
   · by_cases hs:ssC<(S.card:ℝ)
     · rw [if_neg hy,if_pos hs]
       linarith
     · have HB:∃ u∈U,free u S/\K<IL u S:=by
         by_contra h
         apply HN
         refine ⟨S,Ht,by linarith,by linarith,?_⟩
         intro u hu Hr
         by_contra hHI
         exact h ⟨u,hu,Hr,by linarith⟩
       obtain ⟨u,hu,HB⟩:=HB
       have Hn:(1:ℝ)<=∑v∈U,
           if free v S/\K<IL v S then 1 else 0:=by
         have hn (v:G)(Hv:v∈U):
             (0:ℝ)<=if free v S/\K<IL v S then 1 else 0:=by
           split_ifs<;>norm_num
         simpa only [if_pos HB] using Finset.single_le_sum hn hu
       simpa only [if_neg hy,if_neg hs,zero_add] using Hn
 have hm:=Bm T hθ hT1 HT
 rw [bo,ba,ba,
   bs] at hm
 linarith
omit [AddCommGroup G] in
theorem sst (T:Finset G) {nR:ℕ}
  (hT:T.card<=nR) {θ:ℝ} (Ht:0<θ) (hT1:θ<=1):
  bm T θ
   (fun S=>if 2*(nR:ℝ)*θ<(S.card:ℝ) then 1 else 0)<=1/2:=by
 rcases Nat.eq_zero_or_pos nR with rfl | hn
 · simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hT),bm,bW]
 have hm:=Sm T Ht.le hT1 (fun S=>(S.card:ℝ))
  (2*(nR:ℝ)*θ) (fun _ _=>Nat.cast_nonneg _)
 rw [MN] at hm
 have hca:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT:(T.card:ℝ)<=nR) Ht.le
 apply (le_div_iff₀ (by norm_num:(0:ℝ)<2)).2
 apply le_of_mul_le_mul_left (a:=(nR:ℝ)*θ) _ (by positivity)
 linarith only [hm,hca]
theorem vt
  [Fintype G] {A T D X:Finset G} {W:G->Finset G}
  {d M J:ℕ} {R θ a:ℝ}
  (hM:∀ x∈X,(W x).card=M)
  (WT:∀ x∈X,W x⊆T)
  (Hw:∀ x∈X,∀ q∈W x,x - q∈A)
  (hJ:CM.NB A J)
  (hR:∀ x∈X,∀ q∈W x,
   ((RG.oS T D (x - q)).card:ℝ)<=R)
  (Ht:0<θ) (hT1:θ<=1)
  (hga:a/2<((vS T D X W d).card:ℝ)):
  let I:=vS T D X W d
  let μ:=cB A.card J M d I.card θ
  bm T θ (fun S=>
   if sA I (fun i=>i.2)
    (fun i=>Fr T D i.1 i.2) d θ S<a/2 then 1 else 0)<=
   ((∑ j∈Finset.range (d+1),((d*2).choose j:ℝ)*μ j)^2 -
    (I.card:ℝ)^2+2*(I.card:ℝ)^2*((d:ℝ)*R)*θ)/
     ((I.card:ℝ) - a/2)^2:=by
 dsimp only
 have HT:=gA T Ht.le hT1 hga.le
  (sA (vS T D X W d) (fun i=>i.2)
   (fun i=>Fr T D i.1 i.2) d θ)
 have Hv:=vl (d:=d) hM WT Hw hJ hR Ht hT1
 have HB:=HT.trans Hv
 apply (le_div_iff₀ (pow_pos (sub_pos.mpr hga) 2)).mpr
 simpa only [mul_comm] using HB
end SSS
section FM
theorem nD (m d:ℕ){θ ρ C:ℝ}
  (Ht:0<θ)(Hr:0<=ρ)(hca:(m:ℝ)*ρ<=C*θ):
  (m.choose d:ℝ)*(θ^d)⁻¹*ρ^d<=C^d/(d.factorial:ℝ):=by
 have hc:(m.choose d:ℝ)<=(m:ℝ)^d/(d.factorial:ℝ):=
  Nat.choose_le_pow_div d m
 have HR:(m:ℝ)*ρ/θ<=C:=(div_le_iff₀ Ht).mpr hca
 calc
  _<=((m:ℝ)^d/(d.factorial:ℝ))*(θ^d)⁻¹*ρ^d:=
   mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (pow_nonneg Ht.le d)))
    (pow_nonneg Hr d)
  _=(((m:ℝ)*ρ/θ)^d)/(d.factorial:ℝ):=by
   rw [div_pow,mul_pow]
   ring
  _<=_:=div_le_div_of_nonneg_right
   (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) Hr) Ht.le) HR d)
   (Nat.cast_nonneg _)
theorem sdc {s:ℕ}{k θ ρ c:ℝ}
  (hk:0<k)(Hr:0<=ρ)
  (hs:(s:ℝ)<=(2*c)*k*θ)(hhR:ρ<=2/k):
  (s:ℝ)*ρ<=(4*c)*θ:=by
 calc
  _<=((2*c)*k*θ)*(2/k):=
   mul_le_mul hs hhR Hr ((Nat.cast_nonneg _).trans hs)
  _=_:=by field_simp [hk.ne'];ring
variable{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G]
theorem Nm {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] (U S:Finset G) (n d:ℕ)
  {θ C:ℝ} (Ht:0<θ)
  (hca:(S.card:ℝ)*((n:ℝ)/(U.card:ℝ))<=C*θ):
  (Fintype.card G:ℝ)*(S.card.choose d:ℝ)*(θ^d)⁻¹*
    ((n:ℝ)/(U.card:ℝ))^d<=
   (Fintype.card G:ℝ)*C^d/(d.factorial:ℝ):=by
 have Hr:0<=(n:ℝ)/(U.card:ℝ):=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 have h:=mul_le_mul_of_nonneg_left
  (nD S.card d Ht Hr hca)
  (Nat.cast_nonneg (Fintype.card G):(0:ℝ)<=Fintype.card G)
 simpa only [mul_assoc,mul_div_assoc] using h
theorem od (U S:Finset G) (n d b:ℕ)
  (hn:n<=U.card) {θ C q:ℝ} (Ht:0<θ) (hq:0<q)
  (hca:(S.card:ℝ)*((n:ℝ)/(U.card:ℝ))<=C*θ):
  uP (eS U n)
   (fun B=>∀ E⊆B,E.card<=b->
    q<(θ^d)⁻¹*∑ x:G,((rC (B \ E) S x).choose d:ℝ))<=
   (((Fintype.card G:ℝ)*C^d/(d.factorial:ℝ))/q)^(b/d):=by
 have hw:0<=(θ^d)⁻¹:=inv_nonneg.mpr (pow_nonneg Ht.le d)
 have Hr:0<=(n:ℝ)/(U.card:ℝ):=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 have Hn:0<=(Fintype.card G:ℝ)*(S.card.choose d:ℝ)*(θ^d)⁻¹*
   ((n:ℝ)/(U.card:ℝ))^d:=by positivity
 apply (ot U S n d b hn (θ^d)⁻¹ q hw hq).trans
 exact pow_le_pow_left₀ (div_nonneg Hn hq.le)
  (div_le_div_of_nonneg_right (Nm U S n d Ht hca) hq.le) _
end FM
section OS
variable{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G]
noncomputable def Rh (T D X:Finset G) (W:G->Finset G)
  (d:ℕ) (θ:ℝ) (S:Finset G):ℝ:=
 sA (vS T D X W d) (fun i=>i.2)
  (fun i=>Fr T D i.1 i.2) d θ S
noncomputable def Ri (T D X:Finset G) (W:G->Finset G)
  (d:ℕ) (θ:ℝ) (u:G) (S:Finset G):ℝ:=
 si (sf T D X W d S) (fun i=>iS i.1 i.2)
  (fun _=>(θ^d)⁻¹) u
theorem esf
   {A E0 T D X:Finset G} {W:G->Finset G} {d b:ℕ}
   {θ a ssC K:ℝ}
   (HN:∀ x∈X,∀ q∈W x,x - q∈A \ E0)
   (hθ:0<=θ) (hT1:θ<=1) (ha:0<a)
   (hK:0<=K) (HB:(b:ℝ)*K<=a/8)
   (hfa:bm T θ
       (fun S=>if Rh T D X W d θ S<a/2 then 1 else 0)+
     bm T θ (fun S=>if ssC<(S.card:ℝ) then 1 else 0)+
     (∑ u∈A \ E0,bm T θ (fun S=>
       if u∉pI A E0 S D/\K<Ri T D X W d θ u S
         then 1 else 0))<1):
   ∃ S⊆T,(S.card:ℝ)<=ssC/\
     ∀ E⊆A \ pI A E0 S D,E.card<=b->
       a/4<(θ^d)⁻¹*∑ x:G,
         ((rC ((A \ pI A E0 S D) \ E) S x).choose d:ℝ):=by
 obtain ⟨S,Ht,Hr,hsi,Hn⟩:=eSS T (A \ E0) hθ hT1
   (Rh T D X W d θ) (Ri T D X W d θ)
   (fun u S=>u∉pI A E0 S D) (a/2) ssC K (by
     simpa only using hfa)
 refine ⟨S,Ht,hsi,?_⟩
 apply Sv Ht HN hθ ha Hr
 · intro u hu
   have HU:=(Finset.mem_sdiff.mp hu).1
   have Hu:=(Finset.mem_sdiff.mp hu).2
   have he0:u∉E0:=by
     intro h
     exact Hu (Finset.mem_union.mpr (Or.inl h))
   exact Hn u (Finset.mem_sdiff.mpr ⟨HU,he0⟩) Hu
 · exact HB
 · exact hK
theorem eSF
  {A E0 T D X:Finset G}{W:G->Finset G}{d b nR:ℕ}
  {θ a K eeS eeI:ℝ}
  (HN:∀ x∈X,∀ q∈W x,x-q∈A \ E0)
  (hT:T.card<=nR)(Ht:0<θ)(hT1:θ<=1)(ha:0<a)
  (hK:0<=K)(HB:(b:ℝ)*K<=a/8)
  (Hr:bm T θ
   (fun S=>if Rh T D X W d θ S<a/2 then 1 else 0)<=eeS)
  (Hn:∀ u∈A \ E0,bm T θ (fun S=>
   if u∉pI A E0 S D/\K<Ri T D X W d θ u S
    then 1 else 0)<=eeI)
  (hsm:eeS+1/2+((A \ E0).card:ℝ)*eeI<1):
  ∃ S⊆T,(S.card:ℝ)<=2*(nR:ℝ)*θ/\
   ∀ E⊆A \ pI A E0 S D,E.card<=b->
    a/4<(θ^d)⁻¹*∑x:G,
     ((rC ((A \ pI A E0 S D) \ E) S x).choose d:ℝ):=by
 apply esf HN Ht.le hT1 ha hK HB
 have hsi:=sst T hT Ht hT1
 have hsum:=Finset.sum_le_sum Hn
 have Hsu:(∑u∈A \ E0,bm T θ (fun S=>
   if u∉pI A E0 S D/\K<Ri T D X W d θ u S
    then 1 else 0))<=((A \ E0).card:ℝ)*eeI:=by
  simpa [nsmul_eq_mul] using hsum
 linarith
end OS
end GS.RS
end
section
namespace GS.ME
open scoped BigOperators Pointwise Classical
open CM
universe u v
theorem sRC {α:Type u}{β:Type v}[Fintype α]
  (T:Finset β)(inc:α->β->Prop):
  (∑a:α,((T.filter (inc a)).card)^2)=
   ∑t∈T,∑q∈T,
    (Finset.univ.filter (fun a:α=>inc a t/\inc a q)).card:=by
 classical
 calc
  (∑a:α,((T.filter (inc a)).card)^2)=
    ∑a:α,∑t∈T,∑q∈T,
     if inc a t/\inc a q then (1:ℕ) else 0:=by
   apply Finset.sum_congr rfl
   intro a ha
   rw [pow_two]
   simp only [Finset.card_eq_sum_ones,Finset.sum_filter,
    Finset.sum_mul,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro t ht
   apply Finset.sum_congr rfl
   intro q hq
   by_cases Ht:inc a t<;>by_cases Hq:inc a q<;>simp [Ht,Hq]
  _=∑t∈T,∑q∈T,∑a:α,
     if inc a t/\inc a q then (1:ℕ) else 0:=by
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro t ht
   exact Finset.sum_comm
  _=_:=by simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
section Group
variable{G:Type u}[AddCommGroup G][DecidableEq G]
def oO (A T:Finset G)(d:G):ℕ:=
 (T.filter (fun t=>t-d∈A)).card
variable[Fintype G]
theorem Fo (A:Finset G)(t:G):
   (Finset.univ.filter (fun d:G=>t-d∈A)).card=A.card:=by
 classical
 have Ht:Finset.univ.filter (fun d:G=>t-d∈A)=
     A.image (fun a=>t-a):=by
   ext d
   simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
   constructor
   · intro hd
     exact ⟨t-d,hd,by abel⟩
   · rintro ⟨a,ha,rfl⟩
     simpa only [sub_sub_cancel] using ha
 rw [Ht]
 exact Finset.card_image_of_injective _ (fun a b h=>sub_right_inj.mp h)
theorem ccc {A:Finset G} {J:ℕ}
   (hA:NB A J) {t q:G} (Ht:t≠q):
   (Finset.univ.filter (fun d:G=>t - d∈A/\q - d∈A)).card<=J:=by
 classical
 let sources:=Finset.univ.filter (fun d:G=>t - d∈A/\q - d∈A)
 let Im:=A.filter (fun a=>a+(q - t)∈A)
 have Hr:sources.card<=Im.card:=by
   apply Finset.card_le_card_of_injOn (fun d:G=>t - d)
   · intro d hd
     have hd':=(Finset.mem_filter.mp hd).2
     apply Finset.mem_filter.mpr
     refine ⟨hd'.1,?_⟩
     have heq:(t - d)+(q - t)=q - d:=by abel
     rw [heq]
     exact hd'.2
   · intro d hd e he hde
     exact sub_right_inj.mp hde
 exact Hr.trans (hA (q - t) (sub_ne_zero.mpr Ht.symm))
theorem oE (A T:Finset G):
   (∑ d:G,oO A T d^2)=
     ∑ t∈T,∑ q∈T,
       (Finset.univ.filter (fun d:G=>t - d∈A/\q - d∈A)).card:=by
 classical
 convert (sRC (α:=G) (β:=G) T
   (fun (d t:G)=>t - d∈A)) using 1
 · apply Finset.sum_congr rfl
   intro d hd
   unfold oO
   apply congrArg (fun U:Finset G=>U.card^2)
   ext t
   simp
 · apply Finset.sum_congr rfl
   intro t ht
   apply Finset.sum_congr rfl
   intro q hq
   apply congrArg Finset.card
   ext d
   simp
theorem Oo {A:Finset G}(T:Finset G){J:ℕ}
   (hA:NB A J):
   (∑d:G,oO A T d^2)<=
     A.card*T.card+J*T.card^2:=by
 classical
 rw [oE]
 calc
   (∑t∈T,∑q∈T,
       (Finset.univ.filter (fun d:G=>t-d∈A/\q-d∈A)).card)<=
       ∑_t∈T,(A.card+J*T.card):=by
     apply Finset.sum_le_sum
     intro t ht
     calc
       (∑q∈T,
           (Finset.univ.filter (fun d:G=>t-d∈A/\q-d∈A)).card)<=
           ∑q∈T,((if q=t then A.card else 0)+J):=by
         apply Finset.sum_le_sum
         intro q hq
         by_cases Hq:q=t
         · subst q
           simp [Fo]
         · simpa only [if_neg Hq,zero_add] using
             ccc hA (Ne.symm Hq)
       _=A.card+J*T.card:=by
         simp [Finset.sum_add_distrib,ht,Nat.mul_comm]
   _=A.card*T.card+J*T.card^2:=by
     simp only [Finset.sum_const,smul_eq_mul]
     ring
noncomputable def Hc (A T:Finset G)(R:ℝ):Finset G:=by
 classical
 exact Finset.univ.filter (fun d=>R<(oO A T d:ℝ))
theorem mh{A T:Finset G}{R:ℝ}{d:G}:
  d∈Hc A T R↔R<(oO A T d:ℝ):=by
 classical
 simp[Hc]
theorem Oc{A T:Finset G}
  {R:ℝ}{d:G}(hd:d∉Hc A T R):
  (oO A T d:ℝ)<=R:=by
 simpa only[mh,not_lt] using hd
theorem HG {A:Finset G}(T:Finset G)
  {J:ℕ}(hA:NB A J){R:ℝ}(hR:0<=R):
  ((Hc A T R).card:ℝ)*R^2<=
   (A.card:ℝ)*(T.card:ℝ)+(J:ℝ)*(T.card:ℝ)^2:=by
 classical
 calc
  ((Hc A T R).card:ℝ)*R^2=
    ∑_d∈Hc A T R,R^2:=by simp
  _<=∑d∈Hc A T R,(oO A T d:ℝ)^2:=by
   apply Finset.sum_le_sum
   intro d hd
   exact pow_le_pow_left₀ hR (le_of_lt (mh.mp hd)) 2
  _<=∑d:G,(oO A T d:ℝ)^2:=by
   apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
   intro d hd hnot
   positivity
  _<=(A.card:ℝ)*(T.card:ℝ)+(J:ℝ)*(T.card:ℝ)^2:=by
   exact_mod_cast Oo T hA
end Group
end GS.ME
end
end

