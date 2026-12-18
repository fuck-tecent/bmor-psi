import Conjectures.Cuts.Refutea161d96f049cc6cfb30c85c2.Part001

section
namespace Gc
theorem fi {G:Type*}[DecidableEq G](U:Finset G)(h:ℕ):
   (U.powerset.filter (fun Y=>Y.card<=h)).card=
     ∑j∈Finset.range (h+1),U.card.choose j:=by
 have ssR:U.powerset.filter (fun Y=>Y.card<=h)=
     (Finset.range (h+1)).biUnion (fun j=>U.powersetCard j):=by
   ext Y
   simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_biUnion,Finset.mem_range,
     Nat.lt_succ_iff,Finset.mem_powersetCard]
   constructor
   · rintro ⟨hY,hc⟩
     exact ⟨_,hc,hY,rfl⟩
   · rintro ⟨j,hj,hY,rfl⟩
     exact ⟨hY,hj⟩
 rw [ssR,Finset.card_biUnion (U.pairwise_disjoint_powersetCard.set_pairwise _)]
 simp only [Finset.card_powersetCard]
theorem csl (N h:ℕ):
  (∑ j∈Finset.range (h+1),N.choose j)<=(2*max 1 N)^h:=by
 calc
  _<=∑ _j∈Finset.range (h+1),(max 1 N)^h:=by
   apply Finset.sum_le_sum
   intro j hj
   exact (Nat.choose_le_pow N j).trans ((pow_le_pow_left' (le_max_right 1 N) j).trans
    (pow_le_pow_right' (le_max_left 1 N) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
  _=(h+1)*(max 1 N)^h:=by simp
  _<=_:=by rw [mul_pow];exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self
end Gc
namespace GS
abbrev PI:={p:ℕ//p.Prime}
end GS
section No
instance GS.Px (p:GS.PI):
 NeZero (p:ℕ):=⟨p.property.ne_zero⟩
section
namespace GS
open scoped BigOperators Pointwise
universe u v
def Hs{G:Type v}[AddCommGroup G][DecidableEq G][Fintype G]
  (A T:Finset G):Finset G:=
 Finset.univ \(A+T)
noncomputable def bW{α:Type u}[DecidableEq α]
  (U sEL:Finset α)(θ:ℝ):ℝ:=
 θ^sEL.card*(1-θ)^(U \ sEL).card
noncomputable def bm{α:Type u}[DecidableEq α]
  (U:Finset α)(θ:ℝ)(f:Finset α->ℝ):ℝ:=
 ∑sEL∈U.powerset,bW U sEL θ*f sEL
def pI{G:Type v}[AddCommGroup G][DecidableEq G]
  (A E0 S D:Finset G):Finset G:=
 E0∪(A∩(S-D))
theorem en{α:Type u}{U:Finset α}{k:ℕ}:
  (eS U k).Nonempty↔k<=U.card:=by
 exact Finset.powersetCard_nonempty
end GS
end
section
namespace GS
open scoped BigOperators Pointwise
universe u v
variable{α:Type u}{ι:Type v}
theorem uN(sample:Finset α)(event:α->Prop):
  0<=uP sample event:=by
 classical
 unfold uP
 positivity
theorem um (sample:Finset α)(P Q:α->Prop)
  (h:∀ a∈sample,P a->Q a):
  uP sample P<=uP sample Q:=by
 classical
 have hf:sample.filter P⊆sample.filter Q:=by
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨has,hPa⟩
  exact Finset.mem_filter.mpr ⟨has,h a has hPa⟩
 unfold uP
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg sample.card)
 exact_mod_cast Finset.card_le_card hf
theorem uL (sample:Finset α)(P Q:α->Prop):
  uP sample (fun a=>P a\/Q a)<=
   uP sample P+uP sample Q:=by
 classical
 have hf:sample.filter (fun a=>P a\/Q a)⊆
   sample.filter P∪sample.filter Q:=by
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨has,hPa | Hq⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨has,hPa⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨has,Hq⟩)
 have hc:(sample.filter (fun a=>P a\/Q a)).card<=
   (sample.filter P).card+(sample.filter Q).card:=
  (Finset.card_le_card hf).trans (Finset.card_union_le _ _)
 have Hr:((sample.filter (fun a=>P a\/Q a)).card:ℝ)<=
   ((sample.filter P).card:ℝ)+((sample.filter Q).card:ℝ):=by
  exact_mod_cast hc
 simp only [uf,←add_div]
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg sample.card)
 exact Hr
theorem uU (sample:Finset α)(P Q:α->Prop):
  uP sample (fun a=>P a\/Q a)<=
   uP sample P+uP sample Q:=
 uL sample P Q
theorem US (sample:Finset α)(I:Finset ι)
  (event:ι->α->Prop):
  uP sample (fun a=>∃ i∈I,event i a)<=
   ∑i∈I,uP sample (event i):=by
 classical
 induction I using Finset.induction_on with
 | empty=>simp [uP]
 | @insert i I hi ih=>
   calc
    uP sample (fun a=>∃ j∈insert i I,event j a)=
     uP sample (fun a=>event i a\/∃ j∈I,event j a):=by
      apply uc
      intro a ha
      simp
    _<=uP sample (event i)+
     uP sample (fun a=>∃ j∈I,event j a):=
      uL _ _ _
    _<=uP sample (event i)+
     ∑j∈I,uP sample (event j):=add_le_add le_rfl ih
    _=∑j∈insert i I,uP sample (event j):=by simp [hi]
theorem ua (sample:Finset α)(P:α->Prop)
  (hs:sample.Nonempty):
  uP sample P+uP sample (fun a=>¬ P a)=1:=by
 classical
 have hc:(sample.card:ℝ)≠0:=by
  exact_mod_cast hs.card_pos.ne'
 unfold uP
 rw [←add_div,←Nat.cast_add,Finset.card_filter_add_card_filter_not,div_self hc]
theorem ur (sample:Finset α)(P:α->Prop)
  (hs:sample.Nonempty):
  uP sample (fun a=>¬ P a)=1-uP sample P:=by
 have h:=ua sample P hs
 linarith
theorem Un (sample:Finset α) (f:α->ℝ)
  (hf:∀ a∈sample,0<=f a):
  0<=uM sample f:=by
 unfold uM
 exact div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg sample.card)
theorem Uf (sample:Finset α) (f g:α->ℝ)
  (hfg:∀ a∈sample,f a<=g a):
  uM sample f<=uM sample g:=by
 unfold uM
 exact div_le_div_of_nonneg_right (Finset.sum_le_sum hfg) (Nat.cast_nonneg sample.card)
theorem uC (sample:Finset α)(hs:sample.Nonempty)(c:ℝ):
  uM sample (fun _=>c)=c:=by
 have hc:(sample.card:ℝ)≠0:=by
  exact_mod_cast hs.card_pos.ne'
 simp [uM,nsmul_eq_mul,hc]
theorem uu (sample:Finset α)
  (f:α->ℝ)(t:ℝ)(hf:∀ a∈sample,0<=f a)(_ht:0<=t):
  t*uP sample (fun a=>t<=f a)<=uM sample f:=by
 classical
 have hsum:(∑a∈sample,if t<=f a then t else 0)<=∑a∈sample,f a:=by
  apply Finset.sum_le_sum
  intro a ha
  split_ifs with Ht
  · exact Ht
  · exact hf a ha
 have hi:(∑a∈sample,if t<=f a then t else 0)=
   t*((sample.filter (fun a=>t<=f a)).card:ℝ):=by
  rw [←Finset.sum_filter]
  simp [mul_comm]
 rw [hi] at hsum
 unfold uP uM
 rw [←mul_div_assoc]
 exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg sample.card)
theorem ud (sample:Finset α)
  (f:α->ℝ)(t:ℝ)(hf:∀ a∈sample,0<=f a)(ht:0<t):
  uP sample (fun a=>t<=f a)<=uM sample f/t:=by
 apply (le_div_iff₀ ht).2
 simpa only [mul_comm] using
  uu sample f t hf ht.le
theorem ue (sample:Finset α)
  (event:α->Prop)(f:α->ℝ)(t:ℝ)
  (hf:∀ a∈sample,0<=f a)(ht:0<t)
  (Hv:∀ a∈sample,event a->t<=f a):
  uP sample event<=uM sample f/t:=
 (um sample event (fun a=>t<=f a) Hv).trans
  (ud sample f t hf ht)
end GS
end
section
namespace GS.Integration
open scoped Pointwise
open Filter Topology
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def SO(A:Finset G)(c:ℕ)(M:ℝ)(e:ℕ)(γ:ℝ):Prop:=
 ∀ T:Finset G,T.card<=c->∀ X:Finset G,X.card<=e->
  (∀ x:G,x∉X->(rC A T x:ℝ)<=M)->
  γ*(Fintype.card G:ℝ)<=((Hs A T).card:ℝ)
end GS.Integration
end
section
namespace GS.RG
open scoped BigOperators Pointwise
variable{G:Type*}[AddCommGroup G][DecidableEq G]
theorem rp (A D:Finset G)(t:G):
   rC A D t=rC D A t:=by
 classical
 unfold rC
 apply Finset.card_bij (fun d _hd=>t-d)
 · intro d hd
   rcases Finset.mem_filter.mp hd with ⟨hdD,Ht⟩
   exact Finset.mem_filter.mpr ⟨Ht,by simpa using hdD⟩
 · intro d hd e he hde
   exact sub_right_inj.mp hde
 · intro u hu
   rcases Finset.mem_filter.mp hu with ⟨Hu,HT⟩
   refine ⟨t-u,Finset.mem_filter.mpr ⟨HT,?_⟩,?_⟩
   · simpa using Hu
   · simp
variable[Fintype G]
end GS.RG
end
section
namespace GS.SP
open scoped BigOperators Pointwise Classical
universe u v w
section La
variable{α:Type u}[DecidableEq α]
theorem bw (T S:Finset α) {θ:ℝ}
  (Ht:0<=θ) (hT1:θ<=1):
  0<=bW T S θ:=by
 exact mul_nonneg (pow_nonneg Ht _) (pow_nonneg (sub_nonneg.mpr hT1) _)
theorem Bw (T:Finset α) (θ:ℝ):
  (∑ S∈T.powerset,bW T S θ)=1:=by
 have Ht:θ+(1 - θ)=1:=by ring
 simpa [bW,Finset.prod_const,Ht] using
  (Finset.prod_add (fun _:α=>θ) (fun _:α=>1 - θ) T).symm
theorem bo (T:Finset α)(θ:ℝ):
  bm T θ (fun _=>1)=1:=by
 simpa [bm] using Bw T θ
theorem Bc (T:Finset α)(θ c:ℝ):
  bm T θ (fun _=>c)=c:=by
 unfold bm
 rw [←Finset.sum_mul,Bw,one_mul]
theorem bc (T:Finset α)(θ:ℝ)
  {f g:Finset α->ℝ}(h:∀ S,S⊆T->f S=g S):
  bm T θ f=bm T θ g:=by
 apply Finset.sum_congr rfl
 intro S hS
 rw [h S (Finset.mem_powerset.mp hS)]
theorem BM (T:Finset α)(θ c:ℝ)
  (f:Finset α->ℝ):
  bm T θ (fun S=>c*f S)=c*bm T θ f:=by
 simp only [bm,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro S _
 ring
theorem bs {ι:Type v}(T:Finset α)(θ:ℝ)
  (I:Finset ι)(f:ι->Finset α->ℝ):
  bm T θ (fun S=>∑i∈I,f i S)=
   ∑i∈I,bm T θ (f i):=by
 simp only [bm,Finset.mul_sum]
 rw [Finset.sum_comm]
theorem br (T:Finset α){θ:ℝ}
  (Ht:0<=θ)(hT1:θ<=1){f:Finset α->ℝ}
  (hf:∀ S,S⊆T->0<=f S):
  0<=bm T θ f:=by
 apply Finset.sum_nonneg
 intro S hS
 exact mul_nonneg (bw T S Ht hT1)
  (hf S (Finset.mem_powerset.mp hS))
theorem Bm (T:Finset α){θ:ℝ}
  (Ht:0<=θ)(hT1:θ<=1){f g:Finset α->ℝ}
  (hfg:∀ S,S⊆T->f S<=g S):
  bm T θ f<=bm T θ g:=by
 apply Finset.sum_le_sum
 intro S hS
 exact mul_le_mul_of_nonneg_left (hfg S (Finset.mem_powerset.mp hS))
  (bw T S Ht hT1)
theorem bI {U:Finset α}{x:α}(hx:x∉U)(θ:ℝ)(f:Finset α->ℝ):
   bm (insert x U) θ f=
     (1-θ)*bm U θ f+θ*bm U θ (fun B=>f (insert x B)):=by
 simp only [bm,Finset.sum_powerset_insert hx,Finset.mul_sum]
 apply congrArg₂ (·+·)<;>apply Finset.sum_congr rfl<;>intro B hB
 · have Hx:=Finset.notMem_mono (Finset.mem_powerset.mp hB) hx
   have HX:x∉U \ B:=fun h=>hx (Finset.mem_sdiff.mp h).1
   rw [bW,Finset.insert_sdiff_of_notMem _ Hx,Finset.card_insert_of_notMem HX]
   simp only [bW,pow_succ]
   ring
 · have Hx:=Finset.notMem_mono (Finset.mem_powerset.mp hB) hx
   rw [bW,Finset.insert_sdiff_insert,Finset.sdiff_insert_of_notMem hx,
     Finset.card_insert_of_notMem Hx]
   simp only [bW,pow_succ]
   ring
theorem Bu (U S:Finset α)(hd:Disjoint U S)
  (θ:ℝ)(f:Finset α->ℝ):
  bm (U∪S) θ f=bm U θ
   (fun B=>bm S θ (fun C=>f (B∪C))):=by
 induction U using Finset.induction_on generalizing f with
 | empty=>simp [bm,bW]
 | @insert x U hx ih=>
  obtain ⟨Hx,Hu⟩:=Finset.disjoint_insert_left.mp hd
  have HX:x∉U∪S:=by simp [hx,Hx]
  rw [Finset.insert_union,bI HX,bI hx,
   ih Hu,ih Hu]
  simp only [Finset.insert_union]
theorem BP {U S C:Finset α}(hS:S⊆U)(hC:C⊆S)
   (θ:ℝ)(f:Finset α->ℝ):
   bm U θ (fun B=>if B∩S=C then f B else 0)=
     bW S C θ*bm (U \ S) θ (fun B=>f (B∪C)):=by
 conv_lhs=>rw [←Finset.sdiff_union_of_subset hS,Bu _ _ Finset.sdiff_disjoint]
 rw [←BM]
 apply bc
 intro B hB
 have hd:=(Finset.subset_sdiff.mp hB).2
 have inter (D)(hD:D⊆S):(B∪D)∩S=D:=by
   rw [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp hd,
     Finset.empty_union,Finset.inter_eq_left.mpr hD]
 unfold bm
 rw [Finset.sum_eq_single_of_mem C (Finset.mem_powerset.mpr hC)]
 · simp [inter C hC]
 · intro D hD Hn
   simp [inter D (Finset.mem_powerset.mp hD),Hn]
theorem bA {T V:Finset α}(Hv:V⊆T)(θ:ℝ)(f:Finset α->ℝ):
  bm T θ (fun B=>if Disjoint V B then f B else 0)=
   (1-θ)^V.card*bm (T \ V) θ f:=by
 simpa only [←Finset.disjoint_iff_inter_eq_empty,disjoint_comm,bW,
  Finset.card_empty,pow_zero,one_mul,Finset.sdiff_empty,Finset.union_empty] using
  BP Hv (Finset.empty_subset V) θ f
theorem Bs {T Q:Finset α}(Hq:Q⊆T)(θ:ℝ):
  bm T θ (fun B=>if Q⊆B then 1 else 0)=θ^Q.card:=by
 simpa [Finset.inter_eq_right,bW,bo] using
  BP Hq (Finset.Subset.refl Q) θ (fun _=>1)
theorem bB {T Q V:Finset α}
  (Hq:Q⊆T)(Hv:V⊆T)(QV:Disjoint Q V)(θ:ℝ):
  bm T θ (fun S=>if Q⊆S/\Disjoint V S then 1 else 0)=
   θ^Q.card*(1-θ)^V.card:=by
 rw [mul_comm,←Bs (Finset.subset_sdiff.mpr ⟨Hq,QV⟩) θ,
  ←bA Hv]
 apply bc
 intro S _
 split_ifs<;>simp_all
theorem bR (U S:Finset α)(θ:ℝ)(f:Finset α->ℝ):
   bm U θ (fun B=>f (B \ S))=bm (U \ S) θ f:=by
 induction U using Finset.induction_on generalizing f with
 | empty=>simp [bm]
 | @insert x U hx ih=>
   rw [bI hx,ih]
   by_cases h:x∈S
   · simp only [Finset.insert_sdiff_of_mem _ h,ih]
     ring
   · rw [Finset.insert_sdiff_of_notMem _ h,bI (fun Hx=>hx (Finset.mem_sdiff.mp Hx).1)]
     simp only [Finset.insert_sdiff_of_notMem _ h]
     rw [ih (fun B=>f (insert x B))]
theorem BL {U S:Finset α}(Hu:S⊆U)
  (θ:ℝ)(f:Finset α->ℝ):
  bm U θ (fun B=>(if S⊆B then 1 else 0)*f (B \ S))=
   θ^S.card*bm U θ (fun B=>f (B \ S)):=by
 have h:=BP Hu (Finset.Subset.refl S) θ (fun B=>f (B \ S))
 simp only [Finset.inter_eq_right,Finset.union_sdiff_distrib,Finset.sdiff_self,
  Finset.union_empty,bW,Finset.card_empty,pow_zero,mul_one] at h
 simp only [ite_mul,one_mul,zero_mul,h,bR,Finset.sdiff_idem]
end La
end GS.SP
end
section
namespace GS.DS
open scoped BigOperators
universe u v w
theorem fh (N n s j:ℕ) (Hn:n<=N):
  fR (N - s) (n - s) j<=fR N n j:=by
 induction j with
 | zero=>simp [fZ]
 | succ j ih=>
   rw [fl,fl]
   have Ht:
     (((n - s) - j:ℕ):ℝ)/(((N - s) - j:ℕ):ℝ)<=
      ((n - j:ℕ):ℝ)/((N - j:ℕ):ℝ):=by
    simpa only [Nat.sub_sub,Nat.add_comm] using
     sb (N - j) (n - j) s (Nat.sub_le_sub_right Hn j)
   exact mul_le_mul Ht ih (fN _ _ _) (by positivity)
theorem dA (n a b:ℕ):
  n.descFactorial (a+b)=n.descFactorial a*(n-a).descFactorial b:=by
 induction b with
 | zero=>simp
 | succ b ih=>
   rw [Nat.add_succ,Nat.descFactorial_succ,ih,Nat.descFactorial_succ,
    Nat.sub_sub]
   ring
theorem FD (N n a b:ℕ):
  fR N n (a+b)=
   fR N n a*fR (N - a) (n - a) b:=by
 simp only [fR,dA,Nat.cast_mul]
 exact mul_div_mul_comm _ _ _ _
theorem fE (N n a b:ℕ)(Hn:n<=N):
  fR N n (a+b)<=fR N n a*fR N n b:=by
 rw [FD]
 exact mul_le_mul_of_nonneg_left (fh N n a b Hn)
  (fN _ _ _)
theorem fL (N n j:ℕ) (Hn:n<=N):
  fR N n j<=((n:ℝ)/(N:ℝ))^j:=by
 induction j with
 | zero=>simp [fZ]
 | succ j ih=>
   rw [fl,pow_succ']
   exact mul_le_mul (sb N n j Hn) ih
    (fN _ _ _) (by positivity)
theorem FE {κ:Type w} (J:Finset κ)
  (size:κ->ℕ) (N n:ℕ) (Hn:n<=N):
  fR N n (∑ j∈J,size j)<=∏ j∈J,fR N n (size j):=by
 classical
 induction J using Finset.induction_on with
 | empty=>simp [fZ]
 | @insert a J ha ih=>
   rw [Finset.sum_insert ha,Finset.prod_insert ha]
   exact (fE N n (size a) (∑ j∈J,size j) Hn).trans
    (mul_le_mul_of_nonneg_left ih (fN _ _ _))
theorem EP {α:Type u}
  (U S:Finset α) (k:ℕ) (Hu:S⊆U) (hk:k<=U.card):
  uP (eS U k) (fun B=>S⊆B)<=
   ((k:ℝ)/(U.card:ℝ))^S.card:=by
 rw [er U S k Hu hk]
 exact fL U.card k S.card hk
theorem DI {α:Type u} {κ:Type w}
  [DecidableEq α] (U:Finset α) (k:ℕ) (J:Finset κ)
  (support:κ->Finset α) (hk:k<=U.card)
  (HB:∀ j∈J,support j⊆U)
  (hdi:(J:Set κ).PairwiseDisjoint support):
  uP (eS U k) (fun B=>J.biUnion support⊆B)<=
   ∏ j∈J,uP (eS U k) (fun B=>support j⊆B):=by
 classical
 have Hu:J.biUnion support⊆U:=Finset.biUnion_subset.mpr HB
 rw [er U _ k Hu hk,
  Finset.card_biUnion hdi]
 calc
  fR U.card k (∑ j∈J,(support j).card)<=
    ∏ j∈J,fR U.card k (support j).card:=
   FE J (fun j=>(support j).card) U.card k hk
  _=∏ j∈J,uP (eS U k) (fun B=>support j⊆B):=by
   apply Finset.prod_congr rfl
   intro j hj
   exact (er U _ k (HB j hj) hk).symm
theorem mo{α:Type u}{ι:Type v}
   (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)
   (hw:∀ i∈I,0<=weight i){B C:Finset α}(hBC:B⊆C):
   cS I support weight B<=cS I support weight C:=by
 classical
 unfold cS
 apply Finset.sum_le_sum
 intro i hi
 by_cases hiB:support i⊆B
 · simp[hiB,hiB.trans hBC]
 · simp only[hiB,↓reduceIte]
   split_ifs<;>simp_all
noncomputable def tS {α:Type u}{ι:Type v}{κ:Type w}
  [Fintype κ](support:ι->Finset α)(f:κ->ι):Finset α:=by
 classical
 exact Finset.univ.biUnion (fun j=>support (f j))
theorem tU {α:Type u}{ι:Type v}{κ:Type w}
  [DecidableEq α][Fintype κ](support:ι->Finset α)(f:κ->ι):
  tS support f=Finset.univ.biUnion (fun j=>support (f j)):=by
 classical
 ext x
 simp [tS]
def tD {α:Type u} {ι:Type v} {κ:Type w}
  (support:ι->Finset α) (f:κ->ι):Prop:=
 Pairwise (fun a b=>Disjoint (support (f a)) (support (f b)))
noncomputable def om {α:Type u}{ι:Type v}
  (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)
  (r:ℕ)(B:Finset α):ℝ:=by
 classical
 exact∑f:Fin r->I,
  if tD (fun i:I=>support i) f/\
    tS (fun i:I=>support i) f⊆B then
   ∏j,weight (f j)
  else 0
theorem On {α:Type u} {ι:Type v}
  (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
  (hw:∀ i∈I,0<=weight i) (r:ℕ) (B:Finset α):
  0<=om I support weight r B:=by
 classical
 unfold om
 apply Finset.sum_nonneg
 intro f hf
 split_ifs
 · exact Finset.prod_nonneg (fun j _=>hw (f j) (f j).property)
 · exact le_rfl
theorem TC {α:Type u}{ι:Type v}
  [DecidableEq α](support:ι->Finset α){r:ℕ}(i:ι)(f:Fin r->ι):
  tS support (Fin.cons i f)=support i∪tS support f:=by
 classical
 ext x
 simp [tS,Fin.exists_fin_succ]
theorem Tc {α:Type u} {ι:Type v}
   (support:ι->Finset α) {r:ℕ} (i:ι) (f:Fin r->ι):
   tD support (Fin.cons i f)↔
     (∀ j,Disjoint (support i) (support (f j)))/\tD support f:=by
 constructor
 · intro h
   constructor
   · intro j
     exact h (by
       intro heq
       have hv:=congrArg Fin.val heq
       simp only [Fin.val_zero,Fin.val_succ] at hv
       omega:(0:Fin (r+1))≠j.succ)
   · intro a b hab
     exact h (by simpa using hab:a.succ≠b.succ)
 · rintro ⟨hhe,Ht⟩ a b hab
   cases a using Fin.cases<;>cases b using Fin.cases
   · exact (hab rfl).elim
   · simpa using hhe _
   · simpa using (hhe _).symm
   · exact Ht (by simpa using hab)
theorem TR {α:Type u} {ι:Type v}
  [DecidableEq α] (support:ι->Finset α) {r:ℕ}
  (i:ι) (f:Fin r->ι) (B:Finset α):
  (tD support (Fin.cons i f)/\
   tS support (Fin.cons i f)⊆B)↔
   support i⊆B/\tD support f/\tS support f⊆B \ support i:=by
 classical
 rw [Tc,TC,Finset.union_subset_iff,Finset.subset_sdiff]
 have hdi:(∀ j,Disjoint (support i) (support (f j)))↔
   Disjoint (tS support f) (support i):=by
  simp only [tS,Finset.disjoint_biUnion_left,Finset.mem_univ,forall_const]
  simp only [disjoint_comm]
 rw [hdi]
 tauto
theorem oz{α:Type u}{ι:Type v}
  (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)(B:Finset α):
  om I support weight 0 B=1:=by
 classical
 simp[om,tD,Pairwise,tS]
theorem os {α:Type u} {ι:Type v} [DecidableEq α]
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (r:ℕ) (B:Finset α):
   om I support weight (r+1) B=
     ∑ i∈I,if support i⊆B then
       weight i*om I support weight r (B \ support i) else 0:=by
 classical
 rw [← Finset.sum_coe_sort I]
 unfold om
 rw [← (Fin.consEquiv (fun _:Fin (r+1)=>I)).sum_comp]
 rw [Fintype.sum_prod_type]
 apply Finset.sum_congr rfl
 intro i hi
 have Hn (f:Fin r->I):
     (Fin.consEquiv (fun _:Fin (r+1)=>I)) (i,f)=Fin.cons i f:=rfl
 simp only [Hn,TR]
 by_cases hiB:support i⊆B
 · simp only [hiB,true_and,↓reduceIte]
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro f hf
   rw [Fin.prod_univ_succ]
   simp only [Fin.cons_zero,Fin.cons_succ]
   split_ifs<;>simp_all
 · simp [hiB]
theorem PW {α:Type u} {ι:Type v}
   [DecidableEq α] (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (hw:∀ i∈I,0<=weight i) (d:ℕ)
   (hd:∀ i∈I,(support i).card<=d) (r:ℕ)
   (B:Finset α) (t:ℝ) (ht:0<=t)
   (Hr:∀ E⊆B,E.card<=d*r->t<=cS I support weight (B \ E)):
   t^r<=om I support weight r B:=by
 classical
 induction r generalizing B with
 | zero=>simp [oz]
 | succ r ih=>
   have hb:t<=cS I support weight B:=by
     simpa using Hr ∅ (Finset.empty_subset B) (by simp)
   rw [pow_succ',os]
   apply (mul_le_mul_of_nonneg_right hb (pow_nonneg ht r)).trans
   simp only [cS,Finset.sum_mul,ite_mul,zero_mul]
   apply Finset.sum_le_sum
   intro i hi
   split_ifs with hs
   · apply mul_le_mul_of_nonneg_left _ (hw i hi)
     apply ih
     intro E hE hc
     have HR:=(Finset.card_union_le (support i) E).trans (Nat.add_le_add (hd i hi) hc)
     simpa only [sdiff_sdiff_left,Finset.sup_eq_union] using Hr (support i∪E)
       (Finset.union_subset hs (hE.trans Finset.sdiff_subset))
       (by simpa [Nat.mul_succ,Nat.add_comm] using HR)
   · exact le_rfl
theorem Ol {α:Type u} {ι:Type v} [DecidableEq α]
   (U:Finset α) (k:ℕ) (hk:k<=U.card)
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i) (r:ℕ):
   uM (eS U k) (om I support weight r)<=
     (uM (eS U k) (cS I support weight))^r:=by
 classical
 have Hn:uM (eS U k) (cS I support weight)=
     ∑ i:I,weight i*uP (eS U k) (fun B=>support i⊆B):=by
   rw [uS]
   exact (Finset.sum_coe_sort I
     (fun i=>weight i*uP (eS U k) (fun B=>support i⊆B))).symm
 rw [Hn,Fintype.sum_pow]
 unfold om
 rw [Us]
 apply Finset.sum_le_sum
 intro f hf
 have Hw:0<=∏ j:Fin r,weight (f j):=
   Finset.prod_nonneg (fun j _=>hw (f j) (f j).property)
 by_cases hdi:tD (fun i:I=>support i) f
 · simp only [hdi,true_and]
   rw [UM]
   have Hr:uP (eS U k)
       (fun B=>tS (fun i:I=>support i) f⊆B)<=
       ∏ j:Fin r,uP (eS U k) (fun B=>support (f j)⊆B):=by
     rw [tU]
     apply DI U k Finset.univ
       (fun j:Fin r=>support (f j)) hk
     · intro j hj
       exact HB (f j) (f j).property
     · intro a ha b hb hab
       exact hdi hab
   calc
     (∏ j:Fin r,weight (f j))*
         uP (eS U k)
           (fun B=>tS (fun i:I=>support i) f⊆B)<=
         (∏ j:Fin r,weight (f j))*
           ∏ j:Fin r,uP (eS U k) (fun B=>support (f j)⊆B):=
       mul_le_mul_of_nonneg_left Hr Hw
     _=∏ j:Fin r,
         weight (f j)*uP (eS U k) (fun B=>support (f j)⊆B):=by
       rw [Finset.prod_mul_distrib]
 · simp only [hdi,false_and,↓reduceIte,uz]
   exact Finset.prod_nonneg (fun j _=>
     mul_nonneg (hw (f j) (f j).property) (uN _ _))
theorem wb {α:Type u} {ι:Type v} [DecidableEq α]
   (U:Finset α) (k:ℕ) (hk:k<=U.card)
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i)
   (d:ℕ) (hd:∀ i∈I,(support i).card<=d)
   (r:ℕ) (t:ℝ) (ht:0<t):
   uP (eS U k)
     (fun B=>∀ E⊆B,E.card<=d*r->t<cS I support weight (B \ E))<=
     (uM (eS U k) (cS I support weight)/t)^r:=by
 classical
 calc
   uP (eS U k)
       (fun B=>∀ E⊆B,E.card<=d*r->t<cS I support weight (B \ E))<=
       uM (eS U k) (om I support weight r)/t^r:=by
     apply ue
     · intro B hB
       exact On I support weight hw r B
     · exact pow_pos ht r
     · intro B hB HR
       apply PW I support weight hw d hd r B t ht.le
       intro E hE Hr
       exact (HR E hE Hr).le
   _<=(uM (eS U k) (cS I support weight))^r/t^r:=
     div_le_div_of_nonneg_right (Ol U k hk I support weight HB hw r)
       (pow_nonneg ht.le r)
   _=(uM (eS U k) (cS I support weight)/t)^r:=
     (div_pow _ _ _).symm
end GS.DS
end
section
namespace GS.CM
open scoped BigOperators Pointwise
universe u v
section Sk
variable{α:Type u}{ι:Type v}[DecidableEq α]
theorem fM
  (A:Finset α) (I:Finset ι) (support:ι->Finset α) (j r:ℕ)
  (Hn:∀ i∈I,(support i).Nonempty)
  (Hr:∀ i∈I,(support i).card<=j)
  (HB:∀ E:Finset α,E⊆A->E.card<=j*r->
   ∃ i∈I,support i⊆A \ E):
  (r.factorial:ℝ)<=
   DS.om I support (fun _=>1) r A:=by
 classical
 induction r generalizing A with
 | zero=>simp [DS.oz]
 | succ r ih=>
  let Q:=I.filter (fun i=>support i⊆A)
  have hQ:r+1<=Q.card:=by
   by_contra! small
   let E:=Q.biUnion support
   have hEA:E⊆A:=Finset.biUnion_subset.mpr fun i hi=>(Finset.mem_filter.mp hi).2
   have hb:E.card<=j*(r+1):=calc
    _<=∑ i∈Q,(support i).card:=Finset.card_biUnion_le
    _<=∑ _i∈Q,j:=Finset.sum_le_sum fun i hi=>Hr i (Finset.mem_filter.mp hi).1
    _<=_:=by simpa [Nat.mul_comm] using Nat.mul_le_mul_right j small.le
   obtain ⟨i,hi,HR⟩:=HB E hEA hb
   obtain ⟨x,hx⟩:=Hn i hi
   exact (Finset.mem_sdiff.mp (HR hx)).2 (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_filter.mpr ⟨hi,HR.trans Finset.sdiff_subset⟩,hx⟩)
  rw [DS.os]
  simp only [one_mul,← Finset.sum_filter]
  calc
   ((r+1).factorial:ℝ)=(r+1:ℕ)*(r.factorial:ℝ):=by simp [Nat.factorial_succ]
   _<=(Q.card:ℝ)*(r.factorial:ℝ):=by gcongr
   _=∑ _i∈Q,(r.factorial:ℝ):=by simp
   _<=_:=by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hiI,hsA⟩:=Finset.mem_filter.mp hi
    apply ih
    intro E hE hb
    have hca:=(Finset.card_union_le (support i) E).trans (Nat.add_le_add (Hr i hiI) hb)
    have h:=HB (support i∪E) (Finset.union_subset hsA (hE.trans Finset.sdiff_subset))
     (by simpa [Nat.mul_succ,Nat.add_comm] using hca)
    simpa only [sdiff_sdiff_left,Finset.sup_eq_union] using h
theorem ub
   (U:Finset α) (k:ℕ) (hk:k<=U.card)
   (I:Finset ι) (support:ι->Finset α)
   (HB:∀ i∈I,support i⊆U)
   (Hn:∀ i∈I,(support i).Nonempty)
   (j:ℕ) (Hr:∀ i∈I,(support i).card<=j) (r:ℕ):
   uP (eS U k)
     (fun A=>∀ E:Finset α,E⊆A->E.card<=j*r->
       ∃ i∈I,support i⊆A \ E)<=
     (uM (eS U k) (cS I support (fun _=>1)))^r/
       (r.factorial:ℝ):=by
 classical
 calc
   uP (eS U k)
       (fun A=>∀ E:Finset α,E⊆A->E.card<=j*r->
         ∃ i∈I,support i⊆A \ E)<=
       uM (eS U k)
           (DS.om I support (fun _=>1) r)/
         (r.factorial:ℝ):=by
     apply ue
     · intro A hA
       exact DS.On I support (fun _=>1)
         (fun _ _=>zero_le_one) r A
     · exact_mod_cast Nat.factorial_pos r
     · intro A hA HR
       exact fM A I support j r
         Hn Hr HR
   _<=(uM (eS U k)
         (cS I support (fun _=>1)))^r/(r.factorial:ℝ):=
     div_le_div_of_nonneg_right
       (DS.Ol U k hk I support (fun _=>1)
         HB (fun _ _=>zero_le_one) r)
       (Nat.cast_nonneg r.factorial)
end Sk
theorem rk
  (N k:ℕ) (Hk:0<k) (hk:k<=N) (HK:k^2<=N):
  (N:ℝ)*DS.fR N k 6<=1/(k:ℝ)^4:=by
 have Hr:(0:ℝ)<k:=by exact_mod_cast Hk
 have Hn:(0:ℝ)<N:=by exact_mod_cast Hk.trans_le hk
 have Hq:(k:ℝ)^2<=N:=by exact_mod_cast HK
 have HR:(k:ℝ)/(N:ℝ)<=1/(k:ℝ):=by
  apply (div_le_div_iff₀ Hn Hr).mpr
  simpa only [pow_two,one_mul] using Hq
 have HQ:(k:ℝ)^2/(N:ℝ)<=1:=(div_le_one Hn).mpr Hq
 calc
  (N:ℝ)*DS.fR N k 6<=
    (N:ℝ)*((k:ℝ)/(N:ℝ))^6:=
   mul_le_mul_of_nonneg_left (DS.fL N k 6 hk) Hn.le
  _=((k:ℝ)^2/(N:ℝ))*
    ((k:ℝ)/(N:ℝ))^4:=by
   field_simp [Hn.ne']
  _<=1*(1/(k:ℝ))^4:=
   mul_le_mul HQ
    (pow_le_pow_left₀ (div_nonneg Hr.le Hn.le) HR 4)
    (by positivity) (by positivity)
  _=1/(k:ℝ)^4:=by simp
theorem HA
  (N k H:ℕ) (Hk:0<k) (hk:k<=N) (HK:k^2<=N):
  (N:ℝ)*(H.choose 6:ℝ)*DS.fR N k 6<=
   (H:ℝ)^6/(2*(k:ℝ)^4):=by
 have Hr:(0:ℝ)<k:=by exact_mod_cast Hk
 have hCH:(H.choose 6:ℝ)<=(H:ℝ)^6/2:=by
  calc
   (H.choose 6:ℝ)<=(H:ℝ)^6/((6:ℕ).factorial:ℝ):=
    Nat.choose_le_pow_div 6 H
   _<=(H:ℝ)^6/2:=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
 calc
  (N:ℝ)*(H.choose 6:ℝ)*DS.fR N k 6=
    ((N:ℝ)*DS.fR N k 6)*(H.choose 6:ℝ):=by ring
  _<=(1/(k:ℝ)^4)*((H:ℝ)^6/2):=
   mul_le_mul (rk N k Hk hk HK) hCH
    (Nat.cast_nonneg _) (by positivity)
  _=(H:ℝ)^6/(2*(k:ℝ)^4):=by
   field_simp [Hr.ne']
theorem cDC (N H:ℕ)(hN:0<N):
  (∑h∈Finset.range (H+1),(N.choose h:ℝ))<=
   ((2:ℝ)*(N:ℝ))^H:=by
 exact_mod_cast (max_eq_right (Nat.succ_le_of_lt hN)) ▸ Gc.csl N H
section Additive
variable{G:Type u}[AddCommGroup G][DecidableEq G]
def PM (x:G)(Q:Finset G):Finset G:=
 Q.image (fun d=>x-d)
theorem pJ {G:Type u}[AddCommGroup G](x:G):Function.Injective (fun d:G=>x-d):=by
 intro a b h
 apply neg_injective
 exact add_left_cancel (by simpa only [sub_eq_add_neg] using h)
theorem CI (x:G)(Q:Finset G):
  (PM x Q).card=Q.card:=by
 exact Finset.card_image_of_injective Q (pJ x)
theorem pg (x:G)(Q A:Finset G):
   PM x Q⊆A↔∀ d∈Q,x-d∈A:=by
 constructor
 · intro h d hd
   exact h (Finset.mem_image.mpr ⟨d,hd,rfl⟩)
 · intro h a ha
   rcases Finset.mem_image.mp ha with ⟨d,hd,rfl⟩
   exact h d hd
theorem pSc
  {D Q:Finset G}{j:ℕ}(hQ:Q∈D.powersetCard j)(x:G):
  (PM x Q).card=j:=by
 rw[CI]
 exact(Finset.mem_powersetCard.mp hQ).2
def NB (A:Finset G)(J:ℕ):Prop:=
 ∀ d:G,d≠0->(A.filter (fun a=>a+d∈A)).card<=J
section Finite
variable[Fintype G]
def mL (D:Finset G)(j:ℕ):Finset (G × Finset G):=
 Finset.univ.product (D.powersetCard j)
def ml(i:G × Finset G):Finset G:=
 PM i.1 i.2
theorem Mt
  {D:Finset G}{j:ℕ}{i:G × Finset G}
  (hi:i∈mL D j):
  (ml i).card=j:=by
 exact pSc
  (Finset.mem_product.mp hi).2 i.1
theorem mSn
  {D:Finset G}{j:ℕ}(hj:0<j){i:G × Finset G}
  (hi:i∈mL D j):
  (ml i).Nonempty:=by
 apply Finset.card_pos.mp
 rw[Mt hi]
 exact hj
theorem UF
  (D:Finset G)(k j:ℕ)(hk:k<=Fintype.card G):
  uM (eS (Finset.univ:Finset G) k)
    (cS (mL D j) ml (fun _=>1))=
   (Fintype.card G:ℝ)*(D.card.choose j:ℝ)*
    DS.fR (Fintype.card G) k j:=by
 classical
 rw [DS.uS]
 calc
  (∑i∈mL D j,
    (1:ℝ)*uP (eS (Finset.univ:Finset G) k)
     (fun B=>ml i⊆B))=
    ∑i∈mL D j,
     DS.fR (Fintype.card G) k j:=by
   apply Finset.sum_congr rfl
   intro i hi
   rw [one_mul,DS.er
    Finset.univ (ml i) k (Finset.subset_univ _)
    (by simpa only [Finset.card_univ] using hk)]
   rw [Finset.card_univ,Mt hi]
  _=(Fintype.card G:ℝ)*(D.card.choose j:ℝ)*
    DS.fR (Fintype.card G) k j:=by
   simp [mL,Finset.card_product,Finset.card_powersetCard,
    nsmul_eq_mul,mul_assoc]
def Ml (A D:Finset G)(j b:ℕ):Prop:=
 ∃ E:Finset G,E⊆A/\E.card<=b/\
  ∀ x:G,rC (A \ E) D x<j
theorem NM
   (A D:Finset G)(j b:ℕ):
   ¬ Ml A D j b↔
     ∀ E:Finset G,E⊆A->E.card<=b->
       ∃ i∈mL D j,ml i⊆A \ E:=by
 classical
 simp only [Ml,not_exists,not_and,not_forall,not_lt]
 apply forall_congr'
 intro E
 apply imp_congr_right
 intro _
 apply imp_congr_right
 intro _
 constructor
 · rintro ⟨x,hx⟩
   obtain ⟨Q,hQ,hj⟩:=Finset.exists_subset_card_eq hx
   refine ⟨(x,Q),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_powersetCard.mpr
     ⟨hQ.trans (Finset.filter_subset _ _),hj⟩⟩,?_⟩
   exact (pg ..).2 fun q hq=>(Finset.mem_filter.mp (hQ hq)).2
 · rintro ⟨⟨x,Q⟩,hi,hs⟩
   obtain ⟨hQ,rfl⟩:=Finset.mem_powersetCard.mp (Finset.mem_product.mp hi).2
   exact ⟨x,Finset.card_le_card (fun q hq=>Finset.mem_filter.mpr
     ⟨hQ hq,(pg ..).1 hs q hq⟩)⟩
theorem mCf
   (D:Finset G)(k j r:ℕ)(hk:k<=Fintype.card G)(hj:0<j):
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ Ml A D j (j*r))<=
     ((Fintype.card G:ℝ)*(D.card.choose j:ℝ)*
       DS.fR (Fintype.card G) k j)^r/
         (r.factorial:ℝ):=by
 classical
 calc
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ Ml A D j (j*r))=
       uP (eS (Finset.univ:Finset G) k)
         (fun A=>∀ E:Finset G,E⊆A->E.card<=j*r->
           ∃ i∈mL D j,ml i⊆A \ E):=by
     apply uc
     intro A hA
     exact NM A D j (j*r)
   _<=(uM (eS (Finset.univ:Finset G) k)
         (cS (mL D j) ml
           (fun _=>1)))^r/(r.factorial:ℝ):=by
     apply ub Finset.univ k
       (by simpa only [Finset.card_univ] using hk)
       (mL D j) ml
     · intro i hi
       exact Finset.subset_univ _
     · intro i hi
       exact mSn hj hi
     · intro i hi
       exact (Mt hi).le
   _=((Fintype.card G:ℝ)*(D.card.choose j:ℝ)*
         DS.fR (Fintype.card G) k j)^r/
           (r.factorial:ℝ):=by
     rw [UF D k j hk]
def sm (H:ℕ):Finset (Finset G):=
 Finset.univ.powerset.filter (fun D=>D.card<=H)
theorem ma {G:Type u}[Fintype G](D:Finset G)(H:ℕ):
  D∈sm (G:=G) H↔D.card<=H:=by
 simp [sm]
theorem csC {G:Type u}[AddCommGroup G][DecidableEq G][Fintype G](H:ℕ):
  (sm (G:=G) H).card=∑h∈Finset.range (H+1),(Fintype.card G).choose h:=by
 have split:sm (G:=G) H=
   (Finset.univ:Finset G).powerset.filter (fun Y=>Y.card<=H):=by
  ext Y
  simp [ma]
 rw [split,Gc.fi,Finset.card_univ]
def UC(A:Finset G)(j b H:ℕ):Prop:=
 ∀ D:Finset G,D.card<=H->Ml A D j b
theorem Ni
  (A:Finset G)(j b H:ℕ):
  ¬ UC A j b H↔
   ∃ D∈sm (G:=G) H,¬ Ml A D j b:=by
 classical
 simp [UC,ma]
theorem Ul
   (k j r H:ℕ) (hk:k<=Fintype.card G) (hj:0<j):
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ UC A j (j*r) H)<=
     (∑ h∈Finset.range (H+1),((Fintype.card G).choose h:ℝ))*
       ((Fintype.card G:ℝ)*(H.choose j:ℝ)*
         DS.fR (Fintype.card G) k j)^r/
           (r.factorial:ℝ):=by
 classical
 let bound:ℝ:=
   ((Fintype.card G:ℝ)*(H.choose j:ℝ)*
     DS.fR (Fintype.card G) k j)^r/
       (r.factorial:ℝ)
 have Hx:∀ D∈sm (G:=G) H,
     uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ Ml A D j (j*r))<=bound:=by
   intro D hD
   apply (mCf D k j r hk hj).trans
   apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r.factorial)
   apply pow_le_pow_left₀
   · exact mul_nonneg (by positivity) (DS.fN _ _ _)
   · apply mul_le_mul_of_nonneg_right _ (DS.fN _ _ _)
     apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (Fintype.card G))
     exact_mod_cast Nat.choose_le_choose j ((ma D H).mp hD)
 calc
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ UC A j (j*r) H)=
       uP (eS (Finset.univ:Finset G) k)
         (fun A=>∃ D∈sm (G:=G) H,
           ¬ Ml A D j (j*r)):=by
     apply uc
     intro A hA
     exact Ni A j (j*r) H
   _<=∑ D∈sm (G:=G) H,
       uP (eS (Finset.univ:Finset G) k)
         (fun A=>¬ Ml A D j (j*r)):=
     US _ _ _
   _<=∑ D∈sm (G:=G) H,bound:=
     Finset.sum_le_sum Hx
   _=(∑ h∈Finset.range (H+1),((Fintype.card G).choose h:ℝ))*
       ((Fintype.card G:ℝ)*(H.choose j:ℝ)*
         DS.fR (Fintype.card G) k j)^r/
           (r.factorial:ℝ):=by
     simp only [Finset.sum_const,nsmul_eq_mul,csC,Nat.cast_sum]
     exact (mul_div_assoc _ _ _).symm
def cd (A:Finset G)(d:G):ℕ:=
 (A.filter (fun a=>a+d∈A)).card
def ed(d x:G):Finset G:={x,x+d}
theorem ei{G:Type u}[AddCommGroup G][DecidableEq G](d x:G)(A:Finset G):
  ed d x⊆A↔x∈A/\x+d∈A:=by
 simp only[ed,Finset.insert_subset_iff,Finset.singleton_subset_iff]
theorem eD{G:Type u}[AddCommGroup G][DecidableEq G](d x:G):(ed d x).Nonempty:=by
 exact⟨x,by simp[ed]⟩
theorem ec {G:Type u}[AddCommGroup G][DecidableEq G](d x:G)(hd:d≠0):
  (ed d x).card=2:=by
 have Hn:x≠x+d:=by
  intro h
  apply hd
  simpa using congrArg (fun z:G=>z-x) h.symm
 simp [ed,Hn]
theorem IF {G:Type u}[AddCommGroup G][DecidableEq G](A:Finset G)(d:G):
   0<cd A d↔∃ x:G,ed d x⊆A:=by
 constructor
 · intro h
   obtain ⟨x,hx⟩:=Finset.card_pos.mp h
   exact ⟨x,(ei d x A).mpr (Finset.mem_filter.mp hx)⟩
 · rintro ⟨x,hx⟩
   exact Finset.card_pos.mpr
     ⟨x,Finset.mem_filter.mpr ((ei d x A).mp hx)⟩
theorem cCd {G:Type u}[AddCommGroup G][DecidableEq G](A E:Finset G)(d:G):
   cd A d<=cd (A \ E) d+2*E.card:=by
 classical
 let original:=A.filter (fun a=>a+d∈A)
 let rET:=(A \ E).filter (fun a=>a+d∈A \ E)
 let Oe:=E.image (fun e=>e-d)
 have HB:original⊆rET∪(E∪Oe):=by
   intro x hx
   rcases Finset.mem_filter.mp hx with ⟨hxA,hhA⟩
   by_cases Hx:x∈E
   · exact Finset.mem_union_right _ (Finset.mem_union_left _ Hx)
   · by_cases HX:x+d∈E
     · apply Finset.mem_union_right
       apply Finset.mem_union_right
       exact Finset.mem_image.mpr ⟨x+d,HX,by simp⟩
     · apply Finset.mem_union_left
       exact Finset.mem_filter.mpr
         ⟨Finset.mem_sdiff.mpr ⟨hxA,Hx⟩,
           Finset.mem_sdiff.mpr ⟨hhA,HX⟩⟩
 calc
   cd A d=original.card:=rfl
   _<=(rET∪(E∪Oe)).card:=Finset.card_le_card HB
   _<=rET.card+(E∪Oe).card:=Finset.card_union_le _ _
   _<=rET.card+(E.card+Oe.card):=
     Nat.add_le_add_left (Finset.card_union_le _ _) _
   _<=rET.card+(E.card+E.card):=
     Nat.add_le_add_left (Nat.add_le_add_left Finset.card_image_le _) _
   _=cd (A \ E) d+2*E.card:=by
     change rET.card+(E.card+E.card)=rET.card+2*E.card
     omega
theorem OF
  (A:Finset G)(d:G)(J r:ℕ)(hJ:4*r<=J)
  (HR:J<cd A d):
  ∀ E:Finset G,E⊆A->E.card<=2*r->
   ∃ x∈(Finset.univ:Finset G),ed d x⊆A \ E:=by
 intro E hEA Hr
 have hLO:=cCd A E d
 have hpo:0<cd (A \ E) d:=by omega
 obtain ⟨x,hx⟩:=(IF (A \ E) d).mp hpo
 exact ⟨x,Finset.mem_univ x,hx⟩
theorem uE
  (d:G) (hd:d≠0) (k:ℕ) (hk:k<=Fintype.card G):
  uM (eS (Finset.univ:Finset G) k)
    (cS Finset.univ (ed d) (fun _=>1))=
   (Fintype.card G:ℝ)*DS.fR (Fintype.card G) k 2:=by
 classical
 rw [DS.uS]
 calc
  (∑ x:G,(1:ℝ)*uP (eS (Finset.univ:Finset G) k)
    (fun B=>ed d x⊆B))=
    ∑ x:G,DS.fR (Fintype.card G) k 2:=by
   apply Finset.sum_congr rfl
   intro x hx
   rw [one_mul,DS.er
    Finset.univ (ed d x) k (Finset.subset_univ _)
    (by simpa only [Finset.card_univ] using hk)]
   rw [Finset.card_univ,ec d x hd]
  _=(Fintype.card G:ℝ)*
    DS.fR (Fintype.card G) k 2:=by
   simp [nsmul_eq_mul]
theorem Ff
   (d:G) (hd:d≠0) (k J r:ℕ)
   (hk:k<=Fintype.card G) (hJ:4*r<=J):
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>J<cd A d)<=
     ((Fintype.card G:ℝ)*
       DS.fR (Fintype.card G) k 2)^r/
         (r.factorial:ℝ):=by
 classical
 calc
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>J<cd A d)<=
       uP (eS (Finset.univ:Finset G) k)
         (fun A=>∀ E:Finset G,E⊆A->E.card<=2*r->
           ∃ x∈(Finset.univ:Finset G),ed d x⊆A \ E):=by
     apply um
     intro A hA Hr
     exact OF A d J r hJ Hr
   _<=(uM (eS (Finset.univ:Finset G) k)
         (cS Finset.univ (ed d) (fun _=>1)))^r/
           (r.factorial:ℝ):=by
     apply ub Finset.univ k
       (by simpa only [Finset.card_univ] using hk)
       Finset.univ (ed d)
     · intro x hx
       exact Finset.subset_univ _
     · intro x hx
       exact eD d x
     · intro x hx
       exact (ec d x hd).le
   _=((Fintype.card G:ℝ)*
         DS.fR (Fintype.card G) k 2)^r/
           (r.factorial:ℝ):=by
     rw [uE d hd k hk]
theorem cMl {G:Type u}[AddCommGroup G][Fintype G]
  (k:ℕ)(hk:k<=Fintype.card G)(Hk:k^2<=Fintype.card G):
  (Fintype.card G:ℝ)*
   DS.fR (Fintype.card G) k 2<=1:=by
 have hp:(0:ℝ)<Fintype.card G:=by
  exact_mod_cast (Fintype.card_pos (α:=G))
 have Hq:(k:ℝ)^2<=Fintype.card G:=by exact_mod_cast Hk
 calc
  (Fintype.card G:ℝ)*DS.fR (Fintype.card G) k 2<=
    (Fintype.card G:ℝ)*((k:ℝ)/(Fintype.card G:ℝ))^2:=
   mul_le_mul_of_nonneg_left (DS.fL _ _ 2 hk) hp.le
  _=(k:ℝ)^2/(Fintype.card G:ℝ):=by
   field_simp [hp.ne']
  _<=1:=(div_le_one hp).mpr Hq
theorem fX
  (d:G) (hd:d≠0) (k J r:ℕ)
  (hk:k<=Fintype.card G) (Hk:k^2<=Fintype.card G)
  (hJ:4*r<=J):
  uP (eS (Finset.univ:Finset G) k)
    (fun A=>J<cd A d)<=1/(r.factorial:ℝ):=by
 apply (Ff d hd k J r hk hJ).trans
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r.factorial)
 calc
  ((Fintype.card G:ℝ)*
    DS.fR (Fintype.card G) k 2)^r<=(1:ℝ)^r:=
   pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (DS.fN _ _ _))
    (cMl k hk Hk) r
  _=1:=one_pow r
theorem nB
   (k J r:ℕ)(hk:k<=Fintype.card G)
   (Hk:k^2<=Fintype.card G)(hJ:4*r<=J):
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ NB A J)<=
     (Fintype.card G:ℝ)/(r.factorial:ℝ):=by
 classical
 let shi:Finset G:=Finset.univ.filter (fun d=>d≠0)
 have Hv:∀ A:Finset G,
     (¬ NB A J)↔
       ∃ d∈shi,J<cd A d:=by
   intro A
   constructor
   · intro h
     by_contra HN
     apply h
     intro d hd
     by_contra HB
     exact HN ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ d,hd⟩,
       Nat.lt_of_not_ge HB⟩
   · rintro ⟨d,hd,HR⟩ hgo
     exact (Nat.not_lt_of_ge (hgo d (Finset.mem_filter.mp hd).2)) HR
 have Hr:(shi.card:ℝ)<=(Fintype.card G:ℝ):=by
   have Hn:shi.card<=Fintype.card G:=by
     simpa only [Finset.card_univ] using
       (Finset.card_filter_le Finset.univ (fun d:G=>d≠0))
   exact_mod_cast Hn
 calc
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ NB A J)=
       uP (eS (Finset.univ:Finset G) k)
         (fun A=>∃ d∈shi,J<cd A d):=by
     apply uc
     intro A hA
     exact Hv A
   _<=∑d∈shi,uP (eS (Finset.univ:Finset G) k)
       (fun A=>J<cd A d):=US _ _ _
   _<=∑d∈shi,(1:ℝ)/(r.factorial:ℝ):=by
     apply Finset.sum_le_sum
     intro d hd
     exact fX d (Finset.mem_filter.mp hd).2
       k J r hk Hk hJ
   _=(shi.card:ℝ)*((1:ℝ)/(r.factorial:ℝ)):=by
     simp only [Finset.sum_const,nsmul_eq_mul]
   _<=(Fintype.card G:ℝ)*((1:ℝ)/(r.factorial:ℝ)):=
     mul_le_mul_of_nonneg_right Hr (by positivity)
   _=(Fintype.card G:ℝ)/(r.factorial:ℝ):=by
     rw [←mul_div_assoc,mul_one]
end Finite
end Additive
end GS.CM
end
section
namespace GS.PS
open scoped BigOperators Pointwise Classical
open GS.SP
universe u v w
section Newton
noncomputable def nV (a:ℕ->ℝ)(L n:ℕ):ℝ:=
 ∑j∈Finset.range (L+1),a j*(n.choose j:ℝ)
noncomputable def iN (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)(n:ℕ):ℝ:=
 nV (fun j=>a j*(θ⁻¹)^j) L n
noncomputable def Cn(a:ℕ->ℝ)(L:ℕ)(θ:ℝ)(n:ℕ):ℝ:=
 if n<=L then iN a L θ n else 0
theorem Nv (a:ℕ->ℝ){L n:ℕ}(Hn:n<=L):
  nV a L n=nV a n n:=by
 classical
 unfold nV
 symm
 apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ Hn))
 intro j _ hj
 have HN:n<j:=by
  have hn:¬j<n+1:=fun h=>hj (Finset.mem_range.mpr h)
  omega
 simp [Nat.choose_eq_zero_of_lt HN]
theorem NS (a:ℕ->ℝ) (L n:ℕ):
  nV a (L+1) (n+1) - nV a (L+1) n=
   nV (fun j=>a (j+1)) L n:=by
 have hf (m:ℕ):nV a (L+1) m=
   (∑ j∈Finset.range (L+1),a (j+1)*(m.choose (j+1):ℝ))+a 0:=by
  unfold nV
  rw [Finset.sum_range_succ']
  simp
 rw [hf (n+1),hf n,add_sub_add_right_eq_sub]
 unfold nV
 rw [← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro j _
 simp only [Nat.choose_succ_succ',Nat.cast_add]
 ring
theorem VA (a:ℕ->ℝ) (L:ℕ):
  fwdDiff (1:ℕ) (fun n=>nV a (L+1) n)=
   fun n=>nV (fun j=>a (j+1)) L n:=by
 funext n
 exact NS a L n
theorem iT (a:ℕ->ℝ) (L j:ℕ):
  (fwdDiff (1:ℕ))^[j] (fun n=>nV a (L+j) n)=
   fun n=>nV (fun r=>a (j+r)) L n:=by
 induction j generalizing a with
 | zero=>simp
 | succ j ih=>
   rw [show L+(j+1)=(L+j)+1 by omega,
    Function.iterate_succ_apply,VA,ih]
   simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
theorem sCe (a:ℕ->ℝ) (L:ℕ) (θ:ℝ)
  (c j:ℕ) (HJ:c+j<=L):
  Sc a θ c j=
   ((fwdDiff (1:ℕ))^[j] (fun n=>iN a L θ n)) c:=by
 have Hj:j<=L:=by omega
 have hc:c<=L - j:=by omega
 have hd:=congrFun
  (iT (fun r=>a r*(θ⁻¹)^r) (L - j) j) c
 rw [Nat.sub_add_cancel Hj] at hd
 change Sc a θ c j=
  ((fwdDiff (1:ℕ))^[j]
   (fun n=>nV (fun r=>a r*(θ⁻¹)^r) L n)) c
 rw [hd,Nv _ hc]
 rfl
theorem sIe (a:ℕ->ℝ) (L:ℕ) (θ:ℝ)
  (c n:ℕ) (HN:c+n<=L):
  sI a L θ c n=iN a L θ (c+n):=by
 classical
 have hc:c<=L:=by omega
 have hn:n<=L - c:=by omega
 unfold sI
 rw [if_pos hc]
 have hs:
   (∑ j∈Finset.range (L - c+1),Sc a θ c j*(n.choose j:ℝ))=
    ∑ j∈Finset.range (n+1),Sc a θ c j*(n.choose j:ℝ):=by
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro j _ hj
  have Hn:n<j:=by
   have hnot:¬j<n+1:=fun h=>hj (Finset.mem_range.mpr h)
   omega
  simp [Nat.choose_eq_zero_of_lt Hn]
 rw [hs]
 have hg:=shift_eq_sum_fwdDiff_iter (1:ℕ)
  (fun m=>iN a L θ m) n c
 have hg':iN a L θ (c+n)=
   ∑ j∈Finset.range (n+1),(n.choose j:ℝ)*
    ((fwdDiff (1:ℕ))^[j] (fun m=>iN a L θ m)) c:=by
  simpa [nsmul_eq_mul] using hg
 rw [hg']
 apply Finset.sum_congr rfl
 intro j hj
 have Hj:j<=n:=by
  have:=Finset.mem_range.mp hj
  omega
 rw [sCe a L θ c j (by omega),mul_comm]
theorem MU {j d n:ℕ}(Hj:j<=d)(Hn:d<=n):
  (n.choose j:ℝ)<=(d.choose j:ℝ)*(n.choose d:ℝ):=by
 have hp:1<=(n-j).choose (d-j):=
  Nat.one_le_iff_ne_zero.mpr (Nat.choose_ne_zero (by omega))
 have hm:n.choose j<=n.choose d*d.choose j:=by
  rw [Nat.choose_mul Hj]
  exact Nat.le_mul_of_pos_right _ hp
 exact_mod_cast (by simpa [Nat.mul_comm] using hm:
  n.choose j<=d.choose j*n.choose d)
theorem nd (b : ℕ -> ℝ) (d n : ℕ)
  (Hn : d <= n)
  (hdo : b d + ∑ j ∈ Finset.range d, |b j| * (d.choose j : ℝ) <= 0) :
  nV b d n <= 0 := by
 unfold nV
 rw [Finset.sum_range_succ]
 calc
  (∑ j ∈ Finset.range d, b j * (n.choose j : ℝ)) + b d * (n.choose d : ℝ)
    <= (∑ j ∈ Finset.range d,
      |b j| * ((d.choose j : ℝ) * (n.choose d : ℝ))) +
     b d * (n.choose d : ℝ) := by
   apply add_le_add _ le_rfl
   apply Finset.sum_le_sum
   intro j hj
   exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left
     (MU (Nat.le_of_lt (Finset.mem_range.mp hj)) Hn)
     (abs_nonneg _))
  _ = (b d + ∑ j ∈ Finset.range d, |b j| * (d.choose j : ℝ)) *
    (n.choose d : ℝ) := by
   rw [add_mul, Finset.sum_mul]
   simp only [mul_assoc, add_comm]
  _ <= 0 := mul_nonpos_of_nonpos_of_nonneg hdo (Nat.cast_nonneg _)
noncomputable def sH (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
  (c : ℕ) : ℝ :=
 Sc a θ c (L - c) +
  ∑ j ∈ Finset.range (L - c),
   |Sc a θ c j| * ((L - c).choose j : ℝ)
theorem sIl (a:ℕ->ℝ)
   (L:ℕ) (θ:ℝ)
   (hdo:∀ c,c<=L->sH a L θ c<=0) (c n:ℕ):
   sI a L θ c n<=Cn a L θ (c+n):=by
 by_cases Hn:c+n<=L
 · rw [sIe a L θ c n Hn,
     Cn,if_pos Hn]
 · rw [Cn,if_neg Hn]
   by_cases hc:c<=L
   · rw [sI,if_pos hc]
     exact nd (Sc a θ c) (L - c) n
       (by omega) (hdo c hc)
   · simp [sI,hc]
noncomputable def Sl (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (c j:ℕ):ℝ:=
 ∑r∈Finset.range (c+1),
  a (j+r)*θ^(L - (j+r))*(c.choose r:ℝ)
theorem Pl(θ:ℝ)(Ht:θ≠0){n L:ℕ}(hn:n<=L):
  θ^L*(θ⁻¹)^n=θ^(L-n):=by
 have hpow:θ^L=θ^(L-n)*θ^n:=by
  rw[←pow_add,Nat.sub_add_cancel hn]
 rw[hpow,mul_assoc,←mul_pow,mul_inv_cancel₀ Ht,one_pow,mul_one]
theorem Sh (a:ℕ->ℝ)(L:ℕ){θ:ℝ}
  (Ht:θ≠0)(c j:ℕ)(Hj:c+j<=L):
  θ^L*Sc a θ c j=Sl a L θ c j:=by
 unfold Sc Sl
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro r hr
 have Hr:j+r<=L:=by
  have:=Finset.mem_range.mp hr
  omega
 calc
  θ^L*(a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ))=
   a (j+r)*(θ^L*(θ⁻¹)^(j+r))*(c.choose r:ℝ):=by ring
  _=_:=by rw [Pl θ Ht Hr]
open Filter Topology in
theorem esI (a : ℕ -> ℝ) (L : ℕ) (haL : a L < 0) :
   ∃ δ : ℝ, 0 < δ /\ ∀ θ : ℝ, 0 < θ -> θ <= δ -> ∀ c n : ℕ,
     sI a L θ c n <= Cn a L θ (c + n) := by
 let row (c : ℕ) (x : ℝ) := Sl a L x c (L-c) +
   ∑ j ∈ Finset.range (L-c), |Sl a L x c j| * ((L-c).choose j : ℝ)
 have vn (c j : ℕ) (hj : c+j < L) : Sl a L 0 c j = 0 := by
   apply Finset.sum_eq_zero
   intro r hr
   have := Finset.mem_range.mp hr
   simp [zero_pow (show L - (j+r) ≠ 0 by omega)]
 have top (c : ℕ) (hc : c <= L) : Sl a L 0 c (L-c) = a L := by
   unfold Sl
   rw [Finset.sum_range_succ, Finset.sum_eq_zero]
   · simp [Nat.sub_add_cancel hc]
   · intro r hr
     have := Finset.mem_range.mp hr
     simp [zero_pow (show L - (L-c+r) ≠ 0 by omega)]
 have nr : ∀ᶠ x : ℝ in 𝓝 0, ∀ c : Fin (L+1), row c x < 0 := by
   apply Filter.eventually_all.mpr
   intro c
   have hc := Nat.le_of_lt_succ c.isLt
   have hc0 : row c 0 = a L := by
     dsimp only [row]
     rw [top c hc, Finset.sum_eq_zero, add_zero]
     intro j hj
     have := Finset.mem_range.mp hj
     simp [vn c j (by omega)]
   have cont : Continuous (row c) := by unfold row Sl; fun_prop
   exact cont.continuousAt.eventually_lt continuousAt_const (hc0 ▸ haL)
 obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp nr
 refine ⟨ε/2, by positivity, fun x hx Hx => sIl a L x ?_⟩
 intro c hc
 have Hr := hε (y := x) (by rw [Real.dist_0_eq_abs, abs_of_pos hx]; linarith)
   ⟨c, Nat.lt_succ_of_le hc⟩
 apply nonpos_of_mul_nonpos_right _ (pow_pos hx L)
 refine le_trans (le_of_eq ?_) Hr.le
 change x ^ L * sH a L x c = row c x
 unfold row sH
 rw [mul_add, Finset.mul_sum, Sh a L hx.ne' c (L-c) (by omega)]
 congr 1
 apply Finset.sum_congr rfl
 intro j hj
 have := Finset.mem_range.mp hj
 rw [← Sh a L hx.ne' c j (by omega), abs_mul, abs_of_pos (pow_pos hx L)]
 ring
noncomputable def iB (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ) : ℝ :=
 ∑ j ∈ Finset.range (L + 1),
  |a j| * |θ⁻¹| ^ j * (L.choose j : ℝ)
theorem In (a:ℕ->ℝ) (L:ℕ) (θ:ℝ):
  0<=iB a L θ:=by
 exact Finset.sum_nonneg (fun j _=>
  mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
   (Nat.cast_nonneg _))
theorem aL (a:ℕ->ℝ) (L:ℕ) (θ:ℝ) (n:ℕ):
   |Cn a L θ n|<=iB a L θ:=by
 by_cases hn:n<=L
 · rw [Cn,if_pos hn]
   unfold iN nV iB
   calc
     |∑ j∈Finset.range (L+1),a j*(θ⁻¹)^j*(n.choose j:ℝ)|
         <=∑ j∈Finset.range (L+1),
           |a j*(θ⁻¹)^j*(n.choose j:ℝ)|:=Finset.abs_sum_le_sum_abs _ _
     _<=_:=by
       apply Finset.sum_le_sum
       intro j _
       rw [abs_mul,abs_mul,abs_pow,
         abs_of_nonneg (Nat.cast_nonneg (n.choose j):(0:ℝ)<=(n.choose j:ℝ))]
       apply mul_le_mul_of_nonneg_left _
         (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
       exact_mod_cast Nat.choose_le_choose j hn
 · rw [Cn,if_neg hn,abs_zero]
   exact In a L θ
end Newton
section FF
variable{G:Type v}[AddCommGroup G][DecidableEq G]
noncomputable def fS [Fintype G](a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (A S:Finset G):ℝ:=
 ∑x:G,Cn a L θ (rC A S x)
theorem pIs{A E0 S D:Finset G}(hE0:E0⊆A):
  pI A E0 S D⊆A:=by
 exact Finset.union_subset hE0 Finset.inter_subset_left
theorem CD (A S D:Finset G):
  (A∩(S-D)).card<=∑s∈S,rC A D s:=by
 classical
 let aliases (s:G):=(D.filter (fun d=>s-d∈A)).image (fun d=>s-d)
 have HB:A∩(S-D)⊆S.biUnion aliases:=by
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨Hx,HX⟩
  rcases Finset.mem_sub.mp HX with ⟨s,hs,d,hd,hsd⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨s,hs,Finset.mem_image.mpr ⟨d,?_,hsd⟩⟩
  exact Finset.mem_filter.mpr ⟨hd,by simpa only [hsd] using Hx⟩
 calc
  (A∩(S-D)).card<=(S.biUnion aliases).card:=Finset.card_le_card HB
  _<=∑s∈S,(aliases s).card:=Finset.card_biUnion_le
  _<=∑s∈S,rC A D s:=by
   apply Finset.sum_le_sum
   intro s _
   exact Finset.card_image_le
theorem Pq(A E0 S D:Finset G):
  pI A E0 S D=E0∪((A \ E0)∩(S-D)):=by
 ext x
 simp only[pI,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
 tauto
theorem Ci (A E0 S D:Finset G)(K:ℕ)
  (hK:∀ s∈S,rC (A \ E0) D s<=K):
  (pI A E0 S D).card<=E0.card+K*S.card:=by
 rw [Pq]
 calc
  (E0∪((A \ E0)∩(S-D))).card<=E0.card+((A \ E0)∩(S-D)).card:=
   Finset.card_union_le _ _
  _<=E0.card+∑s∈S,rC (A \ E0) D s:=
   Nat.add_le_add_left (CD (A \ E0) S D) _
  _<=E0.card+∑_s∈S,K:=
   Nat.add_le_add_left (Finset.sum_le_sum hK) _
  _=E0.card+K*S.card:=by simp [Nat.mul_comm]
end FF
end GS.PS
end
section
namespace GS
namespace DP
open scoped BigOperators
universe u
variable{V:Type u}[DecidableEq V]
theorem pU (An P forbidden:Finset V):
  Disjoint P (fu An P forbidden):=by
 unfold fu
 exact Finset.disjoint_left.mpr fun x hx h=>
  (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hx)
section SD
open scoped Pointwise
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def SR (k:ℕ) (d:Finset G × Finset G × Finset G × Finset G)
  (A:Finset G):Prop:=
 A∈eS Finset.univ k/\d.2.2.1⊆A/\
  Disjoint (A \ d.2.2.1) (sF d)
theorem IN (k:ℕ)(A EE0 S D:Finset G)
   (Hr:A.card=k)(he0:EE0⊆A):
   SR k (D,EE0,pI A EE0 S D,S) A:=by
 refine ⟨Ms.mpr ⟨Finset.subset_univ _,Hr⟩,?_,?_⟩
 · exact Finset.union_subset he0 Finset.inter_subset_left
 · apply Finset.disjoint_left.mpr
   intro u hu HR
   rcases Finset.mem_sdiff.mp hu with ⟨Hu,HU⟩
   exact HU (Finset.mem_union_right EE0 (Finset.mem_inter.mpr ⟨Hu,HR⟩))
theorem Si {G:Type u}[AddCommGroup G][DecidableEq G](A EE0 S D:Finset G):
  ss (D,EE0,pI A EE0 S D,S)=(A \ EE0)∩(S-D):=by
 ext u
 simp only [ss,pI,Finset.mem_sdiff,Finset.mem_union,
  Finset.mem_inter]
 tauto
theorem Re (k:ℕ)
  (d:Finset G × Finset G × Finset G × Finset G)(A:Finset G)
  (hA:SR k d A):A \ d.2.2.1∈sP k d:=by
 obtain ⟨Hr,hP,hdi⟩:=hA
 apply Ms.mpr
 refine ⟨?_,by rw [Finset.card_sdiff_of_subset hP,(Ms.mp Hr).2]⟩
 exact Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,Finset.disjoint_union_right.mpr
  ⟨Finset.sdiff_disjoint,hdi⟩⟩
theorem sCS(k:ℕ)
  (d:Finset G × Finset G × Finset G × Finset G)(A E:Finset G)
  (hA:SR k d A)(he0:d.2.1⊆d.2.2.1)(hE:E⊆A \ d.2.2.1):
  (A \ d.2.1) \ E=ss d∪((A \ d.2.2.1) \ E):=by
 have hP:=hA.2.1
 ext x
 simp only[ss,Finset.mem_union,Finset.mem_sdiff]
 have:=@hP x
 have:=@he0 x
 have h:=@hE x
 simp only[Finset.mem_sdiff] at h
 tauto
theorem sJ (k:ℕ)
   (d:Finset G × Finset G × Finset G × Finset G) (Pk:d.2.2.1.card<=k)
   (event:Finset G->Prop):
   uP (eS Finset.univ k)
       (fun A=>SR k d A/\event (A \ d.2.2.1))<=
     uP (sP k d) event:=by
 classical
 let P:=d.2.2.1
 let sample:=eS (Finset.univ:Finset G) k
 let pRI:=sP k d
 let jN:=fun A=>SR k d A/\event (A \ P)
 have hdi (B) (hB:B∈pRI):Disjoint P B:=
   Finset.disjoint_of_subset_right (Ms.mp hB).1
     (pU _ _ _)
 have HN:pRI.card<=sample.card:=by
   apply Finset.card_le_card_of_injOn (fun B=>P∪B)
   · intro B hB
     exact Ms.mpr ⟨Finset.subset_univ _,by
       rw [Finset.card_union_of_disjoint (hdi B hB),(Ms.mp hB).2]
       exact Nat.add_sub_of_le Pk⟩
   · intro B hB C hC h
     simpa only [Finset.union_sdiff_cancel_left (hdi B hB),
       Finset.union_sdiff_cancel_left (hdi C hC)] using congrArg (· \ P) h
 have Hn:(sample.filter jN).card<=(pRI.filter event).card:=by
   apply Finset.card_le_card_of_injOn (fun A=>A \ P)
   · intro A hA
     obtain ⟨hc,he⟩:=(Finset.mem_filter.mp hA).2
     exact Finset.mem_filter.mpr ⟨Re k d A hc,he⟩
   · intro A hA B hB h
     have hPA:P⊆A:=(Finset.mem_filter.mp hA).2.1.2.1
     have hPB:P⊆B:=(Finset.mem_filter.mp hB).2.1.2.1
     simpa only [Finset.union_sdiff_of_subset hPA,Finset.union_sdiff_of_subset hPB]
       using congrArg (P∪·) h
 change uP sample jN<=uP pRI event
 rw [uf sample jN,uf pRI event]
 by_cases hp:pRI.card=0
 · have hz:=Hn.trans (Finset.card_filter_le pRI event)
   simp_all
 · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr Hn) (Nat.cast_nonneg _)).trans
     (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
       (Nat.cast_le.mpr HN))
end SD
end DP
end GS
end
section
namespace GS
namespace DU
open scoped BigOperators
universe u v
section FT
variable{α:Type u}{δ:Type v}
theorem Pg
  (sample:Finset α)(Dt:Finset δ)
  (good bd:α->Prop)(jN:δ->α->Prop)(tail:ℝ)
  (hex:∀ x∈sample,good x->bd x->∃ d∈Dt,jN d x)
  (ht:∀ d∈Dt,uP sample (jN d)<=tail):
  uP sample bd<=
   uP sample (fun x=>¬ good x)+(Dt.card:ℝ)*tail:=by
 have h:=um sample bd (fun x=>¬ good x\/∃ d∈Dt,jN d x)
  fun x hx hb=>or_iff_not_imp_left.mpr fun h=>hex x hx (Classical.not_not.mp h) hb
 refine (h.trans (uL _ _ _)).trans (add_le_add le_rfl ?_)
 exact (US sample Dt jN).trans
  ((Finset.sum_le_sum ht).trans_eq (by simp))
end FT
end DU
end GS
end
section
namespace GS
namespace cm
open scoped BigOperators
universe u v w
section Sel
variable{D:Type u}{G:Type v}[DecidableEq G]
def bn (An:Finset G)(al:ℕ):Finset (Finset G):=
 An.powerset.filter (fun Y=>Y.card<=al)
theorem MB{G:Type v}(An Y:Finset G)(al:ℕ):
  Y∈bn An al↔Y⊆An/\Y.card<=al:=by
 simp[bn]
def El (mAS:Finset (Finset G))(pas:D->Finset G->Prop)
  (d:D):Prop:=
 ∃ Y∈mAS,pas d Y
noncomputable def canonical (mAS:Finset (Finset G))
  (pas:D->Finset G->Prop)(d:D):Finset G:=by
 classical
 exact if h:El mAS pas d then Classical.choose h else ∅
theorem CA {G:Type v}(mAS:Finset (Finset G))
  (pas:D->Finset G->Prop)(d:D)(h:El mAS pas d):
  canonical mAS pas d∈mAS/\pas d (canonical mAS pas d):=by
 classical
 unfold canonical
 rw [dif_pos h]
 exact Classical.choose_spec h
end Sel
section Te
variable{D:Type u}{G:Type v}{V:Type w}[DecidableEq G]
def pPT (pRI:D->Finset (Finset V))
  (mIN:D->Finset G->Finset V->ℝ)
  (guards:D->Finset G->Prop) (mmF:ℝ) (d:D) (Y:Finset G):Prop:=
 mmF<=uM (pRI d) (mIN d Y)/\guards d Y
end Te
end cm
end GS
end
section
namespace GS
namespace DC
open scoped BigOperators
open cm
universe u v
variable{G:Type u}[DecidableEq G]
theorem bK (An:Finset G)(h:ℕ):
  (bn An h).card=
   ∑j∈Finset.range (h+1),An.card.choose j:=by
 exact Gc.fi An h
theorem Bp(An:Finset G)(h:ℕ):
  (bn An h).card<=(2*max 1 An.card)^h:=by
 rw[bK]
 exact Gc.csl _ _
def df (An:Finset G)(Da eeC ppC ssC:ℕ):
  Finset (Finset G × Finset G × Finset G × Finset G):=
 (bn An Da).product
  ((bn An eeC).product
   ((bn An ppC).product (bn An ssC)))
theorem md{G:Type u}(An D EE0 P S:Finset G)(Da eeC ppC ssC:ℕ):
  (D,EE0,P,S)∈df An Da eeC ppC ssC↔
   (D⊆An/\D.card<=Da)/\
    (EE0⊆An/\EE0.card<=eeC)/\
     (P⊆An/\P.card<=ppC)/\(S⊆An/\S.card<=ssC):=by
 simp[df,MB]
theorem Dc{G:Type u}(An:Finset G)(Da eeC ppC ssC:ℕ):
  (df An Da eeC ppC ssC).card=
   (bn An Da).card*
    ((bn An eeC).card*
     ((bn An ppC).card*(bn An ssC).card)):=by
 simp[df]
theorem dr (An:Finset G)(Da eeC ppC ssC:ℕ):
  (df An Da eeC ppC ssC).card<=
   (2*max 1 An.card)^(Da+eeC+ppC+ssC):=by
 rw [Dc]
 calc
  (bn An Da).card*
    ((bn An eeC).card*
     ((bn An ppC).card*(bn An ssC).card))<=
    (2*max 1 An.card)^Da*
     ((2*max 1 An.card)^eeC*
      ((2*max 1 An.card)^ppC*(2*max 1 An.card)^ssC)):=
   Nat.mul_le_mul (Bp An Da)
    (Nat.mul_le_mul (Bp An eeC)
     (Nat.mul_le_mul (Bp An ppC)
      (Bp An ssC)))
  _=(2*max 1 An.card)^(Da+eeC+ppC+ssC):=by
   simp only [pow_add,mul_assoc]
def pF (An:Finset G) (H s:ℕ):
  Finset (Finset G × Finset G × Finset G × Finset G):=
 df An H (30*H) (30*H+5*s) s
theorem mpD {G:Type u} [DecidableEq G] (An D EE0 P S:Finset G) (H s:ℕ)
  (Du:D⊆An) (Hu:EE0⊆An) (hPU:P⊆An) (hSU:S⊆An)
  (hD:D.card<=H) (he0:EE0.card<=30*H)
  (hP:P.card<=EE0.card+5*S.card) (hS:S.card<=s):
  (D,EE0,P,S)∈pF An H s:=by
 apply (md An D EE0 P S H (30*H) (30*H+5*s) s).mpr
 exact ⟨⟨Du,hD⟩,⟨Hu,he0⟩,
  ⟨hPU,hP.trans (Nat.add_le_add he0 (Nat.mul_le_mul_left 5 hS))⟩,⟨hSU,hS⟩⟩
theorem PY (An:Finset G) (H s:ℕ):
  (pF An H s).card<=
   (2*max 1 An.card)^(61*H+6*s):=by
 have Hx:H+30*H+(30*H+5*s)+s=61*H+6*s:=by ring
 simpa only [pF,Hx] using
  dr An H (30*H) (30*H+5*s) s
theorem Pd(An:Finset G)(H s:ℕ)
  (hn:2<=An.card):
  (pF An H s).card<=An.card^(122*H+12*s):=by
 have Hn:1<=An.card:=(by decide:1<=2).trans hn
 have HB:2*An.card<=An.card^2:=by
  simpa only[pow_two] using Nat.mul_le_mul_right An.card hn
 calc
  (pF An H s).card<=
    (2*max 1 An.card)^(61*H+6*s):=
   PY An H s
  _=(2*An.card)^(61*H+6*s):=by rw[max_eq_right Hn]
  _<=(An.card^2)^(61*H+6*s):=
   pow_le_pow_left' HB _
  _=An.card^(2*(61*H+6*s)):=(pow_mul _ _ _).symm
  _=An.card^(122*H+12*s):=by congr 1;ring
end DC
end GS
end
section
namespace GS.Pr
noncomputable section
def J (p:ℕ):ℕ:=⌈10000*Real.log (p:ℝ)/Real.log (Real.log (p:ℝ))⌉₊
def cO(p:ℕ):ℕ:=(J p-1)/6
theorem fK(p:ℕ):
  4*cO p<=J p:=by
 unfold cO
 omega
end
end GS.Pr
end
section
namespace GS.Asymptotics
open Filter Topology
open Pr
noncomputable section
theorem pv:
  Tendsto (fun p:{p:ℕ//p.Prime}=>p.val) atTop atTop:=by
 apply tendsto_atTop.2
 intro b
 obtain ⟨p,HB,hp⟩:=Nat.exists_infinite_primes b
 filter_upwards [eventually_ge_atTop (⟨p,hp⟩:{p:ℕ//p.Prime})] with q hq
 exact HB.trans hq
theorem ps:
  Tendsto (fun p:{p:ℕ//p.Prime}=>Nat.sqrt p.val) atTop atTop:=
 nT.comp pv
theorem Hl {k:ℕ} (hk:1<=k):1<=H k:=by
 apply (Nat.one_le_floor_iff _).mpr
 exact Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
theorem HP {q:ℕ}(hq:2<=q):
  (q/2)^(q/2)<=q.factorial:=by
 have HB:1<=q/2:=by omega
 have he:q/2<=q-q/2:=by omega
 calc
  (q/2)^(q/2)<=(q/2)^(q-q/2):=by gcongr
  _<=(q/2).factorial*(q/2)^(q-q/2):=by
   simpa only [Nat.succ_eq_add_one,Nat.zero_add,one_mul] using
    Nat.mul_le_mul_right ((q/2)^(q-q/2))
    (Nat.succ_le_of_lt (Nat.factorial_pos (q/2)))
  _<=q.factorial:=Nat.factorial_mul_pow_sub_le_factorial (Nat.div_le_self q 2)
theorem cOL {p:ℕ}
  (ht:1<=Real.log (p:ℝ)/Real.log (Real.log (p:ℝ))):
  1000*(Real.log (p:ℝ)/Real.log (Real.log (p:ℝ)))<=
   (cO p:ℝ):=by
 have hJ:10000*Real.log (p:ℝ)/Real.log (Real.log (p:ℝ))<=(J p:ℝ):=
  Nat.le_ceil _
 have hn:J p<=6*cO p+6:=by
  unfold cO
  omega
 have Hn:(J p:ℝ)<=6*(cO p:ℝ)+6:=by exact_mod_cast hn
 rw [mul_div_assoc] at hJ
 linarith
set_option maxRecDepth 10000 in
theorem ff {p q:ℕ} (hp:2<=p)
  (hx:1<=Real.log (p:ℝ))
  (hy:1<=Real.log (Real.log (p:ℝ)))
  (hsm:Real.log (Real.log (p:ℝ))<=(Real.log (p:ℝ))^(1/2:ℝ))
  (hq:1000*(Real.log (p:ℝ)/Real.log (Real.log (p:ℝ)))<=(q:ℝ)):
  (p:ℝ)/(q.factorial:ℝ)<=(p:ℝ)^(-100:ℝ):=by
 let x:ℝ:=Real.log (p:ℝ)
 let y:ℝ:=Real.log x
 let m:ℕ:=q/2
 have Hx:0<x:=lt_of_lt_of_le zero_lt_one hx
 have Hy:0<y:=lt_of_lt_of_le zero_lt_one hy
 have ht:1<=x/y:=by
  apply (one_le_div Hy).mpr
  have:=Real.log_le_sub_one_of_pos Hx
  dsimp [y]
  linarith
 have hq2:2<=q:=by
  have:(2:ℝ)<=q:=by change 1000*(x/y)<=(q:ℝ) at hq;linarith
  exact_mod_cast this
 have hqm:q<=4*m:=by dsimp [m];omega
 have hQM:(q:ℝ)<=4*(m:ℝ):=by exact_mod_cast hqm
 have hO:250*(x/y)<=(m:ℝ):=by
  change 1000*(x/y)<=(q:ℝ) at hq
  linarith
 have Hq:0<x^(1/2:ℝ):=Real.rpow_pos_of_pos Hx _
 have Hr:x^(1/2:ℝ)*x^(1/2:ℝ)=x:=by
  rw [← Real.rpow_add Hx]
  norm_num
 have Ht:x^(1/2:ℝ)<=x/y:=by
  apply (le_div_iff₀ Hy).mpr
  calc
   x^(1/2:ℝ)*y<=x^(1/2:ℝ)*x^(1/2:ℝ):=
    mul_le_mul_of_nonneg_left hsm (le_of_lt Hq)
   _=x:=Hr
 have HQ:x^(1/2:ℝ)<=(m:ℝ):=by linarith
 have hm0:0<(m:ℝ):=Hq.trans_le HQ
 have hLO:y/2<=Real.log (m:ℝ):=by
  have hh:=Real.log_le_log Hq HQ
  rw [Real.log_rpow Hx] at hh
  dsimp [y]
  linarith
 have Hh0:0<(q.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos q
 have hpow:(m:ℝ)^m<=(q.factorial:ℝ):=by
  exact_mod_cast HP hq2
 have Hlo:(m:ℝ)*Real.log (m:ℝ)<=Real.log (q.factorial:ℝ):=by
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos hm0 _) hpow
 have HR:125*x<=(m:ℝ)*Real.log (m:ℝ):=by
  calc
   125*x=(250*(x/y))*(y/2):=by field_simp [Hy.ne'];ring
   _<=(m:ℝ)*Real.log (m:ℝ):=
    mul_le_mul hO hLO (by positivity) (Nat.cast_nonneg _)
 have hp0:(0:ℝ)<p:=by exact_mod_cast (lt_of_lt_of_le (by norm_num:0<2) hp)
 have hfa:(p:ℝ)^(101:ℕ)<=(q.factorial:ℝ):=by
  apply (Real.log_le_log_iff (pow_pos hp0 _) Hh0).mp
  rw [Real.log_pow]
  change (101:ℝ)*x<=Real.log (q.factorial:ℝ)
  linarith
 calc
  (p:ℝ)/(q.factorial:ℝ)<=(p:ℝ)/(p:ℝ)^(101:ℕ):=
   div_le_div_of_nonneg_left (le_of_lt hp0) (pow_pos hp0 _) hfa
  _=(p:ℝ)^(-100:ℝ):=by
   have he:=(Real.rpow_sub hp0 (1:ℝ) (101:ℝ)).symm
   norm_num only [Real.rpow_one,Real.rpow_natCast,sub_eq_add_neg] at he
   simpa using he
theorem Ef:∀ᶠ p:ℕ in atTop,
  (p:ℝ)/((cO p).factorial:ℝ)<=(p:ℝ)^(-100:ℝ):=by
 have hLO:Tendsto (fun p:ℕ=>Real.log (p:ℝ)) atTop atTop:=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have Hlo:Tendsto (fun p:ℕ=>Real.log (Real.log (p:ℝ))) atTop atTop:=
  Real.tendsto_log_atTop.comp hLO
 have Hr:Tendsto (fun p:ℕ=>
   Real.log (Real.log (p:ℝ))/(Real.log (p:ℝ))^(1/2:ℝ)) atTop (𝓝 0):=
  (isLittleO_log_rpow_atTop (by norm_num:(0:ℝ)<1/2)).tendsto_div_nhds_zero.comp hLO
 have HR:∀ᶠ p:ℕ in atTop,
   Real.log (Real.log (p:ℝ))/(Real.log (p:ℝ))^(1/2:ℝ)<1:=
  (tendsto_order.1 Hr).2 1 (by norm_num)
 filter_upwards [eventually_ge_atTop (2:ℕ),hLO.eventually_ge_atTop 1,
  Hlo.eventually_ge_atTop 1,HR] with p hp hx hy hr
 have Hx:0<Real.log (p:ℝ):=lt_of_lt_of_le zero_lt_one hx
 have Hy:0<Real.log (Real.log (p:ℝ)):=lt_of_lt_of_le zero_lt_one hy
 have ht:1<=Real.log (p:ℝ)/Real.log (Real.log (p:ℝ)):=by
  apply (one_le_div Hy).mpr
  have:=Real.log_le_sub_one_of_pos Hx
  linarith
 have hsm:Real.log (Real.log (p:ℝ))<=(Real.log (p:ℝ))^(1/2:ℝ):=
  (div_lt_one (Real.rpow_pos_of_pos Hx _)).mp hr |>.le
 exact ff hp hx hy hsm (cOL ht)
theorem mfl (h:ℕ):
  (h:ℝ)^(4*h)<=((5*h).factorial:ℝ):=by
 have hn:h^(4*h)<=(5*h).factorial:=by
  calc
   h^(4*h)<=h.factorial*h^(4*h):=by
    simpa only [Nat.succ_eq_add_one,Nat.zero_add,one_mul] using
     Nat.mul_le_mul_right (h^(4*h))
     (Nat.succ_le_of_lt (Nat.factorial_pos h))
   _<=(5*h).factorial:=by
    simpa only [show 5*h-h=4*h by omega] using
     Nat.factorial_mul_pow_sub_le_factorial (show h<=5*h by omega)
 exact_mod_cast hn
theorem mbb {k v:ℝ} (hk:1<=k) (hv:0<=v)
  (hca:v<=k^(5/8:ℝ)):v^(26:ℕ)/(8*k^(18:ℕ))<=k^(-1:ℝ):=by
 have Hk:0<k:=lt_of_lt_of_le zero_lt_one hk
 calc
  v^(26:ℕ)/(8*k^(18:ℕ))
    <=(k^(5/8:ℝ))^(26:ℕ)/(8*k^(18:ℕ)):=by gcongr
  _=k^(-7/4:ℝ)/8:=by
   rw [← Real.rpow_mul_natCast Hk.le,← Real.rpow_natCast k 18]
   calc
    _=(k^((5/8:ℝ)*26)/k^(18:ℝ))/8:=by
     simp only [div_div,mul_comm,Nat.cast_ofNat]
    _=_:=by rw [← Real.rpow_sub Hk];norm_num
  _<=k^(-7/4:ℝ):=div_le_self (Real.rpow_nonneg Hk.le _) (by norm_num)
  _<=k^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
theorem nU {k μ:ℝ} {h:ℕ}
  (hk:1<=k) (hh:0<h) (hca:(h:ℝ)<=k^(5/8:ℝ))
  (Hu:0<=μ) (HU:μ<=(h:ℝ)^(6:ℕ)/(2*k^(4:ℕ))):
  (4*k^(2:ℕ))^h*μ^(5*h)/((5*h).factorial:ℝ)<=
   k^(-(h:ℝ)):=by
 have Hk:0<k:=lt_of_lt_of_le zero_lt_one hk
 have hh0:0<(h:ℝ):=by exact_mod_cast hh
 have Ht:=mfl h
 have HB:0<=4*k^(2:ℕ):=by positivity
 calc
  (4*k^(2:ℕ))^h*μ^(5*h)/((5*h).factorial:ℝ)
    <=(4*k^(2:ℕ))^h*μ^(5*h)/(h:ℝ)^(4*h):=
     div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg HB _) (pow_nonneg Hu _))
      (pow_pos hh0 _) Ht
  _<=(4*k^(2:ℕ))^h*
     ((h:ℝ)^(6:ℕ)/(2*k^(4:ℕ)))^(5*h)/(h:ℝ)^(4*h):=by
     gcongr
  _=((h:ℝ)^(26:ℕ)/(8*k^(18:ℕ)))^h:=by
   rw [pow_mul,pow_mul,← mul_pow,← div_pow]
   congr 1
   field_simp [Hk.ne',hh0.ne']
   ring
  _<=(k^(-1:ℝ))^h:=by
   gcongr
   exact mbb hk hh0.le hca
  _=k^(-(h:ℝ)):=by
   rw [← Real.rpow_mul_natCast Hk.le]
   congr 1
   ring
def Mf(k:ℕ):ℝ:=(k:ℝ)^(-(H k:ℝ))
theorem MZ:Tendsto Mf atTop (𝓝 0):=by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
   (nZ (by norm_num:(-1:ℝ)<0))
 · exact Eventually.of_forall fun k=>Real.rpow_nonneg (Nat.cast_nonneg k) _
 · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
   have hH:(1:ℝ)<=H k:=by exact_mod_cast Hl hk
   exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by linarith)
theorem cFT:
  Tendsto (fun p:ℕ=>(p:ℝ)^(-100:ℝ)) atTop (𝓝 0):=
 nZ (by norm_num)
end
end GS.Asymptotics
end
section
namespace GS.CT
open scoped BigOperators
open Filter Topology
open CM
universe u
section Finite
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
theorem UL
  (k:ℕ) (Hk:1<=k) (hk:k<=Fintype.card G)
  (Hq:k^2<=Fintype.card G) (NU:Fintype.card G<=2*k^2):
  uP (eS (Finset.univ:Finset G) k)
    (fun A=>¬ UC A 6
     (30*Pr.H k) (Pr.H k))<=
   (k:ℝ)^(-(Pr.H k:ℝ)):=by
 classical
 let h:=Pr.H k
 let μ:ℝ:=(Fintype.card G:ℝ)*(h.choose 6:ℝ)*
  DS.fR (Fintype.card G) k 6
 have HK:0<k:=lt_of_lt_of_le Nat.zero_lt_one Hk
 have hh:0<h:=lt_of_lt_of_le Nat.zero_lt_one (Asymptotics.Hl Hk)
 have hca:(h:ℝ)<=(k:ℝ)^(5/8:ℝ):=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
 have Hu:0<=μ:=
  mul_nonneg (by positivity) (DS.fN _ _ _)
 have HU:μ<=(h:ℝ)^6/(2*(k:ℝ)^4):=
  HA (Fintype.card G) k h HK hk Hq
 have nr:(Fintype.card G:ℝ)<=2*(k:ℝ)^2:=by
  exact_mod_cast NU
 have hDE:
   (∑ a∈Finset.range (h+1),((Fintype.card G).choose a:ℝ))<=
    (4*(k:ℝ)^2)^h:=by
  calc
   (∑ a∈Finset.range (h+1),((Fintype.card G).choose a:ℝ))<=
     ((2:ℝ)*(Fintype.card G:ℝ))^h:=
    cDC (Fintype.card G) h (Fintype.card_pos (α:=G))
   _<=(4*(k:ℝ)^2)^h:=
    pow_le_pow_left₀ (by positivity) (by linarith) h
 have Hn:=Ul
  (G:=G) k 6 (5*h) h hk (by norm_num)
 have HB:6*(5*h)=30*h:=by omega
 rw [HB] at Hn
 calc
  uP (eS (Finset.univ:Finset G) k)
    (fun A=>¬ UC A 6 (30*Pr.H k)
     (Pr.H k))<=
    (∑ a∈Finset.range (h+1),((Fintype.card G).choose a:ℝ))*
     μ^(5*h)/((5*h).factorial:ℝ):=Hn
  _<=(4*(k:ℝ)^2)^h*μ^(5*h)/((5*h).factorial:ℝ):=
   div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hDE (pow_nonneg Hu _)) (Nat.cast_nonneg _)
  _<=(k:ℝ)^(-(h:ℝ)):=
   Asymptotics.nU
    (by exact_mod_cast Hk) hh hca Hu HU
end Finite
noncomputable def Co (p:PI):ℝ:=
 uP
  (eS (Finset.univ:Finset (ZMod (p:ℕ))) (Nat.sqrt (p:ℕ)))
  (fun A=>¬ NB A (Pr.J (p:ℕ)))
noncomputable def Mu (p:PI):ℝ:=
 uP
  (eS (Finset.univ:Finset (ZMod (p:ℕ))) (Nat.sqrt (p:ℕ)))
  (fun A=>¬ UC A 6
   (30*Pr.H (Nat.sqrt (p:ℕ))) (Pr.H (Nat.sqrt (p:ℕ))))
noncomputable def Pf (p:PI):ℝ:=
 uP
  (eS (Finset.univ:Finset (ZMod (p:ℕ))) (Nat.sqrt (p:ℕ)))
  (fun A=>¬ (NB A (Pr.J (p:ℕ))/\
   UC A 6 (30*Pr.H (Nat.sqrt (p:ℕ)))
    (Pr.H (Nat.sqrt (p:ℕ)))))
theorem pCF (p:PI):
  Co p<=
   ((p:ℕ):ℝ)/((Pr.cO (p:ℕ)).factorial:ℝ):=by
 unfold Co
 have h:=nB (G:=ZMod (p:ℕ))
  (Nat.sqrt (p:ℕ)) (Pr.J (p:ℕ))
  (Pr.cO (p:ℕ))
  (by simpa only [ZMod.card] using Nat.sqrt_le_self (p:ℕ))
  (by simpa only [ZMod.card] using Nat.sqrt_le' (p:ℕ))
  (Pr.fK (p:ℕ))
 simpa only [ZMod.card] using h
theorem pY (p:PI)(hk:3<=Nat.sqrt (p:ℕ)):
   Mu p<=Asymptotics.Mf (Nat.sqrt (p:ℕ)):=by
 unfold Mu Asymptotics.Mf
 apply UL
 · omega
 · simpa only [ZMod.card] using Nat.sqrt_le_self (p:ℕ)
 · simpa only [ZMod.card] using Nat.sqrt_le' (p:ℕ)
 · have hs:=Nat.lt_succ_sqrt' (p:ℕ)
   have hm:=Nat.mul_le_mul_left (Nat.sqrt (p:ℕ)) hk
   have Hr:(p:ℕ)<=2*(Nat.sqrt (p:ℕ))^2:=by nlinarith
   simpa only [ZMod.card] using Hr
theorem EE:
  ∀ᶠ p:PI in atTop,
   Co p<=((p:ℕ):ℝ)^(-100:ℝ):=by
 have Ht:=Asymptotics.pv.eventually
  Asymptotics.Ef
 filter_upwards[Ht] with p hp
 exact(pCF p).trans hp
theorem eU:
  ∀ᶠ p:PI in atTop,
   Mu p<=Asymptotics.Mf (Nat.sqrt (p:ℕ)):=by
 filter_upwards [Asymptotics.ps.eventually_ge_atTop 3] with p hp
 exact pY p hp
theorem pCI (p:PI):
 Pf p<=Co p+Mu p:=(um _ _ _ (fun _ _=>not_and_or.mp)).trans (uL _ _ _)
theorem eu:
  ∀ᶠ p:PI in atTop,
   Pf p<=((p:ℕ):ℝ)^(-100:ℝ)+
    Asymptotics.Mf (Nat.sqrt (p:ℕ)):=by
 filter_upwards [EE,
  eU] with p hc hm
 exact (pCI p).trans (add_le_add hc hm)
theorem pz:
  Tendsto Pf atTop (𝓝 (0:ℝ)):=by
 have Hr:Tendsto
   (fun p:PI=>((p:ℕ):ℝ)^(-100:ℝ)+
    Asymptotics.Mf (Nat.sqrt (p:ℕ))) atTop (𝓝 (0:ℝ)):=by
  simpa only [Function.comp_def,zero_add] using
   ((Asymptotics.cFT.comp
    Asymptotics.pv).add
    (Asymptotics.MZ.comp
     Asymptotics.ps))
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hr
 · exact Eventually.of_forall (fun p=>uN _ _)
 · exact eu
end GS.CT
end
section
namespace GS
namespace WC
open scoped BigOperators FinsetFamily
universe u v
open SP
section LC
variable{α:Type u}[DecidableEq α]
theorem BS (U:Finset α)(θ:ℝ)(f g:Finset α->ℝ):
  bm U θ (fun B=>f B-g B)=bm U θ f-bm U θ g:=by
 simp only [bm,mul_sub,Finset.sum_sub_distrib]
theorem Ha (U:Finset α)(θ:ℝ)
  (Y:Finset α->ℝ)(s:ℝ):
  HasDerivAt
   (fun t=>bm U θ (fun B=>Real.exp (-t*Y B)))
   (-bm U θ (fun B=>Y B*Real.exp (-s*Y B))) s:=by
 have Ht (B:Finset α):
   HasDerivAt (fun t=>bW U B θ*Real.exp (-t*Y B))
    (-(bW U B θ*(Y B*Real.exp (-s*Y B)))) s:=by
  convert! (((hasDerivAt_id s).neg.mul_const (Y B)).exp).const_mul
   (bW U B θ) using 1;simp [mul_comm]
 simpa only [bm,Finset.sum_neg_distrib] using
  (HasDerivAt.fun_sum (fun B (_:B∈U.powerset)=>Ht B))
theorem BT
  (U:Finset α) (θ:ℝ) (Y:Finset α->ℝ) (μ Δ:ℝ)
  (Ht:∀ s,0<=s->
   (μ - s*Δ)*bm U θ (fun B=>Real.exp (-s*Y B))<=
    bm U θ (fun B=>Y B*Real.exp (-s*Y B)))
  {s:ℝ} (hs:0<=s):
  bm U θ (fun B=>Real.exp (-s*Y B))<=
   Real.exp (-s*μ+s^2*Δ/2):=by
 let L:ℝ->ℝ:=fun t=>bm U θ (fun B=>Real.exp (-t*Y B))
 let Q:ℝ->ℝ:=fun t=>t*μ - t^2*Δ/2
 let H:ℝ->ℝ:=fun t=>L t*Real.exp (Q t)
 let D:ℝ->ℝ:=fun t=>
  ((μ - t*Δ)*L t -
   bm U θ (fun B=>Y B*Real.exp (-t*Y B)))*Real.exp (Q t)
 have hH (t:ℝ):HasDerivAt H (D t) t:=by
  have hL:=Ha U θ Y t
  have hQ:HasDerivAt Q (μ - t*Δ) t:=by
   convert! ((hasDerivAt_id t).mul_const μ).sub
    ((((hasDerivAt_id t).pow 2).mul_const Δ).div_const 2) using 1
   simp [mul_comm];ring
  convert! hL.mul hQ.exp using 1;simp [D,L,mul_comm];ring
 have Hn:AntitoneOn H (Set.Ici 0):=by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
   (fun t _=>(hH t).continuousAt.continuousWithinAt)
   (fun t _=>(hH t).hasDerivWithinAt)
  intro t ht
  have HT:0<=t:=Set.mem_Ici.mp (interior_subset ht)
  exact mul_nonpos_of_nonpos_of_nonneg
   (sub_nonpos.mpr (Ht t HT)) (Real.exp_nonneg _)
 have hH0:H 0=1:=by
  simp [H,L,Q,bo]
 have hbound:L s*Real.exp (Q s)<=1:=by
  have h:=Hn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  simpa only [hH0] using h
 calc
  _<=1/Real.exp (Q s):=(le_div_iff₀ (Real.exp_pos _)).mpr hbound
  _=_:=by
   rw [one_div,← Real.exp_neg]
   congr 1
   dsimp [Q]
   ring
theorem Lo
   (U:Finset α){θ:ℝ}(Ht:0<=θ)(hT1:θ<=1)
   (Y:Finset α->ℝ)(μ Δ t:ℝ)(hΔ:0<Δ)(ht:0<t)
   (LA:∀ s,0<=s->
     bm U θ (fun B=>Real.exp (-s*Y B))<=
       Real.exp (-s*μ+s^2*Δ/2)):
   bm U θ (fun B=>if Y B<=μ-t then 1 else 0)<=
     Real.exp (-(t^2)/(2*Δ)):=by
 classical
 let s:ℝ:=t/Δ
 have hs:0<=s:=(div_pos ht hΔ).le
 have HN (B:Finset α):
     Real.exp (-s*(μ-t))*(if Y B<=μ-t then 1 else 0)<=
       Real.exp (-s*Y B):=by
   split_ifs with hB
   · simp only [mul_one]
     apply Real.exp_le_exp.mpr
     exact mul_le_mul_of_nonpos_left hB (neg_nonpos.mpr hs)
   · simpa using Real.exp_nonneg (-s*Y B)
 have Hn:=Bm U Ht hT1 (fun B _=>HN B)
 rw [BM] at Hn
 have hbound:=Hn.trans (LA s hs)
 have Hr:
     bm U θ (fun B=>if Y B<=μ-t then 1 else 0)<=
       Real.exp (-s*μ+s^2*Δ/2)/Real.exp (-s*(μ-t)):=by
   apply (le_div_iff₀ (Real.exp_pos _)).mpr
   simpa only [mul_comm] using hbound
 calc
   _<=_:=Hr
   _=_:=by
     rw [←Real.exp_sub]
     congr 1
     dsimp [s]
     field_simp
     ring
end LC
section wc
variable{α:Type u}{ι:Type v}[DecidableEq α]
noncomputable def monomial(S B:Finset α):ℝ:=if S⊆B then 1 else 0
theorem Mn {U S:Finset α}(Hu:S⊆U)(θ:ℝ)(f:Finset α->ℝ):
  bm U θ (fun B=>monomial S B*f B)=
   θ^S.card*bm U θ (fun B=>f (B∪S)):=by
 have h:=BL Hu θ (fun C=>f (C∪S))
 simp only [Finset.sdiff_union_self_eq_union] at h
 rw [←h]
 apply bc
 intro B _
 by_cases hB:S⊆B
 · simp [monomial,hB,Finset.union_eq_left.mpr hB]
 · simp [monomial,hB]
theorem aN {U S:Finset α} (Hu:S⊆U)
  {θ:ℝ} (h₀:0<=θ) (h₁:θ<=1) {f:Finset α->ℝ} (hf:Antitone f):
  bm U θ (fun B=>monomial S B*f B)<=θ^S.card*bm U θ f:=by
 rw [Mn Hu]
 exact mul_le_mul_of_nonneg_left (Bm U h₀ h₁
  fun _ _=>hf Finset.subset_union_left) (pow_nonneg h₀ _)
theorem cSe (I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(B:Finset α):
  cS I support weight B=∑i∈I,weight i*monomial (support i) B:=by
 unfold cS
 apply Finset.sum_congr rfl
 intro i _
 by_cases h:support i⊆B<;>simp [monomial,h]
theorem MM (U:Finset α)(θ:ℝ)(I:Finset ι)
  (support:ι->Finset α)(weight:ι->ℝ)(f:Finset α->ℝ):
  bm U θ (fun B=>cS I support weight B*f B)=
   ∑i∈I,weight i*bm U θ (fun B=>monomial (support i) B*f B):=by
 simp only [cSe,Finset.sum_mul,mul_assoc,bs,
  BM]
theorem bS (U:Finset α) (θ:ℝ)
  (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
  (HB:∀ i∈I,support i⊆U):
  bm U θ (cS I support weight)=
   ∑ i∈I,weight i*θ^(support i).card:=by
 have h:=MM U θ I support weight (fun _=>1)
 simp only [mul_one] at h
 rw [h]
 exact Finset.sum_congr rfl fun i hi=>congrArg (weight i*·) (Bs (HB i hi) θ)
noncomputable def lO (I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(θ:ℝ)(S:Finset α):ℝ:=by
 classical
 exact∑j∈I.filter (fun j=>¬ Disjoint S (support j)),
  weight j*θ^(S∪support j).card
noncomputable def wO (I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(θ:ℝ):ℝ:=
 ∑i∈I,weight i*lO I support weight θ (support i)
theorem tI
   (U:Finset α) {θ s:ℝ} (h₀:0<=θ) (h₁:θ<=1) (hs:0<=s)
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i)
   (S:Finset α) (hS:S⊆U):
   (θ^S.card - s*lO I support weight θ S)*
       bm U θ (fun B=>Real.exp (-s*cS I support weight B))<=
     bm U θ (fun B=>
       monomial S B*Real.exp (-s*cS I support weight B)):=by
 classical
 let Y:=cS I support weight
 let F:=fun B=>Real.exp (-s*Y B)
 let J:=I.filter (fun j=>¬ Disjoint S (support j))
 let Z:=cS J (fun j=>support j \ S) weight
 have hF:Antitone F:=fun _ _ h=>Real.exp_le_exp.mpr
   (mul_le_mul_of_nonpos_left (DS.mo I support weight hw h) (neg_nonpos.mpr hs))
 have IC (B:Finset α):Y (B∪S)<=Y B+Z B:=by
   simp only [Y,Z,J,cS,Finset.sum_filter,← Finset.sum_add_distrib]
   apply Finset.sum_le_sum
   intro j hj
   by_cases h:support j⊆B∪S
   · have hd:support j \ S⊆B:=fun x hx=>
       (Finset.mem_union.mp (h (Finset.mem_sdiff.mp hx).1)).resolve_right (Finset.mem_sdiff.mp hx).2
     by_cases dd:Disjoint S (support j)
     · have hB:support j⊆B:=by simpa only [Finset.sdiff_eq_self_of_disjoint dd.symm] using hd
       simp [dd,h,hB]
     · simp only [dd,not_false_eq_true,h,hd,if_true]
       split_ifs<;>linarith [hw j hj]
   · simp only [if_neg h]
     split_ifs<;>linarith [hw j hj]
 have cross:θ^S.card*bm U θ (fun B=>Z B*F B)<=
     lO I support weight θ S*bm U θ F:=by
   rw [show Z=cS J (fun j=>support j \ S) weight from rfl,MM]
   unfold lO
   rw [Finset.mul_sum,Finset.sum_mul]
   apply Finset.sum_le_sum
   intro j hj
   have Hj:=(Finset.mem_filter.mp hj).1
   have h:=aN (Finset.sdiff_subset.trans (HB j Hj):
     support j \ S⊆U) h₀ h₁ hF
   have hp:θ^S.card*θ^(support j \ S).card=θ^(S∪support j).card:=by
     rw [← pow_add,add_comm,← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
       Finset.sdiff_union_self_eq_union,Finset.union_comm]
   calc
     _=weight j*(θ^S.card*_):=by ring
     _<=weight j*(θ^S.card*(θ^(support j \ S).card*bm U θ F)):=
       mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_nonneg h₀ _)) (hw j Hj)
     _=_:=by rw [← mul_assoc (θ^S.card),hp];ring
 have pointwise (B:Finset α):F B - s*(Z B*F B)<=F (B∪S):=by
   calc
     _=F B*(1 - s*Z B):=by ring
     _<=F B*Real.exp (-(s*Z B)):=
       mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (Real.exp_nonneg _)
     _=Real.exp (-s*(Y B+Z B)):=by dsimp [F];rw [← Real.exp_add];congr 1;ring
     _<=_:=Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (IC B) (neg_nonpos.mpr hs))
 have h:=Bm U h₀ h₁ (fun B _=>pointwise B)
 rw [BS,BM] at h
 change _*bm U θ F<=bm U θ (fun B=>monomial S B*F B)
 rw [Mn hS]
 nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg h₀ S.card),
   mul_le_mul_of_nonneg_left cross hs]
theorem ti
  (U:Finset α) {θ s:ℝ} (h₀:0<=θ) (h₁:θ<=1) (hs:0<=s)
  (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
  (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i):
  (bm U θ (cS I support weight) - s*wO I support weight θ)*
    bm U θ (fun B=>Real.exp (-s*cS I support weight B))<=
   bm U θ (fun B=>cS I support weight B*
    Real.exp (-s*cS I support weight B)):=by
 rw [MM,bS U θ I support weight HB]
 simp only [wO,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
 apply Finset.sum_le_sum
 intro i hi
 convert mul_le_mul_of_nonneg_left
  (tI U h₀ h₁ hs I support weight HB hw _ (HB i hi)) (hw i hi)
  using 1
 ring
theorem wB
  (U:Finset α){θ s:ℝ}(Ht:0<=θ)(hT1:θ<=1)(hs:0<=s)
  (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)
  (HB:∀ i∈I,support i⊆U)(hw:∀ i∈I,0<=weight i):
  bm U θ (fun B=>Real.exp (-s*cS I support weight B))<=
   Real.exp (-s*bm U θ (cS I support weight)+
    s^2*wO I support weight θ/2):=by
 apply BT
   U θ (cS I support weight)
   (bm U θ (cS I support weight))
   (wO I support weight θ) ?_ hs
 intro t ht
 exact ti U Ht hT1 ht I support weight HB hw
theorem wt
  (U:Finset α){θ:ℝ}(Ht:0<=θ)(hT1:θ<=1)
  (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)
  (HB:∀ i∈I,support i⊆U)(hw:∀ i∈I,0<=weight i)
  (D t:ℝ)(hD:0<D)(ht:0<t)
  (Hv:wO I support weight θ<=D):
  bm U θ (fun B=>if cS I support weight B<=
    bm U θ (cS I support weight) - t then 1 else 0)<=
   Real.exp (-(t^2)/(2*D)):=by
 apply Lo U Ht hT1
   (cS I support weight)
   (bm U θ (cS I support weight)) D t hD ht
 intro s hs
 refine (wB U Ht hT1 hs I support weight HB hw).trans ?_
 apply Real.exp_le_exp.mpr
 have hmul:=mul_le_mul_of_nonneg_left Hv (sq_nonneg s)
 linarith
end wc
end WC
end GS
end
section
namespace GS.WC
open scoped BigOperators
section Bl
def Bn(N m j:ℕ):ℕ:=
 N.choose j*m^j*(N-m)^(N-j)
theorem Br (N m j:ℕ)(hj:j<N):
  Bn N m (j+1)*((j+1)*(N-m))=
   Bn N m j*((N-j)*m):=by
 have hpow:N-j=(N - (j+1))+1:=by omega
 have Hw:(N-m)^(N-j)=
   (N-m)^(N - (j+1))*(N-m):=by rw [hpow,pow_succ]
 have hc:=Nat.choose_succ_right_eq N j
 unfold Bn
 rw [pow_succ,Hw]
 calc
  _=(N.choose (j+1)*(j+1))*m^j*m*
    (N-m)^(N - (j+1))*(N-m):=by ring
  _=_:=by rw [hc];ring
theorem Nu (N m j:ℕ) (hm:m<=N) (hj:j<=N):
   Bn N m j<=Bn N m m:=by
 rcases eq_or_lt_of_le hm with rfl | Ht
 · rcases eq_or_lt_of_le hj with rfl | hj
   · rfl
   · simp [Bn,zero_pow (Nat.sub_pos_of_lt hj).ne']
 let f:=Bn N m
 have cancel (i:ℕ):0<(i+1)*(N-m):=Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt Ht)
 rcases le_total j m with Hj | HJ
 · have inc:MonotoneOn f (Set.Iic m):=by
     apply monotoneOn_of_le_succ Set.ordConnected_Iic
     intro i _ _ hi
     have hi':i+1<=m:=hi
     change Bn N m i<=Bn N m (i+1)
     apply Nat.le_of_mul_le_mul_right _ (cancel i)
     rw [Br N m i (by omega)]
     apply Nat.mul_le_mul_left
     simpa only [Nat.mul_comm (N-i)] using
       Nat.mul_le_mul hi' (Nat.sub_le_sub_left (Nat.le_of_succ_le hi') N)
   exact inc (Set.mem_Iic.mpr Hj) (Set.mem_Iic.mpr le_rfl) Hj
 · have dec:AntitoneOn f (Set.Icc m N):=by
     apply antitoneOn_of_succ_le Set.ordConnected_Icc
     intro i _ hi hi'
     have hmi:m<=i:=hi.1
     have Hn:i+1<=N:=hi'.2
     change Bn N m (i+1)<=Bn N m i
     apply Nat.le_of_mul_le_mul_right _ (cancel i)
     rw [Br N m i (by omega)]
     apply Nat.mul_le_mul_left
     simpa only [Nat.mul_comm (N-i)] using
       Nat.mul_le_mul (hmi.trans (Nat.le_succ _)) (Nat.sub_le_sub_left hmi N)
   exact dec ⟨le_rfl,hm⟩ ⟨HJ,hj⟩ HJ
theorem Bb (N m:ℕ)(hm:m<=N):
  N^N<=(N+1)*Bn N m m:=by
 calc
  _=∑j∈Finset.range (N+1),Bn N m j:=by
   simpa only [Bn,Nat.cast_id,Nat.add_sub_of_le hm,mul_comm,mul_left_comm,mul_assoc]
    using add_pow m (N-m) N
  _<=∑_∈Finset.range (N+1),Bn N m m:=
   Finset.sum_le_sum fun j hj=>Nu N m j hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  _=_:=by simp
noncomputable def BN(N m j:ℕ):ℝ:=
 (N.choose j:ℝ)*((m:ℝ)/N)^j*(1 -(m:ℝ)/N)^(N-j)
theorem bmm(N m:ℕ)(hm:m<=N):
   1<=((N+1:ℕ):ℝ)*BN N m m:=by
 rcases Nat.eq_zero_or_pos N with rfl | hN
 · have:=Nat.eq_zero_of_le_zero hm
   simp_all[BN]
 have h₀:(N:ℝ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
 have Hr:1 -(m:ℝ)/N=((N-m:ℕ):ℝ)/N:=by
   rw[Nat.cast_sub hm]
   field_simp
 have Hn:(N:ℝ)^m*N^(N-m)=(N:ℝ)^N:=by
   rw[←pow_add,Nat.add_sub_of_le hm]
 have h:(N:ℝ)^N<=((N+1:ℕ):ℝ)*(Bn N m m:ℝ):=by
   exact_mod_cast Bb N m hm
 simp only[Bn,Nat.cast_mul,Nat.cast_pow] at h
 unfold BN
 rw[Hr,div_pow,div_pow]
 field_simp
 nlinarith only[h,Hn]
end Bl
end GS.WC
end
section
namespace GS.DE
open scoped BigOperators Classical
universe u
variable{α:Type u}[DecidableEq α]
theorem UE (U:Finset α) (n b:ℕ)
   (bd:Finset α->Prop) (hb:b<=n) (hn:n<=U.card)
   (Hw:∀ C B:Finset α,C⊆B->bd B->bd C):
   uP (eS U n) (fun B=>∃ E⊆B,E.card<=b/\bd (B \ E))<=
     (n.choose b:ℝ)*uP (eS U (n - b)) bd:=by
 classical
 let rW:=(eS U (n-b)).filter bd
 have Ht:=US (eS U n) rW (fun C B=>C⊆B)
 refine (le_trans (um _ _ _ ?_) Ht).trans_eq ?_
 · rintro B hB ⟨E,hEB,hc,HB⟩
   obtain ⟨Hu,Hn⟩:=Ms.mp hB
   obtain ⟨D,hED,db,hD⟩:=Finset.exists_subsuperset_card_eq hEB hc (Hn.symm ▸ hb)
   refine ⟨B \ D,Finset.mem_filter.mpr ⟨Ms.mpr ⟨Finset.sdiff_subset.trans Hu,
     by rw [Finset.card_sdiff_of_subset db,Hn,hD]⟩,
     Hw _ _ (Finset.sdiff_subset_sdiff_right B hED) HB⟩,Finset.sdiff_subset⟩
 · have HR (C) (hC:C∈rW):
       uP (eS U n) (fun B=>C⊆B)=
       (n.choose b:ℝ)/U.card.choose (n-b):=by
     obtain ⟨hCU,Hr⟩:=Ms.mp (Finset.mem_filter.mp hC).1
     rw [DS.er U C n hCU hn,
       Hr,DS.FC,Nat.choose_symm hb]
   rw [Finset.sum_congr rfl HR,Finset.sum_const,nsmul_eq_mul,uf,
     Ce]
   dsimp [rW]
   ring
end GS.DE
end
section
namespace GS
namespace WC
open scoped BigOperators FinsetFamily
open SP
universe u v
section Tr
variable{α:Type u}{ι:Type v}[DecidableEq α]
theorem Sy(N m:ℕ):0<=(m:ℝ)/N:=by positivity
theorem sy (N m:ℕ)(hm:m<=N):(m:ℝ)/N<=1:=by
 by_cases hN:N=0
 · subst N
   simp
 · have Hn:(0:ℝ)<N:=by exact_mod_cast Nat.pos_of_ne_zero hN
   exact (div_le_one Hn).mpr (by exact_mod_cast hm)
theorem bL (U:Finset α)(m:ℕ)(hm:m<=U.card)
  (θ:ℝ)(f:Finset α->ℝ):
  bm U θ (fun B=>if B.card=m then f B else 0)=
   ((U.card.choose m:ℝ)*θ^m*(1-θ)^(U.card-m))*
    uM (eS U m) f:=by
 classical
 have hc:(U.card.choose m:ℝ)≠0:=by
  exact_mod_cast (Nat.choose_pos hm).ne'
 calc
  _=∑B∈eS U m,bW U B θ*f B:=by
   simp only [bm,mul_ite,mul_zero]
   rw [←Finset.sum_filter,←Finset.powersetCard_eq_filter]
   rfl
  _=(θ^m*(1-θ)^(U.card-m))*∑B∈eS U m,f B:=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro B hB
   obtain ⟨Hu,hBm⟩:=Ms.mp hB
   simp only [bW,Finset.card_sdiff_of_subset Hu,hBm]
  _=_:=by
   rw [uM,Ce]
   field_simp [hc]
theorem eV (U:Finset α) (m:ℕ) (hm:m<=U.card)
  (event:Finset α->Prop) [DecidablePred event]:
  BN U.card m m*uP (eS U m) event<=
   bm U ((m:ℝ)/U.card) (fun B=>if event B then 1 else 0):=by
 classical
 let θ:ℝ:=(m:ℝ)/U.card
 have Ht:0<=θ:=Sy U.card m
 have hT1:θ<=1:=sy U.card m hm
 have Hr:=bL U m hm θ
  (fun B=>if event B then 1 else 0)
 rw [← ui] at Hr
 have Hn:bm U θ
   (fun B=>if B.card=m then (if event B then 1 else 0) else 0)<=
   bm U θ (fun B=>if event B then 1 else 0):=by
  apply Bm U Ht hT1
  intro B _
  split_ifs<;>norm_num
 rw [Hr] at Hn
 exact Hn
theorem eSp (U:Finset α) (m:ℕ)
  (hm:m<=U.card) (event:Finset α->Prop) [DecidablePred event]:
  uP (eS U m) event<=
   ((U.card+1:ℕ):ℝ)*
    bm U ((m:ℝ)/U.card) (fun B=>if event B then 1 else 0):=by
 classical
 have hmo:=bmm U.card m hm
 have hP:=uN (eS U m) event
 have hma:=eV U m hm event
 calc
  _=1*uP (eS U m) event:=by ring
  _<=(((U.card+1:ℕ):ℝ)*BN U.card m m)*
    uP (eS U m) event:=mul_le_mul_of_nonneg_right hmo hP
  _=((U.card+1:ℕ):ℝ)*
    (BN U.card m m*uP (eS U m) event):=by ring
  _<=_:=mul_le_mul_of_nonneg_left hma (Nat.cast_nonneg _)
theorem eB (U:Finset α) (m:ℕ) (hm:m<=U.card)
  (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
  (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i):
  uM (eS U m) (cS I support weight)<=
   bm U ((m:ℝ)/U.card) (cS I support weight):=by
 rw [DS.uS,
  bS U ((m:ℝ)/U.card) I support weight HB]
 apply Finset.sum_le_sum
 intro i hi
 exact mul_le_mul_of_nonneg_left
  (DS.EP U (support i) m (HB i hi) hm) (hw i hi)
end Tr
section Pv
variable{α:Type u}{ι:Type v}[DecidableEq α]
theorem wd (I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(hw:∀ i∈I,0<=weight i)
  {ρ θ:ℝ}(Hr:0<=ρ)(Ht:ρ<=θ):
  wO I support weight ρ<=wO I support weight θ:=by
 classical
 unfold wO lO
 apply Finset.sum_le_sum
 intro i hi
 apply mul_le_mul_of_nonneg_left _ (hw i hi)
 apply Finset.sum_le_sum
 intro j hj
 apply mul_le_mul_of_nonneg_left _ (hw j (Finset.mem_filter.mp hj).1)
 exact pow_le_pow_left₀ Hr Ht _
theorem Ew
   (U:Finset α) (n b:ℕ) (Hn:0<n) (hb:b<=n) (hn:n<=U.card)
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i)
   (d:ℕ) (hd:∀ i∈I,(support i).card<=d)
   (D t:ℝ) (hD:0<D) (ht:0<t)
   (Hv:wO I support weight ((n:ℝ)/U.card)<=D):
   uP (eS U n) (fun B=>∃ E⊆B,E.card<=b/\
     cS I support weight (B \ E)<
       uM (eS U n) (cS I support weight) -
         (((d:ℝ)*b/n)*uM (eS U n) (cS I support weight)+t))<=
     (n.choose b:ℝ)*((U.card+1:ℕ):ℝ)*Real.exp (-(t^2)/(2*D)):=by
 classical
 let Y:=cS I support weight
 let ρ:ℝ:=(n:ℝ)/U.card
 let q:ℝ:=(b:ℝ)/n
 let θ:ℝ:=((n-b:ℕ):ℝ)/U.card
 have hq:0<=q:=by dsimp [q];positivity
 have Hq:q<=1:=(div_le_one (Nat.cast_pos.mpr Hn)).mpr (Nat.cast_le.mpr hb)
 have hρ:0<=ρ:=by dsimp [ρ];positivity
 have Ht:0<=θ:=by dsimp [θ];positivity
 have Hr:θ<=ρ:=div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
 have hT1:=Hr.trans (sy _ _ hn)
 have hSC:θ=(1-q)*ρ:=by
   dsimp [θ,q,ρ]
   rw [Nat.cast_sub hb]
   field_simp [Nat.cast_ne_zero.mpr Hn.ne',Nat.cast_ne_zero.mpr (Hn.trans_le hn).ne']
 let μ:=uM (eS U n) Y
 have DF:(1 - d*q)*μ<=bm U θ Y:=by
   by_cases HN:0<=1 - d*q
   · refine (mul_le_mul_of_nonneg_left (eB U n hn I support weight HB hw) HN).trans ?_
     simp only [Y,bS U _ I support weight HB,Finset.mul_sum]
     apply Finset.sum_le_sum
     intro i hi
     have hDE:((support i).card:ℝ)<=d:=Nat.cast_le.mpr (hd i hi)
     have hpow:=one_add_mul_le_pow (a:=-q) (by linarith:-2<=-q) (support i).card
     have hco:1 - d*q<=(1-q)^(support i).card:=by
       simp only [← sub_eq_add_neg] at hpow
       linarith [mul_le_mul_of_nonneg_right hDE hq]
     rw [hSC,mul_pow]
     change _<=weight i*(_*ρ^_)
     calc
       _=weight i*((1 - d*q)*ρ^(support i).card):=by ring
       _<=_:=mul_le_mul_of_nonneg_left
         (mul_le_mul_of_nonneg_right hco (pow_nonneg hρ _)) (hw i hi)
   · have hY (B):0<=Y B:=by
       apply Finset.sum_nonneg
       intro i hi
       split_ifs<;>simp_all
     exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge HN)
       (Un _ _ fun B _=>hY B)).trans
       (br U Ht hT1 fun B _=>hY B)
 let bd:=fun B=>Y B<=bm U θ Y - t
 have Hde:=DE.UE U n b bd hb hn
   (fun _ _ hCB hba=>(DS.mo I support weight hw hCB).trans hba)
 have condition:=eSp U (n-b) ((Nat.sub_le _ _).trans hn) bd
 have tail:=wt U Ht hT1 I support weight HB hw D t hD ht
   ((wd I support weight hw Ht Hr).trans Hv)
 rw [mul_assoc]
 refine (le_trans (um _ _ _ ?_) Hde).trans (mul_le_mul_of_nonneg_left
   (condition.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
 rintro B _ ⟨E,hEB,hc,h⟩
 refine ⟨E,hEB,hc,?_⟩
 change Y (B \ E)<=bm U θ Y - t
 change Y (B \ E)<μ - ((d*(b:ℝ)/n)*μ+t) at h
 rw [mul_div_assoc] at h
 change Y (B \ E)<μ - (d*q*μ+t) at h
 linarith
theorem srf {κ:Type v}
  (sample:Finset (Finset α))(blocks:Finset κ)(b:ℕ)
  (Y:κ->Finset α->ℝ)(target:κ->ℝ):
  uP sample (fun B=>∃ E⊆B,E.card<=b/\
    (∑i∈blocks,Y i (B \ E))<∑i∈blocks,target i)<=
   ∑i∈blocks,uP sample
    (fun B=>∃ E⊆B,E.card<=b/\Y i (B \ E)<target i):=by
 refine le_trans ?_ (US sample blocks
  (fun i B=>∃ E⊆B,E.card<=b/\Y i (B \ E)<target i))
 apply um
 intro B _ hB
 obtain ⟨E,hEB,Hr,hsum⟩:=hB
 obtain ⟨i,hi,Hv⟩:=Finset.exists_lt_of_sum_lt hsum
 exact ⟨i,hi,E,hEB,Hr,Hv⟩
end Pv
section NR
theorem DL (μ M a:ℝ)(r:ℕ)
  (Hu:0<=μ)(hM:μ<=M)(ha:0<a):
  (μ/(μ+a))^r<=Real.exp (-(r:ℝ)*a/(M+a)):=by
 have Hn:=add_pos_of_nonneg_of_pos Hu ha
 have Hr:μ/(μ+a)=1-a/(μ+a):=by field_simp;ring
 have HB:μ/(μ+a)<=Real.exp (-(a/(M+a))):=by
  rw [Hr]
  exact (sub_le_sub_left (div_le_div_of_nonneg_left ha.le Hn (by linarith:μ+a<=M+a)) 1).trans
   (Real.one_sub_le_exp_neg _)
 refine (pow_le_pow_left₀ (div_nonneg Hu Hn.le) HB r).trans_eq ?_
 rw [←Real.exp_nat_mul]
 congr 1
 ring
end NR
end WC
end GS
end
section
namespace GS
namespace SM
open scoped BigOperators Pointwise
open DP cm
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def Fs (d:Finset G × Finset G × Finset G × Finset G)(x:G):Finset G:=
 d.2.2.2.filter (fun t=>x-t∈ss d)
noncomputable def lT (d:Finset G × Finset G × Finset G × Finset G):Finset G:=by
 classical
 exact Finset.univ.filter (fun x=>∃ t∈Fs d x,t+t-x∈d.1)
noncomputable def wT (d:Finset G × Finset G × Finset G × Finset G):Finset G:=by
 classical
 exact Finset.univ.filter (fun x=>
  ∃ t∈Fs d x,∃ q∈Fs d x,∃ r∈Fs d x,
   t≠q/\t≠r/\q≠r/\t+q-x∈d.1/\t+r-x∈d.1)
noncomputable def bT(d:Finset G × Finset G × Finset G × Finset G):Finset G:=
 lT d∪wT d
noncomputable def eT (d:Finset G × Finset G × Finset G × Finset G):Finset G:=by
 classical
 exact Finset.univ.filter (fun x=>∃ t∈Fs d x,∃ q∈d.2.2.2,
  q - (x-t)∈d.1/\x-q∉ss d)
theorem crI (d:Finset G × Finset G × Finset G × Finset G)
   (x:G)(B:Finset G)(Hu:B⊆sU d):
   (rI d x∩B).card=rC B d.2.2.2 x:=by
 classical
 unfold rC
 apply Finset.card_bij (fun u _=>x-u)
 · intro u hu
   rcases Finset.mem_inter.mp hu with ⟨Hr,HU⟩
   rcases Finset.mem_image.mp (Finset.mem_inter.mp Hr).1 with ⟨t,ht,rfl⟩
   simpa using (Finset.mem_filter.mpr ⟨ht,HU⟩:
     t∈d.2.2.2.filter (fun s=>x-s∈B))
 · intro u hu v hv Hv
   exact sub_right_inj.mp Hv
 · intro t ht
   rcases Finset.mem_filter.mp ht with ⟨Ht,Hx⟩
   refine ⟨x-t,Finset.mem_inter.mpr ⟨?_,Hx⟩,by simp⟩
   exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨t,Ht,rfl⟩,Hu Hx⟩
theorem SJ
  (d:Finset G × Finset G × Finset G × Finset G)
  (B:Finset G)(Hu:B⊆sU d):
  Disjoint (ss d) B:=by
 apply Finset.disjoint_of_subset_left Finset.sdiff_subset
 exact Finset.disjoint_of_subset_right Hu
  (pU Finset.univ d.2.2.1 (sF d))
theorem RU
  (d:Finset G × Finset G × Finset G × Finset G)
  (B:Finset G)(Hu:B⊆sU d)(x:G):
  rC (ss d∪B) d.2.2.2 x=
   sC d x+(rI d x∩B).card:=by
 rw [crI d x B Hu]
 unfold sC
 rw [RG.rp (ss d∪B),
  RG.rp (ss d),
  RG.rp B]
 unfold rC
 rw [Finset.filter_union,Finset.card_union_of_disjoint]
 exact Finset.disjoint_filter_filter (SJ d B Hu)
def Ns (Q:Finset G)(c L:ℕ):Finset (Finset G):=
 Q.powerset.filter (fun J=>1<=J.card/\c+J.card<=L)
theorem Ad {G:Type u}[DecidableEq G](Q:Finset G)
   (c L:ℕ)(w:ℕ->ℝ):
   (if c<=L then w 0 else 0)+(∑J∈Ns Q c L,w J.card)=
     if c<=L then∑j∈Finset.range (L-c+1),w j*(Q.card.choose j:ℝ) else 0:=by
 classical
 by_cases hc:c<=L
 · let F:=Q.powerset.filter fun J=>c+J.card<=L
   have Ht:(∅:Finset G)∈F:=by simp [F,hc]
   have Hr:Ns Q c L=F.erase ∅:=by
     ext J
     simp only [F,Ns,Finset.mem_filter,Finset.mem_erase,Finset.one_le_card,
       Finset.nonempty_iff_ne_empty]
     tauto
   simp only [if_pos hc,Hr]
   rw [show w 0+∑J∈F.erase ∅,w J.card=∑J∈F,w J.card by
     simpa using Finset.add_sum_erase F (fun J=>w J.card) Ht]
   have rK:∀ J∈F,J.card∈Finset.range (L-c+1):=fun J h=>
     Finset.mem_range.mpr (by have:=(Finset.mem_filter.mp h).2;omega)
   rw [←Finset.sum_fiberwise_of_maps_to rK]
   apply Finset.sum_congr rfl
   intro j hj
   have hbound:c+j<=L:=by have:=Finset.mem_range.mp hj;omega
   have fiber:F.filter (fun J=>J.card=j)=Q.powersetCard j:=by
     ext J
     simp only [F,Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_powerset]
     grind
   rw [fiber,Finset.sum_powersetCard]
   simp [nsmul_eq_mul,mul_comm]
 · have Ht:Ns Q c L=∅:=Finset.eq_empty_of_forall_notMem fun J h=>by
     have:=(Finset.mem_filter.mp h).2.2
     omega
   simp [hc,Ht]
def nL (d:Finset G × Finset G × Finset G × Finset G)(L:ℕ):
  Finset (G × Finset G):=
 ((Finset.univ:Finset G).product (sU d).powerset).filter (fun i=>
  i.2⊆rI d i.1/\1<=i.2.card/\sC d i.1+i.2.card<=L)
theorem mn(d:Finset G × Finset G × Finset G × Finset G)
  (L:ℕ)(i:G × Finset G):
  i∈nL d L↔i.2⊆sU d/\
   i.2⊆rI d i.1/\1<=i.2.card/\sC d i.1+i.2.card<=L:=by
 simp[nL]
theorem LS(d:Finset G × Finset G × Finset G × Finset G)
 (L:ℕ)(i:G × Finset G)(hi:i∈nL d L):
 i.2⊆sU d:=((mn d L i).mp hi).1
theorem lr(d:Finset G × Finset G × Finset G × Finset G)
  (L:ℕ)(i:G × Finset G)(hi:i∈nL d L):i.2.card<=L:=by
 have hc:=((mn d L i).mp hi).2.2.2
 omega
theorem cSE
   (d:Finset G × Finset G × Finset G × Finset G)(L:ℕ)
   (w:G × Finset G->ℝ)(B:Finset G):
   cS (nL d L) Prod.snd w B=
     ∑x:G,∑J∈Ns (rI d x∩B)
       (sC d x) L,w (x,J):=by
 classical
 unfold cS nL
 rw [Finset.sum_filter]
 refine (Finset.sum_product (Finset.univ:Finset G)
   (sU d).powerset _).trans ?_
 apply Finset.sum_congr rfl
 intro x hx
 let F:=(sU d).powerset.filter (fun J=>
   (J⊆rI d x/\1<=J.card/\sC d x+J.card<=L)/\J⊆B)
 have hF:F=Ns (rI d x∩B)
     (sC d x) L:=by
   ext J
   simp only [F,Ns,Finset.mem_filter,Finset.mem_powerset,
     Finset.subset_inter_iff]
   constructor
   · rintro ⟨JU,⟨Jr,hpo,hbound⟩,Hj⟩
     exact ⟨⟨Jr,Hj⟩,hpo,hbound⟩
   · rintro ⟨⟨Jr,Hj⟩,hpo,hbound⟩
     exact ⟨Jr.trans (Rf d x),⟨Jr,hpo,hbound⟩,Hj⟩
 rw [←hF]
 simp only [F,Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro J hJ
 by_cases Hr:J⊆rI d x/\1<=J.card/\sC d x+J.card<=L
 · by_cases Hj:J⊆B
   · simp only [Hr,true_and,if_true,if_pos Hj]
   · simp only [Hr,true_and,if_true,if_neg Hj]
 · simp only [Hr,false_and,if_false]
noncomputable def sw (a:ℕ->ℝ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)
  (i:G × Finset G):ℝ:=by
 classical
 let w:=PS.Sc a θ (sC d i.1) i.2.card
 exact if i.1∈Y∪bT d then 0
  else if i.1∈eT d then min w 0 else w
noncomputable def pW (a:ℕ->ℝ)(θ:ℝ)
 (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)
 (i:G × Finset G):ℝ:=max (sw a θ d Y i) 0
noncomputable def nW (a:ℕ->ℝ)(θ:ℝ)
 (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)
 (i:G × Finset G):ℝ:=max (-sw a θ d Y i) 0
theorem Pn(a:ℕ->ℝ)(θ:ℝ)
 (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)(i:G × Finset G):
 0<=pW a θ d Y i:=le_max_right _ _
theorem nn(a:ℕ->ℝ)(θ:ℝ)
 (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)(i:G × Finset G):
 0<=nW a θ d Y i:=le_max_right _ _
theorem sWs (a:ℕ->ℝ)(θ:ℝ)
   (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)(i:G × Finset G):
   pW a θ d Y i-nW a θ d Y i=sw a θ d Y i:=by
 unfold pW nW
 by_cases h:0<=sw a θ d Y i
 · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
 · have hn:sw a θ d Y i<=0:=le_of_lt (lt_of_not_ge h)
   rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]
   simp
noncomputable def cA (a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)(x:G):ℝ:=by
 classical
 let c:=sC d x
 exact if x∈Y∪bT d then -bound
  else if c<=L then
   if x∈eT d then min (PS.Sc a θ c 0) 0
   else PS.Sc a θ c 0
  else 0
noncomputable def CS(a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G):ℝ:=
 ∑x:G,cA a L θ bound d Y x
noncomputable def pP (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):ℝ:=
 cS (nL d L) Prod.snd (pW a θ d Y) B
noncomputable def Np (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):ℝ:=
 cS (nL d L) Prod.snd (nW a θ d Y) B
noncomputable def mP(a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):ℝ:=
 CS a L θ bound d Y+pP a L θ d Y B-Np a L θ d Y B
noncomputable def Fu (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(B:Finset G):ℝ:=
 PS.fS a L θ (ss d∪B) d.2.2.2
theorem AF (a:ℕ->ℝ)(k L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(A E:Finset G)
  (hA:SR k d A)(he0:d.2.1⊆d.2.2.1)
  (hE:E⊆A \ d.2.2.1):
  PS.fS a L θ ((A \ d.2.1) \ E) d.2.2.2=
   Fu a L θ d ((A \ d.2.2.1) \ E):=by
 exact congrArg (fun C:Finset G=>PS.fS a L θ C d.2.2.2)
  (sCS k d A E hA he0 hE)
theorem my (a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):
  mP a L θ bound d Y B=CS a L θ bound d Y+
   cS (nL d L) Prod.snd (sw a θ d Y) B:=by
 classical
 have hsum:pP a L θ d Y B-Np a L θ d Y B=
   cS (nL d L) Prod.snd (sw a θ d Y) B:=by
  unfold pP Np cS
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases HB:i.2⊆B
  · simp only [if_pos HB,sWs]
  · simp only [if_neg HB,sub_self]
 unfold mP
 linarith
theorem MY (a:ℕ->ℝ) (k L:ℕ) (θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G)
  (Hr:(sP k d).Nonempty):
  uM (sP k d) (mP a L θ bound d Y)=
   CS a L θ bound d Y+
    uM (sP k d) (pP a L θ d Y) -
     uM (sP k d) (Np a L θ d Y):=by
 have Hn:uM (sP k d) (mP a L θ bound d Y)=
   uM (sP k d) (fun _=>CS a L θ bound d Y)+
    uM (sP k d) (pP a L θ d Y) -
     uM (sP k d) (Np a L θ d Y):=by
  simp only [mP,uM,Finset.sum_sub_distrib,
   Finset.sum_add_distrib,add_div,sub_div]
 rw [Hn,uC (sP k d) Hr]
theorem Nn(a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):
  0<=Np a L θ d Y B:=by
 unfold Np cS
 apply Finset.sum_nonneg
 intro i hi
 split_ifs
 · exact nn _ _ _ _ _
 · exact le_rfl
theorem MK (a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):
  mP a L θ bound d Y B=
   ∑x:G,(cA a L θ bound d Y x+
    ∑J∈Ns (rI d x∩B)
     (sC d x) L,sw a θ d Y (x,J)):=by
 rw [my,cSE]
 exact (Finset.sum_add_distrib).symm
theorem sK (a:ℕ->ℝ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)
  (x:G)(J:Finset G)(hx:x∉Y∪bT d):
  sw a θ d Y (x,J)<=
   PS.Sc a θ (sC d x) J.card:=by
 classical
 unfold sw
 simp only [hx,if_false]
 split_ifs
 · exact min_le_left _ _
 · exact le_rfl
theorem SH (a:ℕ->ℝ)(L:ℕ)
  (θ bound:ℝ)(d:Finset G × Finset G × Finset G × Finset G)
  (Y:Finset G)(x:G)(hx:x∉Y∪bT d):
  cA a L θ bound d Y x<=
   if sC d x<=L then
    PS.Sc a θ (sC d x) 0 else 0:=by
 classical
 unfold cA
 simp only [hx,if_false]
 split_ifs
 · exact min_le_left _ _
 · exact le_rfl
 · exact le_rfl
theorem mY (a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
   (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G)
   (Hu:B⊆sU d)
   (hbound:PS.iB a L θ<=bound)
   (Hr:∀ c n:ℕ,PS.sI a L θ c n<=
     PS.Cn a L θ (c+n)):
   mP a L θ bound d Y B<=Fu a L θ d B:=by
 classical
 rw [MK]
 unfold Fu PS.fS
 apply Finset.sum_le_sum
 intro x hx
 by_cases Hk:x∈Y∪bT d
 · have Hw:=(abs_le.mp (PS.aL a L θ
       (rC (ss d∪B) d.2.2.2 x))).1
   simpa [cA,sw,Hk] using
     (neg_le_neg hbound).trans Hw
 · calc
     cA a L θ bound d Y x+
         (∑J∈Ns (rI d x∩B)
           (sC d x) L,sw a θ d Y (x,J))
         <=(if sC d x<=L then
             PS.Sc a θ (sC d x) 0 else 0)+
           (∑J∈Ns (rI d x∩B)
             (sC d x) L,
             PS.Sc a θ (sC d x) J.card):=by
       apply add_le_add
       · exact SH a L θ bound d Y x Hk
       · exact Finset.sum_le_sum (fun J _=>
           sK a θ d Y x J Hk)
     _=PS.sI a L θ (sC d x)
         (rI d x∩B).card:=by
       exact Ad (rI d x∩B)
         (sC d x) L (PS.Sc a θ (sC d x))
     _<=PS.Cn a L θ
         (sC d x+(rI d x∩B).card):=Hr _ _
     _=_:=by rw [RU d B Hu x]
def pL (d:Finset G × Finset G × Finset G × Finset G)(L c j:ℕ):
  Finset (G × Finset G):=
 (nL d L).filter (fun i=>sC d i.1=c/\i.2.card=j)
def pB (L:ℕ):Finset (ℕ × ℕ):=
 ((Finset.range (L+1)).product (Finset.range (L+1))).filter
  (fun b=>1<=b.2/\b.1+b.2<=L)
theorem mb (L:ℕ)(b:ℕ × ℕ):
  b∈pB L↔b.1∈Finset.range (L+1)/\
   b.2∈Finset.range (L+1)/\1<=b.2/\b.1+b.2<=L:=by
 simp [pB,and_assoc]
theorem pl (L:ℕ):(pB L).card<=(L+1)^2:=by
 calc
  _<=((Finset.range (L+1)).product (Finset.range (L+1))).card:=
   Finset.card_filter_le _ _
  _=_:=by simp [pow_two]
noncomputable def Pb (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)
  (b:ℕ × ℕ)(B:Finset G):ℝ:=
 cS (pL d L b.1 b.2) Prod.snd (pW a θ d Y) B
theorem pV (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):
  pP a L θ d Y B=
   ∑b∈pB L,Pb a L θ d Y b B:=by
 classical
 let f:G × Finset G->ℕ × ℕ:=fun i=>(sC d i.1,i.2.card)
 have hma:∀ i∈nL d L,f i∈pB L:=by
  intro i hi
  obtain ⟨hU,Hr,hpo,hbound⟩:=(mn d L i).mp hi
  apply (mb L (f i)).mpr
  dsimp [f]
  exact ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega),hpo,hbound⟩
 have hf (b:ℕ × ℕ):
   (nL d L).filter (fun i=>f i=b)=
    pL d L b.1 b.2:=by
  ext i
  simp [f,pL,Prod.ext_iff]
 unfold pP Pb cS
 rw [←Finset.sum_fiberwise_of_maps_to hma]
 apply Finset.sum_congr rfl
 intro b hb
 rw [hf]
theorem pq (a:ℕ->ℝ) (k L:ℕ) (θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G):
  uM (sP k d) (pP a L θ d Y)=
   ∑ b∈pB L,
    uM (sP k d) (Pb a L θ d Y b):=by
 change uM (sP k d) (fun B=>pP a L θ d Y B)=_
 simp_rw [pV]
 exact Us _ _ _
noncomputable def Ps (k L b:ℕ)(oB t:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G):ℝ:=
 ((pB L).card:ℝ)*
  (((k-d.2.2.1.card).choose b:ℝ)*
   (((sU d).card+1:ℕ):ℝ)*
   Real.exp (-(t^2)/(2*oB)))
def oG (a:ℕ->ℝ) (k L:ℕ) (θ mB oB:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G):Prop:=
 uM (sP k d) (pP a L θ d Y)<=mB/\
 uM (sP k d) (Np a L θ d Y)<=mB/\
 ∀ c∈Finset.range (L+1),∀ j∈Finset.range (L+1),1<=j->c+j<=L->
  WC.wO (pL d L c j) Prod.snd
   (pW a θ d Y)
   (((k - d.2.2.1.card:ℕ):ℝ)/((sU d).card:ℝ))
   <=oB
theorem py (a:ℕ->ℝ) (k L b:ℕ)
  (θ mB oB t eeP:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G)
  (HN:0<k - d.2.2.1.card) (hb:b<=k - d.2.2.1.card)
  (hn:k - d.2.2.1.card<=(sU d).card)
  (hD:0<oB) (ht:0<t)
  (Hr:oG a k L θ mB oB d Y)
  (Hn:((L:ℝ)*(b:ℝ)/((k - d.2.2.1.card:ℕ):ℝ))*mB+
   ((pB L).card:ℝ)*t<=eeP):
  uP (sP k d) (fun B=>∃ E⊆B,E.card<=b/\
   pP a L θ d Y (B \ E)<
    uM (sP k d) (pP a L θ d Y) - eeP)<=
   Ps k L b oB t d:=by
 classical
 let q:ℝ:=(L:ℝ)*(b:ℝ)/((k - d.2.2.1.card:ℕ):ℝ)
 let μ:(ℕ × ℕ)->ℝ:=fun i=>
  uM (sP k d) (Pb a L θ d Y i)
 let target:(ℕ × ℕ)->ℝ:=fun i=>μ i - (q*μ i+t)
 let ε:ℝ:=((k - d.2.2.1.card).choose b:ℝ)*
  (((sU d).card+1:ℕ):ℝ)*Real.exp (-(t^2)/(2*oB))
 have hq:0<=q:=by dsimp [q];positivity
 have Hu:(∑ i∈pB L,μ i)=
   uM (sP k d) (pP a L θ d Y):=
  (pq a k L θ d Y).symm
 have HT:(∑ i∈pB L,target i)=
   uM (sP k d) (pP a L θ d Y) -
    (q*uM (sP k d) (pP a L θ d Y)+
     ((pB L).card:ℝ)*t):=by
  simp only [target,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Hu]
 have Ht:q*uM (sP k d) (pP a L θ d Y)+
   ((pB L).card:ℝ)*t<=eeP:=
  (add_le_add (mul_le_mul_of_nonneg_left Hr.1 hq) le_rfl).trans Hn
 have Hk:∀ i∈pB L,
   uP (sP k d) (fun B=>∃ E⊆B,E.card<=b/\
    Pb a L θ d Y i (B \ E)<target i)<=ε:=by
  intro i hi
  obtain ⟨hc,hj,HJ,Hj⟩:=(mb L i).mp hi
  exact WC.Ew (sU d)
   (k - d.2.2.1.card) b HN hb hn
   (pL d L i.1 i.2) Prod.snd (pW a θ d Y)
   (fun z hz=>LS d L z (Finset.mem_filter.mp hz).1)
   (fun z _=>Pn a θ d Y z) L
   (fun z hz=>lr d L z (Finset.mem_filter.mp hz).1)
   oB t hD ht (Hr.2.2 i.1 hc i.2 hj HJ Hj)
 calc
  _<=uP (sP k d) (fun B=>∃ E⊆B,E.card<=b/\
    (∑ i∈pB L,Pb a L θ d Y i (B \ E))<
     ∑ i∈pB L,target i):=by
   apply um
   intro B hB HB
   obtain ⟨E,hEB,HR,HB⟩:=HB
   refine ⟨E,hEB,HR,?_⟩
   rw [← pV,HT]
   exact HB.trans_le (sub_le_sub_left Ht _)
  _<=∑ i∈pB L,uP (sP k d)
    (fun B=>∃ E⊆B,E.card<=b/\
     Pb a L θ d Y i (B \ E)<target i):=
   WC.srf _ _ _ _ _
  _<=∑ _i∈pB L,ε:=Finset.sum_le_sum Hk
  _=_:=by simp [Ps,ε]
theorem sY (a:ℕ->ℝ) (k L b r:ℕ)
   (θ bound mB oB t eeP Eg:ℝ)
   (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G)
   (hNP:0<k - d.2.2.1.card) (hb:b<=k - d.2.2.1.card)
   (hn:k - d.2.2.1.card<=(sU d).card)
   (HB:L*r<=b) (hD:0<oB) (ht:0<t) (Hn:0<Eg)
   (Hr:oG a k L θ mB oB d Y)
   (HR:((L:ℝ)*(b:ℝ)/((k - d.2.2.1.card:ℕ):ℝ))*mB+
     ((pB L).card:ℝ)*t<=eeP):
   uP (sP k d) (fun B=>¬ ∃ E⊆B,E.card<=b/\
     uM (sP k d) (mP a L θ bound d Y) -
       (eeP+Eg)<=mP a L θ bound d Y (B \ E))<=
     Ps k L b oB t d+
       Real.exp (-(r:ℝ)*Eg/(mB+Eg)):=by
 classical
 let pos:=pP a L θ d Y
 let neg:=Np a L θ d Y
 let pRI:=sP k d
 let μ:=uM pRI neg
 have Hu:0<=μ:=Un _ _ (fun B _=>Nn a L θ d Y B)
 have hpo:=py a k L b θ mB oB t
   eeP d Y hNP hb hn hD ht Hr HR
 have hNE:=DS.wb (sU d) _ hn
   (nL d L) Prod.snd (nW a θ d Y)
   (LS d L) (fun i _=>nn a θ d Y i)
   L (lr d L) r (μ+Eg) (add_pos_of_nonneg_of_pos Hu Hn)
 let positive:=fun B=>∃ E⊆B,E.card<=b/\pos (B \ E)<uM pRI pos - eeP
 let negative:=fun B=>∀ E⊆B,E.card<=L*r->μ+Eg<neg (B \ E)
 refine (le_trans (um _ _ (fun B=>positive B\/negative B) ?_)
   (uL _ _ _)).trans (add_le_add hpo (hNE.trans ?_))
 · intro B _ hfa
   apply or_iff_not_imp_left.mpr
   intro Hk E hE hc
   have hc':=hc.trans HB
   have hp:uM pRI pos - eeP<=pos (B \ E):=
     le_of_not_gt fun h=>Hk ⟨E,hE,hc',h⟩
   by_contra! HN
   apply hfa ⟨E,hE,hc',?_⟩
   rw [MY _ _ _ _ _ _ _ (en.mpr hn)]
   change _<=_+pos (B \ E) - neg (B \ E)
   change neg (B \ E)<=μ+Eg at HN
   change _+uM pRI pos - μ - _<=_
   linarith
 · exact WC.DL μ mB Eg r Hu Hr.2.1 Hn
def pA(k:ℕ)(d:Finset G × Finset G × Finset G × Finset G):Prop:=
 d.2.1⊆d.2.2.1/\ss d⊆sF d/\
  d.2.2.1.card<=k/\k-d.2.2.1.card<=(sU d).card
def pn (a:ℕ->ℝ) (k L:ℕ) (θ bound mmF mB oB:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G):Prop:=
 pPT (sP k) (mP a L θ bound)
  (fun d Y=>pA k d/\oG a k L θ mB oB d Y)
  mmF d Y
end SM
end GS
end
section
namespace GS
namespace Ct
open scoped BigOperators Pointwise
open DP cm SM
universe u
noncomputable def uB (p k L b:ℕ)(oB t:ℝ):ℝ:=
 (((L+1)^2:ℕ):ℝ)*
  ((k.choose b:ℝ)*((p+1:ℕ):ℝ)*Real.exp (-(t^2)/(2*oB)))
theorem UN(p k L b:ℕ)(oB t:ℝ):
  0<=uB p k L b oB t:=by
 unfold uB
 positivity
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
theorem PV (k L b:ℕ) (oB t:ℝ)
   (d:Finset G × Finset G × Finset G × Finset G):
   Ps k L b oB t d<=
     uB (Fintype.card G) k L b oB t:=by
 unfold Ps uB
 refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
 · exact_mod_cast pl L
 · apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
   refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
   · exact_mod_cast Nat.choose_le_choose b (Nat.sub_le k d.2.2.1.card)
   · exact_mod_cast Nat.succ_le_succ (Finset.card_le_univ (sU d))
theorem Om
   (a : ℕ -> ℝ) (k L al b r : ℕ)
   (θ bound mmF mB oB t eeP Eg upper : ℝ)
   (Dt : Finset (Finset G × Finset G × Finset G × Finset G))
   (good bd : Finset G -> Prop)
   (hbound : PS.iB a L θ <= bound)
   (hSC : ∀ c n : ℕ, PS.sI a L θ c n <=
     PS.Cn a L θ (c + n))
   (HB : L * r <= b) (hD : 0 < oB) (ht : 0 < t) (HR : 0 < Eg)
   (hga : upper < mmF - (eeP + Eg))
   (Ht : ∀ d ∈ Dt,
     El (bn Finset.univ al)
       (pn a k L θ bound mmF mB oB) d ->
     0 < k - d.2.2.1.card /\ b <= k - d.2.2.1.card /\
       ((L : ℝ) * (b : ℝ) / ((k - d.2.2.1.card : ℕ) : ℝ)) * mB +
         ((pB L).card : ℝ) * t <= eeP)
   (Hx : ∀ A ∈ eS Finset.univ k, good A -> bd A ->
     ∃ d ∈ Dt, ∃ X : Finset G,
       SR k d A /\ X.card <= al /\
         pn a k L θ bound mmF mB oB d X /\
         ∀ E ⊆ A \ d.2.2.1, E.card <= b ->
           PS.fS a L θ ((A \ d.2.1) \ E) d.2.2.2 <= upper) :
   uP (eS Finset.univ k) bd <=
     uP (eS Finset.univ k) (fun A => ¬ good A) +
       (Dt.card : ℝ) *
         (uB (Fintype.card G) k L b oB t +
           Real.exp (-(r : ℝ) * Eg / (mB + Eg))) := by
 classical
 let mAS := bn (Finset.univ : Finset G) al
 let pas := pn (G := G) a k L θ bound mmF mB oB
 let mask := canonical mAS pas
 let W := fun d => mP a L θ bound d (mask d)
 let fai := fun d (B : Finset G) => ¬ ∃ E ⊆ B, E.card <= b /\
   uM (sP k d) (W d) - (eeP + Eg) <= W d (B \ E)
 let jN := fun d A => El mAS pas d /\ SR k d A /\ fai d (A \ d.2.2.1)
 apply DU.Pg _ Dt good bd jN
 · intro A hA hg hb
   obtain ⟨d, hd, X, hc, hX, Hpa, hu⟩ := Hx A hA hg hb
   have he : El mAS pas d := ⟨X, (MB _ _ _).mpr
     ⟨Finset.subset_univ _, hX⟩, Hpa⟩
   refine ⟨d, hd, he, hc, ?_⟩
   rintro ⟨E, hE, hsi, hlo⟩
   have Hn := (CA _ _ _ he).2
   have hfr := (Ms.mp (Re k d A hc)).1
   have HN := mY a L θ bound d (mask d) ((A \ d.2.2.1) \ E)
     (Finset.sdiff_subset.trans hfr) hbound hSC
   have Hr := hu E hE hsi
   rw [AF a k L θ d A E hc Hpa.2.1.1 hE] at Hr
   exact hga.not_ge ((sub_le_sub_right Hn.1 _).trans (hlo.trans (HN.trans Hr)))
 · intro d hd
   by_cases he : El mAS pas d
   · have hp := (CA _ _ _ he).2
     obtain ⟨hNP, hb, hm⟩ := Ht d hd he
     have hj := sJ k d hp.2.1.2.2.1 (fai d)
     have HT := SM.sY a k L b r
       θ bound mB oB t eeP Eg d (mask d) hNP hb hp.2.1.2.2.2
       HB hD ht HR hp.2.2 hm
     exact (um _ _ _ (fun A _ h => h.2 : ∀ A ∈ eS Finset.univ k, jN d A -> _)).trans
       (hj.trans (HT.trans (add_le_add (PV k L b oB t d) le_rfl)))
   · have hzero := uc (eS Finset.univ k) (jN d) (fun _ => False)
       fun _ _ => iff_false_intro fun h => he h.1
     rw [hzero, uF]
     exact add_nonneg (UN ..) (Real.exp_nonneg _)
end Ct
end GS
end
section
namespace GS
namespace So
open scoped BigOperators Pointwise
open Filter Topology
open DP DC
open cm SM Ct CM
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def Cg (A:Finset G)(J H:ℕ):Prop:=
 NB A J/\UC A 6 (30*H) H
theorem aA (k:ℕ)(A EE0 S D:Finset G)
   (hA:A.card=k)(he0:EE0⊆A):
   pA k (D,EE0,pI A EE0 S D,S):=by
 let d:=(D,EE0,pI A EE0 S D,S)
 have Hn:SR k d A:=
   IN k A EE0 S D hA he0
 have Hr:(sP k d).Nonempty:=
   ⟨A \ d.2.2.1,Re k d A Hn⟩
 refine ⟨Finset.subset_union_left,?_,?_,en.mp Hr⟩
 · rw [Si]
   exact Finset.inter_subset_right
 · calc
     (pI A EE0 S D).card<=A.card:=
       Finset.card_le_card (PS.pIs he0)
     _=k:=hA
theorem aT (A EE0 S D:Finset G) (H s:ℕ)
  (hD:D.card<=H) (he0:EE0.card<=30*H)
  (hca:∀ x:G,rC (A \ EE0) D x<=5)
  (hS:S.card<=s):
  (D,EE0,pI A EE0 S D,S)∈
   pF Finset.univ H s:=by
 exact mpD Finset.univ D EE0
  (pI A EE0 S D) S H s
  (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _)
  hD he0 (PS.Ci A EE0 S D 5 (fun x _=>hca x)) hS
end So
end GS
end
section
namespace GS
namespace So
open scoped BigOperators Pointwise
open Filter Topology
open DP DC
open cm SM Ct CM
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
theorem nI(A:Finset G)(c:ℕ)(M:ℝ)(e:ℕ)(γ:ℝ):
  ¬ Integration.SO A c M e γ↔
   ∃ T:Finset G,T.card<=c/\∃ X:Finset G,X.card<=e/\
    (∀ x:G,x∉X->(rC A T x:ℝ)<=M)/\
    ((Hs A T).card:ℝ)<γ*(Fintype.card G:ℝ):=by
 classical
 simp only[Integration.SO,not_forall,not_le,exists_prop]
end So
end GS
end
end No
end

