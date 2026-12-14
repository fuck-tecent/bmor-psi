import Mathlib
import Conjectures.Erdos.P104.Part006

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
namespace RC.FR
namespace Arrays
section
section
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)]{π:Perms Ω}
abbrev Mask(Ω:ℕ->Type*):=∀n,Ω n->Prop
abbrev Objective(Ω:ℕ->Type*):=∀n,(Ω n->Prop)->ℝ
def light(A:Mask Ω):Vals Ω:=fun n x=>gate (A n x)
def eval(J:Objective Ω)(A:Mask Ω):ℕ->ℝ:=fun n=>J n (A n)
def Stable(π:Perms Ω)(A:Mask Ω):Prop:=Inv π (light A)
structure Optimal(π:Perms Ω)(J:Objective Ω)(A:Mask Ω):Prop where
 stable:Stable π A
 maximal:∀B,Stable π B->lim (eval J B)<=lim (eval J A)
def upper(J:Objective Ω)(K:ℝ):Prop:=∀n A,|J n A|<=K
omit [∀n,FinT (Ω n)] in
lemma lightBdd(A:Mask Ω):Bdd (light A) 1:=fun _ _=>(absOfNN (gateNn _)).le.trans (gateLe _)
omit [∀n,FinT (Ω n)] in
lemma upper.converges{J:Objective Ω}{K:ℝ}(h:upper J K)(A:Mask Ω):LimF (eval J A) U (𝓝 (lim (eval J A))):=limBdd (.of_forall fun n=>h n (A n))
lemma Stable.all(π:Perms Ω):Stable π (fun _ _=>True):=Near.refl (light (fun _ _=>True))
lemma optimalEx(π:Perms Ω) {J:Objective Ω} {K:ℝ} (h:upper J K):
  ∃A:Mask Ω,Optimal π J A:=by
 let S:=(fun A=>lim (eval J A)) '' {A | Stable π A}
 have hs:S.Nonempty:=⟨_,_,Stable.all π,rfl⟩
 have hb:BddAbove S:=by
  refine⟨K,?_⟩
  rintro _ ⟨A,_,rfl⟩
  exact le_of_tendsto (h.converges A) (.of_forall fun n =>
   (le_abs_self (eval J A n)).trans (h n (A n)))
 let β:=sSup S
 let t:=fun j:ℕ=>(1:ℝ)/(j+1)
 have ht (j):0<t j:=by unfold t;positivity
 have hx (j:ℕ):∃A,Stable π A∧β-t j<lim (eval J A):=by
  have⟨_,⟨A,hA,rfl⟩,hA'⟩:=exists_lt_of_lt_csSup hs (sub_lt_self β (ht j))
  exact⟨A,hA,hA'⟩
 choose A hA hA' using hx
 let p:=fun j n=>diff (act π (light (A j))) (light (A j)) n<=t j ∧
  β-t j<eval J (A j) n
 have hp (j):∀ᶠ n in U,p j n:=
  (Near.eventually (hA j) (ht j)).and ((limOrder.mp (h.converges (A j))).1 _ (hA' j))
 have⟨ν,hν,hv⟩:=slow p hp
 let B:Mask Ω:=fun n=>A (ν n) n
 have htend:LimF (fun n=>t (ν n)) U (𝓝 0):=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp hν
 refine⟨B,⟨?_,?_⟩⟩
 ·apply squeeze_zero' (.of_forall (diffNn _ _)) _ htend
  exact hv.mono fun n hn=>(hn (ν n) le_rfl).1
 ·intro C hC
  apply(show lim (eval J C)<=β from le_csSup hb ⟨C,hC,rfl⟩).trans
  have hl:=htend.const_sub β
  rw[sub_zero] at hl
  exact le_of_tendsto_of_tendsto hl (h.converges B)
   (hv.mono fun n hn=>(hn (ν n) le_rfl).2.le)
section
variable{α:Type*}[FinT α][Nonempty α]
lemma sparseBand(f:α->ℝ){m:ℕ}(hm:0 < m){d:ℝ}(hd:0 < d):
  ∃i ∈ range m,freq (fun x => i*d <= f x ∧ f x<(i+1)*d)<=1/(m:ℝ):=by
 let p:=fun (i:ℕ)(x:α) => i*d <= f x ∧ f x<(i+1)*d
 have he (x:α):∑ i ∈ range m,gate (p i x)<=1:=by
  by_cases h:∃i ∈ range m,p i x
  ·obtain⟨i,hi,hix⟩:=h
   rw[sum_eq_single_of_mem i hi _]
   ·exact gateLe _
   ·intro j _ hji
    apply gateOfNot
    intro hjx
    rcases lt_or_gt_of_ne hji with hj | hj
    ·have hh:=mulLeR
      (by exact_mod_cast hj:(j:ℝ)+1 <= i) hd.le
     exact(hjx.2.trans_le (hh.trans hix.1)).false
    ·have hh:=mulLeR
      (by exact_mod_cast hj:(i:ℝ)+1 <= j) hd.le
     exact(hix.2.trans_le (hh.trans hjx.1)).false
  ·rw[sum_eq_zero (fun i hi => gateOfNot (fun hx => h ⟨i,hi,hx⟩))]
   exact zero_le_one
 have hb:∑ i ∈ range m,freq (p i)<=1:=by
  unfold freq
  rw[←expect_sum_comm]
  exact expect_le univ_nonempty fun x _ => he x
 apply exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne')
 apply hb.trans
 rw[sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self (by positivity:(m:ℝ)≠0)]
omit [FinT α][Nonempty α] in
lemma gateDeltaLe(p q:Prop):|gate p-gate q|<=1:=by
 apply abs_le.mpr
 constructor <;> linarith[gateNn p,gateNn q,gateLe p,gateLe q]
omit [FinT α][Nonempty α] in
lemma gateJump(x y r d:ℝ)(hd:0<d):
  |gate (y<r+d/2)-gate (x<r+d/2)| <=
   gate (r<=x∧x<r+d)+(2/d)*|y-x|:=by
 by_cases h:r<=x∧x<r+d
 ·rw[gateOf h]
  exact(gateDeltaLe _ _).trans (leAddNNR (by positivity))
 rw[gateOfNot h,zero_add]
 by_cases he:y<r+d/2↔x<r+d/2
 ·rw[propext he,sub_self,abs_zero]
  positivity
 apply(gateDeltaLe _ _).trans
 rw[div_mul_eq_mul_div,le_div_iff₀ hd]
 have hb:=abs_le.mp (le_refl |y-x|)
 rcases le_or_gt r x with hx | hx
 ·have hx':=le_of_not_gt (fun h'=>h ⟨hx,h'⟩)
  have hy:y<r+d/2:=by
   by_contra hn
   exact he (iff_of_false hn (by linarith))
  linarith
 ·have hy:=le_of_not_gt (fun hn=>he (iff_of_true hn (by linarith)))
  linarith
lemma finThresh(π:Equiv.Perm α)(f:α->ℝ){m:ℕ}(hm:0 < m)
  {b:ℝ}(hb:0 < b):
  ∃r:ℝ,0 < r ∧ r < b ∧
   (𝔼 x,|gate (f (π x) < r) - gate (f x < r)|) <=
    1/(m:ℝ)+(2/(b/m)) * 𝔼 x,|f (π x) - f x|:=by
 let d:=b / m
 have hd:0 < d:=by unfold d;positivity
 obtain⟨i,hi,h⟩:=sparseBand f hm hd
 refine⟨i*d + d/2,by positivity,?_,?_⟩
 ·have hi':=mulLeR
   (by exact_mod_cast mem_range.mp hi:(i:ℝ)+1 <= m) hd.le
  have he:(m:ℝ)*d = b:=by unfold d;field_simp
  linarith
 ·apply le_trans _ (add_le_add h (le_refl _))
  rw[freq,mul_expect,←expect_add_distrib]
  apply expect_le_expect
  intro x _
  rw[add_mul,one_mul]
  exact gateJump _ _ _ d hd
end
lemma Inv.thresh[∀n,Nonempty (Ω n)] {f:Vals Ω} (h:Inv π f)
  {b:ℝ} (hb:0<b):
  ∃r:ℕ->ℝ,(∀n,0<r n∧r n<b)∧Stable π (fun n x=>f n x<r n):=by
 let c:=fun j:ℕ=>2/(b/((j:ℝ)+1))
 let t:=fun j:ℕ=>1/((j:ℝ)+1)
 have ht (j):0<t j:=by unfold t;positivity
 have hc (j):LimF (fun n=>c j*diff (act π f) f n) U (𝓝 0):=Near.sclZero h
 obtain⟨ν,hν,hv⟩:=slow (fun j n=>c j*diff (act π f) f n<t j)
  (fun j=>(limOrder.mp (hc j)).2 _ (ht j))
 choose r hr hr' hd using fun n =>
  finThresh (π n) (f n) (Nat.succ_pos (ν n)) hb
 refine⟨r,fun n=>⟨hr n,hr' n⟩,?_⟩
 have htend:LimF (fun n=>t (ν n)) U (𝓝 0):=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp hν
 have h2:=htend.add htend
 rw[zero_add] at h2
 apply squeeze_zero' (.of_forall (diffNn _ _)) _ h2
 filter_upwards[hv] with n hn
 have he:=hd n
 rw[Nat.cast_succ] at he
 exact he.trans (add_le_add le_rfl (hn (ν n) le_rfl).le)
def meet(A B:Mask Ω):Mask Ω:=fun n x=>A n x∧B n x
def omitMask(A:Mask Ω):Mask Ω:=fun n x=>¬A n x
lemma gateNot(p:Prop):gate (¬p)=1-gate p:=by
 by_cases h:p
 ·rw[gateOf h,gateOfNot (not_not.mpr h),sub_self]
 ·rw[gateOfNot h,gateOf h,sub_zero]
lemma gateAndGap(p q p' q':Prop):
  |gate (p∧q)-gate (p'∧q')|<=|gate p-gate p'|+|gate q-gate q'|:=by
 have h₁ (u v w:Prop):|gate (u∧w)-gate (v∧w)|<=|gate u-gate v|:=by
  by_cases hw:w
  ·simp only[hw,and_true,le_refl]
  ·simp only[hw,and_false,sub_self,abs_zero,absNN]
 apply(abs_sub_le _ (gate (p'∧q)) _).trans
 apply add_le_add (h₁ p p' q)
 rw[show p'∧q↔q∧p' from and_comm,show p'∧q'↔q'∧p' from and_comm]
 exact h₁ _ _ _
lemma Stable.compl{A:Mask Ω} (h:Stable π A):Stable π (omitMask A):=by
 have he:diff (act π (light (omitMask A))) (light (omitMask A)) =
   diff (act π (light A)) (light A):=by
  funext n
  apply expect_congr rfl
  intro x _
  simp[act,light,omitMask,gateNot,sub_sub_sub_cancel_left,absSubC]
 rwa[Stable,Inv,Near,he]
lemma Stable.inter{A B:Mask Ω}(ha:Stable π A)(hb:Stable π B):
  Stable π (meet A B):=by
 have hh:=Filter.Tendsto.add ha hb
 rw[add_zero] at hh
 apply squeeze_zero (diffNn _ _) _ hh
 intro n
 unfold diff
 rw[←expect_add_distrib]
 exact expect_le_expect fun _ _=>gateAndGap _ _ _ _
lemma Inv.const(π:Perms Ω)(r:ℝ):Inv π (fun _ _=>r):=Near.refl (fun _ _=>r)
section
variable{f:Vals Ω}(h:Inv π f)
include f h
lemma Inv.lipschitz{c:ℝ}(φ:ℝ->ℝ)
  (hφ:∀x y,|φ x-φ y|<=c*|x-y|):
  Inv π (fun n x=>φ (f n x)):=by
 apply squeeze_zero (diffNn _ _) _ (Near.sclZero (r:=c) h)
 intro n
 unfold diff
 rw[mul_expect]
 exact expect_le_expect fun _ _=>hφ _ _
lemma Inv.abs:Inv π (fun n x=>|f n x|):=h.lipschitz (c:=1) _ fun x y=>by rw[one_mul];exact abs_abs_sub_abs_le_abs_sub _ _
lemma Inv.scale (r:ℝ):
  Inv π (fun n x=>r*f n x):=
 h.lipschitz (c:=|r|) (fun x=>r*x) fun x y=>by rw[←mul_sub,abs_mul]
end
lemma Inv.add{f g:Vals Ω}(h:Inv π f)(h':Inv π g):
  Inv π (fun n x=>f n x+g n x):=by
 have hh:=Filter.Tendsto.add h h'
 rw[add_zero] at hh
 apply squeeze_zero (diffNn _ _) _ hh
 intro n
 unfold diff
 rw[←expect_add_distrib]
 apply expect_le_expect
 intro x _
 unfold act
 rw[add_sub_add_comm]
 exact abs_add_le _ _
lemma Inv.sub{f g:Vals Ω}(h:Inv π f)(h':Inv π g):Inv π (fun n x=>f n x-g n x):=by simpa[neg_one_mul,sub_eq_add_neg] using h.add (h'.scale (-1))
end
section
abbrev Root(Ω:ℕ->Type*):=∀n,Ω n
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)]
def smp(r:Root Ω)(f:Vals Ω):ℕ->ℝ:=fun n=>f n (r n)
def here(r:Root Ω)(f:Vals Ω):ℝ:=lim (smp r f)
def move(π:Perms Ω)(r:Root Ω):Root Ω:=fun n=>π n (r n)
def Typ(P:Root Ω->Prop):Prop:=∀ε:ℝ,0<ε->∃A:Mask Ω,(∀ᶠ n in U,freq (A n)<=ε) ∧
  ∀r:Root Ω,(∀ᶠ n in U,¬A n (r n))->P r
def dyad(j:ℕ):ℝ:=(1/(2:ℝ))^j
lemma dyadPos(j:ℕ):0<dyad j:=by unfold dyad;positivity
lemma dyadZero:LimF dyad atTop (𝓝 0):=
 tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma dyadSum(S:Fset ℕ):∑ i∈S,dyad i<=2:=by
 apply(summable_geometric_two.sum_le_tsum S (fun i _=>(dyadPos i).le)).trans_eq
 exact tsum_geometric_two
lemma dyadAdd(j k:ℕ):dyad (j+k)=dyad j*dyad k:=pow_add _ _ _
variable{P Q:Root Ω->Prop}
lemma Typ.of_forall(h:∀r,P r):Typ P:=by
 intro ε hε
 refine⟨fun _ _=>False,.of_forall ?_,fun r _=>h r⟩
 intro n
 simp[freq,gate,Finset.expect,hε.le]
lemma Typ.mono(h:Typ P)(h':∀r,P r->Q r):Typ Q:=by
 intro ε hε
 obtain⟨A,hA,hp⟩:=h _ hε
 exact⟨A,hA,fun r hr=>h' _ (hp r hr)⟩
lemma Typ.and(hp:Typ P)(hq:Typ Q):Typ (fun r=>P r∧Q r):=by
 intro ε hε
 let⟨A,hA,hp'⟩:=hp _ (half_pos hε)
 let⟨B,hB,hq'⟩:=hq _ (half_pos hε)
 refine⟨fun n x=>A n x∨B n x,?_,?_⟩
 ·filter_upwards[hA,hB] with n hn hn'
  exact(freqOr _ _).trans ((add_le_add hn hn').trans (by linarith))
 ·intro r hr
  exact⟨hp' r (hr.mono fun _ hn hx=>hn (.inl hx)),
   hq' r (hr.mono fun _ hn hx=>hn (.inr hx))⟩
lemma Typ.move(h:Typ P)(π:Perms Ω):
  Typ (fun r=>P (Arrays.move π r)):=by
 intro ε hε
 obtain⟨A,hA,hp⟩:=h _ hε
 exact⟨fun n x=>A n (π n x),hA.mono fun n hn=>(freqPerm (π n) _).le.trans hn,
  fun r hr=>hp _ hr⟩
lemma unite(A:ℕ->Mask Ω)(c:ℕ->ℝ){ε:ℝ}
  (hc:∀j,∀ᶠ n in U,freq (A j n)<=c j)
  (hs:∀S:Fset ℕ,∑ j∈S,c j<=ε):
  ∃B:Mask Ω,(∀ᶠ n in U,freq (B n)<=ε) ∧
   ∀r:Root Ω,(∀ᶠ n in U,¬B n (r n))->∀j,∀ᶠ n in U,¬A j n (r n):=by
 obtain⟨ν,hν,hv⟩:=slow (fun j n=>freq (A j n)<=c j) hc
 refine⟨fun n x=>∃j∈range (ν n+1),A j n x,?_,?_⟩
 ·filter_upwards[hv] with n hn
  exact(freqUnion _ (fun j=>A j n)).trans
   ((sumLe (fun j hj=>hn j (Nat.le_of_lt_succ (mem_range.mp hj)))).trans (hs _))
 ·intro r hr j
  filter_upwards[hr,hν.eventually (evGe j)] with n hn hj
  exact fun hx=>hn ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),hx⟩
lemma Typ.nat{T:ℕ->Root Ω->Prop} (h:∀j,Typ (T j)):
  Typ (fun r=>∀j,T j r):=by
 intro ε hε
 choose A hA hT using fun j=>h j (ε/2*dyad j) (mul_pos (half_pos hε) (dyadPos j))
 have hs (S:Fset ℕ):∑ j∈S,ε/2*dyad j<=ε:=by
  rw[←mul_sum]
  exact(mulLeL (dyadSum S) (half_pos hε).le).trans (by linarith)
 obtain⟨B,hB,hu⟩:=unite A _ hA hs
 exact⟨B,hB,fun r hr j=>hT j r (hu r hr j)⟩
lemma Typ.all{ι:Type*}[Countable ι]{T:ι->Root Ω->Prop}
  (h:∀i,Typ (T i)):Typ (fun r=>∀i,T i r):=by
 rcases isEmpty_or_nonempty ι with hι | hι
 ·exact .of_forall fun _ i=>isEmptyElim i
 obtain⟨f,hf⟩:=exists_surjective_nat ι
 apply(Typ.nat (fun j=>h (f j))).mono
 intro r hr i
 obtain⟨j,rfl⟩:=hf i
 exact hr j
lemma Typ.exists[∀n,Nonempty (Ω n)](h:Typ P)(A:Mask Ω){δ:ℝ}
  (hδ:0<δ)(hA:∀ᶠ n in U,δ<=freq (A n)):
  ∃r:Root Ω,P r∧∀ᶠ n in U,A n (r n):=by
 obtain⟨B,hB,hp⟩:=h _ (half_pos hδ)
 let r:=fun n=>Classical.epsilon (fun x=>A n x∧¬B n x)
 have he:∀ᶠ n in U,A n (r n)∧¬B n (r n):=by
  filter_upwards[hA,hB] with n ha hb
  apply Classical.epsilon_spec (p:=fun x=>A n x∧¬B n x)
  by_contra! h'
  have h₁:=freqMono h'
  linarith
 exact⟨r,hp r (he.mono fun _ hn=>hn.2),he.mono fun _ hn=>hn.1⟩
lemma Typ.tail{A:ℕ->Mask Ω} {C:ℝ} (hC:0<=C)
  (h:∀j,∀ᶠ n in U,freq (A j n)<=C*dyad j):
  Typ (fun r=>∀ᶠ j in atTop,∀ᶠ n in U,¬A j n (r n)):=by
 intro ε hε
 have ht:=(dyadZero.const_mul C).mul_const 2
 rw[mul_zero,zero_mul] at ht
 let⟨m,hm⟩:=((limOrder.mp ht).2 _ hε).exists
 have hs (S:Fset ℕ):∑ j∈S,C*dyad (m+j)<=ε:=by
  simp[dyadAdd,←mul_assoc,←mul_sum]
  exact(mulLeL (dyadSum S) (mulNN hC (dyadPos m).le)).trans hm.le
 let⟨B,hB,h'⟩:=unite (fun j=>A (m+j)) _ (fun j=>h (m+j)) hs
 refine⟨B,hB,?_⟩
 intro r hr
 filter_upwards[evGe m] with j hj
 simpa[Nat.add_sub_of_le hj] using h' r hr (j-m)
lemma Typ.rare{A:Mask Ω}(h:LimF (fun n=>freq (A n)) U (𝓝 0)):
  Typ (fun r=>∀ᶠ n in U,¬A n (r n)):=by
 intro ε hε
 exact⟨A,((limOrder.mp h).2 _ hε).mono fun _ hn=>hn.le,fun _ hr=>hr⟩
omit [∀n,FinT (Ω n)] in
lemma Bdd.smpLim{f:Vals Ω}{M:ℝ}(hf:Bdd f M)(r:Root Ω):LimF (smp r f) U (𝓝 (here r f)):=limBdd (.of_forall fun n=>hf n (r n))
omit [∀n,FinT (Ω n)] in
lemma Bdd.hereLe{f:Vals Ω}{M:ℝ}(hf:Bdd f M)(r:Root Ω):|here r f|<=M:=le_of_tendsto (hf.smpLim r).abs (.of_forall fun n=>hf n _)
lemma Typ.finite{f:Vals Ω} {M:ℝ} (h:∀ᶠ n in U,mass f n <= M):
  Typ (fun r => LimF (smp r f) U (𝓝 (here r f))):=by
 intro ε hε
 obtain⟨J,hJ,hJ0⟩:=(((limOrder.mp (natLim.const_div_atTop _)).2 _ hε).and (evGt 0)).exists
 refine⟨fun n x=>(J:ℝ) < |f n x|,?_,?_⟩
 ·filter_upwards[h] with n hn
  have hpos:(0:ℝ) < J:=by exact_mod_cast hJ0
  exact(freqMarkov hpos (fun x => absNN (f n x)) (fun _ hx => hx.le)).trans
   ((divLeR hn hpos.le).trans hJ.le)
 ·intro r hr
  exact limBdd (M:=J) (hr.mono fun _ hn => le_of_not_gt hn)
lemma Near.typ{f g:Vals Ω} (h:Near f g):
  Typ (fun r => LimF (fun n => f n (r n) - g n (r n)) U (𝓝 0)):=by
 have ht (j):LimF (fun n => freq (fun x => dyad j < |f n x - g n x|)) U (𝓝 0):=by
  have hh:=Filter.Tendsto.div_const h (dyad j)
  rw[zero_div] at hh
  exact squeeze_zero (fun _ => freqNn _) (fun n => freqDiffLe _ _ n (dyadPos j)) hh
 apply(Typ.nat (T:=fun j r => ∀ᶠ n in U,¬dyad j < |f n (r n) - g n (r n)|)
  (fun j => Typ.rare (ht j))).mono
 intro r hr
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 obtain⟨j,hj⟩:=((limOrder.mp dyadZero).2 _ hε).exists
 filter_upwards[hr j] with n hn
 rw[Real.dist_eq,sub_zero]
 exact(le_of_not_gt hn).trans_lt hj
lemma Typ.small{F:ℕ ->Vals Ω} {M:ℝ} (hb:∀j,Bdd (F j) M)
  (h:∀t:ℝ,0 < t -> ∃j,∀ᶠ n in U,mass (F j) n <= t):
  Typ (fun r => ∀ε:ℝ,0 < ε -> ∃j,|here r (F j)| < ε):=by
 have ht k:Typ (fun r => ∃j,|here r (F j)| <= dyad k):=by
  intro δ hδ
  have hk:=dyadPos k
  let⟨j,hj⟩:=h (δ*dyad k) (by positivity)
  refine⟨fun n x => dyad k < |F j n x|,?_,?_⟩
  ·filter_upwards[hj] with n hn
   exact(freqMarkov hk (fun x => absNN (F j n x)) (fun _ hx => hx.le)).trans
    ((div_le_iff₀ hk).mpr hn)
  ·intro r hr
   exact⟨j,le_of_tendsto ((hb j).smpLim r).abs
    (hr.mono fun _ hn => le_of_not_gt hn)⟩
 apply(Typ.nat ht).mono
 intro r hr ε hε
 let⟨k,hk⟩:=((limOrder.mp dyadZero).2 _ hε).exists
 let⟨j,hj⟩:=hr k
 exact⟨j,hj.trans_lt hk⟩
def Long(F:ℕ->Vals Ω)(g:Vals Ω)(r:Root Ω):Prop:=∀ε:ℝ,0<ε->∀ᶠ j in atTop,∀ᶠ n in U,|F j n (r n)-g n (r n)|<ε
lemma Profile.typ{F:ℕ ->Vals Ω}{g:Vals Ω}(h:Profile F g):
  Typ (Long F g):=by
 have ht i:
   Typ (fun r => ∀ᶠ j in atTop,∀ᶠ n in U,|F j n (r n) - g n (r n)| <= dyad i):=by
  intro ε hε
  let⟨m,hm⟩:=h _ (dyadPos i) _ hε
  let A:=fun k n (x:Ω n) => ∃j:ℕ,m <= j ∧ j <= k ∧ dyad i < |F j n x - g n x|
  let⟨ν,hν,hv⟩:=slow (fun k n => freq (A k n) <= ε) hm
  refine⟨fun n => A (ν n) n,hv.mono (fun n hn => hn (ν n) le_rfl),?_⟩
  intro r hr
  filter_upwards[evGe m] with j hj
  filter_upwards[hr,hν.eventually (evGe j)] with n hn hjn
  exact le_of_not_gt (fun hx => hn ⟨j,hj,hjn,hx⟩)
 apply(Typ.nat ht).mono
 intro r hr ε hε
 let⟨i,hi⟩:=((limOrder.mp dyadZero).2 _ hε).exists
 exact(hr i).mono fun _ hj => hj.mono fun _ hn => hn.trans_lt hi
end
end
section
open Average
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)]
structure Pl(Ω:ℕ->Type*) where
 x:Perms Ω
 y:Perms Ω
 commute:∀n,Commute (x n) (y n)
def orient(π:Perms Ω)(b:Bool):Perms Ω:=if b then π else inv π
def sgn(b:Bool)(i:ℕ):ℤ:=if b then i else -(i:ℤ)
def rectangle(f:ℤ×ℤ->ℝ)(u v:Bool)(i j:ℕ):ℝ:=𝔼 b∈range j,𝔼 a∈range i,f (sgn u a,sgn v b)
def RectMean(f:ℤ×ℤ→ℝ)(c:ℝ):Prop:=∀u v:Bool,∀ε:ℝ,0<ε→∃m:ℕ,∀i≥m,∀j≥m,|rectangle f u v i j-c|<ε
def rectShift(f:ℤ×ℤ->ℝ)(k:ℕ)(p:ℤ×ℤ):ℝ:=rectangle (fun q=>f (q+p)) true true k k
def Homog(f:ℤ×ℤ->ℝ)(c:ℝ):Prop:=RectMean f c∧∀ε:ℝ,0<ε->∃k:ℕ,0<k∧∃d:ℝ,|d|<ε ∧
  RectMean (fun p=>|rectShift f k p-c|) d
namespace Pl
variable(T:Pl Ω)
def tr(p:ℤ×ℤ):Perms Ω:=fun n=>T.x n^p.1*T.y n^p.2
def field(r:Root Ω)(f:Vals Ω)(p:ℤ×ℤ):ℝ:=here (move (T.tr p) r) f
def rect(f:Vals Ω) (u v:Bool) (i j:ℕ):Vals Ω:=
 shifts (orient T.y v) (shifts (orient T.x u) f i) j
def square(f:Vals Ω)(k:ℕ):Vals Ω:=T.rect f true true k k
omit [∀n,FinT (Ω n)] in
lemma translate_add(p q:ℤ×ℤ)(n:ℕ):
  T.tr (p+q) n=T.tr p n*T.tr q n:=by
 simp[tr,Prod.fst_add,Prod.snd_add,zpow_add]
 rw[mul_assoc,←mul_assoc (T.x n^q.1),((T.commute n).zpow_zpow q.1 p.2).eq]
 group
omit [∀n,FinT (Ω n)] in
lemma translate_zero(n):T.tr (0,0) n=1:=by simp[tr]
omit [∀n,FinT (Ω n)] in
lemma translated(r:Root Ω) (f:Vals Ω) (p q:ℤ × ℤ):
  T.field (move (T.tr p) r) f q=T.field r f (q+p):=by
 have he:move (T.tr q) (move (T.tr p) r)=move (T.tr (q+p)) r:=by
  funext n
  rw[move,move,move,T.translate_add,Equiv.Perm.mul_apply]
 rw[field,field,he]
omit [∀n,FinT (Ω n)] in
lemma sgnEq(π:Perms Ω)(u:Bool)(a n:ℕ):π n^sgn u a=orient π u n^a:=by cases u <;> simp[orient,sgn,inv,inv_pow,zpow_neg]
omit [∀n,FinT (Ω n)] in
lemma translatedRect(f:Vals Ω)(u v:Bool)(i j n:ℕ)(x:Ω n):T.rect f u v i j n x=rectangle (fun p=>f n (T.tr p n x)) u v i j:=by simp[rect,shifts,shift,rectangle,tr,Equiv.Perm.mul_apply,sgnEq]
omit [∀n,FinT (Ω n)] in
lemma rectBd{f:Vals Ω}{M:ℝ}(hf:Bdd f M)(hM:0<=M)
  (u v:Bool)(i j:ℕ):Bdd (T.rect f u v i j) M:=(hf.average hM (orient T.x u) i).average hM (orient T.y v) j
end Pl
lemma tendstoAvg{α:Type*}(S:Fset α){f:α->ℕ->ℝ}{a:α->ℝ}
  (h:∀i,LimF (f i) U (𝓝 (a i))):
  LimF (fun n=>𝔼 i∈S,f i n) U (𝓝 (𝔼 i∈S,a i)):=by
 simp[expect_eq_sum_div_card]
 exact(tendsto_finsetSum S (fun i _=>h i)).div_const _
omit [∀n,FinT (Ω n)] in
lemma Pl.hereRect(T:Pl Ω) (r:Root Ω) {f:Vals Ω} {M:ℝ} (hf:Bdd f M)
  (u v:Bool) (i j:ℕ):
  here r (T.rect f u v i j)=rectangle (T.field r f) u v i j:=by
 apply Filter.Tendsto.limUnder_eq
 change LimF (fun n=>T.rect f u v i j n (r n)) U (𝓝 (rectangle (T.field r f) u v i j))
 simp[T.translatedRect,rectangle]
 refine tendstoAvg (range j) (fun b=>tendstoAvg (range i) (fun a=>?_))
 exact hf.smpLim (move (T.tr (sgn u a,sgn v b)) r)
def RectControl(F:ℕ→ℕ→Vals Ω)(g:Vals Ω):Prop:=∀ε:ℝ,0<ε→∃m:ℕ,∀k:ℕ,∀ᶠ n in U,
  ∃E:Ω n→ℝ,(∀x,0≤E x)∧(𝔼 x,E x)≤ε ∧
   ∀i≥m,i≤k→∀j≥m,j≤k→∀x,|F i j n x-g n x|≤E x
variable{f g h:Vals Ω}{M:ℝ}{T:Pl Ω}
lemma Controlled.rectangle[∀n,Nonempty (Ω n)] {F:ℕ->Vals Ω} {σ:Perms Ω}
  (hF:Controlled F g) (hb:∀j,Bdd (F j) M) (hg:Bdd g M)
  (hh:Controlled (shifts σ g) h):
  RectControl (fun i j=>shifts σ (F i) j) h:=by
 intro ε hε
 have he:0<ε/3:=by linarith
 have hM:=hg.nonneg
 let⟨t,ht,ht'⟩:=small_mul he (2*M/(ε/3))
 let⟨m,hm⟩:=hF t ht
 let⟨l,hl⟩:=hh _ he
 refine⟨max m l,?_⟩
 intro k
 filter_upwards[hm k,hl k] with n hn hn'
 let⟨E,hE,hmean,hbound⟩:=hn
 let⟨D,hD,hmean',hbound'⟩:=hn'
 let d:=fun x=>min (E x) (2*M)
 have hd (x):0<=d x:=le_min (hE x) (by positivity)
 refine⟨fun x=>maximal (σ n) k d x+D x,?_,?_,?_⟩
 ·exact fun x=>add_nonneg (maximalNn _ _ _ _) (hD x)
 ·rw[expect_add_distrib]
  linarith only[((maximal_L1 (σ n) k (M:=2*M) (by positivity) hd
   (fun _=>min_le_right _ _) he).trans
   (add_le_add le_rfl (mulLeL ((expect_le_expect (fun _ _=>min_le_left _ _)).trans hmean) (by positivity)))),hmean',ht']
 ·intro i hi hi' j hj hj' x
  apply(abs_sub_le _ (shifts σ g j n x) _).trans
  apply add_le_add _ (hbound' j (max_le_iff.mp hj).2 hj' x)
  unfold shifts
  rw[←shiftSub]
  apply(shiftAbsLe _ _ _ _).trans
  apply le_trans _ (leMaximal (σ n) hj' d x)
  apply shiftLe
  intro y
  exact le_min (hbound i (max_le_iff.mp hi).1 hi' y) ((abs_sub _ _).trans
   ((add_le_add (hb i n y) (hg n y)).trans (by linarith)))
lemma RectControl.typ{F:ℕ→ℕ →Vals Ω}(h:RectControl F g)
  (hb:∀i j,Bdd (F i j) M)(hg:Bdd g M):
  Typ (fun r => ∀ε:ℝ,0 < ε → ∃m:ℕ,∀i ≥ m,∀j ≥ m,
   |here r (F i j) - here r g| < ε):=by
 have ht a:Typ (fun r => ∃m:ℕ,∀i ≥ m,∀j ≥ m,
   |here r (F i j) - here r g| ≤ dyad a):=by
  intro δ hδ
  have ha:=dyadPos a
  let⟨m,hm⟩:=h _ (mul_pos hδ ha)
  let A:=fun k n (x:Ω n) => ∃i ≥ m,i ≤ k ∧ ∃j ≥ m,j ≤ k ∧
   dyad a < |F i j n x - g n x|
  have hp (k):∀ᶠ n in U,freq (A k n) ≤ δ:=by
   filter_upwards[hm k] with n hn
   let⟨E,hE,hmean,hbound⟩:=hn
   apply le_trans _ ((div_le_iff₀ ha).mpr hmean)
   apply freqMarkov ha hE
   rintro x ⟨i,hi,hi',j,hj,hj',hx⟩
   exact hx.le.trans (hbound i hi hi' j hj hj' x)
  let⟨ν,hν,hv⟩:=slow (fun k n => freq (A k n) ≤ δ) hp
  refine⟨fun n => A (ν n) n,hv.mono (fun n hn => hn (ν n) le_rfl),?_⟩
  intro r hr
  refine⟨m,?_⟩
  intro i hi j hj
  apply le_of_tendsto (((hb i j).smpLim r).sub (hg.smpLim r)).abs
  filter_upwards[hr,hν.eventually (evGe i),hν.eventually (evGe j)]
   with n hn hin hjn
  exact le_of_not_gt (fun hx => hn ⟨i,hi,hin,j,hj,hjn,hx⟩)
 apply(Typ.nat ht).mono
 intro r hr ε hε
 let⟨a,ha⟩:=((limOrder.mp dyadZero).2 _ hε).exists
 let⟨m,hm⟩:=hr a
 exact⟨m,fun i hi j hj=>(hm i hi j hj).trans_lt ha⟩
structure Pred(T:Pl Ω)(f g:Vals Ω)(M:ℝ):Prop where
 input:Bdd f M
 output:Bdd g M
 witness:∃h:Vals Ω,Bdd h M∧Projects T.x f h∧Projects T.y h g
lemma predict[∀n,Nonempty (Ω n)](T:Pl Ω)(hf:Bdd f M):
  ∃g,Pred T f g M:=by
 let⟨h,hh,hp⟩:=hf.projects T.x
 let⟨g,hg,hq⟩:=hh.projects T.y
 exact⟨g,hf,hg,h,hh,hp,hq⟩
lemma Inv.sgn{π:Perms Ω} (h:Inv π f) (z:ℤ):
  Inv (fun n=>π n^z) f:=by
 cases z with
 | ofNat j =>
  simp
  exact h.iterate _
 | negSucc j =>
  have he:(fun n=>π n^Int.negSucc j)=power (inv π) (j+1):=by
   funext n
   rw[Int.negSucc_eq,←Nat.cast_add_one,zpow_neg,zpow_natCast,power,inv,inv_pow]
  rw[he]
  exact h.inverse.iterate _
lemma Inv.tr(hx:Inv T.x f) (hy:Inv T.y f) (p:ℤ × ℤ):
  Inv (T.tr p) f:=by
 exact (Near.map (hx.sgn p.1) (fun n=>T.y n^p.2)).trans (hy.sgn p.2)
lemma Projects.oriented{π:Perms Ω}(h:Projects π f g)(hi:Inv π g)(u:Bool):
  Projects (orient π u) f g:=by
 cases u
 ·exact h.inverse hi
 ·exact h
namespace Pred
variable[∀n,Nonempty (Ω n)](h:Pred T f g M)
lemma invX(h:Pred T f g M):Inv T.x g:=by
 obtain⟨_,_,hp,hq⟩:=h.witness
 exact hq.transverse (hp.invariant h.input) (fun n=>(T.commute n).symm)
lemma invY(h:Pred T f g M):Inv T.y g:=by
 obtain⟨_,hb,_,hq⟩:=h.witness
 exact hq.invariant hb
lemma invariant(h:Pred T f g M)(p:ℤ×ℤ):Inv (T.tr p) g:=h.invX.tr h.invY p
lemma fldConst(h:Pred T f g M):
  Typ (fun r=>∀p:ℤ×ℤ,T.field r g p=here r g):=by
 apply Typ.all
 intro p
 have hb:Bdd (act (T.tr p) g) M:=fun n x=>h.output n _
 exact ((h.invariant p).typ.mono fun r hr=>sub_eq_zero.mp
   (tendsto_nhds_unique ((hb.smpLim r).sub (h.output.smpLim r)) hr))
lemma rectangular(h:Pred T f g M):
  Typ (fun r=>RectMean (T.field r f) (here r g)):=by
 apply Typ.all
 intro u
 apply Typ.all
 intro v
 apply(((show RectControl (T.rect f u v) g from by
  obtain⟨_,hb,hp,hq⟩:=h.witness
  exact((hp.oriented (hp.invariant h.input) u).controlled h.input hb).rectangle
   (h.input.average h.input.nonneg _) hb ((hq.oriented h.invY v).controlled hb h.output))).typ (T.rectBd h.input h.input.nonneg u v) h.output).mono
 intro r hr
 simpa only[T.hereRect r h.input] using hr
omit [∀n,Nonempty (Ω n)] in
lemma squares(h:Pred T f g M):Approaches (T.square f) g:=by
 obtain⟨_,_,hp,hq⟩:=h.witness
 exact hp.square hq
end Pred
end
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)]{π:Perms Ω}
  {f g:Vals Ω}{T:Pl Ω}{M:ℝ}
lemma Projects.massBd(h:Projects π f g){ε:ℝ}(hε:0<ε):
  ∀ᶠ n in U,mass g n<=mass f n+ε:=by
 obtain⟨j,hj⟩:=(h _ hε).exists
 filter_upwards[hj] with n hn
 have he:=(abs_le.mp (((show |mass (shifts π f j) n-mass g n|<=diff (shifts π f j) g n from by
  unfold mass
  rw[←expect_sub_distrib]
  exact(abs_expect_le _ _).trans (expect_le_expect fun _ _=>abs_abs_sub_abs_le_abs_sub _ _))).trans hn)).1
 linarith only[he,massShifts π f j n]
lemma Pred.massBd(h:Pred T f g M){ε:ℝ}(hε:0<ε):
  ∀ᶠ n in U,mass g n<=mass f n+ε:=by
 obtain⟨_,_,hp,hq⟩:=h.witness
 filter_upwards[hp.massBd (half_pos hε),hq.massBd (half_pos hε)] with n hn hn'
 linarith
def deviation(T:Pl Ω)(f g:Vals Ω)(k:ℕ):Vals Ω:=fun n x=>|T.square f (k+1) n x-g n x|
namespace Pred
variable[∀n,Nonempty (Ω n)]
lemma deviationBd(h:Pred T f g M) (k:ℕ):
  Bdd (deviation T f g k) (2*M):=by
 intro n x
 unfold deviation
 rw[abs_abs]
 exact(abs_sub _ _).trans ((add_le_add
  (T.rectBd h.input h.input.nonneg true true (k+1) (k+1) n x)
  (h.output n x)).trans (by linarith))
omit [∀n,Nonempty (Ω n)] in
lemma deviationSmall(h:Pred T f g M){ε:ℝ}(hε:0<ε):
  ∃k,∀ᶠ n in U,mass (deviation T f g k) n<=ε:=by
 obtain⟨j,hj,hj0⟩:=((h.squares _ hε).and (evGt 0)).exists
 rcases j with _ | k
 ·omega
 ·refine⟨k,?_⟩
  simpa[mass,deviation,abs_abs,diff] using hj
lemma deviationEq(h:Pred T f g M) {r:Root Ω}
  (hc:∀p,T.field r g p=here r g) (k:ℕ) (p:ℤ × ℤ):
  T.field r (deviation T f g k) p =
   |rectShift (T.field r f) (k+1) p-here r g|:=by
 let s:=move (T.tr p) r
 have he:T.field r (deviation T f g k) p =
   |here s (T.square f (k+1))-here s g|:=
  Filter.Tendsto.limUnder_eq ((((T.rectBd h.input h.input.nonneg _ _ _ _).smpLim s).sub (h.output.smpLim s)).abs)
 have he':here s g=here r g:=hc p
 rw[he,he',Pl.square,T.hereRect s h.input,rectShift]
 exact congrArg (fun q=>|rectangle q true true (k+1) (k+1)-here r g|)
  (funext (T.translated r f p))
lemma homog(h:Pred T f g M):
  Typ (fun r=>Homog (T.field r f) (here r g)):=by
 choose D hD using fun k=>predict T (h.deviationBd k)
 have hs t (ht:0<t):∃k,∀ᶠ n in U,mass (D k) n<=t:=by
  let⟨k,hk⟩:=h.deviationSmall (half_pos ht)
  refine⟨k,?_⟩
  filter_upwards[hk,(hD k).massBd (half_pos ht)] with n hn hn'
  linarith only[hn,hn']
 apply(h.rectangular.and (h.fldConst.and ((Typ.small (fun k=>(hD k).output) hs).and (Typ.nat (fun k=>(hD k).rectangular))))).mono
 rintro r ⟨hr,hc,hsmall,hrect⟩
 refine⟨hr,?_⟩
 intro ε hε
 let⟨k,hk⟩:=hsmall _ hε
 refine⟨k+1,Nat.succ_pos _,_,hk,?_⟩
 rw[←funext (h.deviationEq hc k)]
 exact hrect k
end Pred
def cutoff(t x:ℝ):ℝ:=max (t-max x 0) 0
lemma cutoffNn(t x:ℝ):0<=cutoff t x:=leMaxR _ _
lemma cutoffLe{t:ℝ}(ht:0<t)(x:ℝ):cutoff t x<=t:=max_le (sub_le_self _ (leMaxR _ _)) ht.le
lemma cutoffLipschitz(t x y:ℝ):
  |cutoff t x-cutoff t y|<=1*|x-y|:=by
 apply(abs_max_sub_max_le_abs _ _ _).trans
 rw[sub_sub_sub_cancel_left,absSubC,one_mul]
 exact abs_max_sub_max_le_abs _ _ _
lemma cutoffProd{t:ℝ}(ht:0<t)(x:ℝ):cutoff t x*x<=t^2:=by
 rcases le_total x t with hx | hx
 ·rw[sq]
  exact(mulLeL hx (cutoffNn _ _)).trans
   (mulLeR (cutoffLe ht _) ht.le)
 ·rw[cutoff,max_eq_right (sub_nonpos.mpr (hx.trans (leMaxL _ _))),zero_mul]
  exact sqNN _
variable[∀n,Nonempty (Ω n)]
section
variable(h:Pred T f g M)(hf:∀n x,0<=f n x)
include h hf
lemma Pred.low
  {δ t:ℝ} (hδ:0<δ) (ht:0<t):
  ∀ᶠ n in U,freq (fun x=>δ<f n x∧g n x<t/2)<=4*t/δ:=by
 let z:=fun n x=>cutoff t (g n x)
 have hz:Bdd z t:=fun _ _ =>
  (absOfNN (cutoffNn _ _)).le.trans (cutoffLe ht _)
 have hi:LimF (fun n=>(𝔼 x,z n x*g n x)-𝔼 x,z n x*f n x) U (𝓝 0):=by
  obtain⟨_,hb,hp,hq⟩:=h.witness
  simpa only[sub_add_sub_cancel,add_zero] using
   (hq.tester hb hz (h.invY.lipschitz _ (cutoffLipschitz t))).add (hp.tester h.input hz (h.invX.lipschitz _ (cutoffLipschitz t)))
 filter_upwards[(limOrder.mp hi).1 (-(t^2)) (neg_neg_of_pos (by positivity))] with n hn
 have he:(𝔼 x,z n x*g n x)<=t^2:=
  expect_le univ_nonempty fun _ _=>cutoffProd ht _
 have hb:(𝔼 x,z n x*f n x)<=2*t^2:=by linarith only[he,hn]
 have hc:0<t/2*δ:=by positivity
 apply le_trans _ (show(𝔼 x,z n x*f n x)/(t/2*δ)<=4*t/δ from
  (divLeR hb hc.le).trans (le_of_eq (by field_simp;ring)))
 apply freqMarkov hc (fun x=>mulNN (cutoffNn _ _) (hf n x))
 rintro x ⟨hx,hx'⟩
 have hv:t/2<=z n x:=by
  have hh:max (g n x) 0<=t/2:=max_le hx'.le (by positivity)
  exact le_max_of_le_left (by linarith only[hh])
 exact mul_le_mul hv hx.le hδ.le (cutoffNn _ _)
lemma Pred.positive:
  Typ (fun r=>0<here r f->0<here r g):=by
 have hh (j):Typ (fun r=>dyad j<here r f->0<here r g):=by
  intro ε hε
  let t:=ε*dyad j/4
  have hj:=dyadPos j
  have ht:0<t:=by unfold t;positivity
  refine⟨fun n x=>dyad j<f n x∧g n x<t/2,?_,?_⟩
  ·have he:4*t/dyad j=ε:=by unfold t;field_simp
   simpa only[he] using h.low hf hj ht
  ·intro r hr hr'
   apply(half_pos ht).trans_le
   apply ge_of_tendsto (h.output.smpLim r)
   filter_upwards[hr,(limOrder.mp (h.input.smpLim r)).1 _ hr'] with n hn hn'
   exact le_of_not_gt (fun h'=>hn ⟨hn',h'⟩)
 apply(Typ.nat hh).mono
 intro r hr hr'
 obtain⟨j,hj⟩:=((limOrder.mp dyadZero).2 _ hr').exists
 exact hr j hj
lemma Pred.posDensity:
  Typ (fun r=>Homog (T.field r f) (here r g) ∧
   ∀p:ℤ × ℤ,0<T.field r f p->0<here r g):=
 h.homog.and ((by
  apply Typ.all
  intro p
  apply(((h.positive hf).move (T.tr p)).and h.fldConst).mono
  rintro r ⟨hr,hc⟩ h'
  rw[←hc p]
  exact hr h'))
end
end Arrays
end RC.FR
section
section
namespace RC.FR
namespace Arrays
abbrev Three(Ω:ℕ->Type*):=fun n=>Ω n×F3
section
variable{α:Type*}
def complete(A:α×F3->Prop)(x:α×F3):Prop:=∀i,A (x.1,i)
def locCost[FinT α](W:α×F3->ℝ)(A:α×F3->Prop):ℝ:=𝔼 x,gate (A x)*W x
def remain(A R:α×F3->Prop)(x:α×F3):Prop:=A x∧¬R x
def removed(A R:α×F3->Prop)(x:α×F3):Prop:=A x∧R x
lemma roleSum[FinT α](f:α×F3->ℝ):
  (𝔼 x:α×F3,∑ i:F3,f (x.1,i))=3*𝔼 x,f x:=by
 rw[Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
  Fintype.sum_prod_type,Fintype.sum_prod_type f]
 simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
 push_cast
 ring
lemma lossBd[FinT α] (A R:α × F3->Prop):
  freq (complete A)-freq (complete (remain A R)) <=
   3*𝔼 x,gate (removed A R x)*gate (complete A x):=by
 let f:=fun x=>gate (removed A R x)*gate (complete A x)
 rw[←roleSum f,freq,freq,←expect_sub_distrib]
 apply expect_le_expect
 intro x _
 have hf (i:F3) (_:i∈univ):0<=f (x.1,i):=
  mulNN (gateNn _) (gateNn _)
 by_cases ha:complete A x
 ·rw[gateOf ha]
  by_cases hr:complete (remain A R) x
  ·rw[gateOf hr,sub_self]
   exact sum_nonneg hf
  rw[gateOfNot hr,sub_zero]
  unfold complete remain at hr
  push Not at hr
  let⟨i,hi⟩:=hr
  have he:f (x.1,i)=1:=by
   unfold f
   rw[gateOf (⟨ha i,hi (ha i)⟩),gateOf (show complete A (x.1,i) from ha),one_mul]
  exact he.ge.trans (single_le_sum hf (mem_univ i))
 ·rw[gateOfNot ha]
  exact(sub_nonpos.mpr (gateNn _)).trans (sum_nonneg hf)
lemma locCostNn[FinT α] {W:α × F3->ℝ} (hW:∀x,1<=W x)
  (A:α × F3->Prop):0<=locCost W A:=
 expect_nonneg fun x _=>mulNN (gateNn _) (zero_le_one.trans (hW x))
lemma locCostLe[FinT α] {W:α × F3->ℝ} (hW:∀x,1<=W x)
  (A:α × F3->Prop):locCost W A<=𝔼 x,W x:=
 expect_le_expect fun x _=>mul_le_of_le_one_left (zero_le_one.trans (hW x)) (gateLe _)
end
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)][∀n,Nonempty (Ω n)]
def selected(A:Mask (Three Ω)):Mask (Three Ω):=fun n=>complete (A n)
def objective(W:Vals (Three Ω))(b:ℝ):Objective (Three Ω):=fun n A=>freq (complete A)-9*b*locCost (W n) A
variable{π:Perms (Three Ω)}{W p:Vals (Three Ω)}{A R:Mask (Three Ω)}{b K:ℝ}
lemma objectiveUp(hW:∀n x,1<=W n x) (hK:∀n,mean W n<=K)
  (hb:0<b) (hbK:9*b*K<=1/2):upper (objective W b) 1:=by
 intro n A
 unfold objective
 exact abs_le.mpr ⟨by linarith[((mulLeL ((locCostLe (hW n) A).trans (hK n))
   (show 0<=9*b by positivity)).trans hbK),freqNn (complete A)],
  by linarith[(mulNN (by positivity) (locCostNn (hW n) A)),freqLe (complete A)]⟩
lemma Optimal.dns(h:Optimal π (objective W b) A)
  (hW:∀n x,1<=W n x) (hK:∀n,mean W n<=K)
  (hb:0<b) (hbK:9*b*K<=1/2):
  1/2<=lim (mean (light (selected A))):=by
 have hu:=objectiveUp hW hK hb hbK
 let B:Mask (Three Ω):=fun _ _=>True
 have hB (n):1/2<=eval (objective W b) B n:=by
  have hu':=(mulLeL ((locCostLe (hW n) (B n)).trans (hK n))
   (show 0<=9*b by positivity)).trans hbK
  have he:freq (complete (B n))=1:=by
   have hh (x):gate (complete (B n) x)=1:=gateOf (fun _=>trivial)
   simp only[freq,hh,Fintype.expect_const]
  rw[eval,objective,he]
  linarith
 apply(ge_of_tendsto (hu.converges B) (.of_forall hB)).trans
 apply(h.maximal B (Stable.all π)).trans
 exact le_of_tendsto_of_tendsto' (hu.converges A) (lightBdd _).limMean
  (fun n=>sub_le_self _ (mulNN (by positivity) (locCostNn (hW n) _)))
lemma deletionEstimate{α:Type*}[FinT α](A R:α×F3->Prop)
  (W p:α×F3->ℝ)(b:ℝ)(hp:∀x,R x->p x<=2*b*W x):
  let a:=freq (complete A)
  let c:=freq (complete (remain A R))
  let JA:=a-9*b*locCost W A
  let JC:=c-9*b*locCost W (remain A R)
  a-c<=2*(JC-JA)-9*((𝔼 x,gate (removed A R x)*p x) -
   𝔼 x,gate (removed A R x)*gate (complete A x)):=by
 have hh:(𝔼 x,gate (removed A R x)*p x)<=2*b*locCost W (removed A R):=by
  rw[locCost,mul_expect]
  apply expect_le_expect
  intro x _
  by_cases h:removed A R x
  ·rw[gateOf h,one_mul,one_mul]
   exact hp x h.2
  ·rw[gateOfNot h,zero_mul,zero_mul,mul_zero]
 dsimp only
 rw[(show locCost W A=locCost W (remain A R)+locCost W (removed A R) from by
  unfold locCost
  rw[←expect_add_distrib]
  apply expect_congr rfl
  intro x _
  by_cases hp:R x <;> simp only[remain,removed,hp,not_true,not_false_eq_true,
   and_false,and_true,gateOfNot (not_false),zero_mul,zero_add,add_zero])]
 linarith only[lossBd A R,hh]
omit [∀n,Nonempty (Ω n)] in
lemma deletionDiff(A R:Mask (Three Ω)) (n:ℕ):
  diff (light (selected A)) (light (selected (meet A (omitMask R)))) n =
   freq (complete (A n))-freq (complete (remain (A n) (R n))):=by
 rw[freq,freq,←expect_sub_distrib]
 exact expect_congr rfl fun x _ =>
  absOfNN (sub_nonneg.mpr (gateMono ((fun h i=>(h i).1))))
structure Retained(π:Perms (Three Ω))(W:Vals (Three Ω))(b:ℝ) where
 mask:Mask (Three Ω)
 p:Vals (Three Ω)
 stable:Stable π mask
 bdd:Bdd p 1
 nonnegative:∀n x,0<=p n x
 projects:Projects π (light (selected mask)) p
 dns:1/2<=lim (mean (light (selected mask)))
 lo:∀n x,mask n x->b*W n x<=p n x
omit [∀n,Nonempty (Ω n)] in
lemma Near.meanEq{X:ℕ->Type*} [∀n,FinT (X n)] [∀n,Nonempty (X n)]
  {u v:Vals X} {M N:ℝ} (h:Near u v) (hu:Bdd u M) (hv:Bdd v N):
  lim (mean u)=lim (mean v):=by
 have ht:=squeeze_zero (fun n=>absNN (mean u n-mean v n)) ((fun n=>by
  unfold mean
  rw[←expect_sub_distrib]
  exact abs_expect_le _ _)) h
 have he:=tendsto_nhds_unique (hu.limMean.sub hv.limMean).abs ht
 exact sub_eq_zero.mp (abs_eq_zero.mp he)
lemma prune(hi:Inv π W) (hW:∀n x,1<=W n x)
  (hK:∀n,mean W n<=K) (hb:0<b) (hbK:9*b*K<=1/2):
  Nonempty (Retained π W b):=by
 have hu:=objectiveUp hW hK hb hbK
 obtain⟨A,hA⟩:=optimalEx π hu
 let f:=light (selected A)
 have hf:Bdd f 1:=lightBdd _
 obtain⟨ν,_,hp⟩:=hf.project π
 let p:=fun n=>shifts π f (ν n) n
 have hp0 (n x):0<=p n x:=
  Average.shiftNn (π n) (ν n) (fun _=>gateNn _) x
 have hp1:Bdd p 1:=fun n=>hf.average zero_le_one π (ν n) n
 have hv:Inv π (fun n x=>p n x-b*W n x):=
  (hp.invariant hf).sub (hi.scale b)
 obtain⟨r,hr,hR⟩:=hv.thresh hb
 let R:Mask (Three Ω):=fun n x=>p n x-b*W n x<r n
 have hRp (n x) (h:R n x):p n x<=2*b*W n x:=by
  change p n x-b*W n x<r n at h
  linarith only[h,(hr n).2,le_mul_of_one_le_right hb.le (hW n x)]
 have he:Near f (light (selected (meet A (omitMask R)))):=by
   let C:=meet A (omitMask R)
   let D:=meet A R
   let J:=objective W b
   have ht:=hp.tester (lightBdd _) (lightBdd D) (hA.stable.inter hR)
   have he:=((hu.converges C).sub (hu.converges A)).const_mul 2 |>.sub (ht.const_mul 9)
   have hsup:=hA.maximal C (hA.stable.inter hR.compl)
   apply Near.ofEvt
   intro ε hε
   have he':2*(lim (eval J C)-lim (eval J A))-9*0<ε:=by
    change lim (eval J C)<=lim (eval J A) at hsup
    linarith only[hsup,hε]
   filter_upwards[(limOrder.mp he).2 _ he'] with n hn
   rw[deletionDiff]
   exact(deletionEstimate (A n) (R n) (W n) (p n) b (hRp n)).trans hn.le
 refine⟨⟨meet A (omitMask R),p,hA.stable.inter (Stable.compl hR),hp1,hp0,
  hp.left he,?_,?_⟩⟩
 ·rw[←he.meanEq hf (lightBdd _)]
  exact hA.dns hW hK hb hbK
 ·intro n x hx
  have hh:r n<=p n x-b*W n x:=le_of_not_gt hx.2
  linarith only[hh,(hr n).1]
namespace Retained
variable(R:Retained π W b)
lemma constant:Inv π R.p:=R.projects.invariant (lightBdd _)
end Retained
end Arrays
namespace Pchs
open Arrays
variable{L a δ:ℝ}(S:Pchs L a δ)
def thresh(L δ:ℝ):ℝ:=1/(18*(1+2*budget L δ))
def weight{Ω:ℕ->Type*}(w z:Vals Ω):Vals Ω:=fun n x=>1+|w n x|+|z n x|
structure Data where
 w:Vals S.Flgs
 z:Vals S.Flgs
 spdX:Spd S.shift (increment S.shift S.first) w
 spdY:Spd S.shift (increment S.shift S.second) z
 meanX:∀n,mass w n<=budget L δ
 meanY:∀n,mass z n<=budget L δ
 keep:Retained (Ω:=S.Sites) S.shift (weight w z) (thresh L δ)
include S in
lemma budgetNn:0<=budget L δ:=(massNn (increment S.shift S.first) 0).trans (S.fstBd 0)
include S in
lemma threshPos:0<thresh L δ:=by
 have h:=S.budgetNn
 unfold thresh
 positivity
lemma dataEx:Nonempty S.Data:=by
 let⟨w,hw,hw'⟩:=spdEx S.shift S.fstBd
 let⟨z,hz,hz'⟩:=spdEx S.shift S.sndBd
 have hW (n x):1<=weight w z n x:=
  (leAddNNR (absNN _)).trans (leAddNNR (absNN _))
 have hm (n):mean (weight w z) n<=1+2*budget L δ:=by
  unfold mean weight
  rw[expect_add_distrib,expect_add_distrib,Fintype.expect_const]
  have h₁:=hw' n
  have h₂:=hz' n
  unfold mass at h₁ h₂
  linarith[h₁,h₂]
 let⟨R⟩:=prune (Ω:=S.Sites) (((Inv.const S.shift 1).add hw.constant.abs).add hz.constant.abs) hW hm S.threshPos (by
  have h:=S.budgetNn
  unfold thresh
  apply le_of_eq
  field_simp
  ring)
 exact⟨⟨w,z,hw,hz,hw',hz',R⟩⟩
namespace Data
variable{S}(D:S.Data)
def sel(n:ℕ)(x:S.Sites n):Prop:=∀i,D.keep.mask n (x,i)
def marked:Vals S.Flgs:=light (selected D.keep.mask)
lemma dns:∀ᶠ n in U,1/4<=mean D.marked n:=((limOrder.mp (lightBdd (selected D.keep.mask)).limMean).1 (1/4)
  (lt_of_lt_of_le (by norm_num) D.keep.dns)).mono fun _ hn=>hn.le
lemma cntForward:Profile (shifts S.shift D.marked) D.keep.p:=(D.keep.projects.controlled (lightBdd _) D.keep.bdd).profile
lemma cntBackward:
  Profile (fun j=>act (inv S.shift) (shifts (inv S.shift) D.marked j)) D.keep.p:=(((D.keep.projects.inverse D.keep.constant).controlled (lightBdd _) D.keep.bdd).profile).pullback
   D.keep.constant.inverse
end Data
end Pchs
end RC.FR
end
end
namespace RC.FR
open Arrays
section
section
abbrev Torus(d:ℕ):=ZMod (2*d+1)×ZMod (2*d+1)
def tile(d:ℕ)(p:Idx):Torus d:=(p.1,p.2)
lemma tileAdd(d:ℕ)(p q:Idx):tile d (p+q)=tile d p+tile d q:=by simp[tile,Prod.mk_add_mk]
lemma tileInj(d:ℕ):Set.InjOn (tile d) ↑(box (0,0) d):=by
 intro p hp q hq he
 have hp':=memBox.mp hp
 have hq':=memBox.mp hq
 have e₁:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub p.1 q.1 (2*d+1)).mp (congrArg Prod.fst he)) (by omega)
 have e₂:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub p.2 q.2 (2*d+1)).mp (congrArg Prod.snd he)) (by omega)
 exact Prod.ext (by omega) (by omega)
lemma cardTorus(d:ℕ):Fintype.card (Torus d)=(2*d+1)^2:=by rw[Fintype.card_prod,ZMod.card,sq]
lemma trPow{G:Type*}[AddCommGroup G](u:G)(z:ℤ)(x:G):(Equiv.addRight u^z) x=x+z•u:=by simp
def torusPl(d:ℕ->ℕ):Pl (fun n=>Torus (d n)) where
 x _:=Equiv.addRight (1,0)
 y _:=Equiv.addRight (0,1)
 commute n:=by
  apply Equiv.ext
  intro x
  change x+(0,1)+(1,0)=x+(1,0)+(0,1)
  exact add_right_comm _ _ _
lemma torusTr(d:ℕ->ℕ) (p:Idx) (n:ℕ) (x:Torus (d n)):
  (torusPl d).tr p n x=x+tile (d n) p:=by
 rw[Pl.tr,Equiv.Perm.mul_apply]
 change(Equiv.addRight (1,0)^p.1) ((Equiv.addRight (0,1)^p.2) x)=_
 rw[trPow,trPow]
 ext <;> simp[tile,zsmul_eq_mul]
namespace Pchs
variable{L a δ:ℝ}(S:Pchs L a δ)
def radius(n:ℕ):ℕ:=(GPatch.outer L a+1)*(S.patch n).labels.card
abbrev Cls(n:ℕ):=Torus (S.radius n)
def pl:Pl S.Cls:=torusPl S.radius
def key(n:ℕ) (s:S.Sites n):S.Cls n:=tile (S.radius n) ((S.patch n).siteIdx s)
def read(n:ℕ):S.Cls n->S.Sites n:=Function.invFun (S.key n)
def occupied(n:ℕ)(x:S.Cls n):Prop:=S.key n (S.read n x)=x
lemma keyInj(n:ℕ):Inj (S.key n):=by
 intro x y he
 have hb:GPatch.outer L a*(S.patch n).labels.card<=S.radius n:=by
  unfold radius
  gcongr
  omega
 apply Subtype.ext
 exact(S.patch n).siteIdxInj x.2 y.2
  (tileInj _ (boxMono hb ((S.patch n).siteIdxMem x.2))
   (boxMono hb ((S.patch n).siteIdxMem y.2)) he)
lemma readKey(n:ℕ)(s:S.Sites n):S.read n (S.key n s)=s:=Function.leftInverse_invFun (S.keyInj n) s
lemma occupiedKey(n:ℕ)(s:S.Sites n):S.occupied n (S.key n s):=congrArg _ (S.readKey n s)
lemma translatedKey(p:Idx):
  ∀ᶠ n in U,∀s t:S.Sites n,S.pl.tr p n (S.key n s)=S.key n t ↔
   (S.patch n).siteIdx s+p=(S.patch n).siteIdx t:=by
 have hg:=S.grow.mono_left ULe
 filter_upwards[hg.eventually (evGe (p.1.natAbs+p.2.natAbs))] with n hn
 intro s t
 rw[pl,torusTr,key,key,←tileAdd]
 refine⟨?_,congrArg _⟩
 apply tileInj (S.radius n)
 ·have hs:=memBox.mp ((S.patch n).siteIdxMem s.2)
  rw[mem_coe,memBox,radius,add_mul,one_mul]
  simp
  omega
 ·have ht:=memBox.mp ((S.patch n).siteIdxMem t.2)
  rw[mem_coe,memBox,radius,add_mul,one_mul]
  omega
def lift(f:Vals S.Sites):Vals S.Cls:=fun n x=>if S.occupied n x then f n (S.read n x) else 0
def liftMask(A:Mask S.Sites):Mask S.Cls:=fun n x=>S.occupied n x∧A n (S.read n x)
def frac(n:ℕ):ℝ:=(Fintype.card (S.Sites n):ℝ)/Fintype.card (S.Cls n)
lemma fracNn(n:ℕ):0<=S.frac n:=by unfold frac;positivity
lemma fracLe(n:ℕ):S.frac n<=1:=by
 apply(div_le_iff₀ (by positivity:0<(Fintype.card (S.Cls n):ℝ))).mpr
 rw[one_mul]
 exact_mod_cast Fintype.card_le_of_injective (S.key n) (S.keyInj n)
def floorFrac(L a δ:ℝ):ℝ:=δ/(2*(GPatch.outer L a+(1:ℝ))+1)^2
lemma fracGe(n:ℕ):floorFrac L a δ<=S.frac n:=by
 have hn:=S.size_one n
 rw[floorFrac,frac,div_le_div_iff₀ (by positivity) (by positivity)]
 rw[(Fintype.card_coe _),cardTorus]
 have hh:(2*(S.radius n:ℝ)+1)<=(2*(GPatch.outer L a+1)+1)*(S.patch n).n:=by
  unfold radius GPatch.n
  push_cast
  unfold GPatch.n at hn
  linarith
 push_cast
 apply(mulLeL (pow_le_pow_left₀ (by positivity) hh 2) S.positive.le).trans
 rw[mul_pow]
 exact le_trans (le_of_eq (by ring))
  (mulLeR (S.dns n) (sqNN _))
section
variable(f:Vals S.Sites)(n:ℕ)
include f n
lemma liftKey(s:S.Sites n):S.lift f n (S.key n s)=f n s:=by rw[lift,if_pos (S.occupiedKey n s),S.readKey]
lemma sumLift:
  ∑ x,S.lift f n x=∑ s,f n s:=by
 have he:(∑ x∈univ.image (S.key n),S.lift f n x)=∑ x,S.lift f n x:=by
  apply sum_subset (subset_univ _)
  intro x _ hx
  have hh:¬S.occupied n x:=fun h =>
   hx (inImg.mpr ⟨S.read n x,mem_univ _,h⟩)
  rw[lift,if_neg hh]
 rw[←he,sum_image (S.keyInj n).injOn]
 simp[S.liftKey]
lemma meanLift:
  mean (S.lift f) n=S.frac n*mean f n:=by
 rw[mean,mean,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
  S.sumLift,frac]
 have h:0<Fintype.card (S.Sites n):=by positivity
 field_simp
end
lemma freqLiftMask(A:Mask S.Sites)(n:ℕ):
  freq (S.liftMask A n)=S.frac n*freq (A n):=by
 change mean (light (S.liftMask A)) n=S.frac n*mean (light A) n
 rw[(show light (S.liftMask A)=S.lift (light A) from by
  funext n x
  by_cases h:S.occupied n x <;> simp[light,liftMask,lift,h,gate]),meanLift]
lemma roleExpect(n:ℕ)(g:S.Sites n->ℝ):
  (𝔼 f:S.Flgs n,g f.1)=𝔼 s,g s:=by
 rw[Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,
  Fintype.card_prod,Fintype.card_fin]
 simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
 push_cast
 ring
lemma roleLe(n:ℕ) (i:F3) {f:S.Flgs n->ℝ} (hf:∀x,0<=f x):
  (𝔼 s:S.Sites n,f (s,i))<=3*𝔼 x,f x:=by
 rw[←S.roleExpect,←roleSum f]
 exact expect_le_expect fun x _ =>
  single_le_sum (f:=fun j=>f (x.1,j)) (fun _ _=>hf _) (mem_univ i)
def locFlag(i:F3)(r:Root S.Cls):Root S.Flgs:=fun n=>(S.read n (r n),i)
def active(r:Root S.Cls):Prop:=∀ᶠ n in U,S.occupied n (r n)
def atIdx(r:Root S.Cls)(p:Idx):Root S.Cls:=move (S.pl.tr p) r
lemma typEverywhere{P:Root S.Cls->Prop}(h:Typ P):Typ (fun r=>∀p:Idx,P (S.atIdx r p)):=Typ.all fun p=>h.move (S.pl.tr p)
lemma typEachFlag{P:Root S.Flgs->Prop}(h:Typ P):
  Typ (fun r=>∀p:Idx,S.active (S.atIdx r p) ->
   ∀i,P (S.locFlag i (S.atIdx r p))):=by
 apply S.typEverywhere (P:=fun r=>S.active r->∀i,P (S.locFlag i r))
 apply(Typ.all fun i=>(show Typ (fun r:Root S.Cls=>S.active r->P (S.locFlag i r)) from by
  intro ε hε
  obtain⟨A,hA,hp⟩:=h (ε/3) (by positivity)
  let B:Mask S.Sites:=fun n s=>A n (s,i)
  refine⟨S.liftMask B,?_,?_⟩
  ·filter_upwards[hA] with n hn
   rw[S.freqLiftMask]
   apply(mul_le_of_le_one_left (freqNn _) (S.fracLe n)).trans
   apply(S.roleLe n i (f:=fun x=>gate (A n x)) (fun _=>gateNn _)).trans
   change 3*freq (A n)<=ε
   linarith only[hn]
  ·intro r hr hr'
   apply hp
   filter_upwards[hr,hr'] with n hn hn'
   exact fun hx=>hn ⟨hn',hx⟩)).mono
 exact fun _ hr ha i=>hr i ha
lemma actKey(r:Root S.Cls)(p:Idx)(hr:S.active r)
  (hp:S.active (S.atIdx r p)):
  ∀ᶠ n in U,(S.patch n).siteIdx (S.read n (r n))+p =
   (S.patch n).siteIdx (S.read n (S.atIdx r p n)):=by
 filter_upwards[hr,hp,S.translatedKey p] with n hn hn' ht
 apply(ht _ _).mp
 rw[show S.key n (S.read n (r n))=r n from hn]
 exact hn'.symm
namespace Data
variable{S}(D:S.Data)
def mkCls:Mask S.Cls:=S.liftMask D.sel
lemma mkMean(n:ℕ):
  freq (D.mkCls n)=S.frac n*mean D.marked n:=by
 rw[mkCls,S.freqLiftMask,mean]
 exact congrArg (S.frac n*·) (S.roleExpect n (fun s=>gate (D.sel n s))).symm
lemma many:∀ᶠ n in U,floorFrac L a δ/4<=freq (D.mkCls n):=by
 filter_upwards[D.dns] with n hn
 rw[D.mkMean,div_eq_mul_one_div]
 exact mul_le_mul (S.fracGe n) hn (by norm_num) (S.fracNn n)
lemma root{P:Root S.Cls->Prop}(h:Typ P):
  ∃r:Root S.Cls,P r∧S.active r∧∀ᶠ n in U,D.sel n (S.read n (r n)):=by
 obtain⟨r,hr,h'⟩:=h.exists D.mkCls (div_pos (by
  have hd:=S.positive
  unfold floorFrac
  positivity) (by norm_num)) D.many
 exact⟨r,hr,h'.mono fun _ hn=>hn.1,h'.mono fun _ hn=>hn.2⟩
end Data
end Pchs
end
section
lemma stabilize{α:Type*}(f:ℕ->α){K:Fset α}
  (h:∀ᶠ n in U,f n∈K):∃a:α,∀ᶠ n in U,f n=a:=by induction K using Finset.induction_on with
 | empty=>obtain⟨_,hn⟩:=h.exists;simp at hn
 | insert a K _ ih =>
  simp at h
  rcases Ultrafilter.eventually_or.mp h with h | h
  ·exact⟨a,h⟩
  ·exact ih h
lemma limGap{p q:ℕ->R2} {a b:R2}
  (hp:LimF p U (𝓝 a)) (hq:LimF q U (𝓝 b)):
  LimF (fun n=>gap (p n) (q n)) U (𝓝 (gap a b)):=
 (hq.fst_nhds.sub hp.fst_nhds).abs.add (hq.snd_nhds.sub hp.snd_nhds).abs
lemma gapSubRight(p q z:R2):gap (p-z) (q-z)=gap p q:=by
 simp only[gap,Prod.fst_sub,Prod.snd_sub,subSubR]
lemma latAdd(h:ℝ)(p q:Idx):lat h (p+q)=lat h p+lat h q:=by simp[lat,mul_add]
variable{L a δ:ℝ}{S:Pchs L a δ}
structure Rtd(S:Pchs L a δ) where
 root:Root S.Cls
 occupied:S.active root
namespace Rtd
variable(B:Rtd S)
abbrev Nd:={p:Idx // S.active (S.atIdx B.root p)}
abbrev Inc:=B.Nd×F3
def center:B.Nd:=by
 refine⟨(0,0),?_⟩
 have he:S.atIdx B.root (0,0)=B.root:=by
  funext n
  rw[Pchs.atIdx,move,S.pl.translate_zero,Equiv.Perm.one_apply]
 rw[he]
 exact B.occupied
instance nodeNe:Nonempty B.Nd:=⟨B.center⟩
def site(p:B.Nd):Root S.Sites:=fun n=>S.read n (S.atIdx B.root p n)
def flag(i:B.Inc):Root S.Flgs:=fun n=>(B.site i.1 n,i.2)
def z(p:B.Nd)(n:ℕ):E2:=B.site p n
def raw(p:B.Nd)(n:ℕ):=(S.patch n).loc (B.z p n)
def rank(p:B.Nd)(n:ℕ):=(S.patch n).rank (B.raw p n)
def base(n:ℕ):=(S.patch n).siteIdx (S.read n (B.root n))
def mesh(L a:ℝ):=sep L a/2
def locRank(p:B.Nd) (n:ℕ):=B.rank p n-lat (mesh L a) (B.base n)
def u(p:B.Nd):R2:=lim (B.locRank p)
lemma meshPos(S:Pchs L a δ):0 < mesh L a:=half_pos (S.patch 0).sepPos
lemma zMem(p:B.Nd)(n:ℕ):B.z p n∈(S.fam n).ctrs:=(B.site p n).2
lemma record(p:B.Nd):∀ᶠ n in U,B.base n+p.val=(S.patch n).siteIdx (B.z p n):=S.actKey _ _ B.occupied p.2
lemma distinct{p q:B.Nd}(h:p≠q):
  ∀ᶠ n in U,B.z p n≠B.z q n:=by
 filter_upwards[B.record p,B.record q] with n hp hq
 intro he
 rw[he] at hp
 exact h (Subtype.ext (add_left_cancel (hp.trans hq.symm)))
lemma locBd(p:B.Nd):
  ∀ᶠ n in U,gap (lat (mesh L a) p) (B.locRank p n)<2*mesh L a:=by
 filter_upwards[B.record p] with n hn
 have h:=cellErr (meshPos S) (B.rank p n)
 change gap (lat (mesh L a) ((S.patch n).siteIdx (B.z p n))) (B.rank p n)<_ at h
 rw[←hn,latAdd,add_comm] at h
 rw[←gapSubRight _ _ (lat (mesh L a) (B.base n)),add_sub_cancel_right] at h
 exact h
lemma rankLim(p:B.Nd):LimF (B.locRank p) U (𝓝 (B.u p)):=by
 let c:=lat (mesh L a) p
 let K:=2*mesh L a
 apply limCompact (isCompact_Icc (a:=(c.1-K,c.2-K)) (b:=(c.1+K,c.2+K)))
 filter_upwards[B.locBd p] with n hn
 change gap c (B.locRank p n)<K at hn
 have h₁:=abs_le.mp ((gapFst _ _).trans hn.le)
 have h₂:=abs_le.mp ((gapSnd _ _).trans hn.le)
 exact⟨⟨by linarith,by linarith⟩,
  ⟨by linarith,by linarith⟩⟩
lemma uCell(p:B.Nd):gap (lat (mesh L a) p) (B.u p)<=2*mesh L a:=
 le_of_tendsto (limGap constLim (B.rankLim p))
  ((B.locBd p).mono fun _ hn=>hn.le)
lemma disp(p q:B.Nd):LimF (fun n=>B.rank q n-B.rank p n) U (𝓝 (B.u q-B.u p)):=by simpa[locRank,subSubR] using(B.rankLim q).sub (B.rankLim p)
lemma distance(p q:B.Nd):
  LimF (fun n=>gap (B.rank p n) (B.rank q n)) U (𝓝 (gap (B.u p) (B.u q))):=by
 simpa[locRank,gapSubRight] using limGap (B.rankLim p) (B.rankLim q)
lemma sepd{p q:B.Nd} (h:p≠q):sep L a<=gap (B.u p) (B.u q):=by
 apply ge_of_tendsto (B.distance p q)
 filter_upwards[B.distinct h] with n hn
 exact(S.patch n).sepd (B.zMem p n) (B.zMem q n) hn
lemma rawClose(p q:B.Nd):
  LimF (fun n=>gap (B.raw p n) (B.raw q n)) U (𝓝 0):=by
 apply squeeze_zero (fun _=>gapNn _ _) _
  (((B.distance p q).const_mul 2).div_atTop S.sizes)
 intro n
 rw[le_div_iff₀ (S.sizePos n),mul_comm]
 exact(S.patch n).inverseLip _ _ ((S.patch n).horiz _ (B.zMem p n))
  ((S.patch n).horiz _ (B.zMem q n))
lemma flagUnique{i j:B.Inc}(h:∀ᶠ n in U,B.flag i n=B.flag j n):i=j:=by
 refine Prod.ext ((by
  by_contra hp
  obtain⟨n,hn,hn'⟩:=((h.mono fun _ hn=>congrArg Prod.fst hn).and (B.distinct hp)).exists
  exact hn' (congrArg Subtype.val hn))) ?_
 obtain⟨n,hn⟩:=h.exists
 exact congrArg (fun f:S.Flgs n=>f.2) hn
lemma capture(p:B.Nd) (s:Root S.Sites) {K:ℝ}
  (h:∀ᶠ n in U,gap (B.rank p n) ((S.patch n).rank ((S.patch n).loc (s n)))<=K):
  ∃q:B.Nd,∀ᶠ n in U,B.site q n=s n:=by
 let d:=fun n=>(S.patch n).siteIdx (s n)-(S.patch n).siteIdx (B.z p n)
 let t:=mesh L a
 have ht:=meshPos S
 have hd:∀ᶠ n in U,d n∈box (0,0) ⌈(K+4*t)/t⌉₊:=by
  filter_upwards[h] with n hn
  let P:=S.patch n
  let x:=B.rank p n
  let y:=P.rank (P.loc (s n))
  let i:=P.siteIdx (B.z p n)
  let j:=P.siteIdx (s n)
  have hx:gap (lat t i) x<2*t:=cellErr ht x
  have hy:gap (lat t j) y<2*t:=cellErr ht y
  have he:gap (lat t i) (lat t j)<=K+4*t:=by
   rw[gapComm] at hy
   change gap x y<=K at hn
   linarith only[hx,hy,hn,gapTriangle (lat t i) x (lat t j),
    gapTriangle x y (lat t j)]
  have hb:=memBox.mp (memBoxOfGap ht he)
  change j-i∈_
  rw[memBox]
  simp only[Prod.fst_sub,Prod.snd_sub]
  unfold t at hb ⊢
  omega
 obtain⟨q,hq⟩:=stabilize d hd
 have he:∀ᶠ n in U,S.key n (s n)=S.atIdx B.root (p.val+q) n:=by
  filter_upwards[hq,B.record p,B.occupied] with n hn hp ho
  have he:(S.patch n).siteIdx (s n)=B.base n+(p.val+q):=by
   change(S.patch n).siteIdx (s n)-(S.patch n).siteIdx (B.z p n)=q at hn
   rw[←add_assoc,hp,add_comm,←hn,sub_add_cancel]
  rw[Pchs.key,he,tileAdd,Pchs.atIdx,move,Pchs.pl,torusTr]
  exact congrArg (·+tile (S.radius n) (p.val+q)) ho
 have ha:S.active (S.atIdx B.root (p.val+q)):=by
  filter_upwards[he] with n hn
  rw[←hn]
  exact S.occupiedKey _ _
 refine⟨⟨p.val+q,ha⟩,?_⟩
 filter_upwards[he] with n hn
 change S.read n (S.atIdx B.root (p.val+q) n)=s n
 rw[←hn,S.readKey]
lemma captureFlag(p:B.Nd) (f:Root S.Flgs) {K:ℝ}
  (h:∀ᶠ n in U,gap (B.rank p n) ((S.patch n).flagRank (f n))<=K):
  ∃j:B.Inc,∀ᶠ n in U,B.flag j n=f n:=by
 let⟨q,hq⟩:=B.capture p (fun n=>(f n).1) h
 let⟨i,hi⟩:=stabilize (fun n=>(f n).2) (.of_forall fun _=>mem_univ _)
 exact⟨(q,i),(hq.and hi).mono fun _ hn=>Prod.ext hn.1 hn.2.symm⟩
end Rtd
end
end
namespace Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
def labAt(i:B.Inc)(n:ℕ):=lab (B.flag i n)
def same(i j:B.Inc):Prop:=∀ᶠ n in U,B.labAt i n=B.labAt j n
def labSetoid:Setoid B.Inc where
 r:=B.same
 iseqv:=⟨fun _=>.of_forall fun _=>rfl,
  fun h=>h.mono fun _ hn=>hn.symm,
  fun h h'=>(h.and h').mono fun _ hn=>hn.1.trans hn.2⟩
abbrev Car:=Quotient B.labSetoid
def carrier(i:B.Inc):B.Car:=Quotient.mk B.labSetoid i
def rAt(s:B.Nd)(r:F3):B.Car:=B.carrier (s,r)
def rep(l:B.Car):B.Inc:=l.out
def role(l:B.Car):=(B.rep l).2
def labSeq(l:B.Car):=B.labAt (B.rep l)
def slp(l:B.Car):ℝ:=here (B.flag (B.rep l)) S.slp
lemma carRep(l:B.Car):B.carrier (B.rep l)=l:=Quotient.out_eq _
lemma sameIff{i j:B.Inc}:B.same i j↔B.carrier i=B.carrier j:=(@Quotient.eq _ B.labSetoid i j).symm
lemma labRealized(i:B.Inc):∀ᶠ n in U,B.labAt i n=B.labSeq (B.carrier i) n:=B.sameIff.mpr (B.carRep _).symm
lemma labDistinct{l k:B.Car}(h:l≠k):
  ∀ᶠ n in U,B.labSeq l n≠B.labSeq k n:=by
 apply Ultrafilter.eventually_not.mpr
 intro he
 exact h ((B.carRep l).symm.trans ((B.sameIff.mp he).trans (B.carRep k)))
lemma labMem(l:B.Car)(n):B.labSeq l n∈(S.patch n).labels:=(S.patch n).flag_label _
lemma slLim(i:B.Inc):
  LimF (smp (B.flag i) S.slp) U (𝓝 (B.slp (B.carrier i))):=by
 let j:=B.rep (B.carrier i)
 have hlim:LimF (fun n=>|S.slp n (B.flag i n)-S.slp n (B.flag j n)|)
   U (𝓝 0):=by
  have hh:=(B.rawClose j.1 i.1).const_mul L
  rw[mul_zero] at hh
  apply squeeze_zero' (.of_forall fun _=>absNN _) _ hh
  filter_upwards[(B.labRealized i)] with n hn
  let P:=S.patch n
  change B.labAt i n=B.labAt j n at hn
  change |P.slp (B.labAt i n) _-P.slp (B.labAt j n) _|<=_
  rw[hn]
  apply(P.slope_lip _ (P.flag_label (B.flag j n)) _ _
   (P.flagBd (B.flag j n)) (P.flagBd (B.flag i n))).trans
  exact mulLeL (gapFst (B.raw j.1 n) (B.raw i.1 n)) P.LPos.le
 change LimF _ _ (𝓝 (here (B.flag j) S.slp))
 rw[←(sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique
  ((S.slBd.smpLim (B.flag i)).sub (S.slBd.smpLim (B.flag j))).abs hlim)))]
 exact S.slBd.smpLim (B.flag i)
lemma slBd(l:B.Car):|B.slp l|<=L:=S.slBd.hereLe _
lemma cross{i j:B.Inc}(h:i.2≠j.2):
  a<=|B.slp (B.carrier i)-B.slp (B.carrier j)|:=by
 apply ge_of_tendsto ((B.slLim i).sub (B.slLim j)).abs
 exact .of_forall fun n=>(S.patch n).transverse _ (B.zMem _ n) _ (B.zMem _ n) _ _ h
lemma sameRole{i j:B.Inc}(h:B.carrier i=B.carrier j):i.2=j.2:=by
 by_contra he
 have hs:=B.cross he
 rw[h,sub_self,abs_zero] at hs
 exact(S.patch 0).pos.not_ge hs
lemma roleAt(p:B.Nd)(r:F3):B.role (B.rAt p r)=r:=B.sameRole (B.carRep _)
lemma role_inj(p:B.Nd):Inj (B.rAt p):=fun r s h=>B.sameRole (i:=(p,r)) (j:=(p,s)) h
lemma labSl(p:B.Nd) (r:F3):
  LimF (fun n=>(S.patch n).slp (B.labSeq (B.rAt p r) n) (B.raw p n).1)
   U (𝓝 (B.slp (B.rAt p r))):=by
 apply(B.slLim (p,r)).congr'
 filter_upwards[B.labRealized (p,r)] with n hn
 exact congrArg (fun l=>(S.patch n).slp l (B.raw p n).1) hn
def inc(l:B.Car)(p:B.Nd):Prop:=∃i:F3,B.rAt p i=l
lemma incAt(p:B.Nd)(i:F3):B.inc (B.rAt p i) p:=⟨i,rfl⟩
lemma incRep(l:B.Car):B.inc l (B.rep l).1:=⟨(B.rep l).2,B.carRep l⟩
lemma incRole{l:B.Car}{p:B.Nd}(h:B.inc l p):
  B.rAt p (B.role l)=l:=by
 obtain⟨i,rfl⟩:=h
 rw[B.roleAt]
lemma finInc{l:B.Car} {p:B.Nd} (h:B.inc l p):
  ∀ᶠ n in U,(S.patch n).graph (B.labSeq l n) (B.raw p n).1=(B.raw p n).2:=by
 obtain⟨i,rfl⟩:=h
 filter_upwards[B.labRealized (p,i)] with n hn
 change B.labAt (p,i) n=B.labSeq (B.rAt p i) n at hn
 rw[←hn]
 exact((S.patch n).thru _ (B.zMem p n) i).2
lemma pairCap{l k:B.Car} (hne:l≠k) (T:Fset B.Nd)
  (hT:∀p∈T,B.inc l p∧B.inc k p):T.card<=2:=by
 have h:∀ᶠ n in U,∀p∈(T:Set B.Nd),
   (S.patch n).graph (B.labSeq l n) (B.raw p n).1=(B.raw p n).2 ∧
   (S.patch n).graph (B.labSeq k n) (B.raw p n).1=(B.raw p n).2:=by
  exact(eventually_all_finite T.finite_toSet).mpr fun p hp =>
   (B.finInc (hT p hp).1).and (B.finInc (hT p hp).2)
 obtain⟨n,hn,hd,he⟩:=(h.and ((B.labDistinct hne).and ((show ∀ᶠ n in U,Set.InjOn (fun p=>B.z p n) ↑T from by
  have he:∀ᶠ n in U,∀p∈(T:Set B.Nd),∀q∈(T:Set B.Nd),
    p≠q->B.z p n≠B.z q n:=by
   refine(eventually_all_finite T.finite_toSet).mpr fun p _ =>
    (eventually_all_finite T.finite_toSet).mpr fun q _=>?_
   by_cases h:p=q
   ·exact .of_forall fun _ h'=>(h' h).elim
   ·exact(B.distinct h).mono fun _ hn _=>hn
  exact he.mono fun _ hn p hp q hq h=>by_contra (fun he'=>hn p hp q hq he' h))))).exists
 let x:=fun p=>(B.raw p n).1
 have hx:Set.InjOn x ↑T:=by
  intro p hp q hq h'
  have hh:=(hn p hp).1
  change(B.raw p n).1=(B.raw q n).1 at h'
  rw[h',(hn q hq).1] at hh
  exact he hp hq ((S.patch n).inj (B.zMem p n) (B.zMem q n) (Prod.ext h' hh.symm))
 rw[←card_image_of_injOn hx]
 apply(S.patch n).pair _ (B.labMem l n) _ (B.labMem k n) hd
 intro y hy
 obtain⟨p,hp,rfl⟩:=inImg.mp hy
 exact⟨(S.patch n).horiz _ (B.zMem p n),(hn p hp).1.trans (hn p hp).2.symm⟩
end Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}
namespace Pchs
variable(S)
def traversable(f:Root S.Flgs):Prop:=LimF (smp f S.length) U (𝓝 (here f S.length)) ∧
 LimF (smp (move (inv S.shift) f) S.length) U
  (𝓝 (here (move (inv S.shift) f) S.length)) ∧
 ∀ᶠ n in U,f n∉(S.patch n).closing
lemma lengths:∀n,mass S.length n<=budget L δ:=by
 intro n
 have he:mass S.length n=mean S.length n:=
  expect_congr rfl fun x _=>absOfNN ((gapNn _ _))
 exact he.le.trans (S.cost_bound n)
lemma typWalk:Typ S.traversable:=by
 have h:=Typ.finite (.of_forall S.lengths)
 exact h.and ((h.move (inv S.shift)).and (Typ.rare (by
  have ht:=S.sizes.const_div_atTop (1/δ)
  apply squeeze_zero (fun _=>freqNn _) _ ht
  intro n
  let P:=S.patch n
  have hδ:=S.positive
  have hn:=S.sizePos n
  rw[freq,expect_eq_sum_div_card,card_univ,show(1:ℝ)/δ/(S.patch n).n=1/(δ*(S.patch n).n) by ring,
   div_le_div_iff₀ (S.flgsPos n) (by positivity)]
  have he:(∑ f:S.Flgs n,gate (f∈P.closing))=(P.closing.card:ℝ):=by
   calc
    _=∑ f:S.Flgs n,if f∈P.closing then (1:ℝ) else 0:=by
     apply sumExt rfl
     intro f _
     by_cases h:f∈P.closing
     ·rw[gateOf h,if_pos h]
     ·rw[gateOfNot h,if_neg h]
    _=_:=by rw[←sum_filter];simp
  rw[he]
  have hc:(P.closing.card:ℝ)<=P.n:=Nat.cast_le.mpr P.closingBd
  have h:=mulLeR hc (mul_pos hδ hn).le
  exact h.trans (by linarith only[S.flgsDns n]))))
end Pchs
namespace Rtd
variable(B:Rtd S)
structure Rte where
 next:Equiv.Perm B.Inc
 follows:∀i,∀ᶠ n in U,B.flag (next i) n=S.shift n (B.flag i n)
 internal:∀i,∀ᶠ n in U,B.flag i n∉(S.patch n).closing
lemma route(h:∀i,S.traversable (B.flag i)):Nonempty B.Rte:=by
 have hs (i:B.Inc):∃j,∀ᶠ n in U,B.flag j n=S.shift n (B.flag i n):=by
  exact B.captureFlag i.1 _ (((limOrder.mp ((h i).1)).2 _ (lt_add_one _)).mono fun _ hn=>hn.le)
 have ht (i:B.Inc):∃j,∀ᶠ n in U,B.flag j n=(S.shift n)⁻¹ (B.flag i n):=by
  apply B.captureFlag i.1 _ (K:=here (move (inv S.shift) (B.flag i)) S.length+1)
  filter_upwards[((limOrder.mp ((h i).2.1)).2 _ (lt_add_one _))] with n hn
  let j:=(S.shift n)⁻¹ (B.flag i n)
  change gap ((S.patch n).flagRank j) ((S.patch n).flagRank (S.shift n j))<_ at hn
  have hj:S.shift n j=B.flag i n:=by
   unfold j
   rw[←Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply]
  rw[hj,gapComm] at hn
  exact hn.le
 choose s hs' using hs
 choose t ht' using ht
 have hst (i):s (t i)=i:=by
  apply B.flagUnique
  filter_upwards[hs' (t i),ht' i] with n hn hn'
  rw[hn,hn',←Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply]
 have hts (i):t (s i)=i:=by
  apply B.flagUnique
  filter_upwards[ht' (s i),hs' i] with n hn hn'
  rw[hn,hn',←Equiv.Perm.mul_apply,inv_mul_cancel,Equiv.Perm.one_apply]
 exact⟨⟨⟨s,t,hts,hst⟩,hs',fun i=>(h i).2.2⟩⟩
namespace Rte
variable{B}(R:B.Rte)
lemma followsInv(i:B.Inc):
  ∀ᶠ n in U,B.flag (R.next⁻¹ i) n=(S.shift n)⁻¹ (B.flag i n):=by
 filter_upwards[R.follows (R.next⁻¹ i)] with n hn
 rw[←Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply] at hn
 rw[hn,←Equiv.Perm.mul_apply,inv_mul_cancel,Equiv.Perm.one_apply]
lemma followsPow(i:B.Inc) (k:ℕ):
  ∀ᶠ n in U,B.flag ((R.next^k) i) n=(S.shift n^k) (B.flag i n):=by
 induction k with
 | zero=>simp
 | succ k ih =>
  filter_upwards[ih,R.follows ((R.next^k) i)] with n hn hn'
  rw[pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hn',hn]
lemma followsZpow(i:B.Inc) (k:ℤ):
  ∀ᶠ n in U,B.flag ((R.next^k) i) n=(S.shift n^k) (B.flag i n):=by
 induction k using Int.induction_on generalizing i with
 | zero=>simp
 | succ k ih =>
  filter_upwards[ih (R.next i),R.follows i] with n hn hn'
  rw[zpow_add_one,zpow_add_one,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hn,hn']
 | pred k ih =>
  filter_upwards[ih (R.next⁻¹ i),R.followsInv i] with n hn hn'
  rw[zpow_sub_one,zpow_sub_one,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hn,hn']
lemma carNext(i:B.Inc):B.carrier (R.next i)=B.carrier i:=by
 apply B.sameIff.mp
 filter_upwards[R.follows i] with n hn
 unfold labAt
 rw[hn]
 exact(S.patch n).succLab _
lemma carZpow(i:B.Inc)(k:ℤ):B.carrier ((R.next^k) i)=B.carrier i:=by induction k using Int.induction_on generalizing i with
 | zero=>simp
 | succ k ih =>
  rw[zpow_add_one,Equiv.Perm.mul_apply,ih,R.carNext]
 | pred k ih =>
  have h:=R.carNext (R.next⁻¹ i)
  rw[←Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply] at h
  rw[zpow_sub_one,Equiv.Perm.mul_apply,ih,←h]
include R in
lemma forwardReaches{i j:B.Inc} (he:B.carrier i=B.carrier j)
  (ho:∀ᶠ n in U,(S.patch n).ord (B.flag i n)<=(S.patch n).ord (B.flag j n)):
  ∃k:ℕ,(R.next^k) i=j:=by
 let d:=fun n=>(S.patch n).ord (B.flag j n)-(S.patch n).ord (B.flag i n)
 let c:=L+2*L*(L+1)
 have hc:0<=c:=by unfold c;have:=(S.patch 0).LPos;positivity
 let K:=⌈c*(gap (B.u i.1) (B.u j.1)+1)/sep L a⌉₊
 have hs:=B.sameIff.mpr he
 have hd:∀ᶠ n in U,d n∈Finset.Iic K:=by
  filter_upwards[hs,(limOrder.mp (B.distance i.1 j.1)).2 _ (lt_add_one _)] with n hn hn'
  apply Finset.mem_Iic.mpr
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  rw[le_div_iff₀ (S.patch n).sepPos]
  exact((S.patch n).ordBd (f:=B.flag i n) (g:=B.flag j n) hn).trans
   (mulLeL hn'.le hc)
 obtain⟨k,hk⟩:=stabilize d hd
 refine⟨k,B.flagUnique ?_⟩
 filter_upwards[hs,ho,hk,R.followsPow i k] with n hn ho' hk' hf
 rw[hf,←hk']
 exact((S.patch n).walkTo (f:=B.flag i n) (g:=B.flag j n) hn ho').1
lemma sameOrbit{i j:B.Inc}(he:B.carrier i=B.carrier j):
  ∃k:ℤ,(R.next^k) i=j:=by
 have h:∀ᶠ n in U,(S.patch n).ord (B.flag i n)<=(S.patch n).ord (B.flag j n) ∨
   (S.patch n).ord (B.flag j n)<=(S.patch n).ord (B.flag i n):=
  .of_forall fun _=>le_total _ _
 rcases Ultrafilter.eventually_or.mp h with h | h
 ·let⟨k,hk⟩:=R.forwardReaches he h
  exact⟨k,by rw[zpow_natCast,hk]⟩
 ·let⟨k,hk⟩:=R.forwardReaches he.symm h
  exact⟨-k,by
   rw[zpow_neg,zpow_natCast,←hk,←Equiv.Perm.mul_apply,inv_mul_cancel,
    Equiv.Perm.one_apply]⟩
lemma constOnCar{α:Type*}(v:B.Inc->α)
  (h:∀i,v (R.next i)=v i){i j:B.Inc}(he:B.carrier i=B.carrier j):
  v i=v j:=by
 obtain⟨k,rfl⟩:=R.sameOrbit he
 clear he
 induction k using Int.induction_on generalizing i with
 | zero=>simp
 | succ k ih =>
  rw[zpow_add_one,Equiv.Perm.mul_apply,←ih,h]
 | pred k ih =>
  have hh:=h (R.next⁻¹ i)
  rw[←Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply] at hh
  rw[zpow_sub_one,Equiv.Perm.mul_apply,←ih,←hh]
lemma directed(i:B.Inc):
  sep L a<=(B.u (R.next i).1).1-(B.u i.1).1+B.slp (B.carrier i) *
   ((B.u (R.next i).1).2-(B.u i.1).2):=by
 let j:=R.next i
 apply ge_of_tendsto (((B.disp i.1 j.1).fst_nhds).add ((B.slLim i).mul ((B.disp i.1 j.1).snd_nhds)))
 filter_upwards[R.follows i,R.internal i] with n hn hn'
 let P:=S.patch n
 let f:=B.flag i n
 have hl:lab f=lab (B.flag j n):=by
  rw[show B.flag j n=P.succFlag f from hn]
  exact(P.succLab f).symm
 have key:=P.directedStep hl (by
  rw[show B.flag j n=P.succFlag f from hn]
  exact P.nextLt hn')
 have ej:B.rank j.1 n=P.flagRank (B.flag j n):=rfl
 have ei:B.rank i.1 n=P.flagRank f:=rfl
 have es:smp (B.flag i) S.slp n=P.slp (lab f) (P.absX f):=rfl
 rw[ej,ei,es,Prod.fst_sub,Prod.snd_sub]
 exact key
def phase(B:Rtd S)(i:B.Inc):ℝ:=(B.u i.1).1+B.slp (B.carrier i)*(B.u i.1).2
lemma phaseStep(i:B.Inc):phase B i+sep L a<=phase B (R.next i):=by
 unfold phase
 rw[R.carNext]
 linarith[R.directed i]
lemma phasePow(i:B.Inc)(k:ℕ):phase B i+k*sep L a<=phase B ((R.next^k) i):=by induction k with
 | zero=>simp
 | succ k ih =>
  rw[pow_succ',Equiv.Perm.mul_apply,Nat.cast_succ]
  linarith[ih,R.phaseStep ((R.next^k) i)]
lemma phaseSep(i:B.Inc) (k l:ℤ) (h:k<=l):
  phase B ((R.next^k) i)+(l-k:ℤ)*sep L a<=phase B ((R.next^l) i):=by
 let d:=(l-k).toNat
 have hd:=Int.toNat_of_nonneg (sub_nonneg.mpr h)
 have he:(R.next^d) ((R.next^k) i)=(R.next^l) i:=by
  rw[←zpow_natCast,←Equiv.Perm.mul_apply,←zpow_add,hd,sub_add_cancel]
 have hh:=R.phasePow ((R.next^k) i) d
 rw[he] at hh
 rw[←hd,Int.cast_natCast]
 exact hh
lemma orbitInj(i:B.Inc):
  Inj (fun k:ℤ=>(R.next^k) i):=by
 have hlt:StrictMono (fun k:ℤ=>phase B ((R.next^k) i)):=by
  intro k l hkl
  exact(lt_add_of_pos_right _ (mul_pos (by exact_mod_cast sub_pos.mpr hkl) (S.patch 0).sepPos)).trans_le (R.phaseSep i k l hkl.le)
 exact fun _ _ he=>hlt.injective (congrArg (phase B) he)
lemma siteInj(i:B.Inc):
  Inj (fun k:ℤ=>((R.next^k) i).1):=by
 intro k l he
 exact R.orbitInj i
  (Prod.ext he (B.sameRole ((R.carZpow i k).trans (R.carZpow i l).symm)))
lemma phaseGap{i j:B.Inc} (he:B.carrier i=B.carrier j):
  |phase B j-phase B i|<=L*gap (B.u i.1) (B.u j.1):=by
 unfold phase
 rw[←he,add_sub_add_comm,←mul_sub]
 apply(abs_add_le _ _).trans
 rw[abs_mul,gap,mul_add]
 exact add_le_add (le_mul_of_one_le_left (absNN _) ((S.patch 0).one_le))
  (mulLeR (B.slBd _) (absNN _))
lemma travel(i:B.Inc) (k l:ℤ):
  |((l-k:ℤ):ℝ)| * sep L a <=
   L * gap (B.u ((R.next ^ k) i).1) (B.u ((R.next ^ l) i).1):=by
 apply le_trans _ (phaseGap ((R.carZpow i k).trans (R.carZpow i l).symm))
 rcases le_total k l with h | h
 ·rw[absOfNN (by exact_mod_cast sub_nonneg.mpr h:0<=((l-k:ℤ):ℝ))]
  apply le_trans _ (le_abs_self _)
  linarith[R.phaseSep i k l h]
 ·rw[abs_of_nonpos (by exact_mod_cast sub_nonpos.mpr h:((l-k:ℤ):ℝ)<=0)]
  apply le_trans _ (neg_le_abs _)
  have hh:=R.phaseSep i l k h
  rw[Int.cast_sub] at hh ⊢
  linarith[hh]
end Rte
end Rtd
end RC.FR
section
section
namespace RC.FR
open Arrays
namespace Arrays
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)]{π:Perms Ω}
def Settled(π:Perms Ω)(v:Vals Ω)(r:Root Ω):Prop:=LimF (smp r v) U (𝓝 (here r v)) ∧
 LimF (fun n=>v n (π n (r n))-v n (r n)) U (𝓝 0)
lemma Inv.settled{v:Vals Ω}(h:Inv π v){M:ℝ}
  (hv:∀n,mass v n<=M):Typ (Settled π v):=(Typ.finite (.of_forall hv)).and (Near.typ h)
lemma Inv.settledBdd{v:Vals Ω}(h:Inv π v){M:ℝ}
  (hv:Bdd v M):Typ (Settled π v):=(Typ.of_forall hv.smpLim).and (Near.typ h)
lemma gateLim(P:ℕ->Prop):
  LimF (fun n=>gate (P n)) U (𝓝 (gate (∀ᶠ n in U,P n))):=by
 by_cases hp:∀ᶠ n in U,P n
 ·rw[gateOf hp]
  exact constLim.congr' (hp.mono fun _ hn=>(gateOf hn).symm)
 ·rw[gateOfNot hp]
  exact constLim.congr'
   ((Ultrafilter.eventually_not.mpr hp).mono fun _ hn=>(gateOfNot hn).symm)
lemma gateInj{p q:Prop}(h:gate p=gate q):p↔q:=by by_cases hp:p <;> by_cases hq:q <;> simp[gate,hp,hq] at h ⊢
end Arrays
variable{L a δ:ℝ}{S:Pchs L a δ}
namespace Pchs.Data
variable(D:S.Data)
structure GoodAt(r:Root S.Flgs):Prop where
 walk:S.traversable r
 w:Settled S.shift D.w r
 z:Settled S.shift D.z r
 p:Settled S.shift D.keep.p r
 live:Settled S.shift (light D.keep.mask) r
 xp:Long (forwardSl S.shift S.first) D.w r
 xm:Long (backwardSl S.shift S.first) D.w r
 yp:Long (forwardSl S.shift S.second) D.z r
 ym:Long (backwardSl S.shift S.second) D.z r
 cp:Long (shifts S.shift D.marked) D.keep.p r
 cm:Long (fun j=>act (inv S.shift) (shifts (inv S.shift) D.marked j)) D.keep.p r
lemma typGood:Typ D.GoodAt:=by
 apply(S.typWalk.and ((((D.spdX.constant.settled D.meanX).and (D.spdY.constant.settled D.meanY)).and ((D.keep.constant.settledBdd D.keep.bdd).and (Inv.settledBdd D.keep.stable (lightBdd _)))).and ((((D.spdX.plus.typ.and D.spdX.minus.typ)).and ((D.spdY.plus.typ.and D.spdY.minus.typ))).and ((D.cntForward.typ.and D.cntBackward.typ))))).mono
 rintro r ⟨h₁,⟨⟨h₂,h₃⟩,h₄,h₅⟩,⟨⟨h₆,h₇⟩,h₈,h₉⟩,h₁₀,h₁₁⟩
 exact⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩
end Pchs.Data
namespace Rtd
variable(B:Rtd S)(D:S.Data)
def value(v:Vals S.Flgs)(l:B.Car):=here (B.flag (B.rep l)) v
def wx(l:B.Car):=B.value D.w l
def wy(l:B.Car):=B.value D.z l
def vel(l:B.Car):=(B.wx D l,B.wy D l)
def rate(l:B.Car):=B.value D.keep.p l
def live(l:B.Car):=∀ᶠ n in U,D.keep.mask n (B.flag (B.rep l) n)
def sel(p:B.Nd):=∀ᶠ n in U,D.sel n (B.site p n)
structure Good:Prop where
 all:∀i,D.GoodAt (B.flag i)
 origin:B.sel D B.center
lemma Good.rte{B:Rtd S}{D:S.Data}(h:B.Good D):Nonempty B.Rte:=B.route (fun i=>(h.all i).walk)
lemma genEx(D:S.Data){P:Root S.Cls->Prop}(hp:Typ P):
  ∃B:Rtd S,B.Good D∧P B.root:=by
 obtain⟨r,⟨hr,hg⟩,ha,hc⟩:=D.root (hp.and (S.typEachFlag D.typGood))
 let B:Rtd S:=⟨r,ha⟩
 refine⟨B,⟨fun i=>hg i.1.val i.1.2 i.2,?_⟩,hr⟩
 have he:B.site B.center=fun n=>S.read n (r n):=by
  funext n
  change S.read n (S.pl.tr (0,0) n (r n))=_
  rw[S.pl.translate_zero,Equiv.Perm.one_apply]
 rw[sel,he]
 exact hc
lemma value_const{v:Vals S.Flgs}(R:B.Rte)
  (h:∀i,Settled S.shift v (B.flag i))(i:B.Inc):
  here (B.flag i) v=B.value v (B.carrier i):=by
 let V:=fun j=>here (B.flag j) v
 have he (j):V (R.next j)=V j:=by
  apply sub_eq_zero.mp
  apply limUniqEv (((h (R.next j)).1.sub (h j).1)) ((h j).2)
  filter_upwards[R.follows j] with n hn
  simp[smp,hn]
 exact R.constOnCar V he (B.carRep _).symm
lemma liveGate(l:B.Car):gate (B.live D l)=B.value (light D.keep.mask) l:=(Filter.Tendsto.limUnder_eq (gateLim (fun n=>D.keep.mask n (B.flag (B.rep l) n)))).symm
namespace Good
variable{B D}(h:B.Good D)
include h
lemma wxLim(i:B.Inc):
  LimF (smp (B.flag i) D.w) U (𝓝 (B.wx D (B.carrier i))):=by
 obtain⟨R⟩:=h.rte
 rw[wx,←B.value_const R (fun j=>(h.all j).w) i]
 exact(h.all i).w.1
lemma wyLim(i:B.Inc):
  LimF (smp (B.flag i) D.z) U (𝓝 (B.wy D (B.carrier i))):=by
 obtain⟨R⟩:=h.rte
 rw[wy,←B.value_const R (fun j=>(h.all j).z) i]
 exact(h.all i).z.1
lemma rtLim(i:B.Inc):
  LimF (smp (B.flag i) D.keep.p) U (𝓝 (B.rate D (B.carrier i))):=by
 obtain⟨R⟩:=h.rte
 rw[rate,←B.value_const R (fun j=>(h.all j).p) i]
 exact(h.all i).p.1
lemma liveIff(i:B.Inc):
  B.live D (B.carrier i)↔∀ᶠ n in U,D.keep.mask n (B.flag i n):=by
 obtain⟨R⟩:=h.rte
 apply gateInj
 rw[B.liveGate,←B.value_const R (fun j=>(h.all j).live) i]
 exact(gateLim (fun n=>D.keep.mask n (B.flag i n))).limUnder_eq
lemma selLive{p:B.Nd}(hp:B.sel D p)(r:F3):B.live D (B.rAt p r):=(h.liveIff (p,r)).mpr (hp.mono fun _ hn=>hn r)
lemma liveRt{l:B.Car}(hl:B.live D l):
  Pchs.thresh L δ*(1+|B.wx D l|+|B.wy D l|)<=B.rate D l:=by
 let i:=B.rep l
 apply le_of_tendsto_of_tendsto (((((h.all i).w.1).abs.const_add 1).add ((h.all i).z.1).abs).const_mul _) ((h.all i).p.1)
 exact hl.mono fun n hn=>D.keep.lo n _ hn
lemma liveBd{l:B.Car}(hl:B.live D l):
  1+|B.wx D l|+|B.wy D l|<=1/Pchs.thresh L δ:=by
 rw[le_div_iff₀ S.threshPos,mul_comm]
 exact(h.liveRt hl).trans ((le_abs_self _).trans ((D.keep.bdd.hereLe _)))
end Good
end Rtd
end RC.FR
end
end
namespace RC.FR
open Arrays
lemma Arrays.Long.transfer{Ω:ℕ->Type*}{F:ℕ->Vals Ω}{g:Vals Ω}{r:Root Ω}
  {a:ℕ->ℝ}{c:ℝ}(h:Long F g r)
  (hf:∀j,LimF (smp r (F j)) U (𝓝 (a j)))(hg:LimF (smp r g) U (𝓝 c)):
  LimF a atTop (𝓝 c):=by
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 filter_upwards[h _ (half_pos hε)] with j hj
 rw[Real.dist_eq]
 exact(le_of_tendsto ((hf j).sub hg).abs (hj.mono fun _ hn=>hn.le)).trans_lt (half_lt_self hε)
namespace Rtd.Rte
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}{D:S.Data}(R:B.Rte)
def pt(i:B.Inc)(k:ℤ):B.Nd:=((R.next^k) i).1
def atStep(i:B.Inc)(k:ℤ):R2:=B.u (R.pt i k)
def slAt(i:B.Inc)(k:ℤ):R2:=(((R.atStep i k).1-(B.u i.1).1)/k,((R.atStep i k).2-(B.u i.1).2)/k)
def cntPlus(D:S.Data)(i:B.Inc)(k:ℕ):ℝ:=𝔼 j∈range k,gate (B.sel D (R.pt i j))
def cntMinus(D:S.Data)(i:B.Inc)(k:ℕ):ℝ:=𝔼 j∈range k,gate (B.sel D (R.pt i (-(j:ℤ)-1)))
lemma ptZero(i:B.Inc):R.pt i 0=i.1:=by simp[pt]
lemma ptLab(i:B.Inc)(k:ℤ):
  B.rAt (R.pt i k) i.2=B.carrier i:=by
 have he:=R.carZpow i k
 unfold pt rAt
 rw[←(B.sameRole he),Prod.mk.eta]
 exact he
lemma forwardLim(i:B.Inc)(k:ℕ):
  LimF (fun n=>(forwardSl S.shift S.first k n (B.flag i n),
   forwardSl S.shift S.second k n (B.flag i n))) U (𝓝 (R.slAt i k)):=by
 have hd:=B.disp i.1 (R.pt i k)
 apply((hd.fst_nhds.div_const k).prodMk_nhds
  (hd.snd_nhds.div_const k)).congr'
 filter_upwards[R.followsZpow i k] with n hn
 rw[zpow_natCast (S.shift n)] at hn
 simp only[forwardSl,←hn]
 rfl
lemma backwardLim(i:B.Inc)(k:ℕ):
  LimF (fun n=>(backwardSl S.shift S.first k n (B.flag i n),
   backwardSl S.shift S.second k n (B.flag i n))) U (𝓝 (R.slAt i (-(k:ℤ)))):=by
 have hd:=B.disp (R.pt i (-k)) i.1
 unfold slAt atStep
 rw[Int.cast_neg,Int.cast_natCast,div_neg,div_neg,←neg_div,←neg_div,
  neg_sub,neg_sub]
 apply((hd.fst_nhds.div_const k).prodMk_nhds
  (hd.snd_nhds.div_const k)).congr'
 filter_upwards[R.followsZpow i (-k)] with n hn
 rw[zpow_neg (S.shift n),zpow_natCast (S.shift n),←inv_pow (S.shift n)] at hn
 simp only[backwardSl,←hn]
 rfl
lemma mksLim(D:S.Data) (i:B.Inc) (k:ℤ):
  LimF (fun n=>D.marked n ((S.shift n^k) (B.flag i n))) U
   (𝓝 (gate (B.sel D (R.pt i k)))):=by
 apply((gateLim (fun n=>D.sel n (B.site (R.pt i k) n)))).congr'
 filter_upwards[R.followsZpow i k] with n hn
 rw[←hn]
 rfl
lemma cntPlusLim(D:S.Data) (i:B.Inc) (k:ℕ):
  LimF (smp (B.flag i) (shifts S.shift D.marked k)) U (𝓝 (R.cntPlus D i k)):=by
 change LimF (fun n=>𝔼 j∈range k,D.marked n ((S.shift n^j) (B.flag i n))) _ _
 apply tendstoAvg
 intro j
 simpa using R.mksLim D i j
lemma cntMinusLim(D:S.Data) (i:B.Inc) (k:ℕ):
  LimF (smp (B.flag i) (act (inv S.shift) (shifts (inv S.shift) D.marked k))) U
   (𝓝 (R.cntMinus D i k)):=by
 change LimF (fun n=>𝔼 j∈range k,
  D.marked n (((S.shift n)⁻¹^j) ((S.shift n)⁻¹ (B.flag i n)))) _ _
 apply tendstoAvg
 intro j
 simpa[zpow_sub_one,zpow_neg,zpow_natCast,inv_pow,Equiv.Perm.mul_apply] using
  R.mksLim D i (-j-1)
lemma motionPlus(h:B.Good D) (i:B.Inc):
  LimF (fun k:ℕ=>R.slAt i k) atTop (𝓝 (B.vel D (B.carrier i))):=by
 exact ((h.all i).xp.transfer (fun j=>(R.forwardLim i j).fst_nhds) (h.wxLim i)).prodMk_nhds ((h.all i).yp.transfer (fun j=>(R.forwardLim i j).snd_nhds) (h.wyLim i))
include R in
lemma velProj(h:B.Good D)(l:B.Car):
  sep L a<=B.wx D l+B.slp l*B.wy D l:=by
 let i:=B.rep l
 have hm:=R.motionPlus h i
 have he:B.carrier i=l:=B.carRep _
 rw[he] at hm
 apply ge_of_tendsto (hm.fst_nhds.add (hm.snd_nhds.const_mul (B.slp l)))
 filter_upwards[evGt 0] with k hk
 rw[←he]
 exact (by
  have hh:=R.phasePow i k
  have hc:=R.carZpow i k
  rw[zpow_natCast] at hc
  unfold phase at hh
  rw[hc] at hh
  unfold slAt atStep pt
  rw[Int.cast_natCast,zpow_natCast]
  simp only[←mul_div_assoc,←add_div]
  rw[le_div_iff₀ (by positivity:0<(k:ℝ))]
  linarith only[hh])
include R in
lemma velLo(h:B.Good D) (l:B.Car):
  sep L a<=L*(|B.wx D l|+|B.wy D l|):=by
 apply(R.velProj h l).trans
 rw[mul_add]
 apply add_le_add
 ·exact(le_abs_self _).trans (le_mul_of_one_le_left (absNN _) (S.patch 0).one_le)
 ·apply(le_abs_self _).trans
  rw[abs_mul]
  exact mulLeR (B.slBd _) (absNN _)
end Rtd.Rte
end RC.FR
section
section
namespace RC.FR
open Arrays
namespace Arrays
abbrev Tests(Ω:ℕ->Type*):=ℕ->ℕ->Mask Ω
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)]
def failures(T:Tests Ω)(j m k:ℕ):Mask Ω:=fun n x=>∃a:ℕ,m<=a∧a<=k∧¬T j a n x
def Valid(T:Tests Ω):Prop:=∀j:ℕ,∀δ:ℝ,0<δ->∃m:ℕ,∀k:ℕ,∀ᶠ n in U,freq (failures T j m k n)<=δ
structure Sched(T:Tests Ω) where
 start:ℕ->ℕ
 stop:ℕ->ℕ
 large:LimF stop U atTop
 rare:∀j,∀ᶠ n in U,freq (failures T j (start j) (stop n) n)<=(dyad j)^2
lemma Profile.valid{F:ℕ->Vals Ω}{g:Vals Ω}(h:Profile F g):
  Valid (fun j k n x=>|F k n x-g n x|<=dyad j):=by
 intro j δ hδ
 unfold failures
 simpa using h _ (dyadPos j) δ hδ
lemma Valid.and{A B:Tests Ω}(h:Valid A)(h':Valid B):
  Valid (fun j k n x=>A j k n x∧B j k n x):=by
 intro j δ hδ
 let⟨a,ha⟩:=h j _ (half_pos hδ)
 let⟨b,hb⟩:=h' j _ (half_pos hδ)
 refine⟨max a b,?_⟩
 intro k
 filter_upwards[ha k,hb k] with n hn hn'
 apply le_trans _ ((freqOr _ _).trans ((add_le_add hn hn').trans (by linarith)))
 apply freqMono
 rintro x ⟨l,hl,hl',hx⟩
 rcases not_and_or.mp hx with hx | hx
 ·exact .inl ⟨l,(max_le_iff.mp hl).1,hl',hx⟩
 ·exact .inr ⟨l,(max_le_iff.mp hl).2,hl',hx⟩
lemma Valid.sched{T:Tests Ω}(h:Valid T):Nonempty (Sched T):=by
 choose m hm using fun j=>h j _ (pow_pos (dyadPos j) 2)
 let p:=fun k n=>∀j≤k,freq (failures T j (m j) k n)≤(dyad j)^2
 have hp (k):∀ᶠ n in U,p k n:=
  (eventually_all_finite (Set.finite_Iic k)).mpr fun j _=>hm j k
 obtain⟨ν,hν,hv⟩:=slow p hp
 refine⟨⟨m,ν,hν,?_⟩⟩
 intro j
 filter_upwards[hv,hν.eventually (evGe j)] with n hn hj
 exact hn (ν n) le_rfl _ hj
lemma dyadLeOne(j:ℕ):dyad j<=1:=
 pow_le_one₀ (by norm_num) (by norm_num)
end Arrays
variable{L a δ:ℝ}{S:Pchs L a δ}
namespace Pchs.Data
variable(D:S.Data)
def tests:Tests S.Flgs:=fun j k n f =>
 (|forwardSl S.shift S.first k n f-D.w n f|<=dyad j ∧
  |backwardSl S.shift S.first k n f-D.w n f|<=dyad j) ∧
 (|forwardSl S.shift S.second k n f-D.z n f|<=dyad j ∧
  |backwardSl S.shift S.second k n f-D.z n f|<=dyad j) ∧
 (|shifts S.shift D.marked k n f-D.keep.p n f|<=dyad j ∧
  |act (inv S.shift) (shifts (inv S.shift) D.marked k) n f-D.keep.p n f|<=dyad j)
lemma testsValid:Valid D.tests:=(D.spdX.plus.valid.and D.spdX.minus.valid).and
  ((D.spdY.plus.valid.and D.spdY.minus.valid).and
   (D.cntForward.valid.and D.cntBackward.valid))
variable{D}(G:Sched D.tests)
def badFlgs(j:ℕ):Mask S.Flgs:=
 fun n=>failures D.tests j (G.start j) (G.stop n) n
def badSites(j:ℕ):Mask S.Sites:=fun n s=>∃i,badFlgs G j n (s,i)
def badCls(j:ℕ):Mask S.Cls:=S.liftMask (badSites G j)
lemma badBd(j:ℕ):∀ᶠ n in U,freq (badCls G j n)<=3*(dyad j)^2:=by
 filter_upwards[G.rare j] with n hn
 rw[badCls,S.freqLiftMask]
 apply(mul_le_of_le_one_left (freqNn _) (S.fracLe n)).trans
 apply le_trans _ (mulLeL hn (show(0:ℝ)<=3 by norm_num))
 let f:=fun x=>gate (badFlgs G j n x)
 change freq (badSites G j n)<=3*𝔼 x,f x
 rw[←roleSum f,freq,←S.roleExpect]
 apply expect_le_expect
 intro x _
 have hf (i:F3) (_:i∈univ):0<=f (x.1,i):=gateNn _
 by_cases h:badSites G j n x.1
 ·rw[gateOf h]
  obtain⟨i,hi⟩:=h
  exact(gateOf hi).ge.trans (single_le_sum hf (mem_univ i))
 ·rw[gateOfNot h]
  exact sum_nonneg hf
lemma typTail:
  Typ (fun r:Root S.Cls=>∀ᶠ j in atTop,∀ᶠ n in U,¬badCls G j n (r n)):=by
 apply Typ.tail (C:=3) (by norm_num)
 intro j
 filter_upwards[badBd G j] with n hn
 exact hn.trans (mulLeL
  (by rw[sq];exact mul_le_of_le_one_right (dyadPos j).le (dyadLeOne j)) (by norm_num))
end Pchs.Data
namespace Arrays
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)][∀n,Nonempty (Ω n)]
def obs(T:Pl Ω)(r:Root Ω)(A:Mask Ω)(p:Idx):Prop:=∀ᶠ n in U,A n (move (T.tr p) r n)
omit [∀n,FinT (Ω n)][∀n,Nonempty (Ω n)] in
lemma obsGate(T:Pl Ω)(r:Root Ω)(A:Mask Ω):
  T.field r (light A)=fun p=>gate (obs T r A p):=by
 funext p
 exact(gateLim (fun n=>A n (move (T.tr p) r n))).limUnder_eq
def Recurrent(T:Pl Ω)(r:Root Ω)(A:Mask Ω):Prop:=∃c:ℝ,Homog (fun p=>gate (obs T r A p)) c ∧
  ∀p:Idx,obs T r A p->0<c
lemma typMask(T:Pl Ω)(A:Mask Ω):Typ (fun r=>Recurrent T r A):=by
 obtain⟨g,hg⟩:=predict T (lightBdd A)
 apply(hg.posDensity (fun _ _=>gateNn _)).mono
 rintro r ⟨hr,hr'⟩
 rw[obsGate] at hr hr'
 exact⟨_,hr,fun p hp=>hr' p (zero_lt_one.trans_eq (gateOf hp).symm)⟩
lemma sparseMeans(T:Pl Ω) (A:ℕ ->Mask Ω) {C:ℝ} (hC:0 <= C)
  (h:∀j,∀ᶠ n in U,freq (A j n) <= C*(dyad j)^2):
  Typ (fun r => ∀ᶠ j in atTop,∃c:ℝ,|c| <= dyad j ∧
   Homog (fun p => gate (obs T r (A j) p)) c):=by
 choose g hg using fun j => predict T (lightBdd (A j))
 let E:=fun j n (x:Ω n) => dyad j < |g j n x|
 have he (j):∀ᶠ n in U,freq (E j n)<=(C+1) * dyad j:=by
  have hj:=dyadPos j
  filter_upwards[h j,(hg j).massBd (pow_pos hj 2)] with n hn hn'
  have hm:mass (light (A j)) n = freq (A j n):=
   expect_congr rfl fun _ _ => absOfNN (gateNn _)
  rw[hm] at hn'
  apply(freqMarkov hj (fun x => absNN (g j n x)) (fun _ hx => hx.le)).trans
  rw[div_le_iff₀ hj]
  change mass (g j) n <= _
  linarith
 have ht:=Typ.tail (A:=E) (C:=C+1) (by linarith) he
 apply(ht.and (Typ.nat (fun j=>(hg j).homog))).mono
 rintro r ⟨hr,hh⟩
 filter_upwards[hr] with j hj
 refine⟨here r (g j),?_,?_⟩
 ·exact le_of_tendsto ((hg j).output.smpLim r).abs
   (hj.mono fun _ hn => le_of_not_gt hn)
 ·rw[←obsGate]
  exact hh j
end Arrays
namespace Rtd
open Pchs.Data
variable(B:Rtd S){D:S.Data}(G:Sched D.tests)
def bad(j:ℕ)(p:Idx):Prop:=obs S.pl B.root (badCls G j) p
structure Accurate(R:B.Rte)(i:B.Inc)(j k:ℕ):Prop where
 xp:|(R.slAt i k).1-B.wx D (B.carrier i)|<=dyad j
 xm:|(R.slAt i (-(k:ℤ))).1-B.wx D (B.carrier i)|<=dyad j
 yp:|(R.slAt i k).2-B.wy D (B.carrier i)|<=dyad j
 ym:|(R.slAt i (-(k:ℤ))).2-B.wy D (B.carrier i)|<=dyad j
 cp:|R.cntPlus D i k-B.rate D (B.carrier i)|<=dyad j
 cm:|R.cntMinus D i k-B.rate D (B.carrier i)|<=dyad j
lemma accurate(h:B.Good D)(R:B.Rte){i:B.Inc}{j k:ℕ}
  (hn:¬B.bad G j i.1.val)(hk:G.start j<=k):B.Accurate (D:=D) R i j k:=by
 have ht:∀ᶠ n in U,D.tests j k n (B.flag i n):=by
  have hh:∀ᶠ n in U,¬badCls G j n (S.atIdx B.root i.1 n):=
   Ultrafilter.eventually_not.mpr hn
  filter_upwards[hh,i.1.2,G.large.eventually (evGe k)] with n hn ho hk'
  by_contra ht
  exact hn ⟨ho,i.2,k,hk,hk',ht⟩
 have hu:=R.forwardLim i k
 have hv:=R.backwardLim i k
 exact⟨le_of_tendsto (hu.fst_nhds.sub (h.wxLim i)).abs (ht.mono fun _ he=>he.1.1),
  le_of_tendsto (hv.fst_nhds.sub (h.wxLim i)).abs (ht.mono fun _ he=>he.1.2),
  le_of_tendsto (hu.snd_nhds.sub (h.wyLim i)).abs (ht.mono fun _ he=>he.2.1.1),
  le_of_tendsto (hv.snd_nhds.sub (h.wyLim i)).abs (ht.mono fun _ he=>he.2.1.2),
  le_of_tendsto ((R.cntPlusLim D i k).sub (h.rtLim i)).abs
   (ht.mono fun _ he=>he.2.2.1),
  le_of_tendsto ((R.cntMinusLim D i k).sub (h.rtLim i)).abs
   (ht.mono fun _ he=>he.2.2.2)⟩
end Rtd
end RC.FR
end
end
namespace RC.FR
open Arrays
section
section
abbrev Attrs:=F3->F3->ℝ
abbrev QAttrs:=F3->F3->ℚ
variable{L a δ:ℝ}{S:Pchs L a δ}{D:S.Data}
namespace Pchs.Data
variable(D)
def attrs(n:ℕ)(s:S.Sites n):Attrs:=fun i =>
 ![S.slp n (s,i),D.w n (s,i),D.z n (s,i)]
variable{D}(G:Sched D.tests)
def pattern(q:QAttrs)(k j:ℕ):Mask S.Cls:=S.liftMask (fun n s=>D.sel n s∧¬badSites G j n s ∧
  ∀i c,|D.attrs n s i c-(q i c:ℝ)|<dyad k)
end Pchs.Data
namespace Rtd
open Pchs.Data
variable(B:Rtd S)
def attr(D:S.Data)(p:B.Nd):Attrs:=fun i =>
 ![B.slp (B.rAt p i),B.wx D (B.rAt p i),B.wy D (B.rAt p i)]
lemma Good.attrLim{B:Rtd S}(h:B.Good D)(p:B.Nd)(i c:F3):
  LimF (fun n=>D.attrs n (B.site p n) i c) U (𝓝 (B.attr D p i c)):=by
 fin_cases c
 ·exact B.slLim (p,i)
 ·exact h.wxLim (p,i)
 ·exact h.wyLim (p,i)
lemma obsSite{A:Mask S.Sites}{p:Idx}
  (h:obs S.pl B.root (S.liftMask A) p):∃q:B.Nd,q.val=p∧∀ᶠ n in U,A n (B.site q n):=⟨⟨p,h.mono fun _ hn=>hn.1⟩,rfl,h.mono fun _ hn=>hn.2⟩
lemma obsAt(A:Mask S.Sites)(p:B.Nd):obs S.pl B.root (S.liftMask A) p↔∀ᶠ n in U,A n (B.site p n):=⟨fun h=>h.mono fun _ hn=>hn.2,fun h=>(p.2.and h).mono fun _ hn=>hn⟩
variable(G:Sched D.tests)
lemma notBad(p:B.Nd)(j:ℕ):¬B.bad G j p↔∀ᶠ n in U,¬badSites G j n (B.site p n):=by rw[bad,badCls,B.obsAt,Ultrafilter.eventually_not]
structure Rich:Prop where
 good:B.Good D
 mks:Recurrent S.pl B.root D.mkCls
 localPattern:∀q k j,Recurrent S.pl B.root (pattern G q k j)
 tail:∀p:Idx,∀ᶠ j in atTop,¬B.bad G j p
 sparse:∀ᶠ j in atTop,∃c:ℝ,|c|<=dyad j ∧
  Homog (fun p=>gate (B.bad G j p)) c
def similar(D:S.Data)(p q:B.Nd)(ε:ℝ):Prop:=∀i c,|B.attr D p i c-B.attr D q i c|<ε
lemma nearPattern(h:B.Good D)(q:QAttrs)(k j:ℕ){p:Idx}
  (hp:obs S.pl B.root (pattern G q k j) p):
  ∃r:B.Nd,r.val=p∧B.sel D r∧¬B.bad G j p ∧
   ∀i c,|B.attr D r i c-(q i c:ℝ)|<=dyad k:=by
 obtain⟨r,rfl,hr⟩:=B.obsSite hp
 refine⟨r,rfl,hr.mono (fun _ hn=>hn.1),(B.notBad G r j).mpr ?_,?_⟩
 ·exact hr.mono fun _ hn=>hn.2.1
 ·intro i c
  apply le_of_tendsto ((h.attrLim r i c).sub_const _).abs
  exact hr.mono fun _ hn=>(hn.2.2 i c).le
lemma rationalBox(v:Attrs) (k:ℕ):
  ∃q:QAttrs,∀i c,|v i c-(q i c:ℝ)|<dyad k:=by
 have hh (i c):∃q:ℚ,|v i c-q|<dyad k:=by
  let⟨q,hq,hq'⟩:=exists_rat_btwn (lt_add_of_pos_right (v i c) (dyadPos k))
  exact⟨q,abs_lt.mpr ⟨by linarith,by linarith[dyadPos k]⟩⟩
 choose q hq using hh
 exact⟨q,hq⟩
namespace Rich
variable{B G}(h:B.Rich G)
include h
lemma density:
  ∃c:ℝ,0<c∧Homog (fun p=>gate (obs S.pl B.root D.mkCls p)) c:=by
 obtain⟨c,hc,hc'⟩:=h.mks
 exact⟨c,hc' _ (((B.obsAt D.sel B.center).mpr h.good.origin)),hc⟩
lemma support{p:B.Nd}(hp:B.sel D p){ε:ℝ}(hε:0<ε):
  ∀ᶠ j in atTop,∃E:Idx->Prop,∃c:ℝ,0<c ∧
   Homog (fun x=>gate (E x)) c ∧
   ∀x,E x->∃q:B.Nd,q.val=x∧B.sel D q∧¬B.bad G j x ∧
    B.similar D q p ε:=by
 obtain⟨k,hk⟩:=((limOrder.mp dyadZero).2 _ (half_pos hε)).exists
 obtain⟨q,hq⟩:=rationalBox (B.attr D p) k
 filter_upwards[h.tail p] with j hj
 obtain⟨c,hc,hc'⟩:=h.localPattern q k j
 have he:=hc' p ((by
  rw[pattern,B.obsAt]
  refine hp.and (((B.notBad G p j).mp hj).and ?_)
  exact eventually_all.mpr fun i=>eventually_all.mpr fun c =>
   (limOrder.mp ((h.good.attrLim p i c).sub_const _).abs).2 _ (hq i c)))
 refine⟨_,c,he,hc,?_⟩
 intro x hx
 obtain⟨r,hr,hm,hb,ha⟩:=B.nearPattern G h.good q k j hx
 refine⟨r,hr,hm,hb,?_⟩
 intro i s
 apply lt_of_le_of_lt (abs_sub_le _ (q i s:ℝ) _)
 rw[absSubC (q i s:ℝ)]
 linarith only[ha i s,hq i s,hk]
end Rich
end Rtd
end
section
def initial(n:ℕ):Fset ℤ:=(range n).image (fun i:ℕ=>(i:ℤ))
def crn(i j:ℕ):Fset Idx:=initial i ×ˢ initial j
def votes(A:Idx->Prop)(i j:ℕ):=(crn i j).filter A
lemma memVotes{A:Idx->Prop}{p:Idx}{i j:ℕ}:p∈votes A i j↔p∈crn i j∧A p:=memFilt
lemma memInitial{x:ℤ}{n:ℕ}:x∈initial n↔0<=x∧x<n:=by
 rw[initial,inImg]
 constructor
 ·rintro⟨k,hk,rfl⟩
  rw[mem_range] at hk
  omega
 ·intro hx
  exact⟨x.toNat,mem_range.mpr (by omega),by omega⟩
lemma memCrn{p:Idx}{i j:ℕ}:
  p ∈ crn i j↔(0 <= p.1 ∧ p.1 < i)∧(0 <= p.2 ∧ p.2 < j):=by simp[crn,mem_product,memInitial]
lemma crnSub(n:ℕ):crn n n⊆box (0,0) n:=by
 intro p hp
 rw[memCrn] at hp
 rw[memBox]
 omega
lemma gateSum{α:Type*}(A:α->Prop)(X:Fset α):
  ∑ x∈X,gate (A x)=((X.filter A).card:ℝ):=by
 unfold gate
 rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one]
lemma initialSum(f:ℤ->ℝ)(i:ℕ):
  ∑ x∈initial i,f x=∑ j∈range i,f j:=by simp[initial,sum_image]
lemma crnSum(f:Idx->ℝ)(i j:ℕ):
  ∑ x∈crn i j,f x=∑ b∈range j,∑ a∈range i,f (a,b):=by simp[crn,sum_product_right,initialSum]
lemma crnRect(f:Idx->ℝ){i j:ℕ}(hi:0 < i)(hj:0 < j):
  ∑ x ∈ crn i j,f x = rectangle f true true i j * i * j:=by
 rw[crnSum]
 simp only[rectangle,sgn,if_true,expect_eq_sum_div_card,card_range,←sum_div]
 field_simp
lemma votesSub(A B:Idx->Prop)(n:ℕ):
  ((votes A n n).card:ℝ)-(votes B n n).card<=(votes (fun x=>A x∧¬B x) n n).card:=by
 unfold votes
 rw[←gateSum,←gateSum,←gateSum,←sum_sub_distrib]
 apply sumLe
 intro x _
 by_cases hb:B x
 ·rw[gateOf hb]
  exact(sub_nonpos.mpr (gateLe _)).trans (gateNn _)
 ·rw[gateOfNot hb,sub_zero,show(A x∧¬B x)↔A x by simp[hb]]
lemma RectMean.votesNear{A:Idx->Prop} {c:ℝ}
  (h:RectMean (fun p=>gate (A p)) c) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n:ℕ in atTop,(c-ε)*(n:ℝ)^2<=(votes A n n).card ∧
   ((votes A n n).card:ℝ)<=(c+ε)*(n:ℝ)^2:=by
 obtain⟨m,hm⟩:=h true true ε hε
 filter_upwards[evGe m,evGt 0] with n hn hn'
 rw[(show ((votes A n n).card:ℝ)=rectangle (fun x=>gate (A x)) true true n n*(n:ℝ)^2 from by
  rw[votes,←gateSum,crnRect _ hn' hn']
  ring)]
 obtain⟨h₁,h₂⟩:=abs_lt.mp (hm n hn n hn)
 exact⟨mulLeR (by linarith) (sqNN _),
  mulLeR (by linarith) (sqNN _)⟩
namespace Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}{D:S.Data}{G:Sched D.tests}
  {B:Rtd S}
lemma Rich.populations(h:B.Rich G):
  ∃c:ℝ,0<c∧∀ᶠ j in atTop,∀ᶠ n:ℕ in atTop,∃T:Fset B.Nd,
   c*(n:ℝ)^2<=T.card∧∀p∈T,p.val∈box (0,0) n ∧
    B.sel D p∧¬B.bad G j p:=by
 obtain⟨c,hc,hm⟩:=h.density
 have he:0<c/4:=by positivity
 refine⟨c/4,he,?_⟩
 filter_upwards[h.sparse,(limOrder.mp dyadZero).2 _ he] with j hj hj'
 obtain⟨d,hd,hs⟩:=hj
 let A:=obs S.pl B.root D.mkCls
 let E:=B.bad G j
 filter_upwards[RectMean.votesNear hm.1 he,RectMean.votesNear hs.1 he] with n hn hn'
 let V:=votes (fun p=>A p∧¬E p) n n
 have hv (p) (hp:p∈V):S.active (S.atIdx B.root p):=
  (memVotes.mp hp).2.1.mono fun _ hr=>hr.1
 obtain⟨T,ht,hT⟩:∃T:Fset B.Nd,T.card=V.card∧∀p∈T,p.val∈V:=by
  let f:↥V->B.Nd:=fun p=>⟨p.val,hv p p.2⟩
  have hf:Inj f:=fun _ _ he=>Subtype.ext (congrArg (fun q:B.Nd=>q.val) he)
  refine⟨univ.image f,?_,?_⟩
  ·rw[card_image_of_injective _ hf,card_univ,Fintype.card_coe]
  ·intro p hp
   obtain⟨q,_,rfl⟩:=inImg.mp hp
   exact q.2
 refine⟨T,?_,?_⟩
 ·rw[ht]
  apply le_trans _ (votesSub A E n)
  apply le_trans _ (sub_le_sub hn.1 hn'.2)
  rw[←sub_mul]
  exact mulLeR (by linarith[le_abs_self d]) (sqNN _)
 ·intro p hp
  obtain⟨hp',hA,hE⟩:=memVotes.mp (hT p hp)
  exact⟨crnSub n hp',(B.obsAt D.sel p).mp hA,hE⟩
end Rtd
end
section
def l1(p:R2):ℝ:=|p.1|+|p.2|
def dot(p q:R2):ℝ:=p.1*q.1+p.2*q.2
def det(p q:R2):ℝ:=p.1*q.2-p.2*q.1
def frameMap(p q:R2):R2:=(dot p q,det p q)
lemma l1Nn(p:R2):0<=l1 p:=add_nonneg (absNN _) (absNN _)
lemma l1Sub(p q:R2):l1 (q-p)=gap p q:=rfl
lemma l1X(p:R2):|p.1|<=l1 p:=leAddNNR (absNN _)
lemma l1Y(p:R2):|p.2|<=l1 p:=leAddNNL (absNN _)
lemma l1Scl(r:ℝ)(p:R2):l1 (r • p) = |r| * l1 p:=by
 simp only[l1,Prod.smul_fst,Prod.smul_snd,smEqMul,abs_mul,mul_add]
lemma l1Add(p q:R2):l1 (p+q)<=l1 p+l1 q:=by
 simp[l1,Prod.fst_add,Prod.snd_add]
 linarith[abs_add_le p.1 q.1,abs_add_le p.2 q.2]
lemma dotBd(p q:R2):|dot p q|<=l1 p*l1 q:=by
 apply(abs_add_le _ _).trans
 rw[abs_mul,abs_mul,l1,add_mul]
 exact add_le_add (mulLeL (l1X _) (absNN _))
  (mulLeL (l1Y _) (absNN _))
lemma detBd(p q:R2):|det p q|<=l1 p*l1 q:=by
 apply(abs_sub _ _).trans
 rw[abs_mul,abs_mul,l1,add_mul]
 exact add_le_add (mulLeL (l1Y _) (absNN _))
  (mulLeL (l1X _) (absNN _))
lemma frameSub(p x y:R2):frameMap p (x-y)=frameMap p x-frameMap p y:=by ext <;> simp[frameMap,dot,det] <;> ring
lemma frameLo(p x:R2):
  l1 p * l1 x<=2 * l1 (frameMap p x):=by
 let c:=p.1^2+p.2^2
 let u:=dot p x
 let v:=det p x
 have hc:0 <= c:=by unfold c;positivity
 have he:(l1 p)^2<=2*c:=by
  have hh:=sqNN (|p.1|-|p.2|)
  unfold l1 c
  nlinarith[hh,sq_abs p.1,sq_abs p.2]
 have hx:c*|x.1| <= |p.1| * |u| + |p.2| * |v|:=by
  rw[←absOfNN hc,←abs_mul,←abs_mul,←abs_mul,
   show c*x.1 = p.1*u - p.2*v by unfold c u v dot det;ring]
  exact abs_sub _ _
 have hy:c*|x.2| <= |p.2| * |u| + |p.1| * |v|:=by
  rw[←absOfNN hc,←abs_mul,←abs_mul,←abs_mul,
   show c*x.2 = p.2*u + p.1*v by unfold c u v dot det;ring]
  exact abs_add_le _ _
 have hf:c * l1 x <= l1 p * l1 (frameMap p x):=by
  change c*(|x.1|+|x.2|)<=(|p.1|+|p.2|)*(|u|+|v|)
  linarith[hx,hy]
 rcases (l1Nn p).eq_or_lt with hp | hp
 ·rw[←hp,zero_mul]
  exact mulNN (by norm_num) (l1Nn _)
 ·apply le_of_mul_le_mul_left _ hp
  linarith[hf,mulLeR he (l1Nn x)]
def stripCode(h:ℝ)(p o x:R2):Idx:=cell h (frameMap p (x-o))
lemma codeClose{h:ℝ} (hh:0<h) {p o x y:R2}
  (he:stripCode h p o x=stripCode h p o y):
  l1 p*gap x y<4*h:=by
 apply((show l1 p*gap x y<=2*gap (frameMap p (x-o)) (frameMap p (y-o)) from by
  rw[←l1Sub,←l1Sub,←frameSub,subSubR]
  exact frameLo p _)).trans_lt
 have hc:=cellGap hh (p:=frameMap p (x-o)) (q:=frameMap p (y-o)) he
 linarith
def stripRange(h A u:ℝ):Fset ℤ:=Icc (- (⌈A*u/h⌉₊:ℤ)) (⌈A*u/h⌉₊:ℤ)
lemma stripRangeMem{h A u x:ℝ}(hh:0<h)(hx:|x|<=A*u):
  ⌊x/h⌋∈stripRange h A u:=by
 have hc:|x/h|<=((⌈A*u/h⌉₊):ℝ):=by
  rw[abs_div,absOfPos hh]
  exact(divLeR hx hh.le).trans (Nat.le_ceil _)
 obtain⟨hl,hu⟩:=abs_le.mp hc
 rw[stripRange,mem_Icc]
 constructor
 ·apply Int.le_floor.mpr
  push_cast
  exact hl
 ·have hb:=(Int.floor_le (x/h)).trans hu
  exact_mod_cast hb
lemma stripRangeCard{h A u:ℝ}(hh:0<h)(hA:0<=A)(hu:1<=u):
  ((stripRange h A u).card:ℝ)<=(2*A/h+3)*u:=by
 have he:(stripRange h A u).card=2*⌈A*u/h⌉₊+1:=by
  rw[stripRange,Int.card_Icc]
  omega
 rw[he]
 push_cast
 have hc:=Nat.ceil_lt_add_one (show 0<=A*u/h from div_nonneg
  (mulNN hA (zero_le_one.trans hu)) hh.le)
 simp[div_eq_mul_inv] at hc ⊢
 linarith[hc,hu]
def stripCls(h K ε r:ℝ):Fset Idx:=
 stripRange h (K*(2*(2*K+4))) r ×ˢ stripRange h (8*K) (ε*r)
def stripConst(h K:ℝ):ℝ:=(2*(K*(2*(2*K+4)))/h+3)*(2*(8*K)/h+3)
lemma stripClsCard{h K ε r:ℝ} (hh:0 < h) (hK:0 <= K) (hr:1 <= r)
  (he:1 <= ε*r):
  ((stripCls h K ε r).card:ℝ) <= stripConst h K * ε * r^2:=by
 rw[stripCls,card_product,Nat.cast_mul]
 have hr':=zero_le_one.trans hr
 apply(mul_le_mul (stripRangeCard hh (A:=K*(2*(2*K+4))) (by positivity) hr)
  (stripRangeCard hh (A:=8*K) (by positivity) he) (Nat.cast_nonneg _) (by positivity)).trans
 exact le_of_eq (by unfold stripConst;ring)
def FollowsRay(o v x:R2)(t ε:ℝ):Prop:=l1 (x-o-t•v)<=2*ε*t
lemma followsRayOfSl{o v x:R2}{t ε:ℝ}(ht:0 < t)
  (hx:|(x.1-o.1)/t - v.1| <= ε)(hy:|(x.2-o.2)/t - v.2| <= ε):
  FollowsRay o v x t ε:=by
 have he (a b:ℝ)(h:|a/t-b| <= ε):|a - t*b| <= ε*t:=by
  have hh:=mulLeR h ht.le
  have he:|a/t-b| * t = |a-t*b|:=by
   rw[←show |(a/t-b)*t| = |a/t-b| * t by rw[abs_mul,absOfPos ht],
    sub_mul,div_mul_cancel₀ _ ht.ne',mul_comm b t]
  rw[he] at hh
  exact hh
 simp only[FollowsRay,l1,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smEqMul]
 linarith only[he _ _ hx,he _ _ hy]
lemma FollowsRay.travel{o v x:R2} {t ε K r:ℝ} (h:FollowsRay o v x t ε)
  (hv:l1 v<=K) (ht:0<=t) (htr:t<=2*r) (he:ε<=1):
  gap o x<=(2*K+4)*r:=by
 have hh:=l1Add (x-o-t•v) (t•v)
 rw[sub_add_cancel,l1Scl,absOfNN ht,l1Sub] at hh
 unfold FollowsRay at h
 linarith[h,hh,htr,mulLeR he ht,
  mulLeL hv ht,mulLeR htr ((l1Nn v).trans hv)]
lemma detSub(u x y:R2):det u (x-y)=det u x-det u y:=by
 simp[det]
 ring
lemma detScl(u v:R2)(s:ℝ):det u (s•v)=s*det u v:=by
 simp[det]
 ring
lemma det_self(u:R2):det u u=0:=by unfold det;ring
lemma pairedStrip{o u v x y:R2} {s t ε K r h:ℝ} (hh:0 < h)
  (hu:l1 u <= K) (hv:l1 v <= K) (hp:det u v=0)
  (hs:0 <= s) (ht:0 <= t) (hsr:s<=2*r) (htr:t<=2*r)
  (he:0 <= ε) (he':ε<=1)
  (hx:FollowsRay o u x s ε) (hy:FollowsRay o v y t ε):
  stripCode h u x y ∈ stripCls h K ε r:=by
 have hK:=(l1Nn u).trans hu
 have h₁:=hx.travel hu hs hsr he'
 rw[stripCode,stripCls,cell,frameMap,mem_product]
 constructor
 ·apply stripRangeMem hh
  have hb:gap x y<=2*(2*K+4)*r:=by
   rw[gapComm] at h₁
   linarith only[h₁,(hy.travel hv ht htr he'),gapTriangle x o y]
  apply(dotBd _ _).trans
  rw[l1Sub,mul_assoc K _ r]
  exact mul_le_mul hu (by linarith) (gapNn _ _) hK
 ·apply stripRangeMem hh
  have heq:det u (y-x) = det u (y-o-t • v) - det u (x-o-s • u):=by
   simp only[detSub,detScl,hp,det_self,mul_zero,sub_zero,subSubR]
  rw[heq]
  apply(abs_sub _ _).trans
  linarith only[((detBd u _).trans (mul_le_mul hu hy (l1Nn _) hK)),((detBd u _).trans (mul_le_mul hu hx (l1Nn _) hK)),(mulLeL hsr (show 0 <= K*ε by positivity)),(mulLeL htr (show 0 <= K*ε by positivity))]
end
end
namespace Rtd.Rte
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}{D:S.Data}(R:B.Rte)
abbrev Trial(B:Rtd S):=B.Nd×ℕ×ℕ
def trialA(i:F3)(t:Trial B):B.Nd:=R.pt (t.1,i) t.2.1
def trialB(j:F3)(t:Trial B):B.Nd:=R.pt (t.1,j) t.2.2
def wd(L a:ℝ):ℝ:=sep L a^2/(8*L)
lemma wdPos(S:Pchs L a δ):0<wd L a:=by
 have hs:=(S.patch 0).sepPos
 have hl:=(S.patch 0).LPos
 unfold wd
 positivity
def trialCode(D:S.Data) (i j:F3) (t:Trial B):Idx × Idx:=
 ((R.trialA i t).val,
  stripCode (wd L a) (B.vel D (B.rAt t.1 i))
   (B.u (R.trialA i t)) (B.u (R.trialB j t)))
lemma trialALab(i:F3)(t:Trial B):B.rAt (R.trialA i t) i=B.rAt t.1 i:=R.ptLab (t.1,i) _
lemma trialBLab(j:F3)(t:Trial B):B.rAt (R.trialB j t) j=B.rAt t.1 j:=R.ptLab (t.1,j) _
include R in
lemma stripInj(h:B.Good D) (l:B.Car) (o:R2)
  {p q:B.Nd} (he:stripCode (wd L a) (B.vel D l) o (B.u p) =
   stripCode (wd L a) (B.vel D l) o (B.u q)):p=q:=by
 by_contra hp
 have hh:=codeClose (wdPos S) he
 have hv:sep L a<=L*l1 (B.vel D l):=R.velLo h _
 have hs:=(S.patch 0).sepPos
 have hL:=(S.patch 0).LPos
 have hu:=mul_le_mul hv (B.sepd hp) hs.le (hs.le.trans hv)
 have he':L*(4*wd L a)=sep L a^2/2:=by
  unfold wd
  field_simp
  ring
 have hx:=mul_lt_mul_of_pos_left hh hL
 rw[he'] at hx
 linarith[hx,hu,sqNN (sep L a)]
section
variable(h:B.Good D){i j:F3}{t u:Trial B}(he:R.trialCode D i j t=R.trialCode D i j u)
include h i j t u he
lemma trialCollision:
  R.trialA i t=R.trialA i u∧R.trialB j t=R.trialB j u:=by
 obtain⟨h₁,h₂⟩:=Prod.mk.inj he
 have hA:=Subtype.ext h₁
 refine⟨hA,?_⟩
 rw[←R.trialALab i t,hA,R.trialALab] at h₂
 exact R.stripInj h _ _ h₂
lemma trialSrcInj (hs:t.1=u.1):t=u:=by
 let⟨hA,hB⟩:=R.trialCollision h he
 unfold trialA at hA
 unfold trialB at hB
 rw[hs] at hA hB
 exact Prod.ext hs (Prod.ext (Int.ofNat_inj.mp (R.siteInj (u.1,i) hA)) (Int.ofNat_inj.mp (R.siteInj (u.1,j) hB)))
end
lemma trialCap(h:B.Good D) {i j:F3} (hij:i≠j) (Z:Fset (Trial B))
  (he:∀t∈Z,∀u∈Z,R.trialCode D i j t=R.trialCode D i j u):
  Z.card<=2:=by
 rcases Z.eq_empty_or_nonempty with hZ | ⟨t,ht⟩
 ·simp[hZ]
 rw[←card_image_of_injOn (fun _ hu _ hv=>R.trialSrcInj h (he _ hu _ hv))]
 apply B.pairCap (l:=B.rAt t.1 i) (k:=B.rAt t.1 j) ((B.role_inj _).ne hij)
 intro p hp
 obtain⟨u,hu,rfl⟩:=inImg.mp hp
 obtain⟨ha,hb⟩:=R.trialCollision h (he u hu t ht)
 refine⟨⟨i,?_⟩,⟨j,?_⟩⟩
 ·rw[←R.trialALab i u,ha,R.trialALab]
 ·rw[←R.trialBLab j u,hb,R.trialBLab]
def spdBd(L δ:ℝ):=1/Pchs.thresh L δ
lemma spdPos(S:Pchs L a δ):0<spdBd L δ:=div_pos zero_lt_one S.threshPos
lemma selSpd(h:B.Good D){p:B.Nd}(hp:B.sel D p)(i:F3):
  l1 (B.vel D (B.rAt p i))<=spdBd L δ:=by
 unfold vel l1 spdBd
 linarith[(h.liveBd (h.selLive hp i))]
lemma preciseStep{G:Sched D.tests} (h:B.Good D) {p:B.Nd}
  {d k:ℕ} (hg:¬B.bad G d p) (hk:G.start d<=k) (hk':0<k) (i:F3):
  FollowsRay (B.u p) (B.vel D (B.rAt p i)) (B.u (R.pt (p,i) k)) k (dyad d):=by
 have hh:=B.accurate G h R (i:=(p,i)) hg hk
 apply followsRayOfSl (by positivity)
 ·simpa[slAt,Int.cast_natCast,atStep,Rtd.vel,Rtd.rAt] using hh.xp
 ·simpa[slAt,Int.cast_natCast,atStep,Rtd.vel,Rtd.rAt] using hh.yp
def margin(L a δ:ℝ)(r:ℕ):=⌈((2*spdBd L δ+4)*r+4*mesh L a)/mesh L a⌉₊
lemma nearCell{p q:B.Nd} {n r:ℕ} (hp:p.val∈box (0,0) n)
  (hq:gap (B.u p) (B.u q)<=(2*spdBd L δ+4)*r)
  (hn:margin L a δ r<=n):q.val∈box (0,0) (2*n):=by
 have h₁:=B.uCell p
 have h₂:=B.uCell q
 rw[gapComm] at h₂
 let h:=mesh L a
 exact boxMono (by omega:margin L a δ r+n<=2*n) (memBoxAdd (memBoxOfGap (meshPos S) (by
  change gap (lat h p) (B.u p)<=2*h at h₁
  change gap (B.u q) (lat h q)<=2*h at h₂
  linarith[h₁,h₂,(gapTriangle (lat h p) (B.u p) (lat h q)),(gapTriangle (B.u p) (B.u q) (lat h q)),hq])) hp)
def trials(T:Fset B.Nd)(r:ℕ):Fset (Trial B):=T ×ˢ (Ico r (2*r) ×ˢ Ico r (2*r))
lemma trialCard(T:Fset B.Nd)(r:ℕ):(trials T r).card=T.card*r^2:=by rw[trials,card_product,card_product,Nat.card_Ico,show 2*r-r=r by omega,sq]
def aligned(D:S.Data) (p:B.Nd) (i j:F3):Prop:=
 det (B.vel D (B.rAt p i)) (B.vel D (B.rAt p j))=0
def codeRange(L a δ:ℝ) (d n r:ℕ):Fset (Idx × Idx):=
 box (0,0) (2*n) ×ˢ stripCls (wd L a) (spdBd L δ) (dyad d) r
def cntFac(L a δ:ℝ):ℝ:=stripConst (wd L a) (spdBd L δ)
lemma codeSize(S:Pchs L a δ) {d n r:ℕ} (hn:0<n) (hr:0<r)
  (he:1<=dyad d*r):
  ((codeRange L a δ d n r).card:ℝ) <=
   25*cntFac L a δ*dyad d*(n:ℝ)^2*(r:ℝ)^2:=by
 have hn':(1:ℝ)<=n:=by exact_mod_cast hn
 have hb:((box (0,0) (2*n)).card:ℝ)<=25*(n:ℝ)^2:=by
  rw[cardBox]
  push_cast
  calc
   _<=(5*(n:ℝ))^2:=pow_le_pow_left₀ (by positivity) (by linarith) _
   _=_:=by ring
 rw[codeRange,card_product,Nat.cast_mul]
 apply(mul_le_mul hb (stripClsCard (wdPos S) (spdPos S).le (by exact_mod_cast hr) he) (Nat.cast_nonneg _) (by positivity)).trans
 exact le_of_eq (by unfold cntFac;ring)
lemma alignedCard{G:Sched D.tests}(h:B.Good D){i j:F3}(hij:i≠j)
  {T:Fset B.Nd}{d n r:ℕ}(ht:∀p∈T,p.val∈box (0,0) n∧B.sel D p ∧
   ¬B.bad G d p∧aligned D p i j)
  (hr:G.start d<=r)(hr':0<r)(he:1<=dyad d*r)
  (hn:margin L a δ r<=n)(hn':0<n):
  (T.card:ℝ)<=50*cntFac L a δ*dyad d*(n:ℝ)^2:=by
 obtain⟨R⟩:=h.rte
 have ht':(trials T r).card<=2*(codeRange L a δ d n r).card:=by
  apply card_le_mul_card_image_of_maps_to ((show ∀t ∈ trials T r,R.trialCode D i j t ∈ codeRange L a δ d n r from by
   rintro⟨p,s,t⟩ hst
   obtain⟨hp,hs,hs',ht',ht''⟩:
     p ∈ T ∧ r <= s ∧ s<2*r ∧ r <= t ∧ t<2*r:=by
    simp only[trials,mem_product,mem_Ico] at hst
    exact⟨hst.1,hst.2.1.1,hst.2.1.2,hst.2.2.1,hst.2.2.2⟩
   obtain⟨h₁,h₂,h₃,h₄⟩:=ht p hp
   have hx:=R.preciseStep h h₃ (hr.trans hs) (hr'.trans_le hs) i
   have hy:=R.preciseStep h h₃ (hr.trans ht') (hr'.trans_le ht') j
   have hs'R:(s:ℝ)<=2*r:=by exact_mod_cast hs'.le
   have ht'R:(t:ℝ)<=2*r:=by exact_mod_cast ht''.le
   have hu:=selSpd h h₂ i
   have hv:=selSpd h h₂ j
   rw[codeRange,mem_product]
   exact⟨nearCell h₁ (hx.travel hu (Nat.cast_nonneg _) hs'R (dyadLeOne _)) hn,
    pairedStrip (wdPos S) hu hv h₄ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs'R ht'R
     (dyadPos _).le (dyadLeOne _) hx hy⟩))
  intro x _
  apply R.trialCap h hij
  intro t ht u hu
  exact(memFilt.mp ht).2.trans (memFilt.mp hu).2.symm
 rw[trialCard] at ht'
 have hcast:(T.card:ℝ)*(r:ℝ)^2<=2*((codeRange L a δ d n r).card:ℝ):=
  by exact_mod_cast ht'
 apply le_of_mul_le_mul_right _ (by positivity:0<(r:ℝ)^2)
 linarith only[hcast,codeSize S hn' hr' he]
lemma transverseEx{G:Sched D.tests} (h:B.Rich G):
  ∃p:B.Nd,B.sel D p∧∀i j:F3,i≠j->¬aligned D p i j:=by
 obtain⟨c,hc,hp⟩:=h.populations
 have hd:=dyadZero.const_mul (450*cntFac L a δ)
 rw[mul_zero] at hd
 obtain⟨d,hpop,hsmall⟩:=(hp.and ((limOrder.mp hd).2 _ hc)).exists
 obtain⟨r,hr,hr',hr''⟩:=((evGe (G.start d)).and
  ((evGt 0).and
   ((natLim.const_mul_atTop (dyadPos d)).eventually
    (evGe 1)))).exists
 obtain⟨n,⟨T,ht,ht'⟩,hn,hn'⟩:=(hpop.and
  ((evGe (margin L a δ r)).and (evGt 0))).exists
 by_contra! h'
 have hh (p) (hp:p∈T):=h' p (ht' p hp).2.1
 have hb:(T.card:ℝ)<=450*cntFac L a δ*dyad d*(n:ℝ)^2:=by
  let F:=fun s:F3 × F3=>T.filter (fun p=>s.1≠s.2∧aligned D p s.1 s.2)
  have hc:T⊆univ.biUnion F:=by
   intro p hp
   obtain⟨i,j,hij,hh⟩:=hh p hp
   exact mem_biUnion.mpr ⟨(i,j),mem_univ _,memFilt.mpr ⟨hp,hij,hh⟩⟩
  have hc':(T.card:ℝ)<=∑ s,((F s).card:ℝ):=by
   exact_mod_cast (cardLe hc).trans card_biUnion_le
  have hf (s:F3 × F3):((F s).card:ℝ) <=
    50*cntFac L a δ*dyad d*(n:ℝ)^2:=by
   rcases (F s).eq_empty_or_nonempty with h' | ⟨p,hp⟩
   ·have h₁:=wdPos S
    have h₂:=spdPos S
    have h₃:=dyadPos d
    rw[h',card_empty,Nat.cast_zero]
    unfold cntFac stripConst
    positivity
   ·have hij:s.1≠s.2:=(memFilt.mp hp).2.1
    apply alignedCard h.good hij _ hr hr' hr'' hn hn'
    intro q hq
    obtain⟨hq',_,hal⟩:=memFilt.mp hq
    obtain⟨h₁,h₂,h₃⟩:=ht' q hq'
    exact⟨h₁,h₂,h₃,hal⟩
  apply hc'.trans
  apply(sumLe (s:=univ) (fun s _=>hf s)).trans
  rw[sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)
 exact hsmall.not_ge (le_of_mul_le_mul_right (ht.trans hb) (by positivity:0<(n:ℝ)^2))
end Rtd.Rte
section
def idxReal(p:Idx):R2:=((p.1:ℝ),(p.2:ℝ))
lemma idxRealAdd(p q:Idx):idxReal (p+q)=idxReal p+idxReal q:=by simp[idxReal]
lemma idxRealSub(p q:Idx):idxReal (p-q)=idxReal p-idxReal q:=by simp[idxReal]
namespace Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)(D:S.Data)
def cls(f:B.Nd->ℝ)(p:Idx):ℝ:=if h:S.active (S.atIdx B.root p) then f ⟨p,h⟩ else 0
@[simp] lemma clsNode(f:B.Nd->ℝ)(p:B.Nd):B.cls f p.val=f p:=by rw[cls,dif_pos p.2]
structure Phys where
 good:B.Good D
 A:(R2) ≃L[ℝ](R2)
 X:B.Nd->R2
 offset:B.Car->ℝ
 blowup:Blowup S B.rAt X B.slp
 inc:∀p r,(X p).2=B.slp (B.rAt p r)*(X p).1+offset (B.rAt p r)
 origin:Idx->R2
 scale:Idx->ℕ->ℝ
 assign:B.Car->B.Car->Idx
abbrev Decor(d:ℕ):=B.Car->Fin d->ℝ
abbrev Ft(d:ℕ):=(Fin d->ℝ)×R2
namespace Phys
variable{B D}(P:B.Phys D)
def tan(l:B.Car):R2:=P.A ((mesh L a)⁻¹•B.vel D l)
def spd(l:B.Car):ℝ:=(P.tan l).1
def hit(i j:B.Car):R2:=let x:=(P.offset j-P.offset i)/(B.slp i-B.slp j)
 (x,B.slp i*x+P.offset i)
def sclRank(q:Idx)(T:ℕ)(p:Idx):R2:=(T:ℝ)⁻¹•P.A (idxReal (p-q))
def sclSite(q:Idx)(T:ℕ)(p:B.Nd):R2:=(P.scale q T)⁻¹•(P.X p-P.origin q)
def sclHit(q:Idx)(T:ℕ)(i j:B.Car):R2:=(P.scale q T)⁻¹•(P.hit i j-P.origin q)
def sclOff(q:Idx)(T:ℕ)(l:B.Car):ℝ:=(P.offset l+B.slp l*(P.origin q).1-(P.origin q).2)/P.scale q T
structure Accurate(q:Idx)(T K:ℕ)(ε:ℝ):Prop where
 positive:0<P.scale q T
 site:∀p:B.Nd,p.val∈box q (K*T)∨l1 (P.sclSite q T p)<=K ->
  l1 (P.sclSite q T p-P.sclRank q T p.val)<=ε
 pair:∀i j:B.Car,B.role i≠B.role j ->
  P.assign i j∈box q (K*T)∨l1 (P.sclHit q T i j)<=K ->
  l1 (P.sclHit q T i j-P.sclRank q T (P.assign i j))<=ε
structure Geom:Prop where
 orgZero:P.origin (0,0)=(0,0)
 spdPos:∀l,0<P.spd l
 motion:∀l,P.tan l=(P.spd l,B.slp l*P.spd l)
 lo:∃c:ℝ,0<c∧∀l,c<=P.spd l
 upper:∃C:ℝ,0<C∧∀l,B.live D l->P.spd l<=C
 linear:∀t:ℕ,0<t ->
  LimF (fun n=>P.scale (0,0) (t*n)/P.scale (0,0) n) atTop (𝓝 (t:ℝ))
 accurate:∀K:ℕ,∀ε:ℝ,0<ε->∀ᶠ T in atTop,P.Accurate (0,0) T K ε
variable{d:ℕ}(v:B.Decor d)
def feature(l:B.Car):Ft d:=(v l,B.slp l,P.spd l)
def liveFld(r:F3)(f:Ft d->ℝ):Idx->ℝ:=B.cls (fun p=>if B.live D (B.rAt p r) then f (P.feature v (B.rAt p r)) else 0)
def mkFld(f:(F3->Ft d)->ℝ):Idx->ℝ:=B.cls (fun p=>if B.sel D p then f (P.feature v∘B.rAt p) else 0)
structure Gen:Prop where
 bdd:∃C:ℝ,0<C∧∀l,∀j,|v l j|<=C
 flags:∀r:F3,∀f:Ft d->ℝ,Cts f ->
  ∃c:ℝ,Homog (P.liveFld v r f) c ∧
   ((∀x,0<=f x)->∀l,B.role l=r->B.live D l->0<f (P.feature v l)->0<c)
 mks:∀f:(F3->Ft d)->ℝ,Cts f ->
  ∃c:ℝ,Homog (P.mkFld v f) c ∧
   ((∀x,0<=f x)->∀p,B.sel D p->0<f (P.feature v∘B.rAt p)->0<c)
end Phys
end Rtd
end
namespace Rtd.Rte
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}{D:S.Data}(R:B.Rte)
lemma cofinalEvents{A:ℕ→Prop}{p:ℝ}(hp:0<p)
  (ht:LimF (fun k:ℕ=>𝔼 j∈range k,gate (A j)) atTop (𝓝 p)):
  ∀N:ℕ,∃k≥N,A k:=by
 intro N
 by_contra! h
 have he k:(𝔼 j∈range k,gate (A j))≤N/k:=by
  rw[expect_eq_sum_div_card,card_range]
  apply divLeR _ (by positivity)
  rw[gateSum]
  apply Nat.cast_le.mpr
  rw[←card_range N]
  apply cardLe
  intro j hj
  exact mem_range.mpr (lt_of_not_ge (fun hh=>h j hh (memFilt.mp hj).2))
 exact hp.not_ge (le_of_tendsto_of_tendsto' ht (natLim.const_div_atTop _) he)
lemma rtPos(h:B.Good D) {l:B.Car} (hl:B.live D l):
  0<B.rate D l:=
 lt_of_lt_of_le (mul_pos S.threshPos (by positivity)) (h.liveRt hl)
lemma selForward(h:B.Good D) {i:B.Inc} (hl:B.live D (B.carrier i)):
  ∀N:ℕ,∃k≥N,B.sel D (R.pt i k):=
 cofinalEvents (A:=fun k=>B.sel D (R.pt i k)) (rtPos h hl) (((h.all i).cp.transfer (R.cntPlusLim D i) (h.rtLim i)))
include R in
lemma exSel(h:B.Good D){l:B.Car}(hl:B.live D l):
  ∃p:B.Nd,B.sel D p∧B.rAt p (B.role l)=l:=by
 obtain⟨k,_,hk⟩:=R.selForward h (by rwa[B.carRep]) 0
 exact⟨_,hk,(R.ptLab (B.rep l) k).trans (B.carRep l)⟩
end Rtd.Rte
end RC.FR
end

section
open Filter Topology Finset
open scoped Classical
namespace RC.FR
open Arrays
abbrev Τ:=ℕ×ℕ×Idx
def typ(K:ℕ):Filter Τ where
 sets:={s | ∀ε:ℝ,0<ε->∀ᶠ T:ℕ in atTop,∀ᶠ R in U,
  (((box 0 (K*R)).filter (fun q=>(T,R,q) ∉ s)).card:ℝ)<ε*(R:ℝ)^2}
 univ_sets:=by
  intro ε hε
  refine .of_forall fun T=>?_
  filter_upwards[(evGt 0).filter_mono ULe] with R hR
  simp only[Set.mem_univ,not_true_eq_false,filter_false,card_empty,Nat.cast_zero]
  positivity
 sets_of_superset:=by
  intro s t hs hst ε hε
  filter_upwards[hs ε hε] with T ht
  filter_upwards[ht] with R hR
  apply lt_of_le_of_lt _ hR
  exact Nat.cast_le.mpr (cardLe (monotone_filter_right _ fun _ _ ht=>fun hs'=>ht (hst hs')))
 inter_sets:=by
  intro s t hs ht ε hε
  filter_upwards[hs _ (half_pos hε),ht _ (half_pos hε)] with T hs' ht'
  filter_upwards[hs',ht'] with R a b
  let B:=box 0 (K*R)
  refine lt_of_le_of_lt (b:=(((B.filter (fun q=>(T,R,q) ∉ s)).card +
   (B.filter (fun q=>(T,R,q) ∉ t)).card:ℕ):ℝ)) ?_ ?_
  ·apply Nat.cast_le.mpr
   refine le_trans (cardLe ?_) (card_union_le _ _)
   intro q hq
   simp only[memFilt,Set.mem_inter_iff,mem_union] at hq ⊢
   tauto
  rw[Nat.cast_add]
  linarith
lemma evtTyp{K:ℕ}{P:Τ->Prop}:(∀ᶠ x in typ K,P x)↔∀ε:ℝ,0<ε->∀ᶠ T:ℕ in atTop,∀ᶠ R in U,
  (((box 0 (K*R)).filter (fun q=>¬P (T,R,q))).card:ℝ)<ε*(R:ℝ)^2:=Iff.rfl
lemma typGlobal(K:ℕ):LimF (fun x:Τ=>x.2.1) (typ K) U:=by
 refine tendsto_def.mpr fun s hs=>evtTyp.mpr fun ε hε=>?_
 refine .of_forall fun _=>?_
 filter_upwards[hs,(evGt 0).filter_mono ULe] with R hr hR
 simp only[hr,not_true_eq_false,filter_false,card_empty,Nat.cast_zero]
 positivity
lemma typLoc(K:ℕ):LimF (fun x:Τ=>x.1) (typ K) atTop:=by
 refine tendsto_def.mpr fun s hs=>evtTyp.mpr fun ε hε=>?_
 filter_upwards[hs] with T ht
 filter_upwards[(evGt 0).filter_mono ULe] with R hR
 simp only[ht,not_true_eq_false,filter_false,card_empty,Nat.cast_zero]
 positivity
lemma typCtr(K:ℕ):
  ∀ᶠ x in typ K,x.2.2∈box 0 (K*x.2.1):=by
 refine evtTyp.mpr fun ε hε=>.of_forall fun T=>?_
 filter_upwards[(evGt 0).filter_mono ULe] with R hR
 apply lt_of_le_of_lt (b:=0)
 ·apply Nat.cast_nonpos.mpr
  apply card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  simp only[memFilt] at hq
  exact hq.2 hq.1
 positivity
end RC.FR
end

end
