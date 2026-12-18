import Mathlib
import Conjectures.Cuts.Refute2c41be6408eb73b2ab9e9237.Score

/- Apache-2.0. Adapted from @cole-dav (with Claude, Anthropic), proofs/oeis-a391791.lean
   https://github.com/lefttosolve2/open-math-agents/pull/303798
   Revision feee5fdc907397d1ea23ba0af4b26662b798923f. Original disproof by @cole-dav.
   Changes by Lucifer-St with Codex for Goldbach: separate modules, local game definition,
   formatting and version adjustments, and a List to Finset equivalence proof at the entry.
   Problem by Ruediger Jehn, OEIS A391791. Platform statement adapted from
   The Formal Conjectures Authors, FormalConjectures/OEIS/391791.lean (Apache-2.0).
-/

/- Part: Token -/
noncomputable section
namespace TwoBasket.Token
open OMA.B8
open OMA.S_oeis_a391791 (U best P Q R S8 X5 ad9 K5 P_add_Q)
def rk (S:Finset ℕ) (i:ℕ):ℕ:=(S.filter (i < ·)).card
lemma mem_top {a:ℕ} {S:Finset ℕ} {i:ℕ}:i∈ top a S↔ i∈ S∧ rk S i < a:=by
 simp [top,rk]
lemma au2 {S:Finset ℕ} {i j:ℕ} (hj:j∈ S) (hij:i < j):rk S j < rk S i:=by
 apply B53
 refine ⟨fun k hk=>?_,fun h=>?_⟩
 ·simp only [A11] at hk ⊢
  exact ⟨hk.1,hij.trans hk.2⟩
 ·have:=h (Finset.mem_filter.mpr ⟨hj,hij⟩)
  simp at this
lemma bg9 {S:Finset ℕ} {i:ℕ} (hi:i∈ S):rk S i < S.card:=by
 apply B53
 refine ⟨B47 _ _,fun h=>?_⟩
 have:=h hi
 simp at this
lemma ad1 {S:Finset ℕ} {i y:ℕ} (hy:y∈ S) (h:i < y) :
  rk (S.erase y) i+1=rk S i:=by
 unfold rk
 rw [B98]
 exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hy,h⟩)
lemma ac6 {S:Finset ℕ} {i y:ℕ} (h:y≤ i):rk (S.erase y) i=rk S i:=by
 unfold rk
 rw [B98,C11]
 simp [h]
lemma az0 (S:Finset ℕ):∀ a < S.card,∃ i∈ S,rk S i=a:=by
 induction S using Finset.induction_on_max with
 | empty=>simp
 | insert m S hm ih =>
  have hmS:m ∉ S:=fun h=>lt_irrefl _ (hm m h)
  intro a ha
  rw [Finset.card_insert_of_notMem hmS] at ha
  cases a with
  | zero =>
   refine ⟨m,B40 _ _,?_⟩
   unfold rk
   rw [B97,Finset.filter_eq_empty_iff]
   intro x hx
   rcases Finset.mem_insert.mp hx with rfl | hx
   ·simp
   ·exact not_lt.mpr (hm x hx).le
  | succ a =>
   obtain ⟨i,hi,hr⟩:=ih a (by omega)
   refine ⟨i,B57 hi,?_⟩
   rw [← ad1 (B40 m S) (hm i hi),Finset.erase_insert hmS,hr]
lemma cq4 {S:Finset ℕ} {i j:ℕ} (hi:i∈ S) (hj:j∈ S) (h:rk S i=rk S j):i=j:=by
 rcases B11 i j with h1 | h1 | h1
 ·have:=au2 hj h1;omega
 ·exact h1
 ·have:=au2 hi h1;omega
lemma top_zero (S:Finset ℕ):top 0 S=∅:=by
 ext i;simp [mem_top]
lemma bp0 {S:Finset ℕ} {a i:ℕ} (hi:i∈ S) (hr:rk S i=a) :
  top (a+1) S=insert i (top a S):=by
 ext j
 simp only [Finset.mem_insert,mem_top]
 constructor
 ·rintro ⟨h1,h2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
  ·exact Or.inr ⟨h1,h⟩
  ·exact Or.inl (cq4 h1 hi (h.trans hr.symm))
 ·rintro (rfl | ⟨h1,h2⟩)
  ·exact ⟨hi,by omega⟩
  ·exact ⟨h1,by omega⟩
lemma cc6 {S:Finset ℕ} {a y:ℕ} (h:y∈ top a S) :
  (top a S).erase y=top (a-1) (S.erase y):=by
 obtain ⟨hy,hr⟩:=mem_top.mp h
 ext i
 simp only [A87,mem_top]
 rcases B11 i y with h1 | h1 | h1
 ·have:=ad1 hy h1
  constructor
  ·rintro ⟨h2,h3,h4⟩;exact ⟨⟨h2,h3⟩,by omega⟩
  ·rintro ⟨⟨h2,h3⟩,h4⟩;exact ⟨h2,h3,by omega⟩
 ·simp [h1]
 ·rw [ac6 h1.le]
  constructor
  ·rintro ⟨h2,h3,h4⟩
   have:=au2 h3 h1
   exact ⟨⟨h2,h3⟩,by omega⟩
  ·rintro ⟨⟨h2,h3⟩,h4⟩;exact ⟨h2,h3,by omega⟩
lemma ch7 {S:Finset ℕ} {a y:ℕ} (hy:y∈ S) (h:y ∉ top a S) :
  top a S=top a (S.erase y):=by
 have hr:a≤ rk S y:=by
  by_contra hc;exact h (mem_top.mpr ⟨hy,by omega⟩)
 ext i
 simp only [A87,mem_top]
 rcases B11 i y with h1 | h1 | h1
 ·have h2:=ad1 hy h1
  have h3:=au2 hy h1
  constructor <;> rintro ⟨_,h4⟩ <;> omega
 ·subst h1;simp;intro _;omega
 ·rw [ac6 h1.le]
  constructor
  ·rintro ⟨h3,h4⟩;exact ⟨⟨by omega,h3⟩,h4⟩
  ·rintro ⟨⟨_,h3⟩,h4⟩;exact ⟨h3,h4⟩
lemma G7 {s:cs8} (h:s.cs7.Nonempty) (b:Bool):ct3 s b∈ s.cs7:=by
 obtain ⟨k,hk⟩:∃ k,s.cs7.card=k+1:=⟨s.cs7.card-1,by have:=h.card_pos;omega⟩
 unfold ct3
 rw [hk]
 cases b
 ·exact (K5 k s.cs7 s.x s.y h).2.1
 ·exact (K5 k s.cs7 s.x s.y h).1.1
lemma ap3 (s:cs8) (b:Bool):(run s [b]).cs7=s.cs7.erase (ct3 s b):=by
 cases b <;> simp [run,cs8.put]
lemma af6 {s:cs8} {m:ℕ} (h:s.cs7.card=m+1) (b:Bool) :
  (run s [b]).cs7.card=m:=by
 rw [ap3,A24 (G7 (Finset.card_pos.mp (by omega)) b),h]
 rfl
lemma ac0 {s:cs8} {h:A8} {m:ℕ} (hm:h.length+m=s.cs7.card) :
  (run s h).cs7.card=m:=by
 induction h generalizing m with
 | nil=>simpa [run] using hm.symm
 | cons b h ih =>
  have:=ih (m:=m+1) (by simp only [A02] at hm;omega)
  exact af6 this b
lemma an5 {s:cs8} {m:ℕ} (hm:s.cs7.card=m+1) (i:ℕ) :
  rho i s=avg fun b=>if ct3 s b=i then ct1 s [b] else rho i (run s [b]):=by
 have ht:=af6 hm true
 have hf:=af6 hm false
 have key:∀ (S:Finset ℕ) (x y:ℕ),
   (P m S x y:ℝ)+Q m S x y=2*2^m:=fun S x y=>by
  have:=P_add_Q m S x y
  rw [A54] at this
  have h2:((P m S x y+Q m S x y:ℕ):ℝ)=((2^m*2:ℕ):ℝ):=by rw [this]
  push_cast at h2;linarith
 have hpow:(2:ℝ)^m≠0:=by positivity
 have h1:(if ct3 s true=i then ct1 s [true] else rho i (run s [true])) =
   ((if ct3 s true=i then S8 best m (s.cs7.erase i) (s.x+i) s.y
    else ad9 best i m (s.cs7.erase (ct3 s true)) (s.x+ct3 s true) s.y:ℕ):ℝ)/2^m
    - 1:=by
  split_ifs with h
  ·have k:=key (s.cs7.erase i) (s.x+i) s.y
   simp only [ct1,sg,q1,ht,if_true,A82]
   simp only [run,cs8.put,if_true,h]
   rw [show S8 best m (s.cs7.erase i) (s.x+i) s.y=P m (s.cs7.erase i) (s.x+i) s.y
    from rfl,A54]
   field_simp
   linarith
  ·simp only [rho,ht]
   simp [run,cs8.put,R]
 have h2:(if ct3 s false=i then ct1 s [false] else rho i (run s [false])) =
   ((if ct3 s false=i then X5 best m (s.cs7.erase i) s.x (s.y+i)
    else ad9 best i m (s.cs7.erase (ct3 s false)) s.x (s.y+ct3 s false):ℕ):ℝ)/2^m
    - 1:=by
  split_ifs with h
  ·have k:=key (s.cs7.erase i) s.x (s.y+i)
   simp only [ct1,sg,q1,hf,A39,if_false]
   simp only [run,cs8.put,A39,if_false,h]
   rw [show X5 best m (s.cs7.erase i) s.x (s.y+i)=Q m (s.cs7.erase i) s.x (s.y+i)
    from rfl,A54]
   field_simp
   linarith
  ·simp only [rho,hf]
   simp [run,cs8.put,R]
 simp only [avg]
 rw [h1,h2]
 simp only [rho,hm,R,ad9]
 have e1:best (m+1) s.cs7 s.x s.y true=ct3 s true:=by simp [ct3,hm]
 have e2:best (m+1) s.cs7 s.x s.y false=ct3 s false:=by simp [ct3,hm]
 rw [e1,e2,A54]
 push_cast
 field_simp
 ring
lemma cr9 (s:cs8) (b:Bool) (m a:ℕ) (h:A8) :
  V (ct1 s) m a (h ++ [b])=V (ct1 (run s [b])) m a h:=by
 have hr:∀ h:A8,run s (h ++ [b])=run (run s [b]) h:=by
  intro h
  induction h with
  | nil=>rfl
  | cons c h ih=>simp only [A28,run,ih]
 induction m generalizing a h with
 | zero=>rfl
 | succ m ih =>
  simp only [V]
  apply O6
  intro c
  have e:ct1 s (c :: (h ++ [b]))=ct1 (run s [b]) (c :: h):=by
   simp only [ct1];rw [← A28,hr]
  rw [e]
  congr 1
  funext k
  exact ih k (c :: h)
lemma cg3 {s:cs8} {m:ℕ} (hm:s.cs7.card=m+1) (a:ℕ) :
  M s a=avg fun b=>bell (ct1 s [b]) m a (M (run s [b])):=by
 unfold M
 rw [hm]
 simp only [V]
 apply O6
 intro b
 congr 1
 funext c
 rw [af6 hm b]
 exact cr9 s b m c []
lemma aw7 {s:cs8} {m:ℕ} (hm:s.cs7.card=m+1) (a:ℕ) :
  ∑ i∈ top a s.cs7,rho i s=avg fun b =>
   if ct3 s b∈ top a s.cs7
   then ct1 s [b]+∑ i∈ top (a-1) (run s [b]).cs7,rho i (run s [b])
   else ∑ i∈ top a (run s [b]).cs7,rho i (run s [b]):=by
 have h1:∑ i∈ top a s.cs7,rho i s=avg fun b=>∑ i∈ top a s.cs7,
   if ct3 s b=i then ct1 s [b] else rho i (run s [b]):=by
  simp only [avg]
  rw [← A96,Finset.sum_div]
  exact A42 rfl fun i _=>an5 hm i
 rw [h1]
 apply O6
 intro b
 have hc:=G7 (s:=s) (Finset.card_pos.mp (by omega)) b
 rw [ap3]
 split_ifs with h
 ·rw [← B27 _ _ h,A09 rfl,cc6 h]
  congr 1
  refine A42 rfl fun i hi=>A08 ?_
  rintro rfl
  simp [mem_top] at hi
 ·rw [← ch7 hc h]
  refine A42 rfl fun i hi=>A08 ?_
  rintro rfl
  exact h hi
lemma ah3 {s:cs8} (h:s.cs7.Nonempty) (b:Bool) {a:ℕ} (ha:s.cs7.card≤ a) :
  ct3 s b∈ top a s.cs7 :=
 mem_top.mpr ⟨G7 h b,B18 (bg9 (G7 h b)) ha⟩
lemma bj6 (ho:bc6):ag0:=by
 intro s a ha
 induction hm:s.cs7.card generalizing s a with
 | zero =>
  have:s.cs7=∅:=Finset.card_eq_zero.mp hm
  simp [M,this,V,top]
 | succ m ih =>
  rw [cg3 hm,aw7 hm]
  apply O6
  intro b
  have hne:s.cs7.Nonempty:=Finset.card_pos.mp (by omega)
  have hc:=G7 hne b
  have hcb:=af6 hm b
  have IH:∀ c≤ m,M (run s [b]) c=∑ i∈ top c (run s [b]).cs7,rho i (run s [b]) :=
   fun c hc=>ih (run s [b]) c (by omega) hcb
  unfold bell
  by_cases h0:a=0
  ·subst h0
   simp [top_zero,IH 0 (A33 _)]
  rw [A08 h0]
  by_cases h1:a=m+1
  ·rw [A09 h1,A09 (ah3 hne b (by omega)),IH _ (by omega)]
  rw [A08 h1,IH _ (by omega),IH _ (by omega)]
  obtain ⟨c,rfl⟩:∃ c,a=c+1:=⟨a-1,by omega⟩
  obtain ⟨i,hi,hr⟩:=az0 (run s [b]).cs7 c (by omega)
  have hit:i ∉ top c (run s [b]).cs7:=fun h=>by have:=(mem_top.mp h).2;omega
  rw [A88,bp0 hi hr,B69 hit]
  rw [ap3] at hi hr
  have hiS:=B15 hi
  have hne':=B41 hi
  obtain ⟨o1,o2⟩:=ho s b i hi
  split_ifs with h
  ·have hy:=(mem_top.mp h).2
   have:i < ct3 s b:=by
    by_contra hlt
    have h3:ct3 s b < i:=by omega
    rw [ac6 h3.le] at hr
    have:=au2 hiS h3
    omega
   exact A91 (by linarith [o1 this])
  ·have hy:c+1≤ rk s.cs7 (ct3 s b):=by
    by_contra hlt;exact h (mem_top.mpr ⟨hc,by omega⟩)
   have:ct3 s b < i:=by
    by_contra hlt
    have h3:i < ct3 s b:=by omega
    have h4:=ad1 hc h3
    have:=au2 hc h3
    omega
   exact B07 (by linarith [o2 this])
lemma ck2 (hq:ag0) {s:cs8} {m:ℕ} (hm:s.cs7.card=m+1) {a:ℕ}
  (ha:a≤ m+1) :
  M s a=avg fun b=>if ct3 s b∈ top a s.cs7 then ct1 s [b]+M (run s [b]) (a-1)
   else M (run s [b]) a:=by
 rw [hq s a (by omega),aw7 hm]
 apply O6
 intro b
 have hcb:=af6 hm b
 split_ifs with h
 ·rw [hq _ _ (by omega)]
 ·have:a≤ m:=by
   by_contra hc
   exact h (ah3 (Finset.card_pos.mp (by omega)) b (by omega))
  rw [hq _ _ (by omega)]
lemma as5 {s:cs8} {a:ℕ} (ha:a≤ s.cs7.card) {h:A8} {m:ℕ}
  (hm:h.length+m=s.cs7.card):ct6 s a h≤ m:=by
 induction h generalizing m with
 | nil =>
  simp only [A53,ct6] at hm ⊢
  omega
 | cons b h ih =>
  have hm':h.length+(m+1)=s.cs7.card:=by
   simp only [A02] at hm;omega
  have h1:=ih hm'
  have h2:=ac0 hm'
  simp only [ct6]
  split_ifs with hc
  ·omega
  ·by_contra hlt
   exact hc (ah3 (Finset.card_pos.mp (by omega)) b (by omega))
lemma av4:bb0:=by
 intro s a a' haa
 induction a',haa using Nat.le_induction with
 | base=>exact fun _=>A12
 | succ c hc ih =>
  intro h
  have h1:=ih (by omega)
  have h2:=cg4 (ct1 s) s.cs7.card [] c (by omega)
  have h3:token s (c+1)≤ token s c:=by
   simp only [token,M];linarith
  exact h3.trans h1
lemma an4 (hq:ag0) {s:cs8} {a i:ℕ} (hi:i∈ s.cs7)
  (hr:rk s.cs7 i=a):token s a=rho i s:=by
 have:=bg9 hi
 have hit:i ∉ top a s.cs7:=fun h=>by have:=(mem_top.mp h).2;omega
 rw [token,hq s _ (by omega),hq s _ (by omega),bp0 hi hr,B69 hit]
 ring
lemma aq7 (hq:ag0):ai2:=by
 intro n hn
 apply an4 hq
 ·simp only [ct5,A87,A38,mid];omega
 ·have:((ct5 n).cs7.filter (mid n-1 < ·))=Finset.Icc (mid n+1) n:=by
   ext j
   rw [A11]
   simp only [ct5,A87,A38,mid];omega
  rw [rk,this,A86];omega
lemma as4 (ho:bc6) (hq:ag0):av3:=by
 intro s a b hacc _ hcard
 have hacc':ct3 s b∈ top a s.cs7:=hacc
 have hqu:ct6 s a [b]=a-1:=by
  change (if ct3 s b∈ top a s.cs7 then a-1 else a)=a-1
  rw [A09 hacc']
 rw [hqu] at hcard ⊢
 obtain ⟨i,hi,hr⟩:=az0 (run s [b]).cs7 (a-1) (by omega)
 rw [an4 hq hi hr]
 rw [ap3] at hi hr
 refine (ho s b i hi).1 ?_
 have hy:=(mem_top.mp hacc').2
 have hne:=B41 hi
 by_contra hlt
 have h3:ct3 s b < i:=by omega
 rw [ac6 h3.le] at hr
 have:=au2 (B15 hi) h3
 omega
lemma bi4 (hq:ag0) {s:cs8} {m:ℕ} (hm:s.cs7.card=m+1) {a:ℕ}
  (ha:a≤ m) (G:Bool→ ℝ)
  (hacc:∀ b,ct3 s b∈ top a s.cs7→ G b≤ token (run s [b]) (a-1))
  (hrej:∀ b,ct3 s b ∉ top a s.cs7 →
   G b≤ ct1 s [b]∨(a+1≤ m∧ G b≤ token (run s [b]) a)) :
  avg G≤ token s a:=by
 have key:avg G+M s a≤ M s (a+1):=by
  rw [ck2 hq hm (by omega),cg3 hm (a+1)]
  have e:∀ f g:Bool→ ℝ,avg f+avg g=avg fun b=>f b+g b:=by
   intro f g;unfold avg;ring
  rw [e]
  apply M4
  intro b
  have h1:ct1 s [b]+M (run s [b]) a≤ bell (ct1 s [b]) m (a+1) (M (run s [b])):=by
   unfold bell
   rw [A08 (by omega),A88]
   split_ifs
   ·exact A12
   ·exact A07 _ _
  have h2:a+1≤ m →
    M (run s [b]) (a+1)≤ bell (ct1 s [b]) m (a+1) (M (run s [b])):=by
   intro h
   unfold bell
   rw [A08 (by omega),A08 (by omega)]
   exact A03 _ _
  split_ifs with h
  ·have h3:=hacc b h
   have:a≠0:=by rintro rfl;simp [top_zero] at h
   rw [token,Nat.sub_add_cancel (by omega)] at h3
   linarith
  ·rcases hrej b h with h3 | ⟨h3,h4⟩
   ·linarith
   ·have:=h2 h3
    rw [token] at h4
    linarith
 rw [token];linarith
lemma bf2 {m:ℕ} {h:A8} {F:A8→ ℝ} {c:ℝ}
  (H:∀ p:A8,p.length=h.length+m→ h <:+ p→ F p≤ c):A9 m h F≤ c:=by
 induction m generalizing h with
 | zero=>exact H h (by simp) A06
 | succ m ih =>
  simp only [A9]
  have:∀ b,A9 m (b :: h) F≤ c:=fun b=>ih fun p hp hs =>
   H p (by simp only [A02] at hp;omega) ((A10 b h).trans hs)
  unfold avg;linarith [this true,this false]
lemma D4 {m:ℕ} {h:A8} {F G:A8→ ℝ}
  (H:∀ p:A8,p.length=h.length+m→ F p=G p):A9 m h F=A9 m h G:=by
 induction m generalizing h with
 | zero=>exact H h (by simp)
 | succ m ih =>
  simp only [A9]
  exact O6 fun b=>ih fun p hp=>H p (by simp only [A02] at hp;omega)
open Classical in
lemma ag4 {σ:A8→ Prop} {X:A8→ ℝ} {p:A8}
  (H:∀ h',h' <:+ p→ h'≠ []→ ¬ σ h'):B5 (fun h=>if σ h then X h else 0) p=0:=by
 induction p with
 | nil=>rfl
 | cons b p ih =>
  simp only [B5]
  rw [A08 (H _ A06 (by simp)),
   ih fun h' h1 h2=>H h' (h1.trans (A10 b p)) h2,A70]
open Classical in
lemma L7 {σ:A8→ Prop} {X:A8→ ℝ} {p h:A8} (hp:h <:+ p) (h0:h≠ [])
  (hσ:σ h) (H:∀ h',h' <:+ p→ σ h'→ h'=h) :
  B5 (fun h=>if σ h then X h else 0) p=X h:=by
 induction p with
 | nil=>exact absurd (List.suffix_nil.mp hp) h0
 | cons b p ih =>
  simp only [B5]
  rcases List.suffix_cons_iff.mp hp with rfl | hs
  ·rw [A09 hσ,ag4,A70]
   intro h' h1 _ h3
   have:=H h' (h1.trans (A10 b p)) h3
   subst this
   have:=h1.length_le
   simp at this
  ·rw [ih hs fun h' h1 h2=>H h' (h1.trans (A10 b p)) h2,A08,A84]
   intro h3
   have:=H _ A06 h3
   subst this
   have:=hs.length_le
   simp at this
open Classical in
lemma bg6 (hq:ag0):be6:=by
 intro s a σ T a' ha hσ hT hσ1 hσT hTa
 set F:A8→ ℝ:=fun h =>
   B5 (fun h'=>if σ h' then ct1 s h' else 0) h +
   ∑ t∈(h.tails.toFinset).filter (fun t=>T t∧ ∀ h',h' <:+ t→ ¬ σ h'),
    token (run s t) (a' t) with hF
 have spent:∀ p h:A8,p.length=s.cs7.card→ h <:+ p→ σ h→ F p=ct1 s h:=by
  intro p h hp hs h1
  simp only [hF]
  rw [L7 hs (hσ h h1).1 h1 fun h' h2 h3=>hσ1 p h' h hp h2 hs h3 h1,
   B04,A70]
  intro t ht
  exfalso
  simp only [A11,List.mem_toFinset,List.mem_tails] at ht
  obtain ⟨h2,h3,h4⟩:=ht
  rcases A46 h2 hs with h5 | h5
  ·have:=hσT h t h1 h3 h5
   subst this
   exact h4 t A06 h1
  ·exact h4 h h5 h1
 have stopped:∀ p h:A8,p.length=s.cs7.card→ h <:+ p→ T h →
   (∀ h',h' <:+ h→ ¬ σ h')→ F p=token (run s h) (a' h):=by
  intro p h hp hs h1 h2
  simp only [hF]
  rw [ag4,A84]
  ·have:(p.tails.toFinset).filter (fun t=>T t∧ ∀ h',h' <:+ t→ ¬ σ h')={h}:=by
    ext t
    simp only [A11,List.mem_toFinset,List.mem_tails,Finset.mem_singleton]
    constructor
    ·rintro ⟨h3,h4,_⟩
     exact (hT p hp).unique ⟨h3,h4⟩ ⟨hs,h1⟩
    ·rintro rfl;exact ⟨hs,h1,h2⟩
   rw [this,Finset.sum_singleton]
  ·intro h' h3 _ h4
   rcases A46 h3 hs with h5 | h5
   ·exact h2 h' h5 h4
   ·have:=hσT h' h h4 h1 h5
    subst this
    exact h2 h A06 h4
 have hstop:∀ (m:ℕ) (h:A8),h.length+m=s.cs7.card→ T h →
   (∀ h',h' <:+ h→ ¬ σ h')→ A9 m h F≤ token (run s h) (ct6 s a h):=by
  intro m h hm h1 h2
  obtain ⟨_,h3,h4⟩:=hTa h h1 h2
  refine bf2 fun p hp hs=>?_
  rw [stopped p h (by omega) hs h1 h2]
  exact av4 _ _ _ h3 h4
 have room:∀ (m:ℕ) (h:A8),h.length+m=s.cs7.card →
   (∀ h',h' <:+ h→ ¬ σ h'∧ ¬ T h')→ ct6 s a h < m:=by
  intro m
  induction m with
  | zero =>
   intro h hm hu
   obtain ⟨t,⟨h1,h2⟩,_⟩:=hT h (by omega)
   exact absurd h2 (hu t h1).2
  | succ m ih =>
   intro h hm hu
   have hle:=as5 (a:=a) (by omega) hm
   by_contra hlt
   have hc:=ac0 hm
   have hacc:ct3 (run s h) true∈ top (ct6 s a h) (run s h).cs7 :=
    ah3 (Finset.card_pos.mp (by omega)) true (by omega)
   have hm':(true :: h).length+m=s.cs7.card:=by
    simp only [A02];omega
   have hqu:ct6 s a (true :: h)=m:=by
    simp only [ct6];rw [A09 hacc];omega
   have hnσ:¬ σ (true :: h):=fun h1=>(hσ _ h1).2 hacc
   have hun:∀ h',h' <:+ true :: h→ ¬ σ h':=by
    intro h' h1
    rcases List.suffix_cons_iff.mp h1 with rfl | h1
    ·exact hnσ
    ·exact (hu h' h1).1
   have hnT:¬ T (true :: h):=by
    intro h1
    obtain ⟨_,h3,h4⟩:=hTa _ h1 hun
    rw [ac0 hm'] at h4
    omega
   have:=ih (true :: h) hm' fun h' h1=>⟨hun h' h1,by
    rcases List.suffix_cons_iff.mp h1 with rfl | h1
    ·exact hnT
    ·exact (hu h' h1).2⟩
   omega
 have main:∀ (m:ℕ) (h:A8),h.length+m=s.cs7.card →
   (∀ h',h' <:+ h→ ¬ σ h'∧ ¬ T h')→ A9 m h F≤ token (run s h) (ct6 s a h):=by
  intro m
  induction m with
  | zero=>intro h hm hu;exact absurd (room 0 h hm hu) (by omega)
  | succ m ih =>
   intro h hm hu
   have hro:=room _ h hm hu
   have hc:=ac0 hm
   have hm':∀ b,(b :: h).length+m=s.cs7.card:=fun b=>by
    simp only [A02];omega
   have hkeep:∀ b,¬ σ (b :: h) →
     A9 m (b :: h) F≤ token (run s (b :: h)) (ct6 s a (b :: h)) ∧
      ct6 s a (b :: h) < m:=by
    intro b h1
    have hun:∀ h',h' <:+ b :: h→ ¬ σ h':=by
     intro h' h2
     rcases List.suffix_cons_iff.mp h2 with rfl | h2
     ·exact h1
     ·exact (hu h' h2).1
    by_cases h2:T (b :: h)
    ·obtain ⟨_,h3,h4⟩:=hTa _ h2 hun
     rw [ac0 (hm' b)] at h4
     exact ⟨hstop m _ (hm' b) h2 hun,by omega⟩
    ·have hu':∀ h',h' <:+ b :: h→ ¬ σ h'∧ ¬ T h':=fun h' h3=>⟨hun h' h3,by
      rcases List.suffix_cons_iff.mp h3 with rfl | h3
      ·exact h2
      ·exact (hu h' h3).2⟩
     exact ⟨ih _ (hm' b) hu',room _ _ (hm' b) hu'⟩
   simp only [A9]
   refine bi4 hq hc (by omega) _ ?_ ?_
   ·intro b hb
    have:=(hkeep b fun h1=>(hσ _ h1).2 hb).1
    have e:ct6 s a (b :: h)=ct6 s a h-1:=by
     simp only [ct6];rw [A09 hb]
    rw [e] at this
    exact this
   ·intro b hb
    by_cases h1:σ (b :: h)
    ·left
     refine bf2 fun p hp hs=>?_
     rw [spent p _ (by rw [hp,hm' b]) hs h1]
     exact A12
    ·right
     have:=hkeep b h1
     have e:ct6 s a (b :: h)=ct6 s a h:=by
      simp only [ct6];rw [A08 hb]
     rw [e] at this
     exact ⟨this.2,this.1⟩
 change A9 s.cs7.card [] F≤ token s a
 have h0:∀ h',h' <:+ ([]:A8)→ ¬ σ h':=by
  intro h' h1 h2
  exact (hσ h' h2).1 (List.suffix_nil.mp h1)
 by_cases hT0:T []
 ·exact hstop _ [] (by simp) hT0 h0
 ·refine main _ [] (by simp) fun h' h1=>⟨h0 h' h1,?_⟩
  rw [List.suffix_nil.mp h1];exact hT0
open Classical in
lemma ae6 {f g:A8→ ℝ} {p:A8}
  (H:∀ h',h' <:+ p→ h'≠ []→ f h'=g h'):B5 f p=B5 g p:=by
 induction p with
 | nil=>rfl
 | cons b p ih =>
  simp only [B5]
  rw [H _ A06 (by simp),
   ih fun h' h1 h2=>H h' (h1.trans (A10 b p)) h2]
open Classical in
lemma bi0 (hw:be6):az6:=by
 intro s a σ ha hσ h1
 set σ':A8→ Prop:=fun h=>h≠ []∧ h.length≤ s.cs7.card∧ σ h with hσ'
 have:=hw s a σ' (fun h=>h.length=s.cs7.card) (fun _=>0) ha
  (fun h h2=>⟨h2.1,hσ h h2.2.2⟩)
  (fun h hl=>⟨h,⟨A06,hl⟩,fun t ht=>ht.1.eq_of_length (by rw [ht.2,hl])⟩)
  (fun h h₁ h₂ hl s1 s2 t1 t2 =>
   (h1 h hl).unique ⟨s1,t1.1,t1.2.2⟩ ⟨s2,t2.1,t2.2.2⟩)
  (fun h t h2 h3 h4=>h4.eq_of_length (B20 h4.length_le (by rw [h3];exact h2.2.1)))
  (fun h hl hu=>by
   obtain ⟨t,⟨h2,h3,h4⟩,_⟩:=h1 h hl
   exact absurd ⟨h3,hl ▸ h2.length_le,h4⟩ (hu t h2))
 refine A19 (A61 ?_) this
 refine D4 fun p hp=>?_
 have hl:p.length=s.cs7.card:=by simpa using hp
 rw [B04,A70]
 ·refine ae6 fun h' h2 h3=>?_
  have:σ' h'↔ σ h':=⟨fun h=>h.2.2,fun h=>⟨h3,hl ▸ h2.length_le,h⟩⟩
  simp only [this]
 ·intro t ht
  exfalso
  simp only [A11] at ht
  obtain ⟨_,h2,h3⟩:=ht
  obtain ⟨t',⟨h4,h5,h6⟩,_⟩:=h1 t h2
  exact h3 t' h4 ⟨h5,h2 ▸ h4.length_le,h6⟩
end TwoBasket.Token
namespace TwoBasket
open Token
lemma aw8:ag0:=bj6 bh3
lemma ap7:bb0:=av4
lemma switch:be6:=bg6 aw8
lemma spend:az6:=bi0 switch
lemma bv9:av3:=as4 bh3 aw8
lemma bq8:ai2:=aq7 aw8
end TwoBasket
end

/- Part: B9 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Classical
namespace B9
lemma cc0 (n:ℕ) (s:cs8):top (qn n s) s.cs7=s.cs7.filter (mid n < ·):=by
 ext i
 rw [Token.mem_top,A11]
 refine and_congr_right fun hi=>⟨fun h=>?_,fun h=>?_⟩
 ·by_contra hc
  have:qn n s≤ Token.rk s.cs7 i:=by
   refine A47 fun j hj=>?_
   rw [A11] at hj ⊢
   exact ⟨hj.1,by omega⟩
  omega
 ·refine B53 (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i,?_,?_⟩)
  ·intro j hj
   rw [A11] at hj ⊢
   exact ⟨hj.1,by omega⟩
  ·rw [A11];exact ⟨hi,h⟩
  ·simp
lemma as2 {n:ℕ} {s:cs8} (hs:Std n s) (h:A8):Std n (run s h) :=
 ⟨(ct0.E9 s h).trans hs.1,fun hm=>hs.2 (ct0.E9 s h hm)⟩
lemma U9 {s:cs8} {b:Bool} {t:A8} (hl:(b :: t).length≤ s.cs7.card) :
  used s (b :: t)∈(run s t).cs7 :=
 ct0.aa0 (by rw [A02] at hl;omega) b
lemma aa9 {n:ℕ} {s:cs8} (hs:Std n s) {h:A8} (h0:h≠ [])
  (hl:h.length≤ s.cs7.card):1≤ used s h∧ used s h≤ n∧ used s h≠ mid n:=by
 cases h with
 | nil=>exact absurd rfl h0
 | cons b t =>
  have hm:=U9 hl
  have h1:=A38.1 ((as2 hs t).1 hm)
  exact ⟨h1.1,h1.2,fun he=>(as2 hs t).2 (he ▸ hm)⟩
lemma bw8 (n:ℕ) (s:cs8) (b:Bool) (t:A8) (hl:(b :: t).length≤ s.cs7.card) :
  qn n (run s (b :: t)) =
   if mid n < used s (b :: t) then qn n (run s t)-1 else qn n (run s t):=by
 have hm:=U9 hl
 have e:(run s (b :: t)).cs7=(run s t).cs7.erase (used s (b :: t)):=by
  simp only [run,ct0.S5,used]
 unfold qn
 rw [e,B98]
 split_ifs with h
 ·exact A24 (A11.2 ⟨hm,h⟩)
 ·rw [C11 fun hc=>h (A11.1 hc).2]
lemma ak1 (n:ℕ) (s:cs8):∀ h:A8,h.length≤ s.cs7.card →
  ct6 s (qn n s) h=qn n (run s h)
 | [],_=>rfl
 | b :: t,hl=>by
   have ih:=ak1 n s t (by rw [A02] at hl;omega)
   have hm:=U9 hl
   have e:used s (b :: t)∈(run s t).cs7.filter (mid n < ·)↔ mid n < used s (b :: t):=by
    rw [A11];exact ⟨fun h=>h.2,fun h=>⟨hm,h⟩⟩
   rw [bw8 n s b t hl,ct6,ih,cc0]
   by_cases h:mid n < used s (b :: t)
   ·rw [A09 h];exact A09 (e.2 h)
   ·rw [A08 h];exact A08 fun hc=>h (e.1 hc)
lemma an3 (n:ℕ) (s:cs8) {h:A8} (h0:h≠ []) (hl:h.length≤ s.cs7.card) :
  ct7 s (qn n s) h↔ mid n < used s h:=by
 cases h with
 | nil=>exact absurd rfl h0
 | cons b t =>
  have hm:=U9 hl
  rw [ct7,ak1 n s t (by rw [A02] at hl;omega),cc0,
   A11]
  exact ⟨fun h=>h.2,fun h=>⟨hm,h⟩⟩
@[simp] lemma cs6 (ℓ:Bool):wv ℓ []=0:=by simp [wv]
lemma ah7 (ℓ b:Bool) (t:A8):wv ℓ (b :: t)=wv ℓ t+if b=ℓ then 1 else -1:=by
 simp only [wv,List.map_cons,List.sum_cons];ring
lemma cc4 (ℓ:Bool) (z t:A8):wv ℓ (z ++ t)=wv ℓ z+wv ℓ t:=by
 simp [wv]
lemma aj4 (ℓ:Bool) (z:A8):wv ℓ z=cs9.wlk (fun _=>ℓ) 0 z:=by
 induction z with
 | nil=>simp [cs9.wlk]
 | cons b t ih=>rw [ah7,cs9.O4 (A33 _),ih];rfl
lemma ce2 (ℓ:Bool) (z:A8) : |wv ℓ z| ≤ z.length:=by
 rw [aj4];simpa [cs9.el] using cs9.bz7 (ε:=fun _=>ℓ) (m:=0) z
lemma Y4 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ I8 n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=Y4 n s ℓ t
   rw [I8];split_ifs <;> linarith
lemma Y7 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ ab7 n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=Y7 n s ℓ t
   rw [ab7];split_ifs <;> linarith
lemma cq2 {n:ℕ} {s:cs8} {i:ℕ} (hi:i∈ s.cs7) (h:mid n < i):1≤ qn n s :=
 B08.2 ⟨i,A11.2 ⟨hi,h⟩⟩
lemma bh4 {n:ℕ} {s:cs8} (hs:Std n s) (ℓ:Bool):∀ h:A8,
  h.length≤ s.cs7.card →
  bl n (run s h)=bl n s+wv ℓ h/2-I8 n s ℓ h+ab7 n s ℓ h
 | [],_=>by simp [run,I8,ab7]
 | b :: t,hl=>by
   have hl':t.length+1≤ s.cs7.card:=by simpa using hl
   have ih:=bh4 hs ℓ t (by omega)
   have hb:=(aa9 hs (by simp) hl).2.2
   have hc:(((run s (b :: t)).cs7.card:ℕ):ℝ)=(run s t).cs7.card-1:=by
    rw [ct0.E4,ct0.E4,A02]
    rw [A43 hl',A43 (by omega)];push_cast;ring
   have hq:(qn n (run s (b :: t)):ℝ) =
     qn n (run s t)-if mid n < used s (b :: t) then 1 else 0:=by
    rw [bw8 n s b t hl]
    split_ifs with h
    ·rw [A43 (cq2 (U9 hl) h)];simp
    ·simp
   unfold bl at ih ⊢
   rw [hc,hq,ah7,I8,ab7]
   rcases lt_or_gt_of_ne hb with h | h
   ·rw [A08 (by omega:¬ mid n < used s (b :: t))]
    cases b <;> cases ℓ <;> simp [h,A67.2 h.le] <;> linarith
   ·rw [A09 h]
    cases b <;> cases ℓ <;> simp [h,A67.2 h.le] <;> linarith
end B9
open B9 in
lemma std:bo8:=fun n s hs h hl =>
 ⟨as2 hs h,ak1 n s h hl,fun h0=>an3 n s h0 hl,fun ℓ=>bh4 hs ℓ h hl⟩
namespace B9
lemma az1 (ℓ:Bool) (s:cs8):ld (!ℓ) s=-ld ℓ s:=by
 unfold ld;rw [ct0.V6];ring
lemma cg5 (ℓ b:Bool):sg ℓ*sg b=if b=ℓ then 1 else -1:=by
 cases ℓ <;> cases b <;> simp [sg]
lemma W2 (ℓ b:Bool) (s:cs8) (t:A8) :
  ld ℓ (run s (b :: t))=ld ℓ (run s t)+(if b=ℓ then 1 else -1)*used s (b :: t):=by
 rw [← cg5]
 simp only [ld,run,used,ct0.U8];ring
def dev (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>dev n s ℓ t+(if b=ℓ then 1 else -1)*((used s (b :: t):ℝ)-mid n)
def wrong (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>wrong n s ℓ t+if (b=ℓ∧ used s (b :: t) < mid n)∨(b=!ℓ∧ mid n < used s (b :: t))
   then |(used s (b :: t):ℝ)-mid n| else 0
def right (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>right n s ℓ t+if (b=ℓ∧ used s (b :: t) < mid n)∨(b=!ℓ∧ mid n < used s (b :: t))
   then 0 else |(used s (b :: t):ℝ)-mid n|
lemma W8 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ wrong n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=W8 n s ℓ t
   have:=A29 ((used s (b :: t):ℝ)-mid n)
   rw [wrong];split_ifs <;> linarith
lemma aw2 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ right n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=aw2 n s ℓ t
   have:=A29 ((used s (b :: t):ℝ)-mid n)
   rw [right];split_ifs <;> linarith
lemma cc8 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,dev n s ℓ z=right n s ℓ z-wrong n s ℓ z
 | []=>by simp [dev,right,wrong]
 | b :: t=>by
   have ih:=cc8 n s ℓ t
   rw [dev,right,wrong]
   rcases B11 (used s (b :: t)) (mid n) with h | h | h
   ·have h':(used s (b :: t):ℝ)-mid n<0:=sub_neg.2 (by exact_mod_cast h)
    rw [B37 h']
    cases b <;> cases ℓ <;> simp [h,A67.2 h.le] <;> linarith
   ·simp [h];linarith
   ·have h':0<(used s (b :: t):ℝ)-mid n:=sub_pos.2 (by exact_mod_cast h)
    rw [A75 h']
    cases b <;> cases ℓ <;> simp [h,A67.2 h.le] <;> linarith
lemma at8 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,
  ld ℓ (run s z)=ld ℓ s+mid n*wv ℓ z+dev n s ℓ z
 | []=>by simp [run,dev]
 | b :: t=>by
   rw [W2,at8 n s ℓ t,ah7,dev];ring
lemma cp9 (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8) :
  ld ℓ (run s z)=ld ℓ s+mid n*wv ℓ z+right n s ℓ z-wrong n s ℓ z:=by
 rw [at8,cc8];ring
lemma cc3 (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8) :
  ld ℓ s+mid n*wv ℓ z-wrong n s ℓ z≤ ld ℓ (run s z):=by
 rw [cp9];linarith [aw2 n s ℓ z]
lemma af5 {ℓ:Bool} {s:cs8} (h:0≤ ld ℓ s):0≤ ed ℓ s:=by
 by_cases h0:s.lead=0
 ·rw [ed,ct0.al8 h0];simp
 ·exact am1 s ℓ h h0
lemma an2 (ℓ:Bool) (s:cs8) (t:A8) :
  ct1 s (ℓ :: t)=ed ℓ (run s (ℓ :: t)):=rfl
lemma ae7 (ℓ:Bool) (s:cs8) (t:A8) :
  ct1 s ((!ℓ) :: t)=-ed ℓ (run s ((!ℓ) :: t)):=by
 simp only [ct1,ed,ct0.V6];ring
lemma R8 {ℓ:Bool} {s:cs8} {t:A8} (h:0≤ ld ℓ (run s (ℓ :: t))) :
  0≤ ct1 s (ℓ :: t):=af5 h
lemma ag6 {ℓ:Bool} {s:cs8} {t:A8}
  (h:0≤ ld ℓ (run s ((!ℓ) :: t))):ct1 s ((!ℓ) :: t)≤0:=by
 rw [ae7];linarith [af5 h]
@[simp] lemma ac5 (s:cs8) (ℓ:Bool):ct2 s ℓ []:=fun _ ht h0 =>
 absurd (A72.1 ht) h0
lemma al7 {s:cs8} {ℓ:Bool} {t z:A8} (h:ct2 s ℓ z) (ht:t <:+ z) :
  ct2 s ℓ t:=fun u hu h0=>h u (hu.trans ht) h0
lemma M8 {s:cs8} {ℓ b:Bool} {t:A8} :
  ct2 s ℓ (b :: t)↔ ct2 s ℓ t∧0 < ld ℓ (run s (b :: t)):=by
 refine ⟨fun h=>⟨al7 h (A10 b t),h _ A06 (by simp)⟩,
  fun h u hu h0=>?_⟩
 rcases A48.1 hu with rfl | hu
 ·exact h.2
 ·exact h.1 u hu h0
lemma E0 {s:cs8} {ℓ:Bool} {t:A8} (h0:0≤ ld ℓ s) (h:ct2 s ℓ t) :
  0≤ ld ℓ (run s t):=by
 cases t with
 | nil=>exact h0
 | cons b t=>exact (h _ A06 (by simp)).le
lemma an8 {n:ℕ} {s:cs8} (hs:Std n s) (ℓ:Bool) {t:A8}
  (hl:t.length < s.cs7.card):ld ℓ (run s t) < ld ℓ (run s (ℓ :: t)):=by
 have h1:=(aa9 hs (h:=ℓ :: t) (by simp) (by simpa using hl)).1
 have h2:(1:ℝ)≤ used s (ℓ :: t):=by exact_mod_cast h1
 rw [W2,A09 rfl];linarith
lemma an7 {n:ℕ} {s:cs8} (hs:Std n s) {ℓ:Bool} (h0:0≤ ld ℓ s) {t:A8}
  (hl:t.length < s.cs7.card) (h:ct2 s ℓ t):ct2 s ℓ (ℓ :: t) :=
 M8.2 ⟨h,(E0 h0 h).trans_lt (an8 hs ℓ hl)⟩
lemma W0 {n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ} {h:A8} :
  ¬ E3 n s ℓ θ h↔ ¬ hit n s θ h∧ ct2 s ℓ h:=by
 unfold E3;tauto
lemma bv2 (n:ℕ) (s:cs8) (θ:ℝ):¬ hit n s θ []:=fun h=>h.1 rfl
lemma bn2 (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ):¬ E3 n s ℓ θ [] :=
 W0.2 ⟨bv2 n s θ,ac5 s ℓ⟩
structure Vis (H n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8):Prop where
 len:z.length≤ H
 before:∀ t,t <:+ z→ t≠ z→ ¬ hit n s θ t∧ ct2 s ℓ t
 stop:E3 n s ℓ θ z∨ z.length=H
lemma ai3 (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (h:A8) :
  Vis h.length n s ℓ θ (cs9.stp (E3 n s ℓ θ) 0 h) where
 len:=(cs9.I7 _ _ _).length_le
 before t ht hne:=W0.1
  (cs9.S7 ht hne t A06 (A33 _))
 stop:=by
  rcases cs9.aa1 (E3 n s ℓ θ) 0 h with h1 | h1
  ·exact Or.inr (by rw [h1.2])
  ·exact Or.inl h1.2.1
namespace Vis
variable {H n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ} {z:A8}
lemma unique {t u k:A8} (ht:Vis H n s ℓ θ t) (hu:Vis H n s ℓ θ u) (h1:t <:+ k)
  (h2:u <:+ k):t=u:=by
 have key:∀ {t u:A8},Vis H n s ℓ θ t→ Vis H n s ℓ θ u→ t <:+ u→ t=u:=by
  intro t u ht hu h
  by_contra hne
  rcases ht.stop with h3 | h3
  ·exact W0.2 (hu.before t h hne) h3
  ·exact hne (h.eq_of_length (B20 h.length_le (h3 ▸ hu.len)))
 rcases A46 h1 h2 with h | h
 ·exact key ht hu h
 ·exact (key hu ht h).symm
lemma aj6 (h:Vis H n s ℓ θ z) (ho:F9 n s ℓ θ z):z.length=H :=
 h.stop.resolve_left (W0.2 ho)
lemma bi6 {b:Bool} {t:A8} (h:Vis H n s ℓ θ (b :: t)):ct2 s ℓ t :=
 (h.before t (A10 b t) (by simp)).2
lemma bx7 {t:A8} (h:Vis H n s ℓ θ z) (hz:¬ spent n s θ z) (ht:t <:+ z) :
  ¬ hit n s θ t:=by
 by_cases he:t=z
 ·rw [he];exact hz
 ·exact (h.before t ht he).1
lemma be4 {t:A8} (h:Vis H n s ℓ θ z) (hz:¬ spent n s θ z) (ht:t <:+ z)
  (h0:t≠ []) (hr:used s t < mid n):ct1 s t < θ :=
 B09.1 fun hc=>h.bx7 hz ht ⟨h0,hr,hc⟩
lemma br8 (hs:Std n s) (h0:0≤ ld ℓ s) (hH:H≤ s.cs7.card)
  (h:Vis H n s ℓ θ z) (ha:¬ ct2 s ℓ z) :
  ∃ t,z=(!ℓ) :: t∧ ct2 s ℓ t∧0≤ ld ℓ (run s t)∧ ld ℓ (run s z)≤0:=by
 cases z with
 | nil=>exact absurd (ac5 s ℓ) ha
 | cons b t =>
  have hat:=h.bi6
  have hl:t.length < s.cs7.card:=by have:=h.len;rw [A02] at this;omega
  have hb:b=!ℓ:=by
   by_contra hb
   have:b=ℓ:=by cases b <;> cases ℓ <;> simp_all
   exact ha (this ▸ an7 hs h0 hl hat)
  exact ⟨t,by rw [hb],hat,E0 h0 hat,
   A67.1 fun hc=>ha (M8.2 ⟨hat,hc⟩)⟩
lemma R8 (hs:Std n s) (h0:0≤ ld ℓ s) (hH:H≤ s.cs7.card)
  (h:Vis H n s ℓ θ z) {t:A8} (ht:ℓ :: t <:+ z):0≤ ct1 s (ℓ :: t):=by
 have hl:t.length < s.cs7.card:=by
  have:=ht.length_le;have:=h.len;rw [A02] at *;omega
 have hat:ct2 s ℓ t:=(h.before t ((A10 ℓ t).trans ht) fun he=>by
  have:=ht.length_le;rw [he,A02] at this;omega).2
 exact B9.R8 (E0 h0 (an7 hs h0 hl hat))
end Vis
section Mean
variable {K n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ}
lemma F5 {f g:A8→ ℝ} (H:∀ z,Vis (hz K n) n s ℓ θ z→ f z≤ g z) :
  vE K n s ℓ θ f≤ vE K n s ℓ θ g :=
 cs9.C5 fun l hl=>H _ (by
  have h:=ai3 n s ℓ θ (l ++ [])
  rwa [show (l ++ []:A8).length=hz K n by rw [A31,hl]] at h)
lemma af3 {f g:A8→ ℝ} (H:∀ z,Vis (hz K n) n s ℓ θ z→ f z=g z) :
  vE K n s ℓ θ f=vE K n s ℓ θ g :=
 B20 (F5 fun z hz=>(H z hz).le) (F5 fun z hz=>(H z hz).ge)
lemma M6 (c:ℝ):vE K n s ℓ θ (fun _=>c)=c :=
 OMA.B8.C8 _ _ _
lemma Q7 (f g:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>f z+g z)=vE K n s ℓ θ f+vE K n s ℓ θ g:=cs9.C9 _ _ _ _
lemma cg0 (f g:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>f z-g z)=vE K n s ℓ θ f-vE K n s ℓ θ g:=cs9.V8 _ _ _ _
lemma K6 (c:ℝ) (f:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>c*f z)=c*vE K n s ℓ θ f:=cs9.B7 _ _ _ _
lemma bp2 (c:ℝ) (f:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>f z*c)=vE K n s ℓ θ f*c:=cs9.al4 _ _ _ _
lemma aj3 {f:A8→ ℝ} (H:∀ z,Vis (hz K n) n s ℓ θ z→0≤ f z) :
  0≤ vE K n s ℓ θ f:=by
 have:=F5 (f:=fun _=>0) H
 rwa [M6] at this
lemma af0 {f g:A8→ ℝ}
  (H:∀ h:A8,h.length=hz K n→ f (cs9.stp (E3 n s ℓ θ) 0 h)≤ g h) :
  vE K n s ℓ θ f≤ ex (hz K n) g :=
 cs9.C5 fun l hl=>H _ (by simpa using hl)
lemma cr3:vE K n s ℓ θ (wv ℓ)=0:=by
 have:=cs9.ch4 (fun _=>ℓ) (E3 n s ℓ θ) (hz K n) []
 simpa only [vE,ex,aj4,A53] using this
lemma ck9:vE K n s ℓ θ (fun z=>wv ℓ z^2)=vE K n s ℓ θ (fun z=>(z.length:ℝ)):=by
 have:=cs9.cn3 (fun _=>ℓ) (E3 n s ℓ θ) (hz K n) []
 simpa only [vE,ex,aj4,A53,cs9.tau,C22] using this
lemma ca5 :
  vE K n s ℓ θ (fun z=>wv ℓ z^4)≤30*vE K n s ℓ θ (fun z=>(z.length:ℝ)^2):=by
 have:=cs9.bk9 (fun _=>ℓ) (E3 n s ℓ θ) (hz K n) []
 simpa only [vE,ex,aj4,A53,cs9.tau,C22] using this
lemma cj1 (f:A8→ ℝ) (r:ℕ):vE K n s ℓ θ f=ex (hz K n+r) fun k =>
  f (cs9.stp (E3 n s ℓ θ) 0 (k.drop r)) :=
 (cs9.O1 (hz K n) r [] fun h=>f (cs9.stp (E3 n s ℓ θ) 0 h)).symm
end Mean
lemma bh5 (B:ℝ):∃ N:ℕ,1≤ N∧ ∀ n≥ N,1≤(n:ℝ)^(2/3:ℝ) ∧
  B*(n:ℝ)^(2/3:ℝ)≤ n:=by
 have h:Filter.Tendsto (fun n:ℕ=>(n:ℝ)^(1/3:ℝ)) Filter.atTop Filter.atTop :=
  (B02 (by norm_num)).comp A55
 obtain ⟨N,hN⟩:=A92.1 (h.eventually_ge_atTop B)
 refine ⟨max N 1,A03 _ _,fun n hn=>?_⟩
 have h1:(1:ℝ)≤ n:=by exact_mod_cast (A03 _ _).trans hn
 refine ⟨A49 h1 (by norm_num),?_⟩
 have h2:=hN n ((A07 _ _).trans hn)
 have h3:(n:ℝ)=(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(2/3:ℝ):=by
  rw [← A21 (by linarith)];norm_num
 calc B*(n:ℝ)^(2/3:ℝ)≤(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(2/3:ℝ) :=
    A01 h2 (by positivity)
  _=n:=h3.symm
lemma ac9 (K n:ℕ):(hz K n:ℝ)≤ K*(n:ℝ)^(2/3:ℝ)+1 :=
 (B17 (by positivity)).le
lemma be9 (K n:ℕ):(K:ℝ)*(n:ℝ)^(2/3:ℝ)≤ hz K n:=B49 _
lemma ar4 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n) (p:ℕ→ Prop)
  [DecidablePred p] :
  (((Finset.Icc 1 n).filter p).card:ℝ)-ct4 n s≤(s.cs7.filter p).card:=by
 have h1:(Finset.Icc 1 n).filter p⊆ s.cs7.filter p ∪ (Finset.Icc 1 n \ s.cs7):=by
  intro i hi
  rw [A11] at hi
  by_cases hc:i∈ s.cs7 <;> simp [hi.2,hc,A38.1 hi.1]
 have h2:=(A47 h1).trans (B91 _ _)
 have h3:=B25 hs
 rw [A86] at h3
 have h4:(((Finset.Icc 1 n).filter p).card:ℝ) ≤
   (s.cs7.filter p).card+(Finset.Icc 1 n \ s.cs7).card:=by exact_mod_cast h2
 have h5:((Finset.Icc 1 n \ s.cs7).card:ℝ)+s.cs7.card=n:=by
  exact_mod_cast (by omega:(Finset.Icc 1 n \ s.cs7).card+s.cs7.card=n)
 unfold ct4;linarith
lemma room (K:ℕ) (κ:ℝ):∃ N:ℕ,1≤ N∧ ∀ (n:ℕ) (s:cs8),N≤ n→ Early κ n s →
  hz K n+2≤(s.cs7.filter (· < mid n)).card ∧
  hz K n+2≤(s.cs7.filter (mid n < ·)).card∧ hz K n+2≤ s.cs7.card:=by
 obtain ⟨N,hN1,hN⟩:=bh5 (2*(κ+K+5))
 refine ⟨N,hN1,fun n s hn hs=>?_⟩
 obtain ⟨h1,h2⟩:=hN n hn
 have hzl:=ac9 K n
 have hlo:((Finset.Icc 1 n).filter (· < mid n)).card=mid n-1:=by
  have:(Finset.Icc 1 n).filter (· < mid n)=Finset.Ico 1 (mid n):=by
   ext i;simp only [A11,A38,B65];unfold mid;omega
  rw [this,B59]
 have hhi:((Finset.Icc 1 n).filter (mid n < ·)).card=n-mid n:=by
  have:(Finset.Icc 1 n).filter (mid n < ·)=Finset.Ioc (mid n) n:=by
   ext i;simp only [A11,A38,C01];unfold mid;omega
  rw [this,Nat.card_Ioc]
 have hm:=hs.2
 have a1:=ar4 hs.1 (· < mid n)
 have a2:=ar4 hs.1 (mid n < ·)
 rw [hlo] at a1
 rw [hhi] at a2
 have b1:(n:ℝ)/2≤((mid n-1:ℕ):ℝ)+1:=by
  have:n≤2*((mid n-1)+1):=by unfold mid;omega
  have:(n:ℝ)≤2*(((mid n-1:ℕ):ℝ)+1):=by exact_mod_cast this
  linarith
 have b2:(n:ℝ)/2≤((n-mid n:ℕ):ℝ)+2:=by
  have:n≤2*((n-mid n)+2):=by unfold mid;omega
  have:(n:ℝ)≤2*(((n-mid n:ℕ):ℝ)+2):=by exact_mod_cast this
  linarith
 have c1:hz K n+2≤(s.cs7.filter (· < mid n)).card:=by
  have:(hz K n:ℝ)+2≤(s.cs7.filter (· < mid n)).card:=by nlinarith
  exact_mod_cast this
 have c2:hz K n+2≤(s.cs7.filter (mid n < ·)).card:=by
  have:(hz K n:ℝ)+2≤(s.cs7.filter (mid n < ·)).card:=by nlinarith
  exact_mod_cast this
 exact ⟨c1,c2,c1.trans (Finset.card_filter_le _ _)⟩
lemma aa3 {n:ℕ} {s:cs8} {h:A8} (hl:h.length≤ s.cs7.card) :
  ct4 n (run s h)=ct4 n s+h.length:=by
 unfold ct4;rw [ct0.E4,A43 hl];ring
lemma ap5 {κ κ':ℝ} {n:ℕ} {s:cs8} (hs:Early κ n s) {h:A8}
  (hl:h.length≤ s.cs7.card) (hk:(h.length:ℝ)≤ κ'*(n:ℝ)^(2/3:ℝ)) :
  Early (κ+κ') n (run s h) :=
 ⟨(ct0.E9 s h).trans hs.1,by rw [aa3 hl,add_mul];linarith [hs.2]⟩
lemma T9 {K n:ℕ} {κ:ℝ} {s:cs8} (hn:1≤ n) (hs:Early κ n s) {h:A8}
  (hl:h.length≤ s.cs7.card) (hk:h.length≤ hz K n):Early (κ+(K+1)) n (run s h):=by
 refine ap5 hs hl ?_
 have h1:(1:ℝ)≤(n:ℝ)^(2/3:ℝ) :=
  A49 (by exact_mod_cast hn) (by norm_num)
 have h2:(h.length:ℝ)≤ hz K n:=by exact_mod_cast hk
 linarith [ac9 K n]
lemma ax3 {n:ℕ} {s:cs8} {h:A8} (hl:h.length≤ s.cs7.card)
  (hr:h.length+1≤(s.cs7.filter (· < mid n)).card) :
  qn n (run s h)+1≤(run s h).cs7.card:=by
 have h1:(s.cs7.filter (· < mid n)).card ≤
   ((run s h).cs7.filter (· < mid n)).card+h.length:=by
  have hsub:s.cs7.filter (· < mid n) ⊆
    (run s h).cs7.filter (· < mid n) ∪ (s.cs7 \ (run s h).cs7):=by
   intro i hi
   rw [A11] at hi
   by_cases hc:i∈(run s h).cs7 <;> simp [hi,hc]
  have h2:=(A47 hsub).trans (B91 _ _)
  have h3:=B25 (ct0.E9 s h)
  rw [ct0.E4] at h3
  omega
 have h4:((run s h).cs7.filter (· < mid n)).card+qn n (run s h)≤(run s h).cs7.card:=by
  unfold qn
  rw [← Finset.card_union_of_disjoint]
  ·exact A47 (Finset.union_subset (B47 _ _)
    (B47 _ _))
  ·refine Finset.disjoint_left.2 fun i h5 h6=>?_
   have:=(A11.1 h5).2
   have:=(A11.1 h6).2
   omega
 omega
lemma bn7 {K n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ}
  (hr:hz K n+1≤(s.cs7.filter (· < mid n)).card) (hc:hz K n < s.cs7.card) :
  vE K n s ℓ θ (fun z=>if spent n s θ z then ct1 s z else tk n (run s z))≤ tk n s:=by
 set H:=hz K n with hH
 have hex:∀ k:A8,k.length=s.cs7.card →
   Vis H n s ℓ θ (cs9.stp (E3 n s ℓ θ) 0 (k.drop (s.cs7.card-H))) ∧
   cs9.stp (E3 n s ℓ θ) 0 (k.drop (s.cs7.card-H)) <:+ k:=fun k hk=>by
  have h1:(k.drop (s.cs7.card-H)).length=H:=by rw [B33,hk];omega
  exact ⟨by simpa only [h1] using ai3 n s ℓ θ (k.drop (s.cs7.card-H)),
   (cs9.I7 _ _ _).trans (A89 _ _)⟩
 have hq0:qn n s+1≤ s.cs7.card:=ax3 (h:=[]) (A33 _) (by
  simp only [A53];omega)
 have key:=switch s (qn n s) (fun h=>Vis H n s ℓ θ h∧ hit n s θ h) (Vis H n s ℓ θ)
  (fun h=>qn n (run s h)) hq0 ?_ ?_ ?_ ?_ ?_
 ·refine A19 (A61 ?_) key
  have hsplit:s.cs7.card=H+(s.cs7.card-H):=by omega
  rw [cj1 _ (s.cs7.card-H),← hH,← hsplit]
  refine Token.D4 fun k hk=>?_
  have hk':k.length=s.cs7.card:=by simpa using hk
  obtain ⟨hv,hs⟩:=hex k hk'
  set z:=cs9.stp (E3 n s ℓ θ) 0 (k.drop (s.cs7.card-H)) with hz
  by_cases hsp:hit n s θ z
  ·rw [Token.L7 (h:=z) hs hsp.1 ⟨hv,hsp⟩
    (fun h' h1 h2=>h2.1.unique hv h1 hs),B04,A70]
   ·exact A09 hsp
   ·intro t ht
    rw [A11] at ht
    have ht1:t <:+ k:=by simpa using ht.1
    have:t=z:=ht.2.1.unique hv ht1 hs
    exact absurd ⟨hv,hsp⟩ (ht.2.2 z (this ▸ A06))
  ·have hno:∀ h',h' <:+ k→ ¬ (Vis H n s ℓ θ h'∧ hit n s θ h'):=fun h' h1 h2 =>
    hsp (h2.1.unique hv h1 hs ▸ h2.2)
   rw [Token.ag4 fun h' h1 _=>hno h' h1,A84,Finset.sum_eq_single z]
   ·exact A08 hsp
   ·intro t ht hne
    rw [A11] at ht
    exact absurd (ht.2.1.unique hv (by simpa using ht.1) hs) hne
   ·intro hz'
    refine absurd (A11.2 ⟨by simpa using hs,hv,fun h' h1 =>
     hno h' (h1.trans hs)⟩) hz'
 ·rintro h ⟨hv,hh⟩
  refine ⟨hh.1,fun ha=>?_⟩
  have:=(an3 n s hh.1 (hv.len.trans hc.le)).1 ha
  have:=hh.2.1
  omega
 ·intro k hk
  obtain ⟨hv,hs⟩:=hex k hk
  exact ⟨_,⟨hs,hv⟩,fun t ht=>ht.2.unique hv ht.1 hs⟩
 ·exact fun k h₁ h₂ _ h1 h2 h3 h4=>h3.1.unique h4.1 h1 h2
 ·exact fun h t h1 h2 h3=>h2.unique h1.1 h3 A06
 ·intro h hv _
  have hl:=hv.len
  exact ⟨hl.trans_lt hc,(ak1 n s h (hl.trans hc.le)).le,
   ax3 (hl.trans hc.le) (by omega)⟩
end B9
open B9 in
lemma cr8:cl6:=fun K _ κ _=>by
 obtain ⟨N,_,hN⟩:=room K κ
 refine ⟨N,fun n s ℓ θ hn he _=>?_⟩
 obtain ⟨h1,_,h3⟩:=hN n s hn he
 exact bn7 (by omega) (by omega)
open B9 in
lemma start (hmid:X4):cn5:=fun κ hκ=>by
 obtain ⟨k₁,η,C,hk₁,hη,_,N₁,hN₁⟩:=hmid (κ+1) (by linarith)
 obtain ⟨N₂,hN₂1,hN₂⟩:=room 1 κ
 obtain ⟨N₃,_,hN₃⟩:=bh5 (1/(2*k₁))
 refine ⟨max C 0,max N₁ (max N₂ N₃),fun n s ℓ b hn he hs h0 h1=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn1,hn2,hn3⟩:=hn
 have hcard:0 < s.cs7.card:=by have:=(hN₂ n s hn2 he).2.2;omega
 have hp:=(hN₃ n hn3).1
 have hl:([b]:A8).length≤ s.cs7.card:=by simpa using hcard
 have hb:b=!ℓ:=by
  by_contra hb
  have hb':b=ℓ:=by cases b <;> cases ℓ <;> simp_all
  have:=an8 hs ℓ (t:=[]) (by simpa using hcard)
  rw [hb'] at h1
  simp only [run] at this h1
  linarith
 refine ⟨hb,as2 hs [b],?_⟩
 obtain ⟨u1,u2,-⟩:=aa9 hs (h:=[b]) (by simp) hl
 have e1:ld (!ℓ) (run s [b])=ct3 s b-ld ℓ s:=by
  rw [az1,W2,A08 (by rw [hb];cases ℓ <;> simp)]
  simp only [run,used];ring
 have u2':(ct3 s b:ℝ)≤ n:=by exact_mod_cast u2
 have l0:0≤ ld (!ℓ) (run s [b]):=by rw [az1];linarith
 have l1:ld (!ℓ) (run s [b])≤ n:=by rw [e1];linarith
 refine ⟨l0,l1,?_⟩
 have he1:Early (κ+1) n s:=⟨he.1,he.2.trans (by nlinarith)⟩
 have he2:Early (κ+1) n (run s [b]):=ap5 he hl (by simpa using hp)
 have hlead : |((run s [b]).lead:ℝ)| ≤ 2*k₁*(n:ℝ)^(4/3:ℝ):=by
  have e2 : |((run s [b]).lead:ℝ)| = ld (!ℓ) (run s [b]):=by
   rw [← A34 l0,ld,ct0.P9]
  rw [e2]
  refine l1.trans ?_
  have hn0:(0:ℝ)≤ n:=A04 n
  have h3:=(hN₃ n hn3).2
  have h4:(n:ℝ)^(4/3:ℝ)=(n:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ):=by
   rw [← A21 (by
    have:1≤ n:=hN₂1.trans hn2
    exact_mod_cast this)];norm_num
  have h6:(n:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ)=n*n:=by
   have:1≤ n:=hN₂1.trans hn2
   have hpos:(0:ℝ) < n:=by exact_mod_cast this
   rw [← A21 hpos,← A21 hpos,← pow_two,← A16]
   norm_num
  rw [h4]
  set m:=(n:ℝ)^(2/3:ℝ)
  have hm0:0 < m:=by linarith
  have h7:1/(2*k₁)*n≤ m*m:=by
   refine B42 ?_ hm0
   rw [h6];nlinarith
  rw [A50,A82,A17 (by positivity)] at h7
  linarith
 have hq:=(hN₁ n (run s [b]) hn1 he2).1 hlead
 have hc:=((hN₁ n s hn1 he1).2 b).1 hq
 have h5:C*(n:ℝ)^(2/3:ℝ)≤ max C 0*(n:ℝ)^(2/3:ℝ) :=
  A01 (A07 _ _) (by positivity)
 rw [e1]
 linarith [(A44.1 hc).2]
end TwoBasket
end

/- Part: K3 -/
noncomputable section
namespace TwoBasket.K3
open OMA.B8 (A8 avg A9 V C8 M4)
open TwoBasket.cs9
open TwoBasket.ct0 (U8 V6 P9 H7 X7 E4 ag9
 E9 G7 aa0 O5 aj2)
def rt (n:ℕ):ℝ:=(n:ℝ)^(1/3:ℝ)
lemma br9 (n k:ℕ):rt n^k=(n:ℝ)^((k:ℝ)/3):=by
 rw [rt,← A16,← A25 (A04 n)];congr 1;ring
lemma rt3 (n:ℕ):rt n^3=n:=by rw [br9];norm_num
lemma rt2 (n:ℕ):(n:ℝ)^(2/3:ℝ)=rt n^2:=by rw [br9];norm_num
lemma rt4 (n:ℕ):(n:ℝ)^(4/3:ℝ)=rt n^4:=by rw [br9];norm_num
lemma cb7 (n:ℕ):(n:ℝ)^(-(1/3):ℝ)=(rt n)⁻¹:=by
 rw [rt,A51 (A04 n)]
lemma ar9 {a:ℝ} (ha:0 < a) (K:ℝ):∃ N:ℕ,∀ n≥ N,K≤(n:ℝ)^a :=
 A92.1
  (((B02 ha).comp A55).eventually_ge_atTop K)
lemma az8 (K:ℝ):∃ N:ℕ,∀ n≥ N,K≤ rt n:=ar9 (by norm_num) K
lemma cp8 {c:ℝ} (hc:0 < c):∃ N:ℕ,∀ n≥ N,(n:ℝ)^(6/5:ℝ)≤ c*rt n^4:=by
 obtain ⟨N,hN⟩:=ar9 (a:=2/15) (by norm_num) (1/c)
 refine ⟨max N 1,fun n hn=>?_⟩
 have h1:=hN n (A22 hn)
 have hn0:(0:ℝ) < n:=by exact_mod_cast (A14 hn)
 rw [← rt4,show (4/3:ℝ)=6/5+2/15 by norm_num,A21 hn0]
 rw [A17 hc] at h1
 nlinarith [B84 hn0 (6/5:ℝ)]
lemma cn0 (K:ℝ):∃ N:ℕ,∀ n≥ N,K*(n:ℝ)^(2/3:ℝ)≤(n:ℝ)^(5/6:ℝ):=by
 obtain ⟨N,hN⟩:=ar9 (a:=1/6) (by norm_num) K
 refine ⟨max N 1,fun n hn=>?_⟩
 have h1:=hN n (A22 hn)
 have hn0:(0:ℝ) < n:=by exact_mod_cast (A14 hn)
 rw [show (5/6:ℝ)=1/6+2/3 by norm_num,A21 hn0]
 exact A01 h1 (C23 hn0.le _)
lemma ac3 (ℓ:Bool) (F:Bool→ ℝ):avg F=(F ℓ+F (!ℓ))/2:=by
 cases ℓ <;> simp [avg,B39]
lemma eq_not_of_ne {b ℓ:Bool} (h:b≠ ℓ):b=!ℓ:=by
 revert h;cases b <;> cases ℓ <;> simp
lemma bb9 (ℓ:Bool):sg ℓ*sg ℓ=1:=by cases ℓ <;> simp [sg]
lemma ap6 (ℓ:Bool) (s:cs8) (t:A8) :
  ld ℓ (run s (ℓ :: t))=ld ℓ (run s t)+ct3 (run s t) ℓ:=by
 simp only [ld,run,U8];linear_combination (ct3 (run s t) ℓ:ℝ)*bb9 ℓ
lemma ah8 (ℓ:Bool) (s:cs8) (t:A8) :
  ld ℓ (run s ((!ℓ) :: t))=ld ℓ (run s t)-ct3 (run s t) (!ℓ):=by
 simp only [ld,run,U8,V6]
 linear_combination -(ct3 (run s t) (!ℓ):ℝ)*bb9 ℓ
lemma bc8 (ℓ:Bool) (s:cs8) : |(s.lead:ℝ)| = |ld ℓ s| := (P9 ℓ _).symm
lemma ac5 (s:cs8) (ℓ:Bool):ct2 s ℓ []:=fun _ ht hne =>
 absurd (A72.1 ht) hne
lemma M8 {s:cs8} {ℓ b:Bool} {t:A8} :
  ct2 s ℓ (b :: t)↔ ct2 s ℓ t∧0 < ld ℓ (run s (b :: t)):=by
 constructor
 ·exact fun H=>⟨fun u hu=>H u (hu.trans (A10 b t)),
   H _ A06 (List.cons_ne_nil _ _)⟩
 ·rintro ⟨H,H'⟩ u hu hne
  rcases A48.1 hu with rfl | hu
  ·exact H'
  ·exact H u hu hne
lemma V7 {s:cs8} {ℓ:Bool} {t:A8} (H:ct2 s ℓ t) (h0:0≤ ld ℓ s) :
  0≤ ld ℓ (run s t):=by
 rcases eq_or_ne t [] with rfl | hne
 ·exact h0
 ·exact (H t A06 hne).le
lemma ac4 {s:cs8} {ℓ:Bool} {t:A8}:∀ l:A8,
  ct2 s ℓ (l ++ t)↔ ct2 s ℓ t∧ ct2 (run s t) ℓ l
 | []=>by simp [ac5]
 | b :: l=>by
   rw [A28,M8,M8,ac4 l,← A28,H7]
   tauto
def ends (s:cs8) (ℓ:Bool) (t:A8):Prop:=t≠ []∧ ld ℓ (run s t)≤0
lemma af7 {s:cs8} {ℓ:Bool} {t:A8}:live (ends s ℓ) 0 t↔ ct2 s ℓ t:=by
 simp only [live,ends,ct2,not_and,B09,A33,true_imp_iff]
open Classical in
lemma U6 (s:cs8) (ℓ:Bool) (M:ℝ) (t:A8):∀ l:A8,
  B6 s ℓ M (l ++ t) =
   B6 s ℓ M t+if ct2 s ℓ t then B6 (run s t) ℓ M l else 0
 | []=>by simp [B6]
 | b :: l=>by
   simp only [A28,B6,U6 s ℓ M t l,ac4,H7]
   by_cases h:ct2 s ℓ t <;> simp [h,add_assoc]
lemma R6 (s:cs8) (ℓ:Bool) (M:ℝ):∀ h,0≤ B6 s ℓ M h
 | []=>A12
 | b :: t=>by
   have:=R6 s ℓ M t
   simp only [B6];split_ifs <;> linarith
lemma V0 {s:cs8} {ℓ:Bool} {M:ℝ} {t h:A8} (ht:t <:+ h) :
  B6 s ℓ M t≤ B6 s ℓ M h:=by
 obtain ⟨l,rfl⟩:=ht
 rw [U6]
 have:=R6 (run s t) ℓ M l
 split_ifs <;> linarith
lemma be1 (s:cs8) (ℓ:Bool) (M:ℝ) (b:Bool) (t:A8) :
  B6 s ℓ M (b :: t)≤ B6 s ℓ M t+1:=by
 simp only [B6];split_ifs <;> linarith
open Classical in
lemma ck7 (s:cs8) (ℓ:Bool) (M δ:ℝ) (k:A8) :
  X6 0 (fun t=>if ld ℓ (run s t)≤ M then δ else 0) (stp (ends s ℓ) 0 k) =
   δ*B6 s ℓ M k:=by
 rw [← bl4]
 induction k with
 | nil=>simp [X6,B6]
 | cons b k ih =>
  rw [ac2 (A33 _),ih]
  simp only [af7,B6]
  by_cases h1:ct2 s ℓ k <;> by_cases h2:ld ℓ (run s k)≤ M <;> simp [h1,h2];ring
def ak9 (n:ℕ) (M:ℝ) (ℓ:Bool) (m:ℕ) (s:cs8):Prop :=
 ∀ t:A8,t.length < m→(∀ b,(ct3 (run s t) b:ℝ)≤ n) ∧
  (0≤ ld ℓ (run s t)→ ld ℓ (run s t)≤ M →
   (∀ b,9/20*(n:ℝ)≤ ct3 (run s t) b∧(ct3 (run s t) b:ℝ)≤11/20*n) ∧
   M * |(ct3 (run s t) ℓ:ℝ)-ct3 (run s t) (!ℓ)| ≤ (n:ℝ)^2/10)
lemma ak9.after {n m m':ℕ} {M:ℝ} {ℓ:Bool} {s:cs8} {t:A8} (H:ak9 n M ℓ m s)
  (hm:m'+t.length≤ m):ak9 n M ℓ m' (run s t):=fun u hu=>by
 rw [← H7];exact H _ (by rw [A56];omega)
def pot (M d:ℝ):ℝ:=if d≤ M then d*(2*M-d) else M^2
lemma ay8 (M d:ℝ):pot M d≤ M^2:=by
 unfold pot;split_ifs <;> nlinarith [A35 (M-d)]
lemma ce6 {n M x i₁ i₂:ℝ} (hn:0≤ n) (hx:0≤ x) (hxM:x≤ M)
  (h1:9/20*n≤ i₁) (h1':i₁≤11/20*n) (h2:9/20*n≤ i₂)
  (hD:M * |i₁-i₂| ≤ n^2/10) :
  (pot M (x+i₁)+pot M (x-i₂))/2≤ pot M x-n^2/10:=by
 have hs1:(9/20*n)^2≤ i₁^2:=by gcongr
 have hs2:(9/20*n)^2≤ i₂^2:=by gcongr
 have e2:pot M (x-i₂)=(x-i₂)*(2*M-(x-i₂)):=A09 (by linarith)
 have e0:pot M x=x*(2*M-x):=A09 hxM
 rw [e2,e0]
 by_cases h:x+i₁≤ M
 ·rw [pot,A09 h]
  have:(M-x)*(i₁-i₂)≤ n^2/10:=by
   calc (M-x)*(i₁-i₂)≤(M-x) * |i₁-i₂| :=
      A00 (A30 _) (by linarith)
    _≤ M * |i₁-i₂| := A01 (by linarith) (A29 _)
    _≤ _:=hD
  nlinarith
 ·rw [pot,A08 h]
  have hz:0≤(M-x)*(2*i₂-(M-x)):=A13 (by linarith) (by linarith)
  nlinarith
lemma bm9 {n m:ℕ} {M:ℝ} {ℓ:Bool} {s:cs8} (H:ak9 n M ℓ m s) (hM:(n:ℝ)≤ M)
  (h0:0≤ ld ℓ s) :
  (n:ℝ)^2/10*ex m (B6 s ℓ M)≤ pot M (ld ℓ s)+3*M*n:=by
 have hn:(0:ℝ)≤ n:=A04 n
 have key:=ax8 (ends s ℓ) (n:=m) (h:=[]) (f:=fun t=>pot M (ld ℓ (run s t)))
  (c:=fun t=>if ld ℓ (run s t)≤ M then (n:ℝ)^2/10 else 0) (by
   intro l hl hlive
   rw [A31] at *
   have hx:=V7 (af7.1 hlive) h0
   rw [ac3 ℓ,ap6,ah8]
   obtain ⟨-,Hl⟩:=H l hl
   split_ifs with h
   ·obtain ⟨Hc,HD⟩:=Hl hx h
    linarith [ce6 hn hx h (Hc ℓ).1 (Hc ℓ).2 (Hc !ℓ).1 HD]
   ·rw [show pot M (ld ℓ (run s l))=M^2 from A08 h]
    linarith [ay8 M (ld ℓ (run s l)+ct3 (run s l) ℓ),
     ay8 M (ld ℓ (run s l)-ct3 (run s l) (!ℓ))])
 simp only [A53,ck7,B7] at key
 have low:-(3*M*n)≤ A9 m [] fun k=>pot M (ld ℓ (run s (stp (ends s ℓ) 0 k))):=by
  refine af2 fun k hk=>?_
  rw [A31]
  have hlow:-(n:ℝ)≤ ld ℓ (run s (stp (ends s ℓ) 0 k)):=by
   rcases aa1 (ends s ℓ) 0 k with ⟨h1,h2⟩ | ⟨h1,h2,-⟩
   ·rw [h2];linarith [V7 (af7.1 h1) h0]
   ·obtain ⟨b,t,e⟩:=B23 h2.1
    have hlt:=S7 (T:=ends s ℓ) (m:=0) (k:=k) (t:=t)
     (e ▸ A10 b t) (by rw [e];exact (B72 b t).symm)
    have hlen:t.length < m:=by
     have:=(I7 (ends s ℓ) 0 k).length_le
     rw [e,A02] at this;omega
    have hx:=V7 (af7.1 hlt) h0
    have hc:=(H t hlen).1
    rw [e]
    by_cases hb:b=ℓ
    ·subst hb;rw [ap6];linarith [(A04 _:(0:ℝ)≤ ct3 (run s t) b)]
    ·obtain rfl:=eq_not_of_ne hb
     rw [ah8];linarith [hc !ℓ]
  unfold pot
  split_ifs with h <;> nlinarith
 simp only [ex]
 have e:A9 m [] (fun h=>B6 s ℓ M h)=A9 m [] (B6 s ℓ M):=rfl
 simp only [run] at key
 linarith
lemma be7 {n m:ℕ} {M:ℝ} {ℓ:Bool} {s:cs8} (H:ak9 n M ℓ m s) (hn:0 < n)
  (hM:(n:ℝ)≤ M) (h0:0≤ ld ℓ s) (h2:ld ℓ s≤2*n) :
  ex m (B6 s ℓ M)≤70*(M/n):=by
 have hn':(0:ℝ) < n:=by exact_mod_cast hn
 have key:=bm9 H hM h0
 have:pot M (ld ℓ s)≤4*M*n:=by unfold pot;split_ifs <;> nlinarith
 rw [← B36,A18 hn']
 refine B82 ?_ hn'
 nlinarith
lemma be2 {n m:ℕ} {M:ℝ} {ℓ:Bool} {s:cs8} (H:ak9 n M ℓ m s) (hn:0 < n)
  (hM:(n:ℝ)≤ M) (h0:0≤ ld ℓ s):ex m (B6 s ℓ M)≤70*(M/n)^2:=by
 have hn':(0:ℝ) < n:=by exact_mod_cast hn
 have key:=bm9 H hM h0
 have:=ay8 M (ld ℓ s)
 rw [B99,← B36,A18 (by positivity)]
 nlinarith
lemma ah4 {n:ℕ} {M:ℝ} (hn:0 < n) (hM:(n:ℝ)≤ M):1≤ M/n:=by
 rw [A18 (by exact_mod_cast hn)];linarith
lemma cg8 {n:ℕ} {M:ℝ} {ℓ:Bool} (hn:0 < n) (hM:(n:ℝ)≤ M) (j:ℕ) :
  ∀ (m:ℕ) (s:cs8),ak9 n M ℓ m s→0≤ ld ℓ s →
   ex m (Set.indicator {h | 2*j*140*(M/n)^2 < B6 s ℓ M h} fun _=>1) ≤
    (1/2)^j:=by
 have hρ:=ah4 hn hM
 set a:ℝ:=280*(M/n)^2 with ha
 have ha1:280≤ a:=by nlinarith
 induction j with
 | zero=>intro m s _ _;rw [pow_zero];exact aj9 m [] _
 | succ j ih =>
  intro m s H h0
  set T:A8→ Prop:=fun t=>a-1 < B6 s ℓ M t with hT
  set A:Set A8:={h | 2*((j+1:ℕ):ℝ)*140*(M/n)^2 < B6 s ℓ M h} with hA
  have hAe:∀ h,h∈ A↔(j+1)*a < B6 s ℓ M h:=fun h=>by
   rw [hA,Set.mem_ofPred_eq,ha];push_cast;ring_nf
  have hj:(0:ℝ)≤ j*a:=by positivity
  have step:ex m (A.indicator fun _=>1)≤(1/2)^j*pr m [] {k | T k}:=by
   unfold ex pr
   rw [bo7 T,← B7]
   refine C5 fun k hk=>?_
   rw [A31,A53,A84]
   rcases aa1 T 0 k with ⟨h1,h2⟩ | ⟨h1,h2,-⟩
   ·have hk':¬ T k:=h1 k A06 (A33 _)
    have:k ∉ A:=by rw [hAe];simp only [hT,A67] at hk' ⊢;nlinarith
    rw [h2,cont,hk,Nat.sub_self,bp8,A23 this]
    exact A13 (by positivity) (F3 _ _)
   ·set t:=stp T 0 k with ht
    have hts:t <:+ k:=I7 T 0 k
    have hTk:T k:=B18 h2 (V0 hts)
    rw [A15 (show k∈ {k | T k} from hTk),A74]
    have hle:B6 s ℓ M t≤ a:=by
     rcases eq_or_ne t [] with e | hne
     ·rw [e];simp only [B6];linarith
     ·obtain ⟨b,u,e⟩:=B23 hne
      have:=S7 (T:=T) (m:=0) (k:=k) (t:=u)
       (by rw [← ht,e];exact A10 b u)
       (by rw [← ht,e];exact (B72 b u).symm) u A06 (A33 _)
      simp only [hT,A67] at this
      rw [e];linarith [be1 s ℓ M b u]
    rw [cont,X7]
    by_cases hal:ct2 s ℓ t
    ·refine A19 (C5 fun l _=>?_) (ih (m-t.length) (run s t)
      (H.after (by have:=hts.length_le;omega)) (V7 hal h0))
     rw [A31]
     by_cases hm:l ++ t∈ A
     ·have hm':=(hAe _).1 hm
      rw [U6,A09 hal] at hm'
      rw [A15 hm,A15]
      show 2*(j:ℝ)*140*(M/n)^2 < B6 (run s t) ℓ M l
      have:2*(j:ℝ)*140*(M/n)^2=j*a:=by rw [ha];ring
      rw [this];linarith
     ·rw [A23 hm];exact F3 _ _
    ·refine A19 (W7 (c:=0) fun l _=>?_) (by positivity)
     rw [A31,A23]
     rw [hAe,U6,A08 hal];linarith
  have half:pr m [] {k | T k}≤1/2:=by
   have h1:=cg7 (n:=m) (h:=[]) (f:=B6 s ℓ M) (a-1)
    fun l _=>R6 _ _ _ _
   have h2:pr m [] {k | T k}≤ pr m [] {k | a-1≤ B6 s ℓ M k} :=
    ad3 fun l _ (h:T _)=>le_of_lt h
   have h3:=be2 H hn hM h0
   unfold ex at h3
   nlinarith [ak4 m [] {k | a-1≤ B6 s ℓ M k}]
  calc _≤ _:=step
   _≤(1/2)^j*(1/2):=by gcongr
   _=_:=(A54 _ _).symm
lemma cm4 {n:ℕ} {M:ℝ} {ℓ:Bool} (hn:0 < n) (hM:(n:ℝ)≤ M) :
  ∀ (m:ℕ) (s:cs8),ak9 n M ℓ m s→0≤ ld ℓ s →
   ex m (fun h=>B6 s ℓ M h^2)≤(140*(M/n)^2+1)*ex m (B6 s ℓ M):=by
 intro m
 induction m with
 | zero=>intro s _ _;simp [ex,B6]
 | succ m ih =>
  intro s H h0
  rw [ct0.bk8,ct0.bk8]
  have step:∀ b,ex m (fun h=>B6 s ℓ M (h ++ [b])^2) ≤
    (140*(M/n)^2+1)*ex m (fun h=>B6 s ℓ M (h ++ [b])):=by
   intro b
   set c:ℝ:=B6 s ℓ M [b] with hc
   have hc01:c=0∨ c=1:=by
    rw [hc];simp only [B6];split_ifs <;> simp
   by_cases hal:ct2 s ℓ [b]
   ·simp only [U6,A09 hal,← hc]
    have hN:ak9 n M ℓ m (run s [b]):=H.after (by simp)
    have h1:=ih (run s [b]) hN (V7 hal h0)
    have h2:=be2 hN hn hM (V7 hal h0)
    unfold ex at *
    have e1:A9 m [] (fun h=>(c+B6 (run s [b]) ℓ M h)^2) =
      c^2+2*c*A9 m [] (B6 (run s [b]) ℓ M) +
       A9 m [] (fun h=>B6 (run s [b]) ℓ M h^2):=by
     rw [← B7,← C8 m [] (c^2),← cs9.C9,
      ← cs9.C9]
     exact cs9.D4 fun l _=>by ring
    have e2:A9 m [] (fun h=>c+B6 (run s [b]) ℓ M h) =
      c+A9 m [] (B6 (run s [b]) ℓ M):=by
     rw [cs9.C9,C8]
    rw [e1,e2]
    rcases hc01 with h | h <;> rw [h] <;> nlinarith
   ·simp only [U6,A08 hal,← hc,A70]
    unfold ex
    rw [C8,C8]
    rcases hc01 with h | h <;> rw [h] <;> nlinarith [A35 (M/n)]
  have:=step true
  have:=step false
  simp only [avg];linarith
lemma bc5 (s:cs8) (ℓ:Bool) (M:ℝ):∀ h,D6 s ℓ M h≤ B6 s ℓ M h
 | []=>A12
 | b :: t=>by
   have ih:=bc5 s ℓ M t
   simp only [D6,B6]
   split_ifs with h1 h2 h2
   ·linarith
   ·exact absurd ⟨(M8.1 h1.2.1).1,(h1.2.2 t A06).le⟩ h2
   ·linarith
   ·linarith
lemma ab3 (s:cs8) (ℓ:Bool) (M:ℝ):∀ h,0≤ D6 s ℓ M h
 | []=>A12
 | b :: t=>by
   have:=ab3 s ℓ M t
   simp only [D6];split_ifs <;> linarith
lemma av5 {s:cs8} {ℓ:Bool} {M:ℝ} {t:A8}:∀ {h:A8},t <:+ h →
  D6 s ℓ M t≤ D6 s ℓ M h
 | [],ht=>by rw [A72.1 ht]
 | b :: h,ht=>by
   rcases A48.1 ht with rfl | ht
   ·exact A12
   ·refine (av5 ht).trans ?_
    simp only [D6];split_ifs <;> linarith
open Classical in
lemma ar8 {s:cs8} {ℓ:Bool} {M:ℝ} (h0:ld ℓ s < M)
  (h1:0 < ld ℓ (run s [ℓ])):∀ l:A8,
  D6 s ℓ M (l ++ [ℓ])=D6 (run s [ℓ]) ℓ M l
 | []=>by cases ℓ <;> simp [D6]
 | b :: l=>by
   have hal:ct2 s ℓ [ℓ]:=M8.2 ⟨ac5 _ _,h1⟩
   have e:(∀ u,u <:+ l ++ [ℓ]→ ld ℓ (run s u) < M) ↔
     ∀ u,u <:+ l→ ld ℓ (run (run s [ℓ]) u) < M:=by
    constructor
    ·intro H u hu
     rw [← H7];exact H _ ((List.suffix_append_inj_of_length_eq rfl).2 ⟨hu,rfl⟩)
    ·intro H u hu
     rcases List.suffix_concat_iff.1 hu with rfl | ⟨v,rfl,hv⟩
     ·exact h0
     ·rw [H7];exact H v hv
   have e2:ct2 s ℓ (b :: l ++ [ℓ])↔ ct2 (run s [ℓ]) ℓ (b :: l):=by
    rw [ac4];simp [hal]
   rw [A28] at e2
   simp only [A28,D6,ar8 h0 h1 l]
   congr 1
   exact if_congr (by rw [e,e2]) rfl rfl
def leaves (s:cs8) (ℓ:Bool) (M:ℝ) (t:A8):Prop:=ends s ℓ t∨ M≤ ld ℓ (run s t)
lemma bc3 {s:cs8} {ℓ:Bool} {M:ℝ} {t:A8} :
  live (leaves s ℓ M) 0 t↔ ct2 s ℓ t∧ ∀ u,u <:+ t→ ld ℓ (run s u) < M:=by
 rw [← af7]
 simp only [live,leaves,not_or,B09,A33,true_imp_iff]
 exact ⟨fun H=>⟨fun u hu=>(H u hu).1,fun u hu=>(H u hu).2⟩,
  fun H u hu=>⟨H.1 u hu,H.2 u hu⟩⟩
lemma au9 {s:cs8} {ℓ:Bool} {M:ℝ}:∀ {t:A8},live (leaves s ℓ M) 0 t →
  B6 s ℓ M t=t.length
 | [],_=>by simp [B6]
 | b :: t,H=>by
   have H':=bc3.1 H.tail
   simp only [B6,au9 H.tail,A02]
   rw [A09 ⟨H'.1,(H'.2 t A06).le⟩];push_cast;ring
open Classical in
lemma bz2 {n m:ℕ} {M:ℝ} {ℓ:Bool} {s:cs8} (H:ak9 n M ℓ m s) (hn:0 < n)
  (hM:(n:ℝ)≤ M) (h1:9/20*(n:ℝ)≤ ld ℓ s) (h2:ld ℓ s≤31/20*n)
  (hA:32*(n:ℝ)≤ M) (hm:110*(M/n)^2≤ m) :
  1/10*(M/n)≤ ex m (D6 s ℓ M):=by
 have hn':(0:ℝ) < n:=by exact_mod_cast hn
 have h0:0≤ ld ℓ s:=by linarith
 have hρ:=ah4 hn hM
 have hm0:(0:ℝ) < m:=by nlinarith
 set g:ℝ→ ℝ:=fun d=>d*(M-d)/(2*(n:ℝ)^2) with hg
 have key:=bc0 (leaves s ℓ M) (n:=m) (h:=[])
  (f:=fun t=>D6 s ℓ M t+g (ld ℓ (run s t))+if ct2 s ℓ t then 0 else 1) (by
   intro l hl hlive
   rw [A31] at *
   obtain ⟨hal,hlt⟩:=bc3.1 hlive
   have hx:=V7 hal h0
   have hxM:=hlt l A06
   obtain ⟨-,Hl⟩:=H l hl
   obtain ⟨Hc,HD⟩:=Hl hx hxM.le
   rw [ac3 ℓ]
   have a1:D6 s ℓ M (ℓ :: l)=D6 s ℓ M l:=by
    simp only [D6];rw [A08 (by cases ℓ <;> simp)];ring
   have a2:D6 s ℓ M ((!ℓ) :: l)+(if ct2 s ℓ ((!ℓ) :: l) then (0:ℝ) else 1) =
     D6 s ℓ M l+1:=by
    simp only [D6]
    by_cases h:ct2 s ℓ ((!ℓ) :: l)
    ·rw [A09 h,A09 ⟨trivial,h,hlt⟩];ring
    ·rw [A08 h,A08 (fun h'=>h h'.2.1)];ring
   have a3:(0:ℝ)≤ if ct2 s ℓ (ℓ :: l) then (0:ℝ) else 1:=by split_ifs <;> norm_num
   have a4:g (ld ℓ (run s l)) ≤
     (g (ld ℓ (run s (ℓ :: l)))+g (ld ℓ (run s ((!ℓ) :: l))))/2+1/2:=by
    rw [ap6,ah8]
    set x:=ld ℓ (run s l)
    obtain ⟨c1,c1'⟩:=Hc ℓ
    obtain ⟨c2,c2'⟩:=Hc !ℓ
    set i₁:ℝ:=(ct3 (run s l) ℓ:ℝ)
    set i₂:ℝ:=(ct3 (run s l) (!ℓ):ℝ)
    have s1:i₁^2≤(11/20*n)^2:=by gcongr
    have s2:i₂^2≤(11/20*n)^2:=by gcongr
    have s3:-((n:ℝ)^2/10)≤(i₁-i₂)*(M-2*x):=by
     have : |(i₁-i₂)*(M-2*x)| ≤ M * |i₁-i₂| := by
      rw [C14,B29]
      exact A01 (A44.2 ⟨by linarith,by linarith⟩) (A29 _)
     linarith [C12 ((i₁-i₂)*(M-2*x))]
    simp only [hg]
    have:((x+i₁)*(M-(x+i₁))/(2*(n:ℝ)^2) +
      (x-i₂)*(M-(x-i₂))/(2*(n:ℝ)^2))/2+1/2-x*(M-x)/(2*(n:ℝ)^2)
      = ((i₁-i₂)*(M-2*x)-i₁^2-i₂^2+2*(n:ℝ)^2)/(4*(n:ℝ)^2):=by
     field_simp;ring
    have h5:0≤((i₁-i₂)*(M-2*x)-i₁^2-i₂^2+2*(n:ℝ)^2) /
      (4*(n:ℝ)^2):=B60 (by nlinarith) (by positivity)
    linarith
   rw [A09 hal]
   linarith)
 have up:A9 m [] (fun k=>D6 s ℓ M (stp (leaves s ℓ M) 0 k) +
   g (ld ℓ (run s (stp (leaves s ℓ M) 0 k))) +
    if ct2 s ℓ (stp (leaves s ℓ M) 0 k) then 0 else 1) ≤
   A9 m [] (fun k=>D6 s ℓ M k+(M^2/(8*(n:ℝ)^2*m)*B6 s ℓ M k+1)):=by
  refine cs9.C5 fun k hk=>?_
  rw [A31]
  have b1:D6 s ℓ M (stp (leaves s ℓ M) 0 k)≤ D6 s ℓ M k :=
   av5 (I7 _ _ _)
  have b3:(if ct2 s ℓ (stp (leaves s ℓ M) 0 k) then (0:ℝ) else 1)≤1:=by
   split_ifs <;> norm_num
  have b2:g (ld ℓ (run s (stp (leaves s ℓ M) 0 k))) ≤
    M^2/(8*(n:ℝ)^2*m)*B6 s ℓ M k:=by
   rcases aa1 (leaves s ℓ M) 0 k with ⟨h3,h4⟩ | ⟨-,h4,-⟩
   ·rw [h4,au9 h3,hk]
    have:M^2/(8*(n:ℝ)^2*m)*m=(M^2/4)/(2*(n:ℝ)^2):=by
     field_simp;ring
    rw [this]
    exact A79 (by nlinarith [A35 (M-2*ld ℓ (run s k))])
     (by positivity)
   ·refine A19 (b:=0) (B93 ?_ (by positivity))
     (A13 (by positivity) (R6 _ _ _ _))
    rcases h4 with ⟨-,h4⟩ | h4
    ·exact mul_nonpos_of_nonpos_of_nonneg h4 (by linarith)
    ·exact A57 (by linarith) (by linarith)
  linarith
 have e1:A9 m [] (fun k=>D6 s ℓ M k +
   (M^2/(8*(n:ℝ)^2*m)*B6 s ℓ M k+1))=A9 m [] (D6 s ℓ M) +
    (M^2/(8*(n:ℝ)^2*m)*A9 m [] (B6 s ℓ M)+1):=by
  rw [cs9.C9,cs9.C9,B7,C8]
 rw [e1] at up
 have low:=be7 H hn hM h0 (by linarith)
 simp only [A53,D6,A09 (ac5 s ℓ),run] at key
 have g0:9/40*(M/n-31/20)≤ g (ld ℓ s):=by
  have:9/40*(M/n-31/20)=(9/20*n)*(M-31/20*n)/(2*(n:ℝ)^2):=by
   field_simp;ring
  rw [this]
  refine A79 ?_ (by positivity)
  exact A76 h1 (by linarith) (by linarith) h0
 have e3:M^2/(8*(n:ℝ)^2*m)*(70*(M/n))≤8/100*(M/n):=by
  have:M^2/(8*(n:ℝ)^2*m)*(70*(M/n)) =
    (70/8*(M/n)^2/m)*(M/n):=by field_simp
  rw [this]
  refine A01 ?_ (by linarith)
  rw [A17 hm0];linarith
 have e4:M^2/(8*(n:ℝ)^2*m)*A9 m [] (B6 s ℓ M) ≤
   M^2/(8*(n:ℝ)^2*m)*(70*(M/n)) :=
  A00 low (by positivity)
 have h32:32≤ M/n:=by rw [A18 hn'];exact hA
 unfold ex
 have key':=key.trans up
 simp only [A84,A70] at key'
 linarith
lemma ai7 {κ κ':ℝ} {n:ℕ} {s:cs8} (H:Early κ n s) {t:A8}
  (ht:(t.length:ℝ)≤ κ'*rt n^2):Early (κ+κ') n (run s t):=by
 refine ⟨(E9 s t).trans H.1,?_⟩
 have h2:=H.2
 simp only [ct4,E4,rt2] at *
 have:(s.cs7.card:ℝ)-t.length≤((s.cs7.card-t.length:ℕ):ℝ):=by
  rw [C08];exact_mod_cast (by omega)
 nlinarith
lemma bg4 {κ κ':ℝ} {n:ℕ} {s:cs8} (H:Early κ n s) (h:κ≤ κ'):Early κ' n s :=
 ⟨H.1,H.2.trans (A01 h (by rw [rt2];positivity))⟩
lemma ad2 {κ:ℝ} {n:ℕ} {s:cs8} (H:Early κ n s) (h1:1≤ rt n)
  (h:κ+1≤ rt n):s.cs7.Nonempty:=by
 rw [← B08]
 have h2:=H.2
 simp only [ct4,rt2] at h2
 have:(0:ℝ) < s.cs7.card:=by nlinarith [rt3 n,A35 (rt n)]
 exact_mod_cast this
lemma ai9 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n) (hne:s.cs7.Nonempty)
  (b:Bool):(1:ℝ)≤ ct3 s b∧(ct3 s b:ℝ)≤ n:=by
 have:=A38.1 (hs (ct0.G7 hne b))
 exact ⟨by exact_mod_cast this.1,by exact_mod_cast this.2⟩
lemma bh2 (n:ℕ):(n:ℝ)/2≤ mid n∧(mid n:ℝ)≤ n/2+3/2:=by
 have h1:n≤2*mid n:=by unfold mid;omega
 have h2:2*mid n≤ n+3:=by unfold mid;omega
 have h1':(n:ℝ)≤2*mid n:=by exact_mod_cast h1
 have h2':2*(mid n:ℝ)≤ n+3:=by exact_mod_cast h2
 constructor <;> linarith
lemma near (h:X4) {κ:ℝ} (hκ:0 < κ):∃ k C:ℝ,0 < k∧1≤ C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8),N≤ n→ Early κ n s → |(s.lead:ℝ)| ≤ k*rt n^4 →
   ∀ b,|(ct3 s b:ℝ)-mid n| ≤ C*rt n^2:=by
 obtain ⟨k,η,C,hk,hη,-,N,H⟩:=h (κ+1) (by linarith)
 obtain ⟨N1,h1⟩:=az8 (max (κ+1) (max 1 (1/k)))
 refine ⟨k,max C 1,hk,A03 _ _,max N N1,fun n s hn hs hd b=>?_⟩
 have hr:=h1 n (A14 hn)
 have r1:κ+1≤ rt n:=(A07 _ _).trans hr
 have r2:1≤ rt n:=(A07 _ _).trans ((A03 _ _).trans hr)
 have r3:1/k≤ rt n:=(A03 _ _).trans ((A03 _ _).trans hr)
 rw [A17 hk] at r3
 have hnN:=A22 hn
 obtain ⟨c1,c2⟩:=ai9 hs.1 (ad2 hs r2 r1) b
 have hs':Early (κ+1) n (run s [b]):=ai7 hs (by simpa using A27 r2 (n:=2))
 have hd' : |((run s [b]).lead:ℝ)| ≤ 2*k*(n:ℝ)^(4/3:ℝ):=by
  simp only [run,U8]
  have : |sg b*(ct3 s b:ℝ)| ≤ n:=by rw [P9,A34 (by linarith)];exact c2
  rw [rt4]
  have h3:(n:ℝ)≤ k*rt n^4:=by
   rw [← rt3];nlinarith [B63 (show 0 < rt n by linarith) 3]
  linarith [B62 (s.lead:ℝ) (sg b*(ct3 s b:ℝ))]
 have q:=(H n _ hnN hs').1 hd'
 have:=((H n s hnN (bg4 hs (by linarith))).2 b).1 q
 rw [rt2] at this
 exact this.trans (A01 (A07 _ _) (A35 _))
lemma nice (h:X4) {κ:ℝ} (hκ:0 < κ):∃ c:ℝ,0 < c∧ ∃ N:ℕ,
  ∀ (n m:ℕ) (s:cs8) (ℓ:Bool) (M:ℝ),N≤ n→ Early κ n s →
   (m:ℝ)≤ κ*rt n^2→0≤ M→ M≤ c*rt n^4→ ak9 n M ℓ m s:=by
 obtain ⟨k,C,hk,hC,N,H⟩:=near h (κ:=κ+κ) (by linarith)
 obtain ⟨N1,h1⟩:=az8 (max (κ+κ+1) (50*C))
 refine ⟨min k (1/(20*C)),by positivity,max N N1,fun n m s ℓ M hn hs hm hM0 hM t ht=>?_⟩
 have hr:=h1 n (A14 hn)
 have r1:κ+κ+1≤ rt n:=(A07 _ _).trans hr
 have r2:50*C≤ rt n:=(A03 _ _).trans hr
 have r0:1≤ rt n:=by linarith
 have ht':(t.length:ℝ)≤ κ*rt n^2:=A19 (by exact_mod_cast ht.le) hm
 have hs':=ai7 hs ht'
 refine ⟨fun b=>(ai9 hs'.1 (ad2 hs' r0 r1) b).2,fun hx hxM=>?_⟩
 have r4:0≤ rt n^4:=by positivity
 have hM1:M≤ k*rt n^4:=hM.trans (A01 (A80 _ _) r4)
 have hM2:M≤1/(20*C)*rt n^4 :=
  hM.trans (A01 (A69 _ _) r4)
 have hc:=H n _ (A22 hn) hs' (by
  rw [bc8 ℓ,A34 hx];linarith)
 obtain ⟨m1,m2⟩:=bh2 n
 have r3:50*C*rt n^2≤ n:=by
  rw [← rt3 n];nlinarith [A35 (rt n)]
 have r5:1≤ C*rt n^2:=by nlinarith
 refine ⟨fun b=>?_,?_⟩
 ·obtain ⟨a1,a2⟩:=A44.1 (hc b)
  constructor <;> linarith
 ·have hab : |(ct3 (run s t) ℓ:ℝ)-ct3 (run s t) (!ℓ)| ≤ 2*(C*rt n^2):=by
   obtain ⟨a1,a2⟩:=A44.1 (hc ℓ)
   obtain ⟨a3,a4⟩:=A44.1 (hc !ℓ)
   exact A44.2 ⟨by linarith,by linarith⟩
  calc _≤(1/(20*C)*rt n^4)*(2*(C*rt n^2)) :=
     A76 hM2 hab (A29 _) (by positivity)
   _=(rt n^3)^2/10:=by field_simp;ring
   _=_:=by rw [rt3]
end TwoBasket.K3
namespace TwoBasket
open TwoBasket.K3
lemma smallA (h:X4):bu3:=by
 intro κ hκ
 obtain ⟨c,hc,N,H⟩:=nice h hκ
 refine ⟨140,c,by norm_num,hc,max N 1,fun n m s ℓ M hn hs hm hM hM' h0=>?_⟩
 have hn0:0 < n:=A14 hn
 rw [rt2] at hm
 rw [rt4] at hM'
 have hN:=H n m s ℓ M (A22 hn) hs hm (A19 (A04 n) hM) hM'
 have hρ:=ah4 hn0 hM
 refine ⟨fun h2=>?_,?_,fun j=>cg8 hn0 hM j m s hN h0⟩
 ·linarith [be7 hN hn0 hM h0 h2]
 ·nlinarith [be2 hN hn0 hM h0]
lemma cp5 (h:X4):bs9:=by
 intro κ hκ
 obtain ⟨c,hc,N,H⟩:=nice h (κ:=κ) (by linarith)
 obtain ⟨N1,h1⟩:=cp8 (c:=min c (1/15)) (by positivity)
 obtain ⟨N2,h2⟩:=az8 2
 refine ⟨70*141,1/20,32,by norm_num,max N (max N1 (max N2 1)),
  fun n m s ℓ M hn hs hm1 hm2 hA hM h0 hd=>?_⟩
 have hnN:=A22 hn
 have hn1:=h1 n (A22 (A14 hn))
 have hr:=h2 n (A22 (A14 (A14 hn)))
 have hn0:0 < n:=A14 (A14 (A14 hn))
 have hn':(0:ℝ) < n:=by exact_mod_cast hn0
 rw [rt2] at hm1 hm2
 have hnM:(n:ℝ)≤ M:=by linarith
 have r4:0≤ rt n^4:=by positivity
 have hM1:M≤ c*rt n^4 :=
  (hM.trans hn1).trans (A01 (A80 _ _) r4)
 have hM2:M≤1/15*rt n^4 :=
  (hM.trans hn1).trans (A01 (A69 _ _) r4)
 have hN:=H n m s ℓ M hnN hs hm2 (by linarith) hM1
 have hρ:=ah4 hn0 hnM
 constructor
 ·obtain ⟨m',rfl⟩:∃ m',m=m'+1 :=
   A59 (by rintro rfl;push_cast at hm1;nlinarith)
  have hc0:=((hN [] (by simp)).2 h0 (by simp only [run];linarith)).1 ℓ
  simp only [run] at hc0
  have e:=ap6 ℓ s []
  simp only [run] at e
  have hN':ak9 n M ℓ m' (run s [ℓ]):=hN.after (by simp)
  have hρ':M/n≤1/15*rt n:=by
   rw [A17 hn']
   calc M≤ _:=hM2
    _=1/15*rt n*rt n^3:=by ring
    _=_:=by rw [rt3]
  push_cast at hm1
  have hsq:(M/n)^2≤(1/15*rt n)^2:=by gcongr
  have key:=bz2 hN' hn0 hnM (by simp only [run];linarith) (by simp only [run];linarith)
   hA (by nlinarith)
  rw [ct0.bk8,ac3 ℓ]
  have e1:ex m' (fun h=>D6 s ℓ M (h ++ [ℓ]))=ex m' (D6 (run s [ℓ]) ℓ M):=by
   congr 1;funext l
   exact ar8 (by linarith) (by simp only [run];linarith) l
  have e2:0≤ ex m' (fun h=>D6 s ℓ M (h ++ [!ℓ])) :=
   cs9.D8 fun l _=>ab3 _ _ _ _
  rw [e1];linarith
 ·have a1:ex m (fun h=>D6 s ℓ M h^2)≤ ex m (fun h=>B6 s ℓ M h^2) :=
   cs9.C5 fun l _ =>
    A73 (ab3 _ _ _ _) (bc5 _ _ _ _) 2
  have a2:=cm4 hn0 hnM m s hN h0
  have a3:=be7 hN hn0 hnM h0 (by linarith)
  calc _≤ _:=a1.trans a2
   _≤(141*(M/n)^2)*(70*(M/n)) :=
     A76 (by nlinarith) a3
      (cs9.D8 fun l _=>R6 _ _ _ _) (by positivity)
   _=_:=by ring
end TwoBasket
namespace TwoBasket.K3
open OMA.B8 (A8 avg A9 V C8 M4)
open TwoBasket.cs9
open TwoBasket.ct0 (U8 V6 P9 H7 aj2)
lemma af5 {ℓ:Bool} {s:cs8} (h:0≤ ld ℓ s):0≤ ed ℓ s:=by
 by_cases h0:s.lead=0
 ·rw [ed,ct0.al8 h0,A85]
 ·exact am1 s ℓ h h0
lemma az1 (ℓ:Bool) (s:cs8):ld (!ℓ) s=-ld ℓ s:=by simp [ld,V6]
lemma cf2 (ℓ:Bool) (s:cs8):ed (!ℓ) s=-ed ℓ s:=by simp [ed,V6]
lemma sides (h:X4) {κ:ℝ} (hκ:0 < κ):∃ C:ℝ,1≤ C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n→ Early κ n s→0≤ ld ℓ s →
   (n:ℝ)/2-C*rt n^2≤ ct3 s ℓ∧(ct3 s (!ℓ):ℝ)≤ n/2+C*rt n^2:=by
 obtain ⟨k,η,C,hk,hη,-,N,H⟩:=h (κ+1) (by linarith)
 obtain ⟨N1,h1⟩:=az8 (max (κ+1) (max 2 (1/k)))
 refine ⟨max C 1+1,by linarith [A03 C 1],max N N1,fun n s ℓ hn hs hd=>?_⟩
 have hr:=h1 n (A14 hn)
 have r1:κ+1≤ rt n:=(A07 _ _).trans hr
 have r2:2≤ rt n:=(A07 _ _).trans ((A03 _ _).trans hr)
 have r3:1/k≤ rt n:=(A03 _ _).trans ((A03 _ _).trans hr)
 rw [A17 hk] at r3
 have r4:4≤ rt n^2:=by nlinarith
 have hnN:=A22 hn
 have hne:=ad2 hs (by linarith) r1
 have hb:=ai9 hs.1 hne
 obtain ⟨m1,m2⟩:=bh2 n
 have hC:C*rt n^2≤ max C 1*rt n^2 :=
  A01 (A07 _ _) (A35 _)
 have hC0:0≤ max C 1*rt n^2:=by positivity
 have h3:(n:ℝ)≤ k*rt n^4:=by
  rw [← rt3];nlinarith [B63 (show 0 < rt n by linarith) 3]
 have hM:=(H n s hnN (bg4 hs (by linarith))).2
 have up:=ap6 ℓ s []
 have dn:=ah8 ℓ s []
 simp only [run] at up dn
 constructor
 ·by_cases hc:ct3 s ℓ < mid n
  ·have:=(hM ℓ).2.2 (af5 (ℓ:=ℓ) (by simp only [run];linarith [(hb ℓ).1])) hc
   rw [rt2] at this
   linarith [(A44.1 this).1]
  ·have:(mid n:ℝ)≤ ct3 s ℓ:=by exact_mod_cast A67.1 hc
   nlinarith
 ·by_cases hc:mid n < ct3 s (!ℓ)
  ·have : |(ct3 s (!ℓ):ℝ)-mid n| ≤ C*(n:ℝ)^(2/3:ℝ):=by
    by_cases ho:ct1 s [!ℓ]≤0
    ·exact (hM !ℓ).2.1 ho hc
    ·have hneg:ld ℓ (run s [!ℓ])<0:=by
      by_contra hcon
      have h5:=af5 (A67.1 hcon)
      have h6:ct1 s [!ℓ]=-ed ℓ (run s [!ℓ]):=cf2 ℓ _
      linarith
     refine (hM !ℓ).1 ((H n _ hnN (ai7 hs ?_)).1 ?_)
     ·simp only [A02,A53];push_cast;linarith
     ·rw [bc8 ℓ,B37 hneg,rt4]
      simp only [run];linarith [(hb !ℓ).2]
   rw [rt2] at this
   linarith [(A44.1 this).2]
  ·have:(ct3 s (!ℓ):ℝ)≤ mid n:=by exact_mod_cast A67.1 hc
   nlinarith
lemma high:∃ C:ℝ,1≤ C∧ ∀ κ:ℝ,∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n →
  Early κ n s→ C*rt n^4≤ ld ℓ s→1/2≤ ed ℓ s:=by
 obtain ⟨C,H⟩:=bh8
 refine ⟨max C 1,A03 _ _,fun κ=>?_⟩
 obtain ⟨N,hN⟩:=cn0 κ
 refine ⟨max N 1,fun n s ℓ hn hs hd=>?_⟩
 have hn1:1≤ n:=A14 hn
 have hr:0 < rt n:=B84 (by exact_mod_cast hn1) _
 have hpos:0 < ld ℓ s:=B18 (by positivity) hd
 have h5:=(H n s hn1 hs.1 (hs.2.trans (hN n (A22 hn)))).2.2.2.2 (by
  rw [bc8 ℓ,A75 hpos,rt4]
  exact (A01 (A07 _ _) (by positivity)).trans hd)
 cases ℓ
 ·have:(s.lead:ℝ)<0:=by simp only [ld,sg] at hpos;simpa using hpos
  rw [A98 this] at h5;simpa [ed,sg] using h5
 ·have:(0:ℝ) < s.lead:=by simpa [ld,sg] using hpos
  rw [A99 this] at h5;simpa [ed,sg] using h5
lemma ci8 {X y a c:ℝ} (hX:0≤ X) (hy:0≤ y) (hy1:y≤1) (h:4*y≤ X^2)
  (ha:X-y≤ a) (hc:-X-y≤ c):1≤(Real.exp a+Real.exp c)/2:=by
 have h1:Real.exp y≤1+2*y:=by
  have:=B68 (x:=y) (by rwa [A34 hy])
  rw [A34 hy] at this
  linarith [A30 (Real.exp y-1)]
 have h2:2+X^2≤ Real.exp X+Real.exp (-X):=by
  have h3:X/2≤ Real.sinh (X/2):=Real.self_le_sinh_iff.2 (by linarith)
  rw [Real.sinh_eq] at h3
  have e1:Real.exp X=Real.exp (X/2)^2:=by rw [← B30];congr 1;push_cast;ring
  have e2:Real.exp (-X)=Real.exp (-(X/2))^2:=by
   rw [← B30];congr 1;push_cast;ring
  have e3:Real.exp (X/2)*Real.exp (-(X/2))=1:=by rw [← A41];simp
  rw [e1,e2];nlinarith
 have h4:Real.exp (X-y)+Real.exp (-X-y) =
   (Real.exp X+Real.exp (-X))*Real.exp (-y):=by
  rw [add_mul,← A41,← A41];rfl
 have h5:Real.exp y*Real.exp (-y)=1:=by rw [← A41];simp
 have h6:2*Real.exp y*Real.exp (-y)≤(Real.exp X+Real.exp (-X))*Real.exp (-y) :=
  A01 (by linarith) (A26 _).le
 linarith [A60.2 ha,A60.2 hc]
set_option maxHeartbeats 1000000 in
lemma bz1 {n m:ℕ} {s:cs8} {ℓ:Bool} {r C L D μ:ℝ} (hr:1≤ r) (hn:(n:ℝ)=r^3)
  (hL:0≤ L) (hC:0≤ C) (hD:0≤ D) (hμ:0 < μ) (hμ':16*(C+2*L)≤ μ)
  (hr':μ*(C+2*L)≤ r) (hm2:r^2/2≤ m) (hcard:m≤ s.cs7.card)
  (h0:0≤ ld ℓ s) (hhalf:ed ℓ s<1/2)
  (hcoin:∀ t:A8,t.length < m→ ∀ b,(ct3 (run s t) b:ℝ)≤ n)
  (hside:∀ t:A8,t.length < m→0≤ ld ℓ (run s t) →
   (n:ℝ)/2-C*r^2≤ ct3 (run s t) ℓ∧(ct3 (run s t) (!ℓ):ℝ)≤ n/2+C*r^2)
  (hhigh:∀ t:A8,t.length≤ m→ ed ℓ (run s t)<1/2→ ld ℓ (run s t)≤ L*r^4)
  (hend:∀ t:A8,t.length≤ m→ ld ℓ (run s t)≤0→ -(n:ℝ)≤ ld ℓ (run s t) →
   -D≤ ed ℓ (run s t)) :
  1/2*Real.exp (-(μ*(L+1)))*(μ*(ld ℓ s/r^4))-D≤ ed ℓ s:=by
 have hr0:0 < r:=by linarith
 set c0:ℝ:=1/2*Real.exp (-(μ*(L+1))) with hc0
 have hc0p:0 < c0:=by positivity
 set φ:A8→ ℝ:=fun t=>μ*(ld ℓ (run s t)/r^4)-μ*(2*L)*(t.length/r^2) with hφ
 set T:A8→ Prop:=fun t=>ends s ℓ t∨1/2≤ ed ℓ (run s t) with hT
 have hlive:∀ t,live T 0 t→ ct2 s ℓ t∧ ed ℓ (run s t)<1/2:=fun t H =>
  ⟨af7.1 fun u hu h=>fun h'=>H u hu h (Or.inl h'),
   B09.1 fun h'=>H t A06 (A33 _) (Or.inr h')⟩
 have key:=ak7 T (n:=m) (h:=[])
  (f:=fun t=>ed ℓ (run s t)-c0*(Real.exp (φ t)-1)) (by
   intro l hl hl'
   rw [A31] at *
   have hx:=V7 (hlive l hl').1 h0
   obtain ⟨s1,s2⟩:=hside l hl hx
   have e1:ed ℓ (run s l)=(ed ℓ (run s (ℓ :: l))+ed ℓ (run s ((!ℓ) :: l)))/2:=by
    simp only [ed];rw [aj2 (by omega),ac3 ℓ];ring
   have e2:φ (ℓ :: l)=φ l+(μ*(ct3 (run s l) ℓ/r^4)-μ*(2*L)/r^2):=by
    simp only [hφ,ap6,A02];push_cast;ring
   have e3:φ ((!ℓ) :: l) =
     φ l+(-(μ*(ct3 (run s l) (!ℓ)/r^4))-μ*(2*L)/r^2):=by
    simp only [hφ,ah8,A02];push_cast;ring
   have st:=ci8 (X:=μ/(2*r)) (y:=μ*(C+2*L)/r^2)
    (a:=μ*(ct3 (run s l) ℓ/r^4)-μ*(2*L)/r^2)
    (c:=-(μ*(ct3 (run s l) (!ℓ)/r^4))-μ*(2*L)/r^2)
    (by positivity) (by positivity) (by rw [B26 (by positivity)];nlinarith)
    (by
     rw [B99,← B36,A58 (by positivity) (by positivity)]
     have:16*(C+2*L)*(μ*r^2)≤ μ*(μ*r^2) :=
      A01 hμ' (by positivity)
     nlinarith)
    (by
     have:μ*(((n:ℝ)/2-C*r^2)/r^4)≤ μ*(ct3 (run s l) ℓ/r^4):=by
      gcongr
     have e:μ*(((n:ℝ)/2-C*r^2)/r^4) =
       μ/(2*r)-μ*(C+2*L)/r^2+μ*(2*L)/r^2:=by
      rw [hn];field_simp;ring
     linarith)
    (by
     have:μ*(ct3 (run s l) (!ℓ)/r^4)≤ μ*(((n:ℝ)/2+C*r^2)/r^4):=by
      gcongr
     have e:μ*(((n:ℝ)/2+C*r^2)/r^4) =
       μ/(2*r)+μ*(C+2*L)/r^2-μ*(2*L)/r^2:=by
      rw [hn];field_simp;ring
     linarith)
   have st':=A00 st (B80 hc0p (A26 (φ l))).le
   rw [ac3 ℓ,e2,e3,A41,A41,e1]
   linarith)
 have low:-D≤ A9 m [] fun k =>
   ed ℓ (run s (stp T 0 k))-c0*(Real.exp (φ (stp T 0 k))-1):=by
  refine af2 fun k hk=>?_
  rw [A31]
  have small:∀ t,φ t≤0→ c0*(Real.exp (φ t)-1)≤0:=fun t ht =>
   A57 hc0p.le (by linarith [Real.exp_le_one_iff.2 ht])
  have hlen:=(I7 T 0 k).length_le
  rw [hk] at hlen
  have lastStep:∀ b t,stp T 0 k=b :: t→ t.length < m∧ live T 0 t:=fun b t e =>
   ⟨by rw [e,A02] at hlen;omega,
    S7 (T:=T) (m:=0) (k:=k) (e ▸ A10 b t)
     (by rw [e];exact (B72 b t).symm)⟩
  rcases aa1 T 0 k with ⟨h1,h2⟩ | ⟨-,h2,-⟩
  ·rw [h2]
   obtain ⟨hal,hed⟩:=hlive k h1
   have hx:=V7 hal h0
   have hh:=hhigh k hk.le hed
   have:φ k≤0:=by
    have a1:ld ℓ (run s k)/r^4≤ L:=by rw [A17 (by positivity)];exact hh
    have a2:1/2≤(k.length:ℝ)/r^2:=by
     rw [hk,A18 (by positivity)];linarith
    have a3:μ*(ld ℓ (run s k)/r^4)≤ μ*L:=by gcongr
    have a4:μ*(2*L)*(1/2)≤ μ*(2*L)*((k.length:ℝ)/r^2):=by gcongr
    simp only [hφ];linarith
   linarith [small k this,af5 hx]
  ·by_cases hen:ends s ℓ (stp T 0 k)
   ·have hle:=hen.2
    obtain ⟨b,t,e⟩:=B23 hen.1
    obtain ⟨t1,t2⟩:=lastStep b t e
    have hx:=V7 (hlive t t2).1 h0
    have hge:-(n:ℝ)≤ ld ℓ (run s (stp T 0 k)):=by
     rw [e]
     by_cases hb:b=ℓ
     ·subst hb;rw [ap6]
      linarith [(A04 _:(0:ℝ)≤ ct3 (run s t) b),
       (A04 n:(0:ℝ)≤ n)]
     ·obtain rfl:=eq_not_of_ne hb
      rw [ah8];linarith [hcoin t t1 !ℓ]
    have:φ (stp T 0 k)≤0:=by
     have a1:μ*(ld ℓ (run s (stp T 0 k))/r^4)≤0 :=
      A57 hμ.le (B93 hle (by positivity))
     have a2:0≤ μ*(2*L)*(((stp T 0 k).length:ℝ)/r^2):=by positivity
     simp only [hφ];linarith
    linarith [small _ this,hend _ hlen hle hge]
   ·have hed:1/2≤ ed ℓ (run s (stp T 0 k)):=h2.resolve_left hen
    have hne:stp T 0 k≠ []:=by
     intro e;rw [e] at hed;exact absurd hed (B09.2 hhalf)
    obtain ⟨b,t,e⟩:=B23 hne
    obtain ⟨t1,t2⟩:=lastStep b t e
    have hh:=hhigh t t1.le (hlive t t2).2
    have hle:ld ℓ (run s (stp T 0 k))≤(L+1)*r^4:=by
     have hn4:(n:ℝ)≤ r^4:=by rw [hn];nlinarith [B63 hr0 3]
     rw [e]
     by_cases hb:b=ℓ
     ·subst hb;rw [ap6];linarith [hcoin t t1 b]
     ·obtain rfl:=eq_not_of_ne hb
      rw [ah8]
      linarith [(A04 _:(0:ℝ)≤ ct3 (run s t) (!ℓ)),B63 hr0 4]
    have:φ (stp T 0 k)≤ μ*(L+1):=by
     have a1:ld ℓ (run s (stp T 0 k))/r^4≤ L+1:=by
      rw [A17 (by positivity)];exact hle
     have a2:0≤ μ*(2*L)*(((stp T 0 k).length:ℝ)/r^2):=by positivity
     have a3:μ*(ld ℓ (run s (stp T 0 k))/r^4)≤ μ*(L+1):=by gcongr
     simp only [hφ];linarith
    have h7:c0*Real.exp (φ (stp T 0 k))≤1/2:=by
     calc _≤ c0*Real.exp (μ*(L+1)):=by gcongr
      _=1/2*(Real.exp (-(μ*(L+1)))*Real.exp (μ*(L+1))):=by rw [hc0];ring
      _=1/2:=by rw [← A41];simp
    linarith
 have e0:φ []=μ*(ld ℓ s/r^4):=by simp [hφ,run]
 have key':=low.trans key
 simp only [e0,run] at key'
 have:=A00 (A94 (μ*(ld ℓ s/r^4))) hc0p.le
 linarith
end TwoBasket.K3
namespace TwoBasket
open TwoBasket.K3
open OMA.B8 (A8)
lemma bj9 (h:X4) (hsh:ah9):bn1:=by
 intro κ hκ
 obtain ⟨C,hC,N1,H1⟩:=sides h (κ:=κ+1) (by linarith)
 obtain ⟨Cs,_,_,N2,H2⟩:=hsh (κ+1) (by linarith)
 obtain ⟨L,hL,hH⟩:=high
 obtain ⟨N3,H3⟩:=hH (κ+1)
 set μ:ℝ:=16*(C+2*L) with hμ
 have hμp:0 < μ:=by positivity
 obtain ⟨N4,H4⟩:=az8 (max (κ+2) (μ*(C+2*L)))
 set c0:ℝ:=1/2*Real.exp (-(μ*(L+1))) with hc0
 have hc0p:0 < c0:=by positivity
 refine ⟨max Cs 0,min (1/2) (c0*μ),by positivity,max (max N1 N2) (max N3 N4),
  fun n s ℓ hn hs h0=>?_⟩
 have n1:N1≤ n:=A22 (A22 hn)
 have n2:N2≤ n:=A14 (A22 hn)
 have n3:N3≤ n:=A22 (A14 hn)
 have hr:=H4 n (A14 (A14 hn))
 have r1:κ+2≤ rt n:=(A07 _ _).trans hr
 have r2:μ*(C+2*L)≤ rt n:=(A03 _ _).trans hr
 have r0:2≤ rt n:=by linarith
 rw [rt4,cb7]
 have hz:0≤ ld ℓ s/rt n^4:=by positivity
 have hD:0≤ max Cs 0*(rt n)⁻¹:=by positivity
 have hmin0:0≤ min 1 (ld ℓ s/rt n^4):=le_min A71 hz
 by_cases hhalf:1/2≤ ed ℓ s
 ·have:min (1/2) (c0*μ)*min 1 (ld ℓ s/rt n^4)≤1/2*1 :=
   A76 (A80 _ _) (A80 _ _) hmin0 (by norm_num)
  linarith
 have hfl:(⌊rt n^2⌋₊:ℝ)≤ rt n^2:=B21 (A35 _)
 have hfl':=A77 (rt n^2)
 have hE:∀ t:A8,t.length≤ ⌊rt n^2⌋₊→ Early (κ+1) n (run s t):=fun t ht =>
  ai7 hs (by rw [A82];exact A19 (by exact_mod_cast ht) hfl)
 have hcard:⌊rt n^2⌋₊≤ s.cs7.card:=by
  have h2:=hs.2
  simp only [ct4,rt2] at h2
  have:(⌊rt n^2⌋₊:ℝ)≤ s.cs7.card:=by nlinarith [rt3 n,A35 (rt n)]
  exact_mod_cast this
 have key:=bz1 (n:=n) (m:=⌊rt n^2⌋₊) (s:=s) (ℓ:=ℓ) (r:=rt n) (C:=C) (L:=L)
  (D:=max Cs 0*(rt n)⁻¹) (μ:=μ) (by linarith) (rt3 n).symm (by linarith) (by linarith) hD
  hμp A12 r2 (by nlinarith) hcard h0 (B09.1 hhalf)
  (fun t ht b=>(ai9 (hE t ht.le).1
   (ad2 (hE t ht.le) (by linarith) (by linarith)) b).2)
  (fun t ht hx=>H1 n _ ℓ n1 (hE t ht.le) hx)
  (fun t ht hed=>by
   by_contra hcon
   exact absurd (H3 n _ ℓ n3 (hE t ht) (B09.1 hcon).le) (B09.2 hed))
  (fun t ht hle hge=>by
   have:=(H2 n (run s t) (!ℓ) 1 n2 (hE t ht) A12 (by rw [az1];linarith)
    (by rw [az1];linarith)).2
   rw [cf2,cb7,A74] at this
   have h8:Cs*(rt n)⁻¹≤ max Cs 0*(rt n)⁻¹ :=
    A01 (A07 _ _) (by positivity)
   linarith)
 have:min (1/2) (c0*μ)*min 1 (ld ℓ s/rt n^4)≤ c0*μ*(ld ℓ s/rt n^4) :=
  A76 (A69 _ _) (A69 _ _) hmin0 (by positivity)
 rw [← hc0] at key
 linarith
end TwoBasket
end

/- Part: Prob2 -/
noncomputable section
namespace TwoBasket.cs9
open OMA.B8 (A8 avg A9 C8 M4 O6)
open scoped BigOperators
section cr5
variable (ε:A8→ Bool)
variable {ε}
end cr5
section Count
variable {f:A8→ ℝ} {μ B:ℝ}
lemma bw0 {m:ℕ} {s:A8} (hs:m≤ s.length) (l:A8) :
  U4 m f (l ++ s)=U4 m f s+U4 s.length f (l ++ s):=by
 induction l with
 | nil=>simp [al9]
 | cons b l ih =>
  rw [A28,ao7 (by simp;omega),ao7 (by simp),ih];ring
lemma bm5 (b:Bool) (h l:A8) :
  U4 h.length f (l ++ b :: h)=f (b :: h)+U4 (b :: h).length f (l ++ b :: h):=by
 rw [bw0 (m:=h.length) (s:=b :: h) (by simp),ao7 A12,al9 A12,
  A70]
def as9 (f:A8→ ℝ) (μ:ℝ) (n:ℕ) (h:A8):Prop :=
 ∀ l:A8,l.length≤ n→ A9 (n-l.length) (l ++ h) (U4 (l ++ h).length f)≤ μ
lemma as9.step {n:ℕ} {h:A8} (H:as9 f μ (n+1) h) (b:Bool) :
  as9 f μ n (b :: h):=by
 intro l hl
 have:=H (l ++ [b]) (by simpa using hl)
 simpa [Nat.add_sub_add_right] using this
lemma as9.self {n:ℕ} {h:A8} (H:as9 f μ n h) :
  A9 n h (U4 h.length f)≤ μ:=by simpa using H [] (by simp)
lemma ba1 (n:ℕ) (h:A8) :
  A9 (n+1) h (U4 h.length f) =
   avg fun b=>f (b :: h)+A9 n (b :: h) (U4 (b :: h).length f):=by
 rw [P8]
 refine O6 fun b=>?_
 rw [← C8 n (b :: h) (f (b :: h)),← C9]
 refine D4 fun l _=>?_
 exact bm5 b h l
lemma bv5 (h0:∀ k,0≤ f k) (hf:∀ k,f k≤ B) {lam:ℝ} (hl:0≤ lam)
  (hB:lam*B≤1) (hμ:4*lam*μ≤1) {n:ℕ} {h:A8} (H:as9 f μ n h) :
  A9 n h (fun k=>Real.exp (lam*U4 h.length f k)) ≤
   1+4*lam*A9 n h (U4 h.length f):=by
 induction n generalizing h with
 | zero=>simp [al9]
 | succ n ih =>
  rw [ba1,P8,← ak5,← O7 1,← af9]
  refine M4 fun b=>?_
  have e:A9 n (b :: h) (fun k=>Real.exp (lam*U4 h.length f k)) =
    A9 n (b :: h) (fun k=>Real.exp (lam*f (b :: h)) *
     Real.exp (lam*U4 (b :: h).length f k)):=by
   refine D4 fun l _=>?_
   rw [bm5,mul_add,A41]
  rw [e,B7]
  set x:=lam*f (b :: h) with hx
  have hx0:0≤ x:=A13 hl (h0 _)
  have hx1:x≤1:=(A00 (hf _) hl).trans hB
  have he:Real.exp x≤1+2*x:=by
   have:=B68 (x:=x) (by rwa [A34 hx0])
   rw [A34 hx0] at this
   linarith [A30 (Real.exp x-1)]
  have h1:=ih (H.step b)
  have h2:=(H.step b).self
  have h3:0≤ A9 n (b :: h) (U4 (b :: h).length f) :=
   D8 fun _ _=>bv8 h0 _
  set p:=A9 n (b :: h) (U4 (b :: h).length f)
  have h4:4*lam*p≤1:=(A00 h2 (by positivity)).trans hμ
  have h5:0≤4*lam*p:=by positivity
  calc _≤(1+2*x)*(1+4*lam*p) :=
    A76 he h1 (D8 fun _ _=>(A26 _).le) (by positivity)
   _=1+2*x+4*lam*p+2*x*(4*lam*p):=by ring
   _≤1+2*x+4*lam*p+2*x*1:=by gcongr
   _=1+4*lam*(f (b :: h)+p):=by rw [hx];ring
end Count
section Visits
variable (T:ℕ→ A8→ Prop) (n:ℕ) (h:A8) (ξ:ℕ→ A8→ ℝ)
variable {T n h ξ}
end Visits
end TwoBasket.cs9
end
