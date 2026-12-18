import Mathlib
import Conjectures.Cuts.Refute2c41be6408eb73b2ab9e9237.Bound

/- Apache-2.0. Adapted from @cole-dav (with Claude, Anthropic), proofs/oeis-a391791.lean
   https://github.com/lefttosolve2/open-math-agents/pull/303798
   Revision feee5fdc907397d1ea23ba0af4b26662b798923f. Original disproof by @cole-dav.
   Changes by Lucifer-St with Codex for Goldbach: separate modules, local game definition,
   formatting and version adjustments, and a List to Finset equivalence proof at the entry.
   Problem by Ruediger Jehn, OEIS A391791. Platform statement adapted from
   The Formal Conjectures Authors, FormalConjectures/OEIS/391791.lean (Apache-2.0).
-/

/- Part: Phase -/
noncomputable section
namespace TwoBasket.Phase
open OMA.B8 (A8 avg A9 V)
open Classical
inductive St
 | run | sp1 | sp2 | ad8 | au6 | left
structure Pos where
 s:cs8
 ℓ:Bool
 S:ℝ
 S1:ℝ
 Z:ℝ
 A:ℝ
 st:St
def thr (n V1:ℕ) (lam:ℝ) (i:ℕ):ℝ:=if i < V1 then hh n else -lam*hh n
def next (n V1:ℕ) (lam:ℝ) (i:ℕ) (x:Pos) (z:A8):Pos where
 s:=run x.s z
 ℓ:=!x.ℓ
 S:=x.S+max (-wv x.ℓ z) 0/2
 S1:=if i < V1 then x.S1+max (-wv x.ℓ z) 0/2 else x.S1
 Z:=if spent n x.s (thr n V1 lam i) z then x.Z else x.Z+I8 n x.s x.ℓ z
 A:=x.A+ab7 n x.s x.ℓ z
 st:=if spent n x.s (thr n V1 lam i) z then (if i < V1 then .sp1 else .sp2)
  else if ct2 x.s x.ℓ z then (if i < V1 then .ad8 else .au6) else .run
def lv (K n:ℕ):ℝ:=(4*K+4)*(n:ℝ)^(2/3:ℝ)
def step (K n V1:ℕ) (lam:ℝ) (i:ℕ) (x:Pos) (f:Pos→ ℝ):ℝ :=
 if x.st=.run then
  if ct4 n x.s≤ lv K n then
   vE K n x.s x.ℓ (thr n V1 lam i) fun z=>f (next n V1 lam i x z)
  else f { x with st:=.left }
 else f x
def chain (K n V1:ℕ) (lam:ℝ):ℕ→ ℕ→ Pos→(Pos→ ℝ)→ ℝ
 | 0,_,x,f=>f x
 | j+1,i,x,f=>step K n V1 lam i x fun y=>chain K n V1 lam j (i+1) y f
def Ends (K n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8):Prop :=
 ∃ h:A8,h.length=hz K n∧ z=cs9.stp (E3 n s ℓ θ) 0 h
section vE
variable {K n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ}
lemma F5 {f g:A8→ ℝ} (H:∀ z,Ends K n s ℓ θ z→ f z≤ g z) :
  vE K n s ℓ θ f≤ vE K n s ℓ θ g :=
 cs9.C5 fun l hl=>H _ ⟨l ++ [],by simpa using hl,rfl⟩
lemma af3 {f g:A8→ ℝ} (H:∀ z,Ends K n s ℓ θ z→ f z=g z) :
  vE K n s ℓ θ f=vE K n s ℓ θ g :=
 B20 (F5 fun z hz=>(H z hz).le) (F5 fun z hz=>(H z hz).ge)
lemma Q7 (f g:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>f z+g z)=vE K n s ℓ θ f+vE K n s ℓ θ g :=
 cs9.C9 _ _ _ _
lemma ah2 (c:ℝ) (f:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>c*f z)=c*vE K n s ℓ θ f :=
 cs9.B7 _ _ _ _
lemma M6 (c:ℝ):vE K n s ℓ θ (fun _=>c)=c:=OMA.B8.C8 _ _ _
end vE
section Chain
variable {K n V1:ℕ} {lam:ℝ}
lemma bt7 (i:ℕ) (x:Pos) (f g:Pos→ ℝ) :
  step K n V1 lam i x (fun y=>f y+g y) =
   step K n V1 lam i x f+step K n V1 lam i x g:=by
 unfold step;split_ifs <;> first | rfl | exact Q7 _ _
lemma bu0 (i:ℕ) (x:Pos) (c:ℝ) (f:Pos→ ℝ) :
  step K n V1 lam i x (fun y=>c*f y)=c*step K n V1 lam i x f:=by
 unfold step;split_ifs <;> first | rfl | exact ah2 _ _
lemma L6 (f g:Pos→ ℝ):∀ (j i:ℕ) (x:Pos),
  chain K n V1 lam j i x (fun y=>f y+g y) =
   chain K n V1 lam j i x f+chain K n V1 lam j i x g
 | 0,_,_=>rfl
 | j+1,i,x=>by simp only [chain,L6 f g j,bt7]
lemma L9 (c:ℝ) (f:Pos→ ℝ):∀ (j i:ℕ) (x:Pos),
  chain K n V1 lam j i x (fun y=>c*f y)=c*chain K n V1 lam j i x f
 | 0,_,_=>rfl
 | j+1,i,x=>by simp only [chain,L9 c f j,bu0]
lemma bi3 (i:ℕ) (x:Pos) (c:ℝ):step K n V1 lam i x (fun _=>c)=c:=by
 unfold step;split_ifs <;> first | rfl | exact M6 _
lemma ae3 (c:ℝ):∀ (j i:ℕ) (x:Pos),chain K n V1 lam j i x (fun _=>c)=c
 | 0,_,_=>rfl
 | j+1,i,x=>by simp only [chain,ae3 c j,bi3]
def Closed (K n V1:ℕ) (lam:ℝ) (I:ℕ→ Pos→ Prop):Prop:=∀ i x,I i x →
 (x.st=.run→ ct4 n x.s≤ lv K n→ ∀ z,Ends K n x.s x.ℓ (thr n V1 lam i) z →
  I (i+1) (next n V1 lam i x z)) ∧
 (x.st=.run→ ¬ ct4 n x.s≤ lv K n→ I (i+1) { x with st:=.left })∧(x.st≠ .run→ I (i+1) x)
variable {I:ℕ→ Pos→ Prop} (hI:Closed K n V1 lam I)
include hI
lemma ap9 {i:ℕ} {x:Pos} (hx:I i x) {f g:Pos→ ℝ} (H:∀ y,I (i+1) y→ f y≤ g y) :
  step K n V1 lam i x f≤ step K n V1 lam i x g:=by
 obtain ⟨h1,h2,h3⟩:=hI i x hx
 unfold step
 split_ifs with a b
 ·exact F5 fun z hz=>H _ (h1 a b z hz)
 ·exact H _ (h2 a b)
 ·exact H _ (h3 a)
lemma chain_mono {f g:Pos→ ℝ}:∀ (j i:ℕ) (x:Pos),I i x →
  (∀ y,I (i+j) y→ f y≤ g y)→ chain K n V1 lam j i x f≤ chain K n V1 lam j i x g
 | 0,_,x,hx,H=>H x hx
 | j+1,i,x,hx,H=>ap9 hI hx fun y hy =>
   chain_mono j (i+1) y hy fun w hw=>H w (by rwa [show i+(j+1)=i+1+j by ring])
lemma aq3 {f:ℕ→ Pos→ ℝ}
  (H:∀ i x,I i x→ step K n V1 lam i x (f (i+1))≤ f i x) :
  ∀ (j i:ℕ) (x:Pos),I i x→ chain K n V1 lam j i x (f (i+j))≤ f i x
 | 0,_,_,_=>A12
 | j+1,i,x,hx=>by
   refine (ap9 hI hx fun y hy=>?_).trans (H i x hx)
   have:=aq3 H j (i+1) y hy
   rwa [show i+1+j=i+(j+1) by ring] at this
end Chain
lemma ac9 {K n:ℕ} (hn:1≤ n):(hz K n:ℝ)≤(K+1)*(n:ℝ)^(2/3:ℝ):=by
 have h1:(1:ℝ)≤(n:ℝ)^(2/3:ℝ) :=
  A49 (by exact_mod_cast hn) (by norm_num)
 have:=(B17 (show 0≤(K:ℝ)*(n:ℝ)^(2/3:ℝ) by positivity)).le
 unfold hz;linarith
lemma aa3 {n:ℕ} {s:cs8} {h:A8} (hl:h.length≤ s.cs7.card) :
  ct4 n (run s h)=ct4 n s+h.length:=by
 unfold ct4;rw [ct0.E4,A43 hl];ring
lemma Y4 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ I8 n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=Y4 n s ℓ t
   simp only [I8];split_ifs <;> linarith
lemma Y7 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ ab7 n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=Y7 n s ℓ t
   simp only [ab7];split_ifs <;> linarith
lemma Std.V9 {n:ℕ} {s:cs8} (h:Std n s):0≤ ct4 n s:=by
 have:=A47 h.1
 rw [A86,A88] at this
 have:(s.cs7.card:ℝ)≤ n:=by exact_mod_cast this
 unfold ct4;linarith
structure Inv (K n V1:ℕ) (D:ℝ) (i:ℕ) (x:Pos):Prop where
 std:Std n x.s
 bj0:ct4 n x.s≤(5*K+5)*(n:ℝ)^(2/3:ℝ)
 aa2:0≤ x.S1
 bh9:x.S1≤ x.S
 aa5:0≤ x.Z
 A_nonneg:0≤ x.A
 start:x.st=.run→ Start D n x.s x.ℓ
 bal:x.st≠ .sp1→ x.st≠ .sp2→1/2-x.S-x.Z+x.A≤ bl n x.s
 out:x.st=.ad8→ x.S=x.S1
 ph:x.st=.run→ i≤ V1→ x.S=x.S1
 lft:x.st=.left→ lv K n≤ ct4 n x.s
def bk3 (κ D:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ b:Bool),Early κ n s→ Std n s →
 0≤ ld ℓ s→ ld ℓ (run s [b])≤0→ b=!ℓ∧ Start D n (run s [b]) (!ℓ)
lemma Ends.length_le {K n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ} {z:A8}
  (h:Ends K n s ℓ θ z):z.length≤ hz K n:=by
 obtain ⟨k,hk,rfl⟩:=h
 rw [← hk];exact (cs9.I7 _ _ _).length_le
lemma ag3 {K n:ℕ} (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
  {s:cs8} (hs:ct4 n s≤ lv K n):hz K n≤ s.cs7.card:=by
 have h1:=ac9 (K:=K) hn
 have h0:(0:ℝ)≤(n:ℝ)^(2/3:ℝ):=by positivity
 have:(hz K n:ℝ)≤ s.cs7.card:=by
  unfold ct4 lv at hs;nlinarith
 exact_mod_cast this
lemma bt3 {K n:ℕ} {s:cs8} {m:ℝ} (hs:Std n s) (hm:m≤5*K+7)
  (h:ct4 n s≤ m*(n:ℝ)^(2/3:ℝ)):Early (5*K+7) n s :=
 ⟨hs.1,h.trans (A01 hm (by positivity))⟩
lemma bi9 {K n:ℕ} {D:ℝ} (hstd:bo8) (hn:1≤ n)
  (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n) (hst:bk3 (5*K+7) D n)
  {s:cs8} {ℓ:Bool} {θ:ℝ} (hs:Std n s) (hl:0≤ ld ℓ s) (hm:ct4 n s≤ lv K n)
  {z:A8} (hz:Ends K n s ℓ θ z) (hal:¬ ct2 s ℓ z):Start D n (run s z) (!ℓ):=by
 have hlen:=hz.length_le
 have hc:=ag3 hn hbig hm
 obtain ⟨h,hh,hzh⟩:=hz
 cases z with
 | nil =>
  exact absurd (fun t ht hne=>absurd (A72.1 ht) hne) hal
 | cons b t =>
  simp only [A02] at hlen
  have hlive:cs9.live (E3 n s ℓ θ) 0 t:=by
   refine cs9.S7 (k:=h) ?_ ?_ <;> rw [← hzh]
   ·exact A10 _ _
   ·exact fun e=>by simpa using congrArg List.length e
  have halt:ct2 s ℓ t:=by
   by_contra hc
   exact hlive t A06 (A33 _) (Or.inr hc)
  have hld:0≤ ld ℓ (run s t):=by
   rcases eq_or_ne t [] with rfl | hne
   ·exact hl
   ·exact (halt t A06 hne).le
  have hend:ld ℓ (run s (b :: t))≤0:=by
   by_contra hc
   refine hal fun u hu hne=>?_
   rcases A48.1 hu with rfl | hu
   ·exact B09.1 hc
   ·exact halt u hu hne
  have hts:=(hstd n s hs t (by omega)).1
  refine (hst (run s t) ℓ b (bt3 hts (m:=5*K+5) (by linarith) ?_) hts hld hend).2
  rw [aa3 (by omega)]
  have h1:=ac9 (K:=K) hn
  have h2:(t.length:ℝ)≤ TwoBasket.hz K n:=by exact_mod_cast (by omega:t.length≤ _)
  unfold lv at hm;linarith
lemma cj3 {n:ℕ} (hstd:bo8) {s:cs8} (hs:Std n s) {z:A8}
  (hz:z.length≤ s.cs7.card) (ℓ:Bool) :
  bl n s-max (-wv ℓ z) 0/2-I8 n s ℓ z+ab7 n s ℓ z≤ bl n (run s z):=by
 rw [(hstd n s hs z hz).2.2.2 ℓ]
 have:=A07 (-wv ℓ z) 0
 linarith
lemma ca3 {K n V1:ℕ} {lam D:ℝ} (hstd:bo8) (hn:1≤ n)
  (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n) (hst:bk3 (5*K+7) D n) :
  Closed K n V1 lam (Inv K n V1 D):=by
 intro i x hx
 refine ⟨fun hr hm z hz=>?_,fun hr hm=>?_,fun hr=>?_⟩
 ·have hc:=ag3 hn hbig hm
  have hlen:z.length≤ x.s.cs7.card:=hz.length_le.trans hc
  have hw:0≤ max (-wv x.ℓ z) 0:=A03 _ _
  have hb:=hx.bal (by simp [hr]) (by simp [hr])
  have hb':=cj3 hstd hx.std hlen x.ℓ
  have hstart:=hx.start hr
  constructor
  ·exact (hstd n x.s hx.std z hlen).1
  ·have h1:=ac9 (K:=K) hn
   have h2:(z.length:ℝ)≤ TwoBasket.hz K n:=by exact_mod_cast hz.length_le
   simp only [next];rw [aa3 hlen];unfold lv at hm;linarith
  ·have:=hx.aa2
   simp only [next];split_ifs <;> linarith
  ·have:=hx.bh9
   simp only [next];split_ifs <;> linarith
  ·have:=hx.aa5;have:=Y4 n x.s x.ℓ z
   simp only [next];split_ifs <;> linarith
  ·have:=hx.A_nonneg;have:=Y7 n x.s x.ℓ z
   simp only [next];linarith
  ·intro h
   refine bi9 hstd hn hbig hst hx.std hstart.2.1 hm hz fun hal=>?_
   simp only [next,hal,if_true] at h
   split_ifs at h
  ·intro h1 h2
   have hsp:¬ spent n x.s (thr n V1 lam i) z:=by
    intro hsp
    simp only [next,hsp,if_true] at h1 h2
    split_ifs at h1 h2 <;> simp_all
   simp only [next,hsp,if_false];linarith
  ·intro h
   simp only [next] at h ⊢
   split_ifs at h ⊢ with h1 h2 h3 h4
   rw [hx.ph hr (by omega)]
  ·intro _ hi
   simp only [next]
   rw [A09 (by omega),hx.ph hr (by omega)]
  ·intro h
   simp only [next] at h
   split_ifs at h
 ·exact ⟨hx.std,hx.bj0,hx.aa2,hx.bh9,hx.aa5,hx.A_nonneg,
   fun h=>by simp at h,fun _ _=>hx.bal (by simp [hr]) (by simp [hr]),
   fun h=>by simp at h,fun h=>by simp at h,fun _=>(B09.1 hm).le⟩
 ·exact ⟨hx.std,hx.bj0,hx.aa2,hx.bh9,hx.aa5,hx.A_nonneg,
   fun h=>absurd h hr,hx.bal,hx.out,fun h=>absurd h hr,hx.lft⟩
section Bounds
variable {K n V1:ℕ} {lam D:ℝ} {I:ℕ→ Pos→ Prop} (hI:Closed K n V1 lam I)
include hI in
lemma ac7 {g:Pos→ ℝ} {q:ℕ→ ℝ} (hq:∀ i,0≤ q i)
  (H:∀ i x,I i x→ step K n V1 lam i x g≤ q i*g x):∀ (j i:ℕ) (x:Pos),I i x →
   chain K n V1 lam j i x g≤(∏ k∈ Finset.range j,q (i+k))*g x
 | 0,_,_,_=>by simp [chain]
 | j+1,i,x,hx=>by
   have h1:chain K n V1 lam (j+1) i x g ≤
     step K n V1 lam i x fun y=>(∏ k∈ Finset.range j,q (i+1+k))*g y :=
    ap9 hI hx fun y hy=>ac7 hq H j (i+1) y hy
   rw [bu0] at h1
   refine h1.trans ((A00 (H i x hx)
    (Finset.prod_nonneg fun _ _=>hq _)).trans_eq ?_)
   rw [Finset.prod_range_succ',← A93]
   simp only [show ∀ k,i+1+k=i+(k+1) from fun k=>by ring,Nat.add_zero]
include hI in
lemma ao9 {g:Pos→ ℝ} {c:ℕ→ ℝ}
  (H:∀ i x,I i x→ step K n V1 lam i x g≤ g x+c i):∀ (j i:ℕ) (x:Pos),I i x →
   chain K n V1 lam j i x g≤ g x+∑ k∈ Finset.range j,c (i+k)
 | 0,_,_,_=>by simp [chain]
 | j+1,i,x,hx=>by
   have h1:chain K n V1 lam (j+1) i x g ≤
     step K n V1 lam i x fun y=>g y+∑ k∈ Finset.range j,c (i+1+k) :=
    ap9 hI hx fun y hy=>ao9 H j (i+1) y hy
   rw [bt7,bi3] at h1
   have h2:=H i x hx
   rw [A95]
   simp only [show ∀ k,i+1+k=i+(k+1) from fun k=>by ring] at h1
   simp only [Nat.add_zero]
   linarith
lemma ad5 {i:ℕ} {x:Pos} {f:Pos→ ℝ} {c:ℝ}
  (h1:x.st=.run→ ct4 n x.s≤ lv K n →
   vE K n x.s x.ℓ (thr n V1 lam i) (fun z=>f (next n V1 lam i x z))≤ c)
  (h2:x.st=.run→ f { x with st:=.left }≤ c) (h3:x.st≠ .run→ f x≤ c) :
  step K n V1 lam i x f≤ c:=by
 unfold step;split_ifs with a b
 exacts [h1 a b,h2 a,h3 a]
end Bounds
def ab6 (K:ℕ) (C:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool) (θ:ℝ),
 Early (5*K+7) n s→ Std n s→0≤ ld ℓ s→ ld ℓ s≤ n →
  vE K n s ℓ θ (fun z=>(z.length:ℝ))≤ C*(n:ℝ)^(1/3:ℝ) ∧
  vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then 1 else 0)≤ C*(n:ℝ)^(-(1/3):ℝ) ∧
  vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0)≤ C ∧
  vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0^2)≤ C*(n:ℝ)^(1/3:ℝ) ∧
  vE K n s ℓ θ (fun z=>wv ℓ z^4)≤ C*n
def ZAt (K:ℕ) (C μ:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool),
 Early (5*K+7) n s→ Std n s→0≤ ld ℓ s→ ld ℓ s≤ n →
  vE K n s ℓ (hh n) (fun z=>if spent n s (hh n) z then 1 else Real.exp (μ*I8 n s ℓ z)) ≤
   1+C*μ*(n:ℝ)^(1/12:ℝ)
def NAt (K:ℕ) (lam γ μ:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool),
 Early (5*K+7) n s→ Std n s→0≤ ld ℓ s→ ld ℓ s≤ n →
  (∀ z,Ends K n s ℓ (-lam*hh n) z→ ¬ spent n s (-lam*hh n) z→ I8 n s ℓ z=0) ∧
  vE K n s ℓ (-lam*hh n) (fun z=>if returns n s ℓ (-lam*hh n) z
    then Real.exp (-μ*ab7 n s ℓ z) else 0)≤1-γ*μ*(n:ℝ)^(1/12:ℝ)
section Moments
variable {K n V1:ℕ} {lam D C:ℝ}
lemma Inv.early {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x):Early (5*K+7) n x.s :=
 bt3 hx.std (by linarith) hx.bj0
lemma bg2 (hn:1≤ n) (hC:0 < C) (hM:ab6 K C n) {s:cs8} {ℓ:Bool} (θ:ℝ)
  (he:Early (5*K+7) n s) (hs:Std n s) (h0:0≤ ld ℓ s) (h1:ld ℓ s≤ n)
  {S:ℝ} (hS:0≤ S) :
  vE K n s ℓ θ (fun z=>(S+max (-wv ℓ z) 0/2+(n:ℝ)^(1/3:ℝ))^4) ≤
   (1+5*C*(n:ℝ)^(-(1/3):ℝ))*(S+(n:ℝ)^(1/3:ℝ))^4:=by
 obtain ⟨-,-,m1,m2,m4⟩:=hM s ℓ θ he hs h0 h1
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have e1:(n:ℝ)^(-(1/3):ℝ)=((n:ℝ)^(1/3:ℝ))⁻¹:=A51 hn0.le _
 have e2:(n:ℝ)=((n:ℝ)^(1/3:ℝ))^3:=by
  rw [← A16,← A25 hn0.le];norm_num
 have hb:0<(n:ℝ)^(1/3:ℝ):=by positivity
 rw [e1]
 generalize (n:ℝ)^(1/3:ℝ)=β at *
 set y:=S+β with hy
 have hyb:β≤ y:=by linarith
 have hy0:0 < y:=by linarith
 have key:∀ z,(S+max (-wv ℓ z) 0/2+β)^4 ≤
   y^4+(2*y^3*max (-wv ℓ z) 0+((3/2*y^2+y*β/4)*max (-wv ℓ z) 0^2 +
    (y/β/4+1/16)*wv ℓ z^4)):=by
  intro z
  have hm0:0≤ max (-wv ℓ z) 0:=A03 _ _
  have hm4:max (-wv ℓ z) 0^4≤ wv ℓ z^4:=by
   rcases C02 (-wv ℓ z) 0 with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h]
   ·exact A61 (by ring)
   ·have:0≤ wv ℓ z^4:=by positivity
    simpa using this
  generalize max (-wv ℓ z) 0=m at *
  have h3:m^3≤ β*m^2/2+m^4/β/2:=by
   have:β*m^2/2+m^4/β/2-m^3=m^2*(β-m)^2/(2*β):=by
    field_simp;ring
   have h:0≤ m^2*(β-m)^2/(2*β):=by positivity
   linarith
  have h4:(y/β/4+1/16)*m^4≤(y/β/4+1/16)*wv ℓ z^4 :=
   A00 hm4 (by positivity)
  have h5:y/2*m^3≤ y/2*(β*m^2/2+m^4/β/2) :=
   A00 h3 (by positivity)
  have e:(S+m/2+β)^4=y^4+2*y^3*m+3/2*y^2*m^2+y/2*m^3
    + m^4/16:=by rw [hy];ring
  have e':y/2*(β*m^2/2+m^4/β/2) =
    y*β/4*m^2+y/β/4*m^4:=by field_simp;ring
  rw [e];linarith
 refine (F5 fun z _=>key z).trans ?_
 rw [Q7,M6,Q7,ah2,Q7,ah2,ah2]
 have a1:=A00 m1 (show 0≤2*y^3 by positivity)
 have a2:=A00 m2 (show 0≤3/2*y^2+y*β/4 by positivity)
 have a4:=A00 m4 (show 0≤ y/β/4+1/16 by positivity)
 rw [e2] at a4
 have b1:y^2*β≤ y^3:=by nlinarith [A35 y]
 have b2:y*β^2≤ y^3:=by
  have:β^2≤ y^2:=by gcongr
  nlinarith
 have b3:β^3≤ y^3:=by gcongr
 have c4:(y/β/4+1/16)*(C*β^3)=C*(y*β^2/4+β^3/16):=by
  field_simp
 have tot:2*y^3*C+((3/2*y^2+y*β/4)*(C*β) +
   (y/β/4+1/16)*(C*β^3))≤5*C*y^3:=by
  rw [c4]
  have:=A00 b1 hC.le
  have:=A00 b2 hC.le
  have:=A00 b3 hC.le
  have:0 < C*y^3:=by positivity
  nlinarith
 have fin:5*C*y^3≤5*C*β⁻¹*y^4:=by
  have:y^3≤ β⁻¹*y^4:=by
   rw [C00,A18 hb];nlinarith [B63 hy0 3]
  nlinarith
 linarith
lemma cp6 (hn:1≤ n) (hC:0 < C) (hM:ab6 K C n) (i:ℕ) (x:Pos)
  (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>(y.S+(n:ℝ)^(1/3:ℝ))^4) ≤
   (1+5*C*(n:ℝ)^(-(1/3):ℝ))*(x.S+(n:ℝ)^(1/3:ℝ))^4:=by
 have hself:(x.S+(n:ℝ)^(1/3:ℝ))^4 ≤
   (1+5*C*(n:ℝ)^(-(1/3):ℝ))*(x.S+(n:ℝ)^(1/3:ℝ))^4 :=
  B05 (by positivity) (by
   have:0≤5*C*(n:ℝ)^(-(1/3):ℝ):=by positivity
   linarith)
 refine ad5 (fun hr hm=>?_) (fun _=>hself) (fun _=>hself)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 exact bg2 hn hC hM _ hx.early hs h0 h1 (hx.aa2.trans hx.bh9)
lemma cn2 (hn:1≤ n) (hC:0 < C) (hM:ab6 K C n) (i:ℕ) (x:Pos)
  (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>(y.S1+(n:ℝ)^(1/3:ℝ))^4) ≤
   (if i < V1 then 1+5*C*(n:ℝ)^(-(1/3):ℝ) else 1) *
    (x.S1+(n:ℝ)^(1/3:ℝ))^4:=by
 have hself:(x.S1+(n:ℝ)^(1/3:ℝ))^4 ≤
   (if i < V1 then 1+5*C*(n:ℝ)^(-(1/3):ℝ) else 1) *
    (x.S1+(n:ℝ)^(1/3:ℝ))^4 :=
  B05 (by positivity) (by
   have:0≤5*C*(n:ℝ)^(-(1/3):ℝ):=by positivity
   split_ifs <;> linarith)
 refine ad5 (fun hr hm=>?_) (fun _=>hself) (fun _=>hself)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 by_cases hi:i < V1
 ·simp only [next,hi,if_true]
  exact bg2 hn hC hM _ hx.early hs h0 h1 hx.aa2
 ·simp only [next,hi,if_false,M6,A82,le_refl]
lemma cc1 (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
  (hC:0 < C) (hM:ab6 K C n) (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>ct4 n y.s)≤ ct4 n x.s+C*(n:ℝ)^(1/3:ℝ):=by
 have h:0≤ C*(n:ℝ)^(1/3:ℝ):=by positivity
 refine ad5 (fun hr hm=>?_) (fun _=>by simpa using h) (fun _=>by simpa using h)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 simp only [next]
 rw [af3 (g:=fun z=>ct4 n x.s+(z.length:ℝ)) fun z hz =>
  aa3 (hz.length_le.trans (ag3 hn hbig hm)),Q7,M6]
 linarith [(hM x.s x.ℓ (thr n V1 lam i) hx.early hs h0 h1).1]
lemma cl1 (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
  (hC:0 < C) (hM:ab6 K C n) (μ:ℝ) (i:ℕ) (x:Pos)
  (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>Real.exp (μ*ct4 n y.s)) ≤
   (1+C*(n:ℝ)^(-(1/3):ℝ)*Real.exp (μ*((K+1)*(n:ℝ)^(2/3:ℝ)))) *
    Real.exp (μ*ct4 n x.s):=by
 have hself:Real.exp (μ*ct4 n x.s)≤(1+C*(n:ℝ)^(-(1/3):ℝ) *
   Real.exp (μ*((K+1)*(n:ℝ)^(2/3:ℝ))))*Real.exp (μ*ct4 n x.s) :=
  B05 (by positivity) (by
   have:0≤ C*(n:ℝ)^(-(1/3):ℝ) *
    Real.exp (μ*((K+1)*(n:ℝ)^(2/3:ℝ))):=by positivity
   linarith)
 refine ad5 (fun hr hm=>?_) (fun _=>hself) (fun _=>hself)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 set M:ℝ:=(K+1)*(n:ℝ)^(2/3:ℝ) with hMd
 have hM0:0 < M:=by positivity
 have key:∀ z,Ends K n x.s x.ℓ (thr n V1 lam i) z→ Real.exp (μ*ct4 n (run x.s z)) ≤
   Real.exp (μ*ct4 n x.s)*(1+Real.exp (μ*M)/M*z.length):=by
  intro z hz
  rw [aa3 (hz.length_le.trans (ag3 hn hbig hm)),mul_add,A41]
  refine A00 ?_ (A26 _).le
  have hl:(z.length:ℝ)≤ M :=
   (Nat.cast_le.2 hz.length_le).trans (ac9 hn)
  have ht0:0≤(z.length:ℝ)/M:=by positivity
  have ht1:(z.length:ℝ)/M≤1:=(B26 hM0).2 hl
  have:=convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (μ*M))
   (C09.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul,A85,A84,Real.exp_zero,A74] at this
  have e:(z.length:ℝ)/M*(μ*M)=μ*z.length:=by field_simp
  rw [e] at this
  have e':Real.exp (μ*M)/M*z.length=z.length/M*Real.exp (μ*M):=by ring
  rw [e'];linarith
 refine (F5 key).trans ?_
 rw [ah2,Q7,M6,ah2,B29]
 refine A01 ?_ (A26 _).le
 have hL:=(hM x.s x.ℓ (thr n V1 lam i) hx.early hs h0 h1).1
 have h2:Real.exp (μ*M)/M*vE K n x.s x.ℓ (thr n V1 lam i) (fun z=>(z.length:ℝ)) ≤
   Real.exp (μ*M)/M*(C*(n:ℝ)^(1/3:ℝ)) :=
  A00 hL (by positivity)
 have h3:(n:ℝ)^(1/3:ℝ)/M≤(n:ℝ)^(-(1/3):ℝ):=by
  rw [A17 hM0,hMd]
  have e:(n:ℝ)^(-(1/3):ℝ)*((K+1)*(n:ℝ)^(2/3:ℝ)) =
    (K+1)*(n:ℝ)^(1/3:ℝ):=by
   rw [mul_left_comm,← A21 hn0];norm_num
  rw [e]
  have:0≤(K:ℝ)*(n:ℝ)^(1/3:ℝ):=by positivity
  linarith
 have h4:=A00 h3 (show 0≤ C*Real.exp (μ*M) by positivity)
 have e5:Real.exp (μ*M)/M*(C*(n:ℝ)^(1/3:ℝ)) =
   C*Real.exp (μ*M)*((n:ℝ)^(1/3:ℝ)/M):=by ring
 rw [e5] at h2;linarith
lemma cp4 {μ:ℝ} (hC:0 < C) (hμ:0≤ μ) (hZ:ZAt K C μ n) {γ μ':ℝ}
  (hN:NAt K lam γ μ' n) (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>Real.exp (μ*y.Z)) ≤
   (if i < V1 then 1+C*μ*(n:ℝ)^(1/12:ℝ) else 1)*Real.exp (μ*x.Z):=by
 have hself:Real.exp (μ*x.Z) ≤
   (if i < V1 then 1+C*μ*(n:ℝ)^(1/12:ℝ) else 1)*Real.exp (μ*x.Z) :=
  B05 (by positivity) (by
   have:0≤ C*μ*(n:ℝ)^(1/12:ℝ):=by positivity
   split_ifs <;> linarith)
 refine ad5 (fun hr hm=>?_) (fun _=>hself) (fun _=>hself)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 by_cases hi:i < V1
 ·have ht:thr n V1 lam i=hh n:=A09 hi
  rw [af3 (g:=fun z=>Real.exp (μ*x.Z) *
   if spent n x.s (hh n) z then 1 else Real.exp (μ*I8 n x.s x.ℓ z)) fun z _=>?_,ah2,
   A09 hi,ht,B29]
  ·exact A01 (hZ x.s x.ℓ hx.early hs h0 h1) (A26 _).le
  ·simp only [next,ht];split_ifs
   ·simp
   ·rw [← A41];ring_nf
 ·have ht:thr n V1 lam i=-lam*hh n:=A08 hi
  rw [af3 (g:=fun _=>Real.exp (μ*x.Z)) fun z hz=>?_,M6,A08 hi,A82]
  simp only [next];split_ifs with h
  ·rfl
  ·rw [ht] at h hz
   rw [(hN x.s x.ℓ hx.early hs h0 h1).1 z hz h,A70]
lemma cq6 {γ μ:ℝ} (hμ:0≤ μ) (hN:NAt K lam γ μ n) (i:ℕ) (x:Pos)
  (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>if y.st=.run then Real.exp (-μ*y.A) else 0) ≤
   (if i < V1 then 1 else Real.exp (-(γ*μ*(n:ℝ)^(1/12:ℝ)))) *
    (if x.st=.run then Real.exp (-μ*x.A) else 0):=by
 have hself:(0:ℝ)≤(if i < V1 then 1 else Real.exp (-(γ*μ*(n:ℝ)^(1/12:ℝ)))) *
    (if x.st=.run then Real.exp (-μ*x.A) else 0):=by
  split_ifs <;> positivity
 refine ad5 (fun hr hm=>?_) (fun _=>by simpa using hself) (fun h=>by simp [h])
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 rw [A09 hr]
 have hst:∀ z,(next n V1 lam i x z).st=.run↔ returns n x.s x.ℓ (thr n V1 lam i) z:=by
  intro z
  by_cases a:hit n x.s (thr n V1 lam i) z <;> by_cases b:ct2 x.s x.ℓ z <;>
   by_cases hi:i < V1 <;> simp [next,returns,spent,a,b,hi]
 simp only [hst]
 by_cases hi:i < V1
 ·rw [A09 hi,A82]
  refine (F5 (g:=fun _=>Real.exp (-μ*x.A)) fun z _=>?_).trans_eq (M6 _)
  split_ifs
  ·refine A60.2 ?_
   have:=A13 hμ (Y7 n x.s x.ℓ z)
   simp only [next];linarith
  ·positivity
 ·have ht:thr n V1 lam i=-lam*hh n:=A08 hi
  rw [A08 hi,ht,af3 (g:=fun z=>Real.exp (-μ*x.A) *
   if returns n x.s x.ℓ (-lam*hh n) z then Real.exp (-μ*ab7 n x.s x.ℓ z) else 0)
   fun z _=>?_,ah2,B29]
  ·refine A01 ((hN x.s x.ℓ hx.early hs h0 h1).2.trans ?_)
    (A26 _).le
   linarith [A94 (-(γ*μ*(n:ℝ)^(1/12:ℝ)))]
  ·split_ifs
   ·rw [← A41];simp only [next];ring_nf
   ·simp
lemma cg6 (hC:0 < C) (hM:ab6 K C n) (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>if y.st=.ad8 then 1 else 0) ≤
   (if x.st=.ad8 then 1 else 0) +
    (if i < V1 then C*(n:ℝ)^(-(1/3):ℝ) else 0):=by
 have h:(0:ℝ)≤ if i < V1 then C*(n:ℝ)^(-(1/3):ℝ) else 0:=by
  split_ifs <;> positivity
 refine ad5 (fun hr hm=>?_) (fun hr=>by simpa [hr] using h) (fun _=>by linarith)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 have h2:=(hM x.s x.ℓ (thr n V1 lam i) hx.early hs h0 h1).2.1
 rw [A08 (by simp [hr]),A84]
 by_cases hi:i < V1
 ·rw [A09 hi]
  refine (F5 fun z _=>?_).trans h2
  by_cases a:hit n x.s (thr n V1 lam i) z <;> by_cases b:ct2 x.s x.ℓ z <;>
   simp [next,F9,spent,a,b,hi]
 ·rw [A08 hi]
  refine (F5 (g:=fun _=>0) fun z _=>?_).trans_eq (M6 _)
  by_cases a:hit n x.s (thr n V1 lam i) z <;> by_cases b:ct2 x.s x.ℓ z <;>
   simp [next,spent,a,b,hi]
lemma cj9 (hC:0 < C) (hM:ab6 K C n) (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>if y.st=.ad8∨ y.st=.au6 then 1 else 0) ≤
   (if x.st=.ad8∨ x.st=.au6 then 1 else 0)+C*(n:ℝ)^(-(1/3):ℝ):=by
 have h:(0:ℝ)≤ C*(n:ℝ)^(-(1/3):ℝ):=by positivity
 refine ad5 (fun hr hm=>?_) (fun hr=>by simpa [hr] using h) (fun _=>by linarith)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 have h2:=(hM x.s x.ℓ (thr n V1 lam i) hx.early hs h0 h1).2.1
 rw [A08 (by simp [hr]),A84]
 refine (F5 fun z _=>?_).trans h2
 by_cases a:hit n x.s (thr n V1 lam i) z <;> by_cases b:ct2 x.s x.ℓ z <;>
  by_cases hi:i < V1 <;> simp [next,F9,spent,a,b,hi]
end Moments
def bad (κ':ℝ) (n:ℕ) (x:Pos):ℝ :=
 if 2*(n:ℝ)^(2/3:ℝ) < ct4 n x.s∨ κ'*(n:ℝ)^(1/3:ℝ) < x.S+x.Z
  then 1+(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ) else 0
def af4 (n:ℕ) (lam e:ℝ) (x:Pos):ℝ :=
 match x.st with
 | .run=>tk n x.s
 | .ad8=>tk n x.s
 | .left=>tk n x.s
 | .sp1=>hh n
 | .sp2=>-(lam*hh n+e)
 | .au6=>0
def valA (n V1:ℕ) (lam e g:ℝ) (i:ℕ) (x:Pos):ℝ :=
 match x.st with
 | .run=>tk n x.s+g*(min i V1:ℕ)
 | .left=>tk n x.s
 | .sp2=>g*V1-(lam*hh n+e)
 | .sp1=>0
 | .ad8=>0
 | .au6=>0
def bp3 (K:ℕ) (D κ' C:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool),
 Early (5*K+7) n s→ Start D n s ℓ →
  (Early 2 n s→ um n s≤ κ'*(n:ℝ)^(1/3:ℝ) →
   c₂/(16*√n)≤ net K n s ℓ (hh n) 0) ∧
  -(C/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)))≤ net K n s ℓ (hh n) 0
def bt1 (K:ℕ) (D κ' lam C:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool),
 Early (5*K+7) n s→ Start D n s ℓ →
  let p:=vE K n s ℓ (-lam*hh n) fun z=>if spent n s (-lam*hh n) z then 1 else 0
  (Early 2 n s→ um n s≤ κ'*(n:ℝ)^(1/3:ℝ) →
   c₂/(16*√n)-C*(n:ℝ)^(-(5/12):ℝ)*p ≤
    net K n s ℓ (-lam*hh n) (lam*hh n)) ∧
  -(C/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)))-C*(n:ℝ)^(-(5/12):ℝ)*p ≤
   net K n s ℓ (-lam*hh n) (lam*hh n)
def bs5 (K n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool) (θ:ℝ),
 Early (5*K+7) n s→ Std n s →
  vE K n s ℓ θ (fun z=>if spent n s θ z then ct1 s z else tk n (run s z))≤ tk n s
section Value
variable {K n V1:ℕ} {lam D C κ':ℝ}
lemma Y5:0 < c₂:=by unfold c₂;positivity
lemma Inv.aa4 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x):0≤ x.S :=
 hx.aa2.trans hx.bh9
lemma as6 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x):0≤ bad κ' n x:=by
 have:=hx.aa4;have:=hx.aa5
 unfold bad;split_ifs <;> positivity
lemma bi1 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x) (h1:x.st≠ .sp1) (h2:x.st≠ .sp2) :
  um n x.s≤ x.S+x.Z:=by
 have:=hx.bal h1 h2
 have:=hx.A_nonneg;have:=hx.aa4;have:=hx.aa5
 exact B38 (by linarith) (by linarith)
lemma ck4 (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
  {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x) (hm:ct4 n x.s≤ lv K n) {θ:ℝ} {z:A8}
  (hz:Ends K n x.s x.ℓ θ z):bad κ' n x≤ bad κ' n (next n V1 lam i x z):=by
 have h0:=hx.aa4;have h0':=hx.aa5
 have h1:x.S+x.Z≤(next n V1 lam i x z).S+(next n V1 lam i x z).Z:=by
  have:=Y4 n x.s x.ℓ z
  have:0≤ max (-wv x.ℓ z) 0:=A03 _ _
  simp only [next];split_ifs <;> linarith
 have h2:ct4 n x.s≤ ct4 n (next n V1 lam i x z).s:=by
  simp only [next]
  rw [aa3 (hz.length_le.trans (ag3 hn hbig hm))]
  linarith [(A04 z.length:(0:ℝ)≤ _)]
 have h3:0≤(n:ℝ)^(-(1/3):ℝ):=by positivity
 have h4:=A01 h1 h3
 have h5:=A13 (B87 h0 h0') h3
 unfold bad
 split_ifs with a b b
 ·linarith
 ·exact absurd (a.imp (fun h=>h.trans_le h2) fun h=>h.trans_le h1) b
 ·linarith
 ·exact A12
lemma bx6 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x) (hr:x.st=.run)
  (h:¬(2*(n:ℝ)^(2/3:ℝ) < ct4 n x.s∨ κ'*(n:ℝ)^(1/3:ℝ) < x.S+x.Z)) :
  Early 2 n x.s∧ um n x.s≤ κ'*(n:ℝ)^(1/3:ℝ):=by
 push Not at h
 exact ⟨⟨hx.std.1,h.1⟩,(bi1 hx (by simp [hr]) (by simp [hr])).trans h.2⟩
lemma bx3 {i:ℕ} {x:Pos} (hC:0 < C) (hx:Inv K n V1 D i x) (hr:x.st=.run) :
  C/√n*(1+um n x.s*(n:ℝ)^(-(1/3):ℝ)) ≤
   C/√n*(1+(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ)):=by
 have:=bi1 hx (by simp [hr]) (by simp [hr])
 gcongr
lemma cn7 (hC:0 < C) (h:bp3 K D κ' C n) {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x)
  (hr:x.st=.run) :
  c₂/(16*√n)-(C+c₂/16)/√n*bad κ' n x≤ net K n x.s x.ℓ (hh n) 0:=by
 obtain ⟨h1,h2⟩:=h x.s x.ℓ hx.early (hx.start hr)
 unfold bad
 split_ifs with b
 ·have h3:=bx3 hC hx hr
  have h4:0≤(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ) :=
   A13 (B87 hx.aa4 hx.aa5) (by positivity)
  have h5:0≤ c₂/(16*√n):=by have:=Y5;positivity
  have e:(C+c₂/16)/√n=C/√n+c₂/(16*√n):=by
   rw [C13,div_div]
  rw [e]
  have:=A13 h5 h4
  linarith
 ·obtain ⟨a1,a2⟩:=bx6 hx hr b
  simpa using h1 a1 a2
lemma co0 (hC:0 < C) (h:bt1 K D κ' lam C n) {i:ℕ} {x:Pos}
  (hx:Inv K n V1 D i x) (hr:x.st=.run) :
  -((C+c₂/16)/√n*bad κ' n x)-C*(n:ℝ)^(-(5/12):ℝ) *
   vE K n x.s x.ℓ (-lam*hh n) (fun z=>if spent n x.s (-lam*hh n) z then 1 else 0) ≤
   net K n x.s x.ℓ (-lam*hh n) (lam*hh n):=by
 obtain ⟨h1,h2⟩:=h x.s x.ℓ hx.early (hx.start hr)
 have h5:0≤ c₂/(16*√n):=by have:=Y5;positivity
 unfold bad
 split_ifs with b
 ·have h3:=bx3 hC hx hr
  have h4:0≤(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ) :=
   A13 (B87 hx.aa4 hx.aa5) (by positivity)
  have e:(C+c₂/16)/√n=C/√n+c₂/(16*√n):=by
   rw [C13,div_div]
  rw [e]
  have:=A13 h5 h4
  linarith
 ·obtain ⟨a1,a2⟩:=bx6 hx hr b
  have:=h1 a1 a2
  simp only [A85,neg_zero];linarith
lemma az7 (hS:bs5 K n) {s:cs8} {ℓ:Bool} (θ β:ℝ) (he:Early (5*K+7) n s)
  (hs:Std n s) :
  vE K n s ℓ θ (fun z=>if spent n s θ z then -β else if ct2 s ℓ z then 0
   else tk n (run s z))≤ tk n s-net K n s ℓ θ β:=by
 have h1:=hS s ℓ θ he hs
 have h2:vE K n s ℓ θ (fun z=>if spent n s θ z then ct1 s z else tk n (run s z)) =
   vE K n s ℓ θ (fun z=>if spent n s θ z then -β else if ct2 s ℓ z then 0
   else tk n (run s z))+net K n s ℓ θ β:=by
  unfold net;rw [← Q7]
  refine af3 fun z _=>?_
  split_ifs <;> ring
 linarith
lemma br6 {v:ℕ→ Pos→ ℝ} {c:ℝ} (hc:0≤ c) {i:ℕ} {x:Pos}
  (hx:Inv K n V1 D i x) (hv:v (i+1) x≤ v i x) :
  v (i+1) x-c*(i+1:ℕ)*bad κ' n x≤ v i x-c*i*bad κ' n x:=by
 have:=A13 hc (as6 (κ':=κ') hx)
 push_cast;linarith
lemma bp7 (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
  {v:ℕ→ Pos→ ℝ} {c:ℝ} (hc:0≤ c) {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x)
  (hfr:x.st≠ .run→ v (i+1) x≤ v i x)
  (hleft:x.st=.run→ v (i+1) { x with st:=.left }≤ v i x)
  (hrun:x.st=.run→ vE K n x.s x.ℓ (thr n V1 lam i)
   (fun z=>v (i+1) (next n V1 lam i x z))≤ v i x+c*bad κ' n x) :
  step K n V1 lam i x (fun y=>v (i+1) y-c*(i+1:ℕ)*bad κ' n y) ≤
   v i x-c*i*bad κ' n x:=by
 refine ad5 (fun hr hm=>?_) (fun hr=>?_) (fun hr=>br6 hc hx (hfr hr))
 ·refine (F5 (g:=fun z=>v (i+1) (next n V1 lam i x z) +
   -(c*(i+1:ℕ)*bad κ' n x)) fun z hz=>?_).trans ?_
  ·have:=A00 (ck4 (κ':=κ') (lam:=lam) hn hbig hx hm hz)
    (show 0≤ c*(i+1:ℕ) by positivity)
   linarith
  ·rw [Q7,M6]
   have:=hrun hr
   push_cast;linarith
 ·have h1:=hleft hr
  have h2:=A13 hc (as6 (κ':=κ') hx)
  have e:bad κ' n { x with st:=.left }=bad κ' n x:=rfl
  rw [e];push_cast;linarith
variable (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
 (hS:bs5 K n) (hC:0 < C) (h1:bp3 K D κ' C n) (h2:bt1 K D κ' lam C n)
include hS hC h2 in
lemma bg1 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x) (hr:x.st=.run) {G:ℝ} :
  vE K n x.s x.ℓ (-lam*hh n) (fun z=>G+if spent n x.s (-lam*hh n) z
   then -(lam*hh n+C*(n:ℝ)^(-(5/12):ℝ)) else if ct2 x.s x.ℓ z then 0
   else tk n (run x.s z))≤ tk n x.s+G+(C+c₂/16)/√n*bad κ' n x:=by
 have a1:=az7 hS (ℓ:=x.ℓ) (-lam*hh n) (lam*hh n) hx.early hx.std
 have a2:=co0 hC h2 hx hr
 have e:∀ z,(if spent n x.s (-lam*hh n) z
   then -(lam*hh n+C*(n:ℝ)^(-(5/12):ℝ)) else if ct2 x.s x.ℓ z then 0
   else tk n (run x.s z))=(if spent n x.s (-lam*hh n) z then -(lam*hh n)
    else if ct2 x.s x.ℓ z then 0 else tk n (run x.s z)) +
    -(C*(n:ℝ)^(-(5/12):ℝ))*(if spent n x.s (-lam*hh n) z then 1 else 0):=by
  intro z;split_ifs <;> ring
 simp only [e]
 rw [Q7,M6,Q7,ah2]
 linarith
include hn hbig hS hC h2 in
lemma cm5 (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) y -
    (C+c₂/16)/√n*(i+1:ℕ)*bad κ' n y) ≤
   af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) x-(C+c₂/16)/√n*i*bad κ' n x:=by
 have hc:0≤(C+c₂/16)/√n:=by have:=Y5;positivity
 refine bp7 (v:=fun _ y=>af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) y) hn hbig hc hx
  (fun _=>A12) (fun hr=>by simp [af4,hr]) fun hr=>?_
 have ev:af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) x=tk n x.s:=by simp [af4,hr]
 rw [ev]
 by_cases hi:i < V1
 ·have ht:thr n V1 lam i=hh n:=A09 hi
  have h3:=A13 hc (as6 (κ':=κ') hx)
  rw [ht]
  refine (F5 fun z _=>?_).trans ((hS x.s x.ℓ (hh n) hx.early hx.std).trans (by linarith))
  by_cases a:spent n x.s (hh n) z
  ·simpa [af4,next,ht,a,hi] using a.2.2
  ·by_cases b:ct2 x.s x.ℓ z <;> simp [af4,next,ht,a,b,hi]
 ·have ht:thr n V1 lam i=-lam*hh n:=A08 hi
  have h3:=bg1 hS hC h2 hx hr (G:=0)
  rw [ht]
  refine (F5 fun z _=>?_).trans (h3.trans (by linarith))
  by_cases a:spent n x.s (-lam*hh n) z <;> by_cases b:ct2 x.s x.ℓ z <;>
   simp only [af4,next,ht,a,b,hi,if_true,if_false,A84,le_refl]
include hn hbig hS hC h1 h2 in
lemma co9 (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ))
    (c₂/(16*√n)) (i+1) y-(C+c₂/16)/√n*(i+1:ℕ)*bad κ' n y) ≤
   valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ)) (c₂/(16*√n)) i x -
    (C+c₂/16)/√n*i*bad κ' n x:=by
 have hc:0≤(C+c₂/16)/√n:=by have:=Y5;positivity
 have hg:0≤ c₂/(16*√n):=by have:=Y5;positivity
 generalize hgd:c₂/(16*√n)=g at hg
 refine bp7 (v:=valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ)) g) hn hbig hc hx
  (fun hr=>?_) (fun hr=>?_) fun hr=>?_
 ·unfold valA;split <;> first | exact A12 | exact absurd ‹_› hr
 ·have:0≤ g*(min i V1:ℕ):=by positivity
  simp only [valA,hr];linarith
 have ev:valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ)) g i x =
   tk n x.s+g*(min i V1:ℕ):=by simp [valA,hr]
 rw [ev]
 by_cases hi:i < V1
 ·have ht:thr n V1 lam i=hh n:=A09 hi
  have a1:=az7 hS (ℓ:=x.ℓ) (hh n) 0 hx.early hx.std
  have a2:=cn7 hC h1 hx hr
  rw [hgd] at a2
  have hm1:min (i+1) V1=i+1:=by omega
  have hm2:min i V1=i:=by omega
  have hg':0≤ g*((i:ℝ)+1):=by positivity
  rw [ht,hm2]
  refine (F5 (g:=fun z=>g*((i:ℝ)+1)+if spent n x.s (hh n) z then -0
   else if ct2 x.s x.ℓ z then 0 else tk n (run x.s z)) fun z _=>?_).trans ?_
  ·by_cases a:spent n x.s (hh n) z
   ·simpa [valA,next,ht,a,hi] using hg'
   ·by_cases b:ct2 x.s x.ℓ z
    ·simpa [valA,next,ht,a,b,hi] using hg'
    ·simp [valA,next,ht,a,b,hi,B39]
  ·rw [Q7,M6]
   exact (A37 A12 a1).trans (by linarith)
 ·have ht:thr n V1 lam i=-lam*hh n:=A08 hi
  have hm1:min (i+1) V1=V1:=by omega
  have hm2:min i V1=V1:=by omega
  have hg':0≤ g*(V1:ℝ):=by positivity
  rw [ht,hm2]
  refine (F5 fun z _=>?_).trans (bg1 hS hC h2 hx hr (G:=g*(V1:ℝ)))
  by_cases a:spent n x.s (-lam*hh n) z
  ·simp only [valA,next,ht,a,hi,if_true,if_false];linarith
  ·by_cases b:ct2 x.s x.ℓ z
   ·simpa only [valA,next,ht,a,b,hi,if_true,if_false,A70] using hg'
   ·simp only [valA,next,ht,a,b,hi,if_false,hm1];linarith
end Value
def tl (μ m₀ m:ℝ) (x:Pos):ℝ :=
 16/m^3*x.S^4+4/μ*Real.exp (-(μ*m₀/4))*Real.exp (μ*x.Z)
lemma ch8 {Z μ m₀:ℝ} (hμ:0 < μ) (h:m₀/2≤ Z) :
  2*Z≤4/μ*Real.exp (-(μ*m₀/4))*Real.exp (μ*Z):=by
 have h1:μ*Z/2≤ Real.exp (μ*Z/2):=by linarith [A94 (μ*Z/2)]
 have h2:Real.exp (μ*Z/2)≤ Real.exp (-(μ*m₀/4))*Real.exp (μ*Z):=by
  rw [← A41]
  refine A60.2 ?_
  have:=A00 h hμ.le
  linarith
 have h3:=A00 (h1.trans h2) (show 0≤4/μ by positivity)
 have e:4/μ*(μ*Z/2)=2*Z:=by field_simp;ring
 rw [e] at h3;linarith
lemma cl5 {x:Pos} {μ m₀ m:ℝ} (hS:0≤ x.S) (hμ:0 < μ) (hm:0 < m)
  (h0:m₀≤ m) (h:m < x.S+x.Z):x.S+x.Z≤ tl μ m₀ m x:=by
 unfold tl
 rcases A52 x.Z x.S with hz | hz
 ·have h1:m≤2*x.S:=by linarith
  have h2:m^3≤(2*x.S)^3:=by gcongr
  have h3:2*x.S≤16/m^3*x.S^4:=by
   rw [A50,A18 (by positivity)]
   have:=A00 h2 (show 0≤2*x.S by positivity)
   linarith [show 2*x.S*(2*x.S)^3=16*x.S^4 by ring]
  have:0≤4/μ*Real.exp (-(μ*m₀/4))*Real.exp (μ*x.Z):=by positivity
  linarith
 ·have h1:=ch8 (Z:=x.Z) (m₀:=m₀) hμ (by linarith)
  have:0≤16/m^3*x.S^4:=by positivity
  linarith
lemma ap8 {μ m₀ m:ℝ} (hμ:0 < μ) (hm:0 < m) (x:Pos):0≤ tl μ m₀ m x:=by
 unfold tl;positivity
def az9 (K:ℕ) (fl:ℝ) (n:ℕ):Prop:=∀ s:cs8,Std n s →
 ct4 n s≤(5*K+5)*(n:ℝ)^(2/3:ℝ) →
  -(fl*(1+um n s*(n:ℝ)^(-(1/3):ℝ)))≤ tk n s
def bt6 (K:ℕ) (lam eh:ℝ) (n:ℕ):Prop:=∀ s:cs8,Early (5*K+7) n s→ Std n s →
 (n:ℝ)^(0.37:ℝ)≤ bl n s→ -(lam*hh n)-eh≤ tk n s
section Final
variable {K n V1:ℕ} {lam D κ' fl eh:ℝ}
lemma av2 (hn:1≤ n):(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(-(1/3):ℝ)=1:=by
 rw [← A21 (by exact_mod_cast hn)];norm_num
lemma cr0 (hn:1≤ n) (hκ:0 < κ') {μ:ℝ} (hμ:0 < μ) {i:ℕ} {x:Pos}
  (hx:Inv K n V1 D i x) :
  bad κ' n x≤(1+κ')*(n:ℝ)^(-(2/3):ℝ)*ct4 n x.s +
   (1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
    tl μ (κ'*(n:ℝ)^(1/3:ℝ)) (κ'*(n:ℝ)^(1/3:ℝ)) x:=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have hr:0<(n:ℝ)^(1/3:ℝ):=by positivity
 have hri:0<(n:ℝ)^(-(1/3):ℝ):=by positivity
 have e1:=av2 hn
 have e2:(n:ℝ)^(-(2/3):ℝ)*(n:ℝ)^(2/3:ℝ)=1:=by
  rw [← A21 hn0];norm_num
 have hm:=Std.V9 hx.std
 have hu:0<(n:ℝ)^(-(2/3):ℝ):=by positivity
 have hT:=ap8 (m₀:=κ'*(n:ℝ)^(1/3:ℝ)) hμ (B80 hκ hr) x
 have t1:0≤(1+κ')*(n:ℝ)^(-(2/3):ℝ)*ct4 n x.s:=by positivity
 have t2:0≤(1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
    tl μ (κ'*(n:ℝ)^(1/3:ℝ)) (κ'*(n:ℝ)^(1/3:ℝ)) x:=by positivity
 unfold bad
 split_ifs with h
 ·by_cases hy:κ'*(n:ℝ)^(1/3:ℝ) < x.S+x.Z
  ·have h3:=cl5 hx.aa4 hμ (B80 hκ hr) A12 hy
   have h4:1≤1/κ'*(n:ℝ)^(-(1/3):ℝ)*(x.S+x.Z):=by
    have:=A00 hy.le
     (show 0≤1/κ'*(n:ℝ)^(-(1/3):ℝ) by positivity)
    have e:1/κ'*(n:ℝ)^(-(1/3):ℝ)*(κ'*(n:ℝ)^(1/3:ℝ)) =
     (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(-(1/3):ℝ):=by field_simp
    rwa [e,e1] at this
   have h5:=A00 h3
    (show 0≤(1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) by positivity)
   linarith
  ·have h3:=h.resolve_right hy
   have h4:(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ)≤ κ':=by
    have:=A01 (A67.1 hy) hri.le
    rwa [A93,e1,A74] at this
   have h5:1≤(n:ℝ)^(-(2/3):ℝ)*ct4 n x.s:=by
    have:=A00 h3.le hu.le
    linarith
   have h6:=A00 h5 (show 0≤1+κ' by positivity)
   linarith
 ·linarith
lemma bk4 (hF:az9 K fl n) (hfl:0≤ fl) {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x)
  (h1:x.st≠ .sp1) (h2:x.st≠ .sp2) :
  -(fl*(1+(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ)))≤ tk n x.s:=by
 refine A19 (neg_le_neg ?_) (hF x.s hx.std hx.bj0)
 have:=bi1 hx h1 h2
 gcongr
lemma br7 {x:Pos} {μ m₀ b w ri:ℝ} (hS:0≤ x.S) (hμ:0 < μ) (hb:0 < b)
  (h0:m₀≤ b) (hri:0≤ ri) (hbr:1≤ b*ri) (hw0:0≤ w)
  (hw:x.S+x.Z≤ b→1≤ w) :
  1+(x.S+x.Z)*ri≤(1+b*ri)*w+2*ri*tl μ m₀ b x:=by
 have hT:=ap8 (m₀:=m₀) hμ hb x
 have t2:0≤2*ri*tl μ m₀ b x:=by positivity
 rcases C15 (x.S+x.Z) b with h | h
 ·have h1:=A01 h hri
  have h2:=A00 (hw h) (show 0≤1+b*ri by linarith)
  linarith
 ·have h1:=A01 h.le hri
  have h2:=A00 (cl5 hS hμ hb h0 h) hri
  have h3:0≤(1+b*ri)*w:=A13 (by linarith) hw0
  linarith
def er (K n:ℕ) (κ' fl μ μA μT:ℝ) (x:Pos):ℝ :=
 fl*(1+(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ)) *
   Real.exp (μA*(2*(n:ℝ)^(0.37:ℝ))) *
   (if x.st=.run then Real.exp (-μA*x.A) else 0) +
  (fl*(1+(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ))*Real.exp (-(μT*lv K n)) *
   Real.exp (μT*ct4 n x.s) +
  fl*(2*(n:ℝ)^(-(1/3):ℝ)) *
   tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x)
variable {μ μA μT:ℝ} (hn:1≤ n) (hfl:0≤ fl) (hμ:0 < μ) (hμA:0≤ μA) (hμT:0≤ μT)
 (hb:κ'*(n:ℝ)^(1/3:ℝ)≤(n:ℝ)^(0.37:ℝ)) (hF:az9 K fl n)
 (hH:bt6 K lam eh n)
include hn hfl hμ in
lemma av7 (x:Pos):0≤ er K n κ' fl μ μA μT x:=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have:=ap8 (m₀:=κ'*(n:ℝ)^(1/3:ℝ)) hμ
  (show 0<(n:ℝ)^(0.37:ℝ) by positivity) x
 unfold er;split_ifs <;> positivity
lemma bri (hn:1≤ n):1≤(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ):=by
 rw [← A21 (by exact_mod_cast hn)]
 exact A49 (by exact_mod_cast hn) (by norm_num)
include hn hfl hμ hμT hb hF in
lemma bw5 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x) (hr:x.st=.left) :
  -er K n κ' fl μ μA μT x≤ tk n x.s:=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have h1:=bk4 hF hfl hx (by simp [hr]) (by simp [hr])
 have h2:=br7 (w:=Real.exp (-(μT*lv K n))*Real.exp (μT*ct4 n x.s))
  hx.aa4 hμ (show 0<(n:ℝ)^(0.37:ℝ) by positivity) hb
  (show 0≤(n:ℝ)^(-(1/3):ℝ) by positivity) (bri hn) (by positivity) (fun _=>by
   rw [← A41]
   refine B55 ?_
   have:=A00 (hx.lft hr) hμT
   linarith)
 have h3:=A00 h2 hfl
 unfold er
 simp only [hr,reduceCtorEq,if_false,A85,A84]
 linarith
include hn hfl hμ hμA hb hF hH in
lemma cd0 (heh:0≤ eh) (hlam:0≤ lam) {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x)
  (hr:x.st=.run):-(lam*hh n)-eh-er K n κ' fl μ μA μT x≤ tk n x.s:=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have hE:=av7 (K:=K) (κ':=κ') (μA:=μA) (μT:=μT) hn hfl hμ x
 have hh0:0≤ lam*hh n:=A13 hlam (by unfold hh;positivity)
 by_cases hbl:(n:ℝ)^(0.37:ℝ)≤ bl n x.s
 ·linarith [hH x.s hx.early hx.std hbl]
 ·have h1:=bk4 hF hfl hx (by simp [hr]) (by simp [hr])
  have h2:=br7 (w:=Real.exp (μA*(2*(n:ℝ)^(0.37:ℝ)))*Real.exp (-μA*x.A))
   hx.aa4 hμ (show 0<(n:ℝ)^(0.37:ℝ) by positivity) hb
   (show 0≤(n:ℝ)^(-(1/3):ℝ) by positivity) (bri hn) (by positivity) (fun hy=>by
    rw [← A41]
    refine B55 ?_
    have h3:=hx.bal (by simp [hr]) (by simp [hr])
    have:=A00
     (show x.A≤2*(n:ℝ)^(0.37:ℝ) by linarith [B09.1 hbl]) hμA
    linarith)
  have h3:=A00 h2 hfl
  have h4:0≤ fl*(1+(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ)) *
   Real.exp (-(μT*lv K n))*Real.exp (μT*ct4 n x.s):=by positivity
  unfold er
  simp only [hr,if_true]
  linarith
include hn hfl hμ hμA hμT hb hF hH in
lemma co3 (heh:0≤ eh) (hlam:0≤ lam) {e:ℝ} (he:0≤ e) (hκ:0 < κ') {i:ℕ}
  {x:Pos} (hx:Inv K n V1 D i x) :
  hh n*(if x.st=.sp1 then 1 else 0)≤ af4 n lam e x+((lam*hh n+eh+e) +
   (er K n κ' fl μ μA μT x+(fl*(2+κ')*(if x.st=.ad8 then 1 else 0) +
    (fl*(n:ℝ)^(-(4/3):ℝ)*x.S1^4+fl*(n:ℝ)^(-(1/3):ℝ) *
     tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x)))):=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have hE:=av7 (K:=K) (κ':=κ') (μA:=μA) (μT:=μT) hn hfl hμ x
 have hh0:0≤ lam*hh n:=A13 hlam (by unfold hh;positivity)
 have hT:=ap8 (m₀:=κ'*(n:ℝ)^(1/3:ℝ)) hμ
  (show 0<(n:ℝ)^(0.37:ℝ) by positivity) x
 have t1:0≤ fl*(n:ℝ)^(-(4/3):ℝ)*x.S1^4:=by positivity
 have t2:0≤ fl*(n:ℝ)^(-(1/3):ℝ) *
  tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x:=by positivity
 rcases hst:x.st with _ | _ | _ | _ | _ | _ <;>
  simp only [af4,hst,reduceCtorEq,if_true,if_false,A85,A74,A84]
 ·linarith [cd0 (μT:=μT) hn hfl hμ hμA hb hF hH heh hlam hx hst]
 ·linarith
 ·linarith
 ·have h1:=bk4 hF hfl hx (by simp [hst]) (by simp [hst])
  have hri:0≤(n:ℝ)^(-(1/3):ℝ):=by positivity
  have e1:=av2 hn
  have e4:(n:ℝ)^(-(4/3):ℝ)=((n:ℝ)^(-(1/3):ℝ))^4:=by
   rw [← A16,← A25 hn0.le];norm_num
  rw [hx.out hst] at h1
  have a1:x.S1*(n:ℝ)^(-(1/3):ℝ)≤1+(n:ℝ)^(-(4/3):ℝ)*x.S1^4:=by
   rw [e4,← B43,B29]
   have:0≤(n:ℝ)^(-(1/3):ℝ)*x.S1:=A13 hri hx.aa2
   generalize (n:ℝ)^(-(1/3):ℝ)*x.S1=u at *
   nlinarith [A35 (u^2-1/2),A35 (u-1/2)]
  have a2:x.Z*(n:ℝ)^(-(1/3):ℝ)≤ κ'+(n:ℝ)^(-(1/3):ℝ) *
    tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x:=by
   rcases A52 x.Z (κ'*(n:ℝ)^(1/3:ℝ)) with h | h
   ·have h3:=A01 h hri
    rw [A93,e1,A74] at h3
    have:0≤(n:ℝ)^(-(1/3):ℝ) *
     tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x:=by positivity
    linarith
   ·have h3:x.Z≤ tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x:=by
     have h0:0≤ κ'*(n:ℝ)^(1/3:ℝ):=by positivity
     have:=ch8 (Z:=x.Z) (m₀:=κ'*(n:ℝ)^(1/3:ℝ)) hμ (by linarith)
     have:0≤16/((n:ℝ)^(0.37:ℝ))^3*x.S^4:=by positivity
     have:=hx.aa5
     unfold tl;linarith
    have:=A01 h3 hri
    linarith
  have a3:=A00 (A37 a1 a2) hfl
  linarith
 ·linarith
 ·linarith [bw5 (μA:=μA) hn hfl hμ hμT hb hF hx hst]
include hn hfl hμ hμA hμT hb hF hH in
lemma cn1 (heh:0≤ eh) (hlam:0≤ lam) {e g:ℝ} (he:0≤ e) (hg:0≤ g) {i:ℕ}
  (hi:V1≤ i) {x:Pos} (hx:Inv K n V1 D i x) :
  g*V1≤ valA n V1 lam e g i x+((lam*hh n+eh+e) +
   (er K n κ' fl μ μA μT x+(g*V1*(if x.st=.sp1 then 1 else 0) +
    (g*V1*(if x.st=.ad8∨ x.st=.au6 then 1 else 0) +
     g*V1*Real.exp (-(μT*lv K n))*Real.exp (μT*ct4 n x.s))))):=by
 have hE:=av7 (K:=K) (κ':=κ') (μA:=μA) (μT:=μT) hn hfl hμ x
 have hh0:0≤ lam*hh n:=A13 hlam (by unfold hh;positivity)
 have hgV:0≤ g*V1:=by positivity
 have t1:0≤ g*V1*Real.exp (-(μT*lv K n))*Real.exp (μT*ct4 n x.s):=by positivity
 rcases hst:x.st with _ | _ | _ | _ | _ | _ <;>
  simp only [valA,hst,reduceCtorEq,if_true,if_false,A85,A74,A84,or_true,
   or_false]
 ·rw [min_eq_right hi]
  linarith [cd0 (μT:=μT) hn hfl hμ hμA hb hF hH heh hlam hx hst]
 ·linarith
 ·linarith
 ·linarith
 ·linarith
 ·have h1:1≤ Real.exp (-(μT*lv K n))*Real.exp (μT*ct4 n x.s):=by
   rw [← A41]
   refine B55 ?_
   have:=A00 (hx.lft hst) hμT
   linarith
  have:=A00 h1 hgV
  linarith [bw5 (μA:=μA) hn hfl hμ hμT hb hF hx hst]
end Final
section Means
variable {K n V1 V2:ℕ} {lam D κ' fl eh C μ μA μT:ℝ}
lemma cb9 {y:ℝ} (hy:0≤ y) (V:ℕ) (h:V*y≤1):(1+y)^V-1≤2*(V*y):=by
 have h0:0≤ V*y:=by positivity
 have h1:(1+y)^V≤ Real.exp (V*y):=by
  rw [B30]
  exact A73 (by linarith) (by linarith [A94 y]) V
 have h2:=B68 (x:=V*y) (by rwa [A34 h0])
 rw [A34 h0] at h2
 linarith [A30 (Real.exp (V*y)-1)]
lemma at3 (a b:ℝ) :
  ∏ k∈ Finset.range (V1+V2),(if 0+k < V1 then a else b)=a^V1*b^V2:=by
 rw [Finset.prod_range_add]
 congr 1
 ·rw [Finset.prod_congr rfl (g:=fun _=>a) fun k hk=>?_,B75,
   A64]
  rw [A09];simpa using hk
 ·rw [Finset.prod_congr rfl (g:=fun _=>b) fun k hk=>?_,B75,
   A64]
  rw [A08];omega
lemma ch5 (a:ℝ) :
  ∑ k∈ Finset.range (V1+V2),(if 0+k < V1 then a else 0)=V1*a:=by
 rw [Finset.sum_range_add]
 have h1:∑ k∈ Finset.range V1,(if 0+k < V1 then a else 0)=V1*a:=by
  rw [A42 rfl (g:=fun _=>a) fun k hk=>?_]
  ·simp
  ·rw [A09];simpa using hk
 have h2:∑ k∈ Finset.range V2,(if 0+(V1+k) < V1 then a else 0)=0 :=
  B04 fun k _=>by rw [A08];omega
 rw [h1,h2,A70]
lemma bx2 {f:Pos→ ℝ} {V:ℕ} {x₀:Pos} (hn:1≤ n) (hC:0 < C)
  (hI:Closed K n V1 lam (Inv K n V1 D)) (h₀:Inv K n V1 D 0 x₀)
  (hf:∀ i x,Inv K n V1 D i x→0≤ f x) (hV:V*(5*C*(n:ℝ)^(-(1/3):ℝ))≤1)
  (h:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>(f y+(n:ℝ)^(1/3:ℝ))^4) ≤
   (1+5*C*(n:ℝ)^(-(1/3):ℝ))^V*((n:ℝ)^(1/3:ℝ))^4) :
  chain K n V1 lam (V1+V2) 0 x₀ (fun y=>f y^4)≤10*C*V*n:=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have hr:0<(n:ℝ)^(1/3:ℝ):=by positivity
 have h1:=chain_mono hI (f:=fun y=>f y^4+((n:ℝ)^(1/3:ℝ))^4)
  (g:=fun y=>(f y+(n:ℝ)^(1/3:ℝ))^4) (V1+V2) 0 x₀ h₀ fun y hy=>by
   have h0:=hf _ y hy
   have:(f y+(n:ℝ)^(1/3:ℝ))^4=f y^4+((n:ℝ)^(1/3:ℝ))^4 +
    (4*f y^3*(n:ℝ)^(1/3:ℝ)+6*f y^2*((n:ℝ)^(1/3:ℝ))^2 +
     4*f y*((n:ℝ)^(1/3:ℝ))^3):=by ring
   have h2:0≤4*f y^3*(n:ℝ)^(1/3:ℝ)+6*f y^2 *
    ((n:ℝ)^(1/3:ℝ))^2+4*f y*((n:ℝ)^(1/3:ℝ))^3:=by positivity
   linarith
 rw [L6,ae3] at h1
 have h2:=A01
  (cb9 (y:=5*C*(n:ℝ)^(-(1/3):ℝ)) (by positivity) V hV)
  (show 0≤((n:ℝ)^(1/3:ℝ))^4 by positivity)
 have e:(n:ℝ)^(-(1/3):ℝ)*((n:ℝ)^(1/3:ℝ))^4=n:=by
  rw [← A16,← A25 hn0.le,← A21 hn0];norm_num
 have e2:2*(V*(5*C*(n:ℝ)^(-(1/3):ℝ)))*((n:ℝ)^(1/3:ℝ))^4 =
   10*C*V*n:=by
  calc _=10*C*V*((n:ℝ)^(-(1/3):ℝ)*((n:ℝ)^(1/3:ℝ))^4):=by ring
   _=_:=by rw [e]
 rw [e2] at h2
 linarith
lemma bx1 {x₀:Pos} {j:ℕ} {m₀ m s z:ℝ} (hm:0 < m)
  (hS:chain K n V1 lam j 0 x₀ (fun y=>y.S^4)≤ s)
  (hZ:4/μ*Real.exp (-(μ*m₀/4)) *
   chain K n V1 lam j 0 x₀ (fun y=>Real.exp (μ*y.Z))≤ z) :
  chain K n V1 lam j 0 x₀ (fun y=>tl μ m₀ m y)≤16/m^3*s+z:=by
 unfold tl
 rw [L6,L9,L9]
 exact A37 (A00 hS (by positivity)) hZ
lemma cb2 {x₀:Pos} {a l s s1 z t o1 o c e g tk₀:ℝ} (hn:1≤ n) (hfl:0≤ fl)
  (hμ:0 < μ) (hμA:0≤ μA) (hμT:0≤ μT) (hlam:0≤ lam) (heh:0≤ eh) (he:0≤ e)
  (hg:0≤ g) (hc:0≤ c) (hκ:0 < κ')
  (hb:κ'*(n:ℝ)^(1/3:ℝ)≤(n:ℝ)^(0.37:ℝ)) (hF:az9 K fl n)
  (hH:bt6 K lam eh n)
  (hI:Closed K n V1 lam (Inv K n V1 D)) (h₀:Inv K n V1 D 0 x₀)
  (hB:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>af4 n lam e y -
   c*(0+(V1+V2):ℕ)*bad κ' n y)≤ tk₀)
  (hA:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>valA n V1 lam e g (0+(V1+V2)) y -
   c*(0+(V1+V2):ℕ)*bad κ' n y)≤ tk₀)
  (ma:Real.exp (μA*(2*(n:ℝ)^(0.37:ℝ)))*chain K n V1 lam (V1+V2) 0 x₀
   (fun y=>if y.st=.run then Real.exp (-μA*y.A) else 0)≤ a)
  (ml:Real.exp (-(μT*lv K n))*chain K n V1 lam (V1+V2) 0 x₀
   (fun y=>Real.exp (μT*ct4 n y.s))≤ l)
  (ms:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>y.S^4)≤ s)
  (ms1:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>y.S1^4)≤ s1)
  (mz:4/μ*Real.exp (-(μ*(κ'*(n:ℝ)^(1/3:ℝ))/4)) *
   chain K n V1 lam (V1+V2) 0 x₀ (fun y=>Real.exp (μ*y.Z))≤ z)
  (mt:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>ct4 n y.s)≤ t)
  (mo1:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>if y.st=.ad8 then 1 else 0)≤ o1)
  (mo:chain K n V1 lam (V1+V2) 0 x₀
   (fun y=>if y.st=.ad8∨ y.st=.au6 then 1 else 0)≤ o) :
  let BD:=(1+κ')*(n:ℝ)^(-(2/3):ℝ)*t+(1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
   (16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s+z)
  let q:=fl*(1+(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ))
  let tb:=16/((n:ℝ)^(0.37:ℝ))^3*s+z
  let Err:=c*(V1+V2:ℕ)*BD+((lam*hh n+eh+e) +
   (q*a+(q*l+fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb)))
  ∃ p1:ℝ,hh n*p1≤ tk₀+Err+(fl*(2+κ')*o1 +
    (fl*(n:ℝ)^(-(4/3):ℝ)*s1+fl*(n:ℝ)^(-(1/3):ℝ)*tb)) ∧
   g*V1≤ tk₀+Err+(g*V1*p1+(g*V1*o+g*V1*l)):=by
 intro BD q tb Err
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have hr:0<(n:ℝ)^(1/3:ℝ):=by positivity
 have hb0:0<(n:ℝ)^(0.37:ℝ):=by positivity
 have hq:0≤ q:=by positivity
 have hgV:0≤ g*V1:=by positivity
 have mtb:=bx1 hb0 ms mz
 have mtk:=bx1 (B80 hκ hr) ms mz
 have mbad:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>bad κ' n y)≤ BD:=by
  refine (chain_mono hI _ 0 x₀ h₀ fun y hy=>cr0 hn hκ hμ hy).trans ?_
  rw [L6,L9,L9]
  exact A37 (A00 mt (by positivity))
   (A00 mtk (by positivity))
 have mer:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>er K n κ' fl μ μA μT y) ≤
   q*a+(q*l+fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb):=by
  unfold er
  rw [L6,L6,L9,L9,L9]
  have h1:=A00 ma hq
  have h2:=A00 ml hq
  have h3:=A00 mtb
   (show 0≤ fl*(2*(n:ℝ)^(-(1/3):ℝ)) by positivity)
  rw [← A93] at h1 h2
  exact A37 h1 (A37 h2 h3)
 have hcV:0≤ c*(V1+V2:ℕ):=by positivity
 have mcb:=A00 mbad hcV
 simp only [B61,Nat.zero_add] at hA hB
 have eneg:∀ y,-(c*(V1+V2:ℕ)*bad κ' n y)=-(c*(V1+V2:ℕ))*bad κ' n y :=
  fun y=>by ring
 simp only [eneg] at hA hB
 rw [L6,L9] at hA hB
 have mer':chain K n V1 lam (V1+V2) 0 x₀ (er K n κ' fl μ μA μT) ≤
   q*a+(q*l+fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb):=mer
 have mcb':c*(V1+V2:ℕ)*chain K n V1 lam (V1+V2) 0 x₀ (bad κ' n) ≤
   c*(V1+V2:ℕ)*BD:=mcb
 have mtb':chain K n V1 lam (V1+V2) 0 x₀
   (tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)))≤ tb:=mtb
 refine ⟨chain K n V1 lam (V1+V2) 0 x₀ (fun y=>if y.st=.sp1 then 1 else 0),?_,?_⟩
 ·have h1:=chain_mono hI (V1+V2) 0 x₀ h₀ fun y hy =>
   co3 (μ:=μ) (μA:=μA) (μT:=μT) hn hfl hμ hμA hμT hb hF hH heh hlam he hκ hy
  rw [L9,L6,L6,ae3,L6,L6,L9,L6,
   L9,L9] at h1
  have h2:=A00 mo1 (show 0≤ fl*(2+κ') by positivity)
  have h3:=A00 ms1 (show 0≤ fl*(n:ℝ)^(-(4/3):ℝ) by positivity)
  have h4:=A00 mtb' (show 0≤ fl*(n:ℝ)^(-(1/3):ℝ) by positivity)
  simp only [Err]
  linarith
 ·have h1:=chain_mono hI (V1+V2) 0 x₀ h₀ fun y hy =>
   cn1 (μ:=μ) (μA:=μA) (μT:=μT) hn hfl hμ hμA hμT hb hF hH heh hlam he hg
    (show V1≤0+(V1+V2) by omega) hy
  rw [ae3,L6,L6,ae3,L6,L6,L9,L6,
   L9,L9] at h1
  have h2:=A00 mo hgV
  have h3:=A00 ml hgV
  rw [← A93] at h3
  simp only [Nat.zero_add] at h1
  simp only [Err]
  linarith
end Means
section Opening
variable {K n V1 V2:ℕ} {lam D C:ℝ}
def x₀ (n:ℕ):Pos:=⟨ct5 n,true,0,0,0,0,.run⟩
lemma cn9 (hn:3≤ n):mid n∈ Finset.Icc 1 n:=A38.2 (by unfold mid;omega)
lemma aw0 (hn:3≤ n):(ct5 n).cs7.card=n-1:=by
 simp only [ct5];rw [A24 (cn9 hn),A86];omega
lemma am4 (hn:3≤ n):ct4 n (ct5 n)=1:=by
 unfold ct4;rw [aw0 hn,A43 (by omega)];simp
lemma bj3:qn n (ct5 n)=n-mid n:=by
 unfold qn
 have:(ct5 n).cs7.filter (mid n < ·)=Finset.Ioc (mid n) n:=by
  ext i;simp only [ct5,A11,A87,A38,C01]
  unfold mid;omega
 rw [this,Nat.card_Ioc]
lemma P7 (hn:3≤ n) (hD:0 < D):Inv K n V1 D 0 (x₀ n):=by
 have hstd:Std n (ct5 n):=⟨B54 _ _,B51 _ _⟩
 have hld:ld true (ct5 n)=mid n:=by simp [ld,sg,cs8.lead,ct5]
 have hmn:(mid n:ℝ)≤ n:=by exact_mod_cast (by unfold mid;omega:mid n≤ n)
 have h1:(1:ℝ)≤(n:ℝ)^(2/3:ℝ) :=
  A49 (by exact_mod_cast (by omega:1≤ n)) (by norm_num)
 refine ⟨hstd,?_,A12,A12,A12,A12,fun _=>⟨hstd,?_,?_,?_⟩,fun _ _=>?_,
  fun _=>rfl,fun _ _=>rfl,fun h=>by simp [x₀] at h⟩
 ·show ct4 n (ct5 n)≤ _
  rw [am4 hn]
  have:(0:ℝ)≤ K:=A04 K
  nlinarith
 ·show 0≤ ld true (ct5 n)
  rw [hld];positivity
 ·show ld true (ct5 n)≤ _
  rw [hld];exact hmn
 ·show ld true (ct5 n)≤ _
  rw [hld];have:0≤ D*(n:ℝ)^(2/3:ℝ):=by positivity
  linarith
 ·show 1/2-(0:ℝ)-0+0≤ bl n (ct5 n)
  unfold bl
  rw [bj3,aw0 hn,A43 (by omega),
   A43 (by unfold mid;omega)]
  have:(n:ℝ)+2≤2*mid n:=by exact_mod_cast (by unfold mid;omega:n+2≤2*mid n)
  push_cast;linarith
variable (hn:3≤ n) (hD:0 < D) (hI:Closed K n V1 lam (Inv K n V1 D)) (hC:0 < C)
include hn hD hI hC in
lemma cp7 (hM:ab6 K C n)
  (hV:(V1+V2:ℕ)*(5*C*(n:ℝ)^(-(1/3):ℝ))≤1) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>y.S^4)≤10*C*(V1+V2:ℕ)*n:=by
 have h:=ac7 hI (g:=fun y=>(y.S+(n:ℝ)^(1/3:ℝ))^4)
  (q:=fun _=>1+5*C*(n:ℝ)^(-(1/3):ℝ)) (fun _=>by positivity)
  (fun i x hx=>cp6 (by omega) hC hM i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [B75,A64] at h
 refine bx2 (by omega) hC hI (P7 hn hD) (fun i x hx=>hx.aa4) hV ?_
 simpa [x₀] using h
include hn hD hI hC in
lemma cp0 (hM:ab6 K C n)
  (hV:(V1:ℝ)*(5*C*(n:ℝ)^(-(1/3):ℝ))≤1) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>y.S1^4)≤10*C*V1*n:=by
 have h:=ac7 hI (g:=fun y=>(y.S1+(n:ℝ)^(1/3:ℝ))^4)
  (q:=fun i=>if i < V1 then 1+5*C*(n:ℝ)^(-(1/3):ℝ) else 1)
  (fun _=>by split_ifs <;> positivity)
  (fun i x hx=>cn2 (by omega) hC hM i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [at3,one_pow,A74] at h
 refine bx2 (by omega) hC hI (P7 hn hD) (fun i x hx=>hx.aa2) hV ?_
 simpa [x₀] using h
include hn hD hI hC in
lemma cc7 (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n) (hM:ab6 K C n) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>ct4 n y.s) ≤
   1+(V1+V2:ℕ)*(C*(n:ℝ)^(1/3:ℝ)):=by
 have h:=ao9 hI (g:=fun y=>ct4 n y.s) (c:=fun _=>C*(n:ℝ)^(1/3:ℝ))
  (fun i x hx=>cc1 (by omega) hbig hC hM i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [B00,A64,B32] at h
 rwa [show ct4 n (x₀ n).s=1 from am4 hn] at h
include hn hD hI hC in
lemma cf7 (hM:ab6 K C n) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>if y.st=.ad8 then 1 else 0) ≤
   V1*(C*(n:ℝ)^(-(1/3):ℝ)):=by
 have h:=ao9 hI (g:=fun y=>if y.st=.ad8 then 1 else 0)
  (c:=fun i=>if i < V1 then C*(n:ℝ)^(-(1/3):ℝ) else 0)
  (fun i x hx=>cg6 hC hM i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [ch5] at h
 simpa [x₀] using h
include hn hD hI hC in
lemma cj6 (hM:ab6 K C n) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>if y.st=.ad8∨ y.st=.au6 then 1 else 0) ≤
   (V1+V2:ℕ)*(C*(n:ℝ)^(-(1/3):ℝ)):=by
 have h:=ao9 hI (g:=fun y=>if y.st=.ad8∨ y.st=.au6 then 1 else 0)
  (c:=fun _=>C*(n:ℝ)^(-(1/3):ℝ))
  (fun i x hx=>cj9 hC hM i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [B00,A64,B32] at h
 simpa [x₀] using h
lemma bf7 {y:ℝ} (hy:0≤ y) (V:ℕ):(1+y)^V≤ Real.exp (V*y):=by
 rw [B30]
 exact A73 (by linarith) (by linarith [A94 y]) V
include hn hD hI hC in
lemma ck6 (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n) (hM:ab6 K C n) (μ:ℝ) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>Real.exp (μ*ct4 n y.s)) ≤
   Real.exp ((V1+V2:ℕ)*(C*(n:ℝ)^(-(1/3):ℝ) *
    Real.exp (μ*((K+1)*(n:ℝ)^(2/3:ℝ)))))*Real.exp μ:=by
 have h:=ac7 hI (g:=fun y=>Real.exp (μ*ct4 n y.s))
  (q:=fun _=>1+C*(n:ℝ)^(-(1/3):ℝ) *
   Real.exp (μ*((K+1)*(n:ℝ)^(2/3:ℝ)))) (fun _=>by positivity)
  (fun i x hx=>cl1 (by omega) hbig hC hM μ i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [B75,A64,show ct4 n (x₀ n).s=1 from am4 hn,
  A74] at h
 exact h.trans (A01 (bf7 (by positivity) _) (A26 _).le)
include hn hD hI hC in
lemma bi2 {μ γ μ':ℝ} (hμ:0≤ μ) (hZ:ZAt K C μ n) (hN:NAt K lam γ μ' n) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>Real.exp (μ*y.Z)) ≤
   Real.exp (V1*(C*μ*(n:ℝ)^(1/12:ℝ))):=by
 have h:=ac7 hI (g:=fun y=>Real.exp (μ*y.Z))
  (q:=fun i=>if i < V1 then 1+C*μ*(n:ℝ)^(1/12:ℝ) else 1)
  (fun _=>by split_ifs <;> positivity)
  (fun i x hx=>cp4 hC hμ hZ hN i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [at3,one_pow,A74] at h
 refine (h.trans_eq ?_).trans (bf7 (by positivity) _)
 simp [x₀]
include hn hD hI in
lemma cq7 {μ γ:ℝ} (hμ:0≤ μ) (hN:NAt K lam γ μ n) :
  chain K n V1 lam (V1+V2) 0 (x₀ n)
   (fun y=>if y.st=.run then Real.exp (-μ*y.A) else 0) ≤
   Real.exp (V2*-(γ*μ*(n:ℝ)^(1/12:ℝ))):=by
 have h:=ac7 hI (g:=fun y=>if y.st=.run then Real.exp (-μ*y.A) else 0)
  (q:=fun i=>if i < V1 then 1 else Real.exp (-(γ*μ*(n:ℝ)^(1/12:ℝ))))
  (fun _=>by split_ifs <;> positivity)
  (fun i x hx=>cq6 hμ hN i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [at3,one_pow,A82,← B30] at h
 simpa [x₀] using h
end Opening
open Filter in
lemma Q5 {p q:ℝ} (h:p < q) (C:ℝ) {ε:ℝ} (hε:0 < ε) :
  ∀ᶠ n:ℕ in atTop,C*(n:ℝ)^p≤ ε*(n:ℝ)^q:=by
 have h1:Tendsto (fun n:ℕ=>C*(n:ℝ)^(-(q-p))) atTop (nhds (C*0)) :=
  ((tendsto_rpow_neg_atTop (by linarith:0 < q-p)).comp
   A55).const_mul C
 rw [A85] at h1
 filter_upwards [h1.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n hn h0
 have hn0:(0:ℝ) < n:=by exact_mod_cast h0
 have e:(n:ℝ)^p=(n:ℝ)^(-(q-p))*(n:ℝ)^q:=by
  rw [← A21 hn0];ring_nf
 rw [e,← A93]
 exact A01 hn.le (by positivity)
open Filter in
lemma cd6 (C p:ℝ) {c s ε:ℝ} (hc:0 < c) (hs:0 < s) (hε:0 < ε) :
  ∀ᶠ n:ℕ in atTop,C*(n:ℝ)^p*Real.exp (-(c*(n:ℝ)^s))≤ ε:=by
 have h1:=((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p/s) c hc).comp
  ((B02 hs).comp A55)).const_mul C
 rw [A85] at h1
 filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn
 simp only [Function.comp] at hn
 rw [← A25 (A04 n),mul_div_cancel₀ _ hs.ne',← A93,neg_mul] at hn
 exact hn.le
lemma rp {x:ℝ} (hx:0 < x) {a b c:ℝ} (h:a+b=c):x^a*x^b=x^c:=by
 rw [← A21 hx,h]
open Filter in
lemma ce1 {Cf cs C Cb κ' Cl Ch Ce ε:ℝ} (hCf:0≤ Cf) (hcs:0≤ cs) (hC:0≤ C)
    (hCb:0≤ Cb) (hκ:0 < κ') (hε:0 < ε) :
    ∀ᶠ n:ℕ in atTop,∀ V:ℝ,0≤ V→ V≤ cs*(n:ℝ)^(43/150:ℝ) →
      let s:=10*C*V*n
      let tb:=16/((n:ℝ)^(0.37:ℝ))^3*s+1
      let fl:=Cf*(n:ℝ)^(-(1/6):ℝ)
      let q:=fl*(1+(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ))
      Cb/√n*V*((1+κ')*(n:ℝ)^(-(2/3):ℝ)*(1+V*(C*(n:ℝ)^(1/3:ℝ))) +
        (1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
          (16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s+1)) +
        (Ch*(n:ℝ)^(-0.253:ℝ)+Ce*(n:ℝ)^(-(5/12):ℝ) +
        (q*(n:ℝ)^(-1:ℝ)+(q*(Cl*(n:ℝ)^(-(14/75):ℝ)) +
          fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb)))≤ ε*hh n ∧
      fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb≤ ε*hh n:=by
  set A:=Cb*cs*((1+κ')*(1+cs*C)+(1/κ'+1)*(160*C*cs/κ'^3+1)) with hA
  have hε8:0 < ε/8:=by positivity
  filter_upwards [eventually_ge_atTop 1,
    Q5 (p:=-(13/50)) (q:=-(1/4)) (by norm_num) A hε8,
    Q5 (p:=-0.253) (q:=-(1/4)) (by norm_num) Ch hε8,
    Q5 (p:=-(5/12)) (q:=-(1/4)) (by norm_num) Ce hε8,
    Q5 (p:=-(113/100)) (q:=-(1/4)) (by norm_num) (2*Cf) hε8,
    Q5 (p:=-(19/60)) (q:=-(1/4)) (by norm_num) (2*Cf * |Cl|) hε8,
    Q5 (p:=-(97/300)) (q:=-(1/4)) (by norm_num) (320*Cf*C*cs) hε8,
    Q5 (p:=-(1/2)) (q:=-(1/4)) (by norm_num) (2*Cf) hε8] with
    n hn w1 w2 w3 w4 w5 w6 w7
  intro V hV0 hV s tb fl q
  have hn1:(1:ℝ)≤ n:=by exact_mod_cast hn
  have hx:(0:ℝ) < n:=by linarith
  change _≤ ε/8*hh n at w1 w2 w3 w4 w5 w6 w7
  have r3:((n:ℝ)^(1/3:ℝ))^3=n:=by
    rw [← A16,← A25 hx.le];norm_num
  have b3:((n:ℝ)^(0.37:ℝ))^3=(n:ℝ)^(111/100:ℝ):=by
    rw [← A16,← A25 hx.le];norm_num
  have sq:(√(n:ℝ))⁻¹=(n:ℝ)^(-(1/2):ℝ):=by
    rw [A63,A51 hx.le]
  have hfl:0≤ fl:=by positivity
  have c1:(n:ℝ)^(-(2/3):ℝ)*(1+V*(C*(n:ℝ)^(1/3:ℝ))) ≤
      (1+cs*C)*(n:ℝ)^(-(7/150):ℝ):=by
    have h1:(n:ℝ)^(-(2/3):ℝ)≤(n:ℝ)^(-(7/150):ℝ) :=
      A32 hn1 (by norm_num)
    have h2:(n:ℝ)^(-(2/3):ℝ)*(V*(C*(n:ℝ)^(1/3:ℝ))) ≤
        (n:ℝ)^(-(2/3):ℝ)*(cs*(n:ℝ)^(43/150:ℝ)*(C*(n:ℝ)^(1/3:ℝ))):=by
      gcongr
    have e:(n:ℝ)^(-(2/3):ℝ)*(cs*(n:ℝ)^(43/150:ℝ) *
        (C*(n:ℝ)^(1/3:ℝ)))=cs*C*(n:ℝ)^(-(7/150):ℝ):=by
      rw [← rp hx (show (-(2/3)+43/150:ℝ)+1/3=-(7/150) by norm_num),
        ← rp hx (show (-(2/3):ℝ)+43/150=-(2/3)+43/150 by norm_num)]
      ring
    rw [e] at h2;linarith
  have c2:(n:ℝ)^(-(1/3):ℝ)*(16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s+1) ≤
      (160*C*cs/κ'^3+1)*(n:ℝ)^(-(7/150):ℝ):=by
    have h1:(n:ℝ)^(-(1/3):ℝ)≤(n:ℝ)^(-(7/150):ℝ) :=
      A32 hn1 (by norm_num)
    have e1:16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s=160*C/κ'^3*V:=by
      rw [B43,r3];simp only [s];field_simp;ring
    have h2:(n:ℝ)^(-(1/3):ℝ)*(160*C/κ'^3*V) ≤
        (n:ℝ)^(-(1/3):ℝ)*(160*C/κ'^3*(cs*(n:ℝ)^(43/150:ℝ))):=by
      gcongr
    have e:(n:ℝ)^(-(1/3):ℝ)*(160*C/κ'^3*(cs*(n:ℝ)^(43/150:ℝ))) =
        160*C*cs/κ'^3*(n:ℝ)^(-(7/150):ℝ):=by
      rw [← rp hx (show (-(1/3):ℝ)+43/150=-(7/150) by norm_num)];ring
    rw [e] at h2;rw [e1];linarith
  have c3:Cb/√n*V≤ Cb*cs*(n:ℝ)^(-(16/75):ℝ):=by
    rw [A83,sq]
    calc Cb*(n:ℝ)^(-(1/2):ℝ)*V
        ≤ Cb*(n:ℝ)^(-(1/2):ℝ)*(cs*(n:ℝ)^(43/150:ℝ)):=by gcongr
      _ = _:=by
        rw [← rp hx (show (-(1/2):ℝ)+43/150=-(16/75) by norm_num)];ring
  have T1:Cb/√n*V*((1+κ')*(n:ℝ)^(-(2/3):ℝ) *
      (1+V*(C*(n:ℝ)^(1/3:ℝ)))+(1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
      (16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s+1))≤ A*(n:ℝ)^(-(13/50):ℝ):=by
    have h1:=A00 c1 (show 0≤1+κ' by positivity)
    have h2:=A00 c2 (show 0≤1/κ'+1 by positivity)
    have h3:(1+κ')*(n:ℝ)^(-(2/3):ℝ) *
      (1+V*(C*(n:ℝ)^(1/3:ℝ)))+(1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
      (16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s+1) ≤
      ((1+κ')*(1+cs*C)+(1/κ'+1)*(160*C*cs/κ'^3+1)) *
        (n:ℝ)^(-(7/150):ℝ):=by linarith
    refine (A76 c3 h3 (by positivity) (by positivity)).trans_eq ?_
    rw [← rp hx (show (-(16/75):ℝ)+-(7/150)=-(13/50) by norm_num),hA];ring
  have hq:q≤2*Cf*(n:ℝ)^(-(13/100):ℝ):=by
    have h1:=bri hn
    have h2:q≤ fl*(2*((n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ))) :=
      A00 (by linarith) hfl
    refine h2.trans_eq ?_
    rw [← rp hx (show (-(1/6):ℝ)+(0.37+-(1/3))=-(13/100) by norm_num),
      ← rp hx (show (0.37:ℝ)+-(1/3)=0.37+-(1/3) from rfl)]
    ring
  have T4:q*(n:ℝ)^(-1:ℝ)≤2*Cf*(n:ℝ)^(-(113/100):ℝ):=by
    rw [← rp hx (show (-(13/100):ℝ)+-1=-(113/100) by norm_num),← A93]
    exact A01 hq (by positivity)
  have T5 : q*(Cl*(n:ℝ)^(-(14/75):ℝ))≤2*Cf * |Cl| * (n:ℝ)^(-(19/60):ℝ):=by
    have hq0:0≤ q:=by positivity
    calc q*(Cl*(n:ℝ)^(-(14/75):ℝ))≤ q*(|Cl| * (n:ℝ)^(-(14/75):ℝ)):=by
          gcongr;exact A30 _
      _ ≤ 2*Cf*(n:ℝ)^(-(13/100):ℝ)*(|Cl| * (n:ℝ)^(-(14/75):ℝ)) :=
          A01 hq (by positivity)
      _ = _:=by
          rw [← rp hx (show (-(13/100):ℝ)+-(14/75)=-(19/60) by norm_num)];ring
  have T6 : fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb ≤
      320*Cf*C*cs*(n:ℝ)^(-(97/300):ℝ)+2*Cf*(n:ℝ)^(-(1/2):ℝ):=by
    have e0:fl*(2*(n:ℝ)^(-(1/3):ℝ))=2*Cf*(n:ℝ)^(-(1/2):ℝ):=by
      rw [← rp hx (show (-(1/6):ℝ)+-(1/3)=-(1/2) by norm_num)];simp only [fl];ring
    have h1 : 16/((n:ℝ)^(0.37:ℝ))^3*s≤160*C*cs*(n:ℝ)^(53/300:ℝ):=by
      rw [b3,A83,← A51 hx.le]
      calc 16*(n:ℝ)^(-(111/100):ℝ)*(10*C*V*n)
          ≤ 16*(n:ℝ)^(-(111/100):ℝ) *
            (10*C*(cs*(n:ℝ)^(43/150:ℝ))*n):=by gcongr
        _ = 160*C*cs*((n:ℝ)^(-(111/100):ℝ)*(n:ℝ)^(43/150:ℝ) *
            (n:ℝ)^(1:ℝ)):=by rw [B13];ring
        _ = _:=by
          rw [← A21 hx,← A21 hx];norm_num
    rw [e0]
    have h2:=A00 (A37 h1 (le_refl (1:ℝ)))
      (show 0≤2*Cf*(n:ℝ)^(-(1/2):ℝ) by positivity)
    refine h2.trans_eq ?_
    rw [← rp hx (show (-(1/2):ℝ)+53/300=-(97/300) by norm_num)];ring
  have hX:0≤ ε*hh n:=A13 hε.le (by unfold hh;positivity)
  constructor <;> linarith
end TwoBasket.Phase
namespace TwoBasket
set_option maxHeartbeats 2000000 in
open Phase Filter Classical in
lemma token_of (hnet:bj5):bk0:=by
 obtain ⟨K,hK,hnet⟩:=hnet
 replace hnet:=hnet K A12
 have hK0:(0:ℝ)≤ K:=A04 K
 have hκ0:(0:ℝ)<5*K+7:=by linarith
 obtain ⟨D₀,N1,hst⟩:=start middle (5*K+7) hκ0
 have hD:0 < max D₀ 1:=lt_max_of_lt_right B50
 obtain ⟨κ',hκ',⟨C1,hC1,N2,hn1⟩,hnet2⟩:=hnet (5*K+7) (max D₀ 1) (by linarith) hD
 obtain ⟨Cm,hCm,N3,hmom⟩:=br2 K (5*K+7) hK hκ0
 obtain ⟨Cz,hCz,N4,hz⟩:=cq5 K (5*K+7) hK hκ0
 obtain ⟨Cf0,N5,hfl⟩:=bs0
 obtain ⟨Cf,hCf,hCf0⟩:∃ Cf:ℝ,0 < Cf∧ Cf0≤ Cf :=
  ⟨max Cf0 1,lt_max_of_lt_right B50,A07 _ _⟩
 have hden:0<8*(Cf*((2+κ')*Cm+10*Cm)):=by positivity
 obtain ⟨k,hk0,hk1,hk2⟩:∃ k:ℝ,0 < k∧ k≤ κ'/(8*Cz) ∧
   k≤1/(8*(Cf*((2+κ')*Cm+10*Cm))) :=
  ⟨min (κ'/(8*Cz)) (1/(8*(Cf*((2+κ')*Cm+10*Cm)))),
   lt_min (by positivity) (by positivity),A80 _ _,A69 _ _⟩
 have hc2:=Y5
 obtain ⟨lam,hl0,hl1,hl2⟩:∃ lam:ℝ,0 < lam∧ lam≤1/40∧ lam≤ c₂*k/400 :=
  ⟨min (1/40) (c₂*k/400),lt_min (by norm_num) (by positivity),A80 _ _,
   A69 _ _⟩
 have hl1':lam≤1:=by linarith
 obtain ⟨C2,hC2,N6,hn2⟩:=hnet2 lam hl0 hl1'
 obtain ⟨γ,hγ,N7,hN⟩:=cr1 K (5*K+7) lam hK hκ0 hl0 hl1'
 obtain ⟨Ch0,N8,hhigh⟩:=high (5*K+7) lam hκ0 hl0 hl1'
 obtain ⟨Ch,hCh,hCh0⟩:∃ Ch:ℝ,0≤ Ch∧ Ch0≤ Ch:=⟨max Ch0 0,A03 _ _,A07 _ _⟩
 obtain ⟨N9,hstep⟩:=cr8 K hK (5*K+7) hκ0
 obtain ⟨C,hC,hC1',hC2'⟩:∃ C:ℝ,0 < C∧ C1≤ C∧ C2≤ C :=
  ⟨max C1 C2,lt_max_of_lt_left hC1,A07 _ _,A03 _ _⟩
 obtain ⟨cs,hcs⟩:∃ cs:ℝ,cs=k+4/γ+1:=⟨_,rfl⟩
 have hcs0:0 < cs:=by rw [hcs];positivity
 obtain ⟨Cl,hCl⟩:∃ Cl:ℝ,Cl=Real.exp (Cm*cs)*Real.exp 1:=⟨_,rfl⟩
 refine ⟨min (1/4) (c₂*k/200),lt_min (by norm_num) (by positivity),?_⟩
 rw [← eventually_atTop (p:=fun n:ℕ=>min (1/4) (c₂*k/200) *
  (n:ℝ)^(-(1/4):ℝ)≤ token (ct5 n) (n-mid n))]
 filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop N1,eventually_ge_atTop N2,
  eventually_ge_atTop N3,eventually_ge_atTop N4,eventually_ge_atTop N5,eventually_ge_atTop N6,
  eventually_ge_atTop N7,eventually_ge_atTop N8,eventually_ge_atTop N9,
  Q5 (p:=2/3) (q:=1) (by norm_num) (5*K+7) B50,
  Q5 (p:=1/3) (q:=0.37) (by norm_num) κ' B50,
  Q5 (p:=-(7/150)) (q:=0) (by norm_num) (5*Cm*cs) B50,
  cd6 (4*Cz) (1/6) (c:=κ'/(8*Cz)) (s:=1/6) (by positivity) (by norm_num) B50,
  cd6 1 1 (c:=2*γ) (s:=61/300) (by positivity) (by norm_num) B50,
  Q5 (p:=-(7/150)) (q:=0) (by norm_num) (Cm*cs) (show (0:ℝ)<1/16 by norm_num),
  Q5 (p:=-(14/75)) (q:=0) (by norm_num) Cl (show (0:ℝ)<1/16 by norm_num),
  Q5 (p:=0) (q:=1/4) (by norm_num) 2 hk0,
  Q5 (p:=2/3) (q:=5/6) (by norm_num) (5*K+5) B50,
  Q5 (p:=2/3) (q:=1) (by norm_num) (5*K+5) (show (0:ℝ)<1/2 by norm_num),
  ce1 (Cl:=Cl) (Ch:=Ch) (Ce:=C) hCf.le hcs0.le hCm.le
   (show 0≤ C+c₂/16 by positivity) hκ' hl0] with
  n hn3 m1 m2 m3 m4 m5 m6 m7 m8 m9 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
 have hn1':1≤ n:=by omega
 have hnR:(1:ℝ)≤ n:=by exact_mod_cast hn1'
 have hx:(0:ℝ) < n:=by linarith
 rw [A82] at a3 a10
 rw [A82,B13] at a2
 rw [C29,A74] at a4 a7 a8 a9
 rw [B13] at a11
 rw [A82,B13] at a6
 obtain ⟨V1,hV1⟩:∃ V1:ℕ,V1=⌊k*(n:ℝ)^(1/4:ℝ)⌋₊:=⟨_,rfl⟩
 obtain ⟨V2,hV2⟩:∃ V2:ℕ,V2=⌈4/γ*(n:ℝ)^(43/150:ℝ)⌉₊:=⟨_,rfl⟩
 have hV1u:(V1:ℝ)≤ k*(n:ℝ)^(1/4:ℝ):=by
  rw [hV1];exact B21 (by positivity)
 have hV1l:k/2*(n:ℝ)^(1/4:ℝ)≤ V1:=by
  have:=A77 (k*(n:ℝ)^(1/4:ℝ))
  rw [hV1];linarith
 have hV2l:4/γ*(n:ℝ)^(43/150:ℝ)≤ V2:=by rw [hV2];exact B49 _
 have hV:((V1+V2:ℕ):ℝ)≤ cs*(n:ℝ)^(43/150:ℝ):=by
  have h1:(V2:ℝ)<4/γ*(n:ℝ)^(43/150:ℝ)+1:=by
   rw [hV2];exact B17 (by positivity)
  have h2:(1:ℝ)≤(n:ℝ)^(43/150:ℝ):=A49 hnR (by norm_num)
  have h3:(n:ℝ)^(1/4:ℝ)≤(n:ℝ)^(43/150:ℝ) :=
   A32 hnR (by norm_num)
  have h4:=A00 h3 hk0.le
  rw [hcs];push_cast;linarith
 have hV0:(0:ℝ)≤(V1+V2:ℕ):=A04 _
 have hVri:((V1+V2:ℕ):ℝ)*(n:ℝ)^(-(1/3):ℝ)≤ cs*(n:ℝ)^(-(7/150):ℝ):=by
  rw [← rp hx (show (43/150:ℝ)+-(1/3)=-(7/150) by norm_num),← A93]
  exact A01 hV (by positivity)
 have hMom:ab6 K Cm n:=fun s ℓ θ he hs h0 h1=>hmom n s ℓ θ m3 he hs h0 h1
 obtain ⟨μ,hμ⟩:∃ μ:ℝ,μ=1/(Cz*(n:ℝ)^(1/6:ℝ)):=⟨_,rfl⟩
 have hμ0:0 < μ:=by rw [hμ];positivity
 have hZat:ZAt K Cz μ n:=fun s ℓ he hs h0 h1 =>
  hz n s ℓ μ m4 he hs h0 h1 hμ0.le (by rw [hμ];exact A61 (by field_simp))
 obtain ⟨μA,hμA⟩:∃ μA:ℝ,μA=γ*(n:ℝ)^(-(1/6):ℝ):=⟨_,rfl⟩
 have hμA0:0 < μA:=by rw [hμA];positivity
 have hNat:NAt K lam γ μA n:=fun s ℓ he hs h0 h1=>by
  obtain ⟨b1,b2⟩:=hN n s ℓ μA m7 he hs h0 h1
  refine ⟨fun z ⟨h,hh,hzh⟩ hsp=>?_,b2 hμA0.le (A61 ?_)⟩
  ·subst hzh;exact b1 h hh.le hsp
  ·rw [hμA,A93,rp hx (show -(1/6)+(1/6:ℝ)=0 by norm_num),C29,
    A74]
 have hSt:bk3 (5*K+7) (max D₀ 1) n:=fun s ℓ b he hs h0 h1=>by
  obtain ⟨b1,b2,b3,b4,b5⟩:=hst n s ℓ b m1 he hs h0 h1
  refine ⟨b1,b2,b3,b4,b5.trans ?_⟩
  have:=A01 (A07 D₀ 1)
   (show 0≤(n:ℝ)^(2/3:ℝ) by positivity)
  linarith
 have hStep:bs5 K n:=fun s ℓ θ he hs=>hstep n s ℓ θ m9 he hs
 have hum:∀ s,0≤ um n s:=fun s=>A03 _ _
 have hcost:∀ (C':ℝ) (s:cs8),C'≤ C →
   C'/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)) ≤
    C/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)):=fun C' s h=>by
  have:=hum s
  gcongr
 have hN1:bp3 K (max D₀ 1) κ' C n:=fun s ℓ he hs =>
  ⟨(hn1 n s ℓ m2 he hs).1,(neg_le_neg (hcost C1 s hC1')).trans (hn1 n s ℓ m2 he hs).2⟩
 have hN2:bt1 K (max D₀ 1) κ' lam C n:=fun s ℓ he hs=>by
  intro p
  have hp:0≤ p:=by
   have:=F5 (K:=K) (n:=n) (s:=s) (ℓ:=ℓ) (θ:=-lam*hh n) (f:=fun _=>0)
    (g:=fun z=>if spent n s (-lam*hh n) z then 1 else 0)
    (fun z _=>by split_ifs <;> norm_num)
   rwa [M6] at this
  have h1:C2*(n:ℝ)^(-(5/12):ℝ)*p≤ C*(n:ℝ)^(-(5/12):ℝ)*p:=by gcongr
  obtain ⟨b1,b2⟩:=hn2 n s ℓ m6 he hs
  refine ⟨fun h h'=>A19 (by linarith) (b1 h h'),A19 ?_ b2⟩
  have:=hcost C2 s hC2'
  linarith
 have hFl:az9 K (Cf*(n:ℝ)^(-(1/6):ℝ)) n:=fun s hs hm=>by
  have hcard:qn n s+1≤ s.cs7.card:=by
   have h1:qn n s≤ n-mid n:=by
    rw [← Nat.card_Ioc]
    refine A47 fun i hi=>?_
    rw [A11] at hi
    exact C01.2 ⟨hi.2,(A38.1 (hs.1 hi.1)).2⟩
   have h2:2*(qn n s+1)≤ n:=by unfold mid at h1;omega
   have h3:(2:ℝ)*((qn n s+1:ℕ):ℝ)≤ n:=by exact_mod_cast h2
   unfold ct4 at hm
   have:((qn n s+1:ℕ):ℝ)≤ s.cs7.card:=by linarith
   exact_mod_cast this
  have h:=hfl n s (qn n s) m5 hs.1 (hm.trans a10) hcard
  refine A19 (neg_le_neg ?_) h
  have e:max ((qn n s:ℝ)-(s.cs7.card:ℝ)/2) 0=um n s:=by
   unfold um bl;congr 1;ring
  rw [e,mul_right_comm]
  have:=hum s
  gcongr
 have hHi:bt6 K lam (Ch*(n:ℝ)^(-0.253:ℝ)) n:=fun s he hs hb=>by
  have h:=hhigh n s m8 he hs hb
  have:Ch0*(n:ℝ)^(-0.253:ℝ)≤ Ch*(n:ℝ)^(-0.253:ℝ):=by gcongr
  linarith
 have hI:Closed K n V1 lam (Inv K n V1 (max D₀ 1)):=ca3 std hn1' a2 hSt
 have h₀:Inv K n V1 (max D₀ 1) 0 (x₀ n):=P7 hn3 hD
 have htk:tk n (ct5 n)=token (ct5 n) (n-mid n):=by unfold tk;rw [bj3]
 rw [← htk]
 have hB:=aq3 hI (f:=fun i y=>af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) y -
  (C+c₂/16)/√n*(i:ℕ)*bad κ' n y)
  (fun i x hx=>cm5 hn1' a2 hStep hC hN2 i x hx) (V1+V2) 0 (x₀ n) h₀
 have hA:=aq3 hI (f:=fun i y=>valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ))
  (c₂/(16*√n)) i y-(C+c₂/16)/√n*(i:ℕ)*bad κ' n y)
  (fun i x hx=>co9 hn1' a2 hStep hC hN1 hN2 i x hx) (V1+V2) 0 (x₀ n) h₀
 have eB:af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) (x₀ n) -
   (C+c₂/16)/√n*((0:ℕ):ℝ)*bad κ' n (x₀ n)=tk n (ct5 n):=by
  simp [af4,x₀]
 have eA:valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ)) (c₂/(16*√n)) 0 (x₀ n) -
   (C+c₂/16)/√n*((0:ℕ):ℝ)*bad κ' n (x₀ n)=tk n (ct5 n):=by
  simp [valA,x₀]
 replace hB:=hB.trans_eq eB
 replace hA:=hA.trans_eq eA
 have ms:=cp7 (V1:=V1) (V2:=V2) hn3 hD hI hCm hMom (by
  have:=A00 hVri (show 0≤5*Cm by positivity)
  linarith)
 have hV1le:(V1:ℝ)≤(V1+V2:ℕ):=by push_cast;linarith [(A04 V2:(0:ℝ)≤ V2)]
 have ms1:=cp0 (V1:=V1) (V2:=V2) hn3 hD hI hCm hMom (by
  have h1:=A00 hVri (show 0≤5*Cm by positivity)
  have h2:=A01 hV1le
   (show 0≤5*Cm*(n:ℝ)^(-(1/3):ℝ) by positivity)
  linarith)
 have mt:=cc7 (V1:=V1) (V2:=V2) hn3 hD hI hCm a2 hMom
 have mo1:=cf7 (V1:=V1) (V2:=V2) hn3 hD hI hCm hMom
 have mo:=cj6 (V1:=V1) (V2:=V2) hn3 hD hI hCm hMom
 obtain ⟨μT,hμT⟩:∃ μT:ℝ,μT=7/150*Real.log n/((K+1)*(n:ℝ)^(2/3:ℝ)) :=
  ⟨_,rfl⟩
 have hlog:0≤ Real.log n:=Real.log_nonneg hnR
 have hμT0:0≤ μT:=by rw [hμT];positivity
 have hM0:0<(K+1)*(n:ℝ)^(2/3:ℝ):=by positivity
 have eT:μT*((K+1)*(n:ℝ)^(2/3:ℝ))=Real.log n*(7/150):=by
  rw [hμT];field_simp
 have hμT1:μT≤1:=by
  rw [hμT,B26 hM0]
  have h1:=Real.log_le_rpow_div hx.le (show (0:ℝ)<2/3 by norm_num)
  have h2:0≤(K:ℝ)*(n:ℝ)^(2/3:ℝ):=by positivity
  have h3:0≤(n:ℝ)^(2/3:ℝ):=by positivity
  linarith
 have ml:Real.exp (-(μT*lv K n))*chain K n V1 lam (V1+V2) 0 (x₀ n)
   (fun y=>Real.exp (μT*ct4 n y.s))≤ Cl*(n:ℝ)^(-(14/75):ℝ):=by
  have h1:=ck6 (V1:=V1) (V2:=V2) hn3 hD hI hCm a2 hMom μT
  have e1:Real.exp (-(μT*lv K n))=(n:ℝ)^(-(14/75):ℝ):=by
   rw [Real.rpow_def_of_pos hx];congr 1
   have:μT*lv K n=4*(μT*((K+1)*(n:ℝ)^(2/3:ℝ))):=by unfold lv;ring
   rw [this,eT];ring
  rw [eT,← Real.rpow_def_of_pos hx] at h1
  have h2:((V1+V2:ℕ):ℝ)*(Cm*(n:ℝ)^(-(1/3):ℝ)*(n:ℝ)^(7/150:ℝ)) ≤
    Cm*cs:=by
   have h3:=A01 hVri
    (show 0≤ Cm*(n:ℝ)^(7/150:ℝ) by positivity)
   have e:cs*(n:ℝ)^(-(7/150):ℝ)*(Cm*(n:ℝ)^(7/150:ℝ)) =
     Cm*cs*((n:ℝ)^(-(7/150):ℝ)*(n:ℝ)^(7/150:ℝ)):=by ring
   rw [e,rp hx (show -(7/150)+(7/150:ℝ)=0 by norm_num),C29,A74] at h3
   linarith
  have h4:=h1.trans (A76 (A60.2 h2) (A60.2 hμT1)
   (A26 _).le (A26 _).le)
  rw [← hCl] at h4
  rw [e1,B29]
  exact A01 h4 (by positivity)
 have mz:4/μ*Real.exp (-(μ*(κ'*(n:ℝ)^(1/3:ℝ))/4)) *
   chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>Real.exp (μ*y.Z))≤1:=by
  have h1:=bi2 (V1:=V1) (V2:=V2) hn3 hD hI hCz hμ0.le hZat hNat
  refine A19 (A00 h1 (by positivity)) ?_
  rw [A93,← A41]
  have e1:4/μ=4*Cz*(n:ℝ)^(1/6:ℝ):=by rw [hμ];field_simp
  have e2:μ*(κ'*(n:ℝ)^(1/3:ℝ))=κ'/Cz*(n:ℝ)^(1/6:ℝ):=by
   rw [hμ,← rp hx (show (1/6:ℝ)+1/6=1/3 by norm_num)];field_simp
  have e3:Cz*μ*(n:ℝ)^(1/12:ℝ)=(n:ℝ)^(-(1/12):ℝ):=by
   have:Cz*μ=(n:ℝ)^(-(1/6):ℝ):=by
    rw [hμ,A51 hx.le];field_simp
   rw [this,rp hx (show (-(1/6):ℝ)+1/12=-(1/12) by norm_num)]
  have h2:(V1:ℝ)*(n:ℝ)^(-(1/12):ℝ)≤ κ'/(8*Cz)*(n:ℝ)^(1/6:ℝ):=by
   calc (V1:ℝ)*(n:ℝ)^(-(1/12):ℝ)
     ≤ k*(n:ℝ)^(1/4:ℝ)*(n:ℝ)^(-(1/12):ℝ):=by gcongr
    _=k*(n:ℝ)^(1/6:ℝ):=by
     rw [A93,rp hx (show (1/4:ℝ)+-(1/12)=1/6 by norm_num)]
    _≤ _:=by gcongr
  rw [e1,e2,e3]
  refine A19 (A00 (A60.2 ?_) (by positivity)) a5
  have e4:κ'/Cz*(n:ℝ)^(1/6:ℝ)/4=2*(κ'/(8*Cz)*(n:ℝ)^(1/6:ℝ)):=by
   field_simp;ring
  rw [e4];linarith
 have ma:Real.exp (μA*(2*(n:ℝ)^(0.37:ℝ)))*chain K n V1 lam (V1+V2) 0 (x₀ n)
   (fun y=>if y.st=.run then Real.exp (-μA*y.A) else 0)≤(n:ℝ)^(-1:ℝ):=by
  have h1:=cq7 (V1:=V1) (V2:=V2) hn3 hD hI hμA0.le hNat
  refine A19 (A00 h1 (A26 _).le) ?_
  rw [← A41]
  have e1:μA*(2*(n:ℝ)^(0.37:ℝ))=2*γ*(n:ℝ)^(61/300:ℝ):=by
   rw [hμA,← rp hx (show (-(1/6):ℝ)+0.37=61/300 by norm_num)];ring
  have h2:4*γ*(n:ℝ)^(61/300:ℝ)≤ V2*(γ*μA*(n:ℝ)^(1/12:ℝ)):=by
   have h3:=A01 hV2l
    (show 0≤ γ*μA*(n:ℝ)^(1/12:ℝ) by positivity)
   refine A19 (A61 ?_) h3
   rw [hμA,← rp hx (show (43/150+-(1/6):ℝ)+1/12=61/300 by norm_num),
    ← rp hx (show (43/150:ℝ)+-(1/6)=43/150+-(1/6) from rfl)]
   field_simp
  have h4:Real.exp (μA*(2*(n:ℝ)^(0.37:ℝ)) +
    V2*-(γ*μA*(n:ℝ)^(1/12:ℝ))) ≤
    Real.exp (-(2*γ*(n:ℝ)^(61/300:ℝ))) :=
   A60.2 (by rw [e1];linarith)
  refine h4.trans ?_
  rw [Real.rpow_neg_one,← B48,A18 hx];linarith
 have hg:0≤ c₂/(16*√n):=by positivity
 obtain ⟨p1,r1,r2⟩:=cb2 hn1'
  (show 0≤ Cf*(n:ℝ)^(-(1/6):ℝ) by positivity) hμ0 hμA0.le hμT0 hl0.le
  (show 0≤ Ch*(n:ℝ)^(-0.253:ℝ) by positivity)
  (show 0≤ C*(n:ℝ)^(-(5/12):ℝ) by positivity) hg
  (show 0≤(C+c₂/16)/√n by positivity) hκ' a3 hFl hHi hI h₀ hB hA ma ml ms ms1 mz mt mo1 mo
 obtain ⟨q1,q2⟩:=a12 _ hV0 hV
 have hX:0 < hh n:=by unfold hh;positivity
 change min (1/4) (c₂*k/200)*hh n≤ _
 have u1:Cf*(n:ℝ)^(-(1/6):ℝ)*(2+κ')*(V1*(Cm*(n:ℝ)^(-(1/3):ℝ))) ≤
   Cf*((2+κ')*Cm)*k*hh n:=by
  calc _≤ Cf*(n:ℝ)^(-(1/6):ℝ)*(2+κ') *
     (k*(n:ℝ)^(1/4:ℝ)*(Cm*(n:ℝ)^(-(1/3):ℝ))):=by gcongr
   _=_:=by
    unfold hh
    rw [← rp hx (show (-(1/6)+1/4:ℝ)+-(1/3)=-(1/4) by norm_num),
     ← rp hx (show (-(1/6):ℝ)+1/4=-(1/6)+1/4 from rfl)]
    ring
 have u2:Cf*(n:ℝ)^(-(1/6):ℝ)*(n:ℝ)^(-(4/3):ℝ)*(10*Cm*V1*n) ≤
   Cf*(10*Cm)*k*hh n:=by
  calc _≤ Cf*(n:ℝ)^(-(1/6):ℝ)*(n:ℝ)^(-(4/3):ℝ) *
     (10*Cm*(k*(n:ℝ)^(1/4:ℝ))*n):=by gcongr
   _=Cf*(10*Cm)*k*((n:ℝ)^(-(1/6):ℝ)*(n:ℝ)^(-(4/3):ℝ) *
     (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(1:ℝ)):=by rw [B13];ring
   _=_:=by
    rw [← A21 hx,← A21 hx,← A21 hx];unfold hh;norm_num
 have u3:Cf*((2+κ')*Cm)*k*hh n+Cf*(10*Cm)*k*hh n≤1/8*hh n:=by
  have h1:=(A18 hden).1 hk2
  have h2:=A01 h1 hX.le
  linarith
 have hG:c₂*k/32*hh n≤ c₂/(16*√n)*V1:=by
  have e:c₂/(16*√n)=c₂/16*(n:ℝ)^(-(1/2):ℝ):=by
   rw [A51 hx.le,← A63];field_simp
  rw [e]
  refine A19 (A61 ?_) (A00 hV1l (by positivity))
  unfold hh
  rw [← rp hx (show (-(1/2):ℝ)+1/4=-(1/4) by norm_num)];ring
 have hlX:lam*hh n≤1/40*hh n:=by gcongr
 have hlX':lam*hh n≤ c₂*k/400*hh n:=by gcongr
 rcases A52 (1/2) p1 with hp | hp
 ·have h1:=A00 hp hX.le
  have h2:min (1/4) (c₂*k/200)*hh n≤1/4*hh n:=by gcongr;exact A80 _ _
  linarith
 ·have hG0:0≤ c₂/(16*√n)*V1:=by positivity
  have h1:=A00 hp hG0
  have h2:min (1/4) (c₂*k/200)*hh n≤ c₂*k/200*hh n:=by
   gcongr;exact A69 _ _
  have h3:((V1+V2:ℕ):ℝ)*(Cm*(n:ℝ)^(-(1/3):ℝ))≤1/16:=by
   have:=A00 hVri hCm.le
   linarith
  have h4:=A00 h3 hG0
  have h5:=A00 a8 hG0
  have h6:0≤ c₂*k*hh n:=by positivity
  linarith
end TwoBasket
end
