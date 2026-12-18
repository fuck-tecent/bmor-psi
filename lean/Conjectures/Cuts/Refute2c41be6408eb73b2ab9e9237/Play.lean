import Mathlib
import Conjectures.Cuts.Refute2c41be6408eb73b2ab9e9237.Base

/- Apache-2.0. Adapted from @cole-dav (with Claude, Anthropic), proofs/oeis-a391791.lean
   https://github.com/lefttosolve2/open-math-agents/pull/303798
   Revision feee5fdc907397d1ea23ba0af4b26662b798923f. Original disproof by @cole-dav.
   Changes by Lucifer-St with Codex for Goldbach: separate modules, local game definition,
   formatting and version adjustments, and a List to Finset equivalence proof at the entry.
   Problem by Ruediger Jehn, OEIS A391791. Platform statement adapted from
   The Formal Conjectures Authors, FormalConjectures/OEIS/391791.lean (Apache-2.0).
-/

/- Part: cs4 -/
noncomputable section
namespace OMA.S_oeis_a391791
abbrev cu1:=ℕ→ Finset ℕ→ ℕ→ ℕ→ Bool→ ℕ
def cu1.ar6 (σ:cu1):Prop :=
 ∀ (k:ℕ) (S:Finset ℕ) (x y:ℕ),S.Nonempty →
  (σ (k+1) S x y true∈ S ∧
   S.sup (fun c=>U k (S.erase c) (x+c) y) =
    U k (S.erase (σ (k+1) S x y true)) (x+σ (k+1) S x y true) y) ∧
  (σ (k+1) S x y false∈ S ∧
   S.sup (fun c=>U k (S.erase c) x (y+c)) =
    U k (S.erase (σ (k+1) S x y false)) x (y+σ (k+1) S x y false))
def S8 (σ:cu1):ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ
 | 0,_,x,y=>if y < x then 2 else if x=y then 1 else 0
 | k+1,S,x,y =>
   S8 σ k (S.erase (σ (k+1) S x y true)) (x+σ (k+1) S x y true) y +
   S8 σ k (S.erase (σ (k+1) S x y false)) x (y+σ (k+1) S x y false)
def X5 (σ:cu1):ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ
 | 0,_,x,y=>if y < x then 0 else if x=y then 1 else 2
 | k+1,S,x,y =>
   X5 σ k (S.erase (σ (k+1) S x y true)) (x+σ (k+1) S x y true) y +
   X5 σ k (S.erase (σ (k+1) S x y false)) x (y+σ (k+1) S x y false)
def ad9 (σ:cu1) (i:ℕ):ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ
 | 0,_,_,_=>0
 | k+1,S,x,y =>
   (if σ (k+1) S x y true=i then S8 σ k (S.erase i) (x+i) y
    else ad9 σ i k (S.erase (σ (k+1) S x y true)) (x+σ (k+1) S x y true) y) +
   (if σ (k+1) S x y false=i then X5 σ k (S.erase i) x (y+i)
    else ad9 σ i k (S.erase (σ (k+1) S x y false)) x (y+σ (k+1) S x y false))
def aa7 (S:Finset ℕ) (f:ℕ→ ℕ):ℕ :=
 if h:(S.filter (fun c=>S.sup f=f c)).Nonempty
 then (S.filter (fun c=>S.sup f=f c)).min' h else 0
def best:cu1
 | 0,_,_,_,_=>0
 | k+1,S,x,y,true=>aa7 S (fun c=>U k (S.erase c) (x+c) y)
 | k+1,S,x,y,false=>aa7 S (fun c=>U k (S.erase c) x (y+c))
def P:ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ:=S8 best
def Q:ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ:=X5 best
def R:ℕ→ ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ:=ad9 best
lemma am3 (S:Finset ℕ) (f:ℕ→ ℕ) (hS:S.Nonempty) :
  aa7 S f∈ S∧ S.sup f=f (aa7 S f):=by
 have h:(S.filter (fun c=>S.sup f=f c)).Nonempty:=by
  obtain ⟨c,hc,he⟩:=Finset.exists_mem_eq_sup S hS f
  exact ⟨c,Finset.mem_filter.mpr ⟨hc,he⟩⟩
 have hm:=Finset.min'_mem _ h
 rw [aa7,dif_pos h]
 exact Finset.mem_filter.mp hm
lemma K5:best.ar6:=fun _ S _ _ hS =>
 ⟨am3 S _ hS,am3 S _ hS⟩
lemma ak8 (σ:cu1) :
  ∀ (k:ℕ) (S:Finset ℕ) (x y:ℕ),S8 σ k S x y+X5 σ k S x y=2^(k+1)
 | 0,_,x,y=>by simp only [S8,X5];split_ifs <;> rfl
 | k+1,S,x,y=>by
   have h1:=ak8 σ k (S.erase (σ (k+1) S x y true)) (x+σ (k+1) S x y true) y
   have h2:=ak8 σ k (S.erase (σ (k+1) S x y false)) x (y+σ (k+1) S x y false)
   simp only [S8,X5,A54] at *
   omega
lemma P_add_Q (k:ℕ) (S:Finset ℕ) (x y:ℕ):P k S x y+Q k S x y=2^(k+1) :=
 ak8 best k S x y
lemma Z1:∀ (k:ℕ) (S:Finset ℕ) (x y:ℕ),U k S x y=U k S y x
 | 0,_,x,y=>by simp only [U];exact max_comm x y
 | k+1,S,x,y=>by
   simp only [U]
   rw [B39]
   congr 1
   ·exact congrArg S.sup (funext fun c=>Z1 k (S.erase c) x (y+c))
   ·exact congrArg S.sup (funext fun c=>Z1 k (S.erase c) (x+c) y)
lemma bb8 (k:ℕ) (S:Finset ℕ) (x y:ℕ) :
  best (k+1) S x y true=best (k+1) S y x false:=by
 simp only [best]
 exact congrArg (aa7 S) (funext fun c=>Z1 k (S.erase c) (x+c) y)
lemma au1:∀ (k:ℕ) (S:Finset ℕ) (x y:ℕ),S8 best k S x y=X5 best k S y x
 | 0,_,x,y=>by simp only [S8,X5];split_ifs <;> omega
 | k+1,S,x,y=>by
   simp only [S8,X5]
   rw [bb8 k S x y,← bb8 k S y x,au1 k _ _ y,au1 k _ x _,B39]
lemma bn3 (k:ℕ) (S:Finset ℕ) (x:ℕ):P k S x x=Q k S x x:=au1 k S x x
lemma S6 {σ:cu1} (hσ:σ.ar6) :
  ∀ (k:ℕ) (S:Finset ℕ) (x y x' y':ℕ),S.card=k →
   2*(U k S x y:ℤ)+((x':ℤ)-x)*S8 σ k S x y+((y':ℤ)-y)*X5 σ k S x y
    ≤ 2*U k S x' y'
 | 0,S,x,y,x',y',_=>by
   simp only [U,S8,X5]
   split_ifs <;> push_cast <;> omega
 | k+1,S,x,y,x',y',hS=>by
   have hne:S.Nonempty:=Finset.card_pos.mp (by omega)
   obtain ⟨⟨hd,hdU⟩,⟨he,heU⟩⟩:=hσ k S x y hne
   simp only [U,S8,X5]
   rw [hdU,heU]
   generalize σ (k+1) S x y true=d at *
   generalize σ (k+1) S x y false=e at *
   have h1:=S6 hσ k (S.erase d) (x+d) y (x'+d) y'
    (by rw [A24 hd];omega)
   have h2:=S6 hσ k (S.erase e) x (y+e) x' (y'+e)
    (by rw [A24 he];omega)
   have g1:(U k (S.erase d) (x'+d) y':ℤ) ≤
     (S.sup (fun c=>U k (S.erase c) (x'+c) y'):ℕ) :=
    Int.ofNat_le.mpr (A90 (f:=fun c=>U k (S.erase c) (x'+c) y') hd)
   have g2:(U k (S.erase e) x' (y'+e):ℤ) ≤
     (S.sup (fun c=>U k (S.erase c) x' (y'+c)):ℕ) :=
    Int.ofNat_le.mpr (A90 (f:=fun c=>U k (S.erase c) x' (y'+c)) he)
   push_cast at h1 h2 ⊢
   linarith
private theorem bf8 {S:Finset ℕ} {i c d:ℕ} (hc:c ∉ S) (hd:d∈ S) :
  (insert c (S.erase i)).erase d=insert c ((S.erase d).erase i):=by
 have hcd:c≠ d:=fun h=>hc (h ▸ hd)
 rw [Finset.erase_insert_of_ne hcd,B66]
private theorem ap0 {S:Finset ℕ} {i c:ℕ} (hc:c ∉ S) :
  (insert c (S.erase i)).erase c=S.erase i :=
 Finset.erase_insert fun h=>hc (B15 h)
lemma ab4 {σ:cu1} (hσ:σ.ar6) :
  ∀ (k:ℕ) (S:Finset ℕ) (i c x y x' y':ℕ),S.card=k→ i∈ S→ c ∉ S →
   2*(U k S x y:ℤ)+((x':ℤ)-x)*S8 σ k S x y+((y':ℤ)-y)*X5 σ k S x y
     + ((c:ℤ)-i)*ad9 σ i k S x y
    ≤ 2*U k (insert c (S.erase i)) x' y'
 | 0,S,i,c,x,y,x',y',hS,hi,_=>by
   rw [Finset.card_eq_zero.mp hS] at hi
   exact absurd hi (Finset.notMem_empty i)
 | k+1,S,i,c,x,y,x',y',hS,hi,hc=>by
   have hne:S.Nonempty:=⟨i,hi⟩
   obtain ⟨⟨hd,hdU⟩,⟨he,heU⟩⟩:=hσ k S x y hne
   simp only [U,S8,X5,ad9]
   rw [hdU,heU]
   generalize σ (k+1) S x y true=d at *
   generalize σ (k+1) S x y false=e at *
   have h1:2*(U k (S.erase d) (x+d) y:ℤ)
     + ((x':ℤ)-x)*S8 σ k (S.erase d) (x+d) y
     + ((y':ℤ)-y)*X5 σ k (S.erase d) (x+d) y
     + ((c:ℤ)-i)*((if d=i then S8 σ k (S.erase i) (x+i) y
       else ad9 σ i k (S.erase d) (x+d) y:ℕ):ℤ)
     ≤ 2*((insert c (S.erase i)).sup
       (fun a=>U k ((insert c (S.erase i)).erase a) (x'+a) y'):ℕ):=by
    by_cases h:d=i
    ·subst h
     rw [A09 rfl]
     have ih:=S6 hσ k (S.erase d) (x+d) y (x'+c) y'
      (by rw [A24 hd];omega)
     have g:=A90 (f:=fun a=>U k ((insert c (S.erase d)).erase a) (x'+a) y')
      (B40 c (S.erase d))
     simp only [ap0 hc] at g
     have g':=Int.ofNat_le.mpr g
     push_cast at ih g' ⊢
     linarith
    ·rw [A08 h]
     have ih:=ab4 hσ k (S.erase d) i c (x+d) y (x'+d) y'
      (by rw [A24 hd];omega)
      (Finset.mem_erase.mpr ⟨Ne.symm h,hi⟩) (fun hh=>hc (B15 hh))
     have g:=A90 (f:=fun a=>U k ((insert c (S.erase i)).erase a) (x'+a) y')
      (B57 (a:=d) (b:=c) (Finset.mem_erase.mpr ⟨h,hd⟩))
     simp only [bf8 hc hd] at g
     have g':=Int.ofNat_le.mpr g
     push_cast at ih g' ⊢
     linarith
   have h2:2*(U k (S.erase e) x (y+e):ℤ)
     + ((x':ℤ)-x)*S8 σ k (S.erase e) x (y+e)
     + ((y':ℤ)-y)*X5 σ k (S.erase e) x (y+e)
     + ((c:ℤ)-i)*((if e=i then X5 σ k (S.erase i) x (y+i)
       else ad9 σ i k (S.erase e) x (y+e):ℕ):ℤ)
     ≤ 2*((insert c (S.erase i)).sup
       (fun a=>U k ((insert c (S.erase i)).erase a) x' (y'+a)):ℕ):=by
    by_cases h:e=i
    ·subst h
     rw [A09 rfl]
     have ih:=S6 hσ k (S.erase e) x (y+e) x' (y'+c)
      (by rw [A24 he];omega)
     have g:=A90 (f:=fun a=>U k ((insert c (S.erase e)).erase a) x' (y'+a))
      (B40 c (S.erase e))
     simp only [ap0 hc] at g
     have g':=Int.ofNat_le.mpr g
     push_cast at ih g' ⊢
     linarith
    ·rw [A08 h]
     have ih:=ab4 hσ k (S.erase e) i c x (y+e) x' (y'+e)
      (by rw [A24 he];omega)
      (Finset.mem_erase.mpr ⟨Ne.symm h,hi⟩) (fun hh=>hc (B15 hh))
     have g:=A90 (f:=fun a=>U k ((insert c (S.erase i)).erase a) x' (y'+a))
      (B57 (a:=e) (b:=c) (Finset.mem_erase.mpr ⟨h,he⟩))
     simp only [bf8 hc he] at g
     have g':=Int.ofNat_le.mpr g
     push_cast at ih g' ⊢
     linarith
   push_cast at h1 h2 ⊢
   linarith
lemma swap (k:ℕ) (S:Finset ℕ) (i c x y x' y':ℕ)
  (hS:S.card=k) (hi:i∈ S) (hc:c ∉ S) :
  2*(U k S x y:ℤ)+((x':ℤ)-x)*P k S x y+((y':ℤ)-y)*Q k S x y
    + ((c:ℤ)-i)*R i k S x y
   ≤ 2*U k (insert c (S.erase i)) x' y' :=
 ab4 K5 k S i c x y x' y' hS hi hc
lemma az4 {σ:cu1} (hσ:σ.ar6) {n c i:ℕ}
  (hc:c∈ Finset.Icc 1 n) (hi:i∈(Finset.Icc 1 n).erase c) :
  2*(U (n-1) ((Finset.Icc 1 n).erase c) c 0:ℤ)
    + ((c:ℤ)-i)*((ad9 σ i (n-1) ((Finset.Icc 1 n).erase c) c 0:ℤ)
      - S8 σ (n-1) ((Finset.Icc 1 n).erase c) c 0)
   ≤ 2*U (n-1) ((Finset.Icc 1 n).erase i) i 0:=by
 have hcard:((Finset.Icc 1 n).erase c).card=n-1:=by
  rw [A24 hc,A86];omega
 have h:=ab4 hσ (n-1) _ i c c 0 i 0 hcard hi (B51 c _)
 have hset:insert c (((Finset.Icc 1 n).erase c).erase i)=(Finset.Icc 1 n).erase i:=by
  rw [B66,Finset.insert_erase]
  exact Finset.mem_erase.mpr ⟨(B41 hi).symm,hc⟩
 rw [hset] at h
 push_cast at h ⊢
 linarith
lemma al5 {σ:cu1} (hσ:σ.ar6) {n i:ℕ} (hn:9 < n)
  (hi:i∈(Finset.Icc 1 n).erase ((n+3)/2))
  (h:(i<(n+3)/2 ∧
     S8 σ (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 <
      ad9 σ i (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0) ∨
    ((n+3)/2 < i ∧
     ad9 σ i (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 <
      S8 σ (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0)) :
  U (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 <
   U (n-1) ((Finset.Icc 1 n).erase i) i 0:=by
 have h0:(n+3)/2∈ Finset.Icc 1 n:=Finset.mem_Icc.mpr (by omega)
 have key:=az4 hσ h0 hi
 generalize (n+3)/2=c at *
 zify at h ⊢
 rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
 ·have:=B80 (sub_pos.mpr h1) (sub_pos.mpr h2)
  linarith
 ·have:=B80 (sub_pos.mpr h1) (sub_pos.mpr h2)
  linarith
lemma bk5 {n i:ℕ} (hn:9 < n)
  (hi:i∈(Finset.Icc 1 n).erase ((n+3)/2)) (hlt:i<(n+3)/2)
  (hR:R i (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 >
   P (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0) :
  U (n-1) ((Finset.Icc 1 n).erase i) i 0 >
   U (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 :=
 al5 K5 hn hi (Or.inl ⟨hlt,hR⟩)
end OMA.S_oeis_a391791
end

/- Part: B8 -/
noncomputable section
namespace OMA.B8
abbrev A8:=List Bool
def avg (f:Bool→ ℝ):ℝ:=(f true+f false)/2
lemma M4 {f g:Bool→ ℝ} (h:∀ b,f b≤ g b):avg f≤ avg g:=by
 unfold avg;linarith [h true,h false]
lemma ca2 {f g k:Bool→ ℝ} (h:∀ b,f b+g b≤2*k b) :
  avg f+avg g≤2*avg k:=by
 unfold avg;linarith [h true,h false]
lemma O6 {f g:Bool→ ℝ} (h:∀ b,f b=g b):avg f=avg g:=by
 unfold avg;rw [h true,h false]
def bell (x:ℝ) (n a:ℕ) (f:ℕ→ ℝ):ℝ :=
 if a=0 then f 0 else if a=n+1 then x+f (a-1) else max (x+f (a-1)) (f a)
def V (X:A8→ ℝ):ℕ→ ℕ→ A8→ ℝ
 | 0,_,_=>0
 | n+1,a,h=>avg fun b=>bell (X (b :: h)) n a (fun c=>V X n c (b :: h))
variable (X:A8→ ℝ)
def A9:ℕ→ A8→(A8→ ℝ)→ ℝ
 | 0,h,g=>g h
 | m+1,h,g=>avg fun b=>A9 m (b :: h) g
lemma C8 (m:ℕ) (h:A8) (r:ℝ):A9 m h (fun _=>r)=r:=by
 induction m generalizing h with
 | zero=>rfl
 | succ m ih=>simp only [A9,ih,avg];ring
section cs8
variable {S:Type*} (step:S→ Bool→ S) (off:S→ ℝ)
end cs8
lemma bp4 (x:ℝ) (n:ℕ) (f:ℕ→ ℝ)
  (hf:∀ a,a+2≤ n→ f (a+2)+f a≤2*f (a+1)) (a:ℕ) (ha:a+2≤ n+1) :
  bell x n (a+2) f+bell x n a f≤2*bell x n (a+1) f:=by
 have hmid:bell x n (a+1) f=max (x+f a) (f (a+1)):=by
  unfold bell;rw [A08 (by omega),A08 (by omega)];rfl
 rw [hmid]
 have m1:=A07 (x+f a) (f (a+1))
 have m2:=A03 (x+f a) (f (a+1))
 have htop:bell x n (a+2) f=x+f (a+1) ∨
   (a+2≤ n∧ bell x n (a+2) f=max (x+f (a+1)) (f (a+2))):=by
  unfold bell
  rw [A08 (by omega)]
  split_ifs with h1
  ·left;rfl
  ·right;exact ⟨by omega,rfl⟩
 rcases B01 a with rfl | hpos
 ·have hbot:bell x n 0 f=f 0:=by simp [bell]
  rw [hbot]
  rcases htop with h | ⟨hn,h⟩
  ·rw [h];simp only [A84] at *;linarith
  ·rw [h];simp only [A84] at *
   have:=hf 0 (by omega);simp only [A84] at this
   rcases C02 (x+f 1) (f 2) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> linarith
 ·obtain ⟨c,rfl⟩:∃ c,a=c+1:=⟨a-1,by omega⟩
  have hbot:bell x n (c+1) f=max (x+f c) (f (c+1)):=by
   unfold bell;rw [A08 (by omega),A08 (by omega)];rfl
  rw [hbot]
  have fc:=hf c (by omega)
  rcases htop with h | ⟨hn,h⟩
  ·rw [h]
   rcases C02 (x+f c) (f (c+1)) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> linarith
  ·rw [h]
   have fc1:=hf (c+1) (by omega)
   rcases C02 (x+f (c+1+1)) (f (c+1+2)) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;>
    rcases C02 (x+f c) (f (c+1)) with ⟨e',_⟩ | ⟨e',_⟩ <;> rw [e'] <;> linarith
lemma cg4 (n:ℕ) (h:A8) (a:ℕ) (ha:a+2≤ n) :
  V X n (a+2) h+V X n a h≤2*V X n (a+1) h:=by
 induction n generalizing a h with
 | zero=>omega
 | succ n ih =>
   simp only [V]
   apply ca2
   intro b
   exact bp4 _ n _ (fun c hc=>ih (b :: h) c hc) a ha
end OMA.B8
end

/- Part: Core -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open OMA.S_oeis_a391791 (U best P Q R)
structure cs8 where
 cs7:Finset ℕ
 x:ℕ
 y:ℕ
def cs8.put (s:cs8) (b:Bool) (c:ℕ):cs8 :=
 if b then ⟨s.cs7.erase c,s.x+c,s.y⟩ else ⟨s.cs7.erase c,s.x,s.y+c⟩
lemma cs8.ext3 {s t:cs8} (h1:s.cs7=t.cs7) (h2:s.x=t.x) (h3:s.y=t.y):s=t:=by
 cases s;cases t;simp_all
def cs8.lead (s:cs8):ℤ:=(s.x:ℤ)-s.y
def sg (b:Bool):ℝ:=if b then 1 else -1
def ct3 (s:cs8) (b:Bool):ℕ:=best s.cs7.card s.cs7 s.x s.y b
abbrev Plan:=A8→ Bool→ ℕ
def S9 (τ:Plan) (s:cs8):A8→ cs8
 | []=>s
 | b :: h=>(S9 τ s h).put b (τ h b)
def run (s:cs8):A8→ cs8
 | []=>s
 | b :: h=>(run s h).put b (ct3 (run s h) b)
def used (s:cs8):A8→ ℕ
 | []=>0
 | b :: h=>ct3 (run s h) b
def win (s:cs8):ℝ:=if s.y < s.x then 1 else if s.x=s.y then 0 else -1
def q1 (s:cs8):ℝ :=
 ((P s.cs7.card s.cs7 s.x s.y:ℝ)-Q s.cs7.card s.cs7 s.x s.y)/2^(s.cs7.card+1)
def rho (i:ℕ) (s:cs8):ℝ :=
 (R i s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card-1
def value (s:cs8):ℝ :=
 2*(U s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card-(s.x+s.y+∑ i∈ s.cs7,(i:ℝ))
def ct1 (s:cs8):A8→ ℝ
 | []=>0
 | b :: h=>sg b*q1 (run s (b :: h))
def ex (n:ℕ) (g:A8→ ℝ):ℝ:=A9 n [] g
def B5 (f:A8→ ℝ):A8→ ℝ
 | []=>0
 | b :: h=>f (b :: h)+B5 f h
def top (a:ℕ) (S:Finset ℕ):Finset ℕ:=S.filter fun i=>(S.filter (i < ·)).card < a
def M (s:cs8) (a:ℕ):ℝ:=V (ct1 s) s.cs7.card a []
def token (s:cs8) (a:ℕ):ℝ:=M s (a+1)-M s a
def ct6 (s:cs8) (a:ℕ):A8→ ℕ
 | []=>a
 | b :: h=>if ct3 (run s h) b∈ top (ct6 s a h) (run s h).cs7 then ct6 s a h-1
   else ct6 s a h
def ct7 (s:cs8) (a:ℕ):A8→ Prop
 | []=>False
 | b :: h=>ct3 (run s h) b∈ top (ct6 s a h) (run s h).cs7
def mid (n:ℕ):ℕ:=(n+3)/2
def ct5 (n:ℕ):cs8:=⟨(Finset.Icc 1 n).erase (mid n),mid n,0⟩
def bt9:Prop:=∀ (s:cs8) (h:A8),h.length≤ s.cs7.card →
 q1 (run s h)=A9 (s.cs7.card-h.length) h fun h'=>win (run s h')
def at4:Prop:=∀ s:cs8,
 value s=(s.lead:ℝ)*q1 s+∑ i∈ s.cs7,(i:ℝ)*rho i s
def aq0:Prop:=∀ (s:cs8) (i:ℕ),i∈ s.cs7 →
 rho i s=ex s.cs7.card (B5 fun h=>if used s h=i then ct1 s h else 0)
def bc6:Prop:=∀ (s:cs8) (b:Bool) (i:ℕ),i∈ s.cs7.erase (ct3 s b) →
 (i < ct3 s b→ rho i (run s [b])≤ ct1 s [b]) ∧
 (ct3 s b < i→ ct1 s [b]≤ rho i (run s [b]))
def bv7:Prop:=∀ s:cs8,0 < s.lead →
 0≤ q1 s∧ q1 s≤ ex s.cs7.card
  (Set.indicator {h | ∀ h',h' <:+ h→0 < (run s h').lead} fun _=>1)
def bw1:Prop:=∀ s:cs8,
 ex s.cs7.card (B5 fun h=>Set.indicator
  {h | ∃ b t,h=b :: t∧ sg b*((run s t).lead:ℝ)≤0∧0 < sg b*((run s h).lead:ℝ) ∧
   1/2 < ct1 s h} (fun _=>1) h)≤2
def ag0:Prop:=∀ (s:cs8) (a:ℕ),a≤ s.cs7.card→ M s a=∑ i∈ top a s.cs7,rho i s
open Classical in
def az6:Prop:=∀ (s:cs8) (a:ℕ) (σ:A8→ Prop),a+1≤ s.cs7.card →
 (∀ h,σ h→ ¬ ct7 s a h) →
 (∀ h:A8,h.length=s.cs7.card→ ∃! h',h' <:+ h∧ h'≠ []∧ σ h') →
 ex s.cs7.card (B5 fun h=>if σ h then ct1 s h else 0)≤ token s a
def bb0:Prop:=∀ (s:cs8) (a a':ℕ),a≤ a'→ a'+1≤ s.cs7.card →
 token s a'≤ token s a
open Classical in
def be6:Prop:=∀ (s:cs8) (a:ℕ) (σ T:A8→ Prop) (a':A8→ ℕ),
 a+1≤ s.cs7.card →
 (∀ h,σ h→ h≠ []∧ ¬ ct7 s a h) →
 (∀ h:A8,h.length=s.cs7.card→ ∃! h',h' <:+ h∧ T h') →
 (∀ h h₁ h₂:A8,h.length=s.cs7.card→ h₁ <:+ h→ h₂ <:+ h→ σ h₁→ σ h₂→ h₁=h₂) →
 (∀ h t:A8,σ h→ T t→ t <:+ h→ t=h) →
 (∀ h,T h→(∀ h',h' <:+ h→ ¬ σ h') →
  h.length < s.cs7.card∧ ct6 s a h≤ a' h∧ a' h+1≤(run s h).cs7.card) →
 ex s.cs7.card (fun h =>
   B5 (fun h'=>if σ h' then ct1 s h' else 0) h +
   ∑ t∈(h.tails.toFinset).filter (fun t=>T t∧ ∀ h',h' <:+ t→ ¬ σ h'),
    token (run s t) (a' t))≤ token s a
def av3:Prop:=∀ (s:cs8) (a:ℕ) (b:Bool),ct7 s a [b] →
 a≤ s.cs7.card→ ct6 s a [b]+1≤(run s [b]).cs7.card →
 token (run s [b]) (ct6 s a [b])≤ ct1 s [b]
def ai2:Prop:=∀ n:ℕ,9 < n →
 token (ct5 n) (n-mid n)=rho (mid n-1) (ct5 n)
def S_p:Prop:=∃ C:ℝ,∃ N:ℕ,∀ n≥ N,q1 (ct5 n)≤ C*(n:ℝ)^(-(1/3):ℝ)
def bk0:Prop:=∃ γ:ℝ,0 < γ∧ ∃ N:ℕ,∀ n≥ N,
 γ*(n:ℝ)^(-(1/4):ℝ)≤ token (ct5 n) (n-mid n)
def cd1:Prop:=∃ N:ℕ,∀ n≥ N,
 U (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0 <
  U (n-1) ((Finset.Icc 1 n).erase (mid n-1)) (mid n-1) 0
def Conjecture:Prop:=∀ n:ℕ,9 < n→ ∀ c∈ Finset.Icc 1 n,
 U (n-1) ((Finset.Icc 1 n).erase c) c 0 ≤
  U (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0
end TwoBasket
end

/- Part: Main -/
noncomputable section
namespace TwoBasket
open OMA.S_oeis_a391791
lemma ck0 (γ C:ℝ) (hγ:0 < γ):∃ N:ℕ,∀ n≥ N,
  C*(n:ℝ)^(-(1/3):ℝ) < γ*(n:ℝ)^(-(1/4):ℝ):=by
 have h:=(B02 (show (0:ℝ)<1/12 by norm_num)).comp
  (A55 (R:=ℝ))
 obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp (h.eventually_gt_atTop (C/γ))
 refine ⟨max N 1,fun n hn=>?_⟩
 have hn0:(0:ℝ) < n:=by
  have:1≤ n:=A19 (A03 _ _) hn
  exact_mod_cast this
 have h1:C/γ<(n:ℝ)^(1/12:ℝ):=hN n (A19 (A07 _ _) hn)
 have h2:(n:ℝ)^(-(1/4):ℝ)=(n:ℝ)^(1/12:ℝ)*(n:ℝ)^(-(1/3):ℝ):=by
  rw [← A21 hn0];norm_num
 rw [h2,← A93]
 refine mul_lt_mul_of_pos_right ?_ (B84 hn0 _)
 rw [B77 hγ] at h1
 linarith
lemma ba6 (hp:S_p) (ht:bk0) (ho:ai2):cd1:=by
 obtain ⟨C,N₁,h₁⟩:=hp
 obtain ⟨γ,hγ,N₂,h₂⟩:=ht
 obtain ⟨N₃,h₃⟩:=ck0 γ C hγ
 refine ⟨max 10 (max N₁ (max N₂ N₃)),fun n hn=>?_⟩
 simp only [ge_iff_le,A45] at hn
 obtain ⟨h10,hn1,hn2,hn3⟩:=hn
 have hlt:q1 (ct5 n) < rho (mid n-1) (ct5 n):=by
  rw [← ho n (by omega)]
  exact lt_of_le_of_lt (h₁ n hn1) (B18 (h₃ n hn3) (h₂ n hn2))
 have hc:mid n∈ Finset.Icc 1 n:=Finset.mem_Icc.mpr (by unfold mid;omega)
 have hcard:(ct5 n).cs7.card=n-1:=by
  simp only [ct5];rw [A24 hc,A86];omega
 have hi:mid n-1∈(Finset.Icc 1 n).erase ((n+3)/2):=by
  simp only [A87,A38,mid];omega
 refine bk5 (by omega) hi (by unfold mid;omega) ?_
 have hPQ:=P_add_Q (n-1) (ct5 n).cs7 (mid n) 0
 simp only [q1,rho,hcard] at hlt
 simp only [ct5] at hlt hPQ
 have hPQ':(P (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:ℝ) +
   Q (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0=2^(n-1+1):=by
  exact_mod_cast hPQ
 have hpow:(0:ℝ)<2^(n-1):=by positivity
 have hQ:(Q (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:ℝ) =
   2*2^(n-1)-P (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:=by
  rw [A54] at hPQ';linarith
 rw [hQ,A54,B77 (by positivity)] at hlt
 have e:((R (mid n-1) (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:ℝ)/2^(n-1)-1)
   * (2^(n-1)*2) =
   2*R (mid n-1) (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0-2*2^(n-1):=by
  field_simp
 rw [e] at hlt
 have:(P (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:ℝ) <
   R (mid n-1) (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:=by linarith
 exact_mod_cast this
lemma aq6 (h:cd1):¬ Conjecture:=by
 obtain ⟨N,hN⟩:=h
 intro hc
 have h1:=hN (max N 10) (A07 _ _)
 have h2:10≤ max N 10:=A03 _ _
 have h3:=hc (max N 10) (by omega) (mid (max N 10)-1)
  (Finset.mem_Icc.mpr (by unfold mid;omega))
 exact absurd h1 (not_lt.mpr h3)
end TwoBasket
end

/- Part: ValueDefs -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open OMA.S_oeis_a391791
def el (S:Finset ℕ) (j:ℕ):ℕ:=Nat.nth (·∈ S) j
def med (S:Finset ℕ):ℝ:=((el S ((S.card-1)/2):ℝ)+el S (S.card/2))/2
def ct4 (n:ℕ) (s:cs8):ℝ:=(n:ℝ)-s.cs7.card
def bal (s:cs8):ℝ:=∑ i∈ s.cs7,rho i s
def U1 (s:cs8):ℝ:=ex s.cs7.card (B5 fun h=>1 - |ct1 s h|)
def Lam (s:cs8):ℝ :=
 ∑ i∈ s.cs7,|(i:ℝ)-med s.cs7| * (1-Real.sign ((i:ℝ)-med s.cs7)*rho i s)
def ct9 (s:cs8):ℝ:=∑ i∈ s.cs7,|(i:ℝ)-med s.cs7|
def ent (q:ℝ):ℝ:=Real.binEntropy ((1+q)/2)
def cb0:Prop:=∀ (n:ℕ) (s:cs8),s.cs7⊆ Finset.Icc 1 n →
 (s.cs7.filter fun i:ℕ=>(i:ℝ) < med s.cs7).card =
  (s.cs7.filter fun i:ℕ=>med s.cs7<(i:ℝ)).card ∧
 (s.cs7.Nonempty → |med s.cs7-((n:ℝ)+1)/2| ≤ ct4 n s/2)
def bd8:Prop:=∀ s:cs8,
 value s=(s.lead:ℝ)*q1 s+med s.cs7*bal s+ct9 s-Lam s ∧
 U1 s^2/4-U1 s≤ Lam s ∧
 bal s=ex s.cs7.card (B5 (ct1 s)) ∧
 bal s=ex s.cs7.card (fun h=>win (run s h)*(h.map sg).sum) ∧
 Lam s=ex s.cs7.card (B5 fun h => |(used s h:ℝ)-med s.cs7| *
  (1-Real.sign ((used s h:ℝ)-med s.cs7)*ct1 s h))
def bd9:Prop:=∀ s:cs8,|bal s| ≤ √(4*ent (q1 s)*(1+U1 s))
def bd4:Prop:=∃ C γ:ℝ,0 < γ∧ ∀ (n J:ℕ) (s:cs8),s.cs7⊆ Finset.Icc 1 n →
 ct4 n s≤ n/4→ Even J→(J:ℝ)≤ n/4 →
 ct9 s+γ*n*√J-C*J*(J+ct4 n s)-C*√n*(J+ct4 n s+√n)≤ value s
def au0:Prop:=∃ C:ℝ,∀ (n:ℕ) (s:cs8),1≤ n→ s.cs7⊆ Finset.Icc 1 n →
 ct4 n s≤(n:ℝ)^(5/6:ℝ) →
 Lam s≤ C*(n:ℝ)^(4/3:ℝ)∧ U1 s≤ C*(n:ℝ)^(2/3:ℝ) ∧
 |bal s| ≤ C*(n:ℝ)^(1/3:ℝ) ∧
 |(s.lead:ℝ)| * (1 - |q1 s|)≤ C*(n:ℝ)^(4/3:ℝ) ∧
 (C*(n:ℝ)^(4/3:ℝ) ≤ |(s.lead:ℝ)| → 1/2≤ Real.sign (s.lead:ℝ)*q1 s)
end TwoBasket
end

/- Part: Floor -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open OMA.S_oeis_a391791 (U best P Q R K5 P_add_Q)
namespace Floor
def R7 (r:ℕ) (a:ℤ):ℝ :=
 ∑ k∈ Finset.range (r+1),if a+1≤(k:ℤ) then (r.choose k:ℝ) else 0
def ai0 (r:ℕ) (a:ℤ):ℝ :=
 if 0≤ a then (r.choose a.toNat:ℝ)/2^r else 0
lemma bp9 (r:ℕ) (a:ℤ):R7 (r+1) a=R7 r (a-1)+R7 r a:=by
 have h2:R7 r a=∑ k∈ Finset.range (r+1+1),
   if a+1≤(k:ℤ) then (r.choose k:ℝ) else 0:=by
  rw [B03,Nat.choose_succ_self];simp [R7]
 rw [h2,A95,R7,A95,R7,← add_assoc,
  ← A96]
 congr 1
 ·apply A42 rfl
  intro k _
  rw [Nat.choose_succ_succ]
  push_cast
  by_cases h:a≤(k:ℤ)
  ·rw [A09 (by omega),A09 (by omega),A09 (by omega)]
  ·rw [A08 (by omega),A08 (by omega),A08 (by omega)];simp
 ·simp
lemma bp5 (r:ℕ):Antitone (R7 r):=fun a b hab =>
 A68 fun k _=>by
  split_ifs
  ·exact A12
  ·omega
  ·positivity
  ·exact A12
end Floor
open Floor
def L (r:ℕ) (a:ℤ):ℝ:=2*(R7 r a/2^r)-1
lemma bq6 (r:ℕ) (a:ℤ):L (r+1) a=(L r (a-1)+L r a)/2:=by
 simp only [L,bp9,A54];field_simp;ring
lemma bj8 {r:ℕ} {a:ℤ} (h:(r:ℤ)≤ a):L r a=-1:=by
 have:R7 r a=0:=B04 fun k hk=>by
  rw [A36] at hk;rw [A08 (by omega)]
 simp [L,this]
lemma bd6 {r:ℕ} {a:ℤ} (h:a≤ -1):L r a=1:=by
 have:R7 r a=2^r:=by
  have:=Nat.sum_range_choose r
  rw [R7,A42 rfl fun k _=>A09 (by omega)]
  exact_mod_cast this
 rw [L,this,div_self (by positivity)];norm_num
lemma bf4 (r:ℕ):Antitone (L r):=fun a b hab=>by
 have:=bp5 r hab
 unfold L;gcongr
lemma au7 (r:ℕ) (a:ℤ):L r a≤1:=by
 rw [← bd6 (r:=r) (A69 a (-1))]
 exact bf4 r (A80 _ _)
lemma by5 (r:ℕ) (a:ℤ):L r (a-1)=L r a+2*ai0 r a:=by
 have h:R7 r (a-1)=R7 r a+if 0≤ a then (r.choose a.toNat:ℝ) else 0:=by
  rw [← sub_eq_iff_eq_add',R7,R7,← A81]
  split_ifs with h0
  ·obtain ⟨j,rfl⟩:=Int.eq_ofNat_of_zero_le h0
   rw [A42 rfl (g:=fun k=>if k=j then (r.choose j:ℝ) else 0)]
   ·rw [Finset.sum_ite_eq']
    split_ifs with hj
    ·simp
    ·rw [A36] at hj
     simp [Nat.choose_eq_zero_of_lt (show r < j by omega)]
   ·intro k _
    rcases B11 k j with h | h | h
    ·rw [A08 (by omega),A08 (by omega),A08 (by omega)];simp
    ·subst h;simp
    ·rw [A09 (by omega),A09 (by omega),A08 (by omega)];simp
  ·exact B04 fun k _=>by rw [A09 (by omega),A09 (by omega),sub_self]
 unfold L ai0
 rw [h];split_ifs <;> ring
lemma as1 (r:ℕ) (a:ℤ):L r (r-1-a)=-L r a:=by
 induction r generalizing a with
 | zero =>
   rcases C15 0 a with h | h
   ·rw [bj8 (a:=a) (by simpa using h),bd6 (by push_cast;omega)];norm_num
   ·rw [bd6 (a:=a) (by omega),bj8 (by push_cast;omega)]
 | succ r ih =>
   rw [bq6,bq6]
   have h1:=ih a
   have h2:=ih (a-1)
   rw [show ((r+1:ℕ):ℤ)-1-a-1=r-1-a by push_cast;ring,
    show ((r+1:ℕ):ℤ)-1-a=r-1-(a-1) by push_cast;ring,h1,h2]
   ring
namespace Floor
def leader (s:cs8) (ct8:Bool) (h:A8):Bool :=
 if 0<(run s h).lead then true else if (run s h).lead<0 then false else h.headD ct8
def D9 (s:cs8) (ct8:Bool):A8→ Prop
 | []=>False
 | b :: t=>b=leader s ct8 t
def aq2 (s:cs8) (ct8:Bool) (a:ℕ) (h:A8):Prop :=
 h≠ []∧ ¬ ct7 s a h∧(D9 s ct8 h∨ ct6 s a h=s.cs7.card-h.length)
def M7 (s:cs8) (ct8:Bool) (a:ℕ):A8→ Prop
 | []=>False
 | b :: t=>M7 s ct8 a t∨ aq2 s ct8 a (b :: t)
def D5 (s:cs8) (ct8:Bool) (a:ℕ):A8→ Prop
 | []=>False
 | b :: t=>¬ M7 s ct8 a t∧ aq2 s ct8 a (b :: t)
open Classical in
def K4 (s:cs8) (ct8:Bool) (a:ℕ):A8→ ℤ
 | []=>a
 | b :: t=>if ct7 s a (b :: t)∧ D9 s ct8 (b :: t) then K4 s ct8 a t-1
   else K4 s ct8 a t
open Classical in
def E5 (s:cs8) (ct8:Bool) (a:ℕ) (h:A8):ℝ :=
 L (s.cs7.card-h.length)
  (if D9 s ct8 h then K4 s ct8 a h-1 else K4 s ct8 a h)
open Classical in
def J6 (s:cs8) (ct8:Bool) (a:ℕ) (f:A8→ ℝ):ℝ :=
 ex s.cs7.card (B5 fun h=>if D5 s ct8 a h then f h else 0)
end Floor
def co6:Prop:=∀ (s:cs8) (ct8:Bool) (a:ℕ),a+1≤ s.cs7.card →
 (∀ h,D5 s ct8 a h→ ¬ ct7 s a h) ∧
 (∀ h:A8,h.length=s.cs7.card→ ∃! h',h' <:+ h∧ h'≠ []∧ D5 s ct8 a h') ∧
 J6 s ct8 a (ct1 s)≤ token s a ∧
 L s.cs7.card a-J6 s ct8 a (fun h=>max (E5 s ct8 a h-ct1 s h) 0) ≤
  J6 s ct8 a (ct1 s) ∧
 (∀ h:A8,h.length≤ s.cs7.card→ D5 s ct8 a h→ ¬ D9 s ct8 h →
  E5 s ct8 a h=-1∧ E5 s ct8 a h≤ ct1 s h)
namespace Floor
def rest (f:A8→ ℝ):ℕ→ A8→ ℝ
 | 0,_=>0
 | m+1,t=>avg fun b=>f (b :: t)+rest f m (b :: t)
lemma ab5 (f:A8→ ℝ) (m:ℕ) (t:A8) :
  A9 m t (B5 f)=B5 f t+rest f m t:=by
 induction m generalizing t with
 | zero=>simp [A9,rest]
 | succ m ih=>simp only [A9,rest,ih,B5,avg];ring
lemma ad4 (f:A8→ ℝ) (n:ℕ):ex n (B5 f)=rest f n []:=by
 rw [ex,ab5];simp [B5]
lemma az7 {f g:A8→ ℝ} (h:∀ t,f t≤ g t) (m:ℕ) (t:A8) :
  rest f m t≤ rest g m t:=by
 induction m generalizing t with
 | zero=>exact A12
 | succ m ih =>
   exact OMA.B8.M4 fun b=>A37 (h _) (ih _)
lemma ck1 (f g:A8→ ℝ) (m:ℕ) (t:A8) :
  rest (fun h=>f h-g h) m t=rest f m t-rest g m t:=by
 induction m generalizing t with
 | zero=>simp [rest]
 | succ m ih=>simp only [rest,ih,avg];ring
lemma G7 {s:cs8} (b:Bool) (hs:0 < s.cs7.card):ct3 s b∈ s.cs7:=by
 obtain ⟨k,hk⟩:∃ k,s.cs7.card=k+1:=⟨s.cs7.card-1,by omega⟩
 have h:=K5 k s.cs7 s.x s.y (Finset.card_pos.mp hs)
 unfold ct3
 rw [hk]
 cases b
 ·exact h.2.1
 ·exact h.1.1
lemma S5 (s:cs8) (b:Bool) (c:ℕ):(s.put b c).cs7=s.cs7.erase c:=by
 cases b <;> rfl
lemma ac0 (s:cs8):∀ h:A8,h.length≤ s.cs7.card →
  (run s h).cs7.card=s.cs7.card-h.length
 | [],_=>rfl
 | b :: t,h=>by
   simp only [A02] at h
   have ih:=ac0 s t (by omega)
   rw [run,S5,A24 (G7 b (by omega)),ih,A02]
   omega
lemma top_zero (S:Finset ℕ):top 0 S=∅:=by simp [top]
lemma cj4 {S:Finset ℕ} {a:ℕ} (h:S.card≤ a):top a S=S:=by
 refine Finset.filter_true_of_mem fun i hi=>B18 (B53 ?_) h
 exact (Finset.filter_ssubset).mpr ⟨i,hi,lt_irrefl i⟩
lemma aw6 {s:cs8} {a:ℕ} {b:Bool} {t:A8} (h:ct7 s a (b :: t)) :
  0 < ct6 s a t:=by
 rcases B01 (ct6 s a t) with h0 | h0
 ·simp [ct7,h0,top_zero] at h
 ·exact h0
lemma ap2 {s:cs8} {a:ℕ} {b:Bool} {t:A8} (h:ct7 s a (b :: t)) :
  ct6 s a (b :: t)=ct6 s a t-1:=A09 h
lemma av9 {s:cs8} {a:ℕ} {b:Bool} {t:A8} (h:¬ ct7 s a (b :: t)) :
  ct6 s a (b :: t)=ct6 s a t:=A08 h
lemma as5 {s:cs8} {a:ℕ} (ha:a≤ s.cs7.card):∀ h:A8,
  h.length≤ s.cs7.card→ ct6 s a h≤ s.cs7.card-h.length
 | [],_=>ha
 | b :: t,h=>by
   simp only [A02] at h ⊢
   have ih:=as5 ha t (by omega)
   by_cases hacc:ct7 s a (b :: t)
   ·rw [ap2 hacc];omega
   ·rw [av9 hacc]
    by_contra hlt
    apply hacc
    have hc:=ac0 s t (by omega)
    show _∈ top _ _
    rw [cj4 (by omega)]
    exact G7 b (by omega)
lemma cj8 {s:cs8} {ct8:Bool} {a:ℕ} (ha:a+1≤ s.cs7.card):∀ h:A8,
  h.length≤ s.cs7.card→ ¬ M7 s ct8 a h→ ct6 s a h+1≤ s.cs7.card-h.length
 | [],_,_=>ha
 | b :: t,h,hs=>by
   have hq:=as5 (by omega:a≤ s.cs7.card) (b :: t) h
   simp only [M7,not_or] at hs
   have ih:=cj8 ha t (by simp at h;omega) hs.1
   by_cases hacc:ct7 s a (b :: t)
   ·have:=aw6 hacc
    rw [ap2 hacc];simp only [A02] at h ⊢;omega
   ·have:ct6 s a (b :: t)≠ s.cs7.card-(b :: t).length:=fun he =>
     hs.2 ⟨by simp,hacc,Or.inr he⟩
    omega
lemma by2 {s:cs8} {ct8:Bool} {a:ℕ} {h' h:A8} (hs:h' <:+ h)
  (hh:M7 s ct8 a h'):M7 s ct8 a h:=by
 induction h with
 | nil=>rwa [List.suffix_nil.mp hs] at hh
 | cons b t ih =>
   rcases List.suffix_cons_iff.mp hs with rfl | h1
   ·exact hh
   ·exact Or.inl (ih h1)
lemma bb5 {s:cs8} {ct8:Bool} {a:ℕ} {h:A8} (hh:D5 s ct8 a h) :
  M7 s ct8 a h:=by
 cases h with
 | nil=>exact hh
 | cons b t=>exact Or.inr hh.2
lemma ay6 {s:cs8} {ct8:Bool} {a:ℕ}:∀ h:A8,M7 s ct8 a h →
  ∃ h',h' <:+ h∧ D5 s ct8 a h'
 | [],hh=>hh.elim
 | b :: t,hh=>by
   by_cases ht:M7 s ct8 a t
   ·obtain ⟨h',h1,h2⟩:=ay6 t ht
    exact ⟨h',h1.trans (A10 b t),h2⟩
   ·exact ⟨b :: t,List.suffix_refl _,ht,hh.resolve_left ht⟩
lemma an0 {s:cs8} {ct8:Bool} {a:ℕ} {h₁ h₂:A8} (h:h₁ <:+ h₂)
  (h1:D5 s ct8 a h₁) (h2:D5 s ct8 a h₂):h₁=h₂:=by
 cases h₂ with
 | nil=>exact h2.elim
 | cons b t =>
   rcases List.suffix_cons_iff.mp h with h3 | h3
   ·exact h3
   ·exact absurd (by2 h3 (bb5 h1)) h2.1
end Floor
lemma Q6 {s:cs8} {ct8:Bool} {a:ℕ} {h h₁ h₂:A8} (h1:h₁ <:+ h)
  (h2:h₂ <:+ h) (hs1:D5 s ct8 a h₁) (hs2:D5 s ct8 a h₂):h₁=h₂:=by
 rcases A52 h₁.length h₂.length with hl | hl
 ·exact an0 (B06 h1 h2 hl) hs1 hs2
 ·exact (an0 (B06 h2 h1 hl) hs2 hs1).symm
lemma ak2 {s:cs8} {ct8:Bool} {a:ℕ} {h:A8}
  (hs:D5 s ct8 a h):¬ ct7 s a h:=by
 cases h with
 | nil=>exact hs.elim
 | cons b t=>exact hs.2.2.1
lemma ae0 {s:cs8} (ct8:Bool) {a:ℕ} (ha:a+1≤ s.cs7.card)
  {h:A8} (hl:h.length=s.cs7.card) :
  ∃! h',h' <:+ h∧ h'≠ []∧ D5 s ct8 a h':=by
 have hsp:M7 s ct8 a h:=by
  by_contra hn
  have:=cj8 ha h hl.le hn
  omega
 obtain ⟨h',h1,h2⟩:=ay6 h hsp
 refine ⟨h',⟨h1,?_,h2⟩,fun h'' hh=>Q6 hh.1 h1 hh.2.2 h2⟩
 rintro rfl;exact h2
lemma ba4 (H:az6) (s:cs8) (ct8:Bool) {a:ℕ}
  (ha:a+1≤ s.cs7.card):J6 s ct8 a (ct1 s)≤ token s a :=
 H s a (D5 s ct8 a) ha (fun _=>ak2)
  (fun _=>ae0 ct8 ha)
namespace Floor
open Classical in
lemma bn6 {s:cs8} {ct8:Bool} {a:ℕ} (f:A8→ ℝ) (m:ℕ) (t:A8)
  (ht:M7 s ct8 a t) :
  rest (fun h=>if D5 s ct8 a h then f h else 0) m t=0:=by
 induction m generalizing t with
 | zero=>rfl
 | succ m ih =>
   have h1:∀ b,¬ D5 s ct8 a (b :: t):=fun b hb=>hb.1 ht
   simp only [rest,A08 (h1 _),ih (_ :: t) (Or.inl ht),avg];norm_num
open Classical in
lemma by6 {s:cs8} {ct8:Bool} {a:ℕ} (ha:a+1≤ s.cs7.card) (m:ℕ) (t:A8)
  (hm:t.length+m=s.cs7.card) (ht:¬ M7 s ct8 a t) :
  rest (fun h=>if D5 s ct8 a h then E5 s ct8 a h else 0) m t =
   L m (K4 s ct8 a t):=by
 induction m generalizing t with
 | zero=>have:=cj8 ha t (by omega) ht;omega
 | succ m ih =>
   have key:∀ b,(if D5 s ct8 a (b :: t) then E5 s ct8 a (b :: t) else 0) +
     rest (fun h=>if D5 s ct8 a h then E5 s ct8 a h else 0) m (b :: t) =
     L m (if b=leader s ct8 t then K4 s ct8 a t-1 else K4 s ct8 a t):=by
    intro b
    have hlen:s.cs7.card-(b :: t).length=m:=by simp only [A02];omega
    by_cases hb:D5 s ct8 a (b :: t)
    ·have hr:¬ ct7 s a (b :: t):=hb.2.2.1
     have hq:K4 s ct8 a (b :: t)=K4 s ct8 a t:=A08 fun h=>hr h.1
     rw [A09 hb,bn6 _ _ _ (bb5 hb),A70,E5,hlen,hq]
     congr 1
     exact if_congr Iff.rfl rfl rfl
    ·have hn:¬ aq2 s ct8 a (b :: t):=fun h=>hb ⟨ht,h⟩
     rw [A08 hb,A84,ih (b :: t) (by simp only [A02];omega)
      (fun h=>h.elim ht hn),K4]
     congr 1
     by_cases hl:b=leader s ct8 t
     ·have hacc:ct7 s a (b :: t):=by
       by_contra hr;exact hn ⟨by simp,hr,Or.inl hl⟩
      rw [A09 hl,A09 ⟨hacc,hl⟩]
     ·rw [A08 hl,A08 (fun h=>hl h.2)]
   simp only [rest,key,avg,bq6]
   cases leader s ct8 t <;> simp [B39]
end Floor
lemma bk2 (s:cs8) (ct8:Bool) {a:ℕ} (ha:a+1≤ s.cs7.card) :
  J6 s ct8 a (E5 s ct8 a)=L s.cs7.card a:=by
 rw [J6,ad4,by6 ha _ _ (by simp) (by simp [M7])];rfl
lemma ba5 (s:cs8) (ct8:Bool) {a:ℕ} (ha:a+1≤ s.cs7.card) :
  L s.cs7.card a-J6 s ct8 a (fun h=>max (E5 s ct8 a h-ct1 s h) 0) ≤
   J6 s ct8 a (ct1 s):=by
 rw [← bk2 s ct8 ha]
 simp only [J6,ad4]
 rw [← ck1]
 apply az7
 intro t
 split_ifs
 ·linarith [A07 (E5 s ct8 a t-ct1 s t) 0]
 ·simp
lemma aj8 (s:cs8) (ct8:Bool) (a:ℕ):∀ h:A8,
  (ct6 s a h:ℤ)≤ K4 s ct8 a h
 | []=>A12
 | b :: t=>by
   have ih:=aj8 s ct8 a t
   by_cases hacc:ct7 s a (b :: t)
   ·have:=aw6 hacc
    rw [ap2 hacc,K4]
    split_ifs <;> omega
   ·rw [av9 hacc,K4,A08 (fun h=>hacc h.1)];exact ih
lemma ae8 {s:cs8} {ct8:Bool} {a:ℕ} {h:A8} (hs:D5 s ct8 a h)
  (hl:¬ D9 s ct8 h):E5 s ct8 a h=-1:=by
 cases h with
 | nil=>exact hs.elim
 | cons b t =>
   have hq:=hs.2.2.2.resolve_left hl
   rw [E5,A08 hl,bj8]
   rw [← hq];exact aj8 s ct8 a _
namespace Floor
lemma O5 (s:cs8) : |q1 s| ≤ 1:=by
 have h:(P s.cs7.card s.cs7 s.x s.y:ℝ)+Q s.cs7.card s.cs7 s.x s.y
   = 2^(s.cs7.card+1):=by exact_mod_cast P_add_Q s.cs7.card s.cs7 s.x s.y
 have hP:(0:ℝ)≤ P s.cs7.card s.cs7 s.x s.y:=A04 _
 have hQ:(0:ℝ)≤ Q s.cs7.card s.cs7 s.x s.y:=A04 _
 rw [q1,abs_div,A75 (by positivity:(0:ℝ)<2^(s.cs7.card+1)),
  B26 (by positivity),A44]
 constructor <;> linarith
lemma X0 (s:cs8) (h:A8) : |ct1 s h| ≤ 1:=by
 cases h with
 | nil=>simp [ct1]
 | cons b t=>cases b <;> simpa [ct1,sg] using O5 _
end Floor
lemma floor (H:az6):co6:=fun s ct8 _ ha =>
 ⟨fun _=>ak2,fun _=>ae0 ct8 ha,
  ba4 H s ct8 ha,ba5 s ct8 ha,fun h _ hs hl =>
   ⟨ae8 hs hl,(ae8 hs hl).le.trans (neg_le_of_abs_le (X0 s h))⟩⟩
namespace Floor
lemma H7 (s:cs8) (t:A8):∀ u:A8,run s (u ++ t)=run (run s t) u
 | []=>rfl
 | b :: u=>by simp only [A28,run,H7 s t u]
lemma av0 (s:cs8) (ct8:Bool) (t u:A8) :
  leader s ct8 (u ++ t)=leader (run s t) (leader s ct8 t) u:=by
 cases u with
 | nil=>simp only [List.nil_append,leader,run,List.headD_nil];split_ifs <;> rfl
 | cons b u=>rw [leader,leader,H7];rfl
open Classical in
def C7 (s:cs8) (ct8:Bool):A8→ ℕ
 | []=>0
 | b :: t=>C7 s ct8 t+if D9 s ct8 (b :: t) then 1 else 0
open Classical in
def M5 (s:cs8) (ct8:Bool):A8→ ℕ
 | []=>0
 | b :: t=>M5 s ct8 t+if D9 s ct8 (b :: t) then 0 else 1
lemma Y8 (s:cs8) (ct8:Bool):∀ h:A8,
  C7 s ct8 h+M5 s ct8 h=h.length
 | []=>rfl
 | b :: t=>by
   have:=Y8 s ct8 t
   simp only [C7,M5,A02]
   split_ifs <;> omega
end Floor
lemma ay3 {s:cs8} {ct8:Bool} {a:ℕ}:∀ h:A8,¬ M7 s ct8 a h →
  K4 s ct8 a h=a-C7 s ct8 h
 | [],_=>by simp [K4,C7]
 | b :: t,hs=>by
   simp only [M7,not_or] at hs
   have ih:=ay3 t hs.1
   rw [K4,C7,ih]
   by_cases hl:D9 s ct8 (b :: t)
   ·have hacc:ct7 s a (b :: t):=by
     by_contra hr;exact hs.2 ⟨by simp,hr,Or.inl hl⟩
    rw [A09 ⟨hacc,hl⟩,A09 hl];push_cast;ring
   ·rw [A08 (fun h=>hl h.2),A08 hl];push_cast;ring
lemma an9 {s:cs8} {ct8:Bool} {a:ℕ} {h:A8} (hs:D5 s ct8 a h) :
  E5 s ct8 a h=L (s.cs7.card-h.length) (a-C7 s ct8 h):=by
 cases h with
 | nil=>exact hs.elim
 | cons b t =>
   have hr:¬ ct7 s a (b :: t):=hs.2.2.1
   have hq:K4 s ct8 a (b :: t)=K4 s ct8 a t:=A08 fun h=>hr h.1
   rw [E5,hq,ay3 t hs.1,C7]
   split_ifs
   ·congr 1;push_cast;ring
   ·simp
lemma am9 (s:cs8) (ct8:Bool) (a:ℤ) {h:A8} (hl:h.length≤ s.cs7.card) :
  ((s.cs7.card-h.length:ℕ):ℝ)/2-((a-C7 s ct8 h:ℤ):ℝ) =
   ((s.cs7.card:ℝ)/2-a) +
    ((C7 s ct8 h:ℝ)-M5 s ct8 h)/2:=by
 have h1:(C7 s ct8 h:ℝ)+M5 s ct8 h=h.length:=by
  exact_mod_cast Y8 s ct8 h
 rw [A43 hl,← h1];push_cast;ring
namespace Floor
def D7 (r:ℕ):ℝ:=√(2/(Real.pi*r))
lemma ao6 (n:ℕ) :
  2/(Real.pi*(2*n+1))≤((n.centralBinom:ℝ)/4^n)^2 ∧
  ((n.centralBinom:ℝ)/4^n)^2*(2*n)≤2/Real.pi:=by
 have hpi:=C26
 have hW:=Real.Wallis.W_eq_factorial_ratio n
 have h1:=Real.Wallis.W_le n
 have h2:=Real.Wallis.le_W n
 have hc:(n.centralBinom:ℝ)*((n.factorial:ℝ)*n.factorial)=(2*n).factorial:=by
  have:=Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega,← B24,A93] at this
  exact_mod_cast this
 have hcb:(0:ℝ) < n.centralBinom:=by exact_mod_cast Nat.centralBinom_pos n
 have hf:(0:ℝ) < n.factorial:=by positivity
 set p:=(n.centralBinom:ℝ)/4^n with hp
 have hpp:0 < p:=by positivity
 have hWp:Real.Wallis.W n*(p^2*(2*n+1))=1:=by
  rw [hW,← hc,hp,show (2:ℝ)^(4*n)=4^n*4^n by
   rw [← B43,B81];norm_num]
  field_simp
 have hn:(0:ℝ)≤ n:=A04 n
 have hq:0 < p^2*(2*n+1):=by positivity
 constructor
 ·have:=A01 h1 hq.le
  rw [hWp] at this
  rw [A17 (by positivity)]
  nlinarith
 ·have:=A01 h2 hq.le
  rw [hWp] at this
  rw [A18 hpi]
  have h3:((2:ℝ)*n+1)/(2*n+2)*(Real.pi/2)*(p^2*(2*n+1)) =
    (p^2*Real.pi)*((2*n+1)^2/(2*(2*n+2))):=by field_simp
  rw [h3] at this
  have h4:(n:ℝ)≤(2*n+1)^2/(2*(2*n+2)):=by
   rw [A18 (by positivity)];nlinarith
  have:=A00 h4 (by positivity:0≤ p^2*Real.pi)
  nlinarith
lemma bf6 (r:ℕ):((r.choose (r/2):ℕ):ℝ)/2^r =
  (((r+1)/2).centralBinom:ℝ)/4^((r+1)/2):=by
 rcases Nat.even_or_odd' r with ⟨n,rfl | rfl⟩
 ·rw [show 2*n/2=n by omega,show (2*n+1)/2=n by omega,
   B24,B81];norm_num
 ·rw [show (2*n+1)/2=n by omega,show (2*n+1+1)/2=n+1 by omega,
   B24,show 2*(n+1)=2*n+1+1 by ring,
   Nat.choose_succ_succ,Nat.choose_symm_half,A54,B81,A54]
  push_cast;norm_num;field_simp;ring
lemma U5 (r:ℕ):0≤ D7 r:=A66 _
lemma bg0 {r:ℕ} (hr:0 < r):((r.choose (r/2):ℕ):ℝ)/2^r≤ D7 r:=by
 have hpi:=C26
 have hr':(0:ℝ) < r:=by exact_mod_cast hr
 rw [bf6]
 apply A62
 have h:=(ao6 ((r+1)/2)).2
 have hm:(r:ℝ)≤2*((r+1)/2:ℕ):=by exact_mod_cast (by omega:r≤2*((r+1)/2))
 rw [← div_div,A18 hr']
 exact (A00 hm (by positivity)).trans h
lemma cb3 {r:ℕ} (hr:0 < r) :
    D7 r*(1-2/r)≤((r.choose (r/2):ℕ):ℝ)/2^r:=by
  have hpi:=C26
  have hr':(0:ℝ) < r:=by exact_mod_cast hr
  rcases C15 (1-2/(r:ℝ)) 0 with h0 | h0
  · exact (A57 (U5 r) h0).trans (by positivity)
  rw [bf6]
  apply le_of_sq_le_sq _ (by positivity)
  refine A19 ?_ (ao6 ((r+1)/2)).1
  have hm:(2:ℝ)*((r+1)/2:ℕ)+1≤ r+2:=by
    exact_mod_cast (by omega:2*((r+1)/2)+1≤ r+2)
  have h1:2/(Real.pi*(r+2))≤2/(Real.pi*(2*((r+1)/2:ℕ)+1)):=by gcongr
  refine A19 ?_ h1
  rw [B43,D7,A78 (by positivity)]
  have h2:(1-2/(r:ℝ))^2≤1-2/r:=by
    have:0<2/(r:ℝ):=by positivity
    nlinarith
  have h3:1-2/(r:ℝ)≤ r/(r+2):=by
    rw [A18 (by positivity)]
    have:(1-2/(r:ℝ))*(r+2)=r-4/r:=by field_simp;ring
    rw [this];have:0<4/(r:ℝ):=by positivity
    linarith
  calc 2/(Real.pi*r)*(1-2/(r:ℝ))^2≤2/(Real.pi*r)*(r/(r+2)):=by
        gcongr;exact h2.trans h3
    _=2/(Real.pi*(r+2)):=by field_simp
lemma ax7 {r:ℕ} (hr:0 < r):∀ j k:ℕ,k+j=r/2 →
  (r.choose (r/2):ℝ)*(1-2*((r:ℝ)/2-k)^2/r)≤ r.choose k
 | 0,k,hk=>by
   have hr':(0:ℝ) < r:=by exact_mod_cast hr
   obtain rfl:k=r/2:=by omega
   refine A97 (by positivity) ?_
   have:0≤2*((r:ℝ)/2-(r/2:ℕ))^2/r:=by positivity
   linarith
 | j+1,k,hk=>by
   have hr':(0:ℝ) < r:=by exact_mod_cast hr
   have ih:=ax7 hr j (k+1) (by omega)
   have hkr:(2:ℝ)*k+2≤ r:=by exact_mod_cast (by omega:2*k+2≤ r)
   have hrec:(r.choose (k+1):ℝ)*(k+1)=r.choose k*(r-k):=by
    have:=Nat.choose_succ_right_eq r k
    rw [← A43 (by omega)];exact_mod_cast this
   have hmax:(r.choose (k+1):ℝ)≤ r.choose (r/2):=by
    exact_mod_cast Nat.choose_le_middle (k+1) r
   set c:=(r.choose (r/2):ℝ)
   set d:=(r.choose (k+1):ℝ)
   set e:=(r.choose k:ℝ)
   have hd:0≤ d:=A04 _
   have hk0:(0:ℝ)≤ k:=A04 _
   have h1:d-e≤ c*((2*(r-2*k-1))/r):=by
    have h2:d-e=d*((r-2*k-1)/(r-k)):=by
     have:(r:ℝ)-k≠0:=by linarith
     field_simp;linarith
    have h3:((r:ℝ)-2*k-1)/(r-k)≤(2*(r-2*k-1))/r:=by
     rw [A58 (by linarith) hr']
     nlinarith
    rw [h2]
    exact A76 hmax h3 (B60 (by linarith) (by linarith)) (hd.trans hmax)
   have h4:c*(1-2*((r:ℝ)/2-k)^2/r) =
     c*(1-2*((r:ℝ)/2-(k+1:ℕ))^2/r)-c*((2*(r-2*k-1))/r):=by
    push_cast;field_simp;ring
   rw [h4];linarith
lemma bh6 {r:ℕ} (hr:0 < r) (a:ℤ):ai0 r a≤ D7 r:=by
 unfold ai0
 split_ifs
 ·refine A19 ?_ (bg0 hr)
  gcongr
  exact_mod_cast Nat.choose_le_middle _ _
 ·exact U5 r
lemma bg7 {r:ℕ} (hr:0 < r) {a:ℤ} (ha:2*a≤ r) :
  D7 r*(1-2*(1+((r:ℝ)/2-a)^2)/r)≤ ai0 r a:=by
 have hr':(1:ℝ)≤ r:=by exact_mod_cast hr
 have hr0:(0:ℝ) < r:=by linarith
 unfold ai0
 split_ifs with h0
 ·obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le h0
  have h1:=ax7 hr (r/2-k) k (by omega)
  have h2:=cb3 hr
  have h3:=bg0 hr
  simp only [Int.toNat_natCast,Int.cast_natCast]
  have h4:((r.choose (r/2):ℕ):ℝ)/2^r*(1-2*((r:ℝ)/2-k)^2/r) ≤
    (r.choose k:ℝ)/2^r:=by
   rw [A50];gcongr
  set u:=2*((r:ℝ)/2-k)^2/r with hu
  have hu0:0≤ u:=by positivity
  have h5:1-2*(1+((r:ℝ)/2-k)^2)/r=(1-2/r)-u:=by rw [hu];ring
  rw [h5]
  nlinarith [A01 h3 hu0]
 ·apply A57 (U5 r)
  have ha':(a:ℝ)≤0:=by exact_mod_cast (by omega:a≤0)
  rw [sub_nonpos,A18 hr0]
  nlinarith [A35 ((r:ℝ)-2)]
lemma bt8 {r:ℕ} {a:ℤ} (h:(r:ℤ)-2*a=1):L r a=0:=by
 have:=as1 r a
 rw [show (r:ℤ)-1-a=a by omega] at this
 linarith
lemma bl5 {r:ℕ} {a:ℤ} (h:(r:ℤ)-2*a=2):L r a=ai0 r (a+1):=by
 have h1:=as1 r a
 have h2:=by5 r (a+1)
 rw [show (r:ℤ)-1-a=a+1 by omega] at h1
 rw [B85] at h2
 linarith
lemma upper_aux {r:ℕ} (hr:0 < r):∀ (j:ℕ) (a:ℤ),
  ((r:ℤ)-2*a=1+2*j∨(r:ℤ)-2*a=2+2*j) →
  L r a≤2*D7 r*((r:ℝ)/2-a-1/2)
 | 0,a,h=>by
   rcases h with h | h
   ·rw [bt8 (by simpa using h)]
    have:(r:ℝ)-2*a=1:=by exact_mod_cast (by simpa using h:(r:ℤ)-2*a=1)
    rw [show (r:ℝ)/2-a-1/2=0 by linarith,A85]
   ·rw [bl5 (by simpa using h)]
    have:(r:ℝ)-2*a=2:=by exact_mod_cast (by simpa using h:(r:ℤ)-2*a=2)
    rw [show (r:ℝ)/2-a-1/2=1/2 by linarith]
    linarith [bh6 hr (a+1)]
 | j+1,a,h=>by
   have ih:=upper_aux hr j (a+1) (by push_cast at h;omega)
   have h1:=by5 r (a+1)
   rw [B85] at h1
   have h2:=bh6 hr (a+1)
   push_cast at ih
   rw [h1];linarith
lemma lower_aux {r:ℕ} (hr:0 < r):∀ (j:ℕ) (a:ℤ),
  ((r:ℤ)-2*a=1+2*j∨(r:ℤ)-2*a=2+2*j) →
  2*D7 r*((r:ℝ)/2-a-1/2)
   - D7 r*(4*(((r:ℝ)/2-a)^3+1)/r)≤ L r a
 | 0,a,h=>by
   have hr':(0:ℝ) < r:=by exact_mod_cast hr
   have hc:=U5 r
   rcases h with h | h
   ·rw [bt8 (by simpa using h)]
    have:(r:ℝ)-2*a=1:=by exact_mod_cast (by simpa using h:(r:ℤ)-2*a=1)
    rw [show (r:ℝ)/2-a=1/2 by linarith]
    have:0≤ D7 r*(4*((1/2:ℝ)^3+1)/r):=by positivity
    linarith
   ·rw [bl5 (by simpa using h)]
    have h0:(r:ℝ)-2*a=2:=by exact_mod_cast (by simpa using h:(r:ℤ)-2*a=2)
    have h1:=bg7 hr (a:=a+1) (by omega)
    push_cast at h1
    rw [show (r:ℝ)/2-(a+1)=0 by linarith] at h1
    rw [show (r:ℝ)/2-a=1 by linarith]
    have h2:D7 r*(1-2*(1+(0:ℝ)^2)/r) -
      (2*D7 r*(1-1/2)-D7 r*(4*((1:ℝ)^3+1)/r)) =
      D7 r*(6/r):=by ring
    have:0≤ D7 r*(6/r):=by positivity
    linarith
 | j+1,a,h=>by
   have hr':(0:ℝ) < r:=by exact_mod_cast hr
   have hc:=U5 r
   have ih:=lower_aux hr j (a+1) (by push_cast at h;omega)
   have h1:=by5 r (a+1)
   rw [B85] at h1
   have h2:=bg7 hr (a:=a+1) (by push_cast at h;omega)
   have h3:(0:ℝ)≤(r:ℝ)/2-(a+1):=by
    have:(0:ℝ)≤(r:ℝ)-2*(a+1):=by
     exact_mod_cast (by push_cast at h;omega:(0:ℤ)≤(r:ℤ)-2*(a+1))
    linarith
   push_cast at ih h2
   rw [h1]
   obtain ⟨o,ho⟩:∃ o:ℝ,o=(r:ℝ)/2-(a+1):=⟨_,rfl⟩
   rw [← ho] at ih h2 h3
   rw [show (r:ℝ)/2-a=o+1 by linarith]
   have h4:(2*D7 r*(o-1/2)-D7 r*(4*(o^3+1)/r)) +
     2*(D7 r*(1-2*(1+o^2)/r)) -
     (2*D7 r*(o+1-1/2)-D7 r*(4*((o+1)^3+1)/r)) =
     D7 r*((8*o^2+12*o)/r):=by ring
   have:0≤ D7 r*((8*o^2+12*o)/r):=by positivity
   linarith
lemma aj1 {r:ℕ} {a:ℤ} (h:(1:ℝ)/2≤(r:ℝ)/2-a) :
  ∃ j:ℕ,(r:ℤ)-2*a=1+2*j∨(r:ℤ)-2*a=2+2*j:=by
 have:(1:ℤ)≤ r-2*a:=by
  have:(1:ℝ)≤(r:ℝ)-2*a:=by linarith
  exact_mod_cast this
 exact ⟨(((r:ℤ)-2*a-1)/2).toNat,by omega⟩
lemma ad6 (r:ℕ):2*D7 r=2*√(2/Real.pi)/√r:=by
 rw [D7,← div_div,Real.sqrt_div (by positivity)];ring
lemma Y1:√(2/Real.pi)≤1:=by
 rw [Real.sqrt_le_left A71,one_pow,B26 C26];exact Real.two_le_pi
end Floor
lemma at9 {r:ℕ} {a:ℤ} (h:(1:ℝ)/2≤(r:ℝ)/2-a):0≤ L r a:=by
 obtain ⟨j,hj⟩:=aj1 h
 have h1:=as1 r a
 have h2:=bf4 r (show a≤ r-1-a by omega)
 linarith
lemma al0 {r:ℕ} (hr:1≤ r) {a:ℤ} (h:(r:ℝ)/2-a≤1/2) :
  2*√(2/Real.pi)/√r*((r:ℝ)/2-a-1/2)≤ L r a:=by
 have h1:=as1 r a
 obtain ⟨j,hj⟩:=aj1 (r:=r) (a:=r-1-a) (by push_cast;linarith)
 have h2:=upper_aux hr j _ hj
 rw [h1] at h2
 push_cast at h2
 rw [← ad6]
 linarith
lemma bn4 {r:ℕ} (hr:1≤ r) {a:ℤ} (h:1/2≤(r:ℝ)/2-a) :
  L r a≤2*√(2/Real.pi)/√r*((r:ℝ)/2-a-1/2):=by
 obtain ⟨j,hj⟩:=aj1 h
 rw [← ad6]
 exact upper_aux hr j _ hj
lemma bt2 {r:ℕ} (hr:1≤ r) (a:ℤ) :
  |L r a| ≤ 2*(|(r:ℝ)/2-a| + 1)/√r:=by
 have hs:0 < √(r:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hr)
 have hc:=Y1
 have hc0:=A66 (2/Real.pi)
 have key : |L r a| ≤ 2*√(2/Real.pi)/√r * |(r:ℝ)/2-a-1/2| := by
  rcases A52 (1/2) ((r:ℝ)/2-a) with h | h
  ·rw [A34 (at9 h),A34 (by linarith)]
   exact bn4 hr h
  ·have h1:=al0 hr h
   have h2:L r a≤0:=by
    have:=as1 r a
    have:=at9 (r:=r) (a:=r-1-a) (by push_cast;linarith)
    linarith
   rw [B12 h2,B12 (by linarith)]
   linarith
 refine key.trans ?_
 have h3 : |(r:ℝ)/2-a-1/2| ≤ |(r:ℝ)/2-a| + 1:=by
  refine (abs_sub _ _).trans ?_
  rw [A75 (by norm_num:(0:ℝ)<1/2)];linarith
 rw [A50]
 gcongr
 linarith
lemma cm1 {r:ℕ} (hr:1≤ r) (a:ℤ) :
  2*√(2/Real.pi)/√r*((r:ℝ)/2-a-1/2)
   - 4*((max ((r:ℝ)/2-a) 0)^3+1)/(r:ℝ)^(3/2:ℝ)≤ L r a:=by
 have hr':(0:ℝ) < r:=by exact_mod_cast hr
 rcases A52 (1/2) ((r:ℝ)/2-a) with h | h
 ·obtain ⟨j,hj⟩:=aj1 h
  have h1:=lower_aux hr j a hj
  rw [ad6] at h1
  refine A19 ?_ h1
  rw [A91 (by linarith)]
  have h0:0≤(r:ℝ)/2-a:=by linarith
  apply sub_le_sub_left
  have h2:(r:ℝ)^(3/2:ℝ)=r*√r:=by
   rw [A63,show (3/2:ℝ)=1+1/2 by norm_num,A21 hr',
    B13]
  have h3:D7 r≤1/√r:=by
   have:=ad6 r
   have h4:√(2/Real.pi)/√r≤1/√r:=by gcongr;exact Y1
   rw [B36] at this
   linarith
  calc D7 r*(4*(((r:ℝ)/2-a)^3+1)/r)
    ≤ 1/√r*(4*(((r:ℝ)/2-a)^3+1)/r):=by gcongr
   _=_:=by rw [h2];field_simp
 ·refine A19 ?_ (al0 hr h)
  have:0≤4*((max ((r:ℝ)/2-a) 0)^3+1)/(r:ℝ)^(3/2:ℝ):=by positivity
  linarith
end TwoBasket
end

/- Part: Core2 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
def ld (ℓ:Bool) (s:cs8):ℝ:=sg ℓ*(s.lead:ℝ)
def ed (ℓ:Bool) (s:cs8):ℝ:=sg ℓ*q1 s
def Early (κ:ℝ) (n:ℕ) (s:cs8):Prop :=
 s.cs7⊆ Finset.Icc 1 n∧ ct4 n s≤ κ*(n:ℝ)^(2/3:ℝ)
def ct2 (s:cs8) (ℓ:Bool) (h:A8):Prop :=
 ∀ t,t <:+ h→ t≠ []→0 < ld ℓ (run s t)
def turn (s:cs8):A8→ Prop
 | []=>False
 | b :: t=>(run s (b :: t)).lead=0∨(run s t).lead*(run s (b :: t)).lead < 0
open Classical in
def B6 (s:cs8) (ℓ:Bool) (M:ℝ):A8→ ℝ
 | []=>0
 | _ :: t=>B6 s ℓ M t+if ct2 s ℓ t∧ ld ℓ (run s t)≤ M then 1 else 0
open Classical in
def D6 (s:cs8) (ℓ:Bool) (M:ℝ):A8→ ℝ
 | []=>0
 | b :: t=>D6 s ℓ M t +
   if b=!ℓ∧ ct2 s ℓ (b :: t)∧ ∀ u,u <:+ t→ ld ℓ (run s u) < M then 1 else 0
def X4:Prop:=∀ κ:ℝ,0 < κ→ ∃ k₁ η C:ℝ,0 < k₁∧0 < η∧ η≤1/2∧ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8),N≤ n→ Early κ n s →
  (|(s.lead:ℝ)| ≤ 2*k₁*(n:ℝ)^(4/3:ℝ) → |q1 s| ≤ 1-η) ∧
  ∀ b:Bool,
   (|q1 (run s [b])| ≤ 1-η → |(ct3 s b:ℝ)-mid n| ≤ C*(n:ℝ)^(2/3:ℝ)) ∧
   (ct1 s [b]≤0→ mid n < ct3 s b →
    |(ct3 s b:ℝ)-mid n| ≤ C*(n:ℝ)^(2/3:ℝ)) ∧
   (0≤ ct1 s [b]→ ct3 s b < mid n →
    |(ct3 s b:ℝ)-mid n| ≤ C*(n:ℝ)^(2/3:ℝ))
def ah9:Prop:=∀ κ:ℝ,0 < κ→ ∃ C γ:ℝ,0 < γ∧ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (M:ℝ),N≤ n→ Early κ n s→1≤ M →
  0≤ ld ℓ s→ ld ℓ s≤ M*n →
  (∀ m:ℕ,1≤ m→(m:ℝ)≤(n:ℝ)^(2/3:ℝ) →
   ex m (Set.indicator {h | ct2 s ℓ h ∨
    ∃ t,t <:+ h∧ ct2 s ℓ t∧ γ*n*√m≤ ld ℓ (run s t)} fun _=>1)≤ C*M/√m) ∧
  ed ℓ s≤ C*M*(n:ℝ)^(-(1/3):ℝ)
def bn1:Prop:=∀ κ:ℝ,0 < κ→ ∃ C γ:ℝ,0 < γ∧ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n→ Early κ n s→0≤ ld ℓ s →
  γ*min 1 (ld ℓ s/(n:ℝ)^(4/3:ℝ))-C*(n:ℝ)^(-(1/3):ℝ)≤ ed ℓ s
def bu3:Prop:=∀ κ:ℝ,0 < κ→ ∃ C γ:ℝ,0 < C∧0 < γ∧ ∃ N:ℕ,
 ∀ (n m:ℕ) (s:cs8) (ℓ:Bool) (M:ℝ),N≤ n→ Early κ n s →
  (m:ℝ)≤ κ*(n:ℝ)^(2/3:ℝ)→ n≤ M→ M≤ γ*(n:ℝ)^(4/3:ℝ)→0≤ ld ℓ s →
  (ld ℓ s≤2*n→ ex m (B6 s ℓ M)≤ C*(M/n)) ∧
  ex m (B6 s ℓ M)≤ C*(M/n)^2 ∧
  ∀ j:ℕ,ex m (Set.indicator {h | 2*j*C*(M/n)^2 < B6 s ℓ M h} fun _=>1) ≤
   (1/2)^j
def bs9:Prop:=∀ κ:ℝ,1≤ κ→ ∃ C γ A:ℝ,0 < γ∧ ∃ N:ℕ,
 ∀ (n m:ℕ) (s:cs8) (ℓ:Bool) (M:ℝ),N≤ n→ Early κ n s →
  (n:ℝ)^(2/3:ℝ)≤ m→(m:ℝ)≤ κ*(n:ℝ)^(2/3:ℝ) →
  A*n≤ M→ M≤(n:ℝ)^(6/5:ℝ)→0≤ ld ℓ s→ ld ℓ s≤ n →
  γ*(M/n)≤ ex m (D6 s ℓ M) ∧
  ex m (fun h=>D6 s ℓ M h^2)≤ C*(M/n)^3
def cd9:Prop:=∃ C:ℝ,∀ (n J:ℕ) (s:cs8),1≤ n→ s.cs7⊆ Finset.Icc 1 n →
 ct4 n s≤(n:ℝ)^(5/6:ℝ)→1≤ J →
 ex s.cs7.card (Set.indicator {h | ∃ t,t <:+ h∧ J≤ t.length∧ turn s t} fun _=>1) ≤
  C*(n:ℝ)^(4/3:ℝ)/(J:ℝ)^2
open Floor in
def ai8:Prop:=∀ (s:cs8) (ct8:Bool) (a:ℕ) (h:A8),0 ∉ s.cs7→ h≠ [] →
 h.length≤ s.cs7.card→ D9 s ct8 h →
 let late:=A9 (s.cs7.card-h.length) h
  (Set.indicator {h' | ∃ t,t <:+ h'∧ h.length < t.length∧ turn s t} fun _=>1)
 (ct1 s h<1/2 →
  max (E5 s ct8 a h-ct1 s h) 0≤4*max (E5 s ct8 a h) 0*late) ∧
 (1/2≤ ct1 s h→ max (E5 s ct8 a h-ct1 s h) 0 ≤
  Set.indicator {x:ℝ | 1/2 < x} (fun _=>1) (E5 s ct8 a h)*(2*late))
def cb6:Prop:=∃ C:ℝ,∃ N:ℕ,∀ (n:ℕ) (s:cs8) (a:ℕ),N≤ n →
 s.cs7⊆ Finset.Icc 1 n→ ct4 n s≤(n:ℝ)^(5/6:ℝ)→ a+1≤ s.cs7.card →
 -(C*(1+max (a-(s.cs7.card:ℝ)/2) 0*(n:ℝ)^(-(1/3):ℝ)) *
  (n:ℝ)^(-(1/6):ℝ))≤ token s a
end TwoBasket
end

/- Part: cs9 -/
noncomputable section
namespace TwoBasket.cs9
open OMA.B8 (A8 avg A9 C8 M4 O6)
open scoped BigOperators
lemma af9 (f g:Bool→ ℝ):avg (fun b=>f b+g b)=avg f+avg g:=by
 unfold avg;ring
lemma cn4 (f g:Bool→ ℝ):avg (fun b=>f b-g b)=avg f-avg g:=by
 unfold avg;ring
lemma ak5 (c:ℝ) (f:Bool→ ℝ):avg (fun b=>c*f b)=c*avg f:=by
 unfold avg;ring
lemma O7 (c:ℝ):avg (fun _=>c)=c:=by unfold avg;ring
@[simp] lemma bp8 (h:A8) (g:A8→ ℝ):A9 0 h g=g h:=rfl
lemma P8 (n:ℕ) (h:A8) (g:A8→ ℝ) :
  A9 (n+1) h g=avg fun b=>A9 n (b :: h) g:=rfl
lemma O2 (m n:ℕ) (h:A8) (g:A8→ ℝ) :
  A9 (m+n) h g=A9 m h (fun k=>A9 n k g):=by
 induction m generalizing h with
 | zero=>simp
 | succ m ih=>rw [Nat.succ_add,P8,P8];simp only [ih]
lemma ae4 (n:ℕ) (h:A8) (g:A8→ ℝ) :
  A9 (n+1) h g=A9 n h (fun k=>avg fun b=>g (b :: k)):=by
 rw [O2];rfl
lemma C5 {n:ℕ} {h:A8} {f g:A8→ ℝ}
  (H:∀ l:A8,l.length=n→ f (l ++ h)≤ g (l ++ h)):A9 n h f≤ A9 n h g:=by
 induction n generalizing h with
 | zero=>simpa using H [] rfl
 | succ n ih =>
  refine M4 fun b=>ih fun l hl=>?_
  simpa using H (l ++ [b]) (by simp [hl])
lemma D4 {n:ℕ} {h:A8} {f g:A8→ ℝ}
  (H:∀ l:A8,l.length=n→ f (l ++ h)=g (l ++ h)):A9 n h f=A9 n h g :=
 B20 (C5 fun l hl=>(H l hl).le) (C5 fun l hl=>(H l hl).ge)
lemma C9 (n:ℕ) (h:A8) (f g:A8→ ℝ) :
  A9 n h (fun k=>f k+g k)=A9 n h f+A9 n h g:=by
 induction n generalizing h with
 | zero=>rfl
 | succ n ih=>simp only [P8,ih,af9]
lemma B7 (n:ℕ) (h:A8) (c:ℝ) (f:A8→ ℝ) :
  A9 n h (fun k=>c*f k)=c*A9 n h f:=by
 induction n generalizing h with
 | zero=>rfl
 | succ n ih=>simp only [P8,ih,ak5]
lemma al4 (n:ℕ) (h:A8) (c:ℝ) (f:A8→ ℝ) :
  A9 n h (fun k=>f k*c)=A9 n h f*c:=by
 simp only [B29 _ c,B7]
lemma bu7 (n:ℕ) (h:A8) (f:A8→ ℝ) :
  A9 n h (fun k=>-f k)=-A9 n h f:=by
 simpa using B7 n h (-1) f
lemma V8 (n:ℕ) (h:A8) (f g:A8→ ℝ) :
  A9 n h (fun k=>f k-g k)=A9 n h f-A9 n h g:=by
 simp only [B61,C9,bu7]
lemma Q8 {ι:Type*} (s:Finset ι) (n:ℕ) (h:A8) (f:ι→ A8→ ℝ) :
  A9 n h (fun k=>∑ i∈ s,f i k)=∑ i∈ s,A9 n h (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [C8]
 | insert a s ha ih=>simp only [B69 ha,C9,ih]
lemma D8 {n:ℕ} {h:A8} {f:A8→ ℝ}
  (H:∀ l:A8,l.length=n→0≤ f (l ++ h)):0≤ A9 n h f:=by
 simpa [C8] using C5 (f:=fun _=>0) H
lemma W7 {n:ℕ} {h:A8} {f:A8→ ℝ} {c:ℝ}
  (H:∀ l:A8,l.length=n→ f (l ++ h)≤ c):A9 n h f≤ c:=by
 simpa [C8] using C5 (g:=fun _=>c) H
lemma af2 {n:ℕ} {h:A8} {f:A8→ ℝ} {c:ℝ}
  (H:∀ l:A8,l.length=n→ c≤ f (l ++ h)):c≤ A9 n h f:=by
 simpa [C8] using C5 (f:=fun _=>c) H
lemma aw5 (m n:ℕ) (h:A8) (F g:A8→ ℝ) :
  A9 (m+n) h (fun k=>F (k.drop n)*g k) =
   A9 m h (fun k=>F k*A9 n k g):=by
 rw [O2]
 congr 1;funext k
 rw [← B7]
 refine D4 fun l hl=>?_
 rw [← hl,List.drop_left]
lemma O1 (m n:ℕ) (h:A8) (F:A8→ ℝ) :
  A9 (m+n) h (fun k=>F (k.drop n))=A9 m h F:=by
 simpa [C8] using aw5 m n h F (fun _=>1)
def pr (n:ℕ) (h:A8) (A:Set A8):ℝ :=
 A9 n h (A.indicator fun _=>1)
lemma F3 (A:Set A8) (k:A8):0≤ A.indicator (fun _=>(1:ℝ)) k :=
 B86 (fun _ _=>A71) k
lemma at1 (A:Set A8) (k:A8):A.indicator (fun _=>(1:ℝ)) k≤1:=by
 classical
 rw [B16];split_ifs <;> norm_num
lemma ak4 (n:ℕ) (h:A8) (A:Set A8):0≤ pr n h A :=
 D8 fun _ _=>F3 _ _
lemma aj9 (n:ℕ) (h:A8) (A:Set A8):pr n h A≤1 :=
 W7 fun _ _=>at1 _ _
lemma ad3 {n:ℕ} {h:A8} {A B:Set A8}
  (H:∀ l:A8,l.length=n→ l ++ h∈ A→ l ++ h∈ B):pr n h A≤ pr n h B:=by
 classical
 refine C5 fun l hl=>?_
 by_cases ha:l ++ h∈ A
 ·simp [ha,H l hl ha]
 ·rw [A23 ha];exact F3 B _
lemma bb3 (n:ℕ) (h:A8) (A B:Set A8) :
  pr n h (A ∪ B)≤ pr n h A+pr n h B:=by
 classical
 rw [pr,pr,pr,← C9]
 refine C5 fun l _=>?_
 by_cases ha:l ++ h∈ A <;> by_cases hb:l ++ h∈ B <;> simp [ha,hb]
lemma cg7 {n:ℕ} {h:A8} {f:A8→ ℝ} (a:ℝ)
  (H:∀ l:A8,l.length=n→0≤ f (l ++ h)) :
  a*pr n h {k | a≤ f k}≤ A9 n h f:=by
 classical
 rw [pr,← B7]
 refine C5 fun l hl=>?_
 by_cases ha:a≤ f (l ++ h)
 ·simp [B16,ha]
 ·simpa [B16,ha] using H l hl
lemma ca9 {n:ℕ} {h:A8} {f:A8→ ℝ} {a:ℝ} (ha:0 < a)
  (H:∀ l:A8,l.length=n→0≤ f (l ++ h)) :
  pr n h {k | a≤ f k}≤ A9 n h f/a:=by
 rw [A18 ha,B29];exact cg7 a H
lemma bd3 {n:ℕ} {h:A8} {Z:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ avg (fun b=>Z (b :: (l ++ h)))≤ Z (l ++ h)) :
  A9 n h Z≤ Z h:=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw [ae4]
  exact (C5 fun l hl=>H l (by omega)).trans (ih fun l hl=>H l (by omega))
lemma cq1 {n:ℕ} {h:A8} {Z:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ Z (l ++ h)≤ avg (fun b=>Z (b :: (l ++ h)))) :
  Z h≤ A9 n h Z:=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw [ae4]
  exact (ih fun l hl=>H l (by omega)).trans (C5 fun l hl=>H l (by omega))
def live (T:A8→ Prop) (m:ℕ) (k:A8):Prop:=∀ t,t <:+ k→ m≤ t.length→ ¬ T t
open Classical in
def stp (T:A8→ Prop) (m:ℕ):A8→ A8
 | []=>[]
 | b :: k=>if live T m k then b :: k else stp T m k
def tau (T:A8→ Prop) (m:ℕ) (k:A8):ℕ:=(stp T m k).length-m
def X6 (m:ℕ) (c:A8→ ℝ):A8→ ℝ
 | []=>0
 | _ :: k=>if k.length < m then 0 else c k+X6 m c k
def U4 (m:ℕ) (f:A8→ ℝ):A8→ ℝ
 | []=>0
 | b :: k=>if k.length < m then 0 else f (b :: k)+U4 m f k
section Stop
variable {T:A8→ Prop} {m:ℕ}
lemma live.tail {b:Bool} {k:A8} (H:live T m (b :: k)):live T m k :=
 fun t ht=>H t (ht.trans (A10 _ _))
lemma live.mono {t k:A8} (H:live T m k) (ht:t <:+ k):live T m t :=
 fun s hs=>H s (hs.trans ht)
lemma cc9 {b:Bool} {k:A8} :
  live T m (b :: k)↔ live T m k∧(m≤ k.length+1→ ¬ T (b :: k)):=by
 constructor
 ·exact fun H=>⟨H.tail,fun hm=>H _ A06 (by simpa using hm)⟩
 ·rintro ⟨H,H'⟩ t ht hm
  rcases A48.1 ht with rfl | ht
  ·exact H' (by simpa using hm)
  ·exact H t ht hm
lemma bo4 {k:A8} (hk:k.length < m):live T m k :=
 fun _ ht hm=>absurd ht.length_le (by omega)
@[simp] lemma cs5:stp T m []=[]:=rfl
lemma G8 {b:Bool} {k:A8} (H:live T m k):stp T m (b :: k)=b :: k:=by
 simp [stp,H]
lemma K8 {b:Bool} {k:A8} (H:¬ live T m k) :
  stp T m (b :: k)=stp T m k:=by simp [stp,H]
lemma U3 {k:A8} (H:live T m k):stp T m k=k:=by
 cases k with
 | nil=>rfl
 | cons b k=>exact G8 H.tail
lemma af8 {k:A8} (hk:k.length≤ m):stp T m k=k:=by
 cases k with
 | nil=>rfl
 | cons b k=>exact G8 (bo4 (by simpa using hk))
lemma al3 {k:A8} (H:¬ live T m k) (l:A8) :
  stp T m (l ++ k)=stp T m k:=by
 induction l with
 | nil=>rfl
 | cons b l ih =>
  rw [A28,K8 (fun H'=>H (H'.mono (A65 _ _))),ih]
lemma I7 (T:A8→ Prop) (m:ℕ) (k:A8):stp T m k <:+ k:=by
 induction k with
 | nil=>exact A06
 | cons b k ih =>
  by_cases H:live T m k
  ·rw [G8 H]
  ·rw [K8 H];exact ih.trans (A10 _ _)
lemma as3 {k:A8} (H:¬ live T m k):T (stp T m k)∧ m≤(stp T m k).length:=by
 induction k with
 | nil =>
  simp only [live,not_forall,not_not] at H
  obtain ⟨t,ht,hm,hT⟩:=H
  obtain rfl:=A72.1 ht
  exact ⟨hT,hm⟩
 | cons b k ih =>
  by_cases H':live T m k
  ·rw [G8 H']
   rw [cc9] at H;push Not at H
   obtain ⟨h1,h2⟩:=H H'
   exact ⟨h2,by simpa using h1⟩
  ·rw [K8 H'];exact ih H'
lemma S7 {k t:A8} (ht:t <:+ stp T m k) (hne:t≠ stp T m k):live T m t:=by
 induction k with
 | nil=>exact absurd (A72.1 ht) (by simpa using hne)
 | cons b k ih =>
  by_cases H:live T m k
  ·rw [G8 H] at ht hne
   exact H.mono ((A48.1 ht).resolve_left hne)
  ·rw [K8 H] at ht hne;exact ih ht hne
lemma aa1 (T:A8→ Prop) (m:ℕ) (k:A8) :
  (live T m k∧ stp T m k=k)∨(¬ live T m k∧ T (stp T m k)∧ m≤(stp T m k).length):=by
 by_cases H:live T m k
 ·exact Or.inl ⟨H,U3 H⟩
 ·exact Or.inr ⟨H,as3 H⟩
lemma ch3 (m:ℕ) (k:A8):stp (fun _=>False) m k=k :=
 U3 fun _ _ _=>id
lemma ac2 {c:A8→ ℝ} {b:Bool} {k:A8} (hk:m≤ k.length) :
  X6 m c (b :: k)=c k+X6 m c k:=by simp [X6,A67.2 hk]
lemma ag2 {c:A8→ ℝ} {k:A8} (hk:k.length≤ m):X6 m c k=0:=by
 cases k with
 | nil=>rfl
 | cons b k=>simp only [X6];rw [A09];simpa using hk
lemma ao7 {c:A8→ ℝ} {b:Bool} {k:A8} (hk:m≤ k.length) :
  U4 m c (b :: k)=c (b :: k)+U4 m c k:=by simp [U4,A67.2 hk]
lemma al9 {c:A8→ ℝ} {k:A8} (hk:k.length≤ m):U4 m c k=0:=by
 cases k with
 | nil=>rfl
 | cons b k=>simp only [U4];rw [A09];simpa using hk
lemma cf8 {c d:A8→ ℝ} (H:∀ k,c k≤ d k) (k:A8):X6 m c k≤ X6 m d k:=by
 induction k with
 | nil=>exact A12
 | cons b k ih=>simp only [X6];split_ifs;exacts [A12,A37 (H k) ih]
lemma bv8 {c:A8→ ℝ} (H:∀ k,0≤ c k) (k:A8):0≤ U4 m c k:=by
 induction k with
 | nil=>exact A12
 | cons b k ih=>simp only [U4];split_ifs;exacts [A12,B87 (H _) ih]
open Classical in
lemma bl4 (c:A8→ ℝ) (k:A8) :
  X6 m (fun t=>if live T m t then c t else 0) k=X6 m c (stp T m k):=by
 induction k with
 | nil=>rfl
 | cons b k ih =>
  by_cases hm:k.length < m
  ·rw [ag2 (by simpa using hm),af8 (by simpa using hm),
    ag2 (by simpa using hm)]
  ·rw [ac2 (A67.1 hm),ih]
   by_cases H:live T m k
   ·rw [G8 H,U3 H,ac2 (A67.1 hm),A09 H]
   ·rw [K8 H,A08 H,A84]
lemma at5 (δ:ℝ) (k:A8):X6 m (fun _=>δ) k=δ*((k.length-m:ℕ):ℝ):=by
 induction k with
 | nil=>simp [X6]
 | cons b k ih =>
  by_cases hm:k.length < m
  ·rw [ag2 (by simpa using hm),Nat.sub_eq_zero_of_le (by simpa using hm)];simp
  ·rw [ac2 (A67.1 hm),ih,A02,Nat.succ_sub (A67.1 hm)]
   push_cast;ring
end Stop
lemma ax8 (T:A8→ Prop) {n:ℕ} {h:A8} {f c:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>f (b :: (l ++ h)))+c (l ++ h)≤ f (l ++ h)) :
  A9 n h (fun k=>f (stp T h.length k)) +
   A9 n h (fun k=>X6 h.length c (stp T h.length k))≤ f h:=by
 rw [← C9]
 have:=bd3 (n:=n) (h:=h)
  (Z:=fun k=>f (stp T h.length k)+X6 h.length c (stp T h.length k)) ?_
 ·simpa [af8,ag2] using this
 ·intro l hl
  have hm:h.length≤(l ++ h).length:=by simp
  by_cases hL:live T h.length (l ++ h)
  ·simp only [G8 hL,U3 hL,ac2 hm,af9,O7]
   linarith [H l hl hL]
  ·simp only [K8 hL,O7,le_refl]
lemma bq4 (T:A8→ Prop) {n:ℕ} {h:A8} {f c:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   f (l ++ h)≤ avg (fun b=>f (b :: (l ++ h)))+c (l ++ h)) :
  f h≤ A9 n h (fun k=>f (stp T h.length k)) +
   A9 n h (fun k=>X6 h.length c (stp T h.length k)):=by
 rw [← C9]
 have:=cq1 (n:=n) (h:=h)
  (Z:=fun k=>f (stp T h.length k)+X6 h.length c (stp T h.length k)) ?_
 ·simpa [af8,ag2] using this
 ·intro l hl
  have hm:h.length≤(l ++ h).length:=by simp
  by_cases hL:live T h.length (l ++ h)
  ·simp only [G8 hL,U3 hL,ac2 hm,af9,O7]
   linarith [H l hl hL]
  ·simp only [K8 hL,O7,le_refl]
lemma br1 (T:A8→ Prop) {n:ℕ} {h:A8} {f:A8→ ℝ} (δ:ℝ)
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>f (b :: (l ++ h)))≤ f (l ++ h)-δ) :
  A9 n h (fun k=>f (stp T h.length k)) +
   δ*A9 n h (fun k=>(tau T h.length k:ℝ))≤ f h:=by
 have:=ax8 T (c:=fun _=>δ) (f:=f) (n:=n) (h:=h)
  (fun l hl hL=>by linarith [H l hl hL])
 simpa only [at5,B7,tau] using this
lemma ci5 (T:A8→ Prop) {n:ℕ} {h:A8} {f:A8→ ℝ} (δ:ℝ)
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   f (l ++ h)-δ≤ avg (fun b=>f (b :: (l ++ h)))) :
  f h≤ A9 n h (fun k=>f (stp T h.length k)) +
   δ*A9 n h (fun k=>(tau T h.length k:ℝ)):=by
 have:=bq4 T (c:=fun _=>δ) (f:=f) (n:=n) (h:=h)
  (fun l hl hL=>by linarith [H l hl hL])
 simpa only [at5,B7,tau] using this
lemma ak7 (T:A8→ Prop) {n:ℕ} {h:A8} {f:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>f (b :: (l ++ h)))≤ f (l ++ h)) :
  A9 n h (fun k=>f (stp T h.length k))≤ f h:=by
 simpa using br1 T (f:=f) (n:=n) (h:=h) 0 (by simpa using H)
lemma bc0 (T:A8→ Prop) {n:ℕ} {h:A8} {f:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   f (l ++ h)≤ avg (fun b=>f (b :: (l ++ h)))) :
  f h≤ A9 n h (fun k=>f (stp T h.length k)):=by
 simpa using ci5 T (f:=f) (n:=n) (h:=h) 0 (by simpa using H)
lemma ag8 (T:A8→ Prop) {n:ℕ} {h:A8} {f:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>f (b :: (l ++ h)))=f (l ++ h)) :
  A9 n h (fun k=>f (stp T h.length k))=f h :=
 B20 (ak7 T fun l hl hL=>(H l hl hL).le)
  (bc0 T fun l hl hL=>(H l hl hL).ge)
def cont (N:ℕ) (g:A8→ ℝ) (s:A8):ℝ:=A9 (N-s.length) s g
lemma cf1 {N:ℕ} {g:A8→ ℝ} {k:A8} (hk:k.length < N) :
  avg (fun b=>cont N g (b :: k))=cont N g k:=by
 unfold cont
 obtain ⟨r,hr⟩:∃ r,N-k.length=r+1:=⟨N-k.length-1,by omega⟩
 have:N-(k.length+1)=r:=by omega
 simp only [A02,this,hr,P8]
lemma bo7 (T:A8→ Prop) (n:ℕ) (h:A8) (g:A8→ ℝ) :
  A9 n h g=A9 n h (fun k=>cont (h.length+n) g (stp T h.length k)):=by
 rw [ag8 T (f:=cont (h.length+n) g) fun l hl _ =>
  cf1 (by simp only [A56];omega)]
 simp [cont]
def J4 (m:ℕ) (f:A8→ ℝ):A8→ ℝ
 | []=>f []
 | b :: k=>if k.length < m then f (b :: k) else max (f (b :: k)) (J4 m f k)
section RunMax
variable {m:ℕ} {f:A8→ ℝ}
lemma ao1 {k:A8} (hk:k.length≤ m):J4 m f k=f k:=by
 cases k with
 | nil=>rfl
 | cons b k=>simp only [J4];rw [A09];simpa using hk
lemma ai6 {b:Bool} {k:A8} (hk:m≤ k.length) :
  J4 m f (b :: k)=max (f (b :: k)) (J4 m f k):=by simp [J4,A67.2 hk]
lemma av8 {k t:A8} (ht:t <:+ k) (hm:m≤ t.length):f t≤ J4 m f k:=by
 induction k with
 | nil=>rw [A72.1 ht];exact A12
 | cons b k ih =>
  rcases A48.1 ht with rfl | ht
  ·simp only [J4];split_ifs;exacts [A12,A07 _ _]
  ·rw [ai6 (hm.trans ht.length_le)];exact (ih ht).trans (A03 _ _)
lemma bb2 (k:A8):f k≤ J4 m f k:=by
 cases k with
 | nil=>exact A12
 | cons b k=>simp only [J4];split_ifs;exacts [A12,A07 _ _]
lemma ae5 (H:∀ k,0≤ f k) (k:A8):0≤ J4 m f k :=
 (H k).trans (bb2 k)
lemma ca0 {T:A8→ Prop} {k:A8} (hk:m≤ k.length) :
  J4 m (fun t=>f (stp T m t)) k=J4 m f (stp T m k):=by
 induction k with
 | nil=>rfl
 | cons b k ih =>
  by_cases hm:m≤ k.length
  ·rw [ai6 hm,ih hm]
   by_cases H:live T m k
   ·rw [G8 H,U3 H,ai6 hm]
   ·rw [K8 H];exact B07 (bb2 _)
  ·rw [ao1 (by simp;omega),af8 (by simp;omega),ao1 (by simp;omega)]
end RunMax
lemma av1 {n:ℕ} {h:A8} {Z:A8→ ℝ} (a:ℝ) (h0:∀ k,0≤ Z k)
  (H:∀ l:A8,l.length < n→ avg (fun b=>Z (b :: (l ++ h)))≤ Z (l ++ h)) :
  a*pr n h {k | ∃ t,t <:+ k∧ h.length≤ t.length∧ a≤ Z t}≤ Z h:=by
 classical
 refine A19 ?_ (ak7 (fun t=>a≤ Z t) (f:=Z) fun l hl _=>H l hl)
 rw [pr,← B7]
 refine C5 fun l hl=>?_
 by_cases hk:∃ t,t <:+ l ++ h∧ h.length≤ t.length∧ a≤ Z t
 ·have:¬ live (fun t=>a≤ Z t) h.length (l ++ h):=by
   obtain ⟨t,h1,h2,h3⟩:=hk
   exact fun H=>H t h1 h2 h3
  simpa [B16,hk] using (as3 this).1
 ·simpa [B16,hk] using h0 _
lemma bm7 (q:ℕ) {a b:ℝ} (ha:0≤ a) (hb:0≤ b) :
  (q+1)*a^q*b≤ q*a^(q+1)+b^(q+1):=by
 induction q with
 | zero=>simp
 | succ q ih =>
  have h1:=A00 ih ha
  have h2:0≤(a^(q+1)-b^(q+1))*(a-b):=by
   rcases A52 a b with h | h
   ·exact B88 (sub_nonpos.2 (A73 ha h _))
     (sub_nonpos.2 h)
   ·exact A13 (C09.2 (A73 hb h _)) (C09.2 h)
  push_cast
  ring_nf at h1 h2 ⊢
  linarith
lemma cj2 {q:ℕ} (hq:1≤ q) {n:ℕ} {h:A8} {X:A8→ ℝ} (h0:∀ k,0≤ X k)
  (H:∀ l:A8,l.length < n→ X (l ++ h)≤ avg (fun b=>X (b :: (l ++ h)))) :
  A9 n h (fun k=>J4 h.length X k^(q+1)) ≤
   (((q:ℝ)+1)/q)^(q+1)*A9 n h (fun k=>X k^(q+1)):=by
 have hq0:(0:ℝ) < q:=by exact_mod_cast hq
 set s:=J4 h.length X with hs
 have s0:∀ k,0≤ s k:=ae5 h0
 have hsup:=bd3 (n:=n) (h:=h)
  (Z:=fun k=>q*s k^(q+1)-(q+1)*s k^q*X k) ?_
 ·have hh:s h=X h:=ao1 A12
  rw [hh] at hsup
  have hx:(q:ℝ)*X h^(q+1)-(q+1)*X h^q*X h≤0:=by
   have:=B89 (h0 h) (q+1)
   have e:(q:ℝ)*X h^(q+1)-(q+1)*X h^q*X h=-X h^(q+1):=by ring
   rw [e];linarith
  replace hsup:=hsup.trans hx
  set c:ℝ:=((q:ℝ)+1)/q with hc
  have hc0:0 < c:=by positivity
  have hpt:∀ k,s k^(q+1)-c^(q+1)*X k^(q+1) ≤
    c*(q*s k^(q+1)-(q+1)*s k^q*X k):=by
   intro k
   have hy:=bm7 q (s0 k) (A13 hc0.le (h0 k))
   rw [B43] at hy
   have e:c*(q*s k^(q+1))=(q+1)*s k^(q+1):=by
    rw [hc];field_simp
   rw [mul_sub,e]
   nlinarith
  have h2:=C5 (n:=n) (h:=h)
   (f:=fun k=>s k^(q+1)-c^(q+1)*X k^(q+1))
   (g:=fun k=>c*(q*s k^(q+1)-(q+1)*s k^q*X k)) fun l _=>hpt (l ++ h)
  rw [V8,B7,B7] at h2
  nlinarith
 ·intro l hl
  have hm:h.length≤(l ++ h).length:=by simp
  set k:=l ++ h
  have hb:∀ b,(q:ℝ)*s (b :: k)^(q+1)-(q+1)*s (b :: k)^q*X (b :: k) ≤
    q*s k^(q+1)-(q+1)*s k^q*X (b :: k):=by
   intro b
   have e:s (b :: k)=max (X (b :: k)) (s k):=ai6 hm
   rw [e]
   rcases A52 (X (b :: k)) (s k) with h1 | h1
   ·rw [B07 h1]
   ·rw [A91 h1]
    have:=bm7 q (s0 k) (h0 (b :: k))
    have e:X (b :: k)^q*X (b :: k)=X (b :: k)^(q+1):=by ring
    nlinarith
  refine (M4 hb).trans ?_
  rw [cn4,O7,ak5]
  have:(0:ℝ)≤(q+1)*s k^q:=A13 (by positivity) (B89 (s0 k) _)
  have:=A00 (H l hl) this
  linarith
lemma al6 (f:Bool→ ℝ) : |avg f| ≤ avg (fun b => |f b|):=by
 unfold avg
 rw [abs_div,abs_two]
 have:=B62 (f true) (f false)
 linarith
lemma bl8 {q:ℕ} (hq:1≤ q) (T:A8→ Prop) {n:ℕ} {h:A8} {M:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>M (b :: (l ++ h)))=M (l ++ h)) :
  A9 n h (fun k=>J4 h.length (fun t => |M t|) (stp T h.length k)^(q+1)) ≤
   (((q:ℝ)+1)/q)^(q+1) *
    A9 n h (fun k => |M (stp T h.length k)| ^ (q+1)):=by
 refine A19 (A61 ?_) (cj2 hq (X:=fun k => |M (stp T h.length k)|)
  (fun _=>A29 _) ?_)
 ·refine D4 fun l _=>?_
  rw [← ca0 (f:=fun t => |M t|) (by simp)]
 ·intro l hl
  by_cases hL:live T h.length (l ++ h)
  ·simp only [G8 hL,U3 hL]
   rw [← H l hl hL];exact al6 _
  ·simp only [K8 hL,O7,le_refl]
lemma cn6 (T:A8→ Prop) {n:ℕ} {h:A8} {M:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>M (b :: (l ++ h)))=M (l ++ h)) :
  A9 n h (fun k=>J4 h.length (fun t => |M t|) (stp T h.length k)^4) ≤
   256/81*A9 n h (fun k=>M (stp T h.length k)^4):=by
 have:=bl8 (q:=3) (by norm_num) T H
 have e:∀ x:ℝ,|x| ^ 4=x^4:=fun x=>(by decide:Even 4).pow_abs x
 norm_num [e] at this ⊢;exact this
def stw (ε:A8→ Bool) (k:A8) (b:Bool):ℝ:=if b=ε k then 1 else -1
def wlk (ε:A8→ Bool) (m:ℕ):A8→ ℝ
 | []=>0
 | b :: k=>if k.length < m then 0 else wlk ε m k+stw ε k b
def el (m:ℕ) (k:A8):ℝ:=((k.length-m:ℕ):ℝ)
lemma ar5 {m:ℕ} {b:Bool} {k:A8} (hk:m≤ k.length):el m (b :: k)=el m k+1:=by
 unfold el;rw [A02,Nat.succ_sub hk];push_cast;rfl
lemma ce9 (m:ℕ) (k:A8):0≤ el m k:=A04 _
lemma au5 {m:ℕ} {k:A8} (hk:k.length≤ m):el m k=0:=by
 unfold el;rw [Nat.sub_eq_zero_of_le hk];simp
lemma ce7 {h l:A8}:el h.length (l ++ h)=l.length:=by simp [el]
lemma cd5 {T:A8→ Prop} {m:ℕ} {k:A8}:el m (stp T m k)=tau T m k:=rfl
section Walk
variable {ε:A8→ Bool} {m:ℕ}
lemma O4 {b:Bool} {k:A8} (hk:m≤ k.length) :
  wlk ε m (b :: k)=wlk ε m k+stw ε k b:=by simp [wlk,A67.2 hk]
lemma Y3 {k:A8} (hk:k.length≤ m):wlk ε m k=0:=by
 cases k with
 | nil=>rfl
 | cons b k=>simp only [wlk];rw [A09];simpa using hk
lemma am0 (ε:A8→ Bool) (k:A8) (F:ℝ→ ℝ) :
  avg (fun b=>F (stw ε k b))=(F 1+F (-1))/2:=by
 unfold avg stw;cases ε k <;> simp [B39]
lemma bz8 {s:A8} (hs:m≤ s.length) (l:A8) :
  wlk ε m (l ++ s)=wlk ε m s+wlk ε s.length (l ++ s):=by
 induction l with
 | nil=>simp [Y3]
 | cons b l ih =>
  rw [A28,O4 (by simp;omega),O4 (by simp),ih];ring
lemma co5 (k:A8) (b:Bool):stw (fun t=>!ε t) k b=-stw ε k b:=by
 unfold stw;cases b <;> cases hh:ε k <;> simp [hh]
lemma cl8 (k:A8):wlk (fun t=>!ε t) m k=-wlk ε m k:=by
 induction k with
 | nil=>simp [wlk]
 | cons b k ih=>simp only [wlk];split_ifs <;> simp [ih,co5];ring
lemma bz7 (k:A8) : |wlk ε m k| ≤ el m k:=by
 induction k with
 | nil=>simp [wlk,el]
 | cons b k ih =>
  by_cases hm:m≤ k.length
  ·rw [O4 hm,ar5 hm]
   refine (B62 _ _).trans (A37 ih ?_)
   unfold stw;split_ifs <;> simp
  ·rw [Y3 (by simp;omega)];simpa using ce9 _ _
lemma bd5 (ε:A8→ Bool) (h l:A8) :
  avg (fun b=>wlk ε h.length (b :: (l ++ h)))=wlk ε h.length (l ++ h):=by
 simp only [O4 (show h.length≤(l ++ h).length by simp)]
 rw [am0 ε _ (fun x=>wlk ε h.length (l ++ h)+x)];ring
end Walk
variable (ε:A8→ Bool) (T:A8→ Prop) (n:ℕ) (h:A8)
lemma ch4:A9 n h (fun k=>wlk ε h.length (stp T h.length k))=0:=by
 rw [ag8 T (f:=wlk ε h.length) fun l _ _=>bd5 ε h l,Y3 A12]
lemma cn3:A9 n h (fun k=>wlk ε h.length (stp T h.length k)^2) =
  A9 n h (fun k=>(tau T h.length k:ℝ)):=by
 have:=ag8 T (n:=n) (h:=h)
  (f:=fun k=>wlk ε h.length k^2-el h.length k) fun l _ _=>by
   have hm:h.length≤(l ++ h).length:=by simp
   simp only [O4 hm,ar5 hm]
   rw [am0 ε _ (fun x=>(wlk ε h.length (l ++ h)+x)^2-(el h.length (l ++ h)+1))]
   ring
 rw [V8,Y3 A12,au5 A12] at this
 simp only [cd5] at this
 linarith
lemma bk9:A9 n h (fun k=>wlk ε h.length (stp T h.length k)^4) ≤
  30*A9 n h (fun k=>(tau T h.length k:ℝ)^2):=by
 have:=ag8 T (n:=n) (h:=h)
  (f:=fun k=>wlk ε h.length k^4-6*el h.length k*wlk ε h.length k^2 +
   3*el h.length k^2+2*el h.length k) fun l _ _=>by
   have hm:h.length≤(l ++ h).length:=by simp
   simp only [O4 hm,ar5 hm]
   rw [am0 ε _ (fun x=>(wlk ε h.length (l ++ h)+x)^4 -
    6*(el h.length (l ++ h)+1)*(wlk ε h.length (l ++ h)+x)^2 +
    3*(el h.length (l ++ h)+1)^2+2*(el h.length (l ++ h)+1))]
   ring
 rw [Y3 A12,au5 A12] at this
 have h2:=C5 (n:=n) (h:=h)
  (f:=fun k=>1/2*wlk ε h.length (stp T h.length k)^4 -
   15*(tau T h.length k:ℝ)^2)
  (g:=fun k=>wlk ε h.length (stp T h.length k)^4 -
   6*el h.length (stp T h.length k)*wlk ε h.length (stp T h.length k)^2 +
   3*el h.length (stp T h.length k)^2+2*el h.length (stp T h.length k)) fun l _=>by
   simp only [cd5]
   have:(0:ℝ)≤(tau T h.length (l ++ h):ℝ):=A04 _
   nlinarith [A35 (wlk ε h.length (stp T h.length (l ++ h))^2 -
    6*(tau T h.length (l ++ h):ℝ))]
 rw [this,V8,B7,B7] at h2
 norm_num at h2;linarith
lemma bo3 :
  A9 n h (fun k=>J4 h.length (fun t => |wlk ε h.length t|) (stp T h.length k)^4) ≤
   95*A9 n h (fun k=>(tau T h.length k:ℝ)^2):=by
 have h1:=cn6 T (n:=n) (h:=h) (M:=wlk ε h.length) fun l _ _=>bd5 ε h l
 have h2:=bk9 ε T n h
 have h3:0≤ A9 n h (fun k=>(tau T h.length k:ℝ)^2) :=
  D8 fun _ _=>by positivity
 linarith
lemma bo9 (lam:ℝ):A9 n h (fun k=>Real.exp (lam*wlk ε h.length (stp T h.length k)))
  ≤ Real.exp (lam^2*n/2):=by
 have key:=bd3 (n:=n) (h:=h)
  (Z:=fun k=>Real.exp (lam*wlk ε h.length (stp T h.length k)) *
   Real.exp (lam^2/2*(n-el h.length k))) ?_
 ·rw [af8 A12,Y3 A12,au5 A12] at key
  refine (A61 (D4 fun l hl=>?_)).trans (key.trans (A61 ?_))
  ·rw [ce7,hl];simp
  ·rw [A85,Real.exp_zero,A82];congr 1;ring
 ·intro l hl
  have hm:h.length≤(l ++ h).length:=by simp
  simp only [ar5 hm]
  have e:Real.exp (lam^2/2*(n-el h.length (l ++ h))) =
    Real.exp (lam^2/2)*Real.exp (lam^2/2*(n-(el h.length (l ++ h)+1))):=by
   rw [← A41];congr 1;ring
  set r:=Real.exp (lam^2/2*(n-(el h.length (l ++ h)+1)))
  have hr:0 < r:=A26 _
  rw [e]
  by_cases hL:live T h.length (l ++ h)
  ·simp only [G8 hL,U3 hL,O4 hm]
   rw [am0 ε _ (fun x=>Real.exp (lam*(wlk ε h.length (l ++ h)+x))*r)]
   have hc:=B58 lam
   rw [Real.cosh_eq] at hc
   simp only [mul_add,A41,A74,mul_neg]
   set a:=Real.exp (lam*wlk ε h.length (l ++ h))
   have ha:0 < a:=A26 _
   have:=A00 hc (B80 ha hr).le
   calc _=a*r*((Real.exp lam+Real.exp (-lam))/2):=by ring
    _≤ _:=this
    _=_:=by ring
  ·simp only [K8 hL,O7]
   have:1≤ Real.exp (lam^2/2):=B55 (by positivity)
   gcongr
   nlinarith
lemma bu9 (p:ℕ) (hp:1≤ p) :
  A9 n h (fun k => |wlk ε h.length (stp T h.length k)| ^ p) ≤
   4*p.factorial*√n^p:=by
 rcases B01 n with rfl | hn
 ·simp [af8,Y3,zero_pow (by omega:p≠0)]
 have hs:0 < √(n:ℝ):=B14.2 (by exact_mod_cast hn)
 have hs2:√(n:ℝ)^2=n:=A78 (by positivity)
 set s:=√(n:ℝ)
 have hpt:∀ x:ℝ,|x| ^ p≤(p.factorial*s^p) *
   (Real.exp (1/s*x)+Real.exp (-(1/s)*x)):=by
  intro x
  have h1:=B96 (|x| / s) (by positivity) p
  have h2:Real.exp (|x| / s)≤ Real.exp (1/s*x)+Real.exp (-(1/s)*x):=by
   rcases abs_cases x with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e]
   ·rw [show x/s=1/s*x by ring];linarith [A26 (-(1/s)*x)]
   ·rw [show -x/s=-(1/s)*x by ring];linarith [A26 (1/s*x)]
  have h3:=h1.trans h2
  rw [A17 (by positivity),B99,A17 (by positivity)] at h3
  linarith
 refine (C5 (g:=fun k=>(p.factorial*s^p) *
  (Real.exp (1/s*wlk ε h.length (stp T h.length k)) +
   Real.exp (-(1/s)*wlk ε h.length (stp T h.length k)))) fun l _=>hpt _).trans ?_
 rw [B7,C9]
 have e1:=bo9 ε T n h (1/s)
 have e2:=bo9 ε T n h (-(1/s))
 have e3:Real.exp ((1/s)^2*n/2)≤2:=by
  rw [← hs2,show (1/s)^2*s^2/2=1/2 by field_simp]
  have h1:=Real.exp_one_lt_d9
  have h2:Real.exp (1/2)^2=Real.exp 1:=by rw [← B30];norm_num
  nlinarith [A26 (1/2)]
 rw [neg_sq] at e2
 have:(0:ℝ)≤ p.factorial*s^p:=by positivity
 nlinarith
lemma bi8 (p:ℕ) (hp:2≤ p) :
  A9 n h (fun k=>J4 h.length (fun t => |wlk ε h.length t|) (stp T h.length k)^p) ≤
   2^p*(4*p.factorial)*√n^p:=by
 obtain ⟨q,rfl⟩:∃ q,p=q+1:=⟨p-1,by omega⟩
 have h1:=bl8 (q:=q) (by omega) T (n:=n) (h:=h) (M:=wlk ε h.length)
  fun l _ _=>bd5 ε h l
 have h2:=bu9 ε T n h (q+1) (by omega)
 have hq:(1:ℝ)≤ q:=by exact_mod_cast (by omega:1≤ q)
 have h3:(((q:ℝ)+1)/q)^(q+1)≤2^(q+1):=by
  gcongr;rw [A17 (by linarith)];linarith
 have h4:0≤ A9 n h (fun k => |wlk ε h.length (stp T h.length k)| ^ (q+1)) :=
  D8 fun _ _=>by positivity
 calc _≤ _:=h1
  _≤2^(q+1)*(4*(q+1).factorial*√n^(q+1)):=by gcongr
  _=_:=by ring
lemma bo5 (j:ℕ) (hj:1≤ j) :
  A9 n h (fun k =>
    J4 h.length (fun t => |wlk ε h.length t|) (stp T h.length k)^(2*j)) ≤
   4^(j+1)*(2*j).factorial*(n:ℝ)^j:=by
 refine (bi8 ε T n h (2*j) (by omega)).trans (A61 ?_)
 rw [B81 √(n:ℝ),A78 (by positivity),B81 2];ring
lemma ai4 (j:ℕ) (hj:1≤ j) :
  A9 n h (fun k=>J4 h.length (fun t => |wlk ε h.length t|) k^(2*j)) ≤
   4^(j+1)*(2*j).factorial*(n:ℝ)^j:=by
 simpa only [ch3] using bo5 ε (fun _=>False) n h j hj
lemma au8 {x:ℝ} (hx:0≤ x) :
  pr n h {k | ∃ t,t <:+ k∧ h.length≤ t.length∧ x≤ wlk ε h.length t} ≤
   Real.exp (-x^2/(2*n)):=by
 rcases B01 n with rfl | hn
 ·simpa using aj9 0 h _
 have hn':(0:ℝ) < n:=by exact_mod_cast hn
 set lam:=x/n with hlam
 have hl0:0≤ lam:=by positivity
 set Z:A8→ ℝ:=fun k =>
  Real.exp (lam*wlk ε h.length k-lam^2/2*el h.length k) with hZ
 have h1:=av1 (n:=n) (h:=h) (Z:=Z) (Real.exp (x^2/(2*n)))
  (fun _=>(A26 _).le) ?_
 ·have h2:pr n h {k | ∃ t,t <:+ k∧ h.length≤ t.length∧ x≤ wlk ε h.length t} ≤
    pr n h {k | ∃ t,t <:+ k∧ h.length≤ t.length∧ Real.exp (x^2/(2*n))≤ Z t}:=by
   refine ad3 ?_
   rintro l hl ⟨t,ht,hm,hw⟩
   refine ⟨t,ht,hm,A60.2 ?_⟩
   have he:el h.length t≤ n:=by
    have:=ht.length_le
    simp only [A56] at this
    unfold el;exact_mod_cast (by omega:t.length-h.length≤ n)
   have e:x^2/(2*n)=lam*x-lam^2/2*n:=by rw [hlam];field_simp;ring
   rw [e]
   have:=A00 hw hl0
   have:=A00 he (by positivity:0≤ lam^2/2)
   linarith
  have h3:Z h=1:=by simp [hZ,Y3,au5]
  rw [h3] at h1
  rw [show -x^2/(2*n)=-(x^2/(2*n)) by ring,B90]
  refine h2.trans ?_
  rwa [← B48,A18 (A26 _),B29]
 ·intro l _
  have hm:h.length≤(l ++ h).length:=by simp
  simp only [hZ,O4 hm,ar5 hm]
  rw [am0 ε _ (fun y=>Real.exp (lam*(wlk ε h.length (l ++ h)+y) -
   lam^2/2*(el h.length (l ++ h)+1)))]
  have hc:=B58 lam
  rw [Real.cosh_eq] at hc
  set a:=lam*wlk ε h.length (l ++ h)-lam^2/2*el h.length (l ++ h)
  have e1:lam*(wlk ε h.length (l ++ h)+1)-lam^2/2*(el h.length (l ++ h)+1) =
   a+-(lam^2/2)+lam:=by ring
  have e2:lam*(wlk ε h.length (l ++ h)+-1)-lam^2/2*(el h.length (l ++ h)+1) =
   a+-(lam^2/2)+-lam:=by ring
  rw [e1,e2]
  simp only [A41]
  have h5:Real.exp (-(lam^2/2))*Real.exp (lam^2/2)=1:=by
   rw [← A41];simp
  have:=A00 hc
   (B80 (A26 a) (A26 (-(lam^2/2)))).le
  nlinarith [A26 a]
lemma ba3 {x:ℝ} (hx:0≤ x) :
  pr n h {k | ∃ t,t <:+ k∧ h.length≤ t.length∧ x ≤ |wlk ε h.length t|} ≤
   2*Real.exp (-x^2/(2*n)):=by
 have h1:=au8 ε n h hx
 have h2:=au8 (fun t=>!ε t) n h hx
 refine A19 (ad3 ?_) ((bb3 n h _ _).trans
  ((A37 h1 h2).trans (two_mul _).ge))
 rintro l _ ⟨t,ht,hm,hw⟩
 rcases le_abs.1 hw with hw | hw
 ·exact Or.inl ⟨t,ht,hm,hw⟩
 ·exact Or.inr ⟨t,ht,hm,by rwa [cl8]⟩
end TwoBasket.cs9
end
