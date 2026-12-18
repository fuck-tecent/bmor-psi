import Mathlib
import Conjectures.Cuts.Refute2c41be6408eb73b2ab9e9237.Play

/- Apache-2.0. Adapted from @cole-dav (with Claude, Anthropic), proofs/oeis-a391791.lean
   https://github.com/lefttosolve2/open-math-agents/pull/303798
   Revision feee5fdc907397d1ea23ba0af4b26662b798923f. Original disproof by @cole-dav.
   Changes by Lucifer-St with Codex for Goldbach: separate modules, local game definition,
   formatting and version adjustments, and a List to Finset equivalence proof at the entry.
   Problem by Ruediger Jehn, OEIS A391791. Platform statement adapted from
   The Formal Conjectures Authors, FormalConjectures/OEIS/391791.lean (Apache-2.0).
-/

/- Part: Core3 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Classical
def hh (n:ℕ):ℝ:=(n:ℝ)^(-(1/4):ℝ)
def c₂:ℝ:=2*√(2/Real.pi)
def qn (n:ℕ) (s:cs8):ℕ:=(s.cs7.filter (mid n < ·)).card
def tk (n:ℕ) (s:cs8):ℝ:=token s (qn n s)
def bl (n:ℕ) (s:cs8):ℝ:=(s.cs7.card:ℝ)/2-qn n s
def um (n:ℕ) (s:cs8):ℝ:=max (-bl n s) 0
def Std (n:ℕ) (s:cs8):Prop:=s.cs7⊆ Finset.Icc 1 n∧ mid n ∉ s.cs7
def Start (D:ℝ) (n:ℕ) (s:cs8) (ℓ:Bool):Prop :=
 Std n s∧0≤ ld ℓ s∧ ld ℓ s≤ n∧ ld ℓ s≤ mid n+D*(n:ℝ)^(2/3:ℝ)
def hz (K n:ℕ):ℕ:=⌈(K:ℝ)*(n:ℝ)^(2/3:ℝ)⌉₊
def hit (n:ℕ) (s:cs8) (θ:ℝ) (h:A8):Prop :=
 h≠ []∧ used s h < mid n∧ θ≤ ct1 s h
def E3 (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (h:A8):Prop :=
 hit n s θ h∨ ¬ ct2 s ℓ h
def vE (K n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (f:A8→ ℝ):ℝ :=
 ex (hz K n) fun h=>f (cs9.stp (E3 n s ℓ θ) 0 h)
def spent (n:ℕ) (s:cs8) (θ:ℝ) (z:A8):Prop:=hit n s θ z
def F9 (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8):Prop :=
 ¬ hit n s θ z∧ ct2 s ℓ z
def returns (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8):Prop :=
 ¬ hit n s θ z∧ ¬ ct2 s ℓ z
def wv (ℓ:Bool) (z:A8):ℝ:=(z.map fun b=>if b=ℓ then (1:ℝ) else -1).sum
def I8 (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>I8 n s ℓ t+if b=ℓ∧ used s (b :: t) < mid n then 1 else 0
def ab7 (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>ab7 n s ℓ t+if b=!ℓ∧ mid n < used s (b :: t) then 1 else 0
def net (K n:ℕ) (s:cs8) (ℓ:Bool) (θ β:ℝ):ℝ :=
 vE K n s ℓ θ fun z=>if spent n s θ z then ct1 s z+β
  else if ct2 s ℓ z then tk n (run s z) else 0
def bo8:Prop:=∀ (n:ℕ) (s:cs8),Std n s→ ∀ h:A8,h.length≤ s.cs7.card →
 Std n (run s h)∧ ct6 s (qn n s) h=qn n (run s h) ∧
 (h≠ []→(ct7 s (qn n s) h↔ mid n < used s h)) ∧
 ∀ ℓ:Bool,bl n (run s h)=bl n s+wv ℓ h/2-I8 n s ℓ h+ab7 n s ℓ h
def cn5:Prop:=∀ κ:ℝ,0 < κ→ ∃ D:ℝ,∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ b:Bool),
 N≤ n→ Early κ n s→ Std n s→0≤ ld ℓ s→ ld ℓ (run s [b])≤0 →
  b=!ℓ∧ Start D n (run s [b]) (!ℓ)
def cl6:Prop:=∀ K:ℕ,1≤ K→ ∀ κ:ℝ,0 < κ→ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ Early κ n s→ Std n s →
  vE K n s ℓ θ (fun z=>if spent n s θ z then ct1 s z else tk n (run s z))≤ tk n s
def bf9:Prop:=∀ (K:ℕ) (κ:ℝ),1≤ K→0 < κ→ ∃ C:ℝ,0 < C∧ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ Early κ n s→ Std n s →
  0≤ ld ℓ s→ ld ℓ s≤ n →
  vE K n s ℓ θ (fun z=>(z.length:ℝ))≤ C*(n:ℝ)^(1/3:ℝ) ∧
  vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then 1 else 0)≤ C*(n:ℝ)^(-(1/3):ℝ) ∧
  vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0)≤ C ∧
  vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0^2)≤ C*(n:ℝ)^(1/3:ℝ) ∧
  vE K n s ℓ θ (fun z=>wv ℓ z^4)≤ C*n
def bu4:Prop:=∀ (K:ℕ) (κ:ℝ),1≤ K→0 < κ→ ∃ C:ℝ,0 < C∧ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (μ:ℝ),N≤ n→ Early κ n s→ Std n s →
  0≤ ld ℓ s→ ld ℓ s≤ n→0≤ μ→ μ*C*(n:ℝ)^(1/6:ℝ)≤1 →
  vE K n s ℓ (hh n) (fun z=>if spent n s (hh n) z then 1 else Real.exp (μ*I8 n s ℓ z)) ≤
   1+C*μ*(n:ℝ)^(1/12:ℝ)
def bu2:Prop:=∀ (K:ℕ) (κ lam:ℝ),1≤ K→0 < κ→0 < lam→ lam≤1 →
 ∃ γ:ℝ,0 < γ∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool) (μ:ℝ),N≤ n →
  Early κ n s→ Std n s→0≤ ld ℓ s→ ld ℓ s≤ n →
  (∀ h:A8,h.length≤ hz K n→ ¬ spent n s (-lam*hh n) (cs9.stp
   (E3 n s ℓ (-lam*hh n)) 0 h) →
    I8 n s ℓ (cs9.stp (E3 n s ℓ (-lam*hh n)) 0 h)=0) ∧
  (0≤ μ→ μ*(n:ℝ)^(1/6:ℝ)≤ γ →
   vE K n s ℓ (-lam*hh n) (fun z=>if returns n s ℓ (-lam*hh n) z
    then Real.exp (-μ*ab7 n s ℓ z) else 0)≤1-γ*μ*(n:ℝ)^(1/12:ℝ))
def bj5:Prop:=∃ K₀:ℕ,1≤ K₀∧ ∀ K:ℕ,K₀≤ K→ ∀ κ D:ℝ,2≤ κ→0 < D →
 ∃ κ':ℝ,0 < κ' ∧
 (∃ C:ℝ,0 < C∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n→ Early κ n s →
  Start D n s ℓ →
  (Early 2 n s→ um n s≤ κ'*(n:ℝ)^(1/3:ℝ) →
   c₂/(16*√n)≤ net K n s ℓ (hh n) 0) ∧
  -(C/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)))≤ net K n s ℓ (hh n) 0) ∧
 ∀ lam:ℝ,0 < lam→ lam≤1→ ∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n→ Early κ n s→ Start D n s ℓ →
  let p:=vE K n s ℓ (-lam*hh n) fun z=>if spent n s (-lam*hh n) z then 1 else 0
  (Early 2 n s→ um n s≤ κ'*(n:ℝ)^(1/3:ℝ) →
   c₂/(16*√n)-C*(n:ℝ)^(-(5/12):ℝ)*p ≤
    net K n s ℓ (-lam*hh n) (lam*hh n)) ∧
  -(C/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)))-C*(n:ℝ)^(-(5/12):ℝ)*p ≤
   net K n s ℓ (-lam*hh n) (lam*hh n)
def cc5:Prop:=∀ κ lam:ℝ,0 < κ→0 < lam→ lam≤1→ ∃ C:ℝ,∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8),N≤ n→ Early κ n s→ Std n s →
  (n:ℝ)^(0.37:ℝ)≤ bl n s→ -lam*hh n-C*(n:ℝ)^(-0.253:ℝ)≤ tk n s
end TwoBasket
end

/- Part: ct0 -/
noncomputable section
namespace TwoBasket.ct0
open OMA.B8 (A8 avg A9 V O6 M4)
open OMA.S_oeis_a391791
lemma O7 (r:ℝ):avg (fun _=>r)=r:=by unfold avg;ring
lemma af9 (f g:Bool→ ℝ):avg (fun b=>f b+g b)=avg f+avg g:=by
 unfold avg;ring
lemma D4 {g g':A8→ ℝ}:∀ (m:ℕ) (h:A8),
  (∀ h',h <:+ h'→ h'.length=m+h.length→ g h'=g' h') →
   A9 m h g=A9 m h g'
 | 0,h,H=>H h A06 (by simp)
 | m+1,h,H=>O6 fun b=>D4 m (b :: h) fun h' h1 h2 =>
   H h' ((A10 b h).trans h1) (by rw [h2,A02];omega)
lemma ah5 (g:A8→ ℝ) (h₀:A8):∀ (m:ℕ) (h:A8),
  A9 m (h ++ h₀) g=A9 m h fun h'=>g (h' ++ h₀)
 | 0,_=>rfl
 | m+1,h=>by
   simp only [A9]
   exact O6 fun b=>ah5 g h₀ m (b :: h)
lemma X7 (m:ℕ) (h:A8) (g:A8→ ℝ) :
  A9 m h g=ex m fun h'=>g (h' ++ h):=ah5 g h m []
lemma bk8 (m:ℕ) (g:A8→ ℝ) :
  ex (m+1) g=avg fun b=>ex m fun h=>g (h ++ [b]):=by
 simp only [ex,A9]
 exact O6 fun b=>X7 m [b] g
lemma ak3 {G:A8→ ℝ} {N:ℕ}
  (H:∀ h:A8,h.length < N→ G h=avg fun b=>G (b :: h)):∀ (m:ℕ) (h:A8),
  m+h.length≤ N→ A9 m h G=G h
 | 0,_,_=>rfl
 | m+1,h,hm=>by
   rw [H h (by omega)]
   exact O6 fun b=>ak3 H m (b :: h)
    (by rw [A02];omega)
lemma aq8 (f:A8→ ℝ) (h:A8):∀ h':A8,
  B5 f (h' ++ h)=B5 (fun t=>f (t ++ h)) h'+B5 f h
 | []=>by simp [B5]
 | b :: h'=>by
   simp only [A28,B5,aq8 f h h'];ring
@[simp] lemma S5 (s:cs8) (b:Bool) (c:ℕ):(s.put b c).cs7=s.cs7.erase c:=by
 cases b <;> rfl
lemma U8 (s:cs8) (b:Bool) (c:ℕ) :
  ((s.put b c).lead:ℝ)=s.lead+sg b*c:=by
 cases b <;> simp [cs8.put,cs8.lead,sg] <;> ring
lemma az5 {s:cs8} {k:ℕ} (hk:s.cs7.card=k) (b:Bool) :
  ct3 s b=best k s.cs7 s.x s.y b:=by subst hk;rfl
lemma G7 {s:cs8} (hs:s.cs7.Nonempty) (b:Bool):ct3 s b∈ s.cs7:=by
 obtain ⟨k,hk⟩:=A59 (Finset.card_pos.mpr hs).ne'
 rw [az5 hk]
 have h:=K5 k s.cs7 s.x s.y hs
 cases b
 ·exact h.2.1
 ·exact h.1.1
lemma ah6 {s:cs8} {b:Bool} {c:ℕ} (hc:c∈ s.cs7) :
  (s.put b c).cs7.card=s.cs7.card-1:=by
 rw [S5,A24 hc]
def ba8 (s:cs8):Plan:=fun h b=>ct3 (run s h) b
lemma am6 (s:cs8):∀ h:A8,S9 (ba8 s) s h=run s h
 | []=>rfl
 | b :: h=>by simp only [S9,run,ba8,am6 s h]
lemma ao2 (τ:Plan) (s:cs8):∀ h:A8,(S9 τ s h).cs7⊆ s.cs7
 | []=>Finset.Subset.refl _
 | b :: h=>by
   simp only [S9,S5]
   exact (B54 _ _).trans (ao2 τ s h)
lemma E9 (s:cs8) (h:A8):(run s h).cs7⊆ s.cs7:=by
 rw [← am6];exact ao2 _ s h
lemma E4 (s:cs8):∀ h:A8,(run s h).cs7.card=s.cs7.card-h.length
 | []=>rfl
 | b :: h=>by
   have ih:=E4 s h
   simp only [run,A02]
   rcases Finset.eq_empty_or_nonempty (run s h).cs7 with h0 | h0
   ·rw [h0,C07] at ih
    rw [S5,h0,Finset.erase_empty,C07];omega
   ·rw [ah6 (G7 h0 b),ih];omega
lemma ag9 {s:cs8} {h:A8} (hl:h.length < s.cs7.card) :
  (run s h).cs7.Nonempty:=by
 rw [← B08,E4];omega
lemma aa0 {s:cs8} {h:A8} (hl:h.length < s.cs7.card) (b:Bool) :
  ct3 (run s h) b∈(run s h).cs7:=G7 (ag9 hl) b
lemma H7 (s:cs8) (h:A8):∀ h':A8,run s (h' ++ h)=run (run s h) h'
 | []=>rfl
 | b :: h'=>by simp only [A28,run,H7 s h h']
lemma bq9 (s:cs8) (h:A8) {h':A8} (hne:h'≠ []) :
  ct1 s (h' ++ h)=ct1 (run s h) h':=by
 cases h' with
 | nil=>exact absurd rfl hne
 | cons b t=>simp only [A28,ct1,run,H7]
def total (s:cs8):ℝ:=s.x+s.y+∑ i∈ s.cs7,(i:ℝ)
lemma ao5 {s:cs8} {c:ℕ} (hc:c∈ s.cs7) (b:Bool) :
  total (s.put b c)=total s:=by
 have:=B27 s.cs7 (fun i:ℕ=>(i:ℝ)) hc
 cases b <;> simp only [total,cs8.put] <;> push_cast <;> linarith
lemma V5 {s:cs8} {k:ℕ} (hk:s.cs7.card=k) :
  value s=2*(U k s.cs7 s.x s.y:ℝ)/2^k-total s:=by subst hk;rfl
lemma at6 {s:cs8} {k:ℕ} (hk:s.cs7.card=k) :
  q1 s=(P k s.cs7 s.x s.y:ℝ)/2^k-1:=by
 subst hk
 have h:(P s.cs7.card s.cs7 s.x s.y:ℝ)+Q s.cs7.card s.cs7 s.x s.y
   = 2^(s.cs7.card+1):=by exact_mod_cast P_add_Q s.cs7.card s.cs7 s.x s.y
 rw [q1,eq_sub_of_add_eq' h,A54]
 field_simp
 ring
lemma br0 {s:cs8} {k:ℕ} (hk:s.cs7.card=k) :
  q1 s=1-(Q k s.cs7 s.x s.y:ℝ)/2^k:=by
 have h:(P k s.cs7 s.x s.y:ℝ)+Q k s.cs7 s.x s.y
   = 2^(k+1):=by exact_mod_cast P_add_Q k s.cs7 s.x s.y
 rw [at6 hk,eq_sub_of_add_eq h,A54]
 field_simp
 ring
lemma bt4 {s:cs8} {k:ℕ} (hk:s.cs7.card=k) (i:ℕ) :
  rho i s=(R i k s.cs7 s.x s.y:ℝ)/2^k-1:=by subst hk;rfl
lemma cb1 {s:cs8} (hs:s.cs7.Nonempty) :
  value s=avg fun b=>value (s.put b (ct3 s b)):=by
 obtain ⟨k,hk⟩:=A59 (Finset.card_pos.mpr hs).ne'
 have hc:=fun b=>G7 hs b
 have h:=K5 k s.cs7 s.x s.y hs
 have h1:=fun b=>V5 (s:=s.put b (ct3 s b)) (k:=k) (by rw [ah6 (hc b),hk];rfl)
 simp only [avg]
 rw [h1 true,h1 false,ao5 (hc true),ao5 (hc false),V5 hk]
 simp only [az5 hk,cs8.put]
 simp only [B35,U]
 rw [h.1.2,h.2.2]
 push_cast
 simp only [A54]
 field_simp
 ring
lemma bq1 {s:cs8} (c:Bool→ ℕ) (hc:∀ b,c b∈ s.cs7) :
  (avg fun b=>value (s.put b (c b)))≤ value s:=by
 have hs:s.cs7.Nonempty:=⟨_,hc true⟩
 obtain ⟨k,hk⟩:=A59 (Finset.card_pos.mpr hs).ne'
 have h1:=fun b=>V5 (s:=s.put b (c b)) (k:=k) (by rw [ah6 (hc b),hk];rfl)
 simp only [avg]
 rw [h1 true,h1 false,ao5 (hc true),ao5 (hc false),V5 hk]
 simp only [cs8.put]
 simp only [B35,U]
 have g1:=A90 (f:=fun c=>U k (s.cs7.erase c) (s.x+c) s.y) (hc true)
 have g2:=A90 (f:=fun c=>U k (s.cs7.erase c) s.x (s.y+c)) (hc false)
 have g:=A37 g1 g2
 have g':((U k (s.cs7.erase (c true)) (s.x+c true) s.y
   + U k (s.cs7.erase (c false)) s.x (s.y+c false):ℕ):ℝ)≤ _:=Nat.cast_le.mpr g
 have hp:(0:ℝ)<2^k:=by positivity
 have:=A79 g' hp.le
 push_cast at this ⊢
 simp only [A54]
 rw [C13] at this
 have e:∀ a:ℝ,2*a/(2^k*2)=a/2^k:=fun a=>by field_simp
 have e':∀ a:ℝ,2*a/2^k=2*(a/2^k):=fun a=>by ring
 rw [e,e',e']
 linarith
lemma bk7 {s:cs8} (hs:s.cs7.Nonempty) :
  q1 s=avg fun b=>q1 (s.put b (ct3 s b)):=by
 obtain ⟨k,hk⟩:=A59 (Finset.card_pos.mpr hs).ne'
 have hc:=fun b=>G7 hs b
 have h1:=fun b=>at6 (s:=s.put b (ct3 s b)) (k:=k) (by rw [ah6 (hc b),hk];rfl)
 simp only [avg]
 rw [h1 true,h1 false,at6 hk]
 simp only [az5 hk,cs8.put]
 simp only [B35,P,S8]
 push_cast
 simp only [A54]
 field_simp
 ring
lemma an5 {s:cs8} (hs:s.cs7.Nonempty) (i:ℕ) :
  rho i s=avg fun b=>if ct3 s b=i then sg b*q1 (s.put b (ct3 s b))
   else rho i (s.put b (ct3 s b)):=by
 obtain ⟨k,hk⟩:=A59 (Finset.card_pos.mpr hs).ne'
 have hc:=fun b=>G7 hs b
 have hk':=fun b=>show (s.put b (ct3 s b)).cs7.card=k by rw [ah6 (hc b),hk];rfl
 simp only [avg,bt4 hk,bt4 (hk' _),at6 (hk' true),br0 (hk' false)]
 simp only [az5 hk,cs8.put,sg]
 simp only [B35,R,P,Q,ad9]
 push_cast
 simp only [A54]
 split_ifs with h1 h2 h2 <;> (try simp only [h1,h2]) <;> field_simp <;> ring
lemma bt5 {s:cs8} (hs:s.cs7.card=0):q1 s=win s:=by
 rw [at6 hs]
 simp only [P,S8,win]
 split_ifs <;> norm_num
lemma bl9 {s:cs8} (hs:s.cs7.card=0):value s = |(s.lead:ℝ)| := by
 rw [V5 hs,total,Finset.card_eq_zero.mp hs]
 simp only [U,cs8.lead,Finset.sum_empty]
 push_cast
 rcases A52 (s.x:ℝ) s.y with h | h
 ·rw [B07 h,B12 (by linarith)];ring
 ·rw [A91 h,A34 (by linarith)];ring
lemma ah1 {p:cs8→ Prop} (h0:∀ s:cs8,s.cs7.card=0→ p s)
  (h1:∀ s:cs8,s.cs7.Nonempty→(∀ b,p (s.put b (ct3 s b)))→ p s) (s:cs8) :
  p s:=by
 induction hk:s.cs7.card generalizing s with
 | zero=>exact h0 s hk
 | succ k ih =>
   have hs:s.cs7.Nonempty:=Finset.card_pos.mp (by omega)
   exact h1 s hs fun b=>ih _ (by rw [ah6 (G7 hs b),hk];rfl)
lemma al6 {f:Bool→ ℝ} {r:ℝ} (h:∀ b,|f b| ≤ r) : |avg f| ≤ r:=by
 have h1:=abs_le.mp (h true)
 have h2:=abs_le.mp (h false)
 unfold avg
 exact abs_le.mpr ⟨by linarith [h1.1,h2.1],by linarith [h1.2,h2.2]⟩
lemma P9 (b:Bool) (r:ℝ) : |sg b*r| = |r| := by cases b <;> simp [sg]
lemma bh0 (s:cs8) : |win s| ≤ 1:=by
 unfold win;split_ifs <;> norm_num
lemma O5 (s:cs8) : |q1 s| ≤ 1:=by
 induction s using ah1 with
 | h0 s hs=>rw [bt5 hs];exact bh0 s
 | h1 s hs ih=>rw [bk7 hs];exact al6 ih
lemma at0 (i:ℕ) (s:cs8) : |rho i s| ≤ 1:=by
 induction s using ah1 with
 | h0 s hs=>rw [bt4 hs];simp [R,ad9]
 | h1 s hs ih =>
   rw [an5 hs]
   refine al6 fun b=>?_
   split_ifs
   ·rw [P9];exact O5 _
   ·exact ih b
def cu0 (s:cs8):cs8:=⟨s.cs7,s.y,s.x⟩
@[simp] lemma cr2 (s:cs8):(cu0 s).cs7=s.cs7:=rfl
@[simp] lemma mirror_mirror (s:cs8):cu0 (cu0 s)=s:=rfl
lemma bb4 (s:cs8):(cu0 s).lead=-s.lead:=by
 simp only [cu0,cs8.lead];ring
lemma V6 (b:Bool):sg (!b)=-sg b:=by cases b <;> simp [sg]
lemma bp6 (s:cs8):value (cu0 s)=value s:=by
 rw [V5 (s:=cu0 s) rfl,V5 (s:=s) rfl]
 simp only [cu0,total,Z1 _ _ s.y s.x]
 ring
lemma bl6 (s:cs8):q1 (cu0 s)=-q1 s:=by
 rw [at6 (s:=cu0 s) rfl,br0 (s:=s) rfl]
 simp only [cu0,P,Q,au1 _ _ s.y s.x]
 ring
lemma al8 {s:cs8} (hs:s.lead=0):q1 s=0:=by
 have h:cu0 s=s:=by
  have:s.x=s.y:=by unfold cs8.lead at hs;omega
  refine cs8.ext3 ?_ ?_ ?_ <;> simp [cu0,this]
 have:=bl6 s
 rw [h] at this
 linarith
lemma bu8 (s:cs8) (x' y':ℕ) :
  value s+(((x':ℝ)-y')-s.lead)*q1 s≤ value ⟨s.cs7,x',y'⟩:=by
 have h:=S6 K5 s.cs7.card s.cs7 s.x s.y x' y' rfl
 have h':2*(U s.cs7.card s.cs7 s.x s.y:ℝ)+((x':ℝ)-s.x)*P s.cs7.card s.cs7 s.x s.y
   + ((y':ℝ)-s.y)*Q s.cs7.card s.cs7 s.x s.y≤2*U s.cs7.card s.cs7 x' y':=by
  exact_mod_cast h
 have hp:(0:ℝ)<2^s.cs7.card:=by positivity
 have h2:=A79 h' hp.le
 have e1:=at6 (s:=s) rfl
 have e2:=br0 (s:=s) rfl
 rw [C13,C13,B36 ((x':ℝ)-s.x),B36 ((y':ℝ)-s.y),
  show (P s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card=q1 s+1 by linarith,
  show (Q s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card=1-q1 s by linarith] at h2
 rw [V5 (s:=s) rfl,V5 (s:=⟨s.cs7,x',y'⟩) rfl]
 simp only [total,cs8.lead]
 push_cast
 linarith
lemma aj2 {s:cs8} {h:A8} (hl:h.length < s.cs7.card) :
  q1 (run s h)=avg fun b=>q1 (run s (b :: h)):=bk7 (ag9 hl)
lemma bu1 {s:cs8} {h:A8} (hl:h.length < s.cs7.card) (i:ℕ) :
  rho i (run s h)=avg fun b =>
   if used s (b :: h)=i then ct1 s (b :: h) else rho i (run s (b :: h)) :=
 an5 (ag9 hl) i
lemma edge:bt9:=fun s h hl=>by
 rw [← ak3 (G:=fun h=>q1 (run s h)) (N:=s.cs7.card)
  (fun _=>aj2) (s.cs7.card-h.length) h (by omega)]
 exact D4 _ _ fun h' _ h2=>bt5 (by rw [E4];omega)
lemma payoff:at4:=by
 intro s
 induction s using ah1 with
 | h0 s hs =>
   rw [bl9 hs,bt5 hs,Finset.card_eq_zero.mp hs,Finset.sum_empty,A70]
   unfold win cs8.lead
   push_cast
   split_ifs with h1 h2
   ·rw [A74,A75];rw [sub_pos];exact_mod_cast h1
   ·simp [h2]
   ·have:(s.x:ℝ)≤ s.y:=by exact_mod_cast not_lt.mp h1
    rw [B12 (by linarith)];ring
 | h1 s hs ih =>
   have key:∀ b,∑ i∈ s.cs7,(i:ℝ)*(if ct3 s b=i then sg b*q1 (s.put b (ct3 s b))
     else rho i (s.put b (ct3 s b)))=ct3 s b*(sg b*q1 (s.put b (ct3 s b)))
     + ∑ i∈ s.cs7.erase (ct3 s b),(i:ℝ)*rho i (s.put b (ct3 s b)):=fun b=>by
    rw [← B27 _ _ (G7 hs b),A09 rfl]
    congr 1
    exact A42 rfl fun i hi=>by rw [A08 (B41 hi).symm]
   have e:∑ i∈ s.cs7,(i:ℝ)*rho i s=avg fun b=>∑ i∈ s.cs7,(i:ℝ) *
     (if ct3 s b=i then sg b*q1 (s.put b (ct3 s b))
      else rho i (s.put b (ct3 s b))):=by
    simp only [avg]
    rw [← A96,Finset.sum_div]
    refine A42 rfl fun i _=>?_
    rw [an5 hs i];simp only [avg];ring
   rw [e,cb1 hs,bk7 hs]
   simp only [key,ih,S5,U8,avg]
   ring
lemma bx8 (s:cs8) (i:ℕ):∀ (m:ℕ) (h:A8),m+h.length=s.cs7.card →
  A9 m h (B5 fun h=>if used s h=i then ct1 s h else 0)
   = B5 (fun h=>if used s h=i then ct1 s h else 0) h
    + if i∈(run s h).cs7 then rho i (run s h) else 0
 | 0,h,hm=>by
   have:(run s h).cs7=∅:=by rw [← B97,E4];omega
   simp [A9,this]
 | m+1,h,hm=>by
   have hl:h.length < s.cs7.card:=by omega
   have ih:=fun b=>bx8 s i m (b :: h) (by rw [A02];omega)
   have hb:∀ b,A9 m (b :: h) (B5 fun h=>if used s h=i then ct1 s h else 0)
     = B5 (fun h=>if used s h=i then ct1 s h else 0) h
      + if i∈(run s h).cs7 then (if used s (b :: h)=i then ct1 s (b :: h)
        else rho i (run s (b :: h))) else 0:=fun b=>by
    have hmem:i∈(run s (b :: h)).cs7↔ i≠ used s (b :: h)∧ i∈(run s h).cs7:=by
     simp only [run,S5,used,A87]
    have hu:used s (b :: h)∈(run s h).cs7:=aa0 hl b
    rw [ih b]
    simp only [B5,hmem]
    by_cases h1:used s (b :: h)=i
    ·subst h1;simp [hu];ring
    ·simp [h1,Ne.symm h1]
   simp only [A9,hb]
   rw [af9,O7]
   congr 1
   split_ifs
   ·exact (bu1 hl i).symm
   ·exact O7 0
lemma be8:aq0:=fun s i hi=>by
 have h:=bx8 s i s.cs7.card [] (by simp)
 simp only [run,hi,if_true,B5,A84] at h
 exact h.symm
end TwoBasket.ct0
end

/- Part: Order -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open OMA.S_oeis_a391791
def next (s:cs8) (b:Bool):cs8:=s.put b (ct3 s b)
lemma G7 {s:cs8} {k:ℕ} (hk:s.cs7.card=k+1) (b:Bool):ct3 s b∈ s.cs7:=by
 have hne:s.cs7.Nonempty:=Finset.card_pos.mp (by omega)
 have h:=K5 k s.cs7 s.x s.y hne
 unfold ct3
 rw [hk]
 cases b
 ·exact h.2.1
 ·exact h.1.1
lemma aj7 (s:cs8) (b:Bool):(next s b).cs7=s.cs7.erase (ct3 s b):=by
 cases b <;> rfl
lemma Y0 {s:cs8} {k:ℕ} (hk:s.cs7.card=k+1) (b:Bool) :
  (next s b).cs7.card=k:=by
 rw [aj7,A24 (G7 hk b)];omega
lemma bk1 (s:cs8):(P s.cs7.card s.cs7 s.x s.y:ℝ)+Q s.cs7.card s.cs7 s.x s.y
  = 2*2^s.cs7.card:=by
 have h:=P_add_Q s.cs7.card s.cs7 s.x s.y
 rw [A54] at h
 have h':(P s.cs7.card s.cs7 s.x s.y:ℝ)+Q s.cs7.card s.cs7 s.x s.y
  = 2^s.cs7.card*2:=by exact_mod_cast h
 linarith
lemma bx0 (s:cs8) :
  q1 s=(P s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card-1:=by
 have h:=bk1 s
 have hp:(0:ℝ)<2^s.cs7.card:=by positivity
 unfold q1
 rw [A54]
 field_simp
 linarith
lemma bw7 (s:cs8) :
  -q1 s=(Q s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card-1:=by
 have h:=bk1 s
 have hp:(0:ℝ)<2^s.cs7.card:=by positivity
 unfold q1
 rw [A54]
 field_simp
 linarith
lemma bh3:bc6:=by
 intro s b i hi
 obtain ⟨hic,hiS⟩:=Finset.mem_erase.mp hi
 obtain ⟨k,hk⟩:∃ k,s.cs7.card=k+1 :=
  A59 (Finset.card_pos.mpr ⟨i,hiS⟩).ne'
 have hc:=G7 hk b
 have hcard:=Y0 hk b
 have hrun:run s [b]=next s b:=rfl
 have hset:insert (ct3 s b) ((s.cs7.erase (ct3 s b)).erase i)=s.cs7.erase i:=by
  rw [B66,Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hic,hc⟩)]
 have hne:s.cs7.Nonempty:=⟨i,hiS⟩
 have hopt:=K5 k s.cs7 s.x s.y hne
 have hp:(0:ℝ)<2^k:=by positivity
 obtain ⟨W,hW,hkey⟩:∃ W:ℕ,ct1 s [b]=(W:ℝ)/2^k-1 ∧
   ((i:ℤ)-ct3 s b)*((W:ℤ)-R i k (next s b).cs7 (next s b).x (next s b).y)≤0:=by
  cases b
  ·refine ⟨Q k (next s false).cs7 (next s false).x (next s false).y,?_,?_⟩
   ·have:=bw7 (next s false)
    rw [hcard] at this
    simp only [ct1,hrun,sg,A39,if_false]
    linarith
   ·have h:=swap k (s.cs7.erase (ct3 s false)) i (ct3 s false) s.x (s.y+ct3 s false)
     s.x (s.y+i) (by rw [← aj7];exact hcard) hi (B51 _ _)
    rw [hset] at h
    have g:=A90 (f:=fun c=>U k (s.cs7.erase c) s.x (s.y+c)) hiS
    rw [hopt.2.2] at g
    have hcoin:best (k+1) s.cs7 s.x s.y false=ct3 s false:=by unfold ct3;rw [hk]
    rw [hcoin] at g
    have g':=Int.ofNat_le.mpr g
    simp only [next,cs8.put,A39,if_false]
    push_cast at h g' ⊢
    linarith
  ·refine ⟨P k (next s true).cs7 (next s true).x (next s true).y,?_,?_⟩
   ·have:=bx0 (next s true)
    rw [hcard] at this
    simp only [ct1,hrun,sg,if_true]
    linarith
   ·have h:=swap k (s.cs7.erase (ct3 s true)) i (ct3 s true) (s.x+ct3 s true) s.y
     (s.x+i) s.y (by rw [← aj7];exact hcard) hi (B51 _ _)
    rw [hset] at h
    have g:=A90 (f:=fun c=>U k (s.cs7.erase c) (s.x+c) s.y) hiS
    rw [hopt.1.2] at g
    have hcoin:best (k+1) s.cs7 s.x s.y true=ct3 s true:=by unfold ct3;rw [hk]
    rw [hcoin] at g
    have g':=Int.ofNat_le.mpr g
    simp only [next,cs8.put,if_true]
    push_cast at h g' ⊢
    linarith
 rw [hW,hrun,rho,hcard]
 constructor
 ·intro hlt
  have hneg:(i:ℤ)-ct3 s b<0:=by omega
  have h0:(R i k (next s b).cs7 (next s b).x (next s b).y:ℤ)≤ W:=by
   by_contra hcon
   have:=mul_pos_of_neg_of_neg hneg (sub_neg.mpr (not_le.mp hcon))
   linarith
  have h1:(R i k (next s b).cs7 (next s b).x (next s b).y:ℝ)≤ W:=by exact_mod_cast h0
  gcongr
 ·intro hlt
  have hpos:(0:ℤ)<(i:ℤ)-ct3 s b:=by omega
  have h0:(W:ℤ)≤ R i k (next s b).cs7 (next s b).x (next s b).y:=by
   have:=nonpos_of_mul_nonpos_right hkey hpos
   linarith
  have h1:(W:ℝ)≤ R i k (next s b).cs7 (next s b).x (next s b).y:=by exact_mod_cast h0
  gcongr
lemma am1 (s:cs8) (b:Bool) (h:0≤ sg b*(s.lead:ℝ)) (h0:s.lead≠0) :
  0≤ sg b*q1 s:=by
 have hs:=S6 K5 s.cs7.card s.cs7 s.x s.y s.y s.x rfl
 rw [Z1 s.cs7.card s.cs7 s.y s.x] at hs
 have hs':(s.lead:ℤ)*((Q s.cs7.card s.cs7 s.x s.y:ℤ)
   - P s.cs7.card s.cs7 s.x s.y)≤0:=by
  simp only [P,Q,cs8.lead];linarith
 have hr:(s.lead:ℝ)*((Q s.cs7.card s.cs7 s.x s.y:ℝ)
   - P s.cs7.card s.cs7 s.x s.y)≤0:=by exact_mod_cast hs'
 have hl:(s.lead:ℝ)≠0:=by exact_mod_cast h0
 unfold q1
 rw [← B36]
 apply B60 _ (by positivity)
 cases b
 ·simp only [sg,A39,if_false] at h ⊢
  have:(s.lead:ℝ)<0:=C27 (by linarith) hl
  nlinarith
 ·simp only [sg,if_true] at h ⊢
  have:0<(s.lead:ℝ):=C27 (by linarith) hl.symm
  nlinarith
lemma ab8 (s:cs8) (b:Bool) (h:sg b*(s.lead:ℝ)≤0):sg b*q1 s≤0:=by
 by_cases h0:s.lead=0
 ·have hxy:s.x=s.y:=by unfold cs8.lead at h0;omega
  have:q1 s=0:=by unfold q1;rw [hxy,bn3];simp
  rw [this,A85]
 ·have hsg:sg (!b)=-sg b:=by cases b <;> simp [sg]
  have:=am1 s (!b) (by rw [hsg];linarith) h0
  rw [hsg] at this;linarith
lemma bq2 {s:cs8} {k:ℕ} (hk:s.cs7.card=k+1) :
  q1 s=avg fun b=>q1 (next s b):=by
 have h1:=Y0 hk true
 have h2:=Y0 hk false
 have hc1:best (k+1) s.cs7 s.x s.y true=ct3 s true:=by unfold ct3;rw [hk]
 have hc2:best (k+1) s.cs7 s.x s.y false=ct3 s false:=by unfold ct3;rw [hk]
 unfold avg q1
 beta_reduce
 rw [h1,h2,hk]
 simp only [P,Q,S8,X5,hc1,hc2,next,cs8.put,if_true,A39,if_false]
 push_cast
 rw [A54 (2:ℝ) (k+1)]
 field_simp
 ring
lemma ag5 (s:cs8) (b:Bool):sg b*q1 s≤1:=by
 have h:=bk1 s
 have hp:(0:ℝ)<2^s.cs7.card:=by positivity
 have hP:(0:ℝ)≤ P s.cs7.card s.cs7 s.x s.y:=A04 _
 have hQ:(0:ℝ)≤ Q s.cs7.card s.cs7 s.x s.y:=A04 _
 cases b
 ·simp only [sg,A39,if_false,neg_one_mul]
  rw [bw7,C08,A17 hp];linarith
 ·simp only [sg,if_true,A82]
  rw [bx0,C08,A17 hp];linarith
lemma D8 {g:A8→ ℝ} (hg:∀ h,0≤ g h):∀ (k:ℕ) (h:A8),0≤ A9 k h g
 | 0,h=>hg h
 | k+1,h=>by
   have h1:=D8 hg k (true :: h)
   have h2:=D8 hg k (false :: h)
   simp only [A9,avg];linarith
lemma bf3 (s:cs8):∀ (k:ℕ) (h:A8),(run s h).cs7.card=k →
  (∀ h',h' <:+ h→0<(run s h').lead) →
  q1 (run s h)≤ A9 k h
   (Set.indicator {h | ∀ h',h' <:+ h→0 < (run s h').lead} fun _=>1)
 | 0,h,_,hpos=>by
   have:=ag5 (run s h) true
   simp only [sg,if_true,A82] at this
   simp only [A9]
   rw [A15 (by exact hpos)]
   exact this
 | k+1,h,hk,hpos=>by
   rw [bq2 hk]
   simp only [A9]
   refine OMA.B8.M4 fun b=>?_
   by_cases hb:0<(run s (b :: h)).lead
   ·refine bf3 s k (b :: h) (Y0 hk b) fun h' hh'=>?_
    rcases List.suffix_cons_iff.mp hh' with rfl | hh'
    ·exact hb
    ·exact hpos h' hh'
   ·have h1:q1 (next (run s h) b)≤0:=by
     have hle:((run s (b :: h)).lead:ℝ)≤0:=by exact_mod_cast not_lt.mp hb
     have:=ab8 (run s (b :: h)) true (by simpa [sg] using hle)
     simp only [sg,if_true,A82] at this
     exact this
    exact h1.trans (D8
     (fun h=>B86 (fun _ _=>A71) h) k (b :: h))
lemma ce0:bv7:=by
 intro s hs
 have hs':(0:ℝ) < s.lead:=by exact_mod_cast hs
 constructor
 ·have:=am1 s true (by simpa [sg] using hs'.le) hs.ne'
  simpa [sg] using this
 ·refine bf3 s s.cs7.card [] rfl fun h' hh'=>?_
  rw [List.suffix_nil.mp hh']
  exact hs
def stay (b:Bool):ℕ→ cs8→ ℝ
 | 0,s=>if 0 < sg b*(s.lead:ℝ) then 1 else 0
 | k+1,s=>if 0 < sg b*(s.lead:ℝ) then avg fun b'=>stay b k (next s b') else 0
lemma aa6 (b:Bool):∀ (k:ℕ) (s:cs8),0≤ stay b k s
 | 0,s=>by simp only [stay];split_ifs <;> norm_num
 | k+1,s=>by
   have h1:=aa6 b k (next s true)
   have h2:=aa6 b k (next s false)
   simp only [stay,avg];split_ifs <;> linarith
lemma am5 (b:Bool):∀ (k:ℕ) (s:cs8),s.cs7.card=k→ sg b*q1 s≤ stay b k s
 | 0,s,_=>by
   simp only [stay]
   split_ifs with h
   ·exact ag5 s b
   ·exact ab8 s b (not_lt.mp h)
 | k+1,s,hk=>by
   simp only [stay]
   split_ifs with h
   ·have h1:=am5 b k (next s true) (Y0 hk true)
    have h2:=am5 b k (next s false) (Y0 hk false)
    rw [bq2 hk]
    simp only [avg] at *
    linarith
   ·exact ab8 s b (not_lt.mp h)
lemma bl0 (b:Bool) (k:ℕ) (s:cs8) :
  stay b (k+1) s=avg fun b'=>if 0 < sg b*(s.lead:ℝ) then stay b k (next s b') else 0:=by
 simp only [stay,avg];split_ifs <;> simp
def Takes (s:cs8) (h:A8):Prop :=
 ∃ b t,h=b :: t∧ sg b*((run s t).lead:ℝ)≤0∧0 < sg b*((run s h).lead:ℝ) ∧
  1/2 < ct1 s h
lemma ao8 (s:cs8):∀ (k:ℕ) (h:A8),(run s h).cs7.card=k →
  A9 k h (B5 fun h=>Set.indicator {h | Takes s h} (fun _=>(1:ℝ)) h)
   + 2*(stay true k (run s h)+stay false k (run s h))
   ≤ B5 (fun h=>Set.indicator {h | Takes s h} (fun _=>(1:ℝ)) h) h+2
 | 0,h,_=>by
   simp only [A9,stay,sg,if_true,A39,if_false]
   split_ifs <;> linarith
 | k+1,h,hk=>by
   have step:∀ b:Bool,
     A9 k (b :: h) (B5 fun h=>Set.indicator {h | Takes s h} (fun _=>(1:ℝ)) h)
     + 2*((if 0 < sg true*((run s h).lead:ℝ) then stay true k (next (run s h) b) else 0)
      + (if 0 < sg false*((run s h).lead:ℝ) then stay false k (next (run s h) b) else 0))
     ≤ B5 (fun h=>Set.indicator {h | Takes s h} (fun _=>(1:ℝ)) h) h+2:=by
    intro b
    have ih:=ao8 s k (b :: h) (Y0 hk b)
    have hT:=aa6 true k (next (run s h) b)
    have hF:=aa6 false k (next (run s h) b)
    have hrun:run s (b :: h)=next (run s h) b:=rfl
    rw [hrun] at ih
    simp only [B5] at ih
    by_cases ht:Takes s (b :: h)
    ·rw [A15 (by exact ht)] at ih
     obtain ⟨b',t,heq,hle,-,hhalf⟩:=ht
     obtain ⟨rfl,rfl⟩:=List.cons.inj heq
     have he:=am5 b k (next (run s h) b) (Y0 hk b)
     have ho:ct1 s (b :: h)=sg b*q1 (next (run s h) b):=rfl
     rw [ho] at hhalf
     cases b
     ·rw [A08 (not_lt.mpr hle)]
      split_ifs <;> linarith
     ·rw [A08 (not_lt.mpr hle)]
      split_ifs <;> linarith
    ·rw [A23 (by exact ht)] at ih
     split_ifs <;> linarith
   have h1:=step true
   have h2:=step false
   rw [bl0,bl0]
   simp only [A9,avg] at *
   linarith
lemma cf5:bw1:=by
 intro s
 have h:=ao8 s s.cs7.card [] rfl
 have h1:=aa6 true s.cs7.card (run s [])
 have h2:=aa6 false s.cs7.card (run s [])
 simp only [B5] at h
 have h3:A9 s.cs7.card [] (B5 fun h=>Set.indicator {h | Takes s h}
   (fun _=>(1:ℝ)) h)≤2:=by linarith
 exact h3
end TwoBasket
end

/- Part: Value -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open OMA.S_oeis_a391791
namespace Value
lemma af9 (f g:Bool→ ℝ):avg (fun b=>f b+g b)=avg f+avg g:=by unfold avg;ring
lemma cl9 (c:ℝ) (f:Bool→ ℝ):avg (fun b=>c*f b)=c*avg f:=by unfold avg;ring
lemma C5 {f g:A8→ ℝ}:∀ (m:ℕ) (h:A8),
  (∀ h':A8,h'.length=h.length+m→ f h'≤ g h')→ A9 m h f≤ A9 m h g
 | 0,h,H=>H h (by simp)
 | m+1,h,H=>OMA.B8.M4 fun b =>
   C5 m (b :: h) fun h' hl=>H h' (by simp at hl;omega)
lemma D4 {f g:A8→ ℝ} (m:ℕ) (h:A8)
  (H:∀ h':A8,h'.length=h.length+m→ f h'=g h'):A9 m h f=A9 m h g :=
 B20 (C5 m h fun h' hl=>(H h' hl).le)
  (C5 m h fun h' hl=>(H h' hl).ge)
lemma C9 (f g:A8→ ℝ):∀ (m:ℕ) (h:A8),
  A9 m h (fun h=>f h+g h)=A9 m h f+A9 m h g
 | 0,_=>rfl
 | m+1,h=>by simp only [A9,C9 f g m,af9]
lemma O9 (c:ℝ) (f:A8→ ℝ):∀ (m:ℕ) (h:A8),
  A9 m h (fun h=>c*f h)=c*A9 m h f
 | 0,_=>rfl
 | m+1,h=>by simp only [A9,O9 c f m,cl9]
lemma Q8 {ι:Type*} (S:Finset ι) (f:ι→ A8→ ℝ) (m:ℕ) (h:A8) :
  A9 m h (fun h=>∑ i∈ S,f i h)=∑ i∈ S,A9 m h (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp [OMA.B8.C8]
 | insert a S ha ih=>simp only [B69 ha,C9,ih]
def rem (f:A8→ ℝ):ℕ→ A8→ ℝ
 | 0,_=>0
 | m+1,h=>avg fun b=>f (b :: h)+rem f m (b :: h)
lemma ab5 (f:A8→ ℝ):∀ (m:ℕ) (h:A8),
  A9 m h (B5 f)=B5 f h+rem f m h
 | 0,h=>by simp [A9,rem]
 | m+1,h=>by
   simp only [A9,ab5 f m,rem,B5,avg];ring
lemma ad4 (f:A8→ ℝ) (m:ℕ):ex m (B5 f)=rem f m []:=by
 simp [ex,ab5,B5]
lemma ae6 {f g:A8→ ℝ}:∀ h:A8,
  (∀ h':A8,h'≠ []→ h'.length≤ h.length→ f h'=g h')→ B5 f h=B5 g h
 | [],_=>rfl
 | b :: h,H=>by
   simp only [B5]
   rw [H (b :: h) (by simp) A12,ae6 h fun h' h0 hl=>H h' h0 (by simp;omega)]
lemma an1 {f g:A8→ ℝ} (H:∀ h,f h≤ g h):∀ h:A8,B5 f h≤ B5 g h
 | []=>A12
 | _ :: h=>A37 (H _) (an1 H h)
lemma T8 (c:ℝ) (f:A8→ ℝ):∀ h:A8,
  B5 (fun h=>c*f h) h=c*B5 f h
 | []=>by simp [B5]
 | b :: h=>by simp only [B5,T8 c f h];ring
lemma aq5 (f g:A8→ ℝ):∀ h:A8,
  B5 (fun h=>f h-g h) h=B5 f h-B5 g h
 | []=>by simp [B5]
 | b :: h=>by simp only [B5,aq5 f g h];ring
lemma bb1 {ι:Type*} (S:Finset ι) (f:ι→ A8→ ℝ):∀ h:A8,
  B5 (fun h=>∑ i∈ S,f i h) h=∑ i∈ S,B5 (f i) h
 | []=>by simp [B5]
 | b :: h=>by simp only [B5,bb1 S f h,A96]
def Z (h:A8):ℝ:=(h.map sg).sum
lemma aq9 (b:Bool) (h:A8):Z (b :: h)=sg b+Z h:=by simp [Z]
lemma bi2:∀ (m:ℕ) (h:A8),A9 m h Z=Z h
 | 0,_=>rfl
 | m+1,h=>by simp only [A9,bi2 m,aq9,avg,sg];simp;ring
lemma ba0:∀ (m:ℕ) (h:A8),A9 m h (fun h=>Z h^2)=Z h^2+m
 | 0,_=>by simp [A9]
 | m+1,h=>by simp only [A9,ba0 m,aq9,avg,sg];push_cast;ring
lemma bw9:∀ (m:ℕ) (h:A8),
  A9 m h (fun h=>Z h^4)=Z h^4+6*m*Z h^2+3*m^2-2*m
 | 0,_=>by simp [A9]
 | m+1,h=>by simp only [A9,bw9 m,aq9,avg,sg];push_cast;ring
lemma bn5 (m : ℕ) {a : ℝ} (ha:0≤ a) (hm:(m:ℝ)≤ a^2) :
    ex m (fun h => |Z h|)≤ a:=by
  rcases ha.eq_or_lt with rfl | ha
  · have : m = 0 := by have:(m:ℝ)≤0:=by simpa using hm
                       exact_mod_cast B20 this (A04 _)
    subst this;simp [ex,A9,Z]
  have h1:ex m (fun h=>2*a * |Z h|)≤ ex m (fun h=>Z h^2+a^2) :=
    C5 m [] fun h _=>by nlinarith [A35 (|Z h| - a),sq_abs (Z h)]
  simp only [ex,O9,C9,ba0,OMA.B8.C8] at h1
  simp only [Z,List.map_nil,List.sum_nil] at h1
  unfold ex
  simp only [Z]
  nlinarith
lemma bo0 (m:ℕ):13/32*√m≤ ex m (fun h => |Z h|):=by
 rcases B01 m with rfl | hm
 ·simp [ex,A9,Z]
 have ha:(0:ℝ) < √m:=Real.sqrt_pos.mpr (by exact_mod_cast hm)
 have hsq:√(m:ℝ)^2=m:=A78 (A04 _)
 set a:=√(m:ℝ)
 have key:∀ z:ℝ,16*a^2*z^2+(-1)*z^4≤32*a^3 * |z| := fun z=>by
  have hz:=A29 z
  have e2:z^2 = |z| ^ 2:=(sq_abs z).symm
  have e4:z^4 = |z| ^ 4:=by rw [← abs_pow,A34 (by positivity)]
  rw [e2,e4]
  generalize |z| = w at *
  have:0≤32*a^3-16*a^2*w+w^3:=by
   nlinarith [A13 (by linarith:0≤ w+4*a) (A35 (w-2*a)),
    B63 ha 3,A13 hz (A35 a),A13 ha.le (A35 (w-2*a))]
  nlinarith [A13 hz this]
 have h1:=C5 (f:=fun h=>16*a^2*Z h^2+(-1)*Z h^4)
  (g:=fun h=>32*a^3 * |Z h|) m [] fun h _=>key (Z h)
 rw [C9,O9,O9,O9,ba0,bw9] at h1
 have hz0:Z []=0:=by simp [Z]
 rw [hz0,← hsq] at h1
 unfold ex
 set E:=A9 m [] fun h => |Z h|
 have h2:a^3*(13*a)≤ a^3*(32*E):=by nlinarith [A35 a]
 have:=B82 h2 (by positivity)
 linarith
lemma bs6 (s:cs8) (b:Bool) (h:A8):run s (b :: h)=next (run s h) b:=rfl
lemma E4 (s:cs8):∀ (m:ℕ) (h:A8),h.length+m=s.cs7.card →
  (run s h).cs7.card=m
 | m,[],hl=>by simpa [run] using hl.symm
 | m,b :: h,hl=>Y0 (E4 s (m+1) h (by simp at hl;omega)) b
lemma ay5 (s:cs8) (f:ℕ→ ℝ):∀ h:A8,h.length≤ s.cs7.card →
  B5 (fun h=>f (used s h)) h+∑ i∈(run s h).cs7,f i=∑ i∈ s.cs7,f i
 | [],_=>by simp [B5,run]
 | b :: h,hl=>by
   simp only [A02] at hl
   have hc:=E4 s (s.cs7.card-h.length) h (by omega)
   have hm:=G7 (k:=s.cs7.card-h.length-1) (by omega:(run s h).cs7.card=_) b
   have ih:=ay5 s f h (by omega)
   have h2:=B27 _ f hm
   rw [bs6,aj7]
   have hu:used s (b :: h)=ct3 (run s h) b:=rfl
   simp only [B5,hu]
   linarith
lemma U9 (s:cs8):∀ h:A8,h.length≤ s.cs7.card→(run s h).cs7⊆ s.cs7
 | [],_=>subset_rfl
 | b :: h,hl=>by
   rw [bs6,aj7]
   exact (B54 _ _).trans (U9 s h (by simp at hl;omega))
lemma ce8 (s:cs8) {h:A8} (h0:h≠ []) (hl:h.length≤ s.cs7.card) :
  used s h∈ s.cs7:=by
 cases h with
 | nil=>exact absurd rfl h0
 | cons b h =>
   simp only [A02] at hl
   have hc:=E4 s (s.cs7.card-h.length) h (by omega)
   exact U9 s h (by omega)
    (G7 (k:=s.cs7.card-h.length-1) (by omega:(run s h).cs7.card=_) b)
lemma bx4 (s:cs8) (f:ℕ→ ℝ) :
  ex s.cs7.card (B5 fun h=>f (used s h))=∑ i∈ s.cs7,f i:=by
 rw [ex,← OMA.B8.C8 s.cs7.card [] (∑ i∈ s.cs7,f i)]
 refine D4 _ _ fun h hl=>?_
 have h1:=ay5 s f h (by simp at hl;omega)
 have h2:=E4 s 0 h (by simpa using hl)
 rw [Finset.card_eq_zero.mp h2] at h1
 simpa using h1
lemma bd1 (s:cs8) (f:ℕ→ ℝ) (X:A8→ ℝ) :
  ex s.cs7.card (B5 fun h=>f (used s h)*X h) =
   ∑ i∈ s.cs7,f i*ex s.cs7.card (B5 fun h=>if used s h=i then X h else 0):=by
 simp only [ex,← O9]
 rw [← Q8]
 refine D4 _ _ fun h hl=>?_
 simp only [← T8]
 rw [← bb1]
 refine ae6 h fun h' h0 hl'=>?_
 have:=ce8 s h0 (by simp at hl;omega)
 simp [this]
lemma cd7 (hr:aq0) (s:cs8) (f:ℕ→ ℝ) :
  ∑ i∈ s.cs7,f i*rho i s=ex s.cs7.card (B5 fun h=>f (used s h)*ct1 s h):=by
 rw [bd1]
 exact A42 rfl fun i hi=>by rw [hr s i hi]
lemma O5 (s:cs8) : |q1 s| ≤ 1:=by
 have h1:=ag5 s true
 have h2:=ag5 s false
 simp only [sg] at h1 h2
 rw [A44];constructor <;> norm_num at h1 h2 <;> linarith
lemma X0 (s:cs8):∀ h:A8,|ct1 s h| ≤ 1
 | []=>by simp [ct1]
 | b :: h=>by
   have:=O5 (run s (b :: h))
   cases b <;> simpa [ct1,sg] using this
lemma bz9 (s:cs8) (b:Bool) (h:A8) :
  ct1 s (b :: h)=sg b*q1 (run s (b :: h)):=rfl
lemma ce4 (s:cs8) (m:ℕ) (h:A8) (hl:h.length+(m+1)=s.cs7.card) :
  q1 (run s h)=avg fun b=>q1 (run s (b :: h)):=bq2 (E4 s (m+1) h hl)
lemma abs_mul_sign (y r:ℝ) : |y| * (1-Real.sign y*r) = |y| - y*r:=by
 rcases B11 y 0 with h | rfl | h
 ·rw [A98 h,B37 h];ring
 ·simp
 ·rw [A99 h,A75 h];ring
lemma bs7 (s:cs8):Lam s=ct9 s - ∑ i∈ s.cs7,((i:ℝ)-med s.cs7)*rho i s:=by
 simp only [Lam,ct9,abs_mul_sign,A81]
lemma V5 (hp:at4) (s:cs8) :
  value s=(s.lead:ℝ)*q1 s+med s.cs7*bal s+ct9 s-Lam s:=by
 rw [hp s,bs7,bal]
 simp only [sub_mul,A81,C28]
 ring
lemma bs2 (hr:aq0) (s:cs8) :
  Lam s=ex s.cs7.card (B5 fun h => |(used s h:ℝ)-med s.cs7| *
   (1-Real.sign ((used s h:ℝ)-med s.cs7)*ct1 s h)):=by
 simp only [abs_mul_sign]
 rw [bs7,cd7 hr s (fun i=>(i:ℝ)-med s.cs7),ct9,
  ← bx4 s (fun i => |(i:ℝ)-med s.cs7|)]
 have e:(B5 fun h => |(used s h:ℝ)-med s.cs7| - ((used s h:ℝ)-med s.cs7)*ct1 s h)
   = fun h=>B5 (fun h => |(used s h:ℝ)-med s.cs7|) h +
    (-1)*B5 (fun h=>((used s h:ℝ)-med s.cs7)*ct1 s h) h:=by
  funext h;rw [aq5];ring
 rw [e]
 simp only [ex,C9,O9];ring
lemma by8 {K:ℝ} (hK:0≤ K) (N:ℕ) :
  ∑ j∈ Finset.range N,max (K-j) 0≤ K^2/2+K:=by
 have h1:∀ N:ℕ,∑ j∈ Finset.range N,max (K-((j+1:ℕ):ℝ)) 0
   ≤ K^2/2-(max (K-N) 0)^2/2:=by
  intro N
  induction N with
  | zero=>simp [A91 hK]
  | succ N ih =>
    rw [B03]
    have:max (K-((N+1:ℕ):ℝ)) 0 ≤
      (max (K-N) 0)^2/2-(max (K-((N+1:ℕ):ℝ)) 0)^2/2:=by
     push_cast
     rcases A52 (K-(N+1)) 0 with h | h
     ·rw [B07 h];nlinarith [A35 (max (K-N) 0)]
     ·rw [A91 h,A91 (by linarith)];nlinarith
    linarith
 cases N with
 | zero=>simp;positivity
 | succ N =>
   rw [A95]
   have:=h1 N
   have h0:max (K-((0:ℕ):ℝ)) 0=K:=by simp [hK]
   rw [h0]
   nlinarith [A35 (max (K-N) 0)]
lemma bs1 {K:ℝ} (hK:0≤ K) (T:Finset ℕ) (f:ℕ→ ℕ) (hf:Set.InjOn f T)
  (g:ℕ→ ℝ) (hg:∀ i∈ T,(f i:ℝ)≤ g i) :
  ∑ i∈ T,max (K-g i) 0≤ K^2/2+K:=by
 calc ∑ i∈ T,max (K-g i) 0≤ ∑ i∈ T,max (K-f i) 0 :=
    A68 fun i hi=>max_le_max (by linarith [hg i hi]) A12
  _=∑ j∈ T.image f,max (K-j) 0:=(C17 (f:=fun j:ℕ=>max (K-j) 0) hf).symm
  _≤ ∑ j∈ Finset.range ((T.image f).sup id+1),max (K-j) 0 :=
    B19
     (fun j hj=>Finset.mem_range.mpr (Nat.lt_succ_of_le (A90 (f:=id) hj)))
     fun _ _ _=>A03 _ _
  _≤ _:=by8 hK _
lemma cm3 {K m:ℝ} (hK:0≤ K) (hm:0≤ m) (S:Finset ℕ) :
  ∑ i∈ S,max (K - |(i:ℝ)-m|) 0≤ K^2+2*K:=by
 rw [← Finset.sum_filter_add_sum_filter_not S (fun i=>⌈m⌉₊≤ i)]
 have hc:=B49 m
 have hc':=B17 hm
 have h1:=bs1 hK (S.filter fun i=>⌈m⌉₊≤ i) (fun i=>i - ⌈m⌉₊)
  (fun a ha b hb h=>by
   have:=(Finset.mem_filter.mp ha).2;have:=(Finset.mem_filter.mp hb).2
   simp only at h;omega)
  (fun i => |(i:ℝ)-m|) (fun i hi=>by
   rw [A43 (Finset.mem_filter.mp hi).2]
   exact (by linarith:(i:ℝ) - ⌈m⌉₊≤ i-m).trans (A30 _))
 have h2:=bs1 hK (S.filter fun i=>¬ ⌈m⌉₊≤ i) (fun i=>⌈m⌉₊ - 1-i)
  (fun a ha b hb h=>by
   have:=(Finset.mem_filter.mp ha).2;have:=(Finset.mem_filter.mp hb).2
   simp only at h;omega)
  (fun i => |(i:ℝ)-m|) (fun i hi=>by
   have:=(Finset.mem_filter.mp hi).2
   have e:((⌈m⌉₊ - 1-i:ℕ):ℝ)=(⌈m⌉₊:ℝ)-1-i:=by
    rw [A43 (by omega),A43 (by omega)];simp
   rw [e]
   exact (by linarith:(⌈m⌉₊:ℝ)-1-i≤ -((i:ℝ)-m)).trans (B64 _))
 linarith
lemma X8 (S:Finset ℕ):0≤ med S:=by unfold med;positivity
lemma az3 (s:cs8):0≤ U1 s:=by
 refine OMA.B8.C8 s.cs7.card [] 0 ▸ C5 _ _ fun h _=>?_
 have h0:(0:ℝ)=B5 (fun _=>(0:ℝ)) h:=by
  simpa using (T8 0 (fun _=>0) h).symm
 rw [h0]
 exact an1 (fun h=>by linarith [X0 s h]) h
lemma ay2 (hr:aq0) (s:cs8):U1 s^2/4-U1 s≤ Lam s:=by
 have hU:=az3 s
 set K:=U1 s/2 with hKdef
 have hK:0≤ K:=by positivity
 have hpt:∀ h:A8,K*(1 - |ct1 s h|)-max (K - |(used s h:ℝ)-med s.cs7|) 0 ≤
   |(used s h:ℝ)-med s.cs7| *
    (1-Real.sign ((used s h:ℝ)-med s.cs7)*ct1 s h):=fun h=>by
  set y:=(used s h:ℝ)-med s.cs7
  have hX:=X0 s h
  have hX0:=A29 (ct1 s h)
  have h1 : |y| * (1 - |ct1 s h|) ≤ |y| * (1-Real.sign y*ct1 s h):=by
   rw [abs_mul_sign]
   have:=A30 (y*ct1 s h)
   rw [C14] at this
   linarith
  have h2:=A07 (K - |y|) 0
  have h3:=A03 (K - |y|) 0
  nlinarith [A13 h3 hX0]
 have h1:=C5 s.cs7.card [] (fun h _=>an1 hpt h)
 have e:(B5 fun h=>K*(1 - |ct1 s h|)-max (K - |(used s h:ℝ)-med s.cs7|) 0)
   = fun h=>K*B5 (fun h=>1 - |ct1 s h|) h +
    (-1)*B5 (fun h=>max (K - |(used s h:ℝ)-med s.cs7|) 0) h:=by
  funext h;rw [aq5,T8];ring
 rw [e,C9,O9,O9] at h1
 have h2:=bx4 s fun i=>max (K - |(i:ℝ)-med s.cs7|) 0
 have h3:=cm3 hK (X8 s.cs7) s.cs7
 rw [bs2 hr]
 unfold ex at h2 ⊢
 rw [h2] at h1
 have e2:A9 s.cs7.card [] (B5 fun h=>1 - |ct1 s h|)=U1 s:=rfl
 rw [e2] at h1
 have e3:U1 s=2*K:=by rw [hKdef];ring
 rw [e3] at h1 ⊢
 nlinarith
lemma bc9 (hr:aq0) (s:cs8):bal s=ex s.cs7.card (B5 (ct1 s)):=by
 have:=cd7 hr s fun _=>1
 simpa [bal] using this
lemma cl3 (he:bt9) (s:cs8):∀ (m:ℕ) (h:A8),h.length+m=s.cs7.card →
  A9 m h (fun h=>win (run s h)*Z h)=Z h*q1 (run s h)+rem (ct1 s) m h
 | 0,h,hl=>by
   have:=he s h (by omega)
   rw [show s.cs7.card-h.length=0 by omega] at this
   simp only [A9] at this ⊢
   rw [this,rem];ring
 | m+1,h,hl=>by
   rw [ce4 s m h hl]
   simp only [A9,rem,ct1,avg,aq9,
    cl3 he s m (_ :: h) (by simp;omega)]
   simp only [sg];simp;ring
lemma cd8 (he:bt9) (hp:at4) (hr:aq0):bd8:=fun s=>by
 refine ⟨V5 hp s,ay2 hr s,bc9 hr s,?_,bs2 hr s⟩
 have h:=cl3 he s s.cs7.card [] (by simp)
 rw [bc9 hr s,ad4]
 have h0:Z []=0:=by simp [Z]
 rw [h0,zero_mul,A84] at h
 exact h.symm
lemma cq3 {x:ℝ} (h0:0≤ x) (h1:x≤1) :
  Real.negMulLog (1+x)+Real.negMulLog (1-x)≤ -x^2:=by
 have hmono:MonotoneOn
   (fun x:ℝ=>-(Real.negMulLog (1+x)+Real.negMulLog (1-x))-x^2) (Set.Icc 0 1):=by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
   (f':=fun x=>Real.log (1+x)-Real.log (1-x)-2*x) (convex_Icc 0 1) ?_ ?_ ?_
  ·have:=Real.continuous_negMulLog
   fun_prop
  ·intro x hx
   rw [interior_Icc] at hx
   have d1:=(C10 (x:=1+x) (by linarith [hx.1])).comp x
    ((hasDerivAt_id x).const_add 1)
   have d2:=(C10 (x:=1-x) (by linarith [hx.2])).comp x
    ((hasDerivAt_id x).const_sub 1)
   have d:=((d1.add d2).neg.sub (hasDerivAt_pow 2 x)).hasDerivWithinAt
    (s:=interior (Set.Icc 0 1))
   refine d.congr_deriv ?_
   simp;ring
  ·intro x hx
   rw [interior_Icc] at hx
   have hs:=Real.hasSum_log_sub_log_of_abs_lt_one (x:=x) (by rw [abs_lt];constructor <;> linarith [hx.1,hx.2])
   have:=sum_le_hasSum {0} (fun k _=>by have:=hx.1;positivity) hs
   simp at this
   linarith
 have:=hmono (Set.mem_Icc.mpr ⟨A12,A71⟩) (Set.mem_Icc.mpr ⟨h0,h1⟩) h0
 simp at this
 linarith
lemma ar1 {p δ:ℝ} (hp:0 < p) (h0:0≤ δ) (h1:δ≤ p) :
  δ^2/(2*p)≤ Real.negMulLog p-(Real.negMulLog (p+δ)+Real.negMulLog (p-δ))/2:=by
 have hx:=cq3 (x:=δ/p) (by positivity) ((B26 hp).mpr h1)
 have e1:p+δ=p*(1+δ/p):=by field_simp
 have e2:p-δ=p*(1-δ/p):=by field_simp
 rw [e1,e2,Real.negMulLog_mul,Real.negMulLog_mul]
 have e3:δ^2/(2*p)=p*(δ/p)^2/2:=by field_simp
 rw [e3]
 nlinarith [A00 hx hp.le]
lemma bg8 {p δ:ℝ} (h0:0≤ δ) (h1:δ≤ p) :
  0≤ Real.negMulLog p-(Real.negMulLog (p+δ)+Real.negMulLog (p-δ))/2:=by
 rcases (h0.trans h1).eq_or_lt with h | hp
 ·have:δ=0:=by linarith
  subst this;subst h;simp
 ·exact A19 (by positivity) (ar1 hp h0 h1)
lemma ci1 {q D a:ℝ} (ha:0 < a) (h1 : |q+D| ≤ 1) (h2 : |q-D| ≤ 1) :
  |D| ≤ 2*a*(ent q-(ent (q+D)+ent (q-D))/2)+(1 - |q|)/(2*a):=by
 wlog hD:0≤ D generalizing D
 ·have:=this (D:=-D) (by simpa [← B61] using h2) (by simpa using h1) (by linarith)
  rw [abs_neg,sub_neg_eq_add,← B61,B39 (ent (q-D))] at this
  exact this
 wlog hq:0≤ q generalizing q
 ·have hs:∀ x,ent (-x)=ent x:=fun x=>by
   unfold ent;rw [← B67];congr 1;ring
  have:=this (q:=-q) (by rw [← abs_neg];convert h2 using 2;ring)
   (by rw [← abs_neg];convert h1 using 2;ring) (by linarith)
  rw [abs_neg,hs,show -q+D=-(q-D) by ring,show -q-D=-(q+D) by ring,hs,hs,
   B39 (ent (q-D))] at this
  exact this
 rw [A34 hD,A34 hq]
 rw [A44] at h1 h2
 have hz:D≤1-q:=by linarith
 have k1:=bg8 (p:=(1+q)/2) (δ:=D/2) (by linarith) (by linarith)
 have hent:ent q-(ent (q+D)+ent (q-D))/2 =
   (Real.negMulLog ((1+q)/2) -
    (Real.negMulLog ((1+q)/2+D/2)+Real.negMulLog ((1+q)/2-D/2))/2) +
   (Real.negMulLog ((1-q)/2) -
    (Real.negMulLog ((1-q)/2+D/2)+Real.negMulLog ((1-q)/2-D/2))/2):=by
  simp only [ent,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [show 1-(1+q)/2=(1-q)/2 by ring,
   show (1+(q+D))/2=(1+q)/2+D/2 by ring,
   show (1+(q-D))/2=(1+q)/2-D/2 by ring,
   show 1-((1+q)/2+D/2)=(1-q)/2-D/2 by ring,
   show 1-((1+q)/2-D/2)=(1-q)/2+D/2 by ring]
  ring
 rw [hent]
 rcases (hD.trans hz).eq_or_lt with h | hz0
 ·have hD0:D=0:=by linarith
  have hq1:q=1:=by linarith
  subst hD0 hq1;simp
 have k2:=ar1 (p:=(1-q)/2) (δ:=D/2) (by linarith) (by linarith) (by linarith)
 have k3:D≤2*a*((D/2)^2/(2*((1-q)/2)))+(1-q)/(2*a):=by
  have e:2*a*((D/2)^2/(2*((1-q)/2)))+(1-q)/(2*a)-D =
    (a*D-(1-q))^2/(2*a*(1-q)):=by
   have:=hz0.ne';field_simp;ring
  have:0≤(a*D-(1-q))^2/(2*a*(1-q)):=by positivity
  linarith
 have:=A00 (A37 k1 k2) (by positivity:0≤2*a)
 linarith
lemma ah0 {q:ℝ} (h : |q| ≤ 1):0≤ ent q:=by
 rw [A44] at h;exact Real.binEntropy_nonneg (by linarith) (by linarith)
lemma am8 (s:cs8) {a:ℝ} (ha:0 < a):∀ (m:ℕ) (h:A8),
  h.length+m=s.cs7.card →
  |rem (ct1 s) m h| ≤ 2*a*ent (q1 (run s h)) +
   ((1 - |q1 (run s h)|)+rem (fun h=>1 - |ct1 s h|) m h)/(2*a)
 | 0,h,_=>by
   have h1:=O5 (run s h)
   have h2:=ah0 h1
   have:0≤(1 - |q1 (run s h)|)/(2*a):=B60 (by linarith) (by positivity)
   simp only [rem,abs_zero,A70];positivity
 | m+1,h,hl=>by
   have i1:=am8 s ha m (true :: h) (by simp;omega)
   have i2:=am8 s ha m (false :: h) (by simp;omega)
   have hq:=ce4 s m h hl
   have b1:=O5 (run s (true :: h))
   have b2:=O5 (run s (false :: h))
   simp only [rem,avg,bz9,sg] at hq ⊢
   simp only [if_true,A39,if_false,A82,neg_one_mul,abs_neg]
   set x:=q1 (run s (true :: h))
   set y:=q1 (run s (false :: h))
   set r1:=rem (ct1 s) m (true :: h)
   set r2:=rem (ct1 s) m (false :: h)
   set u1:=rem (fun h=>1 - |ct1 s h|) m (true :: h)
   set u2:=rem (fun h=>1 - |ct1 s h|) m (false :: h)
   have e1:q1 (run s h)+(x-y)/2=x:=by rw [hq];ring
   have e2:q1 (run s h)-(x-y)/2=y:=by rw [hq];ring
   have hd:=ci1 (q:=q1 (run s h)) (D:=(x-y)/2) ha (by rwa [e1]) (by rwa [e2])
   rw [e1,e2] at hd
   have t1 : |(x+r1+(-y+r2))/2| ≤ |(x-y)/2| + (|r1| + |r2|)/2:=by
    rw [show (x+r1+(-y+r2))/2=(x-y)/2+(r1+r2)/2 by ring]
    refine (B62 _ _).trans ?_
    rw [abs_div (r1+r2),A75 (two_pos:(0:ℝ)<2)]
    linarith [B62 r1 r2]
   have e3:(1 - |q1 (run s h)| + (1 - |x| + u1+(1 - |y| + u2))/2)/(2*a) =
     (1 - |q1 (run s h)|)/(2*a)+((1 - |x| + u1)/(2*a)+(1 - |y| + u2)/(2*a))/2:=by
    ring
   rw [e3]
   linarith
lemma bm6 (hr:aq0):bd9:=fun s=>by
 have hU:=az3 s
 have hq:=O5 s
 have hH:=ah0 hq
 have h:∀ a:ℝ,0 < a → |bal s| ≤ 2*a*ent (q1 s)+(1+U1 s)/(2*a):=fun a ha=>by
  have:=am8 s ha s.cs7.card [] (by simp)
  rw [← ad4,← ad4,← bc9 hr] at this
  refine this.trans (A37 A12 (A79 ?_ (by positivity)))
  have:=A29 (q1 (run s []))
  change 1-_+U1 s≤ _
  linarith
 apply A62
 rcases (A29 (bal s)).eq_or_lt with h0 | h0
 ·rw [← h0];nlinarith [A13 hH hU]
 have hU1:0<1+U1 s:=by linarith
 have:=h ((1+U1 s) / |bal s|) (div_pos hU1 h0)
 have e:2*((1+U1 s) / |bal s|)*ent (q1 s)+(1+U1 s)/(2*((1+U1 s) / |bal s|)) =
   (2*(1+U1 s)*ent (q1 s)) / |bal s| + |bal s| / 2:=by field_simp
 rw [e] at this
 have h3 : |bal s| / 2≤(2*(1+U1 s)*ent (q1 s)) / |bal s| := by linarith
 rw [A18 h0] at h3
 nlinarith
section Enum
variable {S:Finset ℕ}
lemma bj7 (S:Finset ℕ):(Set.ofPred (·∈ S)).Finite:=S.finite_toSet
lemma bt0 (S:Finset ℕ):(bj7 S).toFinset.card=S.card:=by
 congr 1;ext i;simp
lemma ar2 {j:ℕ} (hj:j < S.card):el S j∈ S :=
 Nat.nth_mem_of_lt_card (p:=(·∈ S)) (bj7 S) (by rwa [bt0])
lemma ca7 {i j:ℕ} (hij:i < j) (hj:j < S.card):el S i < el S j :=
 Nat.nth_lt_nth_of_lt_card (p:=(·∈ S)) (bj7 S) hij (by rwa [bt0])
lemma as0 {i j:ℕ} (hij:i≤ j) (hj:j < S.card):el S i+(j-i)≤ el S j:=by
 induction j,hij using Nat.le_induction with
 | base=>simp
 | succ j hij ih =>
   have:=ih (by omega)
   have:=ca7 (S:=S) (Nat.lt_succ_self j) hj
   simp only [B35] at this
   omega
lemma am7 {i j:ℕ} (hi:i < S.card) (hj:j < S.card) (h:el S i=el S j):i=j:=by
 rcases B11 i j with h' | h' | h'
 ·exact absurd h (ca7 h' hj).ne
 ·exact h'
 ·exact absurd h (ca7 h' hi).ne'
lemma au4 (S:Finset ℕ):(Finset.range S.card).image (el S)=S:=by
 apply Finset.eq_of_subset_of_card_le
 ·intro i hi
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
  exact ar2 (Finset.mem_range.mp hj)
 ·rw [B22,A64]
  intro i hi j hj h
  exact am7 (by simpa using hi) (by simpa using hj) h
lemma cp1 (S:Finset ℕ) (f:ℕ→ ℝ):∑ i∈ S,f i=∑ j∈ Finset.range S.card,f (el S j):=by
 conv_lhs=>rw [← au4 S]
 refine C17 ?_
 intro i hi j hj h
 exact am7 (by simpa using hi) (by simpa using hj) h
lemma ar0 (S:Finset ℕ):2*med S=((el S ((S.card-1)/2)+el S (S.card/2):ℕ):ℝ):=by
 unfold med;push_cast;ring
lemma ax0 {j:ℕ} (hj:j < S.card) (h:S.card≤2*j):med S < el S j:=by
 have h1:=as0 (S:=S) (i:=(S.card-1)/2) (j:=j) (by omega) hj
 have h2:=as0 (S:=S) (i:=S.card/2) (j:=j) (by omega) hj
 have:el S ((S.card-1)/2)+el S (S.card/2)<2*el S j:=by omega
 have:((el S ((S.card-1)/2)+el S (S.card/2):ℕ):ℝ)<((2*el S j:ℕ):ℝ):=by
  exact_mod_cast this
 rw [← ar0] at this;push_cast at this;linarith
lemma ax5 {j:ℕ} (h:2*j+2≤ S.card):(el S j:ℝ) < med S:=by
 have h1:=as0 (S:=S) (i:=j) (j:=(S.card-1)/2) (by omega) (by omega)
 have h2:=as0 (S:=S) (i:=j) (j:=S.card/2) (by omega) (by omega)
 have:2*el S j < el S ((S.card-1)/2)+el S (S.card/2):=by omega
 have:((2*el S j:ℕ):ℝ)<((el S ((S.card-1)/2)+el S (S.card/2):ℕ):ℝ):=by
  exact_mod_cast this
 rw [← ar0] at this;push_cast at this;linarith
lemma bg3 {j:ℕ} (h:2*j+1=S.card):(el S j:ℝ)=med S:=by
 have:=ar0 S
 rw [show (S.card-1)/2=j by omega,show S.card/2=j by omega] at this
 push_cast at this;linarith
lemma ay9 (S:Finset ℕ) :
  (S.filter fun i:ℕ=>(i:ℝ) < med S).card=(S.filter fun i:ℕ=>med S<(i:ℝ)).card:=by
 have h1:(S.filter fun i:ℕ=>(i:ℝ) < med S)=(Finset.range (S.card/2)).image (el S):=by
  ext i
  simp only [A11,C18,A36]
  constructor
  ·rintro ⟨hi,hlt⟩
   rw [← au4 S] at hi
   obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
   rw [A36] at hj
   refine ⟨j,?_,rfl⟩
   by_contra hc
   rcases C19 (2*j) S.card with h | h
   ·exact hlt.ne (bg3 (by omega))
   ·exact absurd hlt (ax0 hj h).not_gt
  ·rintro ⟨j,hj,rfl⟩
   exact ⟨ar2 (by omega),ax5 (by omega)⟩
 have h2:(S.filter fun i:ℕ=>med S<(i:ℝ)) =
   (Finset.Ico ((S.card+1)/2) S.card).image (el S):=by
  ext i
  simp only [A11,C18,B65]
  constructor
  ·rintro ⟨hi,hlt⟩
   rw [← au4 S] at hi
   obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
   rw [A36] at hj
   refine ⟨j,⟨?_,hj⟩,rfl⟩
   by_contra hc
   rcases C19 (2*j+1) S.card with h | h
   ·exact absurd hlt (ax5 (by omega)).not_gt
   ·exact hlt.ne' (bg3 (by omega))
  ·rintro ⟨j,⟨hj,hj'⟩,rfl⟩
   exact ⟨ar2 hj',ax0 hj' (by omega)⟩
 rw [h1,h2,B22,B22,A64,
  B59]
 ·omega
 ·intro i hi j hj h
  simp only [Finset.coe_Ico,Set.mem_Ico] at hi hj
  exact am7 hi.2 hj.2 h
 ·intro i hi j hj h
  simp only [Finset.coe_range,Set.mem_Iio] at hi hj
  exact am7 (by omega) (by omega) h
lemma sign_sum (S:Finset ℕ):∑ i∈ S,Real.sign ((i:ℝ)-med S)=0:=by
 have h:∀ i∈ S,Real.sign ((i:ℝ)-med S) =
   (if med S<(i:ℝ) then 1 else 0)-(if (i:ℝ) < med S then 1 else 0):=fun i _=>by
  rcases B11 (i:ℝ) (med S) with h | h | h
  ·rw [A98 (by linarith),A08 h.not_gt,A09 h];norm_num
  ·rw [h];simp
  ·rw [A99 (by linarith),A08 h.not_gt,A09 h];norm_num
 rw [A42 rfl h,A81,Finset.sum_boole,Finset.sum_boole,
  ay9 S,sub_self]
lemma bu6 (T:Finset ℕ) (m x:ℝ) (h:∑ i∈ T,Real.sign ((i:ℝ)-m)=0) :
  ∑ i∈ T,|(i:ℝ)-m| ≤ ∑ i∈ T,|(i:ℝ)-x| := by
 have h1:∀ i∈ T,|(i:ℝ)-m| + Real.sign ((i:ℝ)-m)*(m-x) ≤ |(i:ℝ)-x| :=
  fun i _=>by
   rcases B11 ((i:ℝ)-m) 0 with h | h | h
   ·rw [A98 h,B37 h];linarith [B64 ((i:ℝ)-x)]
   ·rw [h];simp
   ·rw [A99 h,A75 h];linarith [A30 ((i:ℝ)-x)]
 have h2:=A68 h1
 rw [A96,← Finset.sum_mul,h,zero_mul,A70] at h2
 exact h2
variable {n:ℕ} (hS:S⊆ Finset.Icc 1 n)
include hS
lemma card_le:S.card≤ n:=by simpa using A47 hS
lemma bh1 {j:ℕ} (hj:j < S.card):j+1≤ el S j:=by
 have h1:=as0 (S:=S) (A33 j) hj
 have h2:=Finset.mem_Icc.mp (hS (ar2 (S:=S) (j:=0) (by omega)))
 omega
lemma bg5 {j:ℕ} (hj:j < S.card):el S j+S.card≤ n+j+1:=by
 have h1:=as0 (S:=S) (i:=j) (j:=S.card-1) (by omega) (by omega)
 have h2:=Finset.mem_Icc.mp (hS (ar2 (S:=S) (j:=S.card-1) (by omega)))
 omega
lemma ac8 (h:0 < S.card) :
  (S.card:ℝ)+1≤2*med S∧2*med S+S.card≤2*n+1:=by
 have h1:=bh1 hS (j:=(S.card-1)/2) (by omega)
 have h2:=bh1 hS (j:=S.card/2) (by omega)
 have h3:=bg5 hS (j:=(S.card-1)/2) (by omega)
 have h4:=bg5 hS (j:=S.card/2) (by omega)
 rw [ar0]
 constructor
 ·exact_mod_cast (by omega:S.card+1≤ el S ((S.card-1)/2)+el S (S.card/2))
 ·exact_mod_cast
   (by omega:el S ((S.card-1)/2)+el S (S.card/2)+S.card≤2*n+1)
lemma aw3 {j:ℕ} (hj:j < S.card) :
  2 * |(el S j:ℝ)-med S| ≤ |2*(j:ℝ)+1-S.card| + 2*((n:ℝ)-S.card):=by
 have hm:=ar0 S
 have ht:(S.card:ℝ)≤ n:=by exact_mod_cast card_le hS
 have c1:=A30 (2*(j:ℝ)+1-S.card)
 have c2:=B64 (2*(j:ℝ)+1-S.card)
 have a1:=bh1 hS (j:=(S.card-1)/2) (by omega)
 have a2:=bh1 hS (j:=S.card/2) (by omega)
 have a3:=bg5 hS (j:=(S.card-1)/2) (by omega)
 have a4:=bg5 hS (j:=S.card/2) (by omega)
 have a5:=bh1 hS hj
 have a6:=bg5 hS hj
 have b1:((2*el S j+3*S.card:ℕ):ℝ) ≤
   ((el S ((S.card-1)/2)+el S (S.card/2)+2*n+2*j+1:ℕ):ℝ) :=
  Nat.cast_le.mpr (by omega)
 have b3:((el S ((S.card-1)/2)+el S (S.card/2)+S.card+2*j+1:ℕ):ℝ) ≤
   ((2*el S j+2*n:ℕ):ℝ):=Nat.cast_le.mpr (by omega)
 push_cast at b1 b3 hm
 rcases abs_cases ((el S j:ℝ)-med S) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> linarith
end Enum
lemma am2:cb0:=fun n s hS=>by
 refine ⟨ay9 _,fun hne=>?_⟩
 have:=ac8 hS (Finset.card_pos.mpr hne)
 unfold ct4
 rw [A44];constructor <;> linarith [this.1,this.2]
lemma V9 {n:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n):0≤ ct4 n s:=by
 have:(s.cs7.card:ℝ)≤ n:=by exact_mod_cast card_le hS
 unfold ct4;linarith
lemma S5 (s:cs8) (b:Bool) (c:ℕ):(s.put b c).cs7=s.cs7.erase c:=by
 cases b <;> rfl
lemma bi7 (τ:Plan) (s:cs8) (J:ℕ)
  (hv:∀ h b,h.length < J→ τ h b∈(S9 τ s h).cs7) :
  ex J (fun h=>value (S9 τ s h))≤ value s:=by
 have key:∀ (m:ℕ) (h:A8),h.length+m=J →
   A9 m h (fun h=>value (S9 τ s h))≤ value (S9 τ s h):=by
  intro m
  induction m with
  | zero=>intro h _;exact A12
  | succ m ih =>
    intro h hl
    refine A19 ?_ (ct0.bq1 (fun b=>τ h b) fun b=>hv h b (by omega))
    exact OMA.B8.M4 fun b=>ih (b :: h) (by simp;omega)
 exact key J [] (by simp)
lemma bo1 (s:cs8):value ⟨s.cs7,0,0⟩≤ value s:=by
 have h:=ct0.bu8 ⟨s.cs7,0,0⟩ s.x s.y
 rw [ct0.al8 (s:=⟨s.cs7,0,0⟩) (by simp [cs8.lead])] at h
 simpa using h
def R9 (S:Finset ℕ):Plan:=fun h b =>
 if b then el S (S.card-1-h.count true) else el S (h.count false)
lemma aj5 (h:A8):h.count true+h.count false=h.length:=by
 induction h with
 | nil=>rfl
 | cons b h ih=>cases b <;> simp <;> omega
lemma cm9 (h:A8):Z h=h.count true-h.count false:=by
 induction h with
 | nil=>simp [Z]
 | cons b h ih=>rw [aq9,ih];cases b <;> simp [sg] <;> ring
lemma az2 (s:cs8):∀ h:A8,h.length≤ s.cs7.card →
  (S9 (R9 s.cs7) s h).cs7 =
   (Finset.Ico (h.count false) (s.cs7.card-h.count true)).image (el s.cs7)
 | [],_=>by simp [S9,au4]
 | b :: h,hl=>by
   simp only [A02] at hl
   have hc:=aj5 h
   rw [S9,S5,az2 s h (by omega)]
   ext i
   simp only [A87,C18,B65]
   cases b
   ·simp only [R9,A39,if_false,B46,ne_eq,
     B70,B44]
    constructor
    ·rintro ⟨h1,j,hj,rfl⟩
     have:j≠ h.count false:=fun h'=>h1 (by rw [h'])
     exact ⟨j,by omega,rfl⟩
    ·rintro ⟨j,hj,rfl⟩
     refine ⟨fun h'=>?_,j,by omega,rfl⟩
     have:=am7 (by omega) (by omega) h'
     omega
   ·simp only [R9,if_true,B46,ne_eq,reduceCtorEq,
     B70,B44]
    constructor
    ·rintro ⟨h1,j,hj,rfl⟩
     have:j≠ s.cs7.card-1-h.count true:=fun h'=>h1 (by rw [h'])
     exact ⟨j,by omega,rfl⟩
    ·rintro ⟨j,hj,rfl⟩
     refine ⟨fun h'=>?_,j,by omega,rfl⟩
     have:=am7 (by omega) (by omega) h'
     omega
lemma bz3 (s:cs8) (h:A8) (b:Bool) (hl:h.length < s.cs7.card) :
  R9 s.cs7 h b∈(S9 (R9 s.cs7) s h).cs7:=by
 have hc:=aj5 h
 rw [az2 s h hl.le]
 refine Finset.mem_image.mpr ?_
 cases b
 ·exact ⟨h.count false,Finset.mem_Ico.mpr (by omega),by simp [R9]⟩
 ·exact ⟨s.cs7.card-1-h.count true,Finset.mem_Ico.mpr (by omega),by simp [R9]⟩
lemma bm2 (s:cs8):∀ h:A8,h.length≤ s.cs7.card →
  ((S9 (R9 s.cs7) s h).lead:ℝ)=s.lead +
   ∑ j∈ Finset.Ico (s.cs7.card-h.count true) s.cs7.card,(el s.cs7 j:ℝ) -
   ∑ j∈ Finset.range (h.count false),(el s.cs7 j:ℝ)
 | [],_=>by simp [S9]
 | b :: h,hl=>by
   simp only [A02] at hl
   have hc:=aj5 h
   rw [S9,ct0.U8,bm2 s h (by omega)]
   cases b
   ·simp only [R9,A39,if_false,B46,ne_eq,
     B70,B44,B03,sg]
    ring
   ·simp only [R9,if_true,B46,ne_eq,reduceCtorEq,
     B70,B44,sg]
    rw [Finset.sum_eq_sum_Ico_succ_bot (a:=s.cs7.card-(h.count true+1)) (by omega),
     show s.cs7.card-(h.count true+1)+1=s.cs7.card-h.count true by omega,
     show s.cs7.card-(h.count true+1)=s.cs7.card-1-h.count true by omega]
    ring
lemma bz0 {n:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n) (h:A8)
    (hl:h.length=s.cs7.card) :
    (s.lead:ℝ)+ct9 s+(med s.cs7*Z h+((-1/2)*Z h^2+(-ct4 n s) * |Z h|)) ≤
      ((S9 (R9 s.cs7) s h).lead:ℝ):=by
  have hc:=aj5 h
  have ht:=V9 hS
  have hdev:∀ j < s.cs7.card,2 * |(el s.cs7 j:ℝ)-med s.cs7| ≤
      |2*(j:ℝ)+1-s.cs7.card| + 2*ct4 n s:=fun j hj=>aw3 hS hj
  rw [bm2 s h hl.le,ct9,cp1]
  set r:=s.cs7.card with hr0
  set k:=h.count false
  have hk:k≤ r:=by omega
  rw [show r-h.count true=k by omega]
  have hZ:Z h=r-2*k:=by
    rw [cm9]
    have:(h.count true:ℝ)+k=r:=by exact_mod_cast hc.trans hl
    linarith
  set m:=med s.cs7
  set t:=ct4 n s
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have h1 : ∑ j∈ Finset.range k,(|(el s.cs7 j:ℝ)-m| + ((el s.cs7 j:ℝ)-m)) ≤
      ((k-(r+1)/2:ℕ):ℝ)*(|Z h| + 2*t):=by
    calc _≤ ∑ j∈ Finset.range k,(if r≤2*j then |Z h| + 2*t else 0):=by
          refine A68 fun j hj=>?_
          rw [A36] at hj
          split_ifs with hr
          · have:=hdev j (by omega)
            have hlt:m < el s.cs7 j:=ax0 (by omega) hr
            rw [A75 (by linarith:0<(el s.cs7 j:ℝ)-m)] at this ⊢
            refine (by linarith:_ ≤ |2*(j:ℝ)+1-r| + 2*t).trans ?_
            have c1:(r:ℝ)≤2*j:=by exact_mod_cast hr
            have c2:(j:ℝ)+1≤ k:=by exact_mod_cast hj
            rw [A34 (by linarith),hZ]
            linarith [B64 ((r:ℝ)-2*k)]
          · have:(el s.cs7 j:ℝ)≤ m:=by
              rcases C19 (2*j+1) r with h' | h'
              · exact (ax5 (by omega)).le
              · exact (bg3 (by omega)).le
            rw [B12 (by linarith)];linarith
      _ = _:=by
          rw [← B71,B00,B32]
          congr 2
          rw [← B59];congr 1;ext j;simp;omega
  have h2 : ∑ j∈ Finset.Ico k r,(|(el s.cs7 j:ℝ)-m| - ((el s.cs7 j:ℝ)-m)) ≤
      ((r/2-k:ℕ):ℝ)*(|Z h| + 2*t):=by
    calc _≤ ∑ j∈ Finset.Ico k r,(if 2*j+2≤ r then |Z h| + 2*t else 0):=by
          refine A68 fun j hj=>?_
          rw [B65] at hj
          split_ifs with hr
          · have:=hdev j (by omega)
            have hlt:(el s.cs7 j:ℝ) < m:=ax5 hr
            rw [B37 (by linarith:(el s.cs7 j:ℝ)-m<0)] at this ⊢
            refine (by linarith:_ ≤ |2*(j:ℝ)+1-r| + 2*t).trans ?_
            have c1:2*(j:ℝ)+2≤ r:=by exact_mod_cast hr
            have c2:(k:ℝ)≤ j:=by exact_mod_cast hj.1
            rw [B12 (by linarith),hZ]
            linarith [A30 ((r:ℝ)-2*k)]
          · have:m≤(el s.cs7 j:ℝ):=by
              rcases C19 (2*j) r with h' | h'
              · exact (bg3 (by omega)).ge
              · exact (ax0 hj.2 h').le
            rw [A34 (by linarith)];linarith
      _ = _:=by
          rw [← B71,B00,B32]
          congr 2
          rw [← B59];congr 1;ext j;simp;omega
  have h3:2*(((k-(r+1)/2:ℕ):ℝ)+((r/2-k:ℕ):ℝ)) ≤ |Z h| := by
    rw [hZ]
    rcases Nat.le_total (2*k) r with h' | h'
    · have:((2*((k-(r+1)/2)+(r/2-k))+2*k:ℕ):ℝ)≤(r:ℕ) :=
        Nat.cast_le.mpr (by omega)
      push_cast at this
      linarith [A30 ((r:ℝ)-2*k)]
    · have:((2*((k-(r+1)/2)+(r/2-k))+r:ℕ):ℝ)≤((2*k:ℕ):ℝ) :=
        Nat.cast_le.mpr (by omega)
      push_cast at this
      linarith [B64 ((r:ℝ)-2*k)]
  have h4:=A01 h3 (by positivity:0 ≤ |Z h| + 2*t)
  simp only [A96,A81,B00,A64,
    B59,B32,A43 hk] at h1 h2
  have h5 : |Z h| * |Z h| = Z h^2:=by rw [← sq,sq_abs]
  have h6:m*Z h=m*r-2*(m*k):=by rw [hZ];ring
  rw [h6]
  nlinarith
lemma bh7 {n:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n) :
  (s.lead:ℝ)+ct9 s-√n*(ct4 n s+√n)≤ value s:=by
 have ht:=V9 hS
 have hn:(s.cs7.card:ℝ)≤ n:=by exact_mod_cast card_le hS
 have hsq:√(n:ℝ)^2=n:=A78 (A04 _)
 have h1:=bi7 (R9 s.cs7) s s.cs7.card fun h b hl=>bz3 s h b hl
 have h2:ex s.cs7.card (fun h=>(s.lead:ℝ)+ct9 s +
   (med s.cs7*Z h+((-1/2)*Z h^2+(-ct4 n s) * |Z h|))) ≤
   ex s.cs7.card (fun h=>value (S9 (R9 s.cs7) s h)):=by
  refine C5 _ _ fun h hl=>?_
  have hl':h.length=s.cs7.card:=by simpa using hl
  refine (bz0 hS h hl').trans ?_
  rw [ct0.bl9]
  ·exact A30 _
  ·have:=aj5 h
   rw [az2 s h hl'.le,B97,Finset.image_eq_empty,Finset.Ico_eq_empty_iff]
   omega
 have h3:=bn5 s.cs7.card (A66 (n:ℝ)) (by rw [hsq];exact hn)
 unfold ex at h1 h2 h3
 simp only [C9,O9,bi2,ba0,OMA.B8.C8] at h2
 have h0:Z []=0:=by simp [Z]
 rw [h0] at h2
 nlinarith [A00 h3 ht,A66 (n:ℝ)]
lemma lock {n:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n) :
  |(s.lead:ℝ)| + ct9 s-√n*(ct4 n s+√n)≤ value s:=by
 rcases A52 0 (s.lead:ℝ) with h | h
 ·rw [A34 h];exact bh7 hS
 ·have:=bh7 (s:=ct0.cu0 s) (n:=n) hS
  rw [ct0.bp6,ct0.bb4,Int.cast_neg] at this
  rw [B12 h]
  exact this
lemma bb7 (s:cs8):(s.lead:ℝ)*q1 s = |(s.lead:ℝ)| * |q1 s| := by
 rw [← C14,A34]
 by_cases h0:s.lead=0
 ·simp [h0]
 ·rcases A52 0 (s.lead:ℝ) with h | h
  ·have:=am1 s true (by simpa [sg] using h) h0
   exact A13 h (by simpa [sg] using this)
  ·have:=am1 s false (by simpa [sg] using h) h0
   exact B88 h (by simpa [sg] using this)
lemma cb5 {n:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n) :
  med s.cs7*bal s≤ n * |bal s| := by
 rcases B01 s.cs7.card with h | h
 ·simp [bal,Finset.card_eq_zero.mp h]
 ·have h1:=(ac8 hS h).2
  have h2:(1:ℝ)≤ s.cs7.card:=by exact_mod_cast h
  have h3:=X8 s.cs7
  calc med s.cs7*bal s≤ med s.cs7 * |bal s| := A00 (A30 _) h3
   _≤ _:=A01 (by linarith) (A29 _)
lemma as8 (s:cs8):0≤ Lam s:=by
 rw [bs7,ct9,← A81]
 refine B10 fun i _=>?_
 have h1:=A30 (((i:ℝ)-med s.cs7)*rho i s)
 rw [C14] at h1
 nlinarith [A29 ((i:ℝ)-med s.cs7),ct0.at0 i s]
lemma cm6 {N w:ℝ} (hN1:1≤ N) (hw1:1≤ w)
  (h:(w^2-1)^2/4-(w^2-1)≤ N^3*(2*w)+2*N^4):w≤4*N:=by
 by_contra hc
 push Not at hc
 have e:(w^2-1)^2/4-(w^2-1)=w^4/4-3/2*w^2+5/4:=by ring
 rw [e] at h
 have hw0:0 < w:=by linarith
 have hNw:N≤ w/4:=by linarith
 have a1:N^3≤(w/4)^3:=A73 (by linarith) hNw 3
 have a2:N^4≤(w/4)^4:=A73 (by linarith) hNw 4
 have a3:16*w^2≤ w^4:=by
  have h16:16≤ w^2:=by nlinarith
  have:=A01 h16 (A35 w)
  linarith [show w^2*w^2=w^4 by ring]
 have a4:N^3*w≤(w/4)^3*w:=A01 a1 hw0.le
 have e3:(w/4)^3*w=w^4/64:=by ring
 have e4:(w/4)^4=w^4/256:=by ring
 rw [e3] at a4
 rw [e4] at a2
 linarith [B63 hw0 4]
lemma cf3 (hp:at4) (hr:aq0):au0:=by
 refine ⟨36,fun n s hn hS ht=>?_⟩
 have hn0:(0:ℝ)≤ n:=A04 _
 have hn1:(1:ℝ)≤ n:=by exact_mod_cast hn
 have hnp:(0:ℝ) < n:=by linarith
 obtain ⟨N,hN⟩:∃ N,N=(n:ℝ)^(1/3:ℝ):=⟨_,rfl⟩
 have hN1:1≤ N:=hN ▸ A49 hn1 (by norm_num)
 have e4:(n:ℝ)^(4/3:ℝ)=N^4:=by
  rw [hN,← A16,← A25 hn0];norm_num
 have e2:(n:ℝ)^(2/3:ℝ)=N^2:=by
  rw [hN,← A16,← A25 hn0];norm_num
 have e3:(n:ℝ)=N^3:=by
  rw [hN,← A16,← A25 hn0];norm_num
 have ht':√n*ct4 n s≤ N^4:=by
  rw [← e4]
  refine (A00 ht (A66 _)).trans_eq ?_
  rw [A63,← A21 hnp];norm_num
 have hsq:√(n:ℝ)*√n=N^3:=by rw [Real.mul_self_sqrt hn0];exact e3
 rw [e4,e2,← hN]
 have hL:=lock hS
 have hV:=V5 hp s
 rw [bb7] at hV
 have hm:=cb5 hS
 have hLam:=ay2 hr s
 have hLam0:=as8 s
 have hU:=az3 s
 have hB:=bm6 hr s
 have hq:=O5 s
 have hd:=A29 (s.lead:ℝ)
 have hdq:=A13 hd (by linarith:0≤1 - |q1 s|)
 set w:=√(1+U1 s) with hw
 have hw2:w^2=1+U1 s:=A78 (by linarith)
 have hw1:1≤ w:=Real.one_le_sqrt.mpr (by linarith)
 have hB2 : |bal s| ≤ 2*w:=by
  refine hB.trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  have h1:ent (q1 s)≤1 :=
   Real.binEntropy_le_log_two.trans (by linarith [Real.log_two_lt_d9])
  have h2:=ah0 hq
  nlinarith
 have h34:N^3≤ N^4:=A40 hN1 (by norm_num)
 have hmain:Lam s + |(s.lead:ℝ)| * (1 - |q1 s|)≤ N^3*(2*w)+2*N^4:=by
  have h1:(n:ℝ) * |bal s| ≤ N^3*(2*w):=by
   rw [e3];exact A00 hB2 (by positivity)
  have h2:√(n:ℝ)*(ct4 n s+√n)=√n*ct4 n s+√n*√n:=by ring
  rw [h2] at hL
  linarith
 have hwN:w≤4*N:=by
  refine cm6 hN1 hw1 ?_
  have hUe:U1 s=w^2-1:=by linarith
  rw [hUe] at hLam
  linarith
 have hmain':Lam s + |(s.lead:ℝ)| * (1 - |q1 s|)≤10*N^4:=by
  have:=A00 hwN (by positivity:0≤ N^3)
  have e:N^3*(4*N)=4*N^4:=by ring
  linarith
 have hN4:1≤ N^4:=A27 hN1
 have hdb : |(s.lead:ℝ)| * (1 - |q1 s|)≤10*N^4:=by linarith
 refine ⟨by linarith,by nlinarith,by linarith,by linarith,fun hbig=>?_⟩
 have hdpos:0 < |(s.lead:ℝ)| := by linarith
 have hqh:1/2 ≤ |q1 s| := by
  by_contra hc
  push Not at hc
  nlinarith
 have hdq':=bb7 s
 rcases lt_or_gt_of_ne (abs_pos.mp hdpos) with h | h
 ·rw [A98 h]
  rw [B37 h] at hdq'
  have:=mul_left_cancel₀ h.ne (by linarith:(s.lead:ℝ)*q1 s=s.lead*-|q1 s|)
  linarith
 ·rw [A99 h]
  rw [A75 h] at hdq'
  have:=mul_left_cancel₀ h.ne' hdq'
  linarith
def Y9 (r k u:ℕ):ℕ:=if u < k then r/2-1-u else (r+1)/2+(u-k)
def F6 (S:Finset ℕ) (k u:ℕ):ℕ:=el S (Y9 S.card k u)
section Wait
variable {S:Finset ℕ} {k:ℕ} (hk:2*k≤ S.card)
include hk
lemma ag1 {u:ℕ} (hu:u < k+k):Y9 S.card k u < S.card:=by
 unfold Y9;split_ifs <;> omega
lemma br4:Set.InjOn (F6 S k) (Finset.range (k+k)):=by
 intro u hu v hv h
 simp only [Finset.coe_range,Set.mem_Iio] at hu hv
 have:=am7 (ag1 hk hu) (ag1 hk hv) h
 unfold Y9 at this
 split_ifs at this <;> omega
lemma ci0 {n:ℕ} (hS:S⊆ Finset.Icc 1 n) {u:ℕ} (hu:u < k+k) :
  |(F6 S k u:ℝ)-med S| ≤ ((k+k:ℕ):ℝ)+((n:ℝ)-S.card):=by
 have h:=aw3 hS (ag1 hk hu)
 have h2 : |2*(Y9 S.card k u:ℝ)+1-S.card| ≤ 2*((k+k:ℕ):ℝ):=by
  have a1:((2*Y9 S.card k u+1:ℕ):ℝ)≤((S.card+2*(k+k):ℕ):ℝ):=by
   refine Nat.cast_le.mpr ?_
   unfold Y9;split_ifs <;> omega
  have a2:(S.card:ℝ)≤((2*Y9 S.card k u+1+2*(k+k):ℕ):ℝ):=by
   refine Nat.cast_le.mpr ?_
   unfold Y9;split_ifs <;> omega
  push_cast at a1 a2 ⊢
  rw [A44];constructor <;> linarith
 unfold F6
 linarith
lemma ce3 :
  ∑ u∈ Finset.range (k+k),Real.sign ((F6 S k u:ℝ)-med S)=0:=by
 rw [Finset.sum_range_add]
 have h1:∀ u∈ Finset.range k,Real.sign ((F6 S k u:ℝ)-med S)=-1:=fun u hu=>by
  rw [A36] at hu
  have:(F6 S k u:ℝ) < med S:=ax5 (by unfold Y9;rw [A09 hu];omega)
  exact A98 (by linarith)
 have h2:∀ u∈ Finset.range k,Real.sign ((F6 S k (k+u):ℝ)-med S)=1 :=
  fun u hu=>by
   rw [A36] at hu
   have:med S<(F6 S k (k+u):ℝ) :=
    ax0 (ag1 hk (by omega)) (by unfold Y9;rw [A08 (by omega)];omega)
   exact A99 (by linarith)
 rw [A42 rfl h1,A42 rfl h2];simp
end Wait
lemma ax2 (s:cs8) (k:ℕ):∀ h:A8,
  (S9 (fun h _=>F6 s.cs7 k h.length) s h).cs7 =
   s.cs7 \ (Finset.range h.length).image (F6 s.cs7 k)
 | []=>by simp [S9]
 | b :: h=>by
   rw [S9,S5,ax2 s k h]
   ext i
   simp only [A87,C21,A02,Finset.range_add_one,
    Finset.image_insert,Finset.mem_insert]
   tauto
lemma bm0 {s:cs8} (h0:s.lead=0) {k:ℕ} {D:ℝ}
  (hD:∀ u < k+k,|(F6 s.cs7 k u:ℝ)-med s.cs7| ≤ D):∀ h:A8,
  h.length≤ k+k →
  |((S9 (fun h _=>F6 s.cs7 k h.length) s h).lead:ℝ)-med s.cs7*Z h| ≤
   h.length*D
 | [],_=>by simp [S9,h0,Z]
 | b :: h,hl=>by
   simp only [A02] at hl
   have ih:=bm0 h0 hD h (by omega)
   have h1:=hD h.length (by omega)
   rw [S9,ct0.U8,aq9]
   have h2 : |sg b*((F6 s.cs7 k h.length:ℝ)-med s.cs7)| ≤ D:=by
    rwa [ct0.P9]
   have h3:=B62 (((S9 (fun h _=>F6 s.cs7 k h.length) s h).lead:ℝ) -
    med s.cs7*Z h) (sg b*((F6 s.cs7 k h.length:ℝ)-med s.cs7))
   push_cast [A02]
   refine (A61 ?_).trans (h3.trans (by linarith))
   congr 1;ring
lemma ci6 {n k:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n) (h0:s.lead=0)
  (hk:2*k≤ s.cs7.card) :
  ct9 s+med s.cs7*(13/32*√((k+k:ℕ):ℝ)) -
   2*(((k+k:ℕ):ℝ)*(((k+k:ℕ):ℝ)+ct4 n s)) -
   √n*(((k+k:ℕ):ℝ)+ct4 n s+√n)≤ value s:=by
 set D:=((k+k:ℕ):ℝ)+ct4 n s with hDdef
 have hD:∀ u < k+k,|(F6 s.cs7 k u:ℝ)-med s.cs7| ≤ D :=
  fun u hu=>ci0 hk hS hu
 have hinj:=br4 hk
 have hmem:∀ u < k+k,F6 s.cs7 k u∈ s.cs7:=fun u hu=>ar2 (ag1 hk hu)
 have h1:=bi7 (fun h _=>F6 s.cs7 k h.length) s (k+k)
  fun h _ hl=>by
   rw [ax2,C21]
   refine ⟨hmem _ hl,fun hc=>?_⟩
   obtain ⟨u,hu,he⟩:=Finset.mem_image.mp hc
   rw [A36] at hu
   have:=hinj (by simp;omega) (by simp;omega) he
   omega
 have hsub:(Finset.range (k+k)).image (F6 s.cs7 k)⊆ s.cs7:=fun i hi=>by
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hi
  exact hmem u (Finset.mem_range.mp hu)
 have h2:ex (k+k) (fun h=>(ct9 s-2*(((k+k:ℕ):ℝ)*D)-√n*(D+√n)) +
   med s.cs7 * |Z h|) ≤
   ex (k+k) (fun h=>value (S9 (fun h _=>F6 s.cs7 k h.length) s h)):=by
  refine C5 _ _ fun h hl=>?_
  have hl':h.length=k+k:=by simpa using hl
  set s':=S9 (fun h _=>F6 s.cs7 k h.length) s h with hs'
  have hh:s'.cs7=s.cs7 \ (Finset.range (k+k)).image (F6 s.cs7 k):=by
   rw [hs',ax2,hl']
  have hS':s'.cs7⊆ Finset.Icc 1 n:=by
   rw [hh];exact Finset.sdiff_subset.trans hS
  have hcard:s'.cs7.card+(k+k)=s.cs7.card:=by
   have e:=B25 hsub
   rw [B22 hinj,A64] at e
   rw [hh];exact e
  have hmiss:ct4 n s'=D:=by
   have:(s'.cs7.card:ℝ)+((k+k:ℕ):ℝ)=s.cs7.card:=by exact_mod_cast hcard
   rw [hDdef];unfold ct4;linarith
  have hL:=lock hS'
  rw [hmiss] at hL
  have hlead:=bm0 h0 hD h hl'.le
  rw [hl'] at hlead
  have hsplit:∀ f:ℕ→ ℝ,∑ i∈ s'.cs7,f i+∑ u∈ Finset.range (k+k),
    f (F6 s.cs7 k u)=∑ i∈ s.cs7,f i:=fun f=>by
   rw [← Finset.sum_sdiff hsub,hh,C17 hinj]
  have hsgn:∑ i∈ s'.cs7,Real.sign ((i:ℝ)-med s.cs7)=0:=by
   have e1:=hsplit fun i=>Real.sign ((i:ℝ)-med s.cs7)
   have e2:=ce3 hk
   rw [sign_sum s.cs7] at e1
   linarith
  have hsp:=bu6 s'.cs7 (med s.cs7) (med s'.cs7) hsgn
  have e1:=hsplit fun i => |(i:ℝ)-med s.cs7|
  have e2:∑ u∈ Finset.range (k+k),|(F6 s.cs7 k u:ℝ)-med s.cs7| ≤
    ((k+k:ℕ):ℝ)*D:=by
   have:=Finset.sum_le_card_nsmul (Finset.range (k+k))
    (fun u => |(F6 s.cs7 k u:ℝ)-med s.cs7|) D
    fun u hu=>hD u (Finset.mem_range.mp hu)
   rwa [A64,B32] at this
  have e3:med s.cs7 * |Z h| ≤ |(s'.lead:ℝ)| + ((k+k:ℕ):ℝ)*D:=by
   have a1:med s.cs7 * |Z h| = |med s.cs7*Z h| := by
    rw [C14,A34 (X8 _)]
   have a2:=abs_sub_abs_le_abs_sub (med s.cs7*Z h) (s'.lead:ℝ)
   rw [abs_sub_comm] at a2
   rw [a1];linarith
  unfold ct9 at hL ⊢
  linarith
 have h3:=A00 (bo0 (k+k)) (X8 s.cs7)
 unfold ex at h1 h2 h3
 rw [C9,O9,OMA.B8.C8] at h2
 linarith
end Value
lemma am2:cb0:=Value.am2
lemma cg9:bd8:=Value.cd8 ct0.edge ct0.payoff ct0.be8
lemma cq8:bd9:=Value.bm6 ct0.be8
lemma cq0:bd4:=by
 refine ⟨2,1/8,by norm_num,fun n J s hS ht hJ hJn=>?_⟩
 obtain ⟨k,rfl⟩:=hJ
 have hn0:(0:ℝ)≤ n:=A04 _
 have ht0:=Value.V9 hS
 have hk:2*k≤ s.cs7.card:=by
  have:((2*k:ℕ):ℝ)≤ s.cs7.card:=by
   unfold ct4 at ht;push_cast at hJn ⊢;linarith
  exact_mod_cast this
 have h:=(Value.ci6 (s:=⟨s.cs7,0,0⟩) hS (by simp [cs8.lead]) hk).trans
  (Value.bo1 s)
 have e1:ct9 ⟨s.cs7,0,0⟩=ct9 s:=rfl
 have e2:ct4 n ⟨s.cs7,0,0⟩=ct4 n s:=rfl
 rw [e1,e2] at h
 simp only at h
 have hm:3/8*(n:ℝ)≤ med s.cs7:=by
  rcases B01 s.cs7.card with h' | h'
  ·have:(n:ℝ)≤0:=by unfold ct4 at ht;rw [h'] at ht;push_cast at ht;linarith
   linarith [Value.X8 s.cs7]
  ·have:=(Value.ac8 hS h').1
   unfold ct4 at ht;linarith
 have hJ0:=A66 ((k+k:ℕ):ℝ)
 have h4:=A01 hm hJ0
 have h5:0≤(n:ℝ)*√((k+k:ℕ):ℝ):=by positivity
 have h6:0≤ √(n:ℝ)*(((k+k:ℕ):ℝ)+ct4 n s+√n):=by positivity
 nlinarith
lemma bh8:au0:=Value.cf3 ct0.payoff ct0.be8
end TwoBasket
end

/- Part: ae2 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
namespace ae2
structure by4 (n:ℕ) (b:ℝ):Prop where
 one:1≤ b
 n1:(n:ℝ)=b^6
 sq:√(n:ℝ)=b^3
 p13:(n:ℝ)^(1/3:ℝ)=b^2
 p23:(n:ℝ)^(2/3:ℝ)=b^4
 p43:(n:ℝ)^(4/3:ℝ)=b^8
 p56:(n:ℝ)^(5/6:ℝ)=b^5
 m13:(n:ℝ)^(-(1/3):ℝ)=(b^2)⁻¹
lemma aq4 (B:ℝ):∃ N:ℕ,∀ n≥ N,∃ b:ℝ,B≤ b∧ by4 n b:=by
 have h:Filter.Tendsto (fun n:ℕ=>(n:ℝ)^(1/6:ℝ)) Filter.atTop Filter.atTop :=
  (B02 (by norm_num)).comp A55
 obtain ⟨N,hN⟩:=A92.1 (h.eventually_ge_atTop (max B 1))
 refine ⟨N,fun n hn=>⟨(n:ℝ)^(1/6:ℝ),(A07 _ _).trans (hN n hn),?_⟩⟩
 have h0:(0:ℝ)≤ n:=A04 n
 have key:∀ k:ℕ,((n:ℝ)^(1/6:ℝ))^k=(n:ℝ)^((k:ℝ)/6):=fun k=>by
  rw [← A16,← A25 h0];congr 1;ring
 refine ⟨(A03 _ _).trans (hN n hn),?_,?_,?_,?_,?_,?_,?_⟩
 ·rw [key];norm_num
 ·rw [key,A63];norm_num
 ·rw [key];norm_num
 ·rw [key];norm_num
 ·rw [key];norm_num
 ·rw [key];norm_num
 ·rw [key,A51 h0];norm_num
lemma cm0 (q:ℝ):ent |q| = ent q:=by
 rcases abs_choice q with h | h <;> rw [h]
 unfold ent
 rw [← B67];congr 1;ring
lemma ah0 {q:ℝ} (hq : |q| ≤ 1):0≤ ent q:=by
 have:=A44.1 hq
 exact Real.binEntropy_nonneg (by linarith) (by linarith)
lemma co8 {c:ℝ} (hc:0 < c):∃ η:ℝ,0 < η∧ η≤1/2 ∧
  ∀ q:ℝ,|q| ≤ 1→ c≤ ent q → |q| ≤ 1-η:=by
 have h:=Real.binEntropy_continuous.continuousAt (x:=0)
 obtain ⟨δ,hδ,H⟩:=Metric.continuousAt_iff.1 h c hc
 refine ⟨min δ (1/2),lt_min hδ (by norm_num),A69 _ _,fun q hq hcq=>?_⟩
 by_contra hlt
 have h1:=A80 δ (1/2)
 have:=@H ((1 - |q|)/2) (by
  rw [Real.dist_eq,sub_zero,A34 (by linarith)];linarith)
 rw [Real.binEntropy_zero,Real.dist_eq,sub_zero,← B67] at this
 rw [← cm0] at hcq
 have e:1-(1 - |q|)/2=(1 + |q|)/2:=by ring
 rw [e] at this
 have h2:=(A30 _).trans_lt this
 unfold ent at hcq
 linarith
lemma ap1 (i:ℕ) (s:cs8) (x:ℝ):0≤1-Real.sign x*rho i s:=by
 have:=A44.1 (ct0.at0 i s)
 rcases C03 x with h | h | h <;> rw [h] <;> linarith
lemma as8 (s:cs8):0≤ Lam s :=
 B10 fun _ _=>A13 (A29 _) (ap1 _ _ _)
lemma X8 (S:Finset ℕ):0≤ med S:=by unfold med;positivity
lemma waiting (hD:bd4) (κ:ℝ) (hκ:0 < κ):∃ k:ℝ,0 < k∧ ∃ B:ℝ,
  ∀ (n:ℕ) (b:ℝ) (s:cs8),by4 n b→ B≤ b→ s.cs7⊆ Finset.Icc 1 n →
   ct4 n s≤ κ*b^4→ ct9 s+k*b^8≤ value s:=by
 obtain ⟨C₀,γ,hγ,H⟩:=hD
 obtain ⟨C,hC,hC1⟩:∃ C:ℝ,C₀≤ C∧1≤ C:=⟨max C₀ 1,A07 _ _,A03 _ _⟩
 set e:ℝ:=min 1 (γ/(8*C*(1+κ))) with he
 have hd:0<8*C*(1+κ):=by positivity
 have he0:0 < e:=lt_min B50 (by positivity)
 have he1:e≤1:=A80 _ _
 have he2:e*(8*C*(1+κ))≤ γ:=(A18 hd).1 (A69 _ _)
 refine ⟨γ*e/4,by positivity,
  max (2/e) (max (4*(κ+1)) (8*C*(κ+2)/(γ*e))),fun n b s p hb hs ht=>?_⟩
 have hb1:=p.one
 have b0:0 < b:=by linarith
 have h1:2≤ b*e:=(A17 he0).1 ((A07 _ _).trans hb)
 have h2:4*(κ+1)≤ b:=((A07 _ _).trans (A03 _ _)).trans hb
 have h3:8*C*(κ+2)≤ b*(γ*e) :=
  (A17 (by positivity)).1 (((A03 _ _).trans (A03 _ _)).trans hb)
 have hbb:b≤ b^2:=by nlinarith
 have hb4:0 < b^4:=by positivity
 have hx:4≤ e^2*b^4:=by
  have:4≤(b*e)^2:=by nlinarith
  have h':(b*e)^2≤ e^2*b^4:=by
   have:b^2≤ b^4:=A40 hb1 (by norm_num)
   nlinarith [A35 e]
  linarith
 set k:ℕ:=⌊e^2*b^4/2⌋₊
 have hk1:(k:ℝ)≤ e^2*b^4/2:=B21 (by positivity)
 have hk2:e^2*b^4/2 < k+1:=A77 _
 have hJ1:((2*k:ℕ):ℝ)≤ e^2*b^4:=by push_cast;linarith
 have hJ2:(e*b^2/2)^2≤((2*k:ℕ):ℝ):=by push_cast;nlinarith
 have hJ3:((2*k:ℕ):ℝ)≤ b^4:=hJ1.trans (by nlinarith [pow_le_one₀ he0.le he1 (n:=2)])
 have hsq:e*b^2/2≤ √((2*k:ℕ):ℝ):=A62 hJ2
 have h64:b^4*(4*(κ+1))≤ b^6:=by
  have:b^4*(4*(κ+1))≤ b^4*b^2:=by gcongr;linarith
  calc _≤ _:=this
   _=b^6:=by ring
 have hV:=H n (2*k) s hs (by rw [p.n1];nlinarith) ⟨k,by ring⟩ (by rw [p.n1];nlinarith)
 rw [p.sq,p.n1] at hV
 set J:ℝ:=((2*k:ℕ):ℝ)
 set t:=ct4 n s
 have hJ0:0≤ J:=A04 _
 have ht0:0≤ t:=by
  have:=A47 hs
  rw [A86,A88] at this
  have:(s.cs7.card:ℝ)≤ n:=by exact_mod_cast this
  simp only [t,ct4];linarith
 have g1:γ*b^6*(e*b^2/2)≤ γ*b^6*√J:=by gcongr
 have g2:C₀*J*(J+t)≤ γ*e/8*b^8:=by
  calc C₀*J*(J+t)≤ C*(e^2*b^4)*(b^4+κ*b^4):=by gcongr
   _=e*(8*C*(1+κ))*(e*b^8/8):=by ring
   _≤ γ*(e*b^8/8):=by gcongr
   _=_:=by ring
 have g3:C₀*b^3*(J+t+b^3)≤ γ*e/8*b^8:=by
  have h34:b^3≤ b^4:=A40 hb1 (by norm_num)
  calc C₀*b^3*(J+t+b^3)≤ C*b^3*(b^4+κ*b^4+b^4):=by gcongr
   _=8*C*(κ+2)*(b^7/8):=by ring
   _≤ b*(γ*e)*(b^7/8):=by gcongr
   _=_:=by ring
 have:γ*b^6*(e*b^2/2)=γ*e/2*b^8:=by ring
 linarith
lemma V9 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n):0≤ ct4 n s:=by
 have:=A47 hs
 rw [A86,A88] at this
 have:(s.cs7.card:ℝ)≤ n:=by exact_mod_cast this
 unfold ct4;linarith
lemma ck5 (hM:cb0) (hA:bd8) (hB:bd9) (hD:bd4) (hE:au0)
  (κ:ℝ) (hκ:0 < κ):∃ k₁ η B:ℝ,0 < k₁∧0 < η∧ η≤1/2 ∧
  ∀ (n:ℕ) (b:ℝ) (s:cs8),by4 n b→ B≤ b→ s.cs7⊆ Finset.Icc 1 n →
   ct4 n s≤ κ*b^4 → |(s.lead:ℝ)| ≤ 2*k₁*b^8 → |q1 s| ≤ 1-η:=by
 obtain ⟨k,hk,B,hW⟩:=waiting hD κ hκ
 obtain ⟨C₀,hE⟩:=hE
 obtain ⟨C,hC,hC1⟩:∃ C:ℝ,C₀≤ C∧1≤ C:=⟨max C₀ 1,A07 _ _,A03 _ _⟩
 obtain ⟨η,h0,h1,hη⟩:=co8 (c:=k^2/(16*(C+1))) (by positivity)
 refine ⟨k/8,η,max B (max (4/k) (max (κ+1) 2)),by positivity,h0,h1,
  fun n b s p hb hs ht hl=>hη _ (ct0.O5 s) ?_⟩
 have hb1:=p.one
 have b0:0 < b:=by linarith
 have b1:4≤ b*k:=(A17 hk).1 (((A07 _ _).trans (A03 _ _)).trans hb)
 have b2:κ+1≤ b :=
  (((A07 _ _).trans (A03 _ _)).trans (A03 _ _)).trans hb
 have hbn:(1:ℝ)≤ n:=by rw [p.n1];exact A27 hb1
 have hn:1≤ n:=by exact_mod_cast hbn
 have h45:κ*b^4≤ b^5:=by
  calc κ*b^4≤ b*b^4:=by gcongr;linarith
   _=b^5:=by ring
 have h56:b^5+1≤ b^6:=by
  have b3:2≤ b :=
   (((A03 _ _).trans (A03 _ _)).trans (A03 _ _)).trans hb
  have:1≤ b^5:=A27 hb1
  calc b^5+1≤ b^5*2:=by linarith
   _≤ b^5*b:=by gcongr
   _=b^6:=by ring
 have hne:s.cs7.Nonempty:=by
  rw [← B08]
  have:(0:ℝ) < s.cs7.card:=by
   unfold ct4 at ht;rw [p.n1] at ht;linarith
  exact_mod_cast this
 have hmed:med s.cs7≤ b^6:=by
  have:=(A44.1 ((hM n s hs).2 hne)).2
  rw [p.n1] at this;linarith
 have hV:=hW n b s p ((A07 _ _).trans hb) hs ht
 obtain ⟨a1,a2,-⟩:=hA s
 have hLam:-1≤ Lam s:=by linarith [as8 s]
 have hdq:(s.lead:ℝ)*q1 s≤2*(k/8)*b^8:=by
  calc (s.lead:ℝ)*q1 s ≤ |(s.lead:ℝ)*q1 s| := A30 _
   _ = |(s.lead:ℝ)| * |q1 s| := C14 _ _
   _ ≤ |(s.lead:ℝ)| * 1:=by gcongr;exact ct0.O5 s
   _≤ _:=by linarith
 have hkb:4≤ k*b^8:=by
  calc 4≤ b*k:=b1
   _≤ b^8*k:=by gcongr;exact B28 hb1 (by norm_num)
   _=_:=by ring
 have hmb:k/2*b^8≤ med s.cs7*bal s:=by linarith
 have hbal:k/2*b^2≤ bal s:=by
  by_contra hlt
  push Not at hlt
  have:med s.cs7*bal s < k/2*b^8:=by
   rcases A52 (bal s) 0 with h | h
   ·have:=A57 (X8 s.cs7) h
    linarith
   ·calc med s.cs7*bal s≤ b^6*bal s:=by gcongr
     _ < b^6*(k/2*b^2):=by gcongr
     _=_:=by ring
  linarith
 obtain ⟨-,hU,-⟩:=hE n s hn hs (by rw [p.p56];linarith)
 rw [p.p23] at hU
 have hpos:0 < k/2*b^2:=by positivity
 have hsq:=(Real.le_sqrt' hpos).1 (hbal.trans ((A30 _).trans (hB s)))
 have he:=ah0 (ct0.O5 s)
 have hU':1+U1 s≤(C+1)*b^4:=by
  have:1≤ b^4:=A27 hb1
  have:C₀*b^4≤ C*b^4:=by gcongr
  linarith
 have h5:(k/2*b^2)^2≤4*ent (q1 s)*((C+1)*b^4):=hsq.trans (by gcongr)
 rw [A17 (by positivity)]
 have hb4:0 < b^4:=by positivity
 refine B42 ?_ hb4
 calc k^2*b^4=4*(k/2*b^2)^2:=by ring
  _≤4*(4*ent (q1 s)*((C+1)*b^4)):=by gcongr
  _=_:=by ring
lemma bn9 {n:ℕ} {S:Finset ℕ} (hS:S⊆ Finset.Icc 1 n) {u v:ℝ} (hu:0≤ u)
  (hv:v≤ n):v-u-1-((n:ℝ)-S.card) ≤
   ((S.filter fun i:ℕ=>u < i∧(i:ℝ) < v).card:ℝ):=by
 have h1:Finset.Ico (⌊u⌋₊+1) ⌈v⌉₊ ⊆
   (S.filter fun i:ℕ=>u < i∧(i:ℝ) < v) ∪ (Finset.Icc 1 n \ S):=fun i hi=>by
  rw [B65] at hi
  have i1:u < i:=(Nat.floor_lt hu).1 hi.1
  have i2:(i:ℝ) < v:=Nat.lt_ceil.1 hi.2
  have i3:i≤ n:=by exact_mod_cast (i2.le.trans hv)
  simp only [Finset.mem_union,A11,C21,A38]
  by_cases h:i∈ S
  ·exact Or.inl ⟨h,i1,i2⟩
  ·exact Or.inr ⟨⟨by omega,i3⟩,h⟩
 have h2:=(A47 h1).trans (B91 _ _)
 rw [B59,C04 hS,A86,A88] at h2
 have h3:=A47 hS
 rw [A86,A88] at h3
 have h4:⌈v⌉₊+S.card ≤
   (S.filter fun i:ℕ=>u < i∧(i:ℝ) < v).card+n+(⌊u⌋₊+1):=by omega
 have h5:((⌈v⌉₊:ℕ):ℝ)+S.card ≤
   ((S.filter fun i:ℕ=>u < i∧(i:ℝ) < v).card:ℝ)+n+(⌊u⌋₊+1):=by
  exact_mod_cast h4
 linarith [B49 v,B21 hu]
lemma ay2 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n) {u v g η:ℝ} (hu:0≤ u)
    (hv:v≤ n) (hg:0≤ g) (hη:0≤ η)
    (H:∀ i∈ s.cs7,u < i→(i:ℝ) < v→ g ≤ |(i:ℝ)-med s.cs7| ∧
      η≤1-Real.sign ((i:ℝ)-med s.cs7)*rho i s) :
    η*g*(v-u-1-ct4 n s)≤ Lam s:=by
  calc η*g*(v-u-1-ct4 n s)
      ≤ η*g*((s.cs7.filter fun i:ℕ=>u < i∧(i:ℝ) < v).card:ℝ):=by
        gcongr;exact bn9 hs hu hv
    _ = ∑ i∈ s.cs7.filter (fun i:ℕ=>u < i∧(i:ℝ) < v),g*η:=by
        rw [B00,B32];ring
    _ ≤ ∑ i∈ s.cs7.filter (fun i:ℕ=>u < i∧(i:ℝ) < v),
          |(i:ℝ)-med s.cs7| * (1-Real.sign ((i:ℝ)-med s.cs7)*rho i s):=by
        refine A68 fun i hi=>?_
        rw [A11] at hi
        obtain ⟨h1,h2⟩:=H i hi.1 hi.2.1 hi.2.2
        gcongr
    _ ≤ Lam s:=B19 (B47 _ _)
        fun _ _ _=>A13 (A29 _) (ap1 _ _ _)
lemma bn0 {G D η C κ b L t:ℝ} (hη:0 < η) (hκ:0≤ κ) (hC:0≤ C) (hb:1≤ b)
  (hD:D=4*(κ+1)+8*C/η+1) (hL:L≤ C*b^8) (ht:t≤ κ*b^4)
  (h:η*(G/2)*(G/2-1-t)≤ L):G≤ D*b^4:=by
 by_contra hlt
 push Not at hlt
 have hb4:1≤ b^4:=A27 hb
 have hq:0≤8*C/η:=by positivity
 have h1:4*(κ+1)*b^4≤ D*b^4:=by gcongr;linarith
 have hD1:1≤ D:=by rw [hD];linarith
 have hG:0 < G:=by nlinarith
 have h2:G/4≤ G/2-1-t:=by nlinarith
 have h3:η*(G/2)*(G/4)≤ C*b^8 :=
  (A00 h2 (by positivity)).trans (h.trans hL)
 have h4:(D*b^4)*(D*b^4) < G*G :=
  mul_self_lt_mul_self (by positivity) hlt
 have h5:8*C < η*(D*D):=by
  have h6:8*C/η < D:=by rw [hD];linarith
  have h7:8*C < D*η:=(B77 hη).1 h6
  nlinarith
 have h8:8*C*b^8 < η*(D*D)*b^8:=by gcongr
 nlinarith [mul_lt_mul_of_pos_left h4 hη]
lemma ci4 (hE:au0) (κ:ℝ) (hκ:0 < κ):∃ B:ℝ,∀ η:ℝ,0 < η→ η≤1→ ∃ D:ℝ,
  0 < D∧ ∀ (n:ℕ) (b:ℝ) (s:cs8) (f:Bool),by4 n b→ B≤ b →
   s.cs7⊆ Finset.Icc 1 n→ s.cs7.Nonempty→ ct4 n s≤ κ*b^4 →
   (ct1 s [f]≤1-η→(ct3 s f:ℝ)-med (run s [f]).cs7≤ D*b^4) ∧
   (-(1-η)≤ ct1 s [f]→ med (run s [f]).cs7≤ n →
    med (run s [f]).cs7-ct3 s f≤ D*b^4):=by
 obtain ⟨C₀,hE⟩:=hE
 obtain ⟨C,hC,hC1⟩:∃ C:ℝ,C₀≤ C∧1≤ C:=⟨max C₀ 1,A07 _ _,A03 _ _⟩
 refine ⟨κ+1,fun η hη hη1=>⟨4*((κ+1)+1)+8*C/η+1,by positivity,
  fun n b s f p hb hs hne ht=>?_⟩⟩
 have hb1:=p.one
 have hmem:=ct0.G7 hne f
 have hhand:(run s [f]).cs7=s.cs7.erase (ct3 s f):=ct0.S5 _ _ _
 have hs':(run s [f]).cs7⊆ Finset.Icc 1 n :=
  (ct0.E9 s [f]).trans hs
 have hcn:(ct3 s f:ℝ)≤ n:=by exact_mod_cast (A38.1 (hs hmem)).2
 have hmiss:ct4 n (run s [f])≤(κ+1)*b^4:=by
  have h1:1≤ s.cs7.card:=B08.2 hne
  have:ct4 n (run s [f])=ct4 n s+1:=by
   unfold ct4;rw [hhand,A24 hmem,A43 h1];push_cast;ring
  have:1≤ b^4:=A27 hb1
  linarith
 have hLam:Lam (run s [f])≤ C*b^8:=by
  have hbn:(1:ℝ)≤ n:=by rw [p.n1];exact A27 hb1
  have h45:(κ+1)*b^4≤ b^5:=by
   calc (κ+1)*b^4≤ b*b^4:=by gcongr
    _=b^5:=by ring
  have:=(hE n _ (by exact_mod_cast hbn) hs' (by rw [p.p56];linarith)).1
  rw [p.p43] at this
  exact this.trans (by gcongr)
 set s':=run s [f]
 set c:=ct3 s f
 constructor
 ·intro hX
  rcases A52 ((c:ℝ)-med s'.cs7) 0 with h0 | h0
  ·exact h0.trans (by positivity)
  refine bn0 (L:=Lam s') (t:=ct4 n s') hη (by positivity) (by positivity) hb1 rfl
   hLam hmiss ?_
  have:=ay2 (η:=η) (g:=((c:ℝ)-med s'.cs7)/2) hs'
   (u:=med s'.cs7+((c:ℝ)-med s'.cs7)/2) (v:=c)
   (by linarith [X8 s'.cs7]) hcn (by linarith) hη.le
   fun i hi h1 h2=>by
    have hpos:0<(i:ℝ)-med s'.cs7:=by linarith
    rw [A75 hpos,A99 hpos]
    have:=(bh3 s f i (hhand ▸ hi)).1 (by exact_mod_cast h2)
    constructor <;> linarith
  convert this using 2;ring
 ·intro hX hmn
  rcases A52 (med s'.cs7-(c:ℝ)) 0 with h0 | h0
  ·exact h0.trans (by positivity)
  refine bn0 (L:=Lam s') (t:=ct4 n s') hη (by positivity) (by positivity) hb1 rfl
   hLam hmiss ?_
  have:=ay2 (η:=η) (g:=(med s'.cs7-(c:ℝ))/2) hs'
   (u:=c) (v:=med s'.cs7-(med s'.cs7-(c:ℝ))/2)
   (by positivity) (by linarith) (by linarith) hη.le
   fun i hi h1 h2=>by
    have hneg:(i:ℝ)-med s'.cs7<0:=by linarith
    rw [B37 hneg,A98 hneg]
    have:=(bh3 s f i (hhand ▸ hi)).2 (by exact_mod_cast h1)
    constructor <;> linarith
  convert this using 2;ring
lemma bp1 (n:ℕ) : |(mid n:ℝ)-((n:ℝ)+1)/2| ≤ 1:=by
 have h1:2*mid n≤ n+3:=by unfold mid;omega
 have h2:n+2≤2*mid n:=by unfold mid;omega
 have h1':2*(mid n:ℝ)≤ n+3:=by exact_mod_cast h1
 have h2':(n:ℝ)+2≤2*mid n:=by exact_mod_cast h2
 rw [A44];constructor <;> linarith
lemma bo2 (s:cs8) (b:Bool) : |ct1 s [b]| = |q1 (run s [b])| :=
 ct0.P9 _ _
end ae2
open ae2 in
lemma middle:X4:=fun κ hκ=>by
 obtain ⟨k₁,η,B₁,hk,h0,h1,H1⟩:=ck5 am2 cg9 cq8 cq0 bh8 κ hκ
 obtain ⟨B₂,H2⟩:=ci4 bh8 κ hκ
 obtain ⟨D,hD0,H2⟩:=H2 η h0 (by linarith)
 obtain ⟨N,hN⟩:=aq4 (max B₁ (max B₂ (κ+2)))
 refine ⟨k₁,η,D+κ+2,hk,h0,h1,N,fun n s hn hs=>?_⟩
 obtain ⟨b,hb,p⟩:=hN n hn
 obtain ⟨hs,ht⟩:=hs
 have hb1:=p.one
 have b1:B₁≤ b:=(A07 _ _).trans hb
 have b2:B₂≤ b:=((A07 _ _).trans (A03 _ _)).trans hb
 have b3:κ+2≤ b:=((A03 _ _).trans (A03 _ _)).trans hb
 rw [p.p23] at ht ⊢
 rw [p.p43]
 refine ⟨fun hl=>H1 n b s p b1 hs ht hl,fun f=>?_⟩
 have hb4:1≤ b^4:=A27 hb1
 have h46:(κ+2)*b^4≤ n:=by
  rw [p.n1]
  calc (κ+2)*b^4≤ b^2*b^4:=by gcongr;nlinarith
   _=b^6:=by ring
 have hcard:2≤ s.cs7.card:=by
  have:(2:ℝ)≤ s.cs7.card:=by unfold ct4 at ht;linarith
  exact_mod_cast this
 have hne:s.cs7.Nonempty:=B08.1 (by omega)
 obtain ⟨h3,h4⟩:=H2 n b s f p b2 hs hne ht
 have hs':(run s [f]).cs7⊆ Finset.Icc 1 n:=(ct0.E9 s [f]).trans hs
 have hc':=ct0.E4 s [f]
 simp only [B45] at hc'
 have hmiss:ct4 n (run s [f])=ct4 n s+1:=by
  unfold ct4;rw [hc',A43 (by omega)];push_cast;ring
 have hmed:=(am2 n _ hs').2 (B08.1 (by omega))
 rw [hmiss] at hmed
 have hmed':=A44.1 hmed
 have hmid:=A44.1 (bp1 n)
 have hmn:med (run s [f]).cs7≤ n:=by linarith
 have key1:ct1 s [f]≤1-η→(ct3 s f:ℝ)-mid n≤(D+κ+2)*b^4:=fun h=>by
  nlinarith [h3 h]
 have key2:-(1-η)≤ ct1 s [f]→(mid n:ℝ)-ct3 s f≤(D+κ+2)*b^4:=fun h=>by
  nlinarith [h4 h hmn]
 have hR:0≤(D+κ+2)*b^4:=by positivity
 refine ⟨fun h=>?_,fun h hlt=>?_,fun h hlt=>?_⟩
 ·rw [← bo2] at h
  have:=A44.1 h
  rw [A44];constructor <;> linarith [key1 this.2,key2 this.1]
 ·have:(mid n:ℝ) < ct3 s f:=by exact_mod_cast hlt
  rw [A44];constructor <;> linarith [key1 (by linarith)]
 ·have:(ct3 s f:ℝ) < mid n:=by exact_mod_cast hlt
  rw [A44];constructor <;> linarith [key2 (by linarith)]
namespace ae2
lemma W2 (ℓ b:Bool) (s:cs8) (t:A8) :
  ld ℓ (run s (b :: t))=ld ℓ (run s t)+sg ℓ*sg b*ct3 (run s t) b:=by
 unfold ld
 rw [run,ct0.U8];ring
lemma ay0 (ℓ b:Bool):sg ℓ*sg b=1∨ sg ℓ*sg b=-1:=by
 cases ℓ <;> cases b <;> simp [sg]
lemma cg1 (ℓ:Bool) (s:cs8) : |ld ℓ s| = |(s.lead:ℝ)| := ct0.P9 _ _
lemma cp2 (ℓ:Bool) (s:cs8) (t:A8) (f:ℝ→ ℝ) :
  avg (fun b=>f (ld ℓ (run s (b :: t)))) =
   (f (ld ℓ (run s t)+ct3 (run s t) ℓ)+f (ld ℓ (run s t)-ct3 (run s t) (!ℓ)))/2:=by
 simp only [W2]
 cases ℓ <;> simp [avg,sg,B61,B39]
lemma aa3 {n:ℕ} {s:cs8} {h:A8} (hl:h.length≤ s.cs7.card) :
  ct4 n (run s h)=ct4 n s+h.length:=by
 unfold ct4;rw [ct0.E4,A43 hl];ring
def ca6 (s:cs8) (ℓ:Bool) (H:ℝ) (t:A8):Prop :=
 t≠ []∧(ld ℓ (run s t)≤0∨ H≤ ld ℓ (run s t))
lemma at2 {s:cs8} {ℓ:Bool} {H:ℝ} (h0:0≤ ld ℓ s) (h1:ld ℓ s < H) {t:A8}
  (ht:cs9.live (ca6 s ℓ H) 0 t):0≤ ld ℓ (run s t)∧ ld ℓ (run s t) < H:=by
 by_cases hne:t=[]
 ·subst hne;exact ⟨h0,h1⟩
 ·have:=ht t A06 (A33 _)
  simp only [ca6,not_and_or,not_or,B09] at this
  rcases this with h | h
  ·exact absurd hne h
  ·exact ⟨h.1.le,h.2⟩
lemma ca4 {x H c c' N E:ℝ} (h0:0≤ x) (h1:x≤ H) (hN:0≤ N) (hc:N/4≤ c)
  (hc':N/4≤ c') (hE:c-c'≤2*E) (hE0:0≤ E) (hH:H*(2*E)≤ N^2/32) :
  ((x+c)*(2*H-(x+c))+(x-c')*(2*H-(x-c')))/2 ≤
   x*(2*H-x)-N^2/32:=by
 have e1:(H-x)*(c-c')≤ H*(2*E) :=
  (A00 hE (by linarith)).trans
   (A01 (by linarith) (by linarith))
 have e2:(N/4)^2≤ c^2:=by gcongr
 have e3:(N/4)^2≤ c'^2:=by gcongr
 nlinarith
lemma bz4 {s:cs8} {ℓ:Bool} {H N E:ℝ} {m:ℕ} (hm:1≤ m) (hN:0 < N)
  (hE0:0≤ E) (hH0:0 < H) (hH:H*(2*E)≤ N^2/32) (h0:0≤ ld ℓ s)
  (h1:ld ℓ s < H)
  (hc:∀ t:A8,t.length < m→0≤ ld ℓ (run s t)→ ld ℓ (run s t) < H→ ∀ b b',
   N/4≤ ct3 (run s t) b∧(ct3 (run s t) b:ℝ)≤ N ∧
    (ct3 (run s t) b:ℝ)-ct3 (run s t) b'≤2*E) :
  ex m (Set.indicator {h | ct2 s ℓ h ∨
    ∃ t,t <:+ h∧ ct2 s ℓ t∧ H≤ ld ℓ (run s t)} fun _=>1) ≤
   (2*H*ld ℓ s+N*(2*H+N))*(1/H^2+32/(N^2*m)):=by
 classical
 have hm0:(0:ℝ) < m:=by exact_mod_cast hm
 set T:=ca6 s ℓ H
 set f:A8→ ℝ:=fun t=>ld ℓ (run s t)*(2*H-ld ℓ (run s t)) with hf
 set A:ℝ:=N*(2*H+N) with hA
 have hA0:0≤ A:=by positivity
 have hdrift:=cs9.br1 T (n:=m) (h:=[]) (f:=f) (N^2/32) fun l hl hlive=>by
  rw [A31] at hlive ⊢
  obtain ⟨r0,r1⟩:=at2 h0 h1 hlive
  have hcl:=hc l hl r0 r1
  rw [hf]
  simp only
  rw [cp2 ℓ s l fun x=>x*(2*H-x)]
  exact ca4 r0 r1.le hN.le (hcl ℓ ℓ).1 (hcl (!ℓ) ℓ).1 (hcl ℓ (!ℓ)).2.2 hE0 hH
 have hrange:∀ h:A8,h.length=m→ -N≤ ld ℓ (run s (cs9.stp T 0 h)) ∧
   ld ℓ (run s (cs9.stp T 0 h))≤ H+N:=fun h hh=>by
  have hsuf:=cs9.I7 T 0 h
  rcases hs:cs9.stp T 0 h with _ | ⟨b,t⟩
  ·exact ⟨by simp only [run];linarith,by simp only [run];linarith⟩
  ·rw [hs] at hsuf
   have hlive:cs9.live T 0 t:=cs9.S7 (k:=h)
    (by rw [hs];exact A10 _ _) (by rw [hs];exact (B72 _ _).symm)
   obtain ⟨r0,r1⟩:=at2 h0 h1 hlive
   have hlen:=hsuf.length_le
   rw [A02] at hlen
   obtain ⟨c1,c2,-⟩:=hc t (by omega) r0 r1 b b
   rw [W2]
   rcases ay0 ℓ b with e | e <;> rw [e] <;> constructor <;> linarith
 have hfA:∀ h:A8,h.length=m→0≤ f (cs9.stp T 0 h)+A:=fun h hh=>by
  obtain ⟨r0,r1⟩:=hrange h hh
  simp only [hf,hA]
  nlinarith
 have hpt:∀ h:A8,h.length=m→ Set.indicator {h | ct2 s ℓ h ∨
   ∃ t,t <:+ h∧ ct2 s ℓ t∧ H≤ ld ℓ (run s t)} (fun _=>(1:ℝ)) h ≤
   1/H^2*(f (cs9.stp T 0 h)+A)+1/m*(cs9.tau T 0 h:ℝ):=fun h hh=>by
  have p1:0≤1/H^2*(f (cs9.stp T 0 h)+A):=A13 (by positivity) (hfA h hh)
  have p2:0≤1/(m:ℝ)*(cs9.tau T 0 h:ℝ):=by positivity
  by_cases hmem:h∈ {h | ct2 s ℓ h∨ ∃ t,t <:+ h∧ ct2 s ℓ t∧ H≤ ld ℓ (run s t)}
  swap
  ·rw [A23 hmem];linarith
  rw [A15 hmem]
  rcases cs9.aa1 T 0 h with ⟨-,h2⟩ | ⟨h2,h3,-⟩
  ·have:(cs9.tau T 0 h:ℝ)=m:=by simp [cs9.tau,h2,hh]
   rw [this,C05 hm0.ne'];linarith
  ·obtain ⟨hne,h3 | h3⟩:=h3
   ·exfalso
    have dead:∀ t,cs9.stp T 0 h <:+ t→ ¬ ct2 s ℓ t:=fun t ht ha =>
     absurd (ha _ ht hne) (A67.2 h3)
    rcases hmem with ha | ⟨t,ht,ha,hH'⟩
    ·exact dead h (cs9.I7 _ _ _) ha
    ·rcases A46 ht (cs9.I7 T 0 h) with h4 | h4
     ·by_cases e:t=cs9.stp T 0 h
      ·exact dead t (e ▸ A06) ha
      ·exact absurd (at2 h0 h1 (cs9.S7 h4 e)).2 (A67.2 hH')
     ·exact dead t h4 ha
   ·have r1:=(hrange h hh).2
    have:H^2≤ f (cs9.stp T 0 h)+A:=by
     simp only [hf,hA]
     nlinarith [A13 hH0.le hN.le]
    have:1/H^2*H^2≤1/H^2*(f (cs9.stp T 0 h)+A):=by gcongr
    rw [C05 (by positivity)] at this
    linarith
 have hE1:=cs9.C5 (n:=m) (h:=[]) (f:=Set.indicator {h | ct2 s ℓ h ∨
   ∃ t,t <:+ h∧ ct2 s ℓ t∧ H≤ ld ℓ (run s t)} fun _=>(1:ℝ))
   (g:=fun h=>1/H^2*(f (cs9.stp T 0 h)+A)+1/m*(cs9.tau T 0 h:ℝ))
   fun l hl=>by rw [A31];exact hpt l hl
 have hE2:=cs9.D8 (n:=m) (h:=[]) (f:=fun h=>f (cs9.stp T 0 h)+A)
   fun l hl=>by rw [A31];exact hfA l hl
 have hE3:=cs9.D8 (n:=m) (h:=[]) (f:=fun h=>(cs9.tau T 0 h:ℝ))
   fun l _=>A04 _
 rw [cs9.C9,cs9.B7,cs9.B7] at hE1
 rw [cs9.C9,OMA.B8.C8] at hE1 hE2
 simp only [A53] at hdrift
 set X:=A9 m [] fun h=>f (cs9.stp T 0 h)
 set Z:=A9 m [] fun h=>(cs9.tau T 0 h:ℝ)
 have hf0:f []≤2*H*ld ℓ s:=by
  simp only [hf,run];nlinarith [A35 (ld ℓ s)]
 have hN2:0 < N^2:=by positivity
 have k1:X+A≤2*H*ld ℓ s+A:=by
  have:0≤ N^2/32*Z:=by positivity
  linarith
 have k2:Z≤(2*H*ld ℓ s+A)*(32/N^2):=by
  rw [mul_div_assoc',A18 hN2];linarith
 calc _≤ _:=hE1
  _≤1/H^2*(2*H*ld ℓ s+A)+1/m*((2*H*ld ℓ s+A)*(32/N^2)):=by
    gcongr
  _=_:=by field_simp
lemma by9 (hm:X4) (κ:ℝ) (hκ:0 < κ):∃ C γ:ℝ,0 < C∧0 < γ∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (M:ℝ),N≤ n→ Early κ n s→1≤ M →
   0≤ ld ℓ s→ ld ℓ s≤ M*n→ ∀ m:ℕ,1≤ m→(m:ℝ)≤(n:ℝ)^(2/3:ℝ) →
    ex m (Set.indicator {h | ct2 s ℓ h ∨
     ∃ t,t <:+ h∧ ct2 s ℓ t∧ γ*n*√m≤ ld ℓ (run s t)} fun _=>1)≤ C*M/√m:=by
 obtain ⟨k₁,η,C₀,hk,-,-,N₁,H⟩:=hm (κ+1) (by linarith)
 obtain ⟨D,hD,hD1⟩:∃ D:ℝ,C₀≤ D∧1≤ D:=⟨max C₀ 1,A07 _ _,A03 _ _⟩
 set γ:ℝ:=min k₁ (1/(64*D)) with hγ
 have hγ0:0 < γ:=lt_min hk (by positivity)
 have hγk:γ≤ k₁:=A80 _ _
 have hγD:γ*(64*D)≤1:=(A18 (by positivity)).1 (A69 _ _)
 obtain ⟨N₂,hN₂⟩:=aq4 (max (1/k₁) (max (4*D) (κ+2)))
 refine ⟨(4*γ+1)*(1/γ^2+32),γ,by positivity,hγ0,max N₁ N₂,
  fun n s ℓ M hn hs hM h0 h1 m hm1 hm2=>?_⟩
 obtain ⟨b,hb,p⟩:=hN₂ n ((A03 _ _).trans hn)
 obtain ⟨hs,ht⟩:=hs
 have hb1:=p.one
 have b1:1≤ b*k₁:=(A17 hk).1 ((A07 _ _).trans hb)
 have b2:4*D≤ b:=((A07 _ _).trans (A03 _ _)).trans hb
 have b3:κ+2≤ b:=((A03 _ _).trans (A03 _ _)).trans hb
 have hm0:(1:ℝ)≤ m:=by exact_mod_cast hm1
 have hr1:1≤ √(m:ℝ):=Real.one_le_sqrt.2 hm0
 have hr0:0 < √(m:ℝ):=by linarith
 have hrr:√(m:ℝ)*√m=m:=Real.mul_self_sqrt (by linarith)
 have hn0:(0:ℝ) < n:=by rw [p.n1];positivity
 rw [p.p23] at ht hm2
 have hr2:√(m:ℝ)≤ b^2:=B78.2 ⟨by positivity,hm2.trans (by ring_nf;rfl)⟩
 set r:=√(m:ℝ)
 have hH0:0 < γ*n*r:=by positivity
 rcases C15 (γ*n*r) (ld ℓ s) with hbig | hsmall
 ·
  refine (cs9.aj9 m [] _).trans ((A18 hr0).2 ?_)
  have h3:γ*r≤ M:=by
   have:n*(γ*r)≤ n*M:=by linarith
   exact B82 this hn0
  have h4:r≤1/γ*M:=by
   rw [B48,C00,A18 hγ0];linarith
  have h5:1/γ≤(4*γ+1)*(1/γ^2+32):=by
   have e:(4*γ+1)*(1/γ^2+32)=4*(1/γ)+1/γ^2+128*γ+32:=by
    field_simp;ring
   have:0<1/γ:=by positivity
   have:0<1/γ^2:=by positivity
   rw [e];linarith
  have:1/γ*M≤(4*γ+1)*(1/γ^2+32)*M:=by gcongr
  linarith
 have hb4:1≤ b^4:=A27 hb1
 have hHk:γ*n*r≤ k₁*b^8:=by
  rw [p.n1]
  calc γ*b^6*r≤ k₁*b^6*b^2:=by gcongr
   _=_:=by ring
 have hnk:(n:ℝ)≤ k₁*b^8:=by
  rw [p.n1]
  calc b^6=b^6*1:=by ring
   _≤ b^6*(b*k₁):=by gcongr
   _≤ b^6*(b^2*k₁):=by gcongr;exact B28 hb1 (by norm_num)
   _=_:=by ring
 have hcard:(m:ℝ)+1≤ s.cs7.card:=by
  have:(κ+2)*b^4≤ n:=by
   rw [p.n1]
   calc (κ+2)*b^4≤ b^2*b^4:=by gcongr;nlinarith
    _=b^6:=by ring
  unfold ct4 at ht;linarith
 have hcard':m+1≤ s.cs7.card:=by exact_mod_cast hcard
 have hearly:∀ t:A8,t.length≤ m→ Early (κ+1) n (run s t):=fun t htm=>by
  refine ⟨(ct0.E9 s t).trans hs,?_⟩
  rw [aa3 (by omega),p.p23]
  have:(t.length:ℝ)≤ m:=by exact_mod_cast htm
  linarith
 have hcoin:∀ t:A8,t.length < m→0≤ ld ℓ (run s t)→ ld ℓ (run s t) < γ*n*r →
   ∀ f,|(ct3 (run s t) f:ℝ)-mid n| ≤ D*b^4∧(ct3 (run s t) f:ℝ)≤ n :=
  fun t htm r0 r1 f=>by
  have hcn:(ct3 (run s t) f:ℝ)≤ n:=by
   have:=ct0.aa0 (s:=s) (h:=t) (by omega) f
   exact_mod_cast (A38.1 (hs (ct0.E9 s t this))).2
  refine ⟨?_,hcn⟩
  have hN₁:=(A07 _ _).trans hn
  have hlead : |((run (run s t) [f]).lead:ℝ)| ≤ 2*k₁*(n:ℝ)^(4/3:ℝ):=by
   have hc0:(0:ℝ)≤ ct3 (run s t) f:=A04 _
   have e:run (run s t) [f]=run s (f :: t):=rfl
   rw [← cg1 ℓ,e,W2,p.p43,A44]
   rcases ay0 ℓ f with e | e <;> rw [e] <;> constructor <;> linarith
  have hq:=(H n (run (run s t) [f]) hN₁ (hearly (f :: t) htm)).1 hlead
  have:=((H n (run s t) hN₁ (hearly t htm.le)).2 f).1 hq
  rw [p.p23] at this
  exact this.trans (by gcongr)
 have hDn:D*b^4≤ n/4:=by
  rw [p.n1]
  have:4*D*b^4≤ b^2*b^4:=by gcongr;nlinarith
  nlinarith
 have hmid:=A44.1 (bp1 n)
 have hmid2:(n:ℝ)/2≤ mid n:=by
  have:n+2≤2*mid n:=by unfold mid;omega
  have:(n:ℝ)+2≤2*mid n:=by exact_mod_cast this
  linarith
 have hmain:=bz4 (s:=s) (ℓ:=ℓ) (H:=γ*n*r) (N:=n) (E:=D*b^4) (m:=m)
  hm1 hn0 (by positivity) hH0 (by
   rw [p.n1]
   calc γ*b^6*r*(2*(D*b^4))≤ γ*b^6*b^2*(2*(D*b^4)):=by gcongr
    _=γ*(64*D)*(b^12/32):=by ring
    _≤1*(b^12/32):=by gcongr
    _=_:=by ring) h0 hsmall
  fun t htm r0 r1 f f'=>by
   obtain ⟨c1,c2⟩:=hcoin t htm r0 r1 f
   obtain ⟨c3,-⟩:=hcoin t htm r0 r1 f'
   rw [A44] at c1 c3
   exact ⟨by linarith,c2,by linarith⟩
 refine hmain.trans ?_
 have hA:2*(γ*n*r)*ld ℓ s+n*(2*(γ*n*r)+n) ≤
   (4*γ+1)*(M*r)*(n:ℝ)^2:=by
  have a1:2*(γ*n*r)*ld ℓ s≤2*(γ*n*r)*(M*n):=by gcongr
  have a2:1≤ M*r:=one_le_mul_of_one_le_of_one_le hM hr1
  have a3:r≤ M*r:=B05 hr0.le hM
  have a4:2*γ*(n:ℝ)^2*r≤2*γ*(n:ℝ)^2*(M*r):=by gcongr
  have a5:(n:ℝ)^2*1≤(n:ℝ)^2*(M*r):=by gcongr
  nlinarith
 calc _≤(4*γ+1)*(M*r)*(n:ℝ)^2 *
    (1/(γ*n*r)^2+32/((n:ℝ)^2*m)):=by gcongr
  _=_:=by rw [← hrr];field_simp
lemma bv6 {s:cs8} {m:ℕ} (hm:m≤ s.cs7.card) (h0:0≤ ld true s) :
  ed true s≤ ex m (Set.indicator {h | ct2 s true h} fun _=>1):=by
 have e1:∀ s:cs8,ld true s=s.lead:=fun s=>by simp [ld,sg]
 have e2:ed true s=q1 s:=by simp [ed,sg]
 rw [e2]
 rw [e1] at h0
 have h0':0≤ s.lead:=by exact_mod_cast h0
 rcases h0'.eq_or_lt with h | h
 ·rw [ct0.al8 h.symm]
  exact cs9.ak4 m [] _
 refine (ce0 s h).2.trans ?_
 obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hm
 rw [hk]
 unfold ex
 rw [← cs9.O1 m k [] (Set.indicator {h | ct2 s true h} fun _=>1)]
 refine cs9.C5 fun l _=>?_
 rw [A31]
 by_cases hl:l∈ {h | ∀ h',h' <:+ h→0 < (run s h').lead}
 ·have:l.drop k∈ {h | ct2 s true h}:=fun t ht _=>by
   rw [e1];exact_mod_cast hl t (ht.trans (A89 k l))
  rw [A15 hl,A15 this]
 ·rw [A23 hl]
  exact cs9.F3 _ _
lemma bm3 (ℓ:Bool) (s:cs8):ld ℓ (ct0.cu0 s)=ld (!ℓ) s:=by
 unfold ld;rw [ct0.bb4,ct0.V6];push_cast;ring
lemma cc2 (ℓ:Bool) (s:cs8):ed ℓ (ct0.cu0 s)=ed (!ℓ) s:=by
 unfold ed;rw [ct0.bl6,ct0.V6];ring
end ae2
open ae2 in
lemma bj2 (hm:X4):ah9:=fun κ hκ=>by
 obtain ⟨C,γ,hC,hγ,N₁,H⟩:=by9 hm κ hκ
 obtain ⟨N₂,hN₂⟩:=aq4 (κ+2)
 refine ⟨2*C,γ,hγ,max N₁ N₂,fun n s ℓ M hn hs hM h0 h1=>⟨fun m hm1 hm2=>?_,?_⟩⟩
 ·refine (H n s ℓ M ((A07 _ _).trans hn) hs hM h0 h1 m hm1 hm2).trans ?_
  gcongr
  linarith
 ·
  have key:∀ s:cs8,Early κ n s→0≤ ld true s→ ld true s≤ M*n →
    ed true s≤2*C*M*(n:ℝ)^(-(1/3):ℝ):=fun s hs h0 h1=>by
   obtain ⟨b,hb,p⟩:=hN₂ n ((A03 _ _).trans hn)
   have hb1:=p.one
   have ht:=hs.2
   rw [p.p23] at ht
   have hb4:1≤ b^4:=A27 hb1
   have hb2:2≤ b:=by linarith
   have hb42:2≤ b^4:=hb2.trans (B28 hb1 (by norm_num))
   set m:ℕ:=⌊b^4⌋₊ with hmdef
   have hm1:1≤ m:=B92 (by exact_mod_cast hb4)
   have hm2:(m:ℝ)≤ b^4:=B21 (by positivity)
   have hm3:b^4 < m+1:=A77 _
   have hr:b^2/2≤ √(m:ℝ):=A62 (by nlinarith)
   have hcard:m≤ s.cs7.card:=by
    have:(κ+1)*b^4≤ n:=by
     rw [p.n1]
     calc (κ+1)*b^4≤ b^2*b^4:=by gcongr;nlinarith
      _=b^6:=by ring
    have:(m:ℝ)≤ s.cs7.card:=by unfold ct4 at ht;linarith
    exact_mod_cast this
   refine (bv6 hcard h0).trans ?_
   refine A19 (cs9.ad3 (n:=m) (h:=[]) fun l _ hl=>Or.inl hl)
    ((H n s true M ((A07 _ _).trans hn) hs hM h0 h1 m hm1
     (by rw [p.p23];exact hm2)).trans ?_)
   rw [p.m13]
   calc C*M/√(m:ℝ)≤ C*M/(b^2/2):=by gcongr
    _=_:=by field_simp
  cases ℓ
  ·have:=key (ct0.cu0 s) hs (by rw [bm3];exact h0) (by rw [bm3];exact h1)
   rwa [cc2] at this
  ·exact key s hs h0 h1
open ae2 in
lemma by3 (hs:ah9):S_p:=by
 obtain ⟨C,_,_,N,H⟩:=hs 1 B50
 refine ⟨C,max N 3,fun n hn=>?_⟩
 have hn3:3≤ n:=(A03 _ _).trans hn
 have hmem:mid n∈ Finset.Icc 1 n:=by
  rw [A38];unfold mid;omega
 have hmn:(mid n:ℝ)≤ n:=by exact_mod_cast (A38.1 hmem).2
 have hld:ld true (ct5 n)=mid n:=by simp [ld,sg,ct5,cs8.lead]
 have hE:Early 1 n (ct5 n):=by
  refine ⟨B54 _ _,?_⟩
  have:ct4 n (ct5 n)=1:=by
   unfold ct4 ct5
   simp only
   rw [A24 hmem,A86,A88,
    A43 (by omega)]
   push_cast;ring
  rw [this,A82]
  exact A49 (by exact_mod_cast (by omega:1≤ n)) (by norm_num)
 have:=(H n (ct5 n) true 1 ((A07 _ _).trans hn) hE A12
  (by rw [hld];positivity) (by rw [hld,A82];exact hmn)).2
 simpa [ed,sg] using this
lemma short:ah9:=bj2 middle
lemma p_bound:S_p:=by3 short
end TwoBasket
end
