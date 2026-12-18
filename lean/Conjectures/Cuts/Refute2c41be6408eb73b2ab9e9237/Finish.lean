import Mathlib
import Conjectures.Cuts.Refute2c41be6408eb73b2ab9e9237.Phase

/- Apache-2.0. Adapted from @cole-dav (with Claude, Anthropic), proofs/oeis-a391791.lean
   https://github.com/lefttosolve2/open-math-agents/pull/303798
   Revision feee5fdc907397d1ea23ba0af4b26662b798923f. Original disproof by @cole-dav.
   Changes by Lucifer-St with Codex for Goldbach: separate modules, local game definition,
   formatting and version adjustments, and a List to Finset equivalence proof at the entry.
   Problem by Ruediger Jehn, OEIS A391791. Platform statement adapted from
   The Formal Conjectures Authors, FormalConjectures/OEIS/391791.lean (Apache-2.0).
-/

/- Part: bd7 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Classical
open Floor
namespace bd7
open B9
def X (n:ℕ):ℝ:=(n:ℝ)^(1/60:ℝ)
lemma X_pow (n k:ℕ):X n^k=(n:ℝ)^((k:ℝ)/60):=by
 rw [X,← A16,← A25 (A04 n)];congr 1;ring
lemma br5 (n:ℕ):0≤ X n:=C23 (A04 n) _
lemma Xn (n:ℕ):(n:ℝ)=X n^60:=by rw [X_pow];norm_num
lemma X23 (n:ℕ):(n:ℝ)^(2/3:ℝ)=X n^40:=by rw [X_pow];norm_num
lemma X13 (n:ℕ):(n:ℝ)^(1/3:ℝ)=X n^20:=by rw [X_pow];norm_num
lemma X43 (n:ℕ):(n:ℝ)^(4/3:ℝ)=X n^80:=by rw [X_pow];norm_num
lemma X56 (n:ℕ):(n:ℝ)^(5/6:ℝ)=X n^50:=by rw [X_pow];norm_num
lemma Xs (n:ℕ):√(n:ℝ)=X n^30:=by rw [X_pow,A63];norm_num
lemma bk6 (n:ℕ):(n:ℝ)^(-(1/3):ℝ)=(X n^20)⁻¹:=by
 rw [A51 (A04 n),X13]
lemma cs3 (n:ℕ):(n:ℝ)^(-(2/3):ℝ)=(X n^40)⁻¹:=by
 rw [A51 (A04 n),X23]
lemma cs0 (n:ℕ):(n:ℝ)^(-(1/6):ℝ)=(X n^10)⁻¹:=by
 rw [A51 (A04 n),X_pow];norm_num
lemma cr6 (n:ℕ):(n:ℝ)^(-(5/12):ℝ)=(X n^25)⁻¹:=by
 rw [A51 (A04 n),X_pow];norm_num
lemma Xhh (n:ℕ):hh n=(X n^15)⁻¹:=by
 rw [hh,A51 (A04 n),X_pow];norm_num
lemma evX (B:ℝ):∃ N:ℕ,∀ n≥ N,B≤ X n:=by
 have h:Filter.Tendsto (fun n:ℕ=>(n:ℝ)^(1/60:ℝ)) Filter.atTop Filter.atTop :=
  (B02 (by norm_num)).comp A55
 exact A92.1 (h.eventually_ge_atTop B)
lemma U7 {c x:ℝ} {i j:ℕ} (hc:c≤ x) (h1:1≤ x) (hij:i+1≤ j) :
  c*x^i≤ x^j:=by
 calc c*x^i≤ x*x^i:=by gcongr
  _=x^(i+1):=by ring
  _≤ x^j:=A40 h1 hij
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma at7 (κ:ℝ) (hκ:0 < κ) (c:ℝ) (hc:0≤ c):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n j:ℕ) (s:cs8) (ℓ:Bool),N≤ n→1≤ j→ j≤20→ Early κ n s→0≤ ld ℓ s →
   ed ℓ s≤ c/X n^j→ ld ℓ s*X n^j≤ C*X n^80:=by
 obtain ⟨C₀,γ,hγ,N₀,h₀⟩:=bj9 middle short κ hκ
 obtain ⟨N₁,h₁⟩:=evX (max 1 ((c + |C₀|)/γ+1))
 refine ⟨(c + |C₀|)/γ+1,by positivity,max N₀ N₁,fun n j s ℓ hn hj hj' he h0 hq=>?_⟩
 have hx:=h₁ n ((A03 _ _).trans hn)
 have hx1:1≤ X n:=(A07 _ _).trans hx
 have hx2:(c + |C₀|)/γ+1≤ X n:=(A03 _ _).trans hx
 have key:=h₀ n s ℓ ((A07 _ _).trans hn) he h0
 rw [X43,bk6] at key
 set x:=X n
 have hxj:0 < x^j:=by positivity
 have h1:C₀*(x^20)⁻¹ ≤ |C₀| / x^j:=by
  rw [A83]
  refine A76 (A30 _) ?_ (by positivity) (A29 _)
  exact inv_anti₀ hxj (A40 hx1 hj')
 have h2:γ*min 1 (ld ℓ s/x^80)≤(c + |C₀|)/x^j:=by rw [C13];linarith
 have h3:(c + |C₀|)/x^j < γ:=by
  rw [B77 hxj]
  have:x≤ x^j:=B28 hx1 (by omega)
  have h4:(c + |C₀|)/γ < x^j:=by linarith
  rw [B77 hγ] at h4;linarith
 have h4:min 1 (ld ℓ s/x^80)=ld ℓ s/x^80:=by
  rcases min_cases 1 (ld ℓ s/x^80) with ⟨h,_⟩ | ⟨h,_⟩
  ·rw [h] at h2;linarith
  ·exact h
 rw [h4,A18 hxj] at h2
 have h5:γ*(ld ℓ s*x^j)≤(c + |C₀|)*x^80:=by
  have:γ*(ld ℓ s/x^80)*x^j*x^80=γ*(ld ℓ s*x^j):=by field_simp
  rw [← this];gcongr
 have h6:ld ℓ s*x^j≤(c + |C₀|)/γ*x^80:=by
  rw [A50,A18 hγ];linarith
 have:0≤ x^80:=by positivity
 nlinarith
lemma near (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (b:Bool),
  N≤ n→ Early κ n s →
  (|((run s [b]).lead:ℝ)| ≤ n → |(ct3 s b:ℝ)-mid n| ≤ C*X n^40) ∧
  (ct1 s [b]≤0→ mid n < ct3 s b → |(ct3 s b:ℝ)-mid n| ≤ C*X n^40) ∧
  (0≤ ct1 s [b]→ ct3 s b < mid n → |(ct3 s b:ℝ)-mid n| ≤ C*X n^40):=by
 obtain ⟨k₁,η,C,hk,-,-,N₀,h₀⟩:=middle (κ+1) (by linarith)
 obtain ⟨N₁,h₁⟩:=evX (max 1 (1/(2*k₁)))
 obtain ⟨N₂,hN₂,h₂⟩:=room 1 κ
 refine ⟨max C 1,by positivity,max N₀ (max N₁ N₂),fun n s b hn he=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2⟩:=hn
 have hx:=h₁ n hn1
 have hx1:1≤ X n:=(A07 _ _).trans hx
 have hx2:1/(2*k₁)≤ X n:=(A03 _ _).trans hx
 have hcard:=(h₂ n s hn2 he).2.2
 have he1:Early (κ+1) n s:=⟨he.1,he.2.trans (by gcongr;linarith)⟩
 have hb1:([b]:A8).length≤ s.cs7.card:=by rw [B45];omega
 have he2:Early (κ+1) n (run s [b]):=ap5 he hb1 (by
  rw [X23];simpa using A27 hx1)
 have hC:C*(n:ℝ)^(2/3:ℝ)≤ max C 1*X n^40:=by
  rw [X23];gcongr;exact A07 _ _
 obtain ⟨a1,a2,a3⟩:=(h₀ n s hn0 he1).2 b
 refine ⟨fun h=>(a1 ((h₀ n _ hn0 he2).1 (h.trans ?_))).trans hC,fun h h'=>(a2 h h').trans hC,
  fun h h'=>(a3 h h').trans hC⟩
 rw [X43,Xn n]
 have h3:=U7 (i:=60) (j:=80) hx2 hx1 (by norm_num)
 rw [A50,A17 (by positivity)] at h3
 linarith
def wf (n:ℕ) (s:cs8) (ℓ:Bool) (b:Bool) (t:A8):Prop :=
 (b=ℓ∧ used s (b :: t) < mid n)∨(b=!ℓ∧ mid n < used s (b :: t))
def cw (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>cw n s ℓ t+if wf n s ℓ b t then 1 else 0
lemma co4 (n:ℕ) (s:cs8) (ℓ b:Bool) (t:A8) :
  cw n s ℓ (b :: t)=cw n s ℓ t+if wf n s ℓ b t then 1 else 0:=rfl
lemma ax1 (n:ℕ) (s:cs8) (ℓ b:Bool) (t:A8):I8 n s ℓ (b :: t) =
  I8 n s ℓ t+if b=ℓ∧ used s (b :: t) < mid n then 1 else 0:=rfl
lemma ao4 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,cw n s ℓ z≤ z.length
 | []=>by simp [cw]
 | b :: t=>by
   have:=ao4 n s ℓ t
   unfold cw;push_cast [A02];split_ifs <;> linarith
lemma bc4 {n:ℕ} {s:cs8} {ℓ:Bool} {E:ℝ}:∀ {z:A8},
  (∀ b t,b :: t <:+ z→ wf n s ℓ b t → |(used s (b :: t):ℝ)-mid n| ≤ E) →
  wrong n s ℓ z≤ E*cw n s ℓ z
 | [],_=>by simp [wrong,cw]
 | b :: t,H=>by
   have ih:=bc4 (z:=t) fun b' t' h=>H b' t' (h.trans (A10 _ _))
   have h1:=H b t A06
   unfold wrong cw
   by_cases h:wf n s ℓ b t
   ·rw [A09 h,A09 (show _∨ _ from h)];linarith [h1 h]
   ·rw [A08 h,A08 (show ¬ (_∨ _) from h)];linarith
structure O8 (κ:ℝ) (n:ℕ) (s:cs8) (ℓ:Bool):Prop where
 he:Early κ n s
 hs:Std n s
 h0:0≤ ld ℓ s
 h1:ld ℓ s≤ n
lemma ba7 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8),N≤ n→ O8 κ n s ℓ →
   Vis (hz K n) n s ℓ θ z→ wrong n s ℓ z≤ C*X n^40*cw n s ℓ z:=by
 obtain ⟨C,hC,N₀,h₀⟩:=near (κ+(K+1)) (by positivity)
 obtain ⟨N₁,hN1,h₁⟩:=room K κ
 refine ⟨C,hC,max N₀ N₁,fun n s ℓ θ z hn hg hv=>bc4 fun b t ht hw=>?_⟩
 have hn0:N₀≤ n:=(A07 _ _).trans hn
 have hn1:N₁≤ n:=(A03 _ _).trans hn
 have hcard:=(h₁ n s hn1 hg.he).2.2
 have hl1:t.length+1≤ hz K n:=by simpa using ht.length_le.trans hv.len
 have hbl:(b :: t).length≤ s.cs7.card:=by rw [A02];omega
 have he:=T9 (K:=K) (hN1.trans hn1) hg.he (h:=t) (by omega) (by omega)
 obtain ⟨a1,a2,a3⟩:=h₀ n (run s t) b hn0 he
 have hat:ct2 s ℓ t:=(hv.before t ((A10 b t).trans ht) fun e=>by
  have:=ht.length_le;rw [← e,A02] at this;omega).2
 rcases hw with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
 ·exact a3 (hv.R8 hg.hs hg.h0 (by omega) ht) hu
 ·by_cases ha:ct2 s ℓ ((!ℓ) :: t)
  ·exact a2 (show ct1 s ((!ℓ) :: t)≤0 from
    B9.ag6 (E0 hg.h0 ha)) hu
  ·refine a1 ?_
   have h2:ld ℓ (run s ((!ℓ) :: t))≤0:=A67.1 fun hc=>ha (M8.2 ⟨hat,hc⟩)
   have h3:=E0 hg.h0 hat
   have h4:=W2 ℓ (!ℓ) s t
   have h5:(used s ((!ℓ) :: t):ℝ)≤ n:=by
    exact_mod_cast (aa9 hg.hs (h:=(!ℓ) :: t) (by simp) hbl).2.1
   rw [A08 (by cases ℓ <;> simp)] at h4
   change |((run s ((!ℓ) :: t)).lead:ℝ)| ≤ n
   rw [← ct0.P9 ℓ]
   change |ld ℓ (run s ((!ℓ) :: t))| ≤ n
   rw [B12 h2];linarith
lemma bf1 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (t:A8),N≤ n→ O8 κ n s ℓ →
   t.length+1≤ hz K n→ ct2 s ℓ t→ ct1 s (ℓ :: t)≤ hh n →
   ld ℓ (run s t)≤ X n^66:=by
 obtain ⟨C,hC,N₀,h₀⟩:=at7 (κ+(K+1)) (by positivity) 1 A71
 obtain ⟨N₁,hN1,h₁⟩:=room K κ
 obtain ⟨N₂,h₂⟩:=evX (max 1 C)
 refine ⟨max N₀ (max N₁ N₂),fun n s ℓ t hn hg hl ha ho=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2⟩:=hn
 have hcard:=(h₁ n s hn1 hg.he).2.2
 have hx:=h₂ n hn2
 have hx1:1≤ X n:=(A07 _ _).trans hx
 have hx2:C≤ X n:=(A03 _ _).trans hx
 have he:=T9 (K:=K) (hN1.trans hn1) hg.he (h:=ℓ :: t)
  (by rw [A02];omega) (by rw [A02];omega)
 have ha':=an7 hg.hs hg.h0 (by omega) ha
 have h3:=an8 hg.hs ℓ (t:=t) (by omega)
 have h4:=h₀ n 15 (run s (ℓ :: t)) ℓ hn0 (by norm_num) (by norm_num) he
  (E0 hg.h0 ha') (by rw [B48,← Xhh];exact ho)
 have h5:=U7 (i:=80) (j:=81) hx2 hx1 (by norm_num)
 have h6:ld ℓ (run s (ℓ :: t))≤ X n^66:=by
  refine B42 ?_ (by positivity:0 < X n^15)
  calc _≤ X n^81:=h4.trans h5
   _=_:=by ring
 linarith
lemma bs4 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (t:A8),N≤ n→ O8 κ n s ℓ→ θ≤ hh n →
   t.length≤ hz K n→(∀ u,u <:+ t→ ¬ hit n s θ u∧ ct2 s ℓ u) →
   I8 n s ℓ t≤ B6 s ℓ (X n^66) t:=by
 obtain ⟨N,h⟩:=bf1 K κ hκ
 refine ⟨N,fun n s ℓ θ t hn hg hθ=>?_⟩
 induction t with
 | nil=>intro _ _;simp [I8,B6]
 | cons b t ih =>
  intro hl hu
  have hl':t.length+1≤ hz K n:=by simpa using hl
  have i1:=ih (by omega) fun u h=>hu u (h.trans (A10 _ _))
  unfold I8 B6
  refine A37 i1 ?_
  have ha:=(hu t (A10 _ _)).2
  split_ifs with h1 h2 h2
  ·exact A12
  ·obtain ⟨rfl,h3⟩:=h1
   refine absurd ⟨ha,h n s b t hn hg hl' ha (le_of_lt ?_)⟩ h2
   refine B18 ?_ hθ
   exact B09.1 fun hc=>(hu _ A06).1 ⟨by simp,h3,hc⟩
  ·exact A71
  ·exact A12
lemma cl2 (n:ℕ) (s:cs8):-bl n s≤ um n s:=A07 _ _
lemma aq1 (n:ℕ) (s:cs8):0≤ um n s:=A03 _ _
lemma bv4 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (t:A8),N≤ n→ O8 κ n s ℓ→ um n s≤ X n^20 →
   t.length+1≤ hz K n→ ct2 s ℓ ((!ℓ) :: t)→ mid n < used s ((!ℓ) :: t) →
   |wv ℓ t| ≤ X n^24→ I8 n s ℓ t≤ X n^15→ ld ℓ (run s t)≤ X n^75:=by
 obtain ⟨C₀,N₀,h₀⟩:=bs0
 obtain ⟨N₁,hN1,h₁⟩:=room K κ
 obtain ⟨C,hC,N₂,h₂⟩:=at7 (κ+(K+1)) (by positivity) (5 * |C₀|) (by positivity)
 obtain ⟨N₃,h₃⟩:=evX (max 1 (max (C+1) (κ+(K+1))))
 refine ⟨max N₀ (max N₁ (max N₂ N₃)),fun n s ℓ t hn hg hum hl ha hu hw hz'=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3⟩:=hn
 have hx:=h₃ n hn3
 simp only [A45] at hx
 obtain ⟨hx1,hx2,hx3⟩:=hx
 obtain ⟨r1,-,r3⟩:=h₁ n s hn1 hg.he
 have hbl:((!ℓ) :: t).length≤ s.cs7.card:=by rw [A02];omega
 have he:=T9 (K:=K) (hN1.trans hn1) hg.he (h:=(!ℓ) :: t) hbl
  (by rw [A02];omega)
 have hstd:=as2 hg.hs ((!ℓ) :: t)
 have hcard:(run s t).cs7.card=s.cs7.card-t.length:=ct0.E4 s t
 have h1l:([!ℓ]:A8).length≤(run s t).cs7.card:=by
  rw [B45,hcard];rw [A02] at hbl;omega
 have hq1:qn n (run s ((!ℓ) :: t))+1≤(run s ((!ℓ) :: t)).cs7.card :=
  ax3 hbl (by rw [A02];omega)
 have hquo:ct6 (run s t) (qn n (run s t)) [!ℓ]=qn n (run s ((!ℓ) :: t)) :=
  ak1 n (run s t) [!ℓ] h1l
 have hacc:=bv9 (run s t) (qn n (run s t)) (!ℓ)
  ((an3 n (run s t) (by simp) h1l).2 hu) (Finset.card_filter_le _ _)
  (by rw [hquo];exact hq1)
 rw [hquo] at hacc
 have hfl:=h₀ n (run s ((!ℓ) :: t)) (qn n (run s ((!ℓ) :: t))) hn0 hstd.1 (he.2.trans (by
  rw [X23,X56];exact U7 hx3 hx1 (by norm_num))) hq1
 have hum':max ((qn n (run s ((!ℓ) :: t)):ℝ)-((run s ((!ℓ) :: t)).cs7.card:ℝ)/2) 0 ≤
   4*X n^24:=by
  have hb:=bh4 hg.hs ℓ ((!ℓ) :: t) hbl
  have e1:I8 n s ℓ ((!ℓ) :: t)=I8 n s ℓ t:=by
   rw [ax1,A08 (by cases ℓ <;> simp),A70]
  have e2:wv ℓ ((!ℓ) :: t)=wv ℓ t-1:=by
   rw [ah7,A08 (by cases ℓ <;> simp)];ring
  have e3:=Y7 n s ℓ ((!ℓ) :: t)
  have e4:=cl2 n s
  have e5:=(A44.1 hw).1
  have e6:X n^20≤ X n^24:=A40 hx1 (by norm_num)
  have e7:X n^15≤ X n^24:=A40 hx1 (by norm_num)
  have e8:1≤ X n^24:=A27 hx1
  rw [e1,e2] at hb
  refine B38 ?_ (by positivity)
  have:bl n (run s ((!ℓ) :: t)) =
   ((run s ((!ℓ) :: t)).cs7.card:ℝ)/2-qn n (run s ((!ℓ) :: t)):=rfl
  linarith
 have hoff:ct1 s ((!ℓ) :: t)=-ed ℓ (run s ((!ℓ) :: t)):=ae7 ℓ s t
 have hacc':token (run s ((!ℓ) :: t)) (qn n (run s ((!ℓ) :: t)))≤ ct1 s ((!ℓ) :: t):=hacc
 have hed:ed ℓ (run s ((!ℓ) :: t))≤5 * |C₀| / X n^6:=by
  rw [bk6,cs0] at hfl
  set D:=max ((qn n (run s ((!ℓ) :: t)):ℝ)-((run s ((!ℓ) :: t)).cs7.card:ℝ)/2) 0
  have hD:0≤ D:=A03 _ _
  have b1:1+D*(X n^20)⁻¹≤5*X n^4:=by
   have:D*(X n^20)⁻¹≤4*X n^24*(X n^20)⁻¹:=by gcongr
   have e:4*X n^24*(X n^20)⁻¹=4*X n^4:=by field_simp
   have:1≤ X n^4:=A27 hx1
   linarith
  have b2:C₀*(1+D*(X n^20)⁻¹)*(X n^10)⁻¹ ≤
    |C₀| * (5*X n^4)*(X n^10)⁻¹:=by
   gcongr;exact A30 _
  have b3 : |C₀| * (5*X n^4)*(X n^10)⁻¹=5 * |C₀| / X n^6:=by field_simp
  linarith
 have h5:=h₂ n 6 (run s ((!ℓ) :: t)) ℓ hn2 (by norm_num) (by norm_num) he
  (E0 hg.h0 ha) hed
 have h6:ld ℓ (run s ((!ℓ) :: t))≤ C*X n^74:=by
  refine B42 ?_ (by positivity:0 < X n^6)
  exact h5.trans (A61 (by ring))
 have h7:=W2 ℓ (!ℓ) s t
 rw [A08 (by cases ℓ <;> simp)] at h7
 have h8:(used s ((!ℓ) :: t):ℝ)≤ X n^60:=by
  rw [← Xn];exact_mod_cast (aa9 hg.hs (h:=(!ℓ) :: t) (by simp) hbl).2.1
 have h9:X n^60≤ X n^74:=A40 hx1 (by norm_num)
 have h10:=U7 (i:=74) (j:=75) hx2 hx1 (by norm_num)
 linarith
lemma cj7 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8),N≤ n→ O8 κ n s ℓ →
   um n s≤ X n^20→ θ≤ hh n→ Vis (hz K n) n s ℓ θ z →
   cw n s ℓ z≤1+B6 s ℓ (X n^75) z +
    ((z.length:ℝ)^2+cs9.J4 0 (fun t => |wv ℓ t|) z^4)/X n^48 +
    hz K n*(if X n^15 < B6 s ℓ (X n^66) z then 1 else 0):=by
 obtain ⟨N₀,h₀⟩:=bf1 K κ hκ
 obtain ⟨N₁,h₁⟩:=bs4 K κ hκ
 obtain ⟨N₂,h₂⟩:=bv4 K κ hκ
 obtain ⟨N₃,h₃⟩:=evX 1
 refine ⟨max N₀ (max N₁ (max N₂ N₃)),fun n s ℓ θ z hn hg hum hθ hv=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3⟩:=hn
 have hx1:=h₃ n hn3
 have hlow:=K3.R6 s ℓ (X n^75) z
 have hlen:(z.length:ℝ)≤ hz K n:=by exact_mod_cast hv.len
 set R:=cs9.J4 0 (fun t => |wv ℓ t|) z with hR
 have hR0:0≤ R:=cs9.ae5 (fun _=>A29 _) _
 have hq:0≤((z.length:ℝ)^2+R^4)/X n^48:=by positivity
 have hcl:=ao4 n s ℓ z
 by_cases hA:X n^15 < B6 s ℓ (X n^66) z
 ·rw [A09 hA];linarith
 rw [A08 hA,A85,A70]
 by_cases hB:X n^24 < R
 ·have h1:X n^48≤ R^2:=by
   calc X n^48=(X n^24)^2:=by ring
    _≤ _:=by gcongr
  have h2:(z.length:ℝ)≤((z.length:ℝ)^2+R^4)/X n^48:=by
   rw [A18 (by positivity)]
   have:(z.length:ℝ)*X n^48≤ z.length*R^2:=by gcongr
   nlinarith [A35 ((z.length:ℝ)-R^2),A35 (z.length:ℝ),A35 (R^2)]
  linarith
 have key:∀ t:A8,t <:+ z→ t≠ z→ cw n s ℓ t≤ B6 s ℓ (X n^75) t:=by
  intro t
  induction t with
  | nil=>intro _ _;simp [cw,B6]
  | cons b t ih =>
   intro ht hne
   have ht':=(A10 b t).trans ht
   have hne':t≠ z:=fun e=>by
    have:=ht.length_le;rw [← e,A02] at this;omega
   have i1:=ih ht' hne'
   have hbef:=hv.before _ ht hne
   have hl:t.length+1≤ hz K n:=by simpa using ht.length_le.trans hv.len
   have hat:ct2 s ℓ t:=(hv.before t ht' hne').2
   unfold cw B6
   refine A37 i1 ?_
   by_cases hw:wf n s ℓ b t
   swap
   ·rw [A08 hw];split_ifs <;> norm_num
   have hlw:ld ℓ (run s t)≤ X n^75:=by
    rcases hw with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
    ·refine (h₀ n s b t hn0 hg hl hat ((le_of_lt ?_).trans hθ)).trans
      (A40 hx1 (by norm_num))
     exact B09.1 fun hc=>hbef.1 ⟨by simp,hu,hc⟩
    ·refine h₂ n s ℓ t hn2 hg hum hl hbef.2 hu ?_ ?_
     ·exact (cs9.av8 (f:=fun t => |wv ℓ t|) ht' (A33 _)).trans (A67.1 hB)
     ·refine (h₁ n s ℓ θ t hn1 hg hθ (by omega) fun u hu=>hv.before u (hu.trans ht') ?_).trans
       ((K3.V0 ht').trans (A67.1 hA))
      intro e
      rw [e] at hu
      exact hne' (ht'.eq_of_length (B20 ht'.length_le hu.length_le))
   rw [A09 hw,A09 ⟨hat,hlw⟩]
 cases z with
 | nil=>simp only [cw];linarith
 | cons b t =>
  have h1:=key t (A10 _ _) (by simp)
  have h2:=K3.V0 (s:=s) (ℓ:=ℓ) (M:=X n^75) (A10 b t)
  have h3:cw n s ℓ (b :: t)≤ cw n s ℓ t+1:=by
   rw [co4];split_ifs <;> linarith
  linarith
lemma ca8 (K n:ℕ) (hx:1≤ X n):(hz K n:ℝ)≤(K+1)*X n^40:=by
 have:=ac9 K n
 rw [X23] at this
 nlinarith [A27 hx (n:=40)]
lemma ax4:∃ N:ℕ,∀ n≥ N,(1/2:ℝ)^⌊X n^2⌋₊≤(X n^60)⁻¹:=by
 have h:=tendsto_pow_const_mul_const_pow_of_abs_lt_one 30 (r:=(1/2:ℝ))
  (by rw [A75] <;> norm_num)
 obtain ⟨m₀,hm⟩:=A92.1
  (h.eventually (gt_mem_nhds (by positivity:(0:ℝ)<1/2^30)))
 obtain ⟨N,hN⟩:=evX (max 1 (m₀+1))
 refine ⟨N,fun n hn=>?_⟩
 have hx:=hN n hn
 have hx1:1≤ X n:=(A07 _ _).trans hx
 have hx2:(m₀:ℝ)+1≤ X n:=(A03 _ _).trans hx
 set m:=⌊X n^2⌋₊
 have h1:X n^2 < m+1:=A77 _
 have h2:X n≤ X n^2:=B28 hx1 (by norm_num)
 have h3:m₀≤ m:=B92 (by linarith)
 have h4:1≤ m:=B92 (by push_cast;linarith)
 have h4':(1:ℝ)≤ m:=by exact_mod_cast h4
 have h5:=hm m h3
 have h6:X n^60≤2^30*(m:ℝ)^30:=by
  calc X n^60=(X n^2)^30:=by ring
   _≤(2*(m:ℝ))^30:=by gcongr;linarith
   _=_:=by ring
 rw [← B48,A18 (by positivity)]
 have h7:0≤(1/2:ℝ)^m:=by positivity
 have h8:=A00 h6 h7
 rw [lt_div_iff₀ (by positivity)] at h5
 linarith
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma bq3 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n→ O8 κ n s ℓ →
   ex (hz K n) (B6 s ℓ (X n^75))≤ C*X n^15 ∧
   ex (hz K n) (fun h=>if X n^15 < B6 s ℓ (X n^66) h then (1:ℝ) else 0) ≤
    (X n^60)⁻¹:=by
 obtain ⟨C,γ,hC,hγ,N₀,h₀⟩:=smallA middle (κ+(K+1)) (by positivity)
 obtain ⟨N₁,h₁⟩:=ax4
 obtain ⟨N₂,h₂⟩:=evX (max 1 (max (1/γ) (2*C)))
 refine ⟨C,hC,max N₀ (max N₁ N₂),fun n s ℓ hn hg=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2⟩:=hn
 have hx:=h₂ n hn2
 simp only [A45] at hx
 obtain ⟨hx1,hx2,hx3⟩:=hx
 have hx0:0 < X n:=by linarith
 have he:Early (κ+(K+1)) n s:=⟨hg.he.1,hg.he.2.trans (by gcongr;linarith)⟩
 have hm:(hz K n:ℝ)≤(κ+(K+1))*(n:ℝ)^(2/3:ℝ):=by
  rw [X23];exact (ca8 K n hx1).trans (A01 (by linarith) (by positivity))
 have hM:∀ i≤79,X n^i≤ γ*(n:ℝ)^(4/3:ℝ):=fun i hi=>by
  rw [X43]
  have:=U7 (i:=i) (j:=80) hx2 hx1 (by omega)
  rw [A50,A17 hγ] at this;linarith
 have hlo:∀ i,60≤ i→(n:ℝ)≤ X n^i:=fun i hi=>by
  rw [Xn n];exact A40 hx1 hi
 constructor
 ·have:=(h₀ n (hz K n) s ℓ (X n^75) hn0 he hm (hlo _ (by norm_num)) (hM _ (by norm_num))
   hg.h0).1 (by linarith [hg.h1,(A04 n:(0:ℝ)≤ n)])
  refine this.trans (A61 ?_)
  rw [Xn n];field_simp
 ·have:=(h₀ n (hz K n) s ℓ (X n^66) hn0 he hm (hlo _ (by norm_num)) (hM _ (by norm_num))
   hg.h0).2.2 ⌊X n^2⌋₊
  refine A19 ?_ (this.trans (h₁ n hn1))
  refine cs9.C5 fun l _=>?_
  simp only [Set.indicator,Set.mem_ofPred_eq]
  by_cases h:X n^15 < B6 s ℓ (X n^66) (l ++ [])
  ·rw [A09 h,A09]
   refine lt_of_le_of_lt ?_ h
   have e:(X n^66/n)^2=X n^12:=by rw [Xn n];field_simp
   have h3:(⌊X n^2⌋₊:ℝ)≤ X n^2:=B21 (by positivity)
   rw [e]
   calc 2*(⌊X n^2⌋₊:ℝ)*C*X n^12≤2*X n^2*C*X n^12:=by gcongr
    _=2*C*X n^14:=by ring
    _≤ X n^15:=U7 hx3 hx1 (by norm_num)
  ·rw [A08 h];split_ifs <;> norm_num
lemma mom (K:ℕ) (hK:1≤ K) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ O8 κ n s ℓ →
   vE K n s ℓ θ (fun z=>(z.length:ℝ))≤ C*X n^20 ∧
   vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then 1 else 0)≤ C*(X n^20)⁻¹ ∧
   vE K n s ℓ θ (fun z=>wv ℓ z^4)≤ C*X n^60:=by
 obtain ⟨C,hC,N,h⟩:=br2 K κ hK hκ
 refine ⟨C,hC,N,fun n s ℓ θ hn hg=>?_⟩
 obtain ⟨a,b,-,-,c⟩:=h n s ℓ θ hn hg.he hg.hs hg.h0 hg.h1
 rw [X13] at a;rw [bk6] at b;rw [Xn n] at c
 exact ⟨a,b,c⟩
lemma cd4 (K:ℕ) (hK:1≤ K) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ O8 κ n s ℓ →
   vE K n s ℓ θ (wrong n s ℓ)≤ C*X n^60:=by
 obtain ⟨C,hC,N₀,h₀⟩:=ba7 K κ hκ
 obtain ⟨C',hC',N₁,h₁⟩:=mom K hK κ hκ
 refine ⟨C*C',by positivity,max N₀ N₁,fun n s ℓ θ hn hg=>?_⟩
 have hx:=br5 n
 have a:=(h₁ n s ℓ θ ((A03 _ _).trans hn) hg).1
 have b:vE K n s ℓ θ (wrong n s ℓ) ≤
   vE K n s ℓ θ (fun z=>C*X n^40*(z.length:ℝ)):=F5 fun z hz =>
  (h₀ n s ℓ θ z ((A07 _ _).trans hn) hg hz).trans
   (A00 (ao4 _ _ _ _) (by positivity))
 rw [K6] at b
 refine b.trans ((A00 a (by positivity)).trans (A61 (by ring)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma by7 (K:ℕ) (hK:1≤ K) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ O8 κ n s ℓ→ um n s≤ X n^20 →
   θ≤ hh n→ vE K n s ℓ θ (wrong n s ℓ)≤ C*X n^55:=by
 obtain ⟨C,hC,N₀,h₀⟩:=ba7 K κ hκ
 obtain ⟨C',hC',N₁,h₁⟩:=mom K hK κ hκ
 obtain ⟨N₂,h₂⟩:=cj7 K κ hκ
 obtain ⟨C₃,hC3,N₃,h₃⟩:=bq3 K κ hκ
 obtain ⟨N₄,h₄⟩:=evX 1
 refine ⟨C*(1+C₃+96*((K+1)*C')+(K+1)),by positivity,
  max N₀ (max N₁ (max N₂ (max N₃ N₄))),fun n s ℓ θ hn hg hum hθ=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3,hn4⟩:=hn
 have hx1:=h₄ n hn4
 have hx0:0 < X n:=by linarith
 have hH:=ca8 K n hx1
 obtain ⟨a1,a2⟩:=h₃ n s ℓ hn3 hg
 have a3:=(h₁ n s ℓ θ hn1 hg).1
 have b1:vE K n s ℓ θ (fun z=>B6 s ℓ (X n^75) z)≤ C₃*X n^15 :=
  (af0 fun h _=>K3.V0 (cs9.I7 _ _ _)).trans a1
 have b2:vE K n s ℓ θ (fun z=>if X n^15 < B6 s ℓ (X n^66) z then (1:ℝ) else 0) ≤
   (X n^60)⁻¹:=by
  refine A19 (af0 fun h _=>?_) a2
  have:=K3.V0 (s:=s) (ℓ:=ℓ) (M:=X n^66)
   (cs9.I7 (E3 n s ℓ θ) 0 h)
  split_ifs with h1 h2 h2
  ·exact A12
  ·exact absurd (h1.trans_le this) h2
  ·exact A71
  ·exact A12
 have b3:vE K n s ℓ θ (fun z=>(z.length:ℝ)^2)≤(K+1)*C'*X n^60:=by
  have:vE K n s ℓ θ (fun z=>(z.length:ℝ)^2) ≤
    vE K n s ℓ θ (fun z=>(hz K n:ℝ)*(z.length:ℝ)):=F5 fun z hv=>by
   have:(z.length:ℝ)≤ hz K n:=by exact_mod_cast hv.len
   rw [pow_two];gcongr
  rw [K6] at this
  refine this.trans ((A76 hH a3 (aj3 fun _ _=>by positivity)
   (by positivity)).trans (A61 (by ring)))
 have b4:vE K n s ℓ θ (fun z=>cs9.J4 0 (fun t => |wv ℓ t|) z^4) ≤
   95*((K+1)*C'*X n^60):=by
  have:=cs9.bo3 (fun _=>ℓ) (E3 n s ℓ θ) (hz K n) []
  have e:(fun t => |cs9.wlk (fun _=>ℓ) 0 t|)=fun t => |wv ℓ t| := by
   funext t;rw [aj4]
  simp only [A53,cs9.tau,C22,e] at this
  exact this.trans (A00 b3 (by norm_num))
 have b5:vE K n s ℓ θ (cw n s ℓ) ≤
   1+C₃*X n^15+96*((K+1)*C')*X n^12+(K+1):=by
  have h5:=F5 (K:=K) (θ:=θ) fun z hz=>h₂ n s ℓ θ z hn2 hg hum hθ hz
  refine h5.trans ?_
  simp only [A83]
  rw [Q7,Q7,Q7,M6,K6,bp2,Q7]
  have c1:(hz K n:ℝ)*(X n^60)⁻¹≤ K+1:=by
   rw [← A83,A17 (by positivity)]
   refine hH.trans ?_
   gcongr;norm_num
  have c2:=A00 b2 (A04 (α:=ℝ) (hz K n))
  have c3:=A01 (A37 b3 b4) (by positivity:0≤(X n^48)⁻¹)
  have e:((K+1)*C'*X n^60+95*((K+1)*C'*X n^60))*(X n^48)⁻¹ =
    96*((K+1)*C')*X n^12:=by field_simp;ring
  rw [e] at c3
  linarith
 have b6:vE K n s ℓ θ (wrong n s ℓ)≤ C*X n^40*vE K n s ℓ θ (cw n s ℓ):=by
  rw [← K6];exact F5 fun z hz=>h₀ n s ℓ θ z hn0 hg hz
 have b7:1+C₃*X n^15+96*((K+1)*C')*X n^12+(K+1) ≤
   (1+C₃+96*((K+1)*C')+(K+1))*X n^15:=by
  have d1:1≤ X n^15:=A27 hx1
  have d2:X n^12≤ X n^15:=A40 hx1 (by norm_num)
  have d3:96*((K+1)*C')*X n^12≤96*((K+1)*C')*X n^15:=by gcongr
  have d4:((K:ℝ)+1)*1≤(K+1)*X n^15:=by gcongr
  linarith
 refine b6.trans ((A00 (b5.trans b7) (by positivity)).trans
  (A61 (by ring)))
def ob (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8):ℝ :=
 -um n s+wv ℓ z/2-I8 n s ℓ z
def aq (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8):ℕ :=
 qn n (run s z)+⌊bl n (run s z)-ob n s ℓ z⌋₊
def W9 (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8):ℝ :=
 J6 (run s z) ℓ (aq n s ℓ z) fun v =>
  max (E5 (run s z) ℓ (aq n s ℓ z) v-ct1 (run s z) v) 0
lemma ak6 (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8):0≤ W9 n s ℓ z:=by
 unfold W9 J6
 refine cs9.D8 fun _ _=>C4.W5 (fun u=>?_) _
 split_ifs
 exacts [A03 _ _,A12]
lemma bq5 {n:ℕ} {s:cs8} (hs:Std n s) (ℓ:Bool) {z:A8}
  (hl:z.length≤ s.cs7.card) :
  ob n s ℓ z≤((run s z).cs7.card:ℝ)/2-aq n s ℓ z ∧
  ((run s z).cs7.card:ℝ)/2-aq n s ℓ z≤ ob n s ℓ z+1:=by
 have hb:=bh4 hs ℓ z hl
 have h1:=Y7 n s ℓ z
 have h2:=cl2 n s
 have h0:0≤ bl n (run s z)-ob n s ℓ z:=by unfold ob;linarith
 have h3:=B21 h0
 have h4:=A77 (bl n (run s z)-ob n s ℓ z)
 have h5:bl n (run s z)=((run s z).cs7.card:ℝ)/2-qn n (run s z):=rfl
 unfold aq
 push_cast
 constructor <;> linarith
lemma bi1 {n:ℕ} {s:cs8} (hs:Std n s) (hn:0≤ ct4 n s) :
  um n s≤ ct4 n s+1:=by
 refine B38 ?_ (by linarith)
 have h1:qn n s≤ n-mid n:=by
  have:s.cs7.filter (mid n < ·)⊆ Finset.Ioc (mid n) n:=fun i hi=>by
   rw [A11] at hi
   exact C01.2 ⟨hi.2,(A38.1 (hs.1 hi.1)).2⟩
  simpa [qn] using A47 this
 have h2:2*(n-mid n)≤ n:=by unfold mid;omega
 have h3:(2:ℝ)*qn n s≤ n:=by exact_mod_cast (by omega:2*qn n s≤ n)
 unfold bl;unfold ct4 at *;linarith
lemma cr4 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8),N≤ n→ O8 κ n s ℓ→ z.length≤ hz K n →
   L (run s z).cs7.card (aq n s ℓ z)-W9 n s ℓ z≤ tk n (run s z):=by
 obtain ⟨N₀,hN0,h₀⟩:=room K κ
 obtain ⟨N₁,h₁⟩:=evX (max 2 (12*(κ+K+2)))
 refine ⟨max N₀ N₁,fun n s ℓ z hn hg hl=>?_⟩
 simp only [A45] at hn
 have hx:=h₁ n hn.2
 simp only [A45] at hx
 obtain ⟨hx2,hx3⟩:=hx
 have hx1:1≤ X n:=by linarith
 have hc:=(h₀ n s hn.1 hg.he).2.2
 have hzl:z.length≤ s.cs7.card:=by omega
 obtain ⟨a1,-⟩:=bq5 hg.hs ℓ hzl
 have hm0:=ae2.V9 hg.hs.1
 have hm:=hg.he.2
 rw [X23] at hm
 have hu:=bi1 hg.hs hm0
 have hw:=(A44.1 (ce2 ℓ z)).1
 have hH:=ca8 K n hx1
 have hzr:I8 n s ℓ z≤ z.length:=by
  clear*-
  induction z with
  | nil=>simp [I8]
  | cons b t ih=>rw [ax1];push_cast [A02];split_ifs <;> linarith
 have hl':(z.length:ℝ)≤ hz K n:=by exact_mod_cast hl
 have hcr:((run s z).cs7.card:ℝ)=s.cs7.card-z.length:=by
  rw [ct0.E4,A43 hzl]
 have hcs:(s.cs7.card:ℝ)=n-ct4 n s:=by unfold ct4;ring
 have hbig:12*(κ+K+2)*X n^40≤ n:=by
  rw [Xn n];exact U7 hx3 hx1 (by norm_num)
 have h40:1≤ X n^40:=A27 hx1
 have haq:aq n s ℓ z+1≤(run s z).cs7.card:=by
  have:(aq n s ℓ z:ℝ)+1≤(run s z).cs7.card:=by
   unfold ob at a1
   nlinarith
  exact_mod_cast this
 obtain ⟨-,-,f1,f2,-⟩:=floor spend (run s z) ℓ (aq n s ℓ z) haq
 have:=ap7 (run s z) (qn n (run s z)) (aq n s ℓ z) (Nat.le_add_right _ _) haq
 unfold W9 tk
 linarith
lemma bm4 {s:cs8} {ℓ ct8:Bool} {t:A8} (h:0 < ld ℓ (run s t)) :
  leader s ct8 t=ℓ:=by
 unfold leader ld at *
 cases ℓ <;> simp only [sg,A39,if_true,if_false] at h
 ·have:(run s t).lead<0:=by
   have:((run s t).lead:ℝ)<0:=by linarith
   exact_mod_cast this
  rw [A08 (by omega),A09 this]
 ·have:0<(run s t).lead:=by
   have:(0:ℝ)<((run s t).lead:ℝ):=by linarith
   exact_mod_cast this
  rw [A09 this]
lemma bl7 {s:cs8} {ℓ:Bool} (h0:0 < ld ℓ s):∀ t:A8,ct2 s ℓ t →
  cs9.wlk (leader s ℓ) 0 t=wv ℓ t
 | [],_=>by simp [cs9.wlk]
 | b :: t,h=>by
   have hat:=(M8.1 h).1
   have hp:0 < ld ℓ (run s t):=by
    cases t with
    | nil=>exact h0
    | cons c u=>exact hat _ A06 (by simp)
   rw [cs9.O4 (A33 _),bl7 h0 t hat,ah7,cs9.stw,bm4 hp]
lemma ba9 {w x:ℝ} (hx:0 < x) : |w| ≤ w^4/x^3+x:=by
 have:=C4.ai5 3 (A29 w) hx
 rwa [show |w| ^ (3+1)=w^4 by rw [show 3+1=4 by norm_num,Even.pow_abs (by decide)]]
  at this
lemma ce5 : ∃ A:ℝ,0 < A∧ ∀ (K:ℕ) (κ:ℝ),2≤ K→0 < κ→ ∃ N:ℕ,
    ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (k:A8),N≤ n→ O8 κ n s ℓ→ k.length=hz 1 n →
      ct2 s ℓ k →
      ex (hz K n-hz 1 n) (fun y=>if ct2 s ℓ (y ++ k) then W9 n s ℓ (y ++ k) else 0) ≤
        A/(K*X n^30)*(2 + |wv ℓ k| + X n^20)+A*(X n^40)⁻¹:=by
  obtain ⟨C₁,hC1,h₁⟩:=bs3
  obtain ⟨C₂,hC2,h₂⟩:=bl1 (j:=2) A12
  obtain ⟨C₀,h₀⟩:=late
  refine ⟨C₁*(9 * |C₀| + 3*C₂)+C₁+1,by positivity,fun K κ hK hκ=>?_⟩
  obtain ⟨N₀,hN0,hr⟩:=room K κ
  obtain ⟨N₁,hN1⟩:=evX (max 2 (κ+(K+1)))
  refine ⟨max 4096 (max N₀ N₁),fun n s ℓ k hn hg hkl hka=>?_⟩
  simp only [A45] at hn
  obtain ⟨hn4,hn0,hn1⟩:=hn
  have hx:=hN1 n hn1
  simp only [A45] at hx
  obtain ⟨hx2,hx3⟩:=hx
  have hx1:1≤ X n:=by linarith
  have hx0:0 < X n:=by linarith
  have hK2:(2:ℝ)≤ K:=by exact_mod_cast hK
  have hcard:=(hr n s hn0 hg.he).2.2
  have h40:64≤ X n^40:=by
    calc (64:ℝ)=2^6:=by norm_num
      _≤ X n^6:=by gcongr
      _≤ _:=A40 hx1 (by norm_num)
  have e1:=ac9 1 n
  have eK:=be9 K n
  rw [X23] at e1 eK
  push_cast at e1
  have hle:hz 1 n≤ hz K n:=by
    have:(hz 1 n:ℝ)≤ hz K n:=by nlinarith
    exact_mod_cast this
  set m:=hz K n-hz 1 n with hm
  have hmr:(m:ℝ)=hz K n-hz 1 n:=by rw [hm,A43 hle]
  have hm3:(K:ℝ)/3*X n^40≤ m:=by rw [hmr];nlinarith
  have hm0:(0:ℝ) < m:=B18 (by positivity) hm3
  have hm1:1≤ m:=by exact_mod_cast C06 (by rintro h;simp [h] at hm0)
  set s₀:=run s k with hs0
  have hkc:k.length≤ s.cs7.card:=by omega
  have he:=T9 (K:=K) (hN0.trans hn0) hg.he (h:=k) hkc (by omega)
  have hmiss:ct4 n s₀≤(n:ℝ)^(5/6:ℝ):=he.2.trans (by
    rw [X23,X56];exact U7 hx3 hx1 (by norm_num))
  have hkne:k≠ []:=by
    rintro rfl
    have:=be9 1 n
    rw [X23] at this
    simp only [A53] at hkl
    rw [← hkl] at this;push_cast at this;linarith
  have hp0:0 < ld ℓ s₀:=hka k A06 hkne
  have hc0:s₀.cs7.card=s.cs7.card-k.length:=ct0.E4 s k
  obtain ⟨r,hrr⟩:∃ r,s₀.cs7.card=m+r:=⟨s₀.cs7.card-m,by omega⟩
  set T:A8→ Prop:=fun t=>t.length=m∧ ct2 s₀ ℓ t with hT
  set a:A8→ ℕ:=fun t=>aq n s ℓ (t ++ k) with ha
  set ε:=leader s₀ ℓ with hε
  set β:A8→ ℝ:=fun u=>1 + |wv ℓ k| + |cs9.wlk ε 0 u| with hβ
  have hTu:∀ h h₁ h₂:A8,h₁ <:+ h→ h₂ <:+ h→ T h₁→ T h₂→ h₁=h₂ :=
    fun h h₁ h₂ a b c d=>by
      rcases A46 a b with e | e
      · exact e.eq_of_length (by rw [c.1,d.1])
      · exact (e.eq_of_length (by rw [c.1,d.1])).symm
  have key:=h₁ n s₀ T (fun _=>ℓ) a β hn4 he.1 hmiss
    (fun h h₁ h₂ _=>hTu h h₁ h₂) (fun v t hl ht _=>by
      have hpt:0 < ld ℓ (run s₀ t):=ht.2 t A06 (by
        rintro rfl;have:=ht.1;simp at this;omega)
      have hlt:leader s₀ ℓ t=ℓ:=bm4 hpt
      have w1:=C4.bc2 s₀ ℓ t v
      rw [hlt] at w1
      have w2:=cs9.bz8 (ε:=ε) (m:=0) (A33 t.length) v
      have w3:=bl7 hp0 t ht.2
      have hl2:(t ++ k).length≤ s.cs7.card:=by
        rw [A56,ht.1];omega
      have b1:=(bq5 hg.hs ℓ hl2).2
      have b2:=aq1 n s
      have b3:=Y4 n s ℓ (t ++ k)
      have b4:=cc4 ℓ t k
      have b5:run s₀ t=run s (t ++ k):=(ct0.H7 s k t).symm
      have b6:=A30 (wv ℓ k)
      have b7:=A30 (cs9.wlk ε 0 (v ++ t))
      have b8:=A29 (wv ℓ k)
      have b9:=A29 (cs9.wlk ε 0 (v ++ t))
      rw [w1,b5]
      simp only [ha,hβ]
      unfold ob at b1
      rw [← hε] at w3
      linarith)
  have step1:ex m (fun y=>if ct2 s ℓ (y ++ k) then W9 n s ℓ (y ++ k) else 0) ≤
      ex s₀.cs7.card (fun h=>∑ t∈ @Finset.filter A8 T (fun a=>propDecidable (T a))
          h.tails.toFinset,J6 (run s₀ t) ℓ (a t)
          (fun v=>max (E5 (run s₀ t) ℓ (a t) v-ct1 (run s₀ t) v) 0)):=by
    have e2:ex m (fun y=>if ct2 s ℓ (y ++ k) then W9 n s ℓ (y ++ k) else 0) =
        ex (m+r) (fun h=>(fun y=>if ct2 s ℓ (y ++ k) then W9 n s ℓ (y ++ k) else 0)
          (h.drop r)):=(cs9.O1 m r [] _).symm
    rw [e2,hrr]
    refine C4.W3 fun h hl=>?_
    have hsame:∀ t,J6 (run s₀ t) ℓ (a t)
          (fun v=>max (E5 (run s₀ t) ℓ (a t) v-ct1 (run s₀ t) v) 0) =
        W9 n s ℓ (t ++ k):=fun t=>by
      unfold W9;rw [ct0.H7 s k t]
    simp only [hsame]
    split_ifs with hal
    · refine B94 (f:=fun t=>W9 n s ℓ (t ++ k))
        (fun t _=>ak6 _ _ _ _) ?_
      refine (@A11 _ _ (fun a=>propDecidable (T a)) _ _).2
        ⟨by simpa using A89 r h,?_,((K3.ac4 _).1 hal).2⟩
      rw [B33];omega
    · exact B10 fun t _=>ak6 _ _ _ _
  set S:=C4.as7 s₀ T (fun _=>ℓ) a with hS
  have hSu:∀ h h₁ h₂:A8,h₁ <:+ h→ h₂ <:+ h→ S h₁→ S h₂→ h₁=h₂:=by
    rintro h _ _ h1 h2 ⟨v₁,t₁,rfl,h3,h4⟩ ⟨v₂,t₂,rfl,h5,h6⟩
    obtain rfl:=hTu h t₁ t₂ ((A65 _ _).trans h1)
      ((A65 _ _).trans h2) h3 h5
    rcases A46 h1 h2 with ⟨w,e⟩ | ⟨w,e⟩
    · have e':w ++ v₁=v₂:=B34 (by rw [B73];exact e)
      rw [Q6 (h:=v₂) ⟨w,e'⟩ A06 h4 h6]
    · have e':w ++ v₂=v₁:=B34 (by rw [B73];exact e)
      rw [Q6 (h:=v₁) A06 ⟨w,e'⟩ h4 h6]
  have hSm:∀ u,S u→ m≤ u.length:=by
    rintro _ ⟨v,t,rfl,h3,-⟩
    rw [A56,h3.1];omega
  set D:Set A8:={h | ∃ t,t <:+ h∧ m≤ t.length∧ turn s₀ t} with hD
  set F:A8→ ℝ:=fun h =>
    B5 (fun u=>if S u then |cs9.wlk ε 0 u| * C4.later s₀ u h else 0) h with hF
  have hlate:∀ u h,S u→ C4.later s₀ u h≤ D.indicator (fun _=>1) h:=fun u h hu=>by
    by_cases h4:h∈ {h' | ∃ t,t <:+ h'∧ u.length < t.length∧ turn s₀ t}
    · obtain ⟨t,ht,h5,h6⟩:=h4
      rw [A15 (show h∈ D from ⟨t,ht,(hSm u hu).trans h5.le,h6⟩)]
      exact C4.ab9 _ _ _
    · rw [C4.later,A23 h4];exact cs9.F3 _ _
  have hch:C4.X9 s₀ S β≤(2 + |wv ℓ k|)*cs9.pr s₀.cs7.card [] D +
      ex s₀.cs7.card F:=by
    unfold cs9.pr ex
    rw [← cs9.B7,← cs9.C9]
    refine C4.W3 fun h hl=>?_
    have h2:B5 (fun u=>if S u then (max (β u) 0+1)*C4.later s₀ u h else 0) h =
        B5 (fun u=>if S u then (2 + |wv ℓ k|)*C4.later s₀ u h else 0) h+F h:=by
      rw [hF,← C4.ae1]
      congr 1;funext u
      split_ifs
      · rw [A91 (by simp only [hβ];positivity)];simp only [hβ];ring
      · ring
    rw [h2]
    refine A37 ?_ A12
    rcases C4.L7 (fun u=>(2 + |wv ℓ k|)*C4.later s₀ u h) (hSu h) with
      h3 | ⟨u,-,-,hu,h3⟩
    · rw [h3];exact A13 (by positivity) (cs9.F3 _ _)
    · rw [h3];exact A00 (hlate u h hu) (by positivity)
  set y:=X n^40/m with hy
  have hy0:0 < y:=by positivity
  have hyK:y≤3/K:=by
    rw [hy,A58 hm0 (by linarith)]
    linarith
  have hy1:y≤3/2:=hyK.trans (by gcongr)
  have hDp:cs9.pr s₀.cs7.card [] D≤9 * |C₀| / K:=by
    refine (h₀ n m s₀ (by omega) he.1 hmiss hm1).trans ?_
    rw [X43]
    have:C₀*X n^80/(m:ℝ)^2=C₀*(y*y):=by rw [hy];field_simp
    rw [this]
    calc C₀*(y*y) ≤ |C₀| * (3/K*(3/2)):=by
          gcongr;exact A30 _
      _ ≤ 9 * |C₀| / K:=by
          rw [show |C₀| * (3/K*(3/2))=(9/2) * |C₀| / K by ring]
          gcongr;norm_num
  have hFm:ex s₀.cs7.card F≤3*C₂*X n^20/K:=by
    refine (h₂ n s₀ ε m F (by omega) he.1 hmiss hm1 fun h hl=>?_).trans ?_
    · rcases C4.L7 (fun u => |cs9.wlk ε 0 u| * C4.later s₀ u h) (hSu h) with
        h3 | ⟨u,hu,-,huS,h3⟩
      · exact Or.inl h3.le
      · by_cases h4:h∈ {h' | ∃ t,t <:+ h'∧ u.length < t.length∧ turn s₀ t}
        · exact Or.inr ⟨u,hu,hSm u huS,h4,h3.le.trans
            (A97 (A29 _) (C4.ab9 _ _ _))⟩
        · left
          refine h3.le.trans ?_
          rw [C4.later,A23 h4,A85]
    · have e3:√(m:ℝ)*((n:ℝ)^(4/3:ℝ)/(m:ℝ)^2)^(1-1/(2*(2:ℕ)):ℝ) =
          y*X n^20:=by
        have g1:(n:ℝ)^(4/3:ℝ)/(m:ℝ)^2=y^(2:ℝ):=by
          rw [X43,hy,Real.rpow_two];ring
        rw [g1,← A25 hy0.le,
          show (2:ℝ)*(1-1/(2*(2:ℕ)))=1+1/2 by norm_num,
          A21 hy0,B13,← A63,mul_left_comm,
          ← Real.sqrt_mul hm0.le]
        congr 1
        rw [show (m:ℝ)*y=(X n^20)^2 by rw [hy];field_simp]
        exact Real.sqrt_sq (by positivity)
      rw [e3]
      calc C₂*(y*X n^20)≤ C₂*(3/K*X n^20):=by gcongr
        _=_:=by ring
  refine step1.trans (key.trans ?_)
  rw [Xs,cs3]
  have hw0:=A29 (wv ℓ k)
  have hK0:(0:ℝ) < K:=by linarith
  have f1:C4.X9 s₀ S β ≤
      (9 * |C₀| + 3*C₂)/K*(2 + |wv ℓ k| + X n^20):=by
    have f2:=A00 hDp (by positivity:0≤2 + |wv ℓ k|)
    have f3:(2 + |wv ℓ k|)*(9 * |C₀| / K)+3*C₂*X n^20/K ≤
        (9 * |C₀| + 3*C₂)/K*(2 + |wv ℓ k| + X n^20):=by
      rw [show (2 + |wv ℓ k|)*(9 * |C₀| / K)+3*C₂*X n^20/K =
        ((2 + |wv ℓ k|)*(9 * |C₀|)+3*C₂*X n^20)/K by ring,A50]
      gcongr
      have:0 ≤ |C₀| * X n^20:=by positivity
      have:0≤ C₂*(2 + |wv ℓ k|):=by positivity
      nlinarith
    linarith
  have f4:=A00 f1 (by positivity:0≤ C₁/X n^30)
  have f5:C₁/X n^30*((9 * |C₀| + 3*C₂)/K*(2 + |wv ℓ k| + X n^20)) ≤
      (C₁*(9 * |C₀| + 3*C₂)+C₁+1)/(K*X n^30)*(2 + |wv ℓ k| + X n^20):=by
    rw [show C₁/X n^30*((9 * |C₀| + 3*C₂)/K*(2 + |wv ℓ k| + X n^20)) =
      (C₁*(9 * |C₀| + 3*C₂))/(K*X n^30)*(2 + |wv ℓ k| + X n^20) by
        field_simp]
    gcongr
    linarith
  have f6:C₁*(X n^40)⁻¹≤(C₁*(9 * |C₀| + 3*C₂)+C₁+1)*(X n^40)⁻¹:=by
    gcongr
    have:0≤ C₁*(9 * |C₀| + 3*C₂):=by positivity
    linarith
  linarith
lemma bm8 {K n:ℕ} (hle:hz 1 n≤ hz K n) {s:cs8} {ℓ:Bool} {θ:ℝ}
  {f g:A8→ ℝ} (hf:∀ z,0≤ f z)
  (H:∀ k:A8,k.length=hz 1 n→ ct2 s ℓ k →
   ex (hz K n-hz 1 n) (fun y=>if ct2 s ℓ (y ++ k) then f (y ++ k) else 0)≤ g k) :
  vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then f z else 0) ≤
   vE 1 n s ℓ θ (fun z=>if F9 n s ℓ θ z then g z else 0):=by
 set m:=hz K n-hz 1 n with hm
 unfold vE ex
 rw [show hz K n=hz 1 n+m by omega,cs9.O2]
 refine cs9.C5 fun l hl=>?_
 set k:=l ++ ([]:A8) with hk
 have hkl:k.length=hz 1 n:=by simp [hk,hl]
 by_cases hlive:cs9.live (E3 n s ℓ θ) 0 k
 ·rw [cs9.U3 hlive]
  have hv:=W0.1 (hlive k A06 (A33 _))
  beta_reduce
  rw [A09 (show F9 n s ℓ θ k from hv)]
  refine A19 ?_ (H k hkl hv.2)
  rw [ct0.X7]
  refine cs9.C5 fun y _=>?_
  set y':=y ++ ([]:A8)
  split_ifs with h1 h2 h2
  ·have:cs9.stp (E3 n s ℓ θ) 0 (y' ++ k)=y' ++ k:=by
    rcases cs9.aa1 (E3 n s ℓ θ) 0 (y' ++ k) with h | h
    ·exact h.2
    ·exact absurd h.2.1 (W0.2 h1)
   rw [this]
  ·have:cs9.stp (E3 n s ℓ θ) 0 (y' ++ k)=y' ++ k:=by
    rcases cs9.aa1 (E3 n s ℓ θ) 0 (y' ++ k) with h | h
    ·exact h.2
    ·exact absurd h.2.1 (W0.2 h1)
   rw [this] at h1
   exact absurd h1.2 h2
  ·exact hf _
  ·exact A12
 ·have hs:=(cs9.as3 hlive).1
  have hn0:¬ F9 n s ℓ θ (cs9.stp (E3 n s ℓ θ) 0 k):=fun h=>W0.2 h hs
  beta_reduce
  rw [A08 hn0]
  refine cs9.W7 fun y _=>?_
  rw [cs9.al3 hlive,A08 hn0]
lemma co7 {K n:ℕ} (hK:1≤ K):hz 1 n≤ hz K n:=by
 unfold hz
 refine Nat.ceil_le_ceil ?_
 have:(1:ℝ)≤ K:=by exact_mod_cast hK
 push_cast
 gcongr
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma aw4 (κ:ℝ) (hκ:0 < κ):∃ A:ℝ,0 < A∧ ∀ K:ℕ,2≤ K→ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ O8 κ n s ℓ →
   vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then 1 else 0)≤ A*(X n^20)⁻¹ ∧
   vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then W9 n s ℓ z else 0) ≤
    A/(K*X n^30)+A*(X n^40)⁻¹:=by
 obtain ⟨A₁,hA1,h₁⟩:=ce5
 obtain ⟨C,hC,N₀,h₀⟩:=mom 1 A12 κ hκ
 refine ⟨C+5*C*A₁+A₁*C,by positivity,fun K hK=>?_⟩
 obtain ⟨N₁,h₁⟩:=h₁ K κ hK hκ
 obtain ⟨N₂,h₂⟩:=evX 1
 refine ⟨max N₀ (max N₁ N₂),fun n s ℓ θ hn hg=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2⟩:=hn
 have hx1:=h₂ n hn2
 have hx0:0 < X n:=by linarith
 have hK0:(0:ℝ) < K:=by exact_mod_cast (by omega:0 < K)
 have hle:=co7 (n:=n) (by omega:1≤ K)
 obtain ⟨-,p1,p4⟩:=h₀ n s ℓ θ hn0 hg
 have hi20:(X n^20)⁻¹≤1:=inv_le_one_of_one_le₀ (A27 hx1)
 constructor
 ·refine (bm8 (f:=fun _=>1) (g:=fun _=>1) hle (fun _=>A71)
   fun k _ _=>cs9.W7 fun y _=>by
    split_ifs <;> norm_num).trans (p1.trans ?_)
  gcongr
  have:0≤5*C*A₁+A₁*C:=by positivity
  linarith
 set a:=A₁/(K*X n^30) with ha
 have ha0:0≤ a:=by positivity
 set b:=A₁*(X n^40)⁻¹ with hb
 have hb0:0≤ b:=by positivity
 refine (bm8 (f:=W9 n s ℓ) (g:=fun k=>a*(2 + |wv ℓ k| + X n^20)+b) hle
  (ak6 n s ℓ) fun k hk hka =>
   h₁ n s ℓ k hn1 hg hk hka).trans ?_
 have q1:vE 1 n s ℓ θ (fun z=>if F9 n s ℓ θ z then
   a*(2 + |wv ℓ z| + X n^20)+b else 0) ≤
   vE 1 n s ℓ θ (fun z=>a*(X n^60)⁻¹*wv ℓ z^4 +
    (a*(2+2*X n^20)+b)*(if F9 n s ℓ θ z then 1 else 0)):=by
  refine F5 fun z _=>?_
  have h4:0≤ a*(X n^60)⁻¹*wv ℓ z^4:=by positivity
  split_ifs
  ·have:=A00 (ba9 (w:=wv ℓ z) (by positivity :
    0 < X n^20)) ha0
   rw [show (X n^20)^3=X n^60 by ring] at this
   calc a*(2 + |wv ℓ z| + X n^20)+b=a * |wv ℓ z| + (a*(2+X n^20)+b):=by ring
    _≤ a*(wv ℓ z^4/X n^60+X n^20)+(a*(2+X n^20)+b):=by linarith
    _=_:=by rw [A83];ring
  ·rw [A85,A70];exact h4
 rw [Q7,K6,K6] at q1
 have q2:=A00 p4 (by positivity:0≤ a*(X n^60)⁻¹)
 have q3:=A00 p1 (by positivity:0≤ a*(2+2*X n^20)+b)
 have e2:a*(X n^60)⁻¹*(C*X n^60)=a*C:=by field_simp
 have e3:(a*(2+2*X n^20)+b)*(C*(X n^20)⁻¹) =
   2*a*C*(X n^20)⁻¹+2*a*C+b*C*(X n^20)⁻¹:=by field_simp
 rw [e2] at q2;rw [e3] at q3
 have q4:2*a*C*(X n^20)⁻¹≤2*a*C:=A97 (by positivity) hi20
 have q5:b*C*(X n^20)⁻¹≤ b*C:=A97 (by positivity) hi20
 have q6:a*C*5≤(C+5*C*A₁+A₁*C)/(K*X n^30):=by
  rw [ha,A50,A50]
  gcongr
  have:0≤ A₁*C:=by positivity
  nlinarith
 have q7:b*C≤(C+5*C*A₁+A₁*C)*(X n^40)⁻¹:=by
  rw [hb,mul_right_comm]
  gcongr
  have:0≤ C+5*C*A₁:=by positivity
  linarith
 linarith
lemma Y5:0 < c₂:=by unfold c₂;positivity
lemma bw6:c₂≤2:=by unfold c₂;linarith [Y1]
def G (n:ℕ):ℝ:=c₂/(2*X n^30)
lemma be0 (n:ℕ):0≤ G n :=
 B60 Y5.le (A13 zero_le_two (B89 (br5 n) _))
lemma G_le {n:ℕ} (hx:0 < X n):G n≤1/X n^30:=by
 unfold G
 rw [A58 (by positivity) (by positivity)]
 nlinarith [bw6,B63 hx 30]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cd3 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ B:ℝ,0 < B∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8),N≤ n→ O8 κ n s ℓ→ z.length≤ hz K n →
   -(4/X n^30*(um n s+I8 n s ℓ z)+B/X n^30+B/X n^110*wv ℓ z^4 +
    W9 n s ℓ z)≤ tk n (run s z)-G n*wv ℓ z:=by
 obtain ⟨N₀,h₀⟩:=cr4 K κ hκ
 obtain ⟨N₁,hN1,h₁⟩:=room K κ
 obtain ⟨N₂,h₂⟩:=evX (max 1 (4*(κ+(K+1))))
 refine ⟨2+2*(κ+(K+1))+320,by positivity,max N₀ (max N₁ N₂),
  fun n s ℓ z hn hg hl=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2⟩:=hn
 have hx:=h₂ n hn2
 simp only [A45] at hx
 obtain ⟨hx1,hx2⟩:=hx
 have hx0:0 < X n:=by linarith
 have hzl:z.length≤ s.cs7.card:=by have:=(h₁ n s hn1 hg.he).2.2;omega
 have hT:=h₀ n s ℓ z hn0 hg hl
 have he:=T9 (K:=K) (hN1.trans hn1) hg.he hzl hl
 have hmiss:=he.2
 have hmiss0:=ae2.V9 he.1
 rw [X23] at hmiss
 obtain ⟨b1,b2⟩:=bq5 hg.hs ℓ hzl
 set t:=κ+((K:ℝ)+1) with ht
 have ht0:0 < t:=by positivity
 set r:=(run s z).cs7.card with hr
 set a:=aq n s ℓ z
 set w:=wv ℓ z
 have hn':=Xn n
 have hrn:(r:ℝ)=X n^60-ct4 n (run s z):=by unfold ct4;rw [← hr,← hn'];ring
 have hrn1:(r:ℝ)≤ X n^60:=by linarith
 have hgap:4*t*X n^40≤ X n^60:=U7 hx2 hx1 (by norm_num)
 have hrn2:X n^60/4≤ r:=by nlinarith [B63 hx0 60]
 have hr0:(0:ℝ) < r:=B18 (by positivity) hrn2
 have hr1:1≤ r:=by exact_mod_cast hr0
 have hL:=cm1 hr1 (a:ℤ)
 push_cast at hL
 set σ:=√(r:ℝ) with hσ
 have hσ0:0 < σ:=B14.2 hr0
 have hσ2:σ^2=r:=A78 hr0.le
 have hσ1:X n^30/2≤ σ:=by
  apply A62
  calc (X n^30/2)^2=X n^60/4:=by ring
   _≤(r:ℝ):=hrn2
 have hσ3:σ≤ X n^30:=by
  apply B78.2 ⟨by positivity,?_⟩
  rw [← B81];exact hrn1
 have hr32:X n^90/8≤(r:ℝ)^(3/2:ℝ):=by
  have:(r:ℝ)^(3/2:ℝ)=σ^3:=by
   rw [hσ,A63,← A16,← A25 hr0.le];norm_num
  rw [this]
  calc X n^90/8=(X n^30/2)^3:=by ring
   _≤ _:=by gcongr
 have hc:2*√(2/Real.pi)=c₂:=rfl
 rw [hc] at hL
 have hc0:=Y5
 have hc2:=bw6
 set bal:=(r:ℝ)/2-a
 have hzr:=Y4 n s ℓ z
 have hum:=aq1 n s
 have hinv:1/σ≤2/X n^30:=by
  rw [A58 hσ0 (by positivity)];linarith
 have hdiff:1/σ-1/X n^30≤2*t/X n^50:=by
  have e1:(X n^30-σ)*X n^30≤ t*X n^40:=by
   have:(X n^30-σ)*(X n^30+σ)=X n^60-r:=by rw [← hσ2];ring
   nlinarith [A13 (C09.2 hσ3) hσ0.le]
  have e2:1/σ-1/X n^30=(X n^30-σ)*X n^30*(1/σ)/X n^60:=by
   field_simp
  rw [e2]
  calc (X n^30-σ)*X n^30*(1/σ)/X n^60
    ≤ t*X n^40*(2/X n^30)/X n^60:=by gcongr
   _=_:=by field_simp
 have hdiff0:0≤1/σ-1/X n^30:=C09.2 (one_div_le_one_div_of_le hσ0 hσ3)
 have hw1:=ba9 (w:=w) (by positivity:0 < X n^20)
 have hw0:=A29 w
 have m1:G n*w-2*t/X n^50 * |w| - 4/X n^30*(um n s+I8 n s ℓ z) -
   2/X n^30≤ c₂/σ*(bal-1/2):=by
  have e1:c₂/σ*(w/2-(um n s+I8 n s ℓ z+1/2))≤ c₂/σ*(bal-1/2):=by
   refine A00 ?_ (by positivity)
   unfold ob at b1;linarith
  have e2:c₂/σ*(w/2)=G n*w+c₂/2*((1/σ-1/X n^30)*w):=by
   unfold G;field_simp;ring
  have e3:-(2*t/X n^50 * |w|)≤ c₂/2*((1/σ-1/X n^30)*w):=by
   have g1:(1/σ-1/X n^30) * |w| ≤ 2*t/X n^50 * |w| := by gcongr
   have g2:-((1/σ-1/X n^30) * |w|)≤(1/σ-1/X n^30)*w:=by
    have:=A00 (C12 w) hdiff0;linarith
   have g3:0≤(1/σ-1/X n^30) * |w| := by positivity
   nlinarith
  have e4:c₂/σ*(um n s+I8 n s ℓ z+1/2) ≤
    4/X n^30*(um n s+I8 n s ℓ z+1/2):=by
   refine A01 ?_ (by positivity)
   calc c₂/σ=c₂*(1/σ):=by ring
    _≤2*(2/X n^30):=by gcongr
    _=_:=by ring
  have e5:4/X n^30*(um n s+I8 n s ℓ z+1/2) =
   4/X n^30*(um n s+I8 n s ℓ z)+2/X n^30:=by ring
  have e6:c₂/σ*(w/2-(um n s+I8 n s ℓ z+1/2)) =
   c₂/σ*(w/2)-c₂/σ*(um n s+I8 n s ℓ z+1/2):=by ring
  linarith
 have m2:4*(max bal 0^3+1)/(r:ℝ)^(3/2:ℝ) ≤
   32*(w^4/X n^110)+320/X n^30:=by
  have g0:0≤ max bal 0:=A03 _ _
  have g1:max bal 0 ≤ |w| / 2+1:=by
   refine B38 ?_ (by positivity)
   unfold ob at b2
   have:=A30 w
   linarith
  have g2:(|w| / 2+1)^3 ≤ |w| ^ 3+8:=by
   nlinarith [A35 (|w| - 2),A13 hw0 (A35 (|w| - 2)),B89 hw0 2,
    B89 hw0 3]
  have g3 : |w| ^ 3≤ w^4/X n^20+X n^60:=by
   have hp:(0:ℝ) < X n^20:=by positivity
   rcases A52 |w| (X n^20) with h | h
   ·have : |w| ^ 3≤(X n^20)^3:=by gcongr
    have:0≤ w^4/X n^20:=by positivity
    have:(X n^20)^3=X n^60:=by ring
    linarith
   ·have : |w| ^ 3≤ w^4/X n^20:=by
     rw [A18 hp]
     have e:w^4 = |w| ^ 3 * |w| := by
      rw [← A54,Even.pow_abs (by decide)]
     rw [e];gcongr
    have:0≤ X n^60:=by positivity
    linarith
  have g4:1≤ X n^60:=A27 hx1
  have g5:max bal 0^3+1≤ w^4/X n^20+10*X n^60:=by
   have:max bal 0^3≤(|w| / 2+1)^3:=by gcongr
   linarith
  calc 4*(max bal 0^3+1)/(r:ℝ)^(3/2:ℝ)
    ≤ 4*(w^4/X n^20+10*X n^60)/(X n^90/8):=by gcongr
   _=_:=by field_simp;ring
 have m3:2*t/X n^50 * |w| ≤ 2*t*(w^4/X n^110)+2*t/X n^30:=by
  have:=A00 hw1 (by positivity:0≤2*t/X n^50)
  refine this.trans (A61 ?_)
  field_simp
 have hq:0≤ w^4/X n^110:=by positivity
 have e7:(2+2*t+320)/X n^110*w^4=(2+2*t+320)*(w^4/X n^110):=by
  ring
 have e8:(2+2*t+320)/X n^30 =
  2/X n^30+2*t/X n^30+320/X n^30:=by ring
 rw [e7,e8]
 linarith
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cj5 (K:ℕ) (hK:1≤ K) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ O8 κ n s ℓ→ θ≤ hh n →
   vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then I8 n s ℓ z else 0) ≤
    C*(X n^5)⁻¹:=by
 obtain ⟨C,hC,N₀,h₀⟩:=mom K hK κ hκ
 obtain ⟨C₁,hC1,N₁,h₁⟩:=bq3 K κ hκ
 obtain ⟨N₂,h₂⟩:=bs4 K κ hκ
 obtain ⟨N₃,h₃⟩:=evX 1
 refine ⟨C+(K+1),by positivity,max N₀ (max N₁ (max N₂ N₃)),fun n s ℓ θ hn hg hθ=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3⟩:=hn
 have hx1:=h₃ n hn3
 have hx0:0 < X n:=by linarith
 have a1:=(h₀ n s ℓ θ hn0 hg).2.1
 have a2:=(h₁ n s ℓ hn1 hg).2
 have b2:vE K n s ℓ θ (fun z=>if X n^15 < B6 s ℓ (X n^66) z then (1:ℝ) else 0) ≤
   (X n^60)⁻¹:=by
  refine A19 (af0 fun h _=>?_) a2
  have:=K3.V0 (s:=s) (ℓ:=ℓ) (M:=X n^66)
   (cs9.I7 (E3 n s ℓ θ) 0 h)
  split_ifs with h1 h2 h2
  ·exact A12
  ·exact absurd (h1.trans_le this) h2
  ·exact A71
  ·exact A12
 have b1:vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then I8 n s ℓ z else 0) ≤
   vE K n s ℓ θ (fun z=>X n^15*(if F9 n s ℓ θ z then 1 else 0) +
    hz K n*(if X n^15 < B6 s ℓ (X n^66) z then (1:ℝ) else 0)):=by
  refine F5 fun z hv=>?_
  have hH:(0:ℝ)≤ hz K n:=A04 _
  by_cases ho:F9 n s ℓ θ z
  ·rw [A09 ho,A09 ho,A74]
   have h15:0≤ X n^15:=by positivity
   split_ifs with h
   ·have hzr:I8 n s ℓ z≤ z.length:=by
     clear*-
     induction z with
     | nil=>simp [I8]
     | cons b t ih=>rw [ax1];push_cast [A02];split_ifs <;> linarith
    have:(z.length:ℝ)≤ hz K n:=by exact_mod_cast hv.len
    linarith
   ·have:=h₂ n s ℓ θ z hn2 hg hθ hv.len fun u hu =>
     ⟨hv.bx7 ho.1 hu,al7 ho.2 hu⟩
    linarith [A67.1 h]
  ·rw [A08 ho,A08 ho]
   split_ifs <;> linarith
 rw [Q7,K6,K6] at b1
 have c1:=A00 a1 (by positivity:0≤ X n^15)
 have c2:=A76 (ca8 K n hx1) b2 (aj3 fun _ _=>by split_ifs <;> norm_num)
  (by positivity)
 have e1:X n^15*(C*(X n^20)⁻¹)=C*(X n^5)⁻¹:=by field_simp
 have e2:(K+1)*X n^40*(X n^60)⁻¹≤((K:ℝ)+1)*(X n^5)⁻¹:=by
  have:((K:ℝ)+1)*X n^40*(X n^60)⁻¹=(K+1)*(X n^20)⁻¹:=by field_simp
  rw [this];gcongr
  norm_num
 rw [e1] at c1
 rw [add_mul]
 linarith
structure Ph (lam:ℝ) (n:ℕ) (θ β:ℝ):Prop where
 le:θ≤ hh n
 ge:-hh n≤ θ
 sum:0≤ θ+β
 bonus:0≤ β
 gain:lam*hh n≤ max θ 0+β
def spt (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8):Prop :=
 spent n s θ z∧ ct2 s ℓ z∧ ∃ t,z=(!ℓ) :: t
def ff (ℓ:Bool) (z:A8):Prop:=z=[!ℓ]∨ z=[!ℓ,!ℓ]
def val (n:ℕ) (s:cs8) (ℓ:Bool) (θ β:ℝ) (z:A8):ℝ :=
 if spent n s θ z then ct1 s z+β else if ct2 s ℓ z then tk n (run s z) else 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cl4 {n:ℕ} (hx:0 < X n) {w Q:ℝ} (hQ:0≤ Q) (h:mid n*w≤ Q) :
  G n*w≤2*Q/X n^90:=by
 have hm:=F7.br3 n
 rw [Xn n] at hm
 have h60:0 < X n^60:=by positivity
 rcases A52 w 0 with hw | hw
 ·have:G n*w≤0:=A57 (be0 n) hw
  have:0≤2*Q/X n^90:=by positivity
  linarith
 ·have h1:X n^60/2*w≤ Q:=(A01 hm hw).trans h
  have h2:w≤2*Q/X n^60:=by rw [A18 h60];linarith
  calc G n*w≤1/X n^30*(2*Q/X n^60):=A76 (G_le hx) h2 hw (by positivity)
   _=_:=by field_simp
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma bz5 (K:ℕ) (κ:ℝ) (hκ:0 < κ) (lam:ℝ) (hlam:0 < lam):∃ B:ℝ,0 < B ∧
  ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ β:ℝ) (z:A8),N≤ n→ O8 κ n s ℓ →
   Ph lam n θ β→ Vis (hz K n) n s ℓ θ z→ ¬ F9 n s ℓ θ z →
   (if ff ℓ z then G n else 0)-B/X n^90*wrong n s ℓ z-B/X n^120*wv ℓ z^4 -
    B/X n^25*(if spt n s ℓ θ z then 1 else 0)≤ val n s ℓ θ β z-G n*wv ℓ z:=by
 obtain ⟨C,γ,hγ,N₀,h₀⟩:=bj9 middle short (κ+(K+1)) (by positivity)
 obtain ⟨C',hC',N₁,h₁⟩:=at7 (κ+(K+1)) (by positivity) 1 A71
 obtain ⟨N₂,hN2,h₂⟩:=room K κ
 set c₀:=2 * |C| / γ with hc0
 have hc00:0≤ c₀:=by positivity
 obtain ⟨N₃,h₃⟩:=evX (max 1 (max (2*c₀/lam) (max (4/γ) (2 * |C| / γ))))
 refine ⟨2+8/γ^3+2*C',by positivity,max N₀ (max N₁ (max N₂ N₃)),
  fun n s ℓ θ β z hn hg hp hv ho=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3⟩:=hn
 have hx:=h₃ n hn3
 simp only [A45] at hx
 obtain ⟨hx1,hx2,hx3,hx4⟩:=hx
 have hx0:0 < X n:=by linarith
 have hcard:=(h₂ n s hn2 hg.he).2.2
 have hzl:z.length≤ s.cs7.card:=by have:=hv.len;omega
 have he:=T9 (K:=K) (hN2.trans hn2) hg.he hzl hv.len
 have hW:=W8 n s ℓ z
 have hG0:=be0 n
 have hG1:=G_le hx0
 have hld:=cc3 n s ℓ z
 set W:=wrong n s ℓ z
 set w:=wv ℓ z with hw
 have hg8:0≤8/γ^3:=B60 (by norm_num) (B89 hγ.le 3)
 obtain ⟨B,hB⟩:∃ B,B=2+8/γ^3+2*C':=⟨_,rfl⟩
 rw [← hB]
 have hB2:2≤ B:=by linarith
 have hB3:8/γ^3≤ B:=by linarith
 have hB4:2*C'≤ B:=by linarith
 have k1:2*W/X n^90≤ B/X n^90*W:=by
  rw [show 2*W/X n^90=2/X n^90*W by ring];gcongr
 have k2:0≤ B/X n^120*w^4:=by positivity
 have k3:0≤ B/X n^25*(if spt n s ℓ θ z then (1:ℝ) else 0):=by
  split_ifs <;> positivity
 have k0:0≤ B/X n^90*W:=by positivity
 have hval:0≤ val n s ℓ θ β z:=by
  unfold val
  split_ifs with h1 h2
  ·have:=h1.2.2;linarith [hp.sum]
  ·exact absurd ⟨h1,h2⟩ ho
  ·exact A12
 by_cases hff:ff ℓ z
 ·rw [A09 hff]
  have hw1:w≤ -1:=by
   have hne:(!ℓ)≠ ℓ:=by cases ℓ <;> simp
   rcases hff with h | h <;> rw [hw,h] <;> simp [ah7,hne]
  nlinarith
 rw [A08 hff]
 have hend:ld ℓ (run s z)≤0→ G n*w≤2*W/X n^90:=fun h =>
  cl4 hx0 hW (by linarith [hg.h0])
 by_cases ha:ct2 s ℓ z
 swap
 ·obtain ⟨t,-,-,-,h⟩:=hv.br8 hg.hs hg.h0 (by omega) ha
  have:=hend h
  linarith
 have hsp:spent n s θ z:=by
  by_contra h;exact ho ⟨h,ha⟩
 have hld0:=E0 hg.h0 ha
 have hGw:G n*w≤2*(ld ℓ (run s z)+W)/X n^90 :=
  cl4 hx0 (by positivity) (by linarith [hg.h0])
 have hGw':2*(ld ℓ (run s z)+W)/X n^90 =
   2*ld ℓ (run s z)/X n^90+2*W/X n^90:=by ring
 have hv1:val n s ℓ θ β z=ct1 s z+β:=by unfold val;rw [A09 hsp]
 obtain ⟨hne,-,hoff⟩:=id hsp
 cases z with
 | nil=>exact absurd rfl hne
 | cons b t =>
  by_cases hb:b=ℓ
  ·subst hb
   have ho1:0≤ ct1 s (b :: t):=B9.R8 hld0
   have ho2:lam*hh n≤ ct1 s (b :: t)+β:=hp.gain.trans (by
    linarith [B38 hoff ho1])
   have ho3:ct1 s (b :: t)=ed b (run s (b :: t)):=rfl
   have hed:=h₀ n (run s (b :: t)) b hn0 he hld0
   rw [X43,bk6,← ho3] at hed
   set d:=ld b (run s (b :: t))
   rw [hv1]
   rcases A52 d (c₀*X n^60) with c1 | c1
   ·have:2*d/X n^90≤ lam*hh n:=by
     rw [Xhh,← A83,A58 (by positivity) (by positivity)]
     have g1:=U7 (i:=75) (j:=90) hx2 hx1 (by norm_num)
     rw [A50,A17 hlam] at g1
     calc 2*d*X n^15≤2*(c₀*X n^60)*X n^15:=by gcongr
      _=2*c₀*X n^75:=by ring
      _≤ _:=by linarith
    linarith
   have hC20:C*(X n^20)⁻¹ ≤ |C| / X n^20:=by
    rw [A83];gcongr;exact A30 _
   rcases A52 d (X n^80) with c2 | c2
   ·have g0:d/X n^80≤1:=(B26 (by positivity)).2 c2
    rw [min_eq_right g0] at hed
    have g1 : |C| / X n^20≤ γ/2*(d/X n^80):=by
     have : |C| / X n^20=γ/2*(c₀*X n^60/X n^80):=by
      rw [hc0];field_simp
     rw [this];gcongr
    have g2:2*d/X n^90≤ γ/2*(d/X n^80):=by
     have g3:=U7 (i:=80) (j:=90) hx3 hx1 (by norm_num)
     rw [A50,A17 hγ] at g3
     rw [show γ/2*(d/X n^80)=γ*d/(2*X n^80) by field_simp,
      A58 (by positivity) (by positivity)]
     nlinarith [A00 g3 hld0]
    linarith [hp.bonus]
   ·have g0:1≤ d/X n^80:=(one_le_div (by positivity)).2 c2
    rw [min_eq_left g0] at hed
    have g1 : |C| / X n^20≤ γ/2:=by
     rw [A17 (by positivity)]
     have g3:=U7 (i:=0) (j:=20) hx4 hx1 (by norm_num)
     rw [pow_zero,A74,A17 hγ] at g3
     linarith
    rcases A52 w (X n^30*(γ/2)) with c3 | c3
    ·have:G n*w≤ γ/2:=by
      calc G n*w≤ G n*(X n^30*(γ/2)):=by gcongr
       _≤1/X n^30*(X n^30*(γ/2)):=by gcongr
       _=γ/2:=by field_simp
     linarith [hp.bonus]
    ·have hw0:0≤ w:=A19 (by positivity) c3
     have g4:(X n^30*(γ/2))^3*w≤ w^4:=by
      calc (X n^30*(γ/2))^3*w≤ w^3*w:=by gcongr
       _=_:=by ring
     have:G n*w≤ B/X n^120*w^4:=by
      calc G n*w≤1/X n^30*w:=by gcongr
       _=8/γ^3/X n^120*((X n^30*(γ/2))^3*w):=by field_simp;ring
       _≤ _:=by gcongr
     linarith [hp.bonus]
  ·
   have hb':b=!ℓ:=K3.eq_not_of_ne hb
   subst hb'
   have hspt:spt n s ℓ θ ((!ℓ) :: t):=⟨hsp,ha,t,rfl⟩
   rw [A09 hspt]
   have ho3:ct1 s ((!ℓ) :: t)=-ed ℓ (run s ((!ℓ) :: t)):=ae7 ℓ s t
   have g1:=h₁ n 15 (run s ((!ℓ) :: t)) ℓ hn1 (by norm_num) (by norm_num) he hld0 (by
    rw [B48,← Xhh];linarith [hp.ge])
   have g2:2*ld ℓ (run s ((!ℓ) :: t))/X n^90≤ B/X n^25*1:=by
    rw [A74,A58 (by positivity) (by positivity)]
    have g3:ld ℓ (run s ((!ℓ) :: t))*X n^25≤ C'*X n^90:=by
     calc _=ld ℓ (run s ((!ℓ) :: t))*X n^15*X n^10:=by ring
      _≤ C'*X n^80*X n^10:=by gcongr
      _=_:=by ring
    have:2*C'*X n^90≤ B*X n^90:=by gcongr
    linarith
   linarith
lemma cm7 (K:ℕ) (hK:1≤ K) (κ D:ℝ) (hκ:0 < κ) (hD:0 < D):∃ N:ℕ,
    ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ Early κ n s→ Start D n s ℓ →
      3≤ hz K n∧1/4≤ vE K n s ℓ θ (fun z=>if ff ℓ z then 1 else 0):=by
  obtain ⟨C,hC,N₀,h₀⟩:=near (κ+1) (by positivity)
  obtain ⟨N₁,hN1,h₁⟩:=room K κ
  obtain ⟨N₂,h₂⟩:=evX (max 3 (2*(D+2*C)))
  refine ⟨max N₀ (max N₁ N₂),fun n s ℓ θ hn he ⟨hs,l0,l1,l2⟩=>?_⟩
  simp only [A45] at hn
  obtain ⟨hn0,hn1,hn2⟩:=hn
  have hx:=h₂ n hn2
  simp only [A45] at hx
  obtain ⟨hx3,hx2⟩:=hx
  have hx1:1≤ X n:=by linarith
  have hcard:=(h₁ n s hn1 he).2.2
  have hH:3≤ hz K n:=by
    have g1:=be9 K n
    rw [X23] at g1
    have g2:X n≤ X n^40:=B28 hx1 (by norm_num)
    have g3:(1:ℝ)≤ K:=by exact_mod_cast hK
    have:(3:ℝ)≤ hz K n:=by nlinarith
    exact_mod_cast this
  refine ⟨hH,?_⟩
  have h1l:([!ℓ]:A8).length≤ s.cs7.card:=by rw [B45];omega
  have he0:Early (κ+1) n s:=⟨he.1,he.2.trans (by gcongr;linarith)⟩
  have he1:Early (κ+1) n (run s [!ℓ]):=ap5 he h1l (by
    rw [X23];simpa using A27 hx1)
  have hne:¬ (!ℓ)=ℓ:=by cases ℓ <;> simp
  have hdead:¬ ct2 s ℓ [!ℓ,!ℓ]:=fun ha=>by
    obtain ⟨ha1,p2⟩:=M8.1 ha
    have p1:=(M8.1 ha1).2
    have q1:=W2 ℓ (!ℓ) s []
    have q2:=W2 ℓ (!ℓ) s [!ℓ]
    rw [A08 hne] at q1 q2
    have u1:(0:ℝ)≤ used s [!ℓ]:=A04 _
    have u2:(0:ℝ)≤ used s [!ℓ,!ℓ]:=A04 _
    have e0:run s []=s:=rfl
    rw [e0] at q1
    have r1:=(h₀ n s (!ℓ) hn0 he0).1 (by
      rw [← ct0.P9 ℓ]
      change |ld ℓ (run s [!ℓ])| ≤ n
      rw [A75 p1];linarith)
    have r2:=(h₀ n (run s [!ℓ]) (!ℓ) hn0 he1).1 (by
      rw [← ct0.P9 ℓ]
      change |ld ℓ (run s [!ℓ,!ℓ])| ≤ n
      rw [A75 p2];linarith)
    have r1':=(A44.1 r1).1
    have r2':=(A44.1 r2).1
    have v1:(used s [!ℓ]:ℝ)=ct3 s (!ℓ):=rfl
    have v2:(used s [!ℓ,!ℓ]:ℝ)=ct3 (run s [!ℓ]) (!ℓ):=rfl
    have hm:=F7.br3 n
    have g:=U7 (i:=40) (j:=60) hx2 hx1 (by norm_num)
    rw [← Xn] at g
    rw [X23] at l2
    linarith
  have hstop:¬ cs9.live (E3 n s ℓ θ) 0 [!ℓ,!ℓ]:=fun h =>
    hdead (W0.1 (h _ A06 (A33 _))).2
  have hff:ff ℓ (cs9.stp (E3 n s ℓ θ) 0 [!ℓ,!ℓ]):=by
    have g1:=(cs9.as3 hstop).1
    have g2:=cs9.I7 (E3 n s ℓ θ) 0 [!ℓ,!ℓ]
    rcases A48.1 g2 with g | g
    · exact Or.inr g
    · rcases A48.1 g with g | g
      · exact Or.inl g
      · rw [A72.1 g] at g1;exact absurd g1 (bn2 _ _ _ _)
  obtain ⟨m,hm⟩:∃ m,hz K n=m+1+1:=⟨hz K n-2,by omega⟩
  unfold vE ex
  rw [hm,cs9.P8,K3.ac3 ℓ,cs9.P8 m [!ℓ],K3.ac3 ℓ]
  have hnn:∀ (j:ℕ) (h:A8),0≤ A9 j h (fun h =>
      (fun z=>if ff ℓ z then (1:ℝ) else 0) (cs9.stp (E3 n s ℓ θ) 0 h)):=fun j h =>
    cs9.D8 fun _ _=>by beta_reduce;split_ifs <;> norm_num
  have hone:1≤ A9 m [!ℓ,!ℓ] (fun h =>
      (fun z=>if ff ℓ z then (1:ℝ) else 0) (cs9.stp (E3 n s ℓ θ) 0 h)) :=
    cs9.af2 fun l _=>by
      beta_reduce
      rw [cs9.al3 hstop,A09 hff]
  have g1:=hnn (m+1) [ℓ]
  have g2:=hnn m [ℓ,!ℓ]
  linarith
set_option maxRecDepth 10000 in
lemma core (κ:ℝ) (hκ:0 < κ):∃ A:ℝ,0 < A∧ ∀ (K:ℕ) (D lam:ℝ),2≤ K→0 < D →
  0 < lam→ ∃ B:ℝ,0 < B∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ β:ℝ),N≤ n →
   Early κ n s→ Start D n s ℓ→ Ph lam n θ β →
   c₂/(8*X n^30)-A/(K*X n^30)-A*um n s/X n^50-B/X n^35 -
    B/X n^90*vE K n s ℓ θ (wrong n s ℓ) -
    B/X n^25*vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then 1 else 0) ≤
    net K n s ℓ θ β:=by
 obtain ⟨A,hA,h₀⟩:=aw4 κ hκ
 refine ⟨4*A,by positivity,fun K D lam hK hD hlam=>?_⟩
 have hK1:1≤ K:=by omega
 obtain ⟨N₀,h₀⟩:=h₀ K hK
 obtain ⟨B₁,hB1,N₁,h₁⟩:=bz5 K κ hκ lam hlam
 obtain ⟨B₂,hB2,N₂,h₂⟩:=cd3 K κ hκ
 obtain ⟨C₃,hC3,N₃,h₃⟩:=mom K hK1 κ hκ
 obtain ⟨C₄,hC4,N₄,h₄⟩:=cj5 K hK1 κ hκ
 obtain ⟨N₅,h₅⟩:=cm7 K hK1 κ D hκ hD
 obtain ⟨N₆,h₆⟩:=evX 1
 refine ⟨B₁+(B₁*C₃+4*C₄+B₂*A+B₂*C₃+A),by positivity,
  max N₀ (max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆))))),fun n s ℓ θ β hn he hst hp=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3,hn4,hn5,hn6⟩:=hn
 have hx1:=h₆ n hn6
 have hx0:0 < X n:=by linarith
 have hg:O8 κ n s ℓ:=⟨he,hst.1,hst.2.1,hst.2.2.1⟩
 obtain ⟨a1,a2⟩:=h₀ n s ℓ θ hn0 hg
 have a3:=(h₃ n s ℓ θ hn3 hg).2.2
 have a4:=h₄ n s ℓ θ hn4 hg hp.le
 obtain ⟨hH,a5⟩:=h₅ n s ℓ θ hn5 he hst
 have hum:=aq1 n s
 have key:vE K n s ℓ θ (fun z=>G n*(if ff ℓ z then 1 else 0) -
    B₁/X n^90*wrong n s ℓ z-B₁/X n^120*wv ℓ z^4 -
    B₁/X n^25*(if spt n s ℓ θ z then 1 else 0) -
    4/X n^30*um n s*(if F9 n s ℓ θ z then 1 else 0) -
    4/X n^30*(if F9 n s ℓ θ z then I8 n s ℓ z else 0) -
    B₂/X n^30*(if F9 n s ℓ θ z then 1 else 0) -
    B₂/X n^110*wv ℓ z^4 -
    (if F9 n s ℓ θ z then W9 n s ℓ z else 0)) ≤
   vE K n s ℓ θ (fun z=>val n s ℓ θ β z-G n*wv ℓ z):=by
  refine F5 fun z hv=>?_
  have hw4:0≤ wv ℓ z^4:=by positivity
  have e1:0≤ B₂/X n^110*wv ℓ z^4:=by positivity
  by_cases ho:F9 n s ℓ θ z
  ·have hlen:=hv.aj6 ho
   have hff:¬ ff ℓ z:=by
    rintro (h | h) <;> rw [h] at hlen <;> simp at hlen <;> omega
   have hspt:¬ spt n s ℓ θ z:=fun h=>ho.1 h.1
   have hval:val n s ℓ θ β z=tk n (run s z):=by
    unfold val;rw [A08 (show ¬ spent n s θ z from ho.1),A09 ho.2]
   have:=h₂ n s ℓ z hn2 hg hv.len
   have hW:=W8 n s ℓ z
   have e2:0≤ B₁/X n^90*wrong n s ℓ z:=by positivity
   have e3:0≤ B₁/X n^120*wv ℓ z^4:=by positivity
   rw [hval]
   simp only [A09 ho,A08 hff,A08 hspt]
   linarith
  ·have:=h₁ n s ℓ θ β z hn1 hg hp hv ho
   have e4:G n*(if ff ℓ z then (1:ℝ) else 0)=if ff ℓ z then G n else 0:=by
    split_ifs <;> simp
   simp only [A08 ho]
   rw [e4]
   linarith
 have hnet:vE K n s ℓ θ (fun z=>val n s ℓ θ β z-G n*wv ℓ z)=net K n s ℓ θ β:=by
  rw [cg0,K6,cr3,A85,sub_zero]
  rfl
 rw [hnet] at key
 simp only [cg0,K6] at key
 have b1:=A00 a5 (be0 n)
 have b2:=A00 a3 (by positivity:0≤ B₁/X n^120)
 have b3:=A00 a1 (by positivity:0≤4/X n^30*um n s)
 have b4:=A00 a4 (by positivity:0≤4/X n^30)
 have b5:=A00 a1 (by positivity:0≤ B₂/X n^30)
 have b6:=A00 a3 (by positivity:0≤ B₂/X n^110)
 have hdiv:∀ (c:ℝ) (j:ℕ),0≤ c→35≤ j→ c/X n^j≤ c/X n^35:=fun c j hc hj =>
  B56 hc (by positivity) (A40 hx1 hj)
 have c1:G n*(1/4)=c₂/(8*X n^30):=by unfold G;ring
 have c2:B₁/X n^120*(C₃*X n^60)≤ B₁*C₃/X n^35:=by
  refine A19 (A61 ?_) (hdiv (B₁*C₃) 60 (by positivity) (by norm_num));field_simp
 have c3:4/X n^30*um n s*(A*(X n^20)⁻¹)=4*A*um n s/X n^50:=by
  field_simp
 have c4:4/X n^30*(C₄*(X n^5)⁻¹)=4*C₄/X n^35:=by field_simp
 have c5:B₂/X n^30*(A*(X n^20)⁻¹)≤ B₂*A/X n^35:=by
  refine A19 (A61 ?_) (hdiv (B₂*A) 50 (by positivity) (by norm_num));field_simp
 have c6:B₂/X n^110*(C₃*X n^60)≤ B₂*C₃/X n^35:=by
  refine A19 (A61 ?_) (hdiv (B₂*C₃) 50 (by positivity) (by norm_num));field_simp
 have c7:A*(X n^40)⁻¹≤ A/X n^35:=by
  rw [← A83];exact hdiv A 40 hA.le (by norm_num)
 have hK0:(0:ℝ) < K:=by exact_mod_cast (by omega:0 < K)
 have c8:A/(K*X n^30)≤4*A/(K*X n^30):=by gcongr;linarith
 have hW0:0≤ vE K n s ℓ θ (wrong n s ℓ):=aj3 fun z _=>W8 n s ℓ z
 have hS0:0≤ vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then (1:ℝ) else 0) :=
  aj3 fun z _=>by split_ifs <;> norm_num
 set E:=B₁*C₃+4*C₄+B₂*A+B₂*C₃+A with hE
 have hE0:0≤ E:=by positivity
 have hEe:E/X n^35=B₁*C₃/X n^35+4*C₄/X n^35+B₂*A/X n^35 +
   B₂*C₃/X n^35+A/X n^35:=by rw [hE];ring
 have d1:E/X n^35≤(B₁+E)/X n^35:=by gcongr;linarith
 have d2:B₁/X n^90*vE K n s ℓ θ (wrong n s ℓ) ≤
   (B₁+E)/X n^90*vE K n s ℓ θ (wrong n s ℓ):=by gcongr;linarith
 have d3:B₁/X n^25*vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then (1:ℝ) else 0) ≤
   (B₁+E)/X n^25*vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then (1:ℝ) else 0):=by
  gcongr;linarith
 linarith
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma pair:∃ K₀:ℕ,2≤ K₀∧ ∃ κ':ℝ,0 < κ'∧ ∀ (K:ℕ) (κ D lam:ℝ),K₀≤ K→0 < κ →
  0 < D→0 < lam→ ∃ C:ℝ,0 < C∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ β:ℝ),
   N≤ n→ Early κ n s→ Start D n s ℓ→ Ph lam n θ β →
   (Early 2 n s→ um n s≤ κ'*X n^20 →
    c₂/(16*X n^30) -
     C/X n^25*vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then 1 else 0) ≤
     net K n s ℓ θ β) ∧
   -(C/X n^30*(1+um n s*(X n^20)⁻¹)) -
     C/X n^25*vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then 1 else 0) ≤
     net K n s ℓ θ β:=by
 obtain ⟨A,hA,hc⟩:=core 2 (by norm_num)
 have hc2:=Y5
 refine ⟨max 2 ⌈64*A/c₂⌉₊,A07 _ _,min 1 (c₂/(64*A)),by positivity,
  fun K κ D lam hK hκ hD hlam=>?_⟩
 have hK2:2≤ K:=(A07 _ _).trans hK
 have hKA:64*A/c₂≤ K:=Nat.ceil_le.1 ((A03 _ _).trans hK)
 have hK0:(0:ℝ) < K:=by exact_mod_cast (by omega:0 < K)
 obtain ⟨B,hB,N₁,h₁⟩:=hc K D lam hK2 hD hlam
 obtain ⟨A',hA',hc'⟩:=core κ hκ
 obtain ⟨B',hB',N₂,h₂⟩:=hc' K D lam hK2 hD hlam
 obtain ⟨C₃,hC3,N₃,h₃⟩:=by7 K (by omega) 2 (by norm_num)
 obtain ⟨C₄,hC4,N₄,h₄⟩:=cd4 K (by omega) κ hκ
 obtain ⟨N₅,h₅⟩:=evX (max 1 (32*(B+B*C₃)/c₂))
 refine ⟨B+A'+B'+B'*C₄,by positivity,max N₁ (max N₂ (max N₃ (max N₄ N₅))),
  fun n s ℓ θ β hn he hst hp=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn1,hn2,hn3,hn4,hn5⟩:=hn
 have hx:=h₅ n hn5
 simp only [A45] at hx
 obtain ⟨hx1,hx2⟩:=hx
 have hx0:0 < X n:=by linarith
 have hum:=aq1 n s
 set p:=vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then (1:ℝ) else 0) with hpp
 have hp0:0≤ p:=aj3 fun z _=>by split_ifs <;> norm_num
 constructor
 ·intro he2 hu
  have g:=h₁ n s ℓ θ β hn1 he2 hst hp
  have hg:O8 2 n s ℓ:=⟨he2,hst.1,hst.2.1,hst.2.2.1⟩
  have hu1:um n s≤ X n^20:=hu.trans
   (B83 (by positivity) (A80 _ _))
  have hw:=A00 (h₃ n s ℓ θ hn3 hg hu1 hp.le)
   (by positivity:0≤ B/X n^90)
  have e1:B/X n^90*(C₃*X n^55)=B*C₃/X n^35:=by field_simp
  have e2:A/(K*X n^30)≤ c₂/64/X n^30:=by
   rw [A17 hc2] at hKA
   rw [← div_div]
   refine A79 ?_ (by positivity)
   rw [A17 hK0];linarith
  have e3:A*um n s/X n^50≤ c₂/64/X n^30:=by
   have h6:um n s≤ c₂/(64*A)*X n^20:=hu.trans
    (A01 (A69 _ _) (by positivity))
   calc A*um n s/X n^50≤ A*(c₂/(64*A)*X n^20)/X n^50:=by gcongr
    _=_:=by field_simp
  have e4:B/X n^35+B*C₃/X n^35≤ c₂/32/X n^30:=by
   rw [← C13,A58 (by positivity) (by positivity)]
   have g1:=U7 (i:=30) (j:=35) hx2 hx1 (by norm_num)
   rw [A50,A17 hc2] at g1
   linarith
  have e5:c₂/(8*X n^30)=4*(c₂/32/X n^30):=by field_simp;norm_num
  have e6:c₂/(16*X n^30)=2*(c₂/32/X n^30):=by field_simp;norm_num
  have e7:c₂/64/X n^30=1/2*(c₂/32/X n^30):=by field_simp;norm_num
  have e8:B/X n^25*p≤(B+A'+B'+B'*C₄)/X n^25*p:=by
   have:0≤ B'*C₄:=by positivity
   gcongr;linarith
  rw [e1] at hw;rw [e7] at e2 e3;rw [e5] at g;rw [e6]
  linarith
 ·have g:=h₂ n s ℓ θ β hn2 he hst hp
  have hg:O8 κ n s ℓ:=⟨he,hst.1,hst.2.1,hst.2.2.1⟩
  have hw:=A00 (h₄ n s ℓ θ hn4 hg) (by positivity:0≤ B'/X n^90)
  have e1:B'/X n^90*(C₄*X n^60)=B'*C₄/X n^30:=by field_simp
  have hBC:0≤ B'*C₄:=by positivity
  have e2:A'/(K*X n^30)≤ A'/X n^30:=by
   refine B56 hA'.le (by positivity) ?_
   have:(1:ℝ)≤ K:=by exact_mod_cast (by omega:1≤ K)
   nlinarith [B63 hx0 30]
  have e3:A'*um n s/X n^50=A'/X n^30*(um n s*(X n^20)⁻¹):=by field_simp
  have e4:B'/X n^35≤ B'/X n^30 :=
   B56 hB'.le (by positivity) (A40 hx1 (by norm_num))
  have e8:B'/X n^25*p≤(B+A'+B'+B'*C₄)/X n^25*p:=by
   gcongr;linarith
  have hu0:0≤ um n s*(X n^20)⁻¹:=by positivity
  have e5:A'/X n^30*(um n s*(X n^20)⁻¹) ≤
    (B+A'+B'+B'*C₄)/X n^30*(um n s*(X n^20)⁻¹):=by
   gcongr;linarith
  have e6:(B+A'+B'+B'*C₄)/X n^30 =
   B/X n^30+A'/X n^30+B'/X n^30+B'*C₄/X n^30:=by ring
  have e7:0≤ B/X n^30:=by positivity
  have e9:0≤ c₂/(8*X n^30):=by positivity
  rw [e1] at hw
  rw [mul_add,A74]
  linarith
end bd7
open bd7 B9 in
lemma visitNet:bj5:=by
 obtain ⟨K₀,hK0,κ',hκ',H⟩:=pair
 refine ⟨K₀,by omega,fun K hK κ D hκ hD=>⟨κ',hκ',?_,fun lam hlam hlam1=>?_⟩⟩
 ·obtain ⟨C,hC,N,h⟩:=H K κ D 1 hK (by linarith) hD B50
  obtain ⟨N₁,h₁⟩:=evX 1
  refine ⟨C,hC,max N N₁,fun n s ℓ hn he hst=>?_⟩
  have hx0:0 < X n:=by linarith [h₁ n ((A03 _ _).trans hn)]
  have hh0:0 < hh n:=by rw [Xhh];positivity
  have hp:Ph 1 n (hh n) 0:=⟨A12,by linarith,by linarith,A12,by
   rw [A91 hh0.le];linarith⟩
  have hz:vE K n s ℓ (hh n) (fun z=>if spt n s ℓ (hh n) z then (1:ℝ) else 0)=0:=by
   refine (af3 (g:=fun _=>(0:ℝ)) fun z _=>A08 ?_).trans (M6 0)
   rintro ⟨h1,h2,t,rfl⟩
   have:=B9.ag6 (E0 hst.2.1 h2)
   linarith [h1.2.2]
  have key:=h n s ℓ (hh n) 0 ((A07 _ _).trans hn) he hst hp
  rw [hz,A85,sub_zero,sub_zero] at key
  rw [X13,bk6,Xs]
  exact key
 ·obtain ⟨C,hC,N,h⟩:=H K κ D lam hK (by linarith) hD hlam
  obtain ⟨N₁,h₁⟩:=evX 1
  refine ⟨C,hC,max N N₁,fun n s ℓ hn he hst=>?_⟩
  have hx0:0 < X n:=by linarith [h₁ n ((A03 _ _).trans hn)]
  have hh0:0 < hh n:=by rw [Xhh];positivity
  have hl0:0 < lam*hh n:=by positivity
  have hl1:lam*hh n≤ hh n:=B83 hh0.le hlam1
  have hp:Ph lam n (-lam*hh n) (lam*hh n):=⟨by linarith,by linarith,by linarith,
   hl0.le,by rw [B07 (by linarith)];linarith⟩
  intro p
  have hpp:vE K n s ℓ (-lam*hh n) (fun z=>if spt n s ℓ (-lam*hh n) z then (1:ℝ) else 0)
    ≤ p:=F5 fun z _=>by
   by_cases h1:spt n s ℓ (-lam*hh n) z
   ·rw [A09 h1,A09 h1.1]
   ·rw [A08 h1];split_ifs <;> norm_num
  have hm:=A00 hpp (by positivity:0≤ C/X n^25)
  obtain ⟨k1,k2⟩:=h n s ℓ _ _ ((A07 _ _).trans hn) he hst hp
  rw [X13,bk6,Xs,cr6,← A83]
  exact ⟨fun a b=>by linarith [k1 a b],by linarith⟩
end TwoBasket
end

/- Part: Final -/
noncomputable section
namespace TwoBasket
open OMA.S_oeis_a391791 (U)
lemma bw2:bk0:=token_of visitNet
lemma ay4:∃ N:ℕ,∀ n≥ N,
  U (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0 <
   U (n-1) ((Finset.Icc 1 n).erase (mid n-1)) (mid n-1) 0 :=
 ba6 p_bound bw2 bq8
lemma conjecture_false:¬ ∀ n:ℕ,9 < n→ ∀ c∈ Finset.Icc 1 n,
  U (n-1) ((Finset.Icc 1 n).erase c) c 0 ≤
   U (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 :=
 aq6 ay4
end TwoBasket
end
