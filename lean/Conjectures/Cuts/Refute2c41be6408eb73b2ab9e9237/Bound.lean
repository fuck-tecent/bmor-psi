import Mathlib
import Conjectures.Cuts.Refute2c41be6408eb73b2ab9e9237.Token

/- Apache-2.0. Adapted from @cole-dav (with Claude, Anthropic), proofs/oeis-a391791.lean
   https://github.com/lefttosolve2/open-math-agents/pull/303798
   Revision feee5fdc907397d1ea23ba0af4b26662b798923f. Original disproof by @cole-dav.
   Changes by Lucifer-St with Codex for Goldbach: separate modules, local game definition,
   formatting and version adjustments, and a List to Finset equivalence proof at the entry.
   Problem by Ruediger Jehn, OEIS A391791. Platform statement adapted from
   The Formal Conjectures Authors, FormalConjectures/OEIS/391791.lean (Apache-2.0).
-/

/- Part: F7 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Classical
namespace F7
def al (s:cs8) (ℓ:Bool) (j:ℕ):ℝ:=cs9.pr j [] {h | ct2 s ℓ h}
lemma bl3 (s:cs8) (ℓ:Bool) (j:ℕ):0≤ al s ℓ j:=cs9.ak4 _ _ _
lemma bx9 (s:cs8) (ℓ:Bool):Antitone (al s ℓ):=antitone_nat_of_succ_le fun j=>by
 unfold al cs9.pr
 rw [cs9.ae4]
 refine cs9.C5 fun l _=>?_
 rw [A31]
 by_cases h:ct2 s ℓ l
 ·rw [A15 (by exact h)]
  have:=OMA.B8.M4 (g:=fun _=>(1:ℝ)) fun b =>
   cs9.at1 {h | ct2 s ℓ h} (b :: l)
  rwa [cs9.O7] at this
 ·have:∀ b,b :: l ∉ {h | ct2 s ℓ h}:=fun b hb=>h (B9.M8.1 hb).1
  simp only [A23 (this _),cs9.O7]
  exact cs9.F3 _ _
lemma bx5 (c:A8→ ℝ):∀ N:ℕ,
  ex N (cs9.X6 0 c)=∑ j∈ Finset.range N,A9 j [] c
 | 0=>by simp [ex,cs9.X6]
 | N+1=>by
   rw [B03,← bx5 c N,ex,cs9.ae4,ex,← cs9.C9]
   refine cs9.D4 fun l _=>?_
   simp only [cs9.ac2 (A33 _),cs9.O7];ring
lemma bn8 (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (h:A8) :
  ((cs9.stp (E3 n s ℓ θ) 0 h).length:ℝ) ≤
   cs9.X6 0 (Set.indicator {h | ct2 s ℓ h} fun _=>1) h:=by
 have h1:=cs9.bl4 (T:=E3 n s ℓ θ) (m:=0) (fun _=>1) h
 rw [cs9.at5,A82,C22] at h1
 rw [← h1]
 refine cs9.cf8 (fun k=>?_) h
 split_ifs with hk
 ·have:ct2 s ℓ k:=(B9.W0.1 (hk k A06 (A33 _))).2
  rw [A15 (by exact this)]
 ·exact cs9.F3 _ _
lemma bq7 (K n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) :
  vE K n s ℓ θ (fun z=>(z.length:ℝ))≤ ∑ j∈ Finset.range (hz K n),al s ℓ j :=
 (B9.af0 fun h _=>bn8 n s ℓ θ h).trans (bx5 _ _).le
lemma ci2 {a:ℕ→ ℝ} {C:ℝ} {m:ℕ} (h0:a 0≤1) (hC:0≤ C)
  (h:∀ j,1≤ j→ j≤ m→ a j≤ C/√j) :
  ∀ k≤ m,∑ j∈ Finset.range (k+1),a j≤1+2*C*√k:=by
 intro k hk
 induction k with
 | zero=>simpa using h0
 | succ k ih =>
  rw [B03]
  have h1:=ih (by omega)
  have h2:=h (k+1) (by omega) hk
  have hx:=A66 (k:ℝ)
  have hy:0 < √((k+1:ℕ):ℝ):=B14.2 (by positivity)
  have hx2:=A78 (show (0:ℝ)≤ k by positivity)
  have hy2:=A78 (show (0:ℝ)≤((k+1:ℕ):ℝ) by positivity)
  set x:=√(k:ℝ)
  set y:=√((k+1:ℕ):ℝ)
  push_cast at hy2
  have h3:1/y≤2*(y-x):=by
   rw [A17 hy];nlinarith [A35 (y-x)]
  have h4:C/y≤ C*(2*(y-x)):=by
   rw [div_eq_mul_one_div];exact A00 h3 hC
  linarith
lemma ci9 {a:ℕ→ ℝ} (ha:Antitone a) (h0:∀ j,0≤ a j) (m N:ℕ) :
  ∑ j∈ Finset.range N,a j≤ ∑ j∈ Finset.range (m+1),a j+N*a m:=by
 induction N with
 | zero=>simpa using B10 fun j _=>h0 j
 | succ N ih =>
  by_cases hN:N+1≤ m+1
  ·have:=B19 (Finset.range_mono hN)
    (f:=a) fun j _ _=>h0 j
   have:=A13 (A04 (α:=ℝ) (N+1)) (h0 m)
   linarith
  ·rw [B03];push_cast
   linarith [ha (show m≤ N by omega)]
structure P3 (n:ℕ) (b:ℝ):Prop where
 n1:(n:ℝ)=b^3
 p13:(n:ℝ)^(1/3:ℝ)=b
 p23:(n:ℝ)^(2/3:ℝ)=b^2
 p43:(n:ℝ)^(4/3:ℝ)=b^4
 m13:(n:ℝ)^(-(1/3):ℝ)=b⁻¹
lemma p3 (n:ℕ):P3 n ((n:ℝ)^(1/3:ℝ)) where
 n1:=(K3.rt3 n).symm
 p13:=rfl
 p23:=K3.rt2 n
 p43:=K3.rt4 n
 m13:=K3.cb7 n
def High (s:cs8) (ℓ:Bool) (H:ℝ):Set A8 :=
 {h | ∃ u,u <:+ h∧ ct2 s ℓ u∧ H≤ ld ℓ (run s u)}
lemma tails (hS:ah9) (K:ℕ) (hK:1≤ K) (κ k:ℝ) (hκ:0 < κ) (hk:0 < k) :
  ∃ D:ℝ,0 < D∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool) (b:ℝ),N≤ n→ Early κ n s →
   0≤ ld ℓ s→ ld ℓ s≤ n→ P3 n b →
   1≤ b∧ al s ℓ (hz K n)≤ D*b⁻¹ ∧
   (∀ θ,vE K n s ℓ θ (fun z=>(z.length:ℝ))≤ D*b) ∧
   cs9.pr (hz K n) [] (High s ℓ (k*b^4))≤ D*b⁻¹:=by
 obtain ⟨C₀,γ,hγ,N₁,H⟩:=hS κ hκ
 set C:=max C₀ 1 with hC
 have hC1:1≤ C:=A03 _ _
 set e:=min 1 (k/γ) with he
 have he0:0 < e:=by positivity
 have he1:e≤1:=A80 _ _
 have heγ:γ*e≤ k:=by
  have:=A00 (A69 1 (k/γ)) hγ.le
  rwa [mul_div_cancel₀ _ hγ.ne'] at this
 obtain ⟨N₂,hN₂⟩:=K3.az8 (2/e)
 refine ⟨1+2*C+(K+1)*(2*C/e)+2*C/e,by positivity,max N₁ N₂,
  fun n s ℓ b hn hs h0 h1 hb=>?_⟩
 have hb2:2/e≤ b:=by
  have:=hN₂ n (A14 hn);rwa [K3.rt,hb.p13] at this
 have heb:2≤ e*b:=by rw [A17 he0] at hb2;linarith
 have hb1:1≤ b:=by nlinarith
 have hb0:0 < b:=by linarith
 set m:=⌊(e*b)^2⌋₊ with hm
 have hm1:(m:ℝ)≤(e*b)^2:=B21 (by positivity)
 have hm2:(e*b)^2 < m+1:=A77 _
 have hm3:(e*b/2)^2≤ m:=by nlinarith
 have hm4:1≤ m:=B92 (by push_cast;nlinarith)
 have hebb:(e*b)^2≤ b^2:=by
  apply A73 (by positivity);nlinarith
 have hsq1:√(m:ℝ)≤ e*b:=B78.2 ⟨by positivity,hm1⟩
 have hsq2:e*b/2≤ √(m:ℝ):=A62 hm3
 obtain ⟨H,-⟩:=H n s ℓ 1 (A22 hn) hs A12 h0 (by linarith)
 rw [hb.p23] at H
 have hA:∀ j:ℕ,1≤ j→(j:ℝ)≤ b^2→ cs9.pr j [] {h | ct2 s ℓ h ∨
   ∃ t,t <:+ h∧ ct2 s ℓ t∧ γ*n*√j≤ ld ℓ (run s t)}≤ C/√j:=fun j hj hj' =>
  (H j hj hj').trans (by rw [A74];gcongr;exact A07 _ _)
 have hal:∀ j,1≤ j→ j≤ m→ al s ℓ j≤ C/√j:=fun j hj hj' =>
  (cs9.ad3 fun l _ hl=>Or.inl hl).trans
   (hA j hj ((Nat.cast_le.2 hj').trans (hm1.trans hebb)))
 have hCm:C/√m≤2*C/e*b⁻¹:=by
  calc C/√m≤ C/(e*b/2):=by gcongr
   _=_:=by field_simp
 have halm:=(hal m hm4 A12).trans hCm
 have hzl:=B9.ac9 K n
 have hzg:=B9.be9 K n
 rw [hb.p23] at hzl hzg
 have hK':(1:ℝ)≤ K:=by exact_mod_cast hK
 have hmz:m≤ hz K n:=by
  have:(m:ℝ)≤ hz K n:=by nlinarith
  exact_mod_cast this
 have hbi:0 < b⁻¹:=by positivity
 have hq:0<2*C/e:=by positivity
 refine ⟨hb1,?_,fun θ=>?_,?_⟩
 ·refine ((bx9 s ℓ hmz).trans halm).trans ?_
  gcongr;nlinarith
 ·refine (bq7 K n s ℓ θ).trans ((ci9 (bx9 s ℓ) (bl3 s ℓ) m _).trans ?_)
  have e1:=ci2 (cs9.aj9 _ _ _) (by linarith) hal m A12
  have e2:(hz K n:ℝ)*al s ℓ m≤((K+1)*b^2)*(2*C/e*b⁻¹):=by
   apply A76 _ halm (bl3 _ _ _) (by positivity);nlinarith
  have e3:((K+1)*b^2)*(2*C/e*b⁻¹)=(K+1)*(2*C/e)*b:=by
   field_simp
  have e4:2*C*√m≤2*C*b:=by gcongr;nlinarith
  nlinarith
 ·have h2:=cs9.O1 m (hz K n-m) [] (Set.indicator {h | ct2 s ℓ h ∨
   ∃ t,t <:+ h∧ ct2 s ℓ t∧ γ*n*√m≤ ld ℓ (run s t)} fun _=>1)
  rw [Nat.add_sub_cancel' hmz] at h2
  have h3:cs9.pr (hz K n) [] (High s ℓ (k*b^4))≤ C/√m:=by
   refine A19 ?_ (hA m hm4 (hm1.trans hebb))
   refine A19 ?_ h2.le
   refine cs9.C5 fun l _=>?_
   by_cases hl:l ++ []∈ High s ℓ (k*b^4)
   ·rw [A15 hl,A15]
    obtain ⟨u,hu,ha,hH⟩:=hl
    rcases A46 hu (A89 (hz K n-m) (l ++ [])) with h | h
    ·refine Or.inr ⟨u,h,ha,A19 ?_ hH⟩
     calc γ*n*√m≤ γ*n*(e*b):=by gcongr
      _=γ*e*b^4:=by rw [hb.n1];ring
      _≤ _:=by gcongr
    ·exact Or.inl (B9.al7 ha h)
   ·rw [A23 hl];exact cs9.F3 _ _
  refine (h3.trans hCm).trans (A01 ?_ hbi.le)
  have:0≤(K+1)*(2*C/e):=by positivity
  linarith
lemma aw3 {n:ℕ} {s:cs8} {ℓ:Bool} {κ H E:ℝ} {L:ℕ} (h0:0≤ ld ℓ s)
  (hc:∀ s':cs8,Early κ n s'→ ∀ b,|((run s' [b]).lead:ℝ)| ≤ H →
   Early κ n (run s' [b]) → |(ct3 s' b:ℝ)-mid n| ≤ E)
  (hE:∀ t:A8,t.length≤ L→ Early κ n (run s t)) :
  ∀ t:A8,t.length≤ L→ ct2 s ℓ t→(∀ u,u <:+ t→ ct2 s ℓ u→ ld ℓ (run s u) < H) →
   |B9.dev n s ℓ t| ≤ E*t.length
 | [],_,_,_=>by simp [B9.dev]
 | b :: t,hl,ha,hH=>by
   have hl':t.length≤ L:=by rw [A02] at hl;omega
   have ih:=aw3 h0 hc hE t hl' (B9.M8.1 ha).1
    fun u hu=>hH u (hu.trans (A10 b t))
   have h1:=hc (run s t) (hE t hl') b (by
    change |((run s (b :: t)).lead:ℝ)| ≤ H
    rw [← ae2.cg1 ℓ,A34 (B9.E0 h0 ha)]
    exact (hH _ A06 ha).le) (hE _ hl)
   rw [B9.dev,A02]
   refine (B62 _ _).trans ?_
   rw [C14,show |(if b=ℓ then (1:ℝ) else -1)| = 1 by split_ifs <;> simp,A82]
   have : |(used s (b :: t):ℝ)-mid n| ≤ E:=h1
   push_cast;linarith
lemma br3 (n:ℕ):(n:ℝ)/2≤ mid n:=by
 have h:n≤2*mid n:=by unfold mid;omega
 have:(n:ℝ)≤2*mid n:=by exact_mod_cast h
 linarith
end F7
lemma bv0 (hM:X4) (hS:ah9):bf9:=by
 intro K κ hK hκ
 obtain ⟨k₁,η,E₀,hk,hη,hη',N₁,H⟩:=hM (κ+(K+1)) (by positivity)
 obtain ⟨D,hD,N₂,HT⟩:=F7.tails hS K hK κ (2*k₁) hκ (by linarith)
 obtain ⟨N₃,hN₃,HR⟩:=B9.room K κ
 set E:=max E₀ 0 with hE
 have hE0:0≤ E:=A03 _ _
 set F:=30*((K+1)*D) with hF
 have hF0:0 < F:=by positivity
 refine ⟨3+2*E*D+F+2*D,by positivity,max N₁ (max N₂ N₃),
  fun n s ℓ θ hn hs hst h0 h1=>?_⟩
 have hn1:=A22 hn
 have hn2:=A22 (A14 hn)
 have hn3:=A14 (A14 hn)
 have hb:=F7.p3 n
 set b:=(n:ℝ)^(1/3:ℝ)
 obtain ⟨hb1,ht1,ht2,ht3⟩:=HT n s ℓ b hn2 hs h0 h1 hb
 have hb0:0 < b:=by linarith
 have hcard:=(HR n s hn3 hs).2.2
 have hzl:=B9.ac9 K n
 rw [hb.p23] at hzl
 have hlen:=ht2 θ
 have hED:0≤ E*D:=by positivity
 have hfour:vE K n s ℓ θ (fun z=>wv ℓ z^4)≤ F*b^3:=by
  refine B9.ca5.trans ?_
  have:vE K n s ℓ θ (fun z=>(z.length:ℝ)^2)≤ hz K n*(D*b):=by
   refine A19 (B9.F5 (g:=fun z=>hz K n*(z.length:ℝ)) fun z hv=>?_) ?_
   ·have:(z.length:ℝ)≤ hz K n:=by exact_mod_cast hv.len
    rw [sq];gcongr
   ·rw [B9.K6];gcongr
  have h2:(hz K n:ℝ)*(D*b)≤((K+1)*b^2)*(D*b):=by gcongr;nlinarith
  rw [hF];nlinarith
 rw [hb.m13,hb.n1]
 refine ⟨hlen.trans (by gcongr;nlinarith),?_,?_,?_,hfour.trans (by gcongr;nlinarith)⟩
 ·have:vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then 1 else 0) ≤
    F7.al s ℓ (hz K n):=by
   refine B9.af0 fun h hh=>?_
   split_ifs with ho
   ·have hv:=B9.ai3 n s ℓ θ h
    have:cs9.stp (E3 n s ℓ θ) 0 h=h :=
     (cs9.I7 _ _ _).eq_of_length (hv.aj6 ho)
    rw [A15]
    rw [← this];exact ho.2
   ·exact cs9.F3 _ _
  refine (this.trans ht1).trans ?_
  gcongr;nlinarith
 ·
  have key:vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0) ≤
    vE K n s ℓ θ (fun z=>3+2*E*b⁻¹*z.length+(b^3)⁻¹*wv ℓ z^4) +
     b*cs9.pr (hz K n) [] (F7.High s ℓ (2*k₁*b^4)):=by
   rw [vE,vE,ex,ex,cs9.pr,← cs9.B7,← cs9.C9]
   refine cs9.C5 fun h hh=>?_
   rw [A31]
   have hv:=B9.ai3 n s ℓ θ h
   have hsuf:=cs9.I7 (E3 n s ℓ θ) 0 h
   set z:=cs9.stp (E3 n s ℓ θ) 0 h
   have hp1:0≤2*E*b⁻¹*z.length:=by positivity
   have hp2:0≤(b^3)⁻¹*wv ℓ z^4 :=
    A13 (by positivity) ((by decide:Even 4).pow_nonneg _)
   by_cases hbad:h∈ F7.High s ℓ (2*k₁*b^4)
   ·rw [A15 hbad]
    have : |wv ℓ z| ≤ (b^3)⁻¹*wv ℓ z^4+b:=by
     have e4:wv ℓ z^4 = |wv ℓ z| ^ 4:=((by decide:Even 4).pow_abs _).symm
     rw [e4]
     have hx:=A29 (wv ℓ z)
     set x := |wv ℓ z|
     rcases A52 x b with h | h
     ·have:0≤(b^3)⁻¹*x^4:=by positivity
      linarith
     ·have h3:b^3≤ x^3:=by gcongr
      have:x≤(b^3)⁻¹*x^4:=by
       rw [C00,A18 (by positivity)]
       calc x*b^3≤ x*x^3:=by gcongr
        _=_:=by ring
      linarith
    refine B38 ?_ (by positivity)
    linarith [C12 (wv ℓ z),B64 (wv ℓ z)]
   ·rw [A23 hbad,A85,A70]
    refine B38 ?_ (by positivity)
    rcases hz':z with _ | ⟨c,t⟩
    ·simp [wv]
    rw [hz'] at hv hsuf hp2
    have hat:=hv.bi6
    have htl:t.length+1≤ hz K n:=by
     have:=hsuf.length_le;rw [A02,hh] at this;exact this
    have hts:t <:+ h:=(A10 c t).trans hsuf
    have hd:=F7.aw3 (n:=n) (κ:=κ+(K+1)) (H:=2*k₁*b^4)
     (E:=E*b^2) (L:=hz K n) h0 (fun s' hs' c hc hs''=>by
      obtain ⟨-,h3⟩:=H n s' hn1 hs'
      obtain ⟨h4,-⟩:=H n (run s' [c]) hn1 hs''
      rw [hb.p43] at h4
      refine ((h3 c).1 (h4 hc)).trans ?_
      rw [hb.p23];gcongr;exact A07 _ _)
     (fun t ht=>B9.T9 (hN₃.trans hn3) hs (by omega) ht) t (by omega) hat
     fun u hu ha=>B09.1 fun hc=>hbad ⟨u,hu.trans hts,ha,hc⟩
    have hl:=B9.at8 n s ℓ t
    have hp:=B9.E0 h0 hat
    have hd':=(A44.1 hd).2
    have hmid:=F7.br3 n
    have hw:-wv ℓ t≤2+2*E*b⁻¹*t.length:=by
     by_contra hcon
     rw [B09] at hcon
     have hx:0≤2+2*E*b⁻¹*t.length:=by positivity
     have h5:(n:ℝ)/2*(2+2*E*b⁻¹*t.length) < mid n*-wv ℓ t:=by
      have hn0:(0:ℝ) < n:=by rw [hb.n1];positivity
      calc _<(n:ℝ)/2*-wv ℓ t:=by gcongr
       _≤ _:=by gcongr;linarith
     have h6:(n:ℝ)/2*(2+2*E*b⁻¹*t.length)=n+E*b^2*t.length:=by
      rw [hb.n1];field_simp
     linarith
    have h7:-wv ℓ (c :: t)≤ -wv ℓ t+1:=by
     rw [B9.ah7];split_ifs <;> linarith
    have h8:2*E*b⁻¹*t.length≤2*E*b⁻¹*(c :: t).length:=by
     gcongr;simp
    linarith
  refine key.trans ?_
  rw [B9.Q7,B9.Q7,B9.M6,B9.K6,
   B9.K6]
  have e1:2*E*b⁻¹*vE K n s ℓ θ (fun z=>(z.length:ℝ))≤2*E*D:=by
   calc _≤2*E*b⁻¹*(D*b):=by gcongr
    _=_:=by field_simp
  have e2:(b^3)⁻¹*vE K n s ℓ θ (fun z=>wv ℓ z^4)≤ F:=by
   calc _≤(b^3)⁻¹*(F*b^3):=by gcongr
    _=_:=by field_simp
  have e3:b*cs9.pr (hz K n) [] (F7.High s ℓ (2*k₁*b^4))≤ D:=by
   calc _≤ b*(D*b⁻¹):=by gcongr
    _=_:=by field_simp
  linarith
 ·have:vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0^2)≤ vE K n s ℓ θ (fun z=>wv ℓ z^2) :=
   B9.F5 fun z _=>by
    rcases A52 0 (wv ℓ z) with h | h
    ·rw [B07 (by linarith)];simpa using A35 (wv ℓ z)
    ·rw [A91 (by linarith),neg_sq]
  rw [B9.ck9] at this
  refine (this.trans hlen).trans ?_
  gcongr;nlinarith
lemma br2:bf9:=bv0 middle short
namespace F7
structure P12 (n:ℕ) (c:ℝ):Prop where
 n1:(n:ℝ)=c^12
 cq9:(n:ℝ)^(1/12:ℝ)=c
 p16:(n:ℝ)^(1/6:ℝ)=c^2
 p23:(n:ℝ)^(2/3:ℝ)=c^8
 p43:(n:ℝ)^(4/3:ℝ)=c^16
 m13:(n:ℝ)^(-(1/3):ℝ)=(c^4)⁻¹
 hh:hh n=(c^3)⁻¹
 p65:1≤ n→ c^14≤(n:ℝ)^(6/5:ℝ)
lemma p12 (n:ℕ):P12 n ((n:ℝ)^(1/12:ℝ)):=by
 have hn:(0:ℝ)≤ n:=A04 n
 have e:∀ k:ℕ,((n:ℝ)^(1/12:ℝ))^k=(n:ℝ)^((k:ℝ)/12):=fun k=>by
  rw [← A16,← A25 hn];congr 1;ring
 refine ⟨?_,rfl,?_,?_,?_,?_,?_,fun h1=>?_⟩
 ·rw [e];norm_num
 ·rw [e];norm_num
 ·rw [e];norm_num
 ·rw [e];norm_num
 ·rw [e,A51 hn];norm_num
 ·rw [e,TwoBasket.hh,A51 hn];norm_num
 ·rw [e];exact A32 (by exact_mod_cast h1) (by norm_num)
def bd0 (s:cs8) (ℓ:Bool) (M:ℝ) (k:A8):ℝ :=
 if ct2 s ℓ k.tail∧ ld ℓ (run s k.tail)≤ M then 1 else 0
lemma be5 (s:cs8) (ℓ:Bool) (M:ℝ) (t:A8):∀ l:A8,
  cs9.U4 t.length (bd0 s ℓ M) (l ++ t) =
   if ct2 s ℓ t then B6 (run s t) ℓ M l else 0
 | []=>by simp [cs9.al9,B6]
 | b :: l=>by
   rw [A28,cs9.ao7 (by simp),be5 s ℓ M t l,bd0,List.tail_cons,
    K3.ac4,ct0.H7]
   by_cases h:ct2 s ℓ t
   ·simp only [h,true_and,if_true,B6];ring
   ·simp [h]
lemma cn8 {s:cs8} {ℓ:Bool} {M B μ:ℝ} {N:ℕ} (hB:0≤ B) (h0:0≤ μ) (h1:μ≤1)
  (h4:4*μ*B≤1)
  (H:∀ t:A8,t.length≤ N→ ct2 s ℓ t→ ex (N-t.length) (B6 (run s t) ℓ M)≤ B) :
  ex N (fun h=>Real.exp (μ*B6 s ℓ M h))≤1+4*μ*ex N (B6 s ℓ M):=by
 have hF:cs9.as9 (bd0 s ℓ M) B N []:=fun l hl=>by
  rw [A31,ct0.X7]
  simp only [be5]
  by_cases ha:ct2 s ℓ l
  ·simpa only [ha,if_true] using H l hl ha
  ·simpa only [ha,if_false,ex,OMA.B8.C8] using hB
 have e:∀ h,cs9.U4 0 (bd0 s ℓ M) h=B6 s ℓ M h:=fun h=>by
  simpa [B9.ac5,run] using be5 s ℓ M [] h
 have:=cs9.bv5 (B:=1) (fun k=>by unfold bd0;split_ifs <;> norm_num)
  (fun k=>by unfold bd0;split_ifs <;> norm_num) h0 (by linarith) h4 hF
 have e':cs9.U4 0 (bd0 s ℓ M)=B6 s ℓ M:=funext e
 simpa only [A53,e',ex] using this
lemma by1 {n:ℕ} {s:cs8} {ℓ:Bool} {M:ℝ}:∀ z:A8,
  (∀ t,ℓ :: t <:+ z→ used s (ℓ :: t) < mid n→ ct2 s ℓ t∧ ld ℓ (run s t)≤ M) →
   I8 n s ℓ z≤ B6 s ℓ M z
 | [],_=>A12
 | b :: t,H=>by
   have ih:=by1 t fun u hu=>H u (hu.trans (A10 b t))
   rw [I8,B6]
   refine A37 ih ?_
   by_cases h:b=ℓ∧ used s (b :: t) < mid n
   ·obtain ⟨rfl,h⟩:=h
    rw [A09 ⟨rfl,h⟩,A09 (H t A06 h)]
   ·rw [A08 h];split_ifs <;> norm_num
lemma ay1 {n:ℕ} {s:cs8} {ℓ:Bool}:∀ z:A8,
  (∀ t,ℓ :: t <:+ z→ ¬ used s (ℓ :: t) < mid n)→ I8 n s ℓ z=0
 | [],_=>rfl
 | b :: t,H=>by
   rw [I8,ay1 t fun u hu=>H u (hu.trans (A10 b t)),A08,A70]
   rintro ⟨rfl,h⟩;exact H t A06 h
lemma bf0 (ℓ:Bool) (s:cs8) (t:A8):ld ℓ (run s t)≤ ld ℓ (run s (ℓ :: t)):=by
 rw [B9.W2,A09 rfl]
 have:(0:ℝ)≤ used s (ℓ :: t):=A04 _
 linarith
end F7
lemma cf4 (hL : bn1) (hA : bu3):bu4:=by
  intro K κ hK hκ
  obtain ⟨C₀,γ,hγ,N₁,H1⟩:=hL (κ+(K+1)) (by positivity)
  obtain ⟨A,γA,hA0,hγA,N₂,H2⟩:=hA (κ+(K+1)) (by positivity)
  obtain ⟨N₃,hN₃,HR⟩:=B9.room K κ
  set C:=max C₀ 0 with hC
  have hC0:0≤ C:=A03 _ _
  set G:=(1+C)/γ+1 with hG
  have hG1 : 1 ≤ G := by rw [hG];have:0≤(1+C)/γ:=by positivity
                         linarith
  have hG0:0 < G:=by linarith
  obtain ⟨N₄,hN₄⟩:=K3.ar9 (a:=1/12) (by norm_num) (G+G/γA+1)
  refine ⟨4*A*G^2+4*A*G+1,by positivity,max (max N₁ N₂) (max N₃ N₄),
    fun n s ℓ μ hn hs hst h0 h1 hμ hμ1=>?_⟩
  have hn1:=A22 (A22 hn)
  have hn2:=A14 (A22 hn)
  have hn3:=A22 (A14 hn)
  have hc:=hN₄ n (A14 (A14 hn))
  have hp:=F7.p12 n
  rw [hp.p16] at hμ1
  rw [hp.cq9]
  set c:=(n:ℝ)^(1/12:ℝ)
  have hGA:0 < G/γA:=by positivity
  have hc1:1≤ c:=by linarith
  have hc0:0 < c:=by linarith
  have hcard:=(HR n s hn3 hs).2.2
  have hn0:(0:ℝ) < n:=by rw [hp.n1];positivity
  have hMn:G*c^13/n=G*c:=by rw [hp.n1];field_simp
  have hM1:(n:ℝ)≤ G*c^13:=by
    rw [hp.n1]
    calc c^12=1*c^12*1:=by ring
      _≤ G*c^12*c:=by gcongr
      _=_:=by ring
  have hM2:G*c^13≤ γA*(n:ℝ)^(4/3:ℝ):=by
    rw [hp.p43]
    have:G≤ γA*c:=by
      have:G/γA≤ c:=by linarith
      rw [A17 hγA] at this;linarith
    calc G*c^13≤ γA*c*c^13*1:=by rw [A74];gcongr
      _≤ γA*c*c^13*c^2:=by gcongr;exact A27 hc1
      _=_:=by ring
  have hzl:=B9.ac9 K n
  have h23:1≤(n:ℝ)^(2/3:ℝ):=by rw [hp.p23];exact A27 hc1
  have hzm:(hz K n:ℝ)≤(κ+(K+1))*(n:ℝ)^(2/3:ℝ):=by nlinarith
  have hE:∀ t:A8,t.length≤ hz K n→ Early (κ+(K+1)) n (run s t):=fun t ht =>
    B9.T9 (hN₃.trans hn3) hs (by omega) ht
  have hfut:∀ t:A8,t.length≤ hz K n→ ct2 s ℓ t →
      ex (hz K n-t.length) (B6 (run s t) ℓ (G*c^13))≤ A*(G*c)^2:=fun t ht ha=>by
    have hm:((hz K n-t.length:ℕ):ℝ)≤ hz K n:=by exact_mod_cast Nat.sub_le _ _
    have:=(H2 n (hz K n-t.length) (run s t) ℓ (G*c^13) hn2 (hE t ht) (hm.trans hzm) hM1 hM2
      (B9.E0 h0 ha)).2.1
    rwa [hMn] at this
  have hstart:ex (hz K n) (B6 s ℓ (G*c^13))≤ A*(G*c):=by
    have:=(H2 n (hz K n) s ℓ (G*c^13) hn2 (hE [] (A33 _)) hzm hM1 hM2 h0).1
      (by linarith)
    rwa [hMn] at this
  have hc2:1≤ c^2:=A27 hc1
  have hAG:0 < A*G:=by positivity
  have hAG2:0 < A*G^2:=by positivity
  have hμc:0≤ μ*c^2:=by positivity
  have hsup:4*μ*(A*(G*c)^2)≤1:=by
    have:0≤ μ*c^2*(4*A*G+1):=by positivity
    nlinarith
  have hμ2:μ≤1:=by
    have:0≤ μ*c^2*(4*A*G^2+4*A*G):=by positivity
    nlinarith
  have key:=F7.cn8 (by positivity) hμ hμ2 hsup hfut
  have hpt:vE K n s ℓ (hh n)
      (fun z=>if spent n s (hh n) z then 1 else Real.exp (μ*I8 n s ℓ z)) ≤
      ex (hz K n) (fun h=>Real.exp (μ*B6 s ℓ (G*c^13) h)):=by
    refine B9.af0 fun h hh'=>?_
    have hv:=B9.ai3 n s ℓ (hh n) h
    have hsuf:=cs9.I7 (E3 n s ℓ (hh n)) 0 h
    rw [hh'] at hv
    set z:=cs9.stp (E3 n s ℓ (hh n)) 0 h
    split_ifs with hsp
    · exact B55 (A13 hμ (K3.R6 _ _ _ _))
    refine A60.2 (A00 ?_ hμ)
    refine A19 (F7.by1 z fun t ht hu=>?_) (K3.V0 hsuf)
    have hlen:(ℓ :: t).length≤ hz K n:=ht.length_le.trans hv.len
    have hat:ct2 s ℓ t:=(hv.before t ((A10 ℓ t).trans ht) fun he=>by
      have:=ht.length_le;rw [he,A02] at this;omega).2
    refine ⟨hat,(F7.bf0 ℓ s t).trans ?_⟩
    have hof:=hv.be4 hsp ht (by simp) hu
    have hle:0≤ ld ℓ (run s (ℓ :: t)) :=
      (B9.E0 h0 hat).trans (F7.bf0 ℓ s t)
    have hed:=H1 n (run s (ℓ :: t)) ℓ hn1 (hE _ hlen) hle
    rw [B9.an2,hp.hh] at hof
    rw [hp.p43,hp.m13] at hed
    set d:=ld ℓ (run s (ℓ :: t))
    by_contra hcon
    rw [B09] at hcon
    have hi3:0<(c^3)⁻¹:=by positivity
    have e1:G*(c^3)⁻¹≤ d/c^16:=by
      rw [A18 (by positivity)]
      calc G*(c^3)⁻¹*c^16=G*c^13:=by field_simp
        _≤ d:=hcon.le
    have e2:G*(c^3)⁻¹≤1:=by
      rw [← A83,B26 (by positivity)]
      calc G≤ c:=by linarith
        _=c*1:=(A74 c).symm
        _≤ c*c^2:=by gcongr
        _=_:=by ring
    have e3:=A00 (le_min e2 e1) hγ.le
    have e4:γ*(G*(c^3)⁻¹)=(1+C+γ)*(c^3)⁻¹:=by rw [hG];field_simp
    have e5:C₀*(c^4)⁻¹≤ C*(c^3)⁻¹:=by
      have:(c^4)⁻¹≤(c^3)⁻¹:=by gcongr;norm_num
      exact A76 (A07 _ _) this (by positivity) hC0
    have e6:0 < γ*(c^3)⁻¹:=by positivity
    have e7:(1+C+γ)*(c^3)⁻¹=(c^3)⁻¹+C*(c^3)⁻¹+γ*(c^3)⁻¹:=by ring
    linarith only [e3,e4,e5,e6,e7,hed,hof]
  refine (hpt.trans key).trans ?_
  have g1:4*μ*ex (hz K n) (B6 s ℓ (G*c^13))≤4*μ*(A*(G*c)):=by gcongr
  have g2:0≤(4*A*G^2+1)*(μ*c):=by positivity
  have g3:(4*A*G^2+4*A*G+1)*μ*c =
      4*μ*(A*(G*c))+(4*A*G^2+1)*(μ*c):=by ring
  linarith only [g1,g2,g3]
lemma cq5:bu4:=cf4 (bj9 middle short) (smallA middle)
namespace F7
lemma ca1 {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x)≤1-x+x^2:=by
  rw [B90,inv_le_iff_one_le_mul₀ (A26 x)]
  have h1:=A94 x
  have h2:0≤1-x+x^2:=by nlinarith [A35 (x-1)]
  calc (1 : ℝ) ≤ 1 + x ^ 3 := by have:0≤ x^3:=by positivity
                                 linarith
    _=(1-x+x^2)*(x+1):=by ring
    _≤ _:=by gcongr
lemma ae9 {n:ℕ} {s:cs8} {ℓ:Bool} {M:ℝ} {z:A8}:∀ h:A8,
  (∀ t,(!ℓ) :: t <:+ h→ ct2 s ℓ ((!ℓ) :: t)→ ld ℓ (run s t) < M →
   (!ℓ) :: t <:+ z∧ mid n < used s ((!ℓ) :: t))→ z <:+ h →
   D6 s ℓ M h≤ ab7 n s ℓ z
 | [],_,hz=>by rw [A72.1 hz];exact A12
 | b :: t,H,hz=>by
   have H':∀ u,(!ℓ) :: u <:+ t→ ct2 s ℓ ((!ℓ) :: u)→ ld ℓ (run s u) < M →
     (!ℓ) :: u <:+ z∧ mid n < used s ((!ℓ) :: u) :=
    fun u hu=>H u (hu.trans (A10 b t))
   rw [D6]
   rcases A48.1 hz with rfl | hz'
   ·have ih:=ae9 (z:=t) t (fun u hu h1 h2=>⟨hu,(H' u hu h1 h2).2⟩)
     A06
    rw [ab7]
    refine A37 ih ?_
    by_cases h:b=!ℓ∧ ct2 s ℓ (b :: t)∧ ∀ u,u <:+ t→ ld ℓ (run s u) < M
    ·obtain ⟨rfl,h1,h2⟩:=h
     rw [A09 ⟨rfl,h1,h2⟩,
      A09 ⟨rfl,(H t A06 h1 (h2 t A06)).2⟩]
    ·rw [A08 h];split_ifs <;> norm_num
   ·have ih:=ae9 t H' hz'
    rw [A08,A70]
    ·exact ih
    ·rintro ⟨rfl,h1,h2⟩
     have h3:=(H t A06 h1 (h2 t A06)).1.length_le
     have h4:=hz'.length_le
     rw [A02] at h3;omega
end F7
lemma cf6 (hS:ah9) (hB:bs9):bu2:=by
 intro K κ lam hK hκ hlam hlam1
 have hκ1:(1:ℝ)≤ κ+(K+1):=by
  have:(0:ℝ)≤ K:=A04 K
  linarith
 obtain ⟨C₀,γ₀,-,N₁,H1⟩:=hS (κ+(K+1)) (by positivity)
 obtain ⟨B₀,γB,A,hγB,N₂,H2⟩:=hB (κ+(K+1)) hκ1
 obtain ⟨N₃,hN₃,HR⟩:=B9.room K κ
 set C:=max C₀ 1 with hC
 have hC1:1≤ C:=A03 _ _
 set B:=max B₀ 1 with hBdef
 have hB1:1≤ B:=A03 _ _
 set g:=lam/C with hg
 have hg0:0 < g:=by positivity
 have hg1:g≤1:=by rw [hg,B26 (by positivity)];linarith
 obtain ⟨N₄,hN₄⟩:=K3.ar9 (a:=1/12) (by norm_num) (1/g + |A| / g+1)
 set γ:=min (γB*g/2) (γB/(2*B*g^2)) with hγ
 refine ⟨γ,by positivity,max (max N₁ N₂) (max N₃ N₄),fun n s ℓ μ hn hs hst h0 h1=>?_⟩
 have hn1:=A22 (A22 hn)
 have hn2:=A14 (A22 hn)
 have hn3:=A22 (A14 hn)
 have hc:=hN₄ n (A14 (A14 hn))
 have hcard:=(HR n s hn3 hs).2.2
 have hp:=F7.p12 n
 rw [hp.p16,hp.cq9]
 set c:=(n:ℝ)^(1/12:ℝ)
 have hga:0<1/g:=by positivity
 have hgA:0 ≤ |A| / g:=by positivity
 have hc1:1≤ c:=by linarith
 have hc0:0 < c:=by linarith
 have hθ:0 < hh n:=by rw [hp.hh];positivity
 constructor
 ·intro h hl hsp
  have hv:=B9.ai3 n s ℓ (-lam*hh n) h
  refine F7.ay1 _ fun t ht hu=>?_
  have h2:=hv.be4 hsp ht (by simp) hu
  have h3:=hv.R8 hst h0 (by omega) ht
  nlinarith
 intro hμ hμ1
 have hn0:(0:ℝ) < n:=by rw [hp.n1];positivity
 have hMn:g*c^13/n=g*c:=by rw [hp.n1];field_simp
 have hgc:1≤ g*c:=by
  have:1/g≤ c:=by linarith
  rw [A17 hg0] at this;linarith
 have hAc:A≤ g*c:=by
  have : |A| / g≤ c:=by linarith
  rw [A17 hg0] at this;linarith [A30 A]
 have hM1:A*n≤ g*c^13:=by
  rw [hp.n1]
  calc A*c^12≤ g*c*c^12:=by gcongr
   _=_:=by ring
 have hM2:g*c^13≤(n:ℝ)^(6/5:ℝ):=by
  refine A19 ?_ (hp.p65 (hN₃.trans hn3))
  calc g*c^13≤ c*c^13:=by gcongr;linarith
   _=_:=by ring
 have hzl:=B9.ac9 K n
 have hzg:=B9.be9 K n
 have h23:1≤(n:ℝ)^(2/3:ℝ):=by rw [hp.p23];exact A27 hc1
 have hK':(1:ℝ)≤ K:=by exact_mod_cast hK
 have hzm:(hz K n:ℝ)≤(κ+(K+1))*(n:ℝ)^(2/3:ℝ):=by nlinarith
 have hzm':(n:ℝ)^(2/3:ℝ)≤ hz K n:=by nlinarith
 have hE:∀ t:A8,t.length≤ hz K n→ Early (κ+(K+1)) n (run s t):=fun t ht =>
  B9.T9 (hN₃.trans hn3) hs (by omega) ht
 obtain ⟨m1,m2⟩:=H2 n (hz K n) s ℓ (g*c^13) hn2 (hE [] (A33 _)) hzm' hzm hM1 hM2 h0 h1
 rw [hMn] at m1 m2
 have hpt:vE K n s ℓ (-lam*hh n) (fun z=>if returns n s ℓ (-lam*hh n) z
    then Real.exp (-μ*ab7 n s ℓ z) else 0) ≤
   ex (hz K n) (fun h=>1-μ*D6 s ℓ (g*c^13) h +
    μ^2*D6 s ℓ (g*c^13) h^2):=by
  refine B9.af0 fun h hh'=>?_
  have hv:=B9.ai3 n s ℓ (-lam*hh n) h
  have hsuf:=cs9.I7 (E3 n s ℓ (-lam*hh n)) 0 h
  rw [hh'] at hv
  set z:=cs9.stp (E3 n s ℓ (-lam*hh n)) 0 h
  have hN:=K3.ab3 s ℓ (g*c^13) h
  have hx:=F7.ca1 (A13 hμ hN)
  rw [B43] at hx
  refine A19 ?_ hx
  split_ifs with hr
  swap
  ·exact (A26 _).le
  refine A60.2 ?_
  rw [neg_mul,neg_le_neg_iff]
  refine A00 (F7.ae9 h (fun t ht ha hlt=>?_) hsuf) hμ
  have hlen:((!ℓ) :: t).length≤ hz K n:=by rw [← hh'];exact ht.length_le
  have htz:(!ℓ) :: t <:+ z:=by
   rcases A46 ht hsuf with h | h
   ·exact h
   ·exact absurd (B9.al7 ha h) hr.2
  refine ⟨htz,?_⟩
  obtain ⟨-,-,hne⟩:=B9.aa9 hst (h:=(!ℓ) :: t) (by simp) (by omega)
  by_contra hcon
  have hu:used s ((!ℓ) :: t) < mid n:=C27 (A67.1 hcon) hne
  have h2:=hv.be4 hr.1 htz (by simp) hu
  have hla:ld ℓ (run s ((!ℓ) :: t))≤ g*c*n:=by
   rw [B9.W2,A08 (by cases ℓ <;> simp)]
   have:(0:ℝ)≤ used s ((!ℓ) :: t):=A04 _
   have:g*c^13=g*c*n:=by rw [hp.n1];ring
   linarith
  have h3:=(H1 n _ ℓ (g*c) hn1 (hE _ hlen) hgc (B9.E0 h0 ha) hla).2
  rw [B9.ae7,hp.hh] at h2
  rw [hp.m13] at h3
  have h4:C₀*(g*c)*(c^4)⁻¹≤ C*(g*c)*(c^4)⁻¹:=by
   gcongr;exact A07 _ _
  have h5:C*(g*c)*(c^4)⁻¹=lam*(c^3)⁻¹:=by rw [hg];field_simp
  linarith
 refine hpt.trans ?_
 rw [ex,cs9.C9,cs9.V8,OMA.B8.C8,
  cs9.B7,cs9.B7]
 have f1:μ*(γB*(g*c))≤ μ*A9 (hz K n) [] (D6 s ℓ (g*c^13)) :=
  A00 m1 hμ
 have f2:μ^2*A9 (hz K n) [] (fun h=>D6 s ℓ (g*c^13) h^2) ≤
   μ^2*(B*(g*c)^3):=by
  refine A00 (m2.trans ?_) (by positivity)
  gcongr;exact A07 _ _
 have f3:μ*c^2*(2*B*g^2)≤ γB:=by
  rw [← A18 (by positivity)];exact hμ1.trans (A69 _ _)
 have f4:μ^2*(B*(g*c)^3)≤ μ*(γB*(g*c))/2:=by
  have:=A00 f3 (show 0≤ μ*(g*c)/2 by positivity)
  calc _=μ*(g*c)/2*(μ*c^2*(2*B*g^2)):=by ring
   _≤ _:=this
   _=_:=by ring
 have f5:γ*μ*c≤ μ*(γB*(g*c))/2:=by
  calc γ*μ*c≤ γB*g/2*μ*c:=by gcongr;exact A80 _ _
   _=_:=by ring
 linarith
lemma cr1:bu2:=cf6 short (cp5 middle)
end TwoBasket
end

/- Part: C4 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Floor
open cs9 (pr wlk stw)
namespace C4
lemma R5 {f g:A8→ ℝ}:∀ {h:A8},(∀ t,t <:+ h→ t≠ []→ f t≤ g t) →
  B5 f h≤ B5 g h
 | [],_=>A12
 | _ :: h,H=>A37 (H _ A06 (by simp))
   (R5 fun t ht=>H t (ht.trans (A10 _ _)))
lemma ae1 (f g:A8→ ℝ):∀ h:A8,
  B5 (fun t=>f t+g t) h=B5 f h+B5 g h
 | []=>by simp [B5]
 | b :: h=>by simp only [B5,ae1 f g h];ring
lemma T8 (c:ℝ) (f:A8→ ℝ):∀ h:A8,
  B5 (fun t=>c*f t) h=c*B5 f h
 | []=>by simp [B5]
 | b :: h=>by simp only [B5,T8 c f h];ring
lemma W5 {f:A8→ ℝ} (H:∀ t,0≤ f t):∀ h:A8,0≤ B5 f h
 | []=>A12
 | _ :: h=>B87 (H _) (W5 H h)
lemma ar7 {f:A8→ ℝ} (H:∀ t,0≤ f t) {t:A8}:∀ {h:A8},t <:+ h →
  B5 f t≤ B5 f h
 | [],ht=>by rw [A72.1 ht]
 | b :: h,ht=>by
   rcases A48.1 ht with rfl | ht
   ·exact A12
   ·exact (ar7 H ht).trans (le_add_of_nonneg_left (H _))
lemma bj4 (s:cs8) (f:ℕ→ ℝ):∀ h:A8,h.length≤ s.cs7.card →
  B5 (fun t=>f (used s t)) h+∑ i∈(run s h).cs7,f i=∑ i∈ s.cs7,f i
 | [],_=>by simp [B5,run]
 | b :: h,hl=>by
   have hl':h.length < s.cs7.card:=by simpa using hl
   have ih:=bj4 s f h hl'.le
   have:=B27 _ f (ct0.aa0 hl' b)
   have e:(run s (b :: h)).cs7=(run s h).cs7.erase (ct3 (run s h) b):=S5 _ _ _
   rw [e]
   change f (ct3 (run s h) b)+B5 _ h+_=_
   linarith
lemma bz6 (A:Finset ℕ) (m:ℝ) :
  (A.card:ℝ)^2/8-A.card/4≤ ∑ i∈ A,|(i:ℝ)-m| := by
 set k:ℝ:=A.card/4 with hk
 have hk0:0≤ k:=by positivity
 set B:=A.filter fun i:ℕ => |(i:ℝ)-m| < k
 have hB:(B.card:ℝ)≤2*k+1:=by
  rcases B.eq_empty_or_nonempty with h | h
  ·rw [h];simp;linarith
  ·have h1:=(A11.1 (B.max'_mem h)).2
   have h2:=(A11.1 (B.min'_mem h)).2
   have h3:B⊆ Finset.Icc (B.min' h) (B.max' h):=fun i hi =>
    A38.2 ⟨B.min'_le i hi,B.le_max' i hi⟩
   have h4:=A47 h3
   rw [A86] at h4
   have h5:(B.card:ℝ)+B.min' h≤ B.max' h+1:=by
    have:=B.min'_le _ (B.max'_mem h)
    exact_mod_cast (by omega:B.card+B.min' h≤ B.max' h+1)
   rw [abs_lt] at h1 h2
   linarith
 have h1:∑ i∈ A,(k-if |(i:ℝ)-m| < k then k else 0)≤ ∑ i∈ A,|(i:ℝ)-m| := by
  refine A68 fun i _=>?_
  split_ifs with h
  ·simp
  ·linarith [A67.1 h]
 rw [A81,← B71,B00,B00] at h1
 simp only [B32] at h1
 refine A19 ?_ h1
 have h2:(A.card:ℝ)=4*k:=by rw [hk];ring
 rw [h2]
 nlinarith [A01 hB hk0]
lemma bv3 (s:cs8) (m:ℝ) {h:A8} (hl:h.length≤ s.cs7.card) :
  (h.length:ℝ)^2/8-h.length/4≤ B5 (fun t => |(used s t:ℝ)-m|) h:=by
 have h1:=bj4 s (fun i => |(i:ℝ)-m|) h hl
 have hs:=ct0.E9 s h
 have h2:=Finset.sum_sdiff (f:=fun i:ℕ => |(i:ℝ)-m|) hs
 have h3:=bz6 (s.cs7 \ (run s h).cs7) m
 have h4:(s.cs7 \ (run s h).cs7).card=h.length:=by
  rw [C04 hs,ct0.E4];omega
 rw [h4] at h3
 linarith
lemma ap4 (s:cs8) (b:Bool) (t:A8) :
  ((run s (b :: t)).lead:ℝ)=(run s t).lead+sg b*used s (b :: t) :=
 ct0.U8 _ _ _
lemma ci7 (b:Bool):sg b=1∧ sg (!b)=-1∨ sg b=-1∧ sg (!b)=1:=by
 cases b <;> simp [sg]
lemma ax9 (ε:A8→ Bool) (t:A8) (b:Bool) :
  (b=ε t∧ stw ε t b=1)∨(b=!ε t∧ stw ε t b=-1):=by
 unfold stw;cases b <;> cases ε t <;> simp
lemma ax6 (s:cs8) (ct8:Bool) (t:A8) :
  sg (leader s ct8 t)*((run s t).lead:ℝ) = |((run s t).lead:ℝ)| := by
 unfold leader
 split_ifs with h1 h2
 ·have:(0:ℝ)<(run s t).lead:=by exact_mod_cast h1
  rw [A75 this];simp [sg]
 ·have:((run s t).lead:ℝ)<0:=by exact_mod_cast h2
  rw [B37 this];simp [sg]
 ·have:(run s t).lead=0:=by omega
  simp [this]
lemma step (s:cs8) (ct8 b:Bool) (t:A8) :
  |((run s t).lead:ℝ)| + stw (leader s ct8) t b*used s (b :: t) ≤
   |((run s (b :: t)).lead:ℝ)| := by
 have h:=ax6 s ct8 t
 rw [ap4,← h]
 set c:=(used s (b :: t):ℝ)
 set d:=((run s t).lead:ℝ)
 rcases ax9 (leader s ct8) t b with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h2] <;>
  rcases ci7 (leader s ct8 t) with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;>
  (rw [h3];rw [h1];first | rw [h3] | rw [h4]) <;>
  first
  | linarith [A30 (d+1*c),C12 (d+1*c)]
  | linarith [A30 (d+-1*c),C12 (d+-1*c)]
def wrong (s:cs8) (ct8:Bool) (m:ℝ):A8→ ℝ
 | []=>0
 | b :: t=>if stw (leader s ct8) t b*((used s (b :: t):ℝ)-m) < 0 then
   |(used s (b :: t):ℝ)-m| else 0
lemma W8 (s:cs8) (ct8:Bool) (m:ℝ) (h:A8):0≤ wrong s ct8 m h:=by
 cases h with
 | nil=>exact A12
 | cons b t=>simp only [wrong];split_ifs <;> positivity
lemma bs8 (s:cs8) (ct8:Bool) (m:ℝ):∀ h:A8,
  m*wlk (leader s ct8) 0 h+B5 (fun t => |(used s t:ℝ)-m|) h
   - 2*B5 (wrong s ct8 m) h ≤ |((run s h).lead:ℝ)|
 | []=>by simp [wlk,B5]
 | b :: t=>by
   have ih:=bs8 s ct8 m t
   have h1:=step s ct8 b t
   rw [cs9.O4 (A33 _)]
   simp only [B5,wrong]
   set y:=(used s (b :: t):ℝ)-m with hy
   have hc:(used s (b :: t):ℝ)=m+y:=by rw [hy];ring
   rw [hc] at h1
   rcases ax9 (leader s ct8) t b with ⟨_,h2⟩ | ⟨_,h2⟩ <;> rw [h2] at h1 ⊢ <;>
    split_ifs with h3
   ·rw [B37 (by linarith)];linarith
   ·rw [A34 (by linarith)];linarith
   ·rw [A75 (by linarith)];linarith
   ·rw [B12 (by linarith)];linarith
lemma U9 {s:cs8} {b:Bool} {t:A8} (hl:(b :: t).length≤ s.cs7.card) :
  used s (b :: t)∈ s.cs7 :=
 ct0.E9 s t (ct0.aa0 (by simpa using hl) b)
lemma ch6 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n) {h:A8}
  (hl:h.length≤ s.cs7.card) (ht:turn s h) : |((run s h).lead:ℝ)| ≤ n:=by
 cases h with
 | nil=>exact ht.elim
 | cons b t =>
   have hc:(used s (b :: t):ℝ)≤ n:=by
    exact_mod_cast (A38.1 (hs (U9 hl))).2
   have hc0:(0:ℝ)≤ used s (b :: t):=A04 _
   rcases ht with h0 | h0
   ·rw [h0];simp
   ·have h1:((run s t).lead:ℝ)*(run s (b :: t)).lead<0:=by exact_mod_cast h0
    rw [ap4] at h1 ⊢
    set d:=((run s t).lead:ℝ)
    rw [A44]
    rcases mul_neg_iff.1 h1 with ⟨h2,h3⟩ | ⟨h2,h3⟩ <;> cases b <;>
     simp only [sg,if_true,if_false,A39] at h3 ⊢ <;>
     constructor <;> linarith
lemma cl0 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n) (ct8:Bool) {m:ℝ}
  (hm0:0≤ m) (hmn:m≤ n) {h:A8} (hl:h.length≤ s.cs7.card) :
  wrong s ct8 m h≤2*(|(used s h:ℝ)-m| * (1-Real.sign ((used s h:ℝ)-m)*ct1 s h))
   + n*Set.indicator {h | Takes s h} (fun _=>1) h:=by
 classical
 cases h with
 | nil=>simp [wrong,ct1,B16];split_ifs <;> positivity
 | cons b t =>
   have hc:(used s (b :: t):ℝ)≤ n:=by
    exact_mod_cast (A38.1 (hs (U9 hl))).2
   have hc0:(0:ℝ)≤ used s (b :: t):=A04 _
   have hX:=A44.1 (Floor.X0 s (b :: t))
   have hlead:=ap4 s b t
   have hld:=ax6 s ct8 t
   have habs:=A29 ((run s t).lead:ℝ)
   have hind:0≤ Set.indicator {h | Takes s h} (fun _=>(1:ℝ)) (b :: t) :=
    cs9.F3 _ _
   simp only [wrong]
   set c:=(used s (b :: t):ℝ)
   set X:=ct1 s (b :: t) with hXd
   have hy : |c-m| ≤ n:=A44.2 ⟨by linarith,by linarith⟩
   have hsq:sg b*sg b=1:=by cases b <;> simp [sg]
   rcases ax9 (leader s ct8) t b with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h2] <;> split_ifs with h3
   ·
    have hX0:0≤ X:=by
     have:sg (!b)*((run s (b :: t)).lead:ℝ)≤0:=by
      rw [ct0.V6,hlead];rw [← h1] at hld;nlinarith
     have:=ab8 _ _ this
     rw [ct0.V6] at this
     change 0≤ sg b*q1 _;linarith
    rw [A98 (by linarith)]
    have:=A29 (c-m)
    nlinarith [A13 this hX0,A13 (A04 (α:=ℝ) n) hind]
   ·have:0≤1-Real.sign (c-m)*X:=by
     rcases C03 (c-m) with h | h | h <;> rw [h] <;> linarith
    positivity
   ·have hb:sg b=- sg (leader s ct8 t):=by rw [h1,ct0.V6]
    have hbt:sg b*((run s t).lead:ℝ)≤0:=by rw [hb];linarith
    rw [A99 (by linarith)]
    have hy0:=A29 (c-m)
    by_cases hT:Takes s (b :: t)
    ·rw [A15 (show b :: t∈ {h | Takes s h} from hT)]
     nlinarith [A13 hy0 (by linarith:0≤1-X)]
    ·have hX1:X≤1/2:=by
      by_contra hX2
      by_cases h4:sg b*((run s (b :: t)).lead:ℝ)≤0
      ·have:X≤0:=ab8 _ _ h4
       linarith
      ·exact hT ⟨b,t,rfl,hbt,B09.1 h4,B09.1 hX2⟩
     nlinarith [A13 (A04 (α:=ℝ) n) hind,
      A13 hy0 (by linarith:0≤1/2-X)]
   ·have:0≤1-Real.sign (c-m)*X:=by
     rcases C03 (c-m) with h | h | h <;> rw [h] <;> linarith
    positivity
lemma W3 {r:ℕ} {f g:A8→ ℝ} (H:∀ h:A8,h.length=r→ f h≤ g h) :
  ex r f≤ ex r g :=
 cs9.C5 fun l hl=>H _ (by simpa using hl)
lemma ac8 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n)
  (hne:s.cs7.Nonempty):0≤ med s.cs7∧ med s.cs7≤ n:=by
 have h:=A44.1 ((am2 n s hs).2 hne)
 have h1:(1:ℝ)≤ s.cs7.card:=by exact_mod_cast B08.2 hne
 unfold ct4 at h
 constructor <;> linarith [h.1,h.2]
lemma cb4 {n:ℕ} {s:cs8}
  (hs:s.cs7⊆ Finset.Icc 1 n) (hne:s.cs7.Nonempty) (ct8:Bool) :
  ex s.cs7.card (B5 (wrong s ct8 (med s.cs7)))≤2*Lam s+2*n:=by
 obtain ⟨h0,h1⟩:=ac8 hs hne
 have h2:ex s.cs7.card (B5 fun h=>Set.indicator {h | Takes s h} (fun _=>1) h)≤2 :=
  cf5 s
 have h3:=(cg9 s).2.2.2.2
 have h4:ex s.cs7.card (B5 (wrong s ct8 (med s.cs7)))≤ ex s.cs7.card fun h =>
   2*B5 (fun h => |(used s h:ℝ)-med s.cs7| *
    (1-Real.sign ((used s h:ℝ)-med s.cs7)*ct1 s h)) h +
   n*B5 (fun h=>Set.indicator {h | Takes s h} (fun _=>1) h) h:=by
  refine W3 fun h hl=>?_
  rw [← T8,← T8,← ae1]
  exact R5 fun t ht _=>cl0 hs ct8 h0 h1 (ht.length_le.trans hl.le)
 unfold ex at h2 h3 h4 ⊢
 rw [cs9.C9,cs9.B7,cs9.B7,← h3] at h4
 nlinarith [A00 h2 (A04 (α:=ℝ) n)]
lemma cd2 (ε:A8→ Bool) (r J:ℕ) {a:ℝ} (ha:0≤ a) :
  pr r [] {k | ∃ t,t <:+ k∧ J≤ t.length∧ wlk ε 0 t≤ -(a*t.length)} ≤
   Real.exp (-(a^2*J/2)):=by
 set Z:A8→ ℝ:=fun k=>Real.exp (-a*wlk ε 0 k-a^2/2*k.length) with hZ
 have h1:=cs9.av1 (n:=r) (h:=[]) (Z:=Z) (Real.exp (a^2*J/2))
  (fun _=>(A26 _).le) ?_
 ·have h3:Z []=1:=by simp [hZ,wlk]
  rw [h3] at h1
  rw [B90,← B48,A18 (A26 _),B29]
  refine A19 (A00 (cs9.ad3 ?_) (A26 _).le) h1
  rintro l _ ⟨t,ht,hJ,hw⟩
  refine ⟨t,ht,by simp,A60.2 ?_⟩
  have hJ':(J:ℝ)≤ t.length:=by exact_mod_cast hJ
  nlinarith [A00 hw ha,A00 hJ' (A35 a)]
 ·intro l _
  simp only [hZ,cs9.O4 (A33 _),A02]
  rw [cs9.am0 ε _ (fun y=>Real.exp (-a*(wlk ε 0 (l ++ [])+y) -
   a^2/2*((l ++ []:A8).length+1:ℕ)))]
  have hc:=B58 a
  rw [Real.cosh_eq] at hc
  set w:=wlk ε 0 (l ++ [])
  set u:=(l ++ []:A8).length
  have e1:-a*(w+1)-a^2/2*((u+1:ℕ):ℝ) =
   (-a*w-a^2/2*u)+-(a^2/2)+-a:=by push_cast;ring
  have e2:-a*(w+-1)-a^2/2*((u+1:ℕ):ℝ) =
   (-a*w-a^2/2*u)+-(a^2/2)+a:=by push_cast;ring
  rw [e1,e2]
  set v:=-a*w-a^2/2*u
  simp only [A41]
  have h5:Real.exp (-(a^2/2))*Real.exp (a^2/2)=1:=by
   rw [← A41];simp
  have:=A00 hc (B80 (A26 v) (A26 (-(a^2/2)))).le
  nlinarith [A26 v]
end C4
lemma late:cd9:=by
 obtain ⟨C₁,hC₁⟩:=bh8
 refine ⟨2048+64*max C₁ 0+64,fun n J s hn hs hmiss hJ=>?_⟩
 set C₂:=max C₁ 0 with hC₂
 have hC₂0:0≤ C₂:=A03 _ _
 have hn':(1:ℝ)≤ n:=by exact_mod_cast hn
 have hn0:(0:ℝ) < n:=by linarith
 have hJ':(1:ℝ)≤ J:=by exact_mod_cast hJ
 have hJ0:(0:ℝ) < J:=by linarith
 set z:ℝ:=(n:ℝ)^(2/3:ℝ) with hz
 have hz43:(n:ℝ)^(4/3:ℝ)=z^2:=by
  rw [hz,← A16,← A25 hn0.le];norm_num
 have hz2:z^3=(n:ℝ)^2:=by
  rw [hz,← A16,← A25 hn0.le,← A16];norm_num
 have hz1:1≤ z:=A49 hn' (by norm_num)
 have hnz:(n:ℝ)≤ z^2:=by
  rw [← hz43];simpa using A32 hn' (by norm_num:(1:ℝ)≤4/3)
 rw [hz43]
 change pr s.cs7.card [] _≤ _
 set D:Set A8:={h | ∃ t,t <:+ h∧ J≤ t.length∧ turn s t}
 rcases lt_or_ge (J:ℝ) (16*z) with hsmall | hbig
 ·refine (cs9.aj9 _ _ _).trans ?_
  rw [A18 (by positivity)]
  nlinarith
 rcases s.cs7.eq_empty_or_nonempty with he | hne
 ·have:pr s.cs7.card [] D≤ pr s.cs7.card [] ∅:=by
   refine cs9.ad3 fun l hl=>?_
   rintro ⟨t,ht,h1,-⟩
   have:=ht.length_le
   rw [he,C07] at hl;simp only [A31] at this;omega
  refine this.trans ?_
  simp only [pr,Set.indicator_empty,OMA.B8.C8]
  positivity
 obtain ⟨hm0,hmn⟩:=C4.ac8 hs hne
 set m:=med s.cs7
 set ε:=leader s true
 set a:ℝ:=J/(32*n) with ha
 have ha0:0≤ a:=by positivity
 have hsub:pr s.cs7.card [] D≤ pr s.cs7.card []
   ({k | ∃ t,t <:+ k∧ J≤ t.length∧ wlk ε 0 t≤ -(a*t.length)} ∪
    {k | (J:ℝ)^2/32≤ B5 (C4.wrong s true m) k}):=by
  refine cs9.ad3 fun l hl=>?_
  rintro ⟨t,ht,h1,h2⟩
  by_cases hw:wlk ε 0 t≤ -(a*t.length)
  ·exact Or.inl ⟨t,ht,h1,hw⟩
  right
  have htl:t.length≤ s.cs7.card:=by
   have:=ht.length_le;simp only [A31] at this;omega
  have h3:=C4.ch6 hs htl h2
  have h4:=C4.bs8 s true m t
  have h5:=C4.bv3 s m htl
  have h6:=C4.ar7 (C4.W8 s true m) ht
  have hu:(J:ℝ)≤ t.length:=by exact_mod_cast h1
  change (J:ℝ)^2/32≤ _
  refine A19 ?_ h6
  set u:=(t.length:ℝ)
  have h7:-(J*u/32)≤ m*wlk ε 0 t:=by
   have e:(J:ℝ)*u/32=n*(a*u):=by rw [ha];field_simp
   rw [e]
   have:m*(a*u)≤ n*(a*u):=by gcongr
   nlinarith [A00 (B09.1 hw).le hm0]
  have hu16:16*z≤ u:=hbig.trans hu
  nlinarith
 refine hsub.trans ((cs9.bb3 _ _ _ _).trans ?_)
 have hp1:=C4.cd2 ε s.cs7.card J ha0
 have hp2:=cs9.ca9 (n:=s.cs7.card) (h:=[]) (f:=B5 (C4.wrong s true m))
  (a:=(J:ℝ)^2/32) (by positivity)
  fun _ _=>C4.W5 (C4.W8 s true m) _
 have hp3:=C4.cb4 hs hne true
 have hp4:Lam s≤ C₂*z^2:=by
  refine (hC₁ n s hn hs hmiss).1.trans ?_
  rw [hz43];gcongr;exact A07 _ _
 have hq2:pr s.cs7.card [] {k | (J:ℝ)^2/32≤ B5 (C4.wrong s true m) k} ≤
   (64*C₂+64)*z^2/J^2:=by
  refine hp2.trans ?_
  rw [A58 (by positivity) (by positivity)]
  have:A9 s.cs7.card [] (B5 (C4.wrong s true m))≤(2*C₂+2)*z^2:=by
   refine hp3.trans ?_;nlinarith
  nlinarith [A01 this (A35 (J:ℝ))]
 have hq1:Real.exp (-(a^2*J/2))≤2048*z^2/J^2:=by
  have e:a^2*J/2=J^3/(2048*z^3):=by
   rw [hz2,ha];field_simp;norm_num
  rw [e,B90,inv_le_comm₀ (A26 _) (by positivity)]
  refine A19 ?_ ((B76 A71).trans (A94 _))
  rw [inv_div,A58 (by positivity) (by positivity)]
  have:z≤ J:=by linarith
  have h0:0≤(J:ℝ)^2*z^2:=by positivity
  nlinarith [A00 this h0]
 calc _≤2048*z^2/J^2+(64*C₂+64)*z^2/J^2:=A37 (hp1.trans hq1) hq2
  _=_:=by ring
namespace C4
def an6 (s:cs8):A8→ Prop
 | []=>False
 | b :: t=>0≤ ld b (run s t)
lemma Y6 {s:cs8} {ct8:Bool} {h:A8} (H:D9 s ct8 h) :
  an6 s h:=by
 cases h with
 | nil=>exact H
 | cons b t =>
   change b=_ at H
   change 0≤ sg b*_
   rw [H,ax6];exact A29 _
def later (s:cs8) (u h:A8):ℝ :=
 Set.indicator {h' | ∃ t,t <:+ h'∧ u.length < t.length∧ turn s t} (fun _=>1) h
def ad0 (s:cs8) (h:A8):ℝ :=
 A9 (s.cs7.card-h.length) h (later s h)
lemma ac1 (s:cs8) (u h:A8):0≤ later s u h:=cs9.F3 _ _
lemma ab9 (s:cs8) (u h:A8):later s u h≤1:=cs9.at1 _ _
lemma ao3 (s:cs8) (h:A8):0≤ ad0 s h :=
 cs9.D8 fun _ _=>ac1 _ _ _
lemma bc1 {s:cs8} {b:Bool} {h:A8} (h0:0 < ld b (run s h)):∀ l:A8,
  ld b (run s (l ++ h))≤0→ ∃ t,t <:+ l ++ h∧ h.length < t.length∧ turn s t
 | [],hl=>absurd h0 (A67.2 hl)
 | c :: l,hl=>by
   rcases C15 (ld b (run s (l ++ h))) 0 with h1 | h1
   ·obtain ⟨t,h2,h3⟩:=bc1 h0 l h1
    exact ⟨t,h2.trans (A10 _ _),h3⟩
   ·refine ⟨c :: (l ++ h),A06,by simp,?_⟩
    rcases eq_or_lt_of_le hl with h2 | h2
    ·left
     have:sg b≠0:=by cases b <;> simp [sg]
     have:=(mul_eq_zero.1 h2).resolve_left this
     exact_mod_cast this
    ·right
     have h3:=mul_neg_of_pos_of_neg h1 h2
     have e:ld b (run s (l ++ h))*ld b (run s (c :: l ++ h)) =
       ((run s (l ++ h)).lead:ℝ)*(run s (c :: l ++ h)).lead:=by
      unfold ld;cases b <;> simp [sg]
     rw [e] at h3
     exact_mod_cast h3
lemma ar3 {s:cs8} (h0:0 ∉ s.cs7) {h:A8} (hl:h.length≤ s.cs7.card)
  (hL:an6 s h):0≤ ct1 s h∧1-ct1 s h≤2*ad0 s h:=by
 cases h with
 | nil=>exact hL.elim
 | cons b t =>
   have hc:(0:ℝ) < used s (b :: t):=by
    have:used s (b :: t)≠0:=fun h=>h0 (h ▸ U9 hl)
    exact_mod_cast C06 this
   have hsq:sg b*sg b=1:=by cases b <;> simp [sg]
   have hpos:0 < ld b (run s (b :: t)):=by
    unfold ld;rw [ap4]
    have:0≤ sg b*((run s t).lead:ℝ):=hL
    nlinarith
   have hoff:ct1 s (b :: t)=sg b*q1 (run s (b :: t)):=rfl
   constructor
   ·have:=ab8 (run s (b :: t)) (!b) (by
     rw [ct0.V6];have:0 < sg b*((run s (b :: t)).lead:ℝ):=hpos;linarith)
    rw [ct0.V6] at this
    rw [hoff];linarith
   ·rw [hoff,ct0.edge s (b :: t) hl,← cs9.B7]
    unfold ad0
    rw [← cs9.B7]
    have:=OMA.B8.C8 (s.cs7.card-(b :: t).length) (b :: t) (1:ℝ)
    rw [← this,← cs9.V8]
    refine cs9.C5 fun l _=>?_
    rcases C15 (ld b (run s (l ++ b :: t))) 0 with h1 | h1
    ·have h2:later s (b :: t) (l ++ b :: t)=1:=by
      unfold later
      rw [A15];exact bc1 hpos l h1
     have h3:=A44.1 (ct0.bh0 (run s (l ++ b :: t)))
     rw [h2]
     cases b <;> simp only [sg,if_true,if_false,A39] <;> linarith [h3.1,h3.2]
    ·have h2:sg b*win (run s (l ++ b :: t))=1:=by
      generalize run s (l ++ b :: t)=r at h1
      unfold ld cs8.lead at h1
      unfold win
      cases b <;> simp only [sg,if_true,if_false,A39] at h1 ⊢
      ·have:r.x < r.y:=by
        have:(r.x:ℝ) < r.y:=by push_cast at h1;linarith
        exact_mod_cast this
       rw [A08 (by omega),A08 (by omega)];norm_num
      ·have:r.y < r.x:=by
        have:(r.y:ℝ) < r.x:=by push_cast at h1;linarith
        exact_mod_cast this
       rw [A09 this];norm_num
     rw [h2]
     linarith [ac1 s (b :: t) (l ++ b :: t)]
lemma bw4 {s:cs8} (h0:0 ∉ s.cs7) {h:A8} (hl:h.length≤ s.cs7.card)
  (hL:an6 s h) {x:ℝ} (hx:x≤1) :
  max (x-ct1 s h) 0≤4*max x 0*ad0 s h:=by
 obtain ⟨h1,h2⟩:=ar3 h0 hl hL
 have h3:=ao3 s h
 have h4:0≤ max x 0:=A03 _ _
 refine B38 ?_ (by positivity)
 rcases A52 x (1/2) with h5 | h5
 ·rcases A52 x 0 with h6 | h6
  ·have:0≤4*max x 0*ad0 s h:=by positivity
   linarith
  ·rw [A91 h6]
   nlinarith [A13 h6 h1,A00 h2 h6]
 ·rw [A91 (by linarith)]
  nlinarith
end C4
lemma cg2:ai8:=by
 classical
 intro s ct8 a h h0 _ hl hL
 have hT:=C4.Y6 hL
 obtain ⟨h1,h2⟩:=C4.ar3 h0 hl hT
 have h3:=C4.ao3 s h
 change (_→ _≤ _*C4.ad0 s h)∧(_→ _≤ _*(2*C4.ad0 s h))
 have hx:E5 s ct8 a h≤1:=au7 _ _
 refine ⟨fun _=>C4.bw4 h0 hl hT hx,fun h4=>?_⟩
 by_cases h5:1/2 < E5 s ct8 a h
 ·rw [A15 (show E5 s ct8 a h∈ {x:ℝ | 1/2 < x} from h5),A82]
  exact B38 (by linarith) (by positivity)
 ·rw [B07 (by linarith)]
  exact A13 (B86 (fun _ _=>A71) _) (by positivity)
namespace C4
lemma ao0 (f:A8→ ℝ):∀ h:A8,
  B5 f h=∑ k∈ Finset.range h.length,f (h.drop k)
 | []=>rfl
 | b :: h=>by
   rw [A02,A95,B5,ao0 f h]
   simp [B39]
lemma cj0 (s:cs8) (g:A8→ ℝ) :
  ex s.cs7.card (B5 fun u=>g u*ad0 s u) =
   ex s.cs7.card (fun h=>B5 (fun u=>g u*later s u h) h):=by
 set r:=s.cs7.card with hr
 have h1:ex r (B5 fun u=>g u*ad0 s u) =
   A9 r [] (fun h=>∑ k∈ Finset.range r,g (h.drop k)*ad0 s (h.drop k)) :=
  cs9.D4 fun l hl=>by rw [ao0];simp [hl]
 have h2:ex r (fun h=>B5 (fun u=>g u*later s u h) h) =
   A9 r [] (fun h=>∑ k∈ Finset.range r,g (h.drop k)*later s (h.drop k) h) :=
  cs9.D4 fun l hl=>by rw [ao0];simp [hl]
 rw [h1,h2,cs9.Q8,cs9.Q8]
 refine A42 rfl fun k hk=>?_
 have hk':k < r:=A36.1 hk
 obtain ⟨m,hm⟩:∃ m,r=m+k:=⟨r-k,by omega⟩
 rw [hm,cs9.O1 m k [] (fun u=>g u*ad0 s u),cs9.O2]
 refine cs9.D4 fun l hl=>?_
 have e:s.cs7.card-(l ++ []:A8).length=k:=by simp [hl];omega
 rw [ad0,e,← cs9.B7]
 refine cs9.D4 fun l' hl'=>?_
 rw [← hl',List.drop_left]
open Classical in
lemma L7 {S:A8→ Prop} (f:A8→ ℝ):∀ {h:A8},
  (∀ h₁ h₂,h₁ <:+ h→ h₂ <:+ h→ S h₁→ S h₂→ h₁=h₂) →
  B5 (fun u=>if S u then f u else 0) h=0 ∨
   ∃ u,u <:+ h∧ u≠ []∧ S u∧ B5 (fun u=>if S u then f u else 0) h=f u
 | [],_=>Or.inl rfl
 | b :: h,H=>by
   have hs:h <:+ b :: h:=A10 _ _
   have H':=fun h₁ h₂ a b=>H h₁ h₂ (List.IsSuffix.trans a hs) (List.IsSuffix.trans b hs)
   rcases L7 f H' with h0 | ⟨u,h1,h2,h3,h4⟩
   ·by_cases hb:S (b :: h)
    ·exact Or.inr ⟨_,A06,by simp,hb,by simp [B5,hb,h0]⟩
    ·exact Or.inl (by simp [B5,hb,h0])
   ·have hb:¬ S (b :: h):=fun hb=>by
     have:=congrArg List.length (H _ _ (h1.trans hs) A06 h3 hb)
     have:=h1.length_le
     simp at *;omega
    exact Or.inr ⟨u,h1.trans hs,h2,h3,by simp [B5,hb,h4]⟩
lemma ci3 {r:ℕ} (hr:1≤ r) (a:ℤ) :
  max (L r a) 0≤2*(max ((r:ℝ)/2-a) 0+1)/√r:=by
 have h0:0≤2*(max ((r:ℝ)/2-a) 0+1)/√r :=
  B60 (by linarith [A03 ((r:ℝ)/2-a) 0]) (A66 _)
 refine B38 ?_ h0
 rcases A52 0 ((r:ℝ)/2-a) with h | h
 ·have:=(A30 _).trans (bt2 hr a)
  rwa [A34 h,← A91 h] at this
 ·have h1:=as1 r a
  have h2:=at9 (r:=r) (a:=r-1-a) (by push_cast;linarith)
  linarith
open Classical in
def X9 (s:cs8) (S:A8→ Prop) (β:A8→ ℝ):ℝ :=
 ex s.cs7.card fun h=>B5 (fun u=>if S u then (max (β u) 0+1)*later s u h else 0) h
def balance (s:cs8) (A:A8→ ℤ) (u:A8):ℝ :=
 ((s.cs7.card-u.length:ℕ):ℝ)/2-A u
end C4
open Classical in
lemma av6 : ∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8) (S:A8→ Prop) (A:A8→ ℤ),
    4096≤ n→ s.cs7⊆ Finset.Icc 1 n→ ct4 n s≤(n:ℝ)^(5/6:ℝ) →
    (∀ h h₁ h₂:A8,h.length=s.cs7.card→ h₁ <:+ h→ h₂ <:+ h→ S h₁→ S h₂→ h₁=h₂) →
    (∀ u:A8,u≠ []→ u.length≤ s.cs7.card→ S u →
      C4.an6 s u∨ L (s.cs7.card-u.length) (A u)≤ ct1 s u) →
    ex s.cs7.card (B5 fun u =>
      if S u then max (L (s.cs7.card-u.length) (A u)-ct1 s u) 0 else 0) ≤
    C/√n*C4.X9 s S (C4.balance s A)+C*(n:ℝ)^(-(2/3):ℝ):=by
  obtain ⟨C₀,hC₀⟩:=late
  refine ⟨16+16*max C₀ 0,by positivity,fun n s S A hn hs hmiss huniq hlead=>?_⟩
  have hn':(4096:ℝ)≤ n:=by exact_mod_cast hn
  have hn0:(0:ℝ) < n:=by linarith
  have hsn:0 < √(n:ℝ):=B14.2 hn0
  set r:=s.cs7.card with hr
  have h0:0 ∉ s.cs7:=fun h=>by have:=(A38.1 (hs h)).1;omega
  have hmr:(n:ℝ)^(5/6:ℝ)≤ n/4:=by
    have h1 : (4:ℝ)≤(n:ℝ)^(1/6:ℝ):=by
      calc (4:ℝ)=(4096:ℝ)^(1/6:ℝ):=by
            rw [show (4096:ℝ)=4^(6:ℝ) by norm_num,← A25 (by norm_num)]
            norm_num
        _≤ _:=Real.rpow_le_rpow (by norm_num) hn' (by norm_num)
    have h2:(n:ℝ)^(5/6:ℝ)*(n:ℝ)^(1/6:ℝ)=n:=by
      rw [← A21 hn0];norm_num
    have h3:0≤(n:ℝ)^(5/6:ℝ):=by positivity
    nlinarith
  have hrn:3*(n:ℝ)/4≤ r:=by unfold ct4 at hmiss;linarith
  set o:=C4.balance s A with ho
  set e:A8→ ℝ:=fun u=>if ((r-u.length:ℕ):ℝ) < n/4 then 4 else 0 with he
  set g:A8→ ℝ:=fun u=>if S u then 16/√n*(max (o u) 0+1)+e u else 0 with hg
  have step1:ex r (B5 fun u =>
      if S u then max (L (r-u.length) (A u)-ct1 s u) 0 else 0) ≤
      ex r (B5 fun u=>g u*C4.ad0 s u):=by
    refine C4.W3 fun h hl=>C4.R5 fun u hu hune=>?_
    have hul:u.length≤ r:=hu.length_le.trans hl.le
    by_cases hS:S u
    swap
    · simp [hg,hS]
    simp only [hg,A09 hS]
    have hp:=C4.ao3 s u
    have hog:0≤ max (o u) 0:=A03 _ _
    have hgg:0≤16/√n*(max (o u) 0+1)+e u:=by
      simp only [he];split_ifs <;> positivity
    rcases hlead u hune hul hS with hT | hT
    swap
    · rw [B07 (by linarith)];exact A13 hgg hp
    refine (C4.bw4 h0 hul hT (au7 _ _)).trans (A01 ?_ hp)
    simp only [he]
    split_ifs with hshort
    · have:max (L (r-u.length) (A u)) 0≤1:=B38 (au7 _ _) A71
      have:0≤16/√(n:ℝ)*(max (o u) 0+1):=by positivity
      linarith
    · have hlong:=A67.1 hshort
      have h1:1≤ r-u.length:=by
        have:(0:ℝ)<((r-u.length:ℕ):ℝ):=by linarith
        exact_mod_cast this
      have h2:=C4.ci3 h1 (A u)
      have h3:√(n:ℝ)/2≤ √((r-u.length:ℕ):ℝ):=by
        apply A62
        rw [B99,A78 hn0.le];linarith
      have h4:2*(max (o u) 0+1)/√((r-u.length:ℕ):ℝ) ≤
          2*(max (o u) 0+1)/(√(n:ℝ)/2):=by gcongr
      have h5:2*(max (o u) 0+1)/(√(n:ℝ)/2)=4/√n*(max (o u) 0+1):=by
        field_simp;norm_num
      have h6:max (L (r-u.length) (A u)) 0≤4/√n*(max (o u) 0+1):=by
        rw [← h5];exact h2.trans h4
      have h7:16/√(n:ℝ)*(max (o u) 0+1)=4*(4/√n*(max (o u) 0+1)):=by ring
      linarith
  refine step1.trans ?_
  rw [C4.cj0]
  set J:=⌈(n:ℝ)/2⌉₊ with hJ
  set D:Set A8:={h | ∃ t,t <:+ h∧ J≤ t.length∧ turn s t}
  have step2:ex r (fun h=>B5 (fun u=>g u*C4.later s u h) h) ≤
      ex r (fun h=>16/√n*B5 (fun u=>if S u then
        (max (o u) 0+1)*C4.later s u h else 0) h+4*D.indicator (fun _=>1) h):=by
    refine C4.W3 fun h hl=>?_
    have h1:B5 (fun u=>g u*C4.later s u h) h =
        16/√n*B5 (fun u=>if S u then (max (o u) 0+1)*C4.later s u h else 0) h +
        B5 (fun u=>if S u then e u*C4.later s u h else 0) h:=by
      rw [← C4.T8,← C4.ae1]
      congr 1;funext u
      simp only [hg];split_ifs <;> ring
    rw [h1]
    refine A37 A12 ?_
    have hD:=cs9.F3 D h
    rcases C4.L7 (fun u=>e u*C4.later s u h)
        (fun h₁ h₂ a b=>huniq h h₁ h₂ hl a b) with h2 | ⟨u,hu,-,-,h2⟩
    · rw [h2];positivity
    · rw [h2]
      simp only [he]
      split_ifs with h3
      swap
      · simpa using hD
      refine A00 ?_ (by norm_num)
      by_cases h4:h∈ {h' | ∃ t,t <:+ h'∧ u.length < t.length∧ turn s t}
      · obtain ⟨t,ht,h5,h6⟩:=h4
        have hul:=hu.length_le.trans hl.le
        have h7:J≤ t.length:=by
          rw [hJ,Nat.ceil_le]
          rw [A43 hul] at h3
          have:(u.length:ℝ) < t.length:=by exact_mod_cast h5
          linarith
        rw [A15 (show h∈ D from ⟨t,ht,h7,h6⟩)]
        exact C4.ab9 _ _ _
      · rw [C4.later,A23 h4];exact hD
  refine step2.trans ?_
  have hJ2:(n:ℝ)/2≤ J:=B49 _
  have hJ0:(0:ℝ) < J:=by linarith
  have hJ1:1≤ J:=by exact_mod_cast C06 (by rintro h;simp [h] at hJ0)
  have hD : pr r [] D≤4*max C₀ 0*(n:ℝ)^(-(2/3):ℝ):=by
    refine (hC₀ n J s (by omega) hs hmiss hJ1).trans ?_
    have e1:(n:ℝ)^(4/3:ℝ)=(n:ℝ)^(-(2/3):ℝ)*n^2:=by
      rw [← A16,← A21 hn0];norm_num
    rw [A17 (by positivity),e1]
    have hx:0≤(n:ℝ)^(-(2/3):ℝ):=by positivity
    have h1:(n:ℝ)^2≤4*J^2:=by nlinarith
    calc C₀*((n:ℝ)^(-(2/3):ℝ)*n^2)
        ≤ max C₀ 0*((n:ℝ)^(-(2/3):ℝ)*(4*J^2)):=by
          gcongr;exact A07 _ _
      _=_:=by ring
  have hch:0≤ C4.X9 s S o:=cs9.D8 fun _ _ =>
    C4.W5 (fun u=>by
      split_ifs
      · exact A13 (by linarith [A03 (o u) 0]) (C4.ac1 _ _ _)
      · exact A12) _
  unfold ex
  rw [cs9.C9,cs9.B7,cs9.B7]
  change 16/√n*C4.X9 s S o+4*pr r [] D≤ _
  have hC:0≤ max C₀ 0:=A03 _ _
  have hx:0≤(n:ℝ)^(-(2/3):ℝ):=by positivity
  have h1:16/√(n:ℝ)≤(16+16*max C₀ 0)/√n:=by gcongr;linarith
  nlinarith [A01 h1 hch]
namespace C4
def ad7 (ε:A8→ Bool) (T:ℕ) (h:A8):ℝ :=
 cs9.J4 0 (fun t => |wlk ε 0 t|) (h.drop (h.length-T))
lemma aj0 (ε:A8→ Bool) (T:ℕ) (h:A8):0≤ ad7 ε T h :=
 cs9.ae5 (fun _=>A29 _) _
lemma by0 {ε:A8→ Bool} {T:ℕ} {u h:A8} (hu:u <:+ h) (hT:u.length≤ T) :
  |wlk ε 0 u| ≤ ad7 ε T h:=by
 refine cs9.av8 (f:=fun t => |wlk ε 0 t|)
  (B06 hu (A89 _ _) ?_) (A33 _)
 have:=hu.length_le
 rw [B33];omega
def ab0 (j:ℕ):ℝ:=4^(j+1)*(2*j).factorial
lemma aa8 (j:ℕ):0≤ ab0 j:=by unfold ab0;positivity
lemma bb6 (ε:A8→ Bool) (T r:ℕ) {j:ℕ} (hj:1≤ j) :
  ex r (fun h=>ad7 ε T h^(2*j))≤ ab0 j*(T:ℝ)^j:=by
 rcases A52 T r with hT | hT
 ·obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hT
  have h1:ex (T+k) (fun h=>ad7 ε T h^(2*j))=A9 (T+k) [] (fun h =>
    (fun u=>cs9.J4 0 (fun t => |wlk ε 0 t|) u^(2*j)) (h.drop k)) :=
   cs9.D4 fun l hl=>by
    simp only [ad7]
    rw [show (l ++ []:A8).length-T=k by simp [hl]]
  rw [h1,cs9.O1 T k [] (fun u=>cs9.J4 0 (fun t => |wlk ε 0 t|) u^(2*j))]
  exact cs9.ai4 ε T [] j hj
 ·have h1:ex r (fun h=>ad7 ε T h^(2*j))=A9 r [] (fun h =>
    cs9.J4 0 (fun t => |wlk ε 0 t|) h^(2*j)) :=
   cs9.D4 fun l hl=>by
    simp only [ad7]
    rw [show (l ++ []:A8).length-T=0 by simp [hl];omega,List.drop_zero]
  rw [h1]
  refine (cs9.ai4 ε r [] j hj).trans ?_
  have:=aa8 j
  change ab0 j*_≤ _
  gcongr
lemma ai5 (p:ℕ) {x K:ℝ} (hx:0≤ x) (hK:0 < K) :
  x≤ x^(p+1)/K^p+K:=by
 rcases A52 x K with h | h
 ·have:0≤ x^(p+1)/K^p:=by positivity
  linarith
 ·have h1:K^p≤ x^p:=A73 hK.le h p
  have:x≤ x^(p+1)/K^p:=by
   rw [A18 (by positivity),A54,B29];gcongr
  linarith
lemma cf9 (ε:A8→ Bool) (T r:ℕ) (hT:1≤ T) :
  ex r (ad7 ε T)≤(ab0 2+1)*√T:=by
 have hT0:(0:ℝ) < T:=by exact_mod_cast hT
 set q:=√(T:ℝ) with hq
 have hq0:0 < q:=B14.2 hT0
 have hq2:(T:ℝ)=q^2:=(A78 hT0.le).symm
 have h1:ex r (ad7 ε T)≤ ex r fun h=>1/q^3*ad7 ε T h^(2*2)+q :=
  W3 fun h _=>(ai5 3 (aj0 ε T h) hq0).trans (A61 (by ring))
 have h2:=bb6 ε T r (j:=2) (by norm_num)
 unfold ex at h1 h2 ⊢
 rw [cs9.C9,cs9.B7,OMA.B8.C8] at h1
 have h3:=A00 h2 (by positivity:0≤1/q^3)
 have e:1/q^3*(ab0 2*(T:ℝ)^2)=ab0 2*q:=by rw [hq2];field_simp
 rw [e] at h3
 linarith
lemma geom_le (N:ℕ):∑ i∈ Finset.range N,(1/2:ℝ)^i≤2:=by
 rw [geom_sum_eq (by norm_num)]
 have:(0:ℝ)<(1/2)^N:=by positivity
 rw [div_le_iff_of_neg (by norm_num)];linarith
lemma block {j:ℕ} (hj:2≤ j) (ε:A8→ Bool) (r T₀:ℕ) (hT:1≤ T₀) {φ:ℝ} (hφ:0 < φ)
  (D:ℕ→ Set A8) (hD:∀ i,pr r [] (D i)≤ φ^(2*j)/4^i) (F:A8→ ℝ)
  (hF:∀ h:A8,h.length=r→ F h≤0∨ ∃ i≤ r,∃ u,u <:+ h ∧
   u.length≤2^(i+1)*T₀∧ h∈ D i∧ F h ≤ |wlk ε 0 u|) :
  ex r F≤2*(ab0 j*2^j+1)*(√T₀*φ^(2*j-1)):=by
 have hT0:(0:ℝ) < T₀:=by exact_mod_cast hT
 set q:=√(T₀:ℝ) with hq
 have hq0:0 < q:=B14.2 hT0
 have hq2:(T₀:ℝ)=q^2:=(A78 hT0.le).symm
 obtain ⟨p,hp⟩:∃ p,2*j=p+1:=⟨2*j-1,by omega⟩
 have hp':2*j-1=p:=by omega
 rw [hp']
 set κ:=q/φ with hκ
 have hκ0:0 < κ:=by positivity
 set G:ℕ→ A8→ ℝ:=fun i h=>1/(2^i*κ)^p*ad7 ε (2^(i+1)*T₀) h^(2*j) +
  (2^i*κ)*(D i).indicator (fun _=>1) h with hG
 have hG0:∀ i h,0≤ G i h:=fun i h=>by
  have:=cs9.F3 (D i) h
  have:=aj0 ε (2^(i+1)*T₀) h
  simp only [hG];positivity
 have h1:ex r F≤ ex r fun h=>∑ i∈ Finset.range (r+1),G i h:=by
  refine W3 fun h hl=>?_
  rcases hF h hl with h0 | ⟨i,hi,u,hu,hul,hDi,hFu⟩
  ·exact h0.trans (B10 fun i _=>hG0 i h)
  ·refine A19 ?_ (B94 (fun i _=>hG0 i h)
    (A36.2 (Nat.lt_succ_of_le hi)))
   refine (hFu.trans (by0 hu hul)).trans ?_
   have:=ai5 p (aj0 ε (2^(i+1)*T₀) h)
    (by positivity:0<2^i*κ)
   simp only [hG]
   rw [A15 hDi,hp]
   refine this.trans (A61 (by ring))
 have h2:∀ i,A9 r [] (G i) ≤
   (ab0 j*2^j+1)*(q*φ^p)*(1/2:ℝ)^i:=by
  intro i
  simp only [hG]
  rw [cs9.C9,cs9.B7,cs9.B7]
  have h3:=A00 (bb6 ε (2^(i+1)*T₀) r (j:=j) (by omega))
   (by positivity:0≤1/(2^i*κ)^p)
  have h4:=A00 (hD i) (by positivity:0≤2^i*κ)
  have e4:2^i*κ*(φ^(2*j)/4^i)=q*φ^p*(1/2:ℝ)^i:=by
   rw [hp,hκ,show (4:ℝ)=2*2 by norm_num,B43,A54 φ p,B48,inv_pow]
   field_simp
  have e3:1/(2^i*κ)^p*(ab0 j*((2^(i+1)*T₀:ℕ):ℝ)^j) =
    ab0 j*2^j*(q*φ^p)*(((2:ℝ)^i)^j/(2^i)^p):=by
   have:(q^2)^j=q^p*q:=by rw [← B81,hp,A54]
   push_cast
   rw [hq2,B43 _ (q^2) j,this,hκ,A54 (2:ℝ) i,B43 _ (2:ℝ) j,B43,B99]
   field_simp
  have h5:((2:ℝ)^i)^j/(2^i)^p≤(1/2:ℝ)^i:=by
   have h6:(1:ℝ)≤2^i:=A27 (by norm_num)
   rw [B48,inv_pow,A17 (by positivity),C00,
    A18 (by positivity),← A54]
   exact A40 h6 (by omega)
  have h7:0≤ ab0 j*2^j*(q*φ^p):=by
   have:=aa8 j;positivity
  have h8:=A00 h5 h7
  rw [e3] at h3
  rw [e4] at h4
  change _*A9 r [] (fun h=>ad7 ε (2^(i+1)*T₀) h^(2*j))+_*pr r [] (D i)≤ _
  have h3':1/(2^i*κ)^p*A9 r [] (fun h=>ad7 ε (2^(i+1)*T₀) h^(2*j))
   ≤ _:=h3
  linarith
 refine h1.trans ?_
 unfold ex
 rw [cs9.Q8]
 refine (A68 fun i _=>h2 i).trans ?_
 rw [← C28]
 have h9:0≤(ab0 j*2^j+1)*(q*φ^p):=by
  have:=aa8 j;positivity
 have:=A00 (geom_le (r+1)) h9
 linarith
end C4
lemma bl1 {j : ℕ} (hj : 2 ≤ j) : ∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8)
    (ε:A8→ Bool) (T₀:ℕ) (F:A8→ ℝ),1≤ n→ s.cs7⊆ Finset.Icc 1 n →
    ct4 n s≤(n:ℝ)^(5/6:ℝ)→1≤ T₀ →
    (∀ h:A8,h.length=s.cs7.card→ F h≤0∨ ∃ u,u <:+ h∧ T₀≤ u.length ∧
      (∃ t,t <:+ h∧ u.length < t.length∧ turn s t)∧ F h ≤ |wlk ε 0 u|) →
    ex s.cs7.card F ≤
      C*(√T₀*((n:ℝ)^(4/3:ℝ)/(T₀:ℝ)^2)^(1-1/(2*j):ℝ)):=by
  obtain ⟨C₀,hC₀⟩:=late
  set C₁:=max C₀ 1 with hC₁
  have hC1:1≤ C₁:=A03 _ _
  refine ⟨2*(C4.ab0 j*2^j+1)*C₁,by
    have:=C4.aa8 j;positivity,fun n s ε T₀ F hn hs hmiss hT hF=>?_⟩
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hT0:(0:ℝ) < T₀:=by exact_mod_cast hT
  set x:=(n:ℝ)^(4/3:ℝ)/(T₀:ℝ)^2 with hx
  have hx0:0 < x:=by positivity
  set θ:=C₁*x with hθ
  have hθ0:0 < θ:=by positivity
  have hj0 : (0 : ℝ) < 2 * j := by have:(2:ℝ)≤ j:=by exact_mod_cast hj
                                   linarith
  set φ:=θ^(1/(2*j):ℝ) with hφ
  have hφ1:φ^(2*j)=θ:=by
    rw [hφ,← A16,← A25 hθ0.le]
    push_cast
    rw [C05 hj0.ne',B13]
  have hφ2:φ^(2*j-1)≤ C₁*x^(1-1/(2*j):ℝ):=by
    have e:φ^(2*j-1)=θ^(1-1/(2*j):ℝ):=by
      rw [hφ,← A16,← A25 hθ0.le,A43 (by omega)]
      congr 1;push_cast;field_simp
    rw [e,hθ,Real.mul_rpow (by linarith) hx0.le]
    refine A01 ?_ (by positivity)
    have:(1-1/(2*j):ℝ)≤1:=by
      have:0<1/(2*(j:ℝ)):=by positivity
      linarith
    simpa using A32 hC1 this
  have key:=C4.block hj ε s.cs7.card T₀ hT (φ:=φ) (by positivity)
    (fun i=>{h | ∃ t,t <:+ h∧2^i*T₀≤ t.length∧ turn s t}) (fun i=>?_) F
    (fun h hl=>?_)
  · refine key.trans ?_
    have h1:0≤2*(C4.ab0 j*2^j+1):=by have:=C4.aa8 j;positivity
    have h2:=A00
      (A00 hφ2 (A66 (T₀:ℝ))) h1
    refine h2.trans (A61 (by ring))
  · have h1:1≤2^i*T₀:=Nat.mul_pos (by positivity) hT
    refine (hC₀ n (2^i*T₀) s hn hs hmiss h1).trans ?_
    rw [hφ1,hθ,hx]
    push_cast
    have e:C₁*((n:ℝ)^(4/3:ℝ)/(T₀:ℝ)^2)/4^i =
        C₁*(n:ℝ)^(4/3:ℝ)/(2^i*(T₀:ℝ))^2:=by
      rw [show (4:ℝ)=2^2 by norm_num,← B81,B43,← B81,B29 2 i]
      field_simp
    rw [e]
    gcongr
    exact A07 _ _
  · rcases hF h hl with h0 | ⟨u,hu,hTu,⟨t,ht,hut,htt⟩,hFu⟩
    · exact Or.inl h0
    · right
      have hne:u.length/T₀≠0:=(Nat.div_pos hTu hT).ne'
      have h1:=Nat.pow_log_le_self 2 hne
      have h2:=C25 (b:=2) (by norm_num) (u.length/T₀)
      set i:=Nat.log 2 (u.length/T₀)
      have h3:2^i*T₀≤ u.length:=(Nat.le_div_iff_mul_le hT).1 h1
      have h4:u.length<2^(i+1)*T₀:=(Nat.div_lt_iff_lt_mul hT).1 h2
      refine ⟨i,?_,u,hu,h4.le,⟨t,ht,by omega,htt⟩,hFu⟩
      have h5:i<2^i:=Nat.lt_two_pow_self
      have h6:2^i≤2^i*T₀:=Nat.le_mul_of_pos_right _ hT
      have:=hu.length_le
      omega
lemma bo6:∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8)
  (ε:A8→ Bool) (F:A8→ ℝ),1≤ n→ s.cs7⊆ Finset.Icc 1 n →
  ct4 n s≤(n:ℝ)^(5/6:ℝ) →
  (∀ h:A8,h.length=s.cs7.card→ F h≤0∨ ∃ u,u <:+ h ∧
   (∃ t,t <:+ h∧ u.length < t.length∧ turn s t)∧ F h ≤ |wlk ε 0 u|) →
  ex s.cs7.card F≤ C*(n:ℝ)^(1/3:ℝ):=by
 obtain ⟨C,hC0,hC⟩:=bl1 (j:=2) A12
 have hc:=C4.aa8 2
 refine ⟨2*(C4.ab0 2+1+C),by positivity,fun n s ε F hn hs hmiss hF=>?_⟩
 have hn1:(1:ℝ)≤ n:=by exact_mod_cast hn
 have hn0:(0:ℝ) < n:=by linarith
 set T:=⌈(n:ℝ)^(2/3:ℝ)⌉₊ with hT
 have hz1:1≤(n:ℝ)^(2/3:ℝ):=A49 hn1 (by norm_num)
 have hT1:(n:ℝ)^(2/3:ℝ)≤ T:=B49 _
 have hT2:(T:ℝ)≤4*(n:ℝ)^(2/3:ℝ):=by
  have:=B17 (by linarith:0≤(n:ℝ)^(2/3:ℝ));linarith
 have hT3:1≤ T:=by exact_mod_cast hz1.trans hT1
 have hT0:(0:ℝ) < T:=by linarith
 have hsq:√(T:ℝ)≤2*(n:ℝ)^(1/3:ℝ):=by
  apply B78.2 ⟨by positivity,?_⟩
  rw [B43,← A16 ((n:ℝ)^(1/3:ℝ)),← A25 hn0.le]
  norm_num;exact hT2
 have h1:ex s.cs7.card F ≤
   ex s.cs7.card (fun h=>C4.ad7 ε T h+(F h-C4.ad7 ε T h)) :=
  C4.W3 fun h _=>by linarith
 have h2:=C4.cf9 ε T s.cs7.card hT3
 have h3:=hC n s ε T (fun h=>F h-C4.ad7 ε T h) hn hs hmiss hT3 fun h hl=>by
  have hm:=C4.aj0 ε T h
  rcases hF h hl with h0 | ⟨u,hu,ht,hFu⟩
  ·left;linarith
  ·rcases A52 u.length T with h4 | h4
   ·left;linarith [C4.by0 (ε:=ε) hu h4]
   ·right;exact ⟨u,hu,h4,ht,by linarith⟩
 have h4:((n:ℝ)^(4/3:ℝ)/(T:ℝ)^2)^(1-1/(2*(2:ℕ)):ℝ)≤1:=by
  refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
  rw [B26 (by positivity)]
  have e:(n:ℝ)^(4/3:ℝ)=((n:ℝ)^(2/3:ℝ))^2:=by
   rw [← A16,← A25 hn0.le];norm_num
  rw [e];gcongr
 unfold ex at h1 h2 h3 ⊢
 rw [cs9.C9] at h1
 have h5:=A00
  (A00 h4 (A66 (T:ℝ))) hC0
 have h6:(C4.ab0 2+1+C)*√(T:ℝ) ≤
  (C4.ab0 2+1+C)*(2*(n:ℝ)^(1/3:ℝ)):=by gcongr
 linarith
namespace C4
lemma bf5 (s:cs8) (ct8:Bool):∀ h:A8,
  wlk (leader s ct8) 0 h=(C7 s ct8 h:ℝ)-M5 s ct8 h
 | []=>by simp [wlk,C7,M5]
 | b :: t=>by
   rw [cs9.O4 (A33 _),bf5 s ct8 t,C7,M5]
   unfold stw
   by_cases h:b=leader s ct8 t
   ·rw [A09 h,A09 (show D9 s ct8 (b :: t) from h),
     A09 (show D9 s ct8 (b :: t) from h)];push_cast;ring
   ·rw [A08 h,A08 (show ¬ D9 s ct8 (b :: t) from h),
     A08 (show ¬ D9 s ct8 (b :: t) from h)];push_cast;ring
lemma aw1 (s:cs8) (ct8:Bool) (a:ℕ) {u:A8} (hu:u.length≤ s.cs7.card) :
  balance s (fun u=>a-C7 s ct8 u) u =
   (s.cs7.card:ℝ)/2-a+wlk (leader s ct8) 0 u/2:=by
 have:=am9 s ct8 a hu
 rw [bf5];unfold balance;push_cast at this ⊢;linarith
end C4
lemma ch9:∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8) (ct8:Bool) (a:ℕ),4096≤ n →
  s.cs7⊆ Finset.Icc 1 n→ ct4 n s≤(n:ℝ)^(5/6:ℝ) →
  J6 s ct8 a (fun h=>max (E5 s ct8 a h-ct1 s h) 0) ≤
   C/√n*C4.X9 s (D5 s ct8 a)
    (fun u=>(s.cs7.card:ℝ)/2-a+wlk (leader s ct8) 0 u/2) +
   C*(n:ℝ)^(-(2/3):ℝ):=by
 classical
 obtain ⟨C,hC0,hC⟩:=av6
 refine ⟨C,hC0,fun n s ct8 a hn hs hmiss=>?_⟩
 have key:=hC n s (D5 s ct8 a) (fun u=>a-C7 s ct8 u) hn hs hmiss
  (fun h h₁ h₂ _=>Q6) (fun u _ _ hS=>?_)
 ·have e1:J6 s ct8 a (fun h=>max (E5 s ct8 a h-ct1 s h) 0) =
    ex s.cs7.card (B5 fun u=>if D5 s ct8 a u then
     max (L (s.cs7.card-u.length) (a-C7 s ct8 u)-ct1 s u) 0 else 0):=by
   unfold J6
   congr 1;congr 1;funext u
   split_ifs with hS
   ·simp only [an9 hS]
   ·rfl
  have e2:C4.X9 s (D5 s ct8 a)
    (C4.balance s fun u=>a-C7 s ct8 u) =
    C4.X9 s (D5 s ct8 a)
    (fun u=>(s.cs7.card:ℝ)/2-a+wlk (leader s ct8) 0 u/2):=by
   unfold C4.X9
   refine B20 (C4.W3 fun h hl=>C4.R5 fun u hu _=>?_)
    (C4.W3 fun h hl=>C4.R5 fun u hu _=>?_) <;>
   rw [C4.aw1 s ct8 a (hu.length_le.trans hl.le)]
  rw [e1,← e2];exact key
 ·by_cases hl:D9 s ct8 u
  ·exact Or.inl (C4.Y6 hl)
  ·right
   rw [← an9 hS,ae8 hS hl]
   exact (A44.1 (Floor.X0 s u)).1
lemma bw3:∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8) (ct8:Bool) (a:ℕ),4096≤ n →
  s.cs7⊆ Finset.Icc 1 n→ ct4 n s≤(n:ℝ)^(5/6:ℝ) →
  J6 s ct8 a (fun h=>max (E5 s ct8 a h-ct1 s h) 0) ≤
   C*(max ((s.cs7.card:ℝ)/2-a) 0+(n:ℝ)^(1/3:ℝ))/√n:=by
 classical
 obtain ⟨C,hC0,hC⟩:=ch9
 obtain ⟨C',hC0',hC'⟩:=bo6
 refine ⟨C*(2+C'),by positivity,fun n s ct8 a hn hs hmiss=>?_⟩
 have hn1:(1:ℝ)≤ n:=by exact_mod_cast (by omega:1≤ n)
 have hn0:(0:ℝ) < n:=by linarith
 have hsn:0 < √(n:ℝ):=B14.2 hn0
 refine (hC n s ct8 a hn hs hmiss).trans ?_
 set o:=(s.cs7.card:ℝ)/2-a with ho
 set ε:=leader s ct8
 set F:A8→ ℝ:=fun h =>
  B5 (fun u=>if D5 s ct8 a u then |wlk ε 0 u| * C4.later s u h else 0) h with hF
 have hone:∀ h:A8,∀ h₁ h₂,h₁ <:+ h→ h₂ <:+ h→ D5 s ct8 a h₁ →
  D5 s ct8 a h₂→ h₁=h₂:=fun h h₁ h₂=>Q6
 have hFle:ex s.cs7.card F≤ C'*(n:ℝ)^(1/3:ℝ):=by
  refine hC' n s ε F (by omega) hs hmiss fun h hl=>?_
  rcases C4.L7 (fun u => |wlk ε 0 u| * C4.later s u h) (hone h) with
   h0 | ⟨u,hu,-,-,h2⟩
  ·exact Or.inl h0.le
  ·by_cases h4:h∈ {h' | ∃ t,t <:+ h'∧ u.length < t.length∧ turn s t}
   ·right
    refine ⟨u,hu,h4,h2.le.trans ?_⟩
    exact A97 (A29 _) (C4.ab9 _ _ _)
   ·left
    refine h2.le.trans ?_
    rw [C4.later,A23 h4,A85]
 have hch:C4.X9 s (D5 s ct8 a) (fun u=>o+wlk ε 0 u/2) ≤
   (max o 0+1)+C'*(n:ℝ)^(1/3:ℝ):=by
  have h1:C4.X9 s (D5 s ct8 a) (fun u=>o+wlk ε 0 u/2) ≤
    ex s.cs7.card (fun h=>(max o 0+1)+F h):=by
   refine C4.W3 fun h hl=>?_
   have h2:B5 (fun u=>if D5 s ct8 a u then
     (max (o+wlk ε 0 u/2) 0+1)*C4.later s u h else 0) h ≤
     B5 (fun u=>if D5 s ct8 a u then max o 0+1 else 0) h+F h:=by
    rw [hF,← C4.ae1]
    refine C4.R5 fun u _ _=>?_
    split_ifs
    ·have h3:=C4.ac1 s u h
     have h4:=C4.ab9 s u h
     have h5:max (o+wlk ε 0 u/2) 0≤ max o 0 + |wlk ε 0 u| := by
      have:=A30 (wlk ε 0 u)
      have:=A29 (wlk ε 0 u)
      have:=A07 o 0
      have:=A03 o 0
      exact B38 (by linarith) (by linarith)
     have h6:=A01 h5 h3
     have h7:=A97 (by positivity:0≤ max o 0+1) h4
     linarith
    ·simp
   refine h2.trans (A37 ?_ A12)
   rcases C4.L7 (fun _=>max o 0+1) (hone h) with h0 | ⟨u,-,-,-,h2⟩
   ·rw [h0];positivity
   ·rw [h2]
  refine h1.trans ?_
  unfold ex at hFle ⊢
  rw [cs9.C9,OMA.B8.C8]
  linarith
 have hz:1≤(n:ℝ)^(1/3:ℝ):=A49 hn1 (by norm_num)
 have hlast:(n:ℝ)^(-(2/3):ℝ)≤1/√n:=by
  rw [A63,B48,← A51 hn0.le]
  exact A32 hn1 (by norm_num)
 have h1:=A00 hch (by positivity:0≤ C/√(n:ℝ))
 have h2:=A00 hlast hC0
 have hM:0≤ max o 0:=A03 _ _
 have h3:C/√n*((max o 0+1)+C'*(n:ℝ)^(1/3:ℝ))+C*(1/√n) ≤
   C*(2+C')*(max o 0+(n:ℝ)^(1/3:ℝ))/√n:=by
  have e:C/√n*((max o 0+1)+C'*(n:ℝ)^(1/3:ℝ))+C*(1/√n) =
    C*(max o 0+2+C'*(n:ℝ)^(1/3:ℝ))/√n:=by ring
  rw [e,A93 C]
  gcongr
  nlinarith [A13 hC0' hM]
 linarith
lemma bs0 : cb6:=by
  obtain ⟨C,hC0,hC⟩:=bw3
  refine ⟨4+2*C,4096,fun n s a hn hs hmiss ha=>?_⟩
  have hn':(4096:ℝ)≤ n:=by exact_mod_cast hn
  have hn0:(0:ℝ) < n:=by linarith
  have hsn:0 < √(n:ℝ):=B14.2 hn0
  set r:=s.cs7.card with hr
  have hrn:(n:ℝ)/4≤ r:=by
    have h1 : (n:ℝ)^(5/6:ℝ)≤3*n/4:=by
      have h1 : (4:ℝ)≤(n:ℝ)^(1/6:ℝ):=by
        calc (4:ℝ)=(4096:ℝ)^(1/6:ℝ):=by
              rw [show (4096:ℝ)=4^(6:ℝ) by norm_num,← A25 (by norm_num)]
              norm_num
          _≤ _:=Real.rpow_le_rpow (by norm_num) hn' (by norm_num)
      have h2:(n:ℝ)^(5/6:ℝ)*(n:ℝ)^(1/6:ℝ)=n:=by
        rw [← A21 hn0];norm_num
      have h3:0≤(n:ℝ)^(5/6:ℝ):=by positivity
      nlinarith
    unfold ct4 at hmiss;linarith
  have hr2:2≤ r:=by exact_mod_cast (by linarith:(2:ℝ)≤ r)
  set a₁:=max a (r/2) with ha₁
  have ha1:a₁+1≤ r:=by omega
  have htok:=ap7 s a a₁ (A07 _ _) ha1
  set D:=max ((a:ℝ)-r/2) 0 with hD
  have hD0:0≤ D:=A03 _ _
  have ho1:(r:ℝ)/2-a₁≤1/2:=by
    have:r≤2*a₁+1:=by omega
    have:(r:ℝ)≤2*a₁+1:=by exact_mod_cast this
    linarith
  have ho2:-D≤(r:ℝ)/2-a₁:=by
    have h1:(a₁:ℝ)≤ max (a:ℝ) (r/2):=by
      rw [ha₁,Nat.cast_max]
      exact max_le_max A12 (by simpa using Nat.cast_div_le (α:=ℝ) (m:=r) (n:=2))
    rcases C02 (a:ℝ) (r/2) with ⟨h2,_⟩ | ⟨h2,_⟩ <;> rw [h2] at h1
    · have:=A07 ((a:ℝ)-r/2) 0;linarith
    · linarith
  obtain ⟨-,-,hf1,hf2,-⟩:=floor spend s true a₁ ha1
  have hL:=al0 (r:=r) (by omega) (a:=a₁) (by push_cast;exact ho1)
  have hloss:=hC n s true a₁ hn hs hmiss
  have hz:1≤(n:ℝ)^(1/3:ℝ):=A49 (by linarith) (by norm_num)
  have hloss':J6 s true a₁ (fun h=>max (E5 s true a₁ h-ct1 s h) 0) ≤
      2*C*(n:ℝ)^(1/3:ℝ)/√n:=by
    refine hloss.trans ?_
    have:max ((r:ℝ)/2-a₁) 0≤1/2:=B38 ho1 (by norm_num)
    rw [show 2*C*(n:ℝ)^(1/3:ℝ)=C*(2*(n:ℝ)^(1/3:ℝ)) by ring]
    gcongr
    linarith
  have hL':-(4*(D+1)/√n)≤ L r a₁:=by
    refine A19 ?_ hL
    have h1:√(n:ℝ)/2≤ √(r:ℝ):=by
      apply A62
      rw [B99,A78 hn0.le];linarith
    have hr0:0 < √(r:ℝ):=by linarith
    have h2:2*√(2/Real.pi)/√r≤4/√n:=by
      rw [A58 hr0 hsn]
      nlinarith [Y1,A66 (2/Real.pi)]
    have h3:0≤2*√(2/Real.pi)/√(r:ℝ):=by positivity
    have h4:0≤ D+1:=by linarith
    have h5:=A01 h2 h4
    have h6:2*√(2/Real.pi)/√r*-(D+1) ≤
        2*√(2/Real.pi)/√r*((r:ℝ)/2-(a₁:ℤ)-1/2) :=
      A00 (by push_cast;linarith) h3
    have e:4*(D+1)/√(n:ℝ)=4/√n*(D+1):=by ring
    rw [e];linarith
  have e1:(n:ℝ)^(1/3:ℝ)/√n=(n:ℝ)^(-(1/6):ℝ):=by
    rw [A63,← Real.rpow_sub hn0];norm_num
  have e2:1/√(n:ℝ)=(n:ℝ)^(-(1/3):ℝ)*(n:ℝ)^(-(1/6):ℝ):=by
    rw [A63,B48,← A51 hn0.le,← A21 hn0];norm_num
  have e3:4*(D+1)/√(n:ℝ)=4*(D+1)*(1/√n):=by ring
  have e4:2*C*(n:ℝ)^(1/3:ℝ)/√n=2*C*((n:ℝ)^(1/3:ℝ)/√n):=by ring
  rw [e3,e2] at hL'
  rw [e4,e1] at hloss'
  set x:=(n:ℝ)^(-(1/3):ℝ) with hx
  set y:=(n:ℝ)^(-(1/6):ℝ) with hy
  have hx0:0≤ x:=by positivity
  have hy0:0≤ y:=by positivity
  have hx1:x≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h7:x*y≤ y:=B83 hy0 hx1
  have h8:0≤ C*(D*x)*y:=by positivity
  nlinarith
namespace C4
def as7 (s:cs8) (T:A8→ Prop) (ℓ:A8→ Bool) (a:A8→ ℕ) (u:A8):Prop :=
 ∃ v t,u=v ++ t∧ T t∧ D5 (run s t) (ℓ t) (a t) v
lemma bc2 (s:cs8) (ct8:Bool) (t:A8):∀ v:A8,
  wlk (leader (run s t) (leader s ct8 t)) 0 v=wlk (leader s ct8) t.length (v ++ t)
 | []=>by rw [List.nil_append,cs9.Y3 A12];rfl
 | b :: v=>by
   rw [A28,cs9.O4 (A33 _),cs9.O4 (by simp),
    bc2 s ct8 t v]
   unfold stw
   rw [av0]
open Classical in
lemma cf0 {r:ℕ} {h:A8} (hl:h.length=r) (T:A8→ Prop) (g:A8→ ℝ) :
  ∑ t∈ h.tails.toFinset.filter T,g t =
   ∑ k∈ Finset.range (r+1),if T (h.drop k) then g (h.drop k) else 0:=by
 rw [B71]
 symm
 refine Finset.sum_bij (fun k _=>h.drop k) ?_ ?_ ?_ (fun _ _=>rfl)
 ·intro k _;simpa using A89 k h
 ·intro k hk k' hk' he
  have:=congrArg List.length he
  simp only [B33] at this
  have:=A36.1 hk
  have:=A36.1 hk'
  omega
 ·intro t ht
  have ht:t <:+ h:=by simpa using ht
  have:=ht.length_le
  exact ⟨h.length-t.length,A36.2 (by omega),
   (List.suffix_iff_eq_drop.1 ht).symm⟩
end C4
open Classical in
lemma bs3:∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8) (T:A8→ Prop) (ℓ:A8→ Bool)
  (a:A8→ ℕ) (β:A8→ ℝ),4096≤ n→ s.cs7⊆ Finset.Icc 1 n →
  ct4 n s≤(n:ℝ)^(5/6:ℝ) →
  (∀ h h₁ h₂:A8,h.length=s.cs7.card→ h₁ <:+ h→ h₂ <:+ h→ T h₁→ T h₂→ h₁=h₂) →
  (∀ v t:A8,(v ++ t).length≤ s.cs7.card→ T t→ D5 (run s t) (ℓ t) (a t) v →
   ((run s t).cs7.card:ℝ)/2-a t+wlk (leader (run s t) (ℓ t)) 0 v/2≤ β (v ++ t)) →
  ex s.cs7.card (fun h=>∑ t∈ h.tails.toFinset.filter T,
   J6 (run s t) (ℓ t) (a t)
    (fun v=>max (E5 (run s t) (ℓ t) (a t) v-ct1 (run s t) v) 0)) ≤
  C/√n*C4.X9 s (C4.as7 s T ℓ a) β+C*(n:ℝ)^(-(2/3):ℝ):=by
 obtain ⟨C,hC0,hC⟩:=av6
 refine ⟨C,hC0,fun n s T ℓ a β hn hs hmiss hT hβ=>?_⟩
 set r:=s.cs7.card with hr
 set S:=C4.as7 s T ℓ a with hS
 have hstart:∀ {v t v' t' h:A8},h.length=r→ v ++ t <:+ h→ v' ++ t' <:+ h →
   T t→ T t'→ t=t':=fun {v t v' t' h} hl h1 h2 h3 h4 =>
  hT h t t' hl ((A65 _ _).trans h1) ((A65 _ _).trans h2) h3 h4
 set A:A8→ ℤ:=fun u =>
  if H:∃ p:A8 × A8,u=p.1 ++ p.2∧ T p.2 ∧
    D5 (run s p.2) (ℓ p.2) (a p.2) p.1 then
   (a H.choose.2:ℤ)-C7 (run s H.choose.2) (ℓ H.choose.2) H.choose.1 else 0 with hA
 have hAeq:∀ v t:A8,(v ++ t).length≤ r→ T t→ D5 (run s t) (ℓ t) (a t) v →
   A (v ++ t)=(a t:ℤ)-C7 (run s t) (ℓ t) v:=by
  intro v t hl ht hv
  have H:∃ p:A8 × A8,v ++ t=p.1 ++ p.2∧ T p.2 ∧
    D5 (run s p.2) (ℓ p.2) (a p.2) p.1:=⟨(v,t),rfl,ht,hv⟩
  simp only [hA]
  rw [dif_pos H]
  obtain ⟨h1,h2,-⟩:=H.choose_spec
  have e2:H.choose.2=t:=hstart (v:=H.choose.1) (v':=v) (h:=List.replicate (r-(v ++ t).length) true ++ (v ++ t))
   (by rw [A56,List.length_replicate];omega)
   (by rw [← h1];exact A65 _ _) (A65 _ _) h2 ht
  have e1:H.choose.1=v:=by rw [e2] at h1;exact (B34 h1).symm
  rw [e1,e2]
 have hcard:∀ t:A8,(run s t).cs7.card=r-t.length:=ct0.E4 s
 have key:=hC n s S A hn hs hmiss ?_ ?_
 rotate_left
 ·rintro h _ _ hl h1 h2 ⟨v₁,t₁,rfl,h3,h4⟩ ⟨v₂,t₂,rfl,h5,h6⟩
  obtain rfl:=hstart hl h1 h2 h3 h5
  obtain ⟨w₁,hw₁⟩:=h1
  obtain ⟨w₂,hw₂⟩:=h2
  have e:w₁ ++ v₁=w₂ ++ v₂:=B34
   (by rw [B73,B73,hw₁,hw₂]:w₁ ++ v₁ ++ t₁=w₂ ++ v₂ ++ t₁)
  rw [Q6 (A65 w₁ v₁) (e ▸ A65 w₂ v₂) h4 h6]
 ·rintro _-hl ⟨v,t,rfl,ht,hv⟩
  have hvne:v≠ []:=by rintro rfl;exact hv
  by_cases hf:D9 (run s t) (ℓ t) v
  ·left
   have:=C4.Y6 hf
   cases v with
   | nil=>exact absurd rfl hvne
   | cons b v=>simpa only [C4.an6,A28,ct0.H7] using this
  ·right
   have e:r-(v ++ t).length=(run s t).cs7.card-v.length:=by
    rw [hcard,A56];omega
   rw [hAeq v t hl ht hv,e,← an9 hv,ae8 hv hf]
   exact (A44.1 (Floor.X0 s _)).1
 have hch:C4.X9 s S (C4.balance s A)≤ C4.X9 s S β:=by
  refine C4.W3 fun h hl=>C4.R5 fun u hu _=>?_
  by_cases hSu:S u
  ·rw [A09 hSu,A09 hSu]
   refine A01 ?_ (C4.ac1 _ _ _)
   obtain ⟨v,t,rfl,ht,hv⟩:=hSu
   have hul:(v ++ t).length≤ r:=hu.length_le.trans hl.le
   have hvl:v.length≤(run s t).cs7.card:=by
    rw [hcard];rw [A56] at hul;omega
   have h1:=hβ v t hul ht hv
   rw [← C4.aw1 _ _ _ hvl] at h1
   have h2:C4.balance s A (v ++ t) =
     C4.balance (run s t) (fun u=>a t-C7 (run s t) (ℓ t) u) v:=by
    unfold C4.balance
    rw [hAeq v t hul ht hv,hcard,A56,← hr,
     show r-(v.length+t.length)=r-t.length-v.length by omega]
   rw [h2]
   gcongr
  ·rw [A08 hSu,A08 hSu]
 refine A19 ?_ (key.trans (A37 (A00 hch (by positivity)) A12))
 set φ:A8→ A8→ ℝ:=fun t v=>if D5 (run s t) (ℓ t) (a t) v then
  max (E5 (run s t) (ℓ t) (a t) v-ct1 (run s t) v) 0 else 0 with hφ
 set f:A8→ ℝ:=fun u =>
  if S u then max (L (r-u.length) (A u)-ct1 s u) 0 else 0 with hf
 have hf0:∀ u,0≤ f u:=fun u=>by
  simp only [hf];split_ifs;exacts [A03 _ _,A12]
 have e1:ex r (fun h=>∑ t∈ h.tails.toFinset.filter T,
   J6 (run s t) (ℓ t) (a t)
    (fun v=>max (E5 (run s t) (ℓ t) (a t) v-ct1 (run s t) v) 0)) =
   A9 r [] (fun h=>∑ k∈ Finset.range (r+1),
    if T (h.drop k) then ex (run s (h.drop k)).cs7.card (B5 (φ (h.drop k))) else 0) :=
  cs9.D4 fun l hl=>C4.cf0 (by simpa using hl) T _
 have e2:A9 r [] (fun h=>∑ k∈ Finset.range (r+1),
    if T (h.drop k) then ex (run s (h.drop k)).cs7.card (B5 (φ (h.drop k))) else 0) =
   A9 r [] (fun h=>∑ k∈ Finset.range (r+1),
    if T (h.drop k) then B5 (φ (h.drop k)) (h.take k) else 0):=by
  rw [cs9.Q8,cs9.Q8]
  refine A42 rfl fun k hk=>?_
  obtain ⟨m,hm⟩:∃ m,r=m+k:=⟨r-k,by have:=A36.1 hk;omega⟩
  rw [hm,cs9.O1 m k []
   (fun t=>if T t then ex (run s t).cs7.card (B5 (φ t)) else 0),cs9.O2]
  refine cs9.D4 fun l hl=>?_
  set t:=l ++ ([]:A8) with ht
  have htl:t.length=m:=by simp [ht,hl]
  have hk':(run s t).cs7.card=k:=by rw [hcard,htl];omega
  rw [hk',ct0.X7]
  unfold ex
  by_cases hTt:T t
  ·rw [A09 hTt]
   refine cs9.D4 fun l' hl'=>?_
   have h3:(l' ++ ([]:A8)).length=k:=by simp [hl']
   rw [List.drop_left' h3,List.take_left' h3,A09 hTt]
  ·rw [A08 hTt]
   symm
   refine (cs9.D4 (g:=fun _=>0) fun l' hl'=>?_).trans
    (OMA.B8.C8 k [] (0:ℝ))
   have h3:(l' ++ ([]:A8)).length=k:=by simp [hl']
   rw [List.drop_left' h3,A08 hTt]
 rw [e1,e2]
 refine C4.W3 fun h hl=>?_
 by_cases hex:∃ k∈ Finset.range (r+1),T (h.drop k)
 ·obtain ⟨k,hk,hTk⟩:=hex
  rw [Finset.sum_eq_single_of_mem k hk,A09 hTk]
  ·set t:=h.drop k
   set v:=h.take k
   have hvt:v ++ t=h:=List.take_append_drop k h
   rw [← hvt,ct0.aq8]
   refine A19 (C4.R5 fun w hw hwne=>?_)
    (B76 (C4.W5 hf0 _))
   by_cases hsp:D5 (run s t) (ℓ t) (a t) w
   ·have hwl:(w ++ t).length≤ r:=by
     rw [← hl,← hvt,A56,A56]
     have:=hw.length_le;omega
    have hSw:S (w ++ t):=⟨w,t,rfl,hTk,hsp⟩
    simp only [hφ,hf]
    rw [A09 hsp,A09 hSw,hAeq w t hwl hTk hsp,an9 hsp,hcard,
     ct0.bq9 s t hwne,A56,
     show r-(w.length+t.length)=r-t.length-w.length by omega]
   ·simp only [hφ,A08 hsp];exact hf0 _
  ·intro k' hk' hne
   refine A08 fun hT'=>hne ?_
   have:=congrArg List.length
    (hT h _ _ hl (A89 k' h) (A89 k h) hT' hTk)
   simp only [B33] at this
   have:=A36.1 hk
   have:=A36.1 hk'
   omega
 ·push Not at hex
  rw [B04 fun k hk=>A08 (hex k hk)]
  exact C4.W5 hf0 _
end TwoBasket
end

/- Part: High -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Floor Classical
namespace High
lemma ai1 (f:A8→ ℝ):∀ p:A8,
  B5 f p=∑ j∈ Finset.range p.length,f (p.drop j)
 | []=>by simp [B5]
 | b :: p=>by
   rw [A02,A95,B5,ai1 f p]
   simp [B39]
lemma R5 {f g:A8→ ℝ}:∀ {h:A8},(∀ t,t <:+ h→ t≠ []→ f t≤ g t) →
  B5 f h≤ B5 g h
 | [],_=>A12
 | _ :: _,H=>A37 (H _ A06 (by simp))
   (R5 fun t ht=>H t (ht.trans (A10 _ _)))
lemma be3 (N:ℕ) (c:A8→ ℝ) (φ:A8→ A8→ ℝ) :
  ex N (B5 fun g=>c g*A9 (N-g.length) g (φ g)) =
   ex N fun p=>B5 (fun g=>c g*φ g p) p:=by
 have e1:ex N (B5 fun g=>c g*A9 (N-g.length) g (φ g)) =
   A9 N [] fun p=>∑ j∈ Finset.range N,
    c (p.drop j)*A9 (N-(p.drop j).length) (p.drop j) (φ (p.drop j)) :=
  cs9.D4 fun l hl=>by
   rw [ai1];simp [hl]
 have e2:(ex N fun p=>B5 (fun g=>c g*φ g p) p) =
   A9 N [] fun p=>∑ j∈ Finset.range N,c (p.drop j)*φ (p.drop j) p :=
  cs9.D4 fun l hl=>by
   rw [ai1];simp [hl]
 rw [e1,e2,cs9.Q8,cs9.Q8]
 refine A42 rfl fun j hj=>?_
 have hj':j < N:=A36.1 hj
 obtain ⟨m,rfl⟩:∃ m,N=m+j:=⟨N-j,by omega⟩
 rw [cs9.O1 m j [] (fun k=>c k*A9 (m+j-k.length) k (φ k)),
  cs9.O2]
 refine cs9.D4 fun l hl=>?_
 rw [← cs9.B7]
 simp only [A31,hl,Nat.add_sub_cancel_left]
 refine cs9.D4 fun u hu=>?_
 simp [← hu]
lemma bd1 (T M:ℕ) (Ψ:A8→ ℝ) :
  A9 T [] (fun k=>ex M fun p=>Ψ (p ++ k))=ex (T+M) Ψ:=by
 unfold ex
 rw [cs9.O2]
 refine cs9.D4 fun k _=>?_
 have:=ct0.ah5 Ψ (k ++ []) M []
 simpa using this.symm
lemma aw4 (hP:ai8) {s:cs8} {ℓ:Bool} {a:ℕ} (h0:0 ∉ s.cs7)
  (ha:a+1≤ s.cs7.card) {Ψ:A8→ ℝ} (hΨ0:∀ p,0≤ Ψ p)
  (hΨ:∀ p g:A8,p.length=s.cs7.card→ g <:+ p→ g≠ []→ D5 s ℓ a g →
   (∃ t,t <:+ p∧ g.length < t.length∧ turn s t)→4*max (E5 s ℓ a g) 0≤ Ψ p) :
  J6 s ℓ a (fun h=>max (E5 s ℓ a h-ct1 s h) 0)≤ ex s.cs7.card Ψ:=by
 set c:A8→ ℝ:=fun g=>if D5 s ℓ a g then 4*max (E5 s ℓ a g) 0 else 0 with hc
 set φ:A8→ A8→ ℝ:=fun g =>
  Set.indicator {h' | ∃ t,t <:+ h'∧ g.length < t.length∧ turn s t} fun _=>1 with hφ
 have hF:=(floor spend s ℓ a ha).2.2.2.2
 have step1:J6 s ℓ a (fun h=>max (E5 s ℓ a h-ct1 s h) 0) ≤
   ex s.cs7.card (B5 fun g=>c g*A9 (s.cs7.card-g.length) g (φ g)):=by
  refine cs9.C5 fun l hl=>R5 fun g hg hne=>?_
  have hgl:g.length≤ s.cs7.card:=by simpa [hl] using hg.length_le
  have hlate:0≤ A9 (s.cs7.card-g.length) g (φ g) :=
   cs9.D8 fun _ _=>cs9.F3 _ _
  by_cases hs:D5 s ℓ a g
  ·simp only [hc,A09 hs]
   have hm:0≤ max (E5 s ℓ a g) 0:=A03 _ _
   by_cases hL:D9 s ℓ g
   ·obtain ⟨p1,p2⟩:=hP s ℓ a g h0 hne hgl hL
    rcases lt_or_ge (ct1 s g) (1/2) with h1 | h1
    ·exact p1 h1
    ·refine (p2 h1).trans ?_
     change _*(2*A9 (s.cs7.card-g.length) g (φ g))≤ _
     by_cases h5:1/2 < E5 s ℓ a g
     ·rw [A15 (show E5 s ℓ a g∈ {x:ℝ | 1/2 < x} from h5),A82]
      have:=A07 (E5 s ℓ a g) 0
      nlinarith
     ·rw [A23 (show E5 s ℓ a g ∉ {x:ℝ | 1/2 < x} from h5),
       zero_mul]
      positivity
   ·have:=(hF g hgl hs hL).2
    rw [B07 (by linarith)]
    positivity
  ·simp [hc,A08 hs]
 refine step1.trans ?_
 rw [be3]
 refine cs9.C5 fun p hp=>?_
 rw [A31]
 have e:(fun g=>c g*φ g p) =
   fun g=>if D5 s ℓ a g then 4*max (E5 s ℓ a g) 0*φ g p else 0:=by
  funext g;simp only [hc];split_ifs <;> simp
 rw [e]
 by_cases hx:∃ g,g <:+ p∧ D5 s ℓ a g
 ·obtain ⟨g,hg,hs⟩:=hx
  have hne:g≠ []:=by rintro rfl;exact hs
  rw [Token.L7 hg hne hs fun h' h1 h2=>Q6 h1 hg h2 hs]
  by_cases hD:∃ t,t <:+ p∧ g.length < t.length∧ turn s t
  ·have:φ g p=1:=A15 (s:={h' | ∃ t,t <:+ h'∧ g.length < t.length ∧
    turn s t}) hD _
   rw [this,A74];exact hΨ p g hp hg hne hs hD
  ·have:φ g p=0:=A23 (s:={h' | ∃ t,t <:+ h'∧ g.length < t.length ∧
    turn s t}) hD _
   rw [this,A85];exact hΨ0 p
 ·rw [Token.ag4 fun h' h1 _ h2=>hx ⟨h',h1,h2⟩];exact hΨ0 p
lemma ba2 (s:cs8) (ℓ:Bool) (k:A8):∀ {h:A8},h≠ [] →
  (D9 s ℓ (h ++ k)↔ D9 (run s k) (leader s ℓ k) h)
 | [],hne=>absurd rfl hne
 | b :: h,_=>by
   change b=leader s ℓ (h ++ k)↔ b=leader (run s k) (leader s ℓ k) h
   rw [av0]
lemma ak0 (s:cs8) (ℓ:Bool) (k:A8):∀ h:A8,
  C7 s ℓ (h ++ k)=C7 s ℓ k+C7 (run s k) (leader s ℓ k) h
 | []=>by simp [C7]
 | b :: h=>by
   have:=ba2 s ℓ k (h:=b :: h) (by simp)
   simp only [A28] at this
   simp only [A28,C7,ak0 s ℓ k h,this]
   ring
lemma bu5 (s:cs8) (ℓ:Bool):∀ h:A8,
  cs9.wlk (leader s ℓ) 0 h=(C7 s ℓ h:ℝ)-M5 s ℓ h
 | []=>by simp [cs9.wlk,C7,M5]
 | b :: h=>by
   rw [cs9.O4 (A33 _),bu5 s ℓ h]
   have e:D9 s ℓ (b :: h)↔ b=leader s ℓ h:=Iff.rfl
   simp only [C7,M5,cs9.stw,e]
   split_ifs <;> push_cast <;> ring
lemma bv1 (s:cs8) (k:A8):∀ {t:A8},t≠ [] →
  (turn (run s k) t↔ turn s (t ++ k))
 | [],hne=>absurd rfl hne
 | b :: t,_=>by
   simp only [A28,turn]
   rw [← A28,ct0.H7,ct0.H7]
lemma an2 {s:cs8} {ℓ:Bool}:∀ {h:A8},D9 s ℓ h→0≤ ct1 s h
 | [],H=>H.elim
 | b :: t,H=>by
   have hb:0≤ sg b*((run s t).lead:ℝ):=by
    have H':b=leader s ℓ t:=H
    rw [H'];unfold leader
    split_ifs with h1 h2
    ·have:(0:ℝ)<(run s t).lead:=by exact_mod_cast h1
     simp only [sg,if_true];linarith
    ·have:((run s t).lead:ℝ)<0:=by exact_mod_cast h2
     simp only [sg,A39,if_false];linarith
    ·have:(run s t).lead=0:=by omega
     simp [this]
   have h2:0≤ sg b*((run s (b :: t)).lead:ℝ):=by
    change 0≤ sg b*(((run s t).put b (ct3 (run s t) b)).lead:ℝ)
    rw [ct0.U8]
    have:sg b*sg b=1:=by cases b <;> simp [sg]
    have hc:(0:ℝ)≤ ct3 (run s t) b:=A04 _
    nlinarith
   have:=ab8 (run s (b :: t)) (!b) (by rw [ct0.V6];linarith)
   rw [ct0.V6] at this
   change 0≤ sg b*q1 _
   linarith
def Hit (s:cs8) (a:ℕ) (θ:ℝ) (h:A8):Prop :=
 h≠ []∧ ¬ ct7 s a h∧ θ≤ ct1 s h
def Done (s:cs8) (a:ℕ) (θ:ℝ) (h:A8):Prop:=∃ u,u <:+ h∧ Hit s a θ u
lemma bj1 (s:cs8) (a:ℕ):∀ h:A8,ct6 s a h≤ a
 | []=>A12
 | b :: h=>by
   have:=bj1 s a h
   simp only [ct6];split_ifs <;> omega
lemma au3 {s:cs8} {a T:ℕ} (hT:a+1+T≤ s.cs7.card) (θ:ℝ) :
  ∀ (m:ℕ) (t:A8),t.length+m=T→ ¬ Done s a θ t →
   A9 m t (fun k=>if Done s a θ k then θ else token (run s k) (ct6 s a k)) ≤
    token (run s t) (ct6 s a t)
 | 0,t,_,ht=>by simp [A08 ht]
 | m+1,t,hm,ht=>by
   have hq:=bj1 s a t
   have hc:=ct0.E4 s t
   obtain ⟨M,hM⟩:∃ M,(run s t).cs7.card=M+1:=⟨(run s t).cs7.card-1,by omega⟩
   rw [cs9.P8]
   have hsuf:∀ b,Done s a θ (b :: t)→ Hit s a θ (b :: t):=by
    rintro b ⟨u,hu,h1⟩
    rcases A48.1 hu with rfl | hu
    ·exact h1
    ·exact absurd ⟨u,hu,h1⟩ ht
   refine Token.bi4 aw8 hM (by omega) _ (fun b hb=>?_) fun b hb=>?_
   ·have hnd:¬ Done s a θ (b :: t):=fun h=>(hsuf b h).2.1 hb
    have ih:=au3 hT θ m (b :: t) (by simp;omega) hnd
    have e:ct6 s a (b :: t)=ct6 s a t-1:=A09 hb
    rw [e] at ih;exact ih
   ·by_cases hd:Done s a θ (b :: t)
    ·left
     refine (cs9.W7 (c:=θ) fun l _=>?_).trans (hsuf b hd).2.2
     obtain ⟨u,hu,h1⟩:=hd
     rw [A09 ⟨u,hu.trans (A65 _ _),h1⟩]
    ·right
     have ih:=au3 hT θ m (b :: t) (by simp;omega) hd
     have e:ct6 s a (b :: t)=ct6 s a t:=A08 hb
     rw [e] at ih
     exact ⟨by omega,ih⟩
lemma bi5 {s:cs8} {ℓ:Bool} {a:ℕ} {θ:ℝ} (hθ:θ≤0):∀ h:A8,
  ¬ Done s a θ h→ ct6 s a h+C7 s ℓ h≤ a
 | [],_=>by simp [ct6,C7]
 | b :: h,hd=>by
   have ih:=bi5 (ℓ:=ℓ) hθ h fun ⟨u,hu,h1⟩ =>
    hd ⟨u,hu.trans (A10 _ _),h1⟩
   by_cases hacc:ct7 s a (b :: h)
   ·have h1:=ap2 hacc
    have h2:=aw6 hacc
    simp only [C7];split_ifs <;> omega
   ·have h1:=av9 hacc
    have:¬ D9 s ℓ (b :: h):=fun hl =>
     hd ⟨_,A06,by simp,hacc,hθ.trans (an2 hl)⟩
    simp only [C7,A08 this];omega
lemma bc7 {s:cs8} {a:ℕ} (ha:a+1≤ s.cs7.card):-1≤ token s a:=by
 obtain ⟨i,hi,hr⟩:=Token.az0 s.cs7 a (by omega)
 rw [Token.an4 aw8 hi hr]
 exact (A44.1 (ct0.at0 i s)).1
lemma ck8 (hP:ai8) {s:cs8} {a T:ℕ} {θ:ℝ} (hθ:θ≤0) (h0:0 ∉ s.cs7)
  (hT:a+1+T≤ s.cs7.card) {Ψ:A8→ ℝ} (hΨ0:∀ p,0≤ Ψ p)
  (hΨ:∀ q g:A8,q.length=s.cs7.card→ g <:+ q→ T < g.length →
   (∃ t,t <:+ q∧ g.length < t.length∧ turn s t) →
   4*max (L (s.cs7.card-g.length) ((a:ℤ)-C7 s true g)) 0≤ Ψ q) :
  θ-ex s.cs7.card Ψ-cs9.pr T [] {k | ((s.cs7.card:ℝ)/2-a) +
   cs9.wlk (leader s true) 0 k/2<1/2}≤ token s a:=by
 set bad:Set A8:={k | ((s.cs7.card:ℝ)/2-a) +
   cs9.wlk (leader s true) 0 k/2<1/2} with hbad
 obtain ⟨M,hM⟩:∃ M,s.cs7.card=T+M:=⟨s.cs7.card-T,by omega⟩
 have hnd:¬ Done s a θ []:=by
  rintro ⟨u,hu,h1,-⟩;exact h1 (A72.1 hu)
 refine A19 ?_ (au3 hT θ T [] (by simp) hnd)
 have e:θ-ex s.cs7.card Ψ-cs9.pr T [] bad=A9 T [] fun k =>
   θ-(ex M fun p=>Ψ (p ++ k))-bad.indicator (fun _=>1) k:=by
  rw [cs9.V8,cs9.V8,OMA.B8.C8,bd1,hM];rfl
 rw [e]
 refine cs9.C5 fun k hk=>?_
 rw [A31]
 have hE:0≤ ex M fun p=>Ψ (p ++ k):=cs9.D8 fun _ _=>hΨ0 _
 have hI:=cs9.F3 bad k
 by_cases hd:Done s a θ k
 ·rw [A09 hd];linarith
 rw [A08 hd]
 have hq:=bi5 (ℓ:=true) hθ k hd
 have hc:=ct0.E4 s k
 set s':=run s k with hs'
 have hcM:s'.cs7.card=M:=by omega
 obtain ⟨a',ha'⟩:∃ a',a'+C7 s true k=a:=⟨a-C7 s true k,by omega⟩
 have ha1:a'+1≤ s'.cs7.card:=by omega
 refine A19 ?_ (ap7 s' (ct6 s a k) a' (by omega) ha1)
 by_cases hb:k∈ bad
 ·rw [A15 hb]
  linarith [bc7 ha1]
 rw [A23 hb]
 obtain ⟨-,-,f1,f2,-⟩:=floor spend s' (leader s true k) a' ha1
 have hL:0≤ L s'.cs7.card a':=by
  apply at9
  have h1:=am9 s true a (h:=k) (by omega)
  rw [← bu5] at h1
  have h2:s'.cs7.card=s.cs7.card-k.length:=hc
  have h3:((a:ℤ)-C7 s true k:ℤ)=(a':ℤ):=by omega
  rw [h3] at h1
  rw [h2,h1]
  simpa [hbad] using hb
 have hl:=aw4 hP (s:=s') (ℓ:=leader s true k) (a:=a') (Ψ:=fun p=>Ψ (p ++ k))
  (fun h=>h0 (ct0.E9 s k h)) ha1 (fun _=>hΨ0 _) ?_
 ·rw [hcM] at hl f2 hL
  linarith
 ·rintro p g hp hg hne hs ⟨t,ht,hgt,htt⟩
  rw [an9 hs]
  have hg0:0 < g.length:=List.length_pos_iff.2 hne
  have ht0:t≠ []:=by rintro rfl;simp at hgt
  have:=hΨ (p ++ k) (g ++ k) (by simp;omega)
   (by obtain ⟨u,rfl⟩:=hg;exact ⟨u,by simp⟩) (by simp;omega)
   ⟨t ++ k,by obtain ⟨u,rfl⟩:=ht;exact ⟨u,by simp⟩,by simpa using hgt,
    (bv1 s k ht0).1 htt⟩
  have e1:s.cs7.card-(g ++ k).length=s'.cs7.card-g.length:=by simp;omega
  have e2:((a:ℤ)-C7 s true (g ++ k):ℤ) =
    (a':ℤ)-C7 s' (leader s true k) g:=by
   rw [ak0,← hs'];push_cast;omega
  rw [e1,e2] at this
  exact this
def After (s:cs8) (J:ℕ):Set A8:={h | ∃ t,t <:+ h∧ J≤ t.length∧ turn s t}
def YY (s:cs8) (m:ℕ) (q:A8):ℝ :=
 cs9.J4 0 (fun t => |cs9.wlk (leader s true) 0 t|) (q.drop (s.cs7.card-m))
lemma ay7 (s:cs8) (m:ℕ) (q:A8):0≤ YY s m q :=
 cs9.ae5 (fun _=>A29 _) _
lemma cr7 {s:cs8} {m:ℕ} {q g:A8} (hq:q.length=s.cs7.card) (hg:g <:+ q)
  (hm:g.length≤ m) : |cs9.wlk (leader s true) 0 g| ≤ YY s m q:=by
 refine cs9.av8 (f:=fun t => |cs9.wlk (leader s true) 0 t|)
  (B06 hg (A89 _ _) ?_) (A33 _)
 have:=hg.length_le
 rw [B33];omega
lemma cm8 (s:cs8) (m:ℕ) :
  ex s.cs7.card (fun q=>YY s m q^12)≤4^7*(Nat.factorial 12)*(m:ℝ)^6:=by
 obtain ⟨k,hk⟩:∃ k,s.cs7.card=k+(s.cs7.card-m):=⟨min s.cs7.card m,by omega⟩
 have hkm:(k:ℝ)≤ m:=by exact_mod_cast (by omega:k≤ m)
 have h1:=cs9.O1 k (s.cs7.card-m) [] fun p =>
  cs9.J4 0 (fun t => |cs9.wlk (leader s true) 0 t|) p^12
 rw [← hk] at h1
 have h2:=cs9.ai4 (ε:=leader s true) (n:=k) (h:=[]) 6 (by norm_num)
 simp only [A53] at h2
 calc _=_:=h1
  _≤ _:=h2
  _≤ _:=by norm_num;gcongr
lemma trade {Y A:ℝ} (hY:0≤ Y) (hA:0 < A) {d:ℝ} (hd:d=0∨ d=1) :
  d*Y≤ Y^12/A^11+A*d:=by
 rcases hd with rfl | rfl
 ·simp;positivity
 rcases A52 Y A with h | h
 ·have:0≤ Y^12/A^11:=by positivity
  linarith
 ·have:Y≤ Y^12/A^11:=by
   rw [A18 (by positivity)]
   calc Y*A^11≤ Y*Y^11:=by gcongr
    _=_:=by ring
  linarith
def Psi (s:cs8) (B:ℝ) (T:ℕ) (q:A8):ℝ :=
 ∑ i∈ Finset.range s.cs7.card,8/√((s.cs7.card:ℝ)/2) *
  ((After s (2^i*T)).indicator (fun _=>1) q*(B+1+YY s (2^(i+1)*T) q)) +
 4*(After s (s.cs7.card/2)).indicator (fun _=>1) q
lemma ag7 {s:cs8} {B:ℝ} (hB:0≤ B) (T:ℕ) (q:A8) (i:ℕ) :
  0≤8/√((s.cs7.card:ℝ)/2) *
  ((After s (2^i*T)).indicator (fun _=>1) q*(B+1+YY s (2^(i+1)*T) q)):=by
 have:=ay7 s (2^(i+1)*T) q
 have:=cs9.F3 (After s (2^i*T)) q
 positivity
lemma cb8 {s:cs8} {B:ℝ} (hB:0≤ B) (T:ℕ) (q:A8):0≤ Psi s B T q :=
 B87 (B10 fun i _=>ag7 hB T q i)
  (A13 (by norm_num) (cs9.F3 _ _))
lemma cp3 {s:cs8} {a T:ℕ} (hT:1≤ T) (hB:0≤(s.cs7.card:ℝ)/2-a)
  {q g:A8} (hq:q.length=s.cs7.card) (hg:g <:+ q) (hTg:T < g.length)
  (ht:∃ t,t <:+ q∧ g.length < t.length∧ turn s t) :
  4*max (L (s.cs7.card-g.length) ((a:ℤ)-C7 s true g)) 0 ≤
   Psi s ((s.cs7.card:ℝ)/2-a) T q:=by
 obtain ⟨t,htq,hgt,htt⟩:=ht
 have hgl:g.length≤ s.cs7.card:=hq ▸ hg.length_le
 have htl:t.length≤ s.cs7.card:=hq ▸ htq.length_le
 have hsum:=B10 fun i (_:i∈ Finset.range s.cs7.card) =>
  ag7 (s:=s) hB T q i
 have hD':=cs9.F3 (After s (s.cs7.card/2)) q
 set x:ℤ:=(a:ℤ)-C7 s true g with hx
 unfold Psi
 rcases lt_or_ge (s.cs7.card/2) g.length with h1 | h1
 ·rw [A15 (show q∈ After s (s.cs7.card/2) from ⟨t,htq,by omega,htt⟩)]
  have:max (L (s.cs7.card-g.length) x) 0≤1:=B38 (au7 _ _) A71
  linarith
 ·set B:ℝ:=(s.cs7.card:ℝ)/2-a with hBdef
  set i:=Nat.log 2 (g.length/T) with hi
  have hdiv:g.length/T≠0:=(Nat.div_pos hTg.le hT).ne'
  have i1:2^i*T≤ g.length :=
   (Nat.mul_le_mul_right T (Nat.pow_log_le_self 2 hdiv)).trans (Nat.div_mul_le_self _ _)
  have i2:g.length≤2^(i+1)*T:=by
   have:g.length/T<2^(i+1):=C25 (by norm_num) _
   exact ((Nat.div_lt_iff_lt_mul hT).1 this).le
  have i3:i < s.cs7.card:=by
   have:i<2^i:=Nat.lt_two_pow_self
   have:2^i≤2^i*T:=Nat.le_mul_of_pos_right _ hT
   omega
  refine A19 ?_ (B76 (by positivity))
  refine A19 ?_ (B94 (fun i _=>ag7 (s:=s) hB T q i)
   (A36.2 i3))
  rw [A15 (show q∈ After s (2^i*T) from ⟨t,htq,by omega,htt⟩),A82]
  set Y:=YY s (2^(i+1)*T) q
  have hY : |cs9.wlk (leader s true) 0 g| ≤ Y:=cr7 hq hg i2
  set N:=s.cs7.card-g.length with hN
  have hN1:1≤ N:=by omega
  have hNr:(s.cs7.card:ℝ)/2≤ N:=by
   have:s.cs7.card≤2*N:=by omega
   have:(s.cs7.card:ℝ)≤2*N:=by exact_mod_cast this
   linarith
  have hr0:(0:ℝ) < s.cs7.card/2:=by
   have:(0:ℝ) < s.cs7.card:=by exact_mod_cast (by omega:0 < s.cs7.card)
   linarith
  have b1:=am9 s true a (h:=g) hgl
  rw [← bu5] at b1
  have b2 : |(N:ℝ)/2-(x:ℝ)| ≤ B+Y:=by
   rw [hN,hx,b1]
   have:=A44.1 hY
   rw [A44];push_cast;constructor <;> linarith
  have b3:=bt2 hN1 x
  have hY0:0≤ Y:=ay7 _ _ _
  have b4 : |L N x| ≤ 2*(B+1+Y)/√((s.cs7.card:ℝ)/2):=by
   refine b3.trans ?_
   have:√((s.cs7.card:ℝ)/2)≤ √(N:ℝ):=Real.sqrt_le_sqrt hNr
   have h0:=B14.2 hr0
   gcongr 2*?_ / ?_
   linarith
  have b5:max (L N x) 0 ≤ |L N x| := B38 (A30 _) (A29 _)
  calc _≤4*(2*(B+1+Y)/√((s.cs7.card:ℝ)/2)):=by linarith
   _=_:=by ring
lemma ck3 {s:cs8} {B:ℝ} (T:ℕ) (A:ℕ→ ℝ) (hA:∀ i,0 < A i) :
  ex s.cs7.card (Psi s B T) ≤
   ∑ i∈ Finset.range s.cs7.card,8/√((s.cs7.card:ℝ)/2) *
    ((B+1+A i)*cs9.pr s.cs7.card [] (After s (2^i*T)) +
     4^7*(Nat.factorial 12)*((2^(i+1)*T:ℕ):ℝ)^6/A i^11) +
   4*cs9.pr s.cs7.card [] (After s (s.cs7.card/2)):=by
 unfold ex Psi
 rw [cs9.C9,cs9.B7,cs9.Q8]
 refine A37 (A68 fun i _=>?_) A12
 rw [cs9.B7]
 refine A00 ?_ (by positivity)
 set D:=After s (2^i*T)
 set m:=2^(i+1)*T
 have h1:A9 s.cs7.card [] (fun q=>D.indicator (fun _=>(1:ℝ)) q*(B+1+YY s m q)) ≤
   A9 s.cs7.card [] fun q=>(B+1+A i)*D.indicator (fun _=>(1:ℝ)) q +
    YY s m q^12*(1/A i^11):=by
  refine cs9.C5 fun l _=>?_
  have:=trade (ay7 s m (l ++ [])) (hA i)
   (d:=D.indicator (fun _=>(1:ℝ)) (l ++ [])) (by
    by_cases h:l ++ []∈ D
    ·right;exact A15 h _
    ·left;exact A23 h _)
  rw [mul_one_div];linarith
 refine h1.trans ?_
 rw [cs9.C9,cs9.B7,cs9.al4]
 refine A37 A12 ?_
 rw [mul_one_div]
 have h2:=cm8 s m
 have:=hA i
 gcongr
 exact h2
lemma aw9 (c:ℝ) {p q:ℝ} (h:p < q) :
    ∃ N:ℕ,∀ n:ℕ,N≤ n→ c*(n:ℝ)^p≤(n:ℝ)^q:=by
  have h1:Filter.Tendsto (fun n:ℕ=>(n:ℝ)^(q-p)) Filter.atTop Filter.atTop :=
    (B02 (by linarith)).comp A55
  obtain ⟨N,hN⟩:=A92.1 (h1.eventually_ge_atTop c)
  refine ⟨N+1,fun n hn=>?_⟩
  have hn0:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
  calc c*(n:ℝ)^p≤(n:ℝ)^(q-p)*(n:ℝ)^p:=by
        gcongr;exact hN n (by omega)
    _=_:=by rw [← A21 hn0];congr 1;ring
lemma ax4 {x T:ℝ} (hx:1≤ x) (hT0:0 < T)
    (hT:T≤2*x^(2/3+0.065:ℝ)) :
    Real.exp (-(x^(0.37:ℝ))^2/(2*T)) ≤
      (Nat.factorial 31)*4^31*x^(-0.253:ℝ):=by
  have hx0:0 < x:=by linarith
  set y:ℝ:=x^(0.74-(2/3+0.065):ℝ)/4 with hy
  have hy0:0 < y:=by positivity
  have h1:y≤(x^(0.37:ℝ))^2/(2*T):=by
    rw [A18 (by positivity)]
    have e:(x^(0.37:ℝ))^2 =
        x^(0.74-(2/3+0.065):ℝ)*x^(2/3+0.065:ℝ):=by
      rw [← A16,← A25 hx0.le,← A21 hx0];norm_num
    rw [e]
    calc y*(2*T)≤ y*(2*(2*x^(2/3+0.065:ℝ))):=by gcongr
      _=_:=by rw [hy];ring
  have h2:y^31/(Nat.factorial 31)≤ Real.exp y:=B96 y hy0.le 31
  have hF:(0:ℝ) < Nat.factorial 31:=by exact_mod_cast Nat.factorial_pos 31
  generalize (Nat.factorial 31:ℝ)=F at h2 hF ⊢
  calc Real.exp (-(x^(0.37:ℝ))^2/(2*T))≤ Real.exp (-y):=by
        apply A60.2;rw [neg_div];linarith
    _=(Real.exp y)⁻¹:=B90 y
    _≤(y^31/F)⁻¹:=by gcongr
    _ = F * 4^31*x^(-(31*(0.74-(2/3+0.065))):ℝ):=by
        have e:(x^(0.74-(2/3+0.065):ℝ))^31 =
            x^(31*(0.74-(2/3+0.065)):ℝ):=by
          rw [← A16,← A25 hx0.le];congr 1;push_cast;ring
        rw [A51 hx0.le,← e,hy]
        field_simp
    _ ≤ _:=by
        gcongr
        norm_num
lemma block {x T B P C K:ℝ} (i:ℕ) (hx:1≤ x) (hC:0≤ C) (hK:0≤ K)
  (hT1:x^(2/3+0.065:ℝ)≤ T) (hT2:T≤2*x^(2/3+0.065:ℝ))
  (hB:B≤ x^(0.37:ℝ)+1)
  (hP0:0≤ P) (hP:P≤ C*x^(4/3:ℝ)/(2^i*T)^2) :
  (B+1+2^i*x^(0.3767:ℝ))*P +
   K*(2^(i+1)*T)^6/(2^i*x^(0.3767:ℝ))^11 ≤
  (4*C+4096*K)*x^(0.2467:ℝ)*(1/2)^i:=by
 have hx0:0 < x:=by linarith
 set t:=x^(2/3+0.065:ℝ) with ht
 set u:=x^(0.3767:ℝ) with hu
 set z:ℝ:=2^i with hz
 have hz1:1≤ z:=A27 (by norm_num)
 have hz0:0 < z:=by linarith
 have ht0:0 < t:=by positivity
 have hu1:1≤ u:=A49 hx (by norm_num)
 have hu0:0 < u:=by linarith
 have hBu:x^(0.37:ℝ)≤ u:=A32 hx (by norm_num)
 have e0:((1:ℝ)/2)^i=1/z:=by rw [hz,B99,one_pow]
 have e1:x^(4/3:ℝ)*u=x^(0.2467:ℝ)*t^2:=by
  rw [ht,hu,← A16,← A25 hx0.le,← A21 hx0,
   ← A21 hx0];norm_num
 have e2:t^6≤ x^(0.2467:ℝ)*u^11:=by
  rw [ht,hu,← A16,← A16,← A25 hx0.le,
   ← A25 hx0.le,← A21 hx0]
  exact A32 hx (by norm_num)
 set v:=x^(0.2467:ℝ) with hv
 have hv0:0 < v:=by positivity
 rw [e0]
 have p1:(B+1+z*u)*P≤4*C*v*(1/z):=by
  have hzu:u≤ z*u:=B05 hu0.le hz1
  calc (B+1+z*u)*P≤(4*(z*u))*P:=by gcongr;linarith
   _≤(4*(z*u))*(C*x^(4/3:ℝ)/(z*t)^2):=by
     have:C*x^(4/3:ℝ)/(z*T)^2≤ C*x^(4/3:ℝ)/(z*t)^2:=by
      gcongr
     gcongr;exact hP.trans this
   _=4*C*(x^(4/3:ℝ)*u)/(z*t^2):=by field_simp
   _=_:=by rw [e1];field_simp
 have p2:K*(2^(i+1)*T)^6/(z*u)^11≤4096*K*v*(1/z):=by
  have hT0:0≤ T:=ht0.le.trans hT1
  have e3:(2:ℝ)^(i+1)=z*2:=by rw [A54]
  rw [e3]
  calc K*(z*2*T)^6/(z*u)^11≤ K*(z*2*(2*t))^6/(z*u)^11:=by gcongr
   _=4096*K*t^6*z^6/(z*u)^11:=by ring
   _≤4096*K*(v*u^11)*z^6/(z*u)^11:=by gcongr
   _=4096*K*v*(1/z^5):=by field_simp
   _≤ _:=by
     gcongr
     exact B28 hz1 (by norm_num)
 linarith
lemma geom_le (r:ℕ):∑ i∈ Finset.range r,((1:ℝ)/2)^i≤2:=by
 rw [geom_sum_eq (by norm_num)]
 have:(0:ℝ)<(1/2)^r:=by positivity
 rw [div_le_iff_of_neg (by norm_num)];linarith
end High
set_option maxHeartbeats 1000000 in
lemma cl7 (hlate:cd9) (hP:ai8):cc5:=by
  intro κ lam hκ hlam _
  obtain ⟨C₁,hC₁⟩:=hlate
  set C:=max C₁ 0 with hCdef
  have hC0:0≤ C:=A03 _ _
  obtain ⟨K,hK⟩:∃ K:ℝ,K=4^7*(Nat.factorial 12):=⟨_,rfl⟩
  obtain ⟨F,hF⟩:∃ F:ℝ,F=(Nat.factorial 31)*4^31:=⟨_,rfl⟩
  have hK0:0≤ K:=by rw [hK];positivity
  have hF0:0≤ F:=by rw [hF];positivity
  obtain ⟨N₁,hN₁⟩:=High.aw9 (2*κ) (by norm_num:(2/3:ℝ)<1)
  obtain ⟨N₂,hN₂⟩:=High.aw9 κ (by norm_num:(2/3:ℝ)<5/6)
  obtain ⟨N₃,hN₃⟩:=High.aw9 8 (by norm_num:(2/3+0.065:ℝ)<1)
  refine ⟨32*(4*C+4096*K)+256*C+2*F,N₁+N₂+N₃+8,
    fun n s hn hE hS hb=>?_⟩
  have g1:=hN₁ n (by omega)
  have g2:=hN₂ n (by omega)
  have g3:=hN₃ n (by omega)
  rw [B13] at g1 g3
  have hx8:(8:ℝ)≤ n:=by exact_mod_cast (by omega:8≤ n)
  set x:ℝ:=(n:ℝ) with hxdef
  have hx:1≤ x:=by linarith
  have hx0:0 < x:=by linarith
  obtain ⟨hsub,hmiss⟩:=hE
  have hr:x/2≤ s.cs7.card:=by unfold ct4 at hmiss;linarith
  have hmiss':ct4 n s≤ x^(5/6:ℝ):=hmiss.trans g2
  set t:=x^(2/3+0.065:ℝ) with ht
  have ht1:1≤ t:=A49 hx (by norm_num)
  set T:=⌈t⌉₊ with hTdef
  have hT1:t≤ T:=B49 _
  have hT2:(T:ℝ)≤2*t:=by
    have:=B17 (by linarith:0≤ t);linarith
  have hTn:1≤ T:=by
    have:(1:ℝ)≤ T:=ht1.trans hT1
    exact_mod_cast this
  set w:=x^(0.37:ℝ) with hw
  have hw1:1≤ w:=A49 hx (by norm_num)
  unfold bl at hb
  have hq0:(0:ℝ)≤ qn n s:=A04 _
  set a:=⌊(s.cs7.card:ℝ)/2-w⌋₊ with ha
  have ha1:(a:ℝ)≤ s.cs7.card/2-w:=B21 (by linarith)
  have ha2:(s.cs7.card:ℝ)/2-w < a+1:=A77 _
  have ha3:qn n s≤ a:=B92 (by linarith)
  have haT:a+1+T≤ s.cs7.card:=by
    have:(a:ℝ)+1+T≤ s.cs7.card:=by linarith
    exact_mod_cast this
  set B:=(s.cs7.card:ℝ)/2-a with hB
  have hB0:w≤ B:=by linarith
  have hB1:B≤ w+1:=by linarith
  have h0:0 ∉ s.cs7:=fun h=>by simpa using hsub h
  have hh0:0≤ hh n:=C23 hx0.le _
  have key:=High.ck8 hP (s:=s) (a:=a) (T:=T) (θ:=-lam*hh n) (by nlinarith) h0 haT
    (High.cb8 (by linarith:0≤ B) T) fun q g hq hg hTg h =>
      High.cp3 hTn (by linarith) hq hg hTg h
  have anti:token s a≤ tk n s:=ap7 s (qn n s) a ha3 (by omega)
  have hpr:∀ J:ℕ,1≤ J →
      cs9.pr s.cs7.card [] (High.After s J)≤ C*x^(4/3:ℝ)/(J:ℝ)^2:=fun J hJ=>by
    refine (hC₁ n J s (by omega) hsub hmiss' hJ).trans ?_
    gcongr
    exact A07 _ _
  have hbad:cs9.pr T [] {k | B+cs9.wlk (leader s true) 0 k/2 < 1/2} ≤
      2*F*x^(-0.253:ℝ):=by
    refine (cs9.ad3 (B:={k | ∃ t,t <:+ k∧([]:A8).length≤ t.length ∧
      w ≤ |cs9.wlk (leader s true) ([]:A8).length t|}) fun l _ hl=>?_).trans
      ((cs9.ba3 _ _ _ (by linarith)).trans ?_)
    · refine ⟨_,A06,by simp,?_⟩
      have hl':B+cs9.wlk (leader s true) 0 (l ++ [])/2<1/2:=hl
      refine A19 ?_ (B64 _)
      simp only [A53];linarith
    · have:=High.ax4 hx (by linarith:(0:ℝ) < T) hT2
      rw [← hF,← hw] at this
      linarith
  have hloss:ex s.cs7.card (High.Psi s B T) ≤
      (32*(4*C+4096*K)+256*C)*x^(-0.253:ℝ):=by
    refine (High.ck3 T (fun i=>2^i*x^(0.3767:ℝ)) fun i=>by positivity).trans ?_
    rw [add_mul]
    refine A37 ?_ ?_
    · have hs1:x^(1/2:ℝ)/2≤ √((s.cs7.card:ℝ)/2):=by
        apply A62
        rw [B99,← A16,← A25 hx0.le]
        norm_num;linarith
      have hs2:8/√((s.cs7.card:ℝ)/2)≤16*x^(-(1/2):ℝ):=by
        have:0 < x^(1/2:ℝ):=by positivity
        calc _≤8/(x^(1/2:ℝ)/2):=by gcongr
          _=_:=by rw [A51 hx0.le];field_simp;norm_num
      calc _≤ ∑ i∈ Finset.range s.cs7.card,16*x^(-(1/2):ℝ) *
            ((4*C+4096*K)*x^(0.2467:ℝ)*(1/2)^i):=by
            refine A68 fun i _=>?_
            have hp:=hpr (2^i*T) (Nat.mul_pos (by positivity) hTn)
            push_cast at hp
            have hb:=High.block (K:=K) i hx hC0 hK0 hT1 hT2 hB1 (cs9.ak4 _ _ _) hp
            rw [← hK];push_cast
            refine A76 hs2 hb ?_ (by positivity)
            have:=cs9.ak4 s.cs7.card [] (High.After s (2^i*T))
            have:0≤ B:=by linarith
            positivity
        _ = 16*(4*C+4096*K)*(x^(-(1/2):ℝ)*x^(0.2467:ℝ)) *
            ∑ i∈ Finset.range s.cs7.card,((1:ℝ)/2)^i:=by
            rw [C28];refine A42 rfl fun i _=>by ring
        _ ≤ 16*(4*C+4096*K)*x^(-0.253:ℝ)*2:=by
            have:x^(-(1/2):ℝ)*x^(0.2467:ℝ)≤ x^(-0.253:ℝ):=by
              rw [← A21 hx0]
              exact A32 hx (by norm_num)
            have:=High.geom_le s.cs7.card
            gcongr
        _=_:=by ring
    · have hJ : x/8≤((s.cs7.card/2:ℕ):ℝ):=by
        have:(s.cs7.card:ℝ)≤2*((s.cs7.card/2:ℕ):ℝ)+1:=by
          exact_mod_cast (by omega:s.cs7.card≤2*(s.cs7.card/2)+1)
        linarith
      have hJ1:1≤ s.cs7.card/2:=by
        have:(1:ℝ)≤((s.cs7.card/2:ℕ):ℝ):=by linarith
        exact_mod_cast this
      calc _≤4*(C*x^(4/3:ℝ)/(x/8)^2):=by
            have:=hpr _ hJ1
            have h2:C*x^(4/3:ℝ)/((s.cs7.card/2:ℕ):ℝ)^2 ≤
              C*x^(4/3:ℝ)/(x/8)^2:=by gcongr
            linarith
        _ = 256*C*x^(-(2/3):ℝ):=by
            have:x^(4/3:ℝ)=x^(-(2/3):ℝ)*x^2:=by
              rw [← A16,← A21 hx0];norm_num
            rw [this];field_simp;ring
        _ ≤ _:=by
            gcongr
            norm_num
  nlinarith [key,anti,hbad,hloss]
lemma high:cc5:=cl7 late cg2
end TwoBasket
end
