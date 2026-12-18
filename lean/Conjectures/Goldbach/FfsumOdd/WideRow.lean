import Conjectures.Goldbach.FfsumOdd.WideExceptions
import Conjectures.Goldbach.FfsumOdd.UniformRows

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
In the remaining range reserve thirty characteristic multiples of
the smoothness bound, then use all remaining slots for the multiplier.
-/
open Pick

variable {N A u v m e h f a r Δ : ℕ}

structure Choice (m Δ a r : ℕ) : Prop where
  cap : r < Δ
  many : 1000*a ≤ r
  low : (𝓹-1)*r+30*(𝓹*a) ≤ m
  high : m ≤ (𝓹-1)*r+31*(𝓹*a)

theorem slots_exist (ha : 1 ≤ a) (hm : 10000*(𝓹*a) ≤ m)
    (hu : m < (𝓹-1)*Δ + 30*(𝓹*a)) :
    ∃ r, Choice m Δ a r := by
  let r := (m-30*(𝓹*a))/(𝓹-1)
  have hp : 0 < 𝓹-1 := by have := char_ge;omega
  have hl : (𝓹-1)*r ≤ m-30*(𝓹*a) := Nat.mul_div_le _ _
  have ht : m-30*(𝓹*a) < (𝓹-1)*(r+1) := Nat.lt_mul_div_succ _ hp
  rw [mul_add,mul_one] at ht
  have h₁ := Nat.le_mul_of_pos_right 𝓹 ha
  refine ⟨r,(Nat.mul_lt_mul_left hp).mp (by omega),?_,by omega,by omega⟩
  apply (Nat.mul_le_mul_left_iff hp).mp
  have h₂ := Nat.mul_le_mul_right a (Nat.sub_le 𝓹 1)
  rw [mul_left_comm]
  omega

theorem wide_lengths (q : RowArea N u v m e h f) (hl : 1 ≤ a)
    (p : Choice m (v-u) a r) :
    ∃ s c d n, Lengths N u v m h a (v-u) s r c d n := by
  let w := h+r-(v+𝓹*a+1)
  let s := 𝓹*a + w % 𝓹
  let c := (m+(𝓹-1)-(s+(𝓹-1)*r))/𝓹
  let d := h+r-(v+s+1)
  have hq := q.separated
  have hs := p.low
  have h₁ := q.right
  have h₂ := q.right'
  have h₃ := q.exterior
  have h₄ := q.free
  have h₅ := Cost.scaled a
  have h₆ := Nat.le_mul_of_pos_right 𝓹 hl
  have h₇ := Nat.mod_lt w char_pos
  have h₈ := p.many
  have h₉ : s+(𝓹-1)*r+24*(𝓹*a) ≤ m := by unfold s;omega
  have hj := Nat.le_mul_of_pos_left r (show 0 < 𝓹-1 by have := char_ge;omega)
  have hm : m ≤ s+(𝓹-1)*r+𝓹*c ∧ s+(𝓹-1)*r+𝓹*c ≤ m+(𝓹-1) := by
    obtain ⟨h₁',h₂'⟩ := char_div (m+(𝓹-1)-(s+(𝓹-1)*r))
    dsimp only [c]
    omega
  have hc : 20*a ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ char_pos
    rw [show 𝓹*(20*a) = 20*(𝓹*a) by ring]
    omega
  have hd : 𝓹 ∣ d := by
    refine ⟨w/𝓹,?_⟩
    have h₀ := Nat.mod_add_div w 𝓹
    have hw : w = h+r-(v+𝓹*a+1) := rfl
    unfold d s
    omega
  have hh : s ≤ N := by omega
  have hs' : 𝓹*a ≤ s := Nat.le_add_right _ _
  have hc' : c ≤ N := by
    have := Nat.le_mul_of_pos_left c char_pos
    omega
  have hr : r ≤ N := by omega
  have ht : h+r=v+s+d+1 := by unfold d;omega
  refine ⟨s,c,d,2*(v+s)+d,?_⟩
  exact ⟨by omega,hs',by unfold s;omega,by omega,hm.1,hm.2,hd,ht,rfl,hc,by omega,
    by omega,hc',by omega,hh,hr⟩

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-! From intervals satisfying elementary degree inequalities to
a bound for the total number of exceptional residue classes. -/

open Windows

variable {M : Poly} {n b d j F D G y a τ w h x k C A V : ℕ} {L : Finset ℕ}
    (l : Layout M n b d j F D G y a τ) (q : Funds M C A n d j y a V)

include q in
theorem Funds.mark : 0 < Cost.markSize (Cost.arity C) d := by
  have h₀ := (Cost.scale_budgets q.scope.room q.large.2.1).2.1
  exact lt_of_lt_of_le (by have h := char_pos;have := h.trans_le q.large.1;positivity) h₀

include q in
theorem Funds.labels : j+(M^𝓹).natDegree ≤ V := by rw [natDegree_pow];exact q.scope.head

include l q in
theorem Layout.level (sp : Span b d j (M^𝓹).natDegree D a τ x)
    (hw : b+w=x) (hh : x+(b+h)=n) :
    ∃ t t', Cost.markSize (Cost.arity C) d-1 < t ∧ t ≤ n ∧
    Level M b w h (F-x) (F/𝓹) G y j (Cost.arity C) t t' a y a := by
  obtain ⟨hv,hp,ha,hy⟩ := q.fit
  obtain ⟨-,hmin,hbox⟩ := Cost.scale_budgets q.scope.room q.large.2.1
  have hs : d/𝓹 = D := by rw [l.multiple,Nat.mul_div_cancel_left _ char_pos]
  have h₁ := sp.wide
  have h₂ := sp.deep
  have h₃ := sp.step
  have ho := l.obs
  have hn := l.total
  have hf := l.free
  have hl := l.small
  have hj := q.labels
  have h₄ := Cost.scaled V
  have h₅ := q.mark
  have h₆ := (q.scope.head.trans (Nat.le_refl V))
  have h₇ := Nat.le_mul_of_pos_left M.natDegree char_pos
  obtain ⟨t,ht,ht',ht₀,ht₁,ht₂⟩ := Cost.degree_cap q.positive q.scope.smooth
    (by omega : d/𝓹 ≤ b+w) (by omega) hmin hbox
  obtain ⟨u,hu,hu',_,hu₁,hu₂⟩ := Cost.degree_cap q.positive q.scope.smooth
    (by omega : d/𝓹 ≤ b+h) (by omega) hmin hbox
  have hw' := sample_price q.positive q.price ha q.scope.smooth hu (by omega) hu₁
  refine ⟨t,u,by omega,ht₁,⟨q.monic,l.prime,hu,hw',?_,by omega,by omega⟩,?_,by omega,
    by omega,by omega,?_,ht,by omega,le_rfl,by omega,
    balanced_price hv q.big q.scope.total q.price (by omega) q.scope.cutoff ht₁,ht',hu'⟩
  · rw [show b+w+(F-x)=F by omega]
  · rw [← natDegree_pow];omega
  · refine (Nat.mul_le_mul (Nat.mul_le_mul (draw_price hv q.price)
      (Nat.pow_le_pow_right order_pos hj)) ((show b ≤ n by omega).trans q.price.small)).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right order_pos (by have := q.scope.cutoff;omega)

include l q in
theorem Layout.splits (sp : ∀ x ∈ L, Span b d j (M^𝓹).natDegree D a τ x) :
    Splits M n j b y a F (F/𝓹) (Cost.arity C) (Cost.markSize (Cost.arity C) d-1) τ L := by
  have h₀ := l.free
  have h₁ := l.total
  constructor
  · intro x hx
    have := (sp x hx).step
    omega
  intro x hx
  have h₂ := (sp x hx).wide
  have h₃ := (sp x hx).step
  let w := x-b
  let h := n-(x+b)
  have hw : b+w=x := by unfold w;omega
  have hh : x+(b+h)=n := by unfold h;omega
  obtain ⟨g,i,hg⟩ := l.budget q (sp x hx) hw hh rfl
  obtain ⟨t,t',ht₀,ht₁,ht⟩ := l.level q (sp x hx) hw hh
  exact ⟨w,h,G,y,t,t',a,D,g,i,hw,hh,ht₀,ht₁,ht,hg,
    divs_price q.price (by omega) (by have := q.fit.2.2.1;omega)⟩

include l q in
theorem Layout.total_bound (sp : ∀ x ∈ L, Span b d j (M^𝓹).natDegree D a τ x)
    (hL : L.card=a) (ha : a ≤ n) :
    totalKeys (moduli b y) (fun B => insufficient B M n j a F (F/𝓹)
        V (Cost.marginalPrice C*n)) * 𝓺^τ ≤
      𝓺^(2*b+2*(j+(M^𝓹).natDegree)+10*V) := by
  have hv := q.fit.1
  have hy := q.scope.cutoff.trans q.cutoff
  exact (l.splits q sp).small (by omega) (length_fee q.scope.aspect q.mark (by omega))
    (all_prices hv q.price (hL.le.trans ha))

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-! The short factor and the recurrence cutoff have room at both
ends of a complete interval of length a. -/

open Pick

variable {N u v m e h f a r s c d n D G j V y τ F : ℕ} {M : Poly}

theorem rank_cut (hp : 5 ≤ 𝓹) (ha : 𝓹 ≤ a) (hd : d=𝓹*D)
    (h : 3*D+3*(τ+21*a) ≤ d) :
    ∃ G, 3*G ≤ D ∧ 3*G+τ+20*a ≤ 𝓹*G ∧ 𝓹*G ≤ D+τ+21*a := by
  let G := (τ+20*a)/(𝓹-3)+1
  have hp' : 0 < 𝓹-3 := by omega
  have h₁ : τ+20*a < (𝓹-3)*G := Nat.lt_mul_div_succ _ hp'
  have h₂ : (𝓹-3)*G ≤ τ+20*a+(𝓹-3) := by
    unfold G
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h₃ : (𝓹-3)*D+3*D=d := by rw [← add_mul,Nat.sub_add_cancel (by omega),hd]
  have h₄ : (𝓹-3)*G+3*G=𝓹*G := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  have h₅ : 3*G ≤ D := by
    apply (Nat.mul_le_mul_left_iff hp').mp
    rw [mul_left_comm]
    omega
  exact ⟨G,h₅,by omega,by omega⟩

theorem interval_exists (hp : 5 ≤ 𝓹) (ha : 𝓹 ≤ a) (hb : j+(M^𝓹).natDegree ≤ a)
    (hs : s ≤ 𝓹*a+(𝓹-1)) (hu : u ≤ v)
    (hl : d+s+1 ≥ m+r) (hm : 3*(v-u)+u+10000*(𝓹*a) ≤ m)
    (hr : r < v-u) (hD : D ≤ r+30*a) (hd : d=𝓹*D)
    (hf : j+(M^𝓹).natDegree+F=d) (hn : 2*(v+s)+d=n)
    (ht : τ=v-u-r+100*a) :
    ∃ G L, Layout M n (v+s) d j F D G y a τ ∧
      (∀ x ∈ L, Span (v+s) d j (M^𝓹).natDegree D a τ x) ∧ (L : Finset ℕ).card=a := by
  have h₀ := Cost.scaled a
  have h₁ := Nat.le_mul_of_pos_right 𝓹 (show 0 < a by omega)
  obtain ⟨G,hG,hg,hg'⟩ := rank_cut (τ := τ) hp ha hd (by omega)
  let start := (v+s)+2*D+τ+50*a
  refine ⟨G,Ico start (start+a),⟨hp,hn,hd,hf,hG,hg,hg'⟩,?_,?_⟩
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_Ico.mp hx
    unfold start at hx hx'
    exact ⟨hx,by omega,by omega⟩
  · rw [Nat.card_Ico]
    omega

theorem degree_limit (g : RowArea N u v m e h f) (p : Choice m (v-u) a r)
    (w : Lengths N u v m h a (v-u) s r c d n)
    (hd : d=𝓹*D) : D ≤ r+30*a := by
  have hs := w.prime
  have hh := w.diff
  have hg := g.right'
  have ht := p.high
  have h₁ : (𝓹-1)*r+r=𝓹*r := by
    simpa using (add_mul (𝓹-1) 1 r).symm.trans
      (by rw [Nat.sub_add_cancel char_pos])
  apply (Nat.mul_le_mul_left_iff char_pos).mp
  rw [mul_add,mul_left_comm 𝓹 30 a]
  omega

theorem range_data (hp : 5 ≤ 𝓹) (ha : 𝓹 ≤ a)
    (g : RowArea N u v m e h f) (p : Choice m (v-u) a r)
    (w : Lengths N u v m h a (v-u) s r c d n)
    (hm : 3*(v-u)+u+10000*(𝓹*a) ≤ m) (hb : j+(M^𝓹).natDegree ≤ a)
    (ht : τ=v-u-r+100*a) :
    ∃ D G F L, Layout M n (v+s) d j F D G y a τ ∧
      (∀ x ∈ L, Span (v+s) d j (M^𝓹).natDegree D a τ x) ∧ (L : Finset ℕ).card=a := by
  have hh := g.right
  have hu := g.separated
  have hw := w.diff
  have h₀ := w.base
  obtain ⟨D,hD⟩ := w.mod
  have hf : j+(M^𝓹).natDegree+(d-(j+(M^𝓹).natDegree))=d := by omega
  obtain ⟨G,L,l,hs,hl⟩ := interval_exists (y := y) hp ha hb w.prime' (show u ≤ v by omega)
    (by omega : d+s+1 ≥ m+r) hm p.cap (degree_limit g p w hD) hD hf w.total ht
  exact ⟨D,G,_,L,l,hs,hl⟩

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-! Use the same sieve and local density estimate with the
shorter multiplier and the global exception list. -/

open Pick Filter
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s K c n V : ℕ}
variable {f a j z : ℕ} {D : Fin z → ℕ}

theorem available (hp : 5 ≤ 𝓹) (g : RowArea N u v m e h f)
    (p : RowScale N A Q b k V y a K j) (hQ : 160000*Q ≤ V)
    (hm : 3*(v-u)+u+10000*(𝓹*a) ≤ m) (hc : Choice m (v-u) a r)
    (w : Lengths N u v m h a (v-u) s r c d n)
    (q : Panel D u v s r h (labelLength h v m j) ((fixedMod j)^𝓹).natDegree
        (Cost.marginalPrice K*n) V y) :
    RareBound (fixedMod j) D v y a h (labelLength h v m j)
      (Cost.marginalPrice K*n) V u s := by
  have h₀ := p.sparse
  have h₁ := p.cutoff
  have h₂ := p.large.1
  have h₃ := hc.many
  have h₄ := hc.cap
  have h₅ := w.total
  have h₆ := w.base
  have hK : 0 < K := by rw [p.cost];exact Nat.mul_pos (by decide) p.pos
  have hA : Funds (fixedMod j) K (160000*Q) n d (labelLength h v m j) y a V :=
    ⟨hK,by omega,hQ,p.large,p.scope g w,fixedMod_monic j⟩
  let τ := v-u-r+100*a
  obtain ⟨d',G,F,L,l,sp,hL⟩ := range_data (y := y) hp (by omega) g hc w hm
    (q.labels.trans (by omega)) (show τ=v-u-r+100*a from rfl)
  exact wide_rare q (fixedMod_monic j) (by omega) w.total w.mod l.free w.diff
    (by unfold τ;omega) (l.total_bound hA sp hL (by omega))

theorem wide_uniform (A B D : ℕ) (ha : 0 < A) (hchar : 5 ≤ 𝓹) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {u v m e h f : ℕ},
      RowArea N u v m e h f →
      3*(v-u)+u+10000*(𝓹*(N/A)) ≤ m →
      m < (𝓹-1)*(v-u)+30*(𝓹*(N/A)) →
      Estimate u v m e h (N/Q) f (1/(Q:ℝ)^B) (1/(N:ℝ)^D) := by
  let K := 16*A
  have hk : 0 < K := by unfold K;positivity
  let C := Cost.marginalPrice K
  filter_upwards [rate_enough C B ha,eventually_ge_atTop 1,
    (div_to_top K hk).eventually (eventually_ge_atTop 1),
    (div_to_top K hk).eventually (eventually_ge_atTop (Cost.baseLength K))]
    with Q hr hq hk₀ hk₁
  have hp : 0 < rankFactor A := by unfold rankFactor;positivity
  obtain ⟨j,hj⟩ := exists_flat (4*A+3) (rankFactor A) (Q/K) hp (positive_rate (Q/K))
  have ht : Tendsto (fun N : ℕ => N/Q/5000) atTop atTop :=
    (div_to_top 5000 (by decide)).comp (div_to_top _ hq)
  filter_upwards [scales ha hq hk₀ hk₁ j,ht.eventually (eventually_ge_atTop (160000*Q)),
    residue_decay (factorCap C Q) ((𝓺:ℝ)^Pick.width j) D]
    with N p hQ hl u v m e h f g hm hu
  obtain ⟨r,hc⟩ := slots_exist p.positive ((Nat.le_add_left _ _).trans hm) hu
  obtain ⟨s,c,d,n,w⟩ := wide_lengths g p.positive hc
  obtain ⟨z,D₀,hd,q⟩ := p.choose_slots g w
  let params := RowScale.params hd q hj p g w (available hchar g p hQ hm hc w q)
  have hM : params.multiplier ≤ factorCap C Q := p.cap w
  intro F
  refine params.estimate (F := F) (η := 1/(Q:ℝ)^B) (τ := 1/(N:ℝ)^D) g.left g.right g.left' ?_ ?_
  · exact (mul_le_mul_of_nonneg_right hM (add_nonneg
      (positive_rate _).le (positive_rate _).le)).trans hr
  · have hv := g.exterior
    have hf := g.target
    have hy := p.ymax
    have hx := g.free
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := p.maximums g w
    exact hl params.multiplier_nonneg hM (Nat.cast_nonneg _) (p.power_bound w) p.height
      (show f ≤ 8*N by omega) (show v ≤ 8*N by omega) h₃ h₄ h₀
      (show m ≤ 8*N by omega) h₁ h₂ (show N/Q ≤ 8*N by omega) w.max

end
end OddGoldbach.Critical.Wide

end
