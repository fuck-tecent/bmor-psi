import Conjectures.Goldbach.FfsumOdd.WideLifts
import Conjectures.Goldbach.FfsumOdd.Supply
import Conjectures.Goldbach.FfsumOdd.WindowSupply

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

/-! Count a given modulus once for each of its eligible prime factors. -/

open Pick

variable {v y s : ℕ} {E P : Poly}

theorem mul_mem (he : E ∈ moduli v y) (hp : P ∈ primes s)
    (hc : IsCoprime P E) (hs : y < s) :
    E*P ∈ moduli (v+s) y := by
  obtain ⟨he,hk,hr⟩ := mem_filter.mp he
  obtain ⟨hm,hi,hl⟩ := mem_primes.mp hp
  exact mem_filter.mpr ⟨mem_monics.mpr (monicAt_mul (mem_monics.mp he) ⟨hm,hl⟩),
    squarefree_mul_iff.mpr ⟨hc.symm.isRelPrime,hk,hi.squarefree⟩,
    hr.mul (prime_rough hp hs)⟩

theorem total_products (hs : y < s) (T : Poly → ℕ) :
    (∑ E ∈ moduli v y, ∑ P ∈ primes s,
      if IsCoprime P E then T (E*P) else 0) ≤
    (v+s)*∑ B ∈ moduli (v+s) y, T B := by
  let S := ((moduli v y) ×ˢ (primes s)).filter fun z => IsCoprime z.2 z.1
  let f := fun z : Poly × Poly => z.1*z.2
  have ht (z) (hz : z ∈ S) : f z ∈ moduli (v+s) y := by
    obtain ⟨hz,hc⟩ := mem_filter.mp hz
    obtain ⟨he,hp⟩ := mem_product.mp hz
    exact mul_mem he hp hc hs
  have hh : (∑ z ∈ S, T (f z)) =
      ∑ E ∈ moduli v y, ∑ P ∈ primes s,
        if IsCoprime P E then T (E*P) else 0 := by
    unfold S f
    rw [sum_filter,sum_product]
  rw [← hh,← sum_fiberwise_of_maps_to ht,mul_sum]
  refine sum_le_sum fun B hb => ?_
  have hm := mem_monics.mp (mem_filter.mp hb).1
  have h₀ := hm.1.ne_zero
  let R := S.filter fun z => f z = B
  have hP (z) (hz : z ∈ R) := (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
  have hc : R.card ≤ v+s := by
    refine le_trans ?_ ((factors_card h₀).trans hm.2.le)
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨hu,hi,-⟩ := mem_primes.mp (hP z hz)
      exact (mem_factors h₀).mpr ⟨hu,hi,by rw [← (mem_filter.mp hz).2];exact dvd_mul_left ..⟩
    · rintro ⟨E,P⟩ hz ⟨E',P'⟩ hz' (h : P = P')
      subst P'
      have hm := (mem_primes.mp (hP _ hz)).1
      have he : E*P = E'*P := (mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm
      exact Prod.ext (mul_right_cancel₀ hm.ne_zero he) rfl
  refine le_trans (sum_congr rfl (g := fun _ => T B) (fun z hz => by
    rw [(mem_filter.mp hz).2])).le ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

theorem incidence {α β : Type*} (S : Finset α) (T : Finset β) (f : β → Finset α) :
    (exceptions S T f).card*T.card ≤ 4*∑ P ∈ T, (f P).card := by
  let L := exceptions S T f
  have ht' : L.card*T.card ≤ 4*∑ J ∈ L, (T.filter fun P => J ∈ f P).card := by
    rw [mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun J hJ => ((mem_filter.mp hJ).2).le
  refine ht'.trans (Nat.mul_le_mul_left _ ?_)
  simp_rw [Finset.card_filter]
  rw [sum_comm]
  refine sum_le_sum fun P _ => ?_
  rw [← Finset.card_filter]
  exact card_le_card fun J hJ => (mem_filter.mp hJ).2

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

/-! Count shortages after allowing all choices of the auxiliary digits. -/

open Pick FqMonicThree.Jet FqMonicThree.RayApprox

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {E M P : Poly} {j a h N d k H U y u v s r : ℕ}
    (p : Panel D u v s r h j (M^𝓹).natDegree H U y)
include p

theorem wide_thin (F : Poly) (he : E ∈ moduli v y)
    (hm : M.Monic) (hy : y ≤ v) (hp : P ∈ primes s) (hc : IsCoprime P E)
    (hn : 2*(v+s)+d=N) (hd : 𝓹 ∣ d) (hl : j+(M^𝓹).natDegree+k=d)
    (hh : h+r=(v+s)+d+1) (b : BoxData (M^𝓹) j) :
    (thin (E*P) E F D a h H U u b).card * 𝓺^(s+min (v-u) r) ≤
      𝓺^(8*U)*(insufficient (E*P) M N j a k (k/𝓹) U H).card := by
  obtain ⟨-,hs,hr⟩ := mem_filter.mp (mul_mem he hp hc p.big)
  obtain ⟨he,-,hr'⟩ := mem_filter.mp he
  have hx := mem_monics.mp he
  have hu := p.scale
  have hw := p.cutoff
  have hb := p.big
  have hv : 2*v ≤ 𝓺^y := by
    refine (Nat.mul_le_mul (show 2 ≤ 𝓺^1 by rw [pow_one];have := order_ge;omega)
      (show v ≤ 𝓺^U from (Nat.le_add_right _ _).trans p.degrees)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right order_pos (by omega)
  have hV : 4 ≤ 𝓺^s := (by decide : 4 ≤ 3^2).trans
    ((Nat.pow_le_pow_left order_ge 2).trans (Nat.pow_le_pow_right order_pos (by omega)))
  refine wide_thin_bound F hx hr' hy hv hm hp hs hc.symm (rough_small hr (hm.pow _) p.small)
    hn hd hl hh p.order p.scale p.labels hV
    (fun _ hz => disjoint_square p.distinct hz _) ?_
    (fun t => (Nat.zero_le y).trans_lt (p.lower t)) p.length p.space
    (p.unit_floor hx hr' ⟨hm.pow _,rfl⟩) p.rayCost b
  intro x hx' hc'
  rw [IsCoprime.mul_right_iff] at hc'
  exact (hc'.1.mul_right (p.prime_coprime hp hx')).mul_right hc'.2

theorem wide_fail (F : Poly) (he : E ∈ moduli v y)
    (hm : M.Monic) (hy : y ≤ v) (hp : P ∈ primes s)
    (hn : 2*(v+s)+d=N) (hd : 𝓹 ∣ d) (hl : j+(M^𝓹).natDegree+k=d)
    (hh : h+r=(v+s)+d+1) :
    (failList E F (M^𝓹) D a h j H U u P).card * 𝓺^(s+min (v-u) r) ≤
      𝓺^(9*U)*(if IsCoprime P E then
      (insufficient (E*P) M N j a k (k/𝓹) U H).card else 0) := by
  by_cases hc : IsCoprime P E
  case neg => simp [failList,hc]
  rw [failList,ite_eq_left hc,ite_eq_left hc]
  have ht : Finite (BoxData (M^𝓹) j) := (Nat.card_pos_iff.mp
    (by rw [digits_card (hm.pow _) j]; positivity)).2
  let _ := Fintype.ofFinite (BoxData (M^𝓹) j)
  let L := fun b : BoxData (M^𝓹) j => thin (E*P) E F D a h H U u b
  have hs : shortage (E*P) E F (M^𝓹) D a h j H U u ⊆ univ.biUnion L := by
    intro J hJ
    obtain ⟨b,hb⟩ := (mem_shortage.mp hJ).2
    exact mem_biUnion.mpr ⟨b,mem_univ _,hb⟩
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)) ?_
  rw [sum_mul]
  refine (sum_le_sum fun b _ => wide_thin (a := a) p F he hm hy hp hc hn hd hl hh b).trans ?_
  rw [sum_const,smul_eq_mul,card_univ,← Nat.card_eq_fintype_card,digits_card (hm.pow _) j,
    ← mul_assoc,← pow_add]
  have := p.labels
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right order_pos (by omega))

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

/-! The exceptional pairs are sparse in the entire exterior grid. -/
open Pick

variable {v u s r y τ U A B T : ℕ}

theorem rare_numeric (ht : 2 ≤ U) (hv : v+u ≤ 𝓺^U) (hs : 3*s ≤ 𝓺^U)
    (hp : 0 < s) (hb : A*(primes s).card ≤ 4*B)
    (hh : B*𝓺^(s+min (v-u) r) ≤ 𝓺^(9*U)*((v+s)*T))
    (hT : T*𝓺^τ ≤ 𝓺^(2*(v+s)+12*U))
    (hτ : v-u+40*U ≤ min (v-u) r+τ) :
    A*𝓺^(14*U) ≤ 𝓺^(v+u) := by
  have h₀ : 4 ≤ 𝓺^U := (by decide : 4 ≤ 3^2).trans
    ((Nat.pow_le_pow_left order_ge 2).trans (Nat.pow_le_pow_right order_pos ht))
  have h₁ : v+s ≤ 𝓺^(2*U) := by
    rw [two_mul,pow_add]
    have := Nat.mul_le_mul_right (𝓺^U) h₀
    omega
  have hA : A*𝓺^s ≤ 𝓺^(2*U)*B := by
    refine (Nat.mul_le_mul_left _ (primes_floor s hp)).trans ?_
    rw [mul_left_comm,two_mul,pow_add]
    exact Nat.mul_le_mul hs (hb.trans (Nat.mul_le_mul_right _ h₀)) |>.trans_eq
      (mul_assoc _ _ _).symm
  let z := s+min (v-u) r
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 𝓺^(s+z+τ))
  calc
    _ = 𝓺^(14*U) * ((A*𝓺^s)*𝓺^z*𝓺^τ) := by rw [pow_add 𝓺 (s+z),pow_add 𝓺 s z];ring
    _ ≤ 𝓺^(14*U) * (𝓺^(2*U)*(B*𝓺^z)*𝓺^τ) := by
      rw [← mul_assoc (𝓺^(2*U)) B]
      gcongr
    _ ≤ 𝓺^(14*U) * (𝓺^(2*U)*(𝓺^(9*U)*(𝓺^(2*U)*T))*𝓺^τ) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (hh.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁)))))
    _ = 𝓺^(27*U)*(T*𝓺^τ) := by
      rw [show 27*U=14*U+2*U+9*U+2*U by omega]
      simp only [pow_add]
      ring
    _ ≤ 𝓺^(27*U)*𝓺^(2*(v+s)+12*U) := Nat.mul_le_mul_left _ hT
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      unfold z
      exact Nat.pow_le_pow_right order_pos (by omega)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ} {M : Poly}
    {j a h N d k H : ℕ}

theorem wide_rare (p : Panel D u v s r h j (M^𝓹).natDegree H U y)
    (hm : M.Monic) (hy : y ≤ v) (hn : 2*(v+s)+d=N) (hd : 𝓹 ∣ d)
    (hl : j+(M^𝓹).natDegree+k=d) (hh : h+r=(v+s)+d+1)
    (hτ : v-u+40*U ≤ min (v-u) r+τ)
    (hT : totalKeys (moduli (v+s) y) (fun B => insufficient B M N j a k (k/𝓹) U H) *
      𝓺^τ ≤ 𝓺^(2*(v+s)+2*(j+(M^𝓹).natDegree)+10*U)) :
    RareBound M D v y a h j H U u s := by
  intro F
  let f := fun E => failList E F (M^𝓹) D a h j H U u
  let T := fun B => (insufficient B M N j a k (k/𝓹) U H).card
  have hA := sum_le_sum (s := moduli v y) fun E _ =>
    incidence (monics u) (primes s) (f E)
  rw [← sum_mul,← mul_sum] at hA
  refine rare_numeric p.scale p.degrees p.primeCost ((Nat.zero_le y).trans_lt p.big)
    hA ?_ (hT.trans (Nat.pow_le_pow_right order_pos (by have := p.labels;omega))) hτ
  unfold totalKeys
  refine le_trans ?_ (Nat.mul_le_mul_left _ (total_products (v := v) p.big T))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun E he => ?_
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun _ hp => wide_fail p F he hm hy hp hn hd hl hh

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

/-! Pay for the auxiliary choices with the row scale. The smaller
scale V controls the labels. The larger scale a controls the variance. -/
open Windows

variable {m n L k V a b y x t h C : ℕ}

theorem order_four (hv : 2 ≤ V) : 4 ≤ 𝓺^V :=
  (by decide : 4 ≤ 3^2).trans ((Nat.pow_le_pow_left order_ge 2).trans
    (Nat.pow_le_pow_right order_pos hv))

theorem draw_price (hv : 2 ≤ V) (p : Cost.Bill m n k V) :
    drawCost m ≤ 𝓺^(2*V) := by
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul (order_four hv) p.weight

theorem all_prices (hv : 2 ≤ V) (p : Cost.Bill m n k V) (hL : L ≤ n) :
    L * badFee m n ≤ 𝓺^(10*V) := by
  unfold badFee
  refine (Nat.mul_le_mul (hL.trans p.small) (Nat.mul_le_mul
      (Nat.mul_le_mul (order_four hv) p.left) (Nat.pow_le_pow_left (draw_price hv p) 2))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right order_pos (by omega)

theorem divs_price (p : Cost.Bill m n k V) (hx : x ≤ n) (ha : V ≤ a) :
    divisorBound x a := by
  intro X hX hd
  exact (divisor_count k x X hX hd (monicDivs X) (fun _ hz =>
    (mem_monicDivs hX).mp hz)).trans ((p.divs x hx).trans (Nat.pow_le_pow_right order_pos ha))

theorem balanced_price (hv : 2 ≤ V) (hA : C ≤ V) (hn : n ≤ C*V)
    (p : Cost.Bill m n k V) (hb : b ≤ n) (hy : 5000*V ≤ y) (ht : t ≤ n) :
    2*leftPrice m t*leftLoss b y ≤ 𝓺^y := by
  have h₁ : 2 ≤ 𝓺^V := (show 2 ≤ 4 by decide).trans (order_four hv)
  have h₂ : 𝓺 ≤ 𝓺^V := by
    simpa using (Nat.pow_le_pow_right order_pos (show 1 ≤ V by omega))
  have h₃ : b/(y+1) ≤ V := Nat.div_le_of_le_mul (hb.trans
    (hn.trans (Nat.mul_le_mul_right V (show C ≤ y+1 by omega))))
  have h₄ : 2^(b/(y+1)) ≤ 𝓺^V := (Nat.pow_le_pow_left (by have := order_ge;omega : 2 ≤ 𝓺) _).trans
    (Nat.pow_le_pow_right order_pos h₃)
  have h₅ : 2*2^(b/(y+1))*𝓺+1 ≤ 𝓺^(4*V) := by
    have h₆ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₄) h₂
    rw [← pow_add,← pow_add] at h₆
    have h₇ := Nat.mul_le_mul_right (𝓺^(V+V+V)) h₁
    rw [← pow_add,show V+(V+V+V)=4*V by omega] at h₇
    have : 0 < 𝓺^(V+V+V) := by positivity
    omega
  have h₆ : leftPrice m t ≤ 𝓺^V := (Nat.mul_le_mul_left _ ht).trans p.left
  refine (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₆)
    (Nat.mul_le_mul (hb.trans p.small) h₅)).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right order_pos (by omega)

theorem sample_price (hc : 0 < C) (p : Cost.Bill (Cost.arity C) n k V)
    (ha : 8*V ≤ a) (hn : n ≤ C*a) (hf : Fit (Cost.arity C) t h)
    (hh : h ≤ n) (ht : t ≤ n) :
    samplePrice (Cost.arity C) t h ^ 2 ≤ 𝓺^a := by
  let m := Cost.arity C
  have hn' : 0 < n := hf.positive.trans_le ht
  have h₀ : 0 < m := by unfold m Cost.arity;have := char_pos;positivity
  have hcap : cap m t ≤ a-4*V := by
    apply Cost.fit_cap hf h₀
    have h₁ := Nat.mul_le_mul_left C (by omega : a ≤ 2*(a-4*V))
    rw [mul_left_comm C] at h₁
    have h₂ := Nat.le_mul_of_pos_left (C*(a-4*V)) char_pos
    unfold Cost.arity
    rw [mul_assoc,mul_assoc]
    omega
  have h₁ : n^m * (6*n)^m ≤ 𝓺^V := by
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left (n^m)
      (show 0 < price m^m by unfold price;positivity))).trans p.right
  have h₂ : t^m*(h+2)^(2*m) ≤ (𝓺^V)^2 := by
    refine le_trans ?_ (Nat.pow_le_pow_left h₁ 2)
    rw [mul_pow,show 2*m=m*2 by omega,pow_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left ht _).trans
      (by simpa using (Nat.pow_le_pow_right (by positivity : 0 < n^m) (by decide : 1 ≤ 2))))
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega : h+2 ≤ 6*n) _) _)
  change (t^m * 𝓺^(3*(m+1)*t) * (h+2)^(2*m))^2 ≤ _
  rw [mul_right_comm,mul_pow,← pow_mul 𝓺]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₂ 2)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right order_pos
  unfold cap at hcap
  rw [show 3*(m+1)*t*2 = 6*(m+1)*t by ring]
  omega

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

/-! A convenient criterion for the shift, the degree split and
the auxiliary recurrences to be compatible. -/

open Windows

variable {M : Poly} {n b d j F D G y a τ w h x k C A V : ℕ}

structure Layout (M : Poly) (n b d j F D G y a τ : ℕ) : Prop where
  prime : 5 ≤ 𝓹
  total : 2*b+d=n
  multiple : d=𝓹*D
  free : j+(M^𝓹).natDegree+F=d
  ample : 3*G ≤ D
  enough : 3*G+τ+20*a ≤ 𝓹*G
  small : 𝓹*G ≤ D+τ+21*a

structure Span (b d j i D a τ x : ℕ) : Prop where
  wide : b+2*D+τ+50*a ≤ x
  deep : x+2*D+τ+50*a ≤ b+d
  step : x+j+i+D+τ+22*a ≤ d

structure Funds (M : Poly) (C A n d j y a V : ℕ) : Prop where
  positive : 0 < C
  cutoff : y ≤ a
  big : A ≤ V
  large : Cost.Large C A V
  scope : Cost.Scope C A n d j M.natDegree y a V
  monic : M.Monic

variable (l : Layout M n b d j F D G y a τ) (q : Funds M C A n d j y a V)

include q in
theorem Funds.fit : 2 ≤ V ∧ 𝓹 ≤ V ∧ 8*V ≤ a ∧ y ≤ a :=
  ⟨(show 2 ≤ 𝓹 by have := char_ge;omega).trans q.large.1,q.large.1,
    (show 8*V ≤ 5000*V by omega).trans (q.scope.cutoff.trans q.cutoff),q.cutoff⟩

include q in
theorem Funds.price : Cost.Bill (Cost.arity C) n (4*A) V := q.large.2.2 n q.scope.total

include l in
theorem Layout.obs : M.natDegree+F/𝓹 ≤ D := by
  apply Nat.le_of_mul_le_mul_left _ char_pos
  rw [mul_add,← natDegree_pow,← l.multiple]
  have := (char_div F).1
  have := l.free
  omega

include l in
theorem Layout.order : D ≤ d ∧ F ≤ d ∧ d ≤ n := by
  have := l.total
  have := l.free
  have h₁ := (Nat.le_mul_of_pos_left D char_pos).trans_eq l.multiple.symm
  omega

include l q in
theorem Layout.budget (sp : Span b d j (M^𝓹).natDegree D a τ x) (hw : b+w=x)
    (hh : x+(b+h)=n) (hk : k=F-x) :
    ∃ g t, Budget M b w h k D (F/𝓹) g t y a G τ := by
  let g := (w-y)/𝓹
  let t := D+1-g
  obtain ⟨hv,hp,ha,hy⟩ := q.fit
  have h₁ := sp.wide
  have h₂ := sp.deep
  have h₃ := sp.step
  have ho := l.obs
  have hn := l.total
  have hd := l.multiple
  have hf := l.free
  have hl := l.small
  have hG := l.ample
  have hi : j+b+𝓹*M.natDegree+k=h := by rw [← natDegree_pow];omega
  have h₄ : 𝓹*g ≤ w-y ∧ w-y < 𝓹*g+𝓹 := char_div _
  have hg : g ≤ D := (Nat.mul_le_mul_left_iff char_pos).mp (by omega)
  have h₅ : 𝓹*g+𝓹*t=d+𝓹 := by
    rw [← mul_add,show g+t=D+1 by unfold t;omega,mul_add,mul_one,← hd]
  refine ⟨g,t,l.prime,by omega,hy,by omega,?_,ho,by omega,by unfold t;omega,
    by omega,by omega,by omega,?_,by omega,l.enough,by omega,by omega,?_⟩
  · rw [show b+w+k=F by omega]
  · rcases min_choice g t with ht|ht <;> rw [ht] <;> omega
  · obtain ⟨hD,-,hd'⟩ := l.order
    have h₆ : D+1 ≤ n := by omega
    refine (Nat.mul_le_mul (h₆.trans q.price.small)
      (le_trans (by omega : F/𝓹+1 ≤ n) q.price.small)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right order_pos (by omega)

end
end OddGoldbach.Critical.Wide

end
