import Mathlib
import Conjectures.Erdos.P52.Part042
import Conjectures.Erdos.P52.Part043
import Conjectures.Erdos.P52.Part044
import Conjectures.Erdos.P52.Part045
import Conjectures.Erdos.P52.Part047

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace PacketGrowth
noncomputable section
open Classical Finset PacketParameters ChartIndex ProbeSamples
open Real (log exp)

variable {ι I α b U W : Type} [Fintype ι] [DecidableEq ι] [Fintype I]
  [Fintype b] [Fintype α] [Fintype U] [Fintype W]
  {t n C r h A c a f l d : ℕ} {ζ v H : ℝ}

set_option maxHeartbeats 4000000 in
lemma cheap (hl : 1 ≤ l) (hc : 0 < c)
    (ha : 0 < a) (hd : a ≤ c*(l^2)^f) :
    log a ≤ c + (f:ℝ)*(2*l) := by
  have h := Real.log_le_log (by positivity : (0:ℝ) < a) (Nat.cast_le.mpr hd)
  push_cast at h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<c)]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<l)]

def Tall (v : ℝ) (u w d t : ℕ) :=
  v * (1 + log u + log w + log d) ≤ t

set_option maxHeartbeats 4000000 in
lemma tall (q : ℕ) (hq : 0 < q) (c f : ℕ) (hc : 0 < c) (v : ℝ) :
    ∃ t > 0, q ∣ t ∧ ∀ u w d : ℕ, 0 < w → w ≤ u → u ≤ c*t^f →
      0 < d → d ≤ c*t^f → Tall v u w d t := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|v| * (1 + 3*((c:ℝ) + f*2)))
  have hk' : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hk)
  let l := q*k
  have hl := Nat.le_mul_of_pos_left k hq
  have hn : 1 ≤ l := hk'.trans_le hl
  refine ⟨l^2,by positivity,(Nat.dvd_mul_right q k).trans (dvd_pow_self l (by decide)),?_⟩
  intro u w d hw hwu hu hd hd'
  have hn' : (1:ℝ) ≤ l := by exact_mod_cast hn
  have hb := cheap hn hc (hw.trans_le hwu) hu
  have he := cheap hn hc hw (hwu.trans hu)
  have hf := cheap hn hc hd hd'
  have hg : 0 ≤ 1 + log u + log w + log d := by
    linarith [Real.log_natCast_nonneg u,Real.log_natCast_nonneg w,Real.log_natCast_nonneg d]
  unfold Tall
  refine (mul_le_mul_of_nonneg_right (le_abs_self v) hg).trans ?_
  calc
    _ ≤ |v| * ((1 + 3*((c:ℝ) + f*2))*l) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      nlinarith [Nat.cast_nonneg (α:=ℝ) c]
    _ = |v| * (1 + 3*((c:ℝ) + f*2))*l := (mul_assoc ..).symm
    _ ≤ (l:ℝ)*l :=
      mul_le_mul_of_nonneg_right (hk.le.trans (Nat.cast_le.mpr hl)) (Nat.cast_nonneg _)
    _ = _ := by rw [Nat.cast_pow,sq]

set_option maxHeartbeats 4000000 in
lemma order_eq (ι : Type) [Fintype ι] [DecidableEq ι] (n t : ℕ) :
    order ι n t = (2*n*slots ι)*t := by unfold order; ring

set_option maxHeartbeats 4000000 in
lemma order_ge (ι : Type) [Fintype ι] [DecidableEq ι] (hn : 0 < n) (t : ℕ) :
    t ≤ order ι n t := by
  rw [order_eq]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by positivity) (slots_pos ι))

set_option maxHeartbeats 4000000 in
lemma combine (b c t f g : ℕ) (ht : 0 < t) :
    b*t^f ≤ (1+b+c)*t^(f+g) ∧ c*t^g ≤ (1+b+c)*t^(f+g) := by
  constructor <;> apply Nat.mul_le_mul (by omega) <;>
    apply Nat.pow_le_pow_right ht <;> omega

set_option maxHeartbeats 4000000 in
theorem choose (ι : Type) [Fintype ι] [DecidableEq ι] (n C A q l f g : ℕ)
    (hq : 0 < q) (v : ℝ) :
    ∃ t > 0, q ∣ t ∧ ∀ u w d : ℕ, 0 < w → w ≤ u →
      u ≤ A*(order ι n t + 1)^f →
      0 < d → d = l * (count ι C t)^g → Tall v u w d t := by
  let b := A*(2*n*slots ι+1)^f
  let c := l * (rate ι C)^g
  obtain ⟨t,ht,hqt,h⟩ := tall q hq (1+b+c) (f+g) (by omega) v
  refine ⟨t,ht,hqt,?_⟩
  intro u w d hw hwu hu hd hd'
  obtain ⟨h₁,h₂⟩ := combine b c t f g ht
  refine h u w d hw hwu (hu.trans (le_trans ?_ h₁)) hd (hd'.le.trans (le_trans ?_ h₂))
  · unfold b
    rw [order_eq,mul_assoc A,← mul_pow,add_mul,one_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · unfold c count
    rw [mul_pow,mul_assoc]

set_option maxHeartbeats 4000000 in
lemma transfer (hh : Tall v a f d t) (ht : t ≤ n) (hv : 1 ≤ H) :
    v * (1 + log a + log f + log d) ≤ n * H :=
  hh.trans ((Nat.cast_le.mpr ht).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hv))

end
end PacketGrowth
end

section
namespace PacketAssembly
noncomputable section
open Classical Finset ProbeSamples PacketParameters PacketHeights
  PacketWitness DyadicPlan MatrixRoutes CommonRoutes SignSwitch ProbeConversion
open WittChart (Dim)
open HubRoutes (Alphabet)
open Real (log exp)
variable {ι α b : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype b]
  {r h C n N K A J₀ : ℕ} {ζ Z β Λ v : ℝ}

structure Setup (ι : Type) [Fintype ι] [DecidableEq ι] (C r : ℕ) : Prop where
  pos : 0 < r
  degree : size ι ≤ 2^r
  tolerance : loss ι C ≤ 2^r
  box : SubsetBounds.loss ι ≤ 2^r
  corner : DyadicPlan.price ι (size ι) ≤ 2^r

set_option maxHeartbeats 4000000 in
lemma initial (hs : Setup ι C r) {t : ℕ} (ht : 0 < t) :
    RouteMoves.Start ι (plan ι C ht) r :=
  ⟨hs.pos,hs.degree,hs.tolerance,hs.box,hs.corner⟩

structure Output (ι b α : Type) [Fintype ι] [DecidableEq ι] [Fintype b] [Fintype α]
    (C r h n N : ℕ) (ζ Z β Λ v : ℝ) where
  A : ℕ
  apos : 0 < A
  aspect : A ≤ n
  J : ℕ
  jpos : 0 < J
  H : Fin N → ℝ
  hp : ∀ i, 1 ≤ H i
  sep : ∀ i j, i < j → Λ * H i ≤ H j
  x : Fin N → α → ℤ
  U : Type
  W : Type
  [finU : Fintype U]
  [finW : Fintype W]
  S : Fin N → Option b → Matrix U W ℤ
  test : Test x H S (Dim ι) C J A ζ
  d : ℕ
  dp : 0 < d
  left : Fin d → Alphabet ι r
  right : Fin d → Alphabet ι (unitSize r h)
  uniformL : UniformLists.Uniform left
  uniformR : UniformLists.Uniform right
  R : Fin N → Fin n → Matrix (Fin d) (Fin d) ℤ
  regular : ∀ i j, (R i j).det ≠ 0
  small : ∀ i j y x, |(R i j y x:ℝ)| ≤ exp (Z * (J * H i)/(4*n))
  tall : ∀ i, v * (1 + log (Fintype.card U) + log (Fintype.card W) + log d) ≤ J * H i
  packets : ∀ l : ℕ, ∃ p > l, ∃ _ : Fact p.Prime,
    property ι C r h p β S none R left right

instance instP52OutputfinU : (fun {α : Sort _} (_ : α) => α) (@Output.finU) := @Output.finU
instance instP52OutputfinW : (fun {α : Sort _} (_ : α) => α) (@Output.finW) := @Output.finW

def allowed (α b : Type) [Fintype α] [Fintype b] (s C A J₀ K N r h : ℕ) (ζ Λ : ℝ) :=
  ∃ (x : Fin N → α → ℤ) (H : Fin N → ℝ),
    Separated H (max 1 (PacketHeights.floor α K r h)) Λ ∧
    (∀ i j, |(x i j:ℝ)| ≤ exp (3*(H i/K))) ∧
    ∀ t : ℕ, 0 < t → Batch b x H s C (J₀*t) A ζ

set_option maxHeartbeats 4000000 in
theorem supply [Nonempty α] (hs : Setup ι C r)
    (hn : 0 < n) (hz : 0 < N) (ha : 0 < A) (hA : A ≤ n)
    (hk : 0 < K) (hj : 0 < J₀)
    (hb : (budget ι C r h:ℝ) ≤ Z*K)
    (hm : β * limit ι C ≤ 1)
    (ht : ∃ B : Fin n → α → ℤ, Design B)
    (hd : allowed α b (Dim ι) C A J₀ K N r h ζ Λ) (v : ℝ) :
    Nonempty (Output ι b α C r h n N ζ Z β Λ v) := by
  obtain ⟨x,H,hH,hx,hbatch⟩ := hd
  have hp (i) : 1 ≤ H i := (le_max_left ..).trans (hH.1 i)
  obtain ⟨B,hB⟩ := ht
  obtain ⟨m,hav,hfee⟩ := prepare ι hs.pos hk hB
    (fun i => (le_max_right ..).trans (hH.1 i)) hx
  let q := J₀ * multiple r h m
  have hq : 0 < q := Nat.mul_pos hj (multiple_pos ..)
  obtain ⟨t,htp,hdiv,dim⟩ := PacketGrowth.choose ι n C A q (leading ι (size ι) r h m)
    (Fintype.card α) (power ι h m) hq v
  let J := order ι n t
  have hJ : t ≤ J := PacketGrowth.order_ge ι hn t
  have hJ' : J₀ ∣ J := by
    unfold J
    rw [PacketGrowth.order_eq]
    exact ((Nat.dvd_mul_right ..).trans hdiv).trans (Nat.dvd_mul_left ..)
  have hbatch' : Batch b x H (Dim ι) C J A ζ := by
    have hjp := htp.trans_le hJ
    obtain ⟨j,hj'⟩ := hJ'
    rw [hj'] at hjp ⊢
    exact hbatch j (Nat.pos_of_mul_pos_left hjp)
  obtain ⟨U,W,fu,fw,S,htest⟩ := hbatch'
  have hdiv' : multiple r h m ∣ (plan ι C htp).q :=
    ((Nat.dvd_mul_left ..).trans hdiv).trans (Nat.dvd_mul_left ..)
  obtain ⟨d,hp',he,⟨s⟩⟩ := finite_system (initial hs htp) hdiv' hav
  have hdim := dim _ _ d htest.dim (ProbeRank.size htest ⟨0,hz⟩) htest.size hp' he
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨{
    A := A
    apos := ha
    aspect := hA
    J := J
    jpos := htp.trans_le hJ
    H := H
    hp := hp
    sep := hH.2
    x := x
    U := U
    W := W
    S := S
    test := htest
    d := d
    dp := hp'
    left := s.start
    right := s.hub
    uniformL := s.input
    uniformR := s.output
    R := matrix s
    regular := fun i j => (bounded s i j).det
    small := ?_
    tall := fun i => PacketGrowth.transfer hdim hJ (hp i)
    packets := ?_
  }⟩
  · intro i j y z
    exact (entry (bounded s i j) y z).trans (Real.exp_le_exp.mpr
      (exact_fee hk hn (zero_le_one.trans (hp i)) hb (hfee i)))
  intro l
  have htest' := htest
  change Test _ _ _ _ _ (order ι n t) _ _ at htest'
  rw [← Fintype.card_fin n] at htest'
  exact PacketWitness.often htp s hB hm htest' l

end
end PacketAssembly
end

section
namespace PacketScales
noncomputable section
open Classical PacketParameters PacketAssembly MatrixRoutes DyadicPlan
open HubRoutes (lowFee roundFee Alphabet)
open Real (log exp)

set_option maxHeartbeats 4000000 in
lemma box (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    log (Fintype.card (Alphabet ι r)) ≤ (sizeFactor ι:ℝ)*r := by
  rw [mask_count]
  push_cast
  rw [Real.log_pow,Nat.cast_mul]
  exact mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

def need (ι b : Type) [Fintype ι] [DecidableEq ι] [Fintype b] (C : ℕ) :=
  Fintype.card (Option b) + size ι + loss ι C + SubsetBounds.loss ι + price ι (size ι) + 1

end
end PacketScales
end

section
namespace BoundedHeight
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open IntegerDivisors SmallBasis IntegralTraces

def box (n : ℕ) : Finset ℤ := Icc (-(n:ℤ)) (n:ℤ)
def cap (d : ℕ) (C W : ℝ) :=
  ⌈max (Real.exp (C*W)) (d * Real.exp ((d+1)*(C*W+1)))⌉₊

def count (d : ℕ) (C W : ℝ) := (cap d C W + 1) * (2*cap d C W + 1)^d

set_option maxHeartbeats 4000000 in
lemma box_card (n : ℕ) : (box n).card = 2*n+1 := by
  rw [box,Int.card_Icc]
  omega

set_option maxHeartbeats 4000000 in
lemma mem_box {z : ℤ} {n : ℕ} (h : |(z:ℝ)| ≤ n) : z ∈ box n := by
  obtain ⟨ha,hb⟩ := abs_le.mp h
  exact mem_Icc.mpr ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

set_option maxHeartbeats 4000000 in
lemma in_span_nat {ι : Type} (b : ι → F) (m : ℕ) (hx : x ∈ spanOf b) :
    (m:F)*x ∈ spanOf b := by
  simpa [nsmul_eq_mul] using (spanOf b).toAddSubmonoid.nsmul_mem hx m

set_option maxHeartbeats 4000000 in
lemma distinguish {ι : Type} {b : ι → F} {H : ℝ} (h : Frame b E H)
    (hx : x ∈ spanOf b) (hy : y ∈ spanOf b)
    (hi : IsIntegral ℤ x) (hj : IsIntegral ℤ y) (he : column b x = column b y) :
    x = y := by
  apply sub_eq_zero.mp
  apply h.separate ((spanOf b).sub_mem hx hy)
  intro i
  rw [mul_sub,map_sub,← tr_cast ((h.integral i).mul hi),
    ← tr_cast ((h.integral i).mul hj)]
  exact sub_eq_zero.mpr (congrArg (Int.cast : ℤ → ℚ) (congrFun he i))

 
set_option maxHeartbeats 4000000 in
theorem bounded (h : Lists E d n M C θ S U r R) (hC : 0 ≤ C)
    (hd : Module.finrank ℚ F ≤ d) (hw : wt S r ≤ W) :
    E.card ≤ count d C W := by
  have hW := (wt_nonneg S r).trans hw
  let H := C*W+1
  have hH : 0 ≤ H := by unfold H; positivity
  have hs : ∀ x : F, ∃ m : ℕ, x ∈ E →
      0 < m ∧ Real.log m ≤ C*W ∧ Small ((m:F)*x) H := by
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨m,hm⟩ := source h hC hx hw
      exact ⟨m,fun _ => hm⟩
    · exact ⟨1,fun hi => (hx hi).elim⟩
  choose D hD using hs
  obtain ⟨k,hk,b,hb,_⟩ := make_frame hH hd (E := E)
    (fun x hx => ⟨D x,(hD x hx).1,(hD x hx).2.2⟩)
  let g := fun x => ((D x:F)*x)
  let f := fun x => (D x,column b (g x))
  have hin : ∀ x ∈ E, g x ∈ spanOf b := fun x hx => in_span_nat b _ (hb.covers x hx)
  have hi : Set.InjOn f ↑E := by
    intro x hx y hy he
    have hm : D x = D y := (Prod.mk.inj he).1
    have hxy := distinguish hb (hin x hx) (hin y hy) (hD x hx).2.2.1
      (hD y hy).2.2.1 (Prod.mk.inj he).2
    unfold g at hxy
    rw [← hm] at hxy
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hD x hx).1.ne') hxy
  let N := cap d C W
  have hl : max (Real.exp (C*W)) (d*Real.exp ((d+1)*H)) ≤ (N:ℝ) := Nat.le_ceil _
  obtain ⟨h1,h2⟩ := max_le_iff.mp hl
  let T := range (N+1) ×ˢ Fintype.piFinset (fun _ : Option (Fin k) => box N)
  have ht : E.image f ⊆ T := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨hm,he,hs'⟩ := hD x hx
    have he' : (D x:ℝ) ≤ N := by
      rw [← Real.exp_log (Nat.cast_pos.mpr hm : (0:ℝ) < D x)]
      exact (Real.exp_le_exp.mpr he).trans h1
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp he')),?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_box
    have hs'' : Small (b i) (d*H) := ⟨hb.integral i,hb.arch i⟩
    apply (tr_size (hs''.mul hs') hd).trans
    rw [← show ((d:ℝ)+1)*H = d*H+H by ring]
    exact h2
  rw [← card_image_of_injOn hi]
  apply (card_le_card ht).trans
  unfold T
  rw [card_product,card_range,Fintype.card_piFinset,prod_const,card_univ,
    Fintype.card_option,Fintype.card_fin,box_card]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)

end
end BoundedHeight
end

section
namespace ListsToMixed
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open ResidueSupport LocalRefinement RetainedEntropy SeparateHistories ProductPosterior
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm
open scoped Pointwise
variable {D τ θ α β ρ δ : ℝ} {d n M B₀ : ℕ}

 
def Short : Prop :=
  ∀ d : ℕ, 0 < d → ∀ C θ : ℝ, 0 < C → 0 < θ → θ ≤ 1 →
    ∃ n : ℕ, 0 < n ∧ ∀ M : ℕ, ∃ B : ℕ,
      ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ E : Finset F, HasLists E d n M C θ → E.card ≤ B

set_option maxHeartbeats 4000000 in
lemma choose_budget (hd : 0 < d) (hD : 1 ≤ D) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ θ α β ρ, Budget D τ θ α β ρ d ∧ 0 < ρ ∧ d*ρ ≤ δ/16 := by
  have hD' : 0 < D := by linarith
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  let θ := τ/2
  let α := (τ/8)/D
  let β := (32*d:ℝ)/θ
  let ρ := min ((δ/16)/d) ((τ/8)/(β+2))
  have a : 0 < α := by unfold α; positivity
  have t : 0 < θ := by unfold θ; positivity
  have b : 0 < β := by unfold β; positivity
  have r : 0 < ρ := by unfold ρ; positivity
  refine ⟨θ,α,β,ρ,⟨t,by unfold θ; linarith,a,b,?_,?_⟩,r,?_⟩
  · unfold β
    rw [mul_div_cancel₀ _ t.ne']
  · have hr : ρ * (β+2) ≤ τ/8 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have ha : α*D = τ/8 := div_mul_cancel₀ _ hD'.ne'
    unfold θ
    linarith
  · rw [mul_comm]
    exact (le_div_iff₀ hd').mp (min_le_left _ _)

set_option maxHeartbeats 4000000 in
lemma threshold (e H : ℝ) (he : 0 < e) (B : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 < N ∧ H ≤ Real.log N ∧
      ∀ j : ℕ, j ≤ B → Real.log (2*(j:ℝ)) < e * Real.log N := by
  let a := max H (Real.log (2*((B:ℝ)+1))/e)
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp a)
  refine ⟨n+2,?_⟩
  intro N hN
  have hn' : Real.exp a < (N:ℝ) := hn.trans_le (Nat.cast_le.mpr (by omega))
  have hp : (0:ℝ) < N := (Real.exp_pos a).trans hn'
  have h := (Real.lt_log_iff_exp_lt hp).mpr hn'
  obtain ⟨h1,h2⟩ := max_lt_iff.mp h
  refine ⟨by omega,h1.le,?_⟩
  intro j hj
  rw [mul_comm e _]
  apply lt_of_le_of_lt _ ((div_lt_iff₀ he).mp h2)
  by_cases h0 : j = 0
  · rw [h0,Nat.cast_zero,mul_zero,Real.log_zero]
    exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
  · exact Real.log_le_log (by positivity) (by
      linarith [show (j:ℝ) ≤ B by exact_mod_cast hj])

 
set_option maxHeartbeats 4000000 in
theorem for_exponent (hs : Short) (d : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ N₀ : ℕ, ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (S T U : Finset F) (N : ℕ), S.Nonempty → T.Nonempty → U.Nonempty →
      (0:F) ∉ S → (0:F) ∉ U → S.card ≤ N → T.card ≤ N → U.card ≤ N → N₀ ≤ N →
      (S.card*T.card:ℝ) * (N:ℝ)^(-δ) < (S+T).card ∨
        (S.card*U.card:ℝ) * (N:ℝ)^(-δ) < (S*U).card := by
  let e := allowance δ
  have he := allowance_pos hδ
  let param := constants he
  have hd : 0 < d+1 := Nat.succ_pos _
  obtain ⟨θ,α,β,ρ,a,hr,hloss⟩ := choose_budget hd (bound_ge_one param)
    (tolerance_range param).1 hδ
  have ht := a.theta_le.trans (show tolerance param ≤ 1 from by
    linarith [(tolerance_range param).2])
  have ha := a.a
  obtain ⟨n,hn,hM⟩ := hs (d+1) hd (2/α) θ (by positivity) a.theta ht
  obtain ⟨c,K,H,hK⟩ := choose_setup hδ hr hloss (2*n+4)
  obtain ⟨B,hB⟩ := hM (finiteCap K n)
  obtain ⟨N₀,hN⟩ := threshold e H he B
  refine ⟨N₀,?_⟩
  intro F _ _ deg S T U N s t u nS nU sS sT sU h
  obtain ⟨hn',hL,hj⟩ := hN N h
  have hdim : Module.finrank ℚ F ≤ d+1 := Nat.le_succ_of_le deg
  have hem : Fintype.card (F →+* ℂ) ≤ d+1 := by
    rw [NumberField.Embeddings.card]
    exact hdim
  by_contra! hsmall
  obtain ⟨A,p,hp⟩ := from_failure (hK _ hL) param (fun σ : F →+* ℂ => σ) hem
    hδ hδ' hn' s t u nS nU sS sT sU hsmall.1 hsmall.2
  obtain ⟨E,hsize,he'⟩ := extract_lists hp hn a
  exact (hj _ (hB F hdim E he')).not_ge hsize

set_option maxHeartbeats 4000000 in
theorem asymptotic_mixed (h : Short) : ∃ N₀, SumProductWith N₀ := by
  have hδ : ∀ n : ℕ, 0 < (1 / ((n:ℝ)+1)) ∧ (1 / ((n:ℝ)+1)) ≤ 1 := by
    intro n
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  choose N hN using fun (d n : ℕ) => for_exponent h d (hδ n).1 (hδ n).2
  exact ⟨N,hN⟩

set_option maxHeartbeats 4000000 in
theorem asymptotic_both (h : Short) :
    ∃ N₀, SumProductWith N₀ ∧ ManyFoldWith (MixedIterations.transfer N₀) := by
  obtain ⟨N₀,hN⟩ := asymptotic_mixed h
  exact ⟨N₀,hN,MixedIterations.many_of_mixed hN⟩

end
end ListsToMixed
end

section
namespace FreeRows
noncomputable section

open Classical Finset ScaledRows IntegerRows ResidueSupport FrameVectors
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm

variable {m d n M A B K : ℕ} {W C θ : ℝ}
variable {F : Type} [Field F] [NumberField F] {E : Finset F}

 
def RichRows (m d n M A : ℕ) (θ : ℝ) :=
  ∀ B : ℕ, ∃ W : ℝ, (B:ℝ) ≤ W ∧ ∃ S : Row m → Prop,
    Tests S B ∧ (∀ a, S a → a none ≠ 0 ∧ ∀ j, |(a j:ℝ)| ≤ Real.exp (A*W)) ∧
    Strong S d n M W θ

def Sparse : Prop :=
  ∀ d A : ℕ, 0 < d → 0 < A → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∃ n : ℕ, 0 < n ∧ ∀ M m : ℕ, m+1 ≤ d → ¬RichRows m d n M A θ

def BoundedLists (d n M : ℕ) (C θ : ℝ) :=
  ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
    ∀ E : Finset F, HasLists E d n M C θ → E.card ≤ B

set_option maxHeartbeats 4000000 in
lemma from_family {b : Option (Fin m) → F} {D : ℕ} {R : ℝ}
    (h : RowFamily E d m n M R W θ b D)
    (ht : FieldTests b D E B) (ha : R+1 ≤ A) (hw : (B:ℝ) ≤ W) :
    ∃ S : Row m → Prop,
      Tests S B ∧ (∀ a, S a → a none ≠ 0 ∧ ∀ j, |(a j:ℝ)| ≤ Real.exp (A*W)) ∧
      Strong S d n M W θ := by
  refine ⟨_,row_tests h hw ht,?_,?_⟩
  · intro a h'
    obtain ⟨⟨z,_,hnz,_⟩,hb⟩ := h'
    exact ⟨hnz,fun j => (hb j).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ha ((Nat.cast_nonneg _).trans hw)))⟩
  intro I _ _ a ha
  exact h.strength I a (fun i => (ha i).1)

set_option maxHeartbeats 4000000 in
lemma rich (h : ¬ BoundedLists d n M C θ) (hC : 0 < C)
    (ht : 0 < θ) (ht' : θ ≤ 1) (hn : 0 < n)
    (hK : 16*d*C ≤ K*θ) (hk : 0 < K) (ha : factor d C K+1 ≤ A) :
    ∃ m, m+1 ≤ d ∧ RichRows m d n M A θ := by
  by_contra! hno
  have he (i : Fin d) : ¬ RichRows i.val d n M A θ := hno _ i.isLt
  unfold RichRows at he
  push Not at he
  choose B hB using he
  choose N hN using fun i => field_tests (Option (Fin i.val)) (B i)
  let R := univ.sup B + 1
  let L := univ.sup N + BoundedHeight.count d C R
  unfold BoundedLists at h
  push Not at h
  obtain ⟨F,_,_,hf,E,⟨S,U,r,P,hL⟩,hc⟩ := h L
  have hw : (R:ℝ) < wt S r := by
    by_contra! hv
    exact (not_le.mpr hc) ((BoundedHeight.bounded hL hC.le hf hv).trans (Nat.le_add_left _ _))
  have hw1 : 1 ≤ wt S r := le_trans (by unfold R; norm_cast; omega) hw.le
  obtain ⟨m,b,D,hm⟩ := family hL hC.le hf ht ht' hn hK hk hw1
  let i : Fin d := ⟨m,hm.dim⟩
  obtain ⟨H,hb⟩ := hm.frame
  have hsize : N i ≤ E.card :=
    ((Finset.le_sup (f := N) (mem_univ i)).trans (Nat.le_add_right _ _)).trans hc.le
  have hwt : (B i:ℝ) ≤ wt S r := (Nat.cast_le.mpr
    ((Finset.le_sup (f := B) (mem_univ i)).trans (Nat.le_succ _))).trans hw.le
  obtain ⟨T,hT,hx,hs⟩ := from_family hm ((hN i).2 F E b H D hb hm.pos hsize) ha hwt
  exact hB i _ hwt T hT hx hs

set_option maxHeartbeats 4000000 in
theorem short (h : Sparse) : ListsToMixed.Short := by
  intro d hd C θ hC ht ht'
  obtain ⟨K,hK⟩ := exists_nat_gt (16*d*C/θ)
  have hk : 0 < K := Nat.cast_pos.mp (lt_trans (by positivity) hK)
  obtain ⟨A,ha⟩ := exists_nat_gt (max 0 (factor d C K+1))
  obtain ⟨ha0,ha⟩ := max_lt_iff.mp ha
  obtain ⟨n,hn,hN⟩ := h d A hd (Nat.cast_pos.mp ha0) θ ht ht'
  refine ⟨n,hn,?_⟩
  intro M
  change BoundedLists d n M C θ
  by_contra hno
  obtain ⟨m,hm,hr⟩ := rich hno hC ht ht' hn ((div_lt_iff₀ ht).mp hK).le hk ha.le
  exact hN M m hm hr

set_option maxHeartbeats 4000000 in
theorem mixed_and_iterated (h : Sparse) :
    ∃ N₀, SumProductWith N₀ ∧ ManyFoldWith (MixedIterations.transfer N₀) :=
  ListsToMixed.asymptotic_both (short h)
end
end FreeRows
end

section
namespace SpacedRows
noncomputable section
open Classical Finset ScaledRows FreeRows IntegerRows IntegerScales
open ResidueCharts PatternModuli IntegerDigits IntegralExpressions PatternProbes MvPolynomial

variable {I ι : Type} [Fintype I] [Nonempty I]
variable {m M d A K b n B N : ℕ} {W θ Λ H : ℝ}

set_option maxHeartbeats 4000000 in
lemma sequence (P : ℝ → Prop) (h : ∀ u : ℝ, ∃ w, u ≤ w ∧ P w)
    (hu : 0 ≤ H) (hl : 1 ≤ Λ) (N : ℕ) :
    ∃ w : Fin N → ℝ, (∀ i, H ≤ w i ∧ P (w i)) ∧
      ∀ i j, i < j → Λ*w i ≤ w j := by
  choose f hf hp using h
  let w : ℕ → ℝ := Nat.rec (f H) (fun _ t => f (Λ*t))
  have hw (i) : H ≤ w i ∧ P (w i) := by
    induction i with
    | zero => exact ⟨hf _,hp _⟩
    | succ i hi =>
      exact ⟨(hi.1.trans (le_mul_of_one_le_left (hu.trans hi.1) hl)).trans (hf _),hp _⟩
  have hstep (i) : Λ*w i ≤ w (i+1) := hf _
  have hm : Monotone w := monotone_nat_of_le_succ fun i =>
    (le_mul_of_one_le_left (hu.trans (hw i).1) hl).trans (hstep i)
  exact ⟨fun i => w i.val,fun i => hw i.val,fun i j hij =>
    (hstep i.val).trans (hm (show i.val+1 ≤ j.val from hij))⟩

set_option maxHeartbeats 4000000 in
lemma finite [Finite ι] {P : (ι → ℤ) → Prop} (h : ∀ v, P v → ∀ j, |(v j:ℝ)| ≤ W) :
    {v | P v}.Finite := by
  obtain ⟨n,hn⟩ := exists_int_gt W
  apply (Set.Finite.pi (fun _ : ι => Set.finite_Icc (-n) n)).subset
  intro v hv
  have ht (j) : |v j| ≤ n := by exact_mod_cast (h v hv j).trans hn.le
  exact fun j _ => abs_le.mp (ht j)

def Good (m d n M A B : ℕ) (θ W : ℝ) :=
  ∃ S : Row m → Prop, Tests S B ∧ (∀ a, S a → ∀ j, |(a j:ℝ)| ≤ Real.exp (A*W)) ∧
    Strong S d n M W θ

set_option maxHeartbeats 4000000 in
lemma get (h : RichRows m d n M A θ) (B : ℕ) (u : ℝ) :
    ∃ w : ℝ, u ≤ w ∧ Good m d n M A B θ w := by
  obtain ⟨k,hk⟩ := exists_nat_gt u
  obtain ⟨w,hw,S,hS,hb,hs⟩ := h (max k B)
  exact ⟨w,hk.le.trans ((Nat.cast_le.mpr (le_max_left k B)).trans hw),S,
    fun p hp => hS p (hp.trans (le_max_right k B)),fun a ha => (hb a ha).2,hs⟩

abbrev many (I : Type) [Fintype I] (M m A n K : ℕ) :=
  Alphabet (Address I m) (@Used I _ M) (Columns (I := I) (M := M) m) (digits A K) (digits (aux A n) K)

variable (hk : 2*(8*b+16+(M+m+1)) ≤ Fintype.card I)

abbrev charts (hk : 2*(8*b+16+(M+m+1)) ≤ Fintype.card I) :=
  fun ν : Pattern I M => ResidueCharts.chart m ν hk

abbrev packet (hk : 2*(8*b+16+(M+m+1)) ≤ Fintype.card I) (A n K : ℕ) :=
  code (charts hk) (digits A K) (digits (aux A n) K)

omit [Nonempty I] in
set_option maxHeartbeats 4000000 in
lemma pack {v : Address I m → ℤ}
    {g : Pattern I M → ℕ} {w : Pattern I M → Fin m → ℤ} {t : Pattern I M → Fin M → ℤ}
    (hK : 0 < K) (hW : (K:ℝ) ≤ W) (hm : (m:ℝ)+2 ≤ W)
    (hv : ∀ i, |(v i:ℝ)| ≤ Real.exp (A*W))
    (h : Matches v g w t) (hg : ∀ ν, Real.log (g ν) ≤ n*W) :
    ∃ x : many I M m A n K → ℤ, (∀ i, |x i| ≤ base W K) ∧ ExactAt (packet hk A n K) x ∧
      values (packet hk A n K).V x = v ∧ ∀ ν, eval x ((packet hk A n K).G ν) = (g ν:ℤ) := by
  choose y hy he using Matches.solve hk h
  have hl (ν) : |(g ν:ℤ)| < (base W K:ℤ)^digits (aux A n) K :=
    aux_fits hK hW (Int.natCast_pos.mpr (h.pos ν)) (by simpa using hg ν) A
  refine encode (c := charts hk) (pos W K) v (fun ν => g ν)
    (fun ν => ResidueCharts.slope m ν (w ν) (t ν)) y hy (fun i => fits hK hW (hv i)) hl ?_ ?_
  · intro ν j
    exact lt_of_le_of_lt ((h.slope_small ν j).trans (le_abs_self _)) (hl ν)
  intro ν i
  exact aux_fits' hK hW hm (residual_bound (Real.exp_pos _).le hv h i (he ν i)) n

open LabelSelection

variable {U s T : ℕ}
def Collection (hk : 2*(8*(b+4+1)+16+(M+m+1)) ≤ Fintype.card I) (A n d K N s T : ℕ) (θ W Λ : ℝ) :=
  ∃ (u : Fin N → ℝ) (x : Fin N → many I M m A n K → ℤ) (g : Fin N → Pattern I M → ℕ),
    (∀ i, W ≤ u i ∧ (K:ℝ) ≤ u i) ∧
    (∀ i j, i < j → Λ*u i ≤ u j) ∧
    (∀ i j, |x i j| ≤ base (u i) K) ∧
    (∀ i, ExactAt (packet hk A n K) (x i)) ∧
    (∀ i ν, eval (x i) ((packet hk A n K).G ν) = (g i ν:ℤ)) ∧
    (∀ i ν, 0 < g i ν) ∧
    (∀ i, n*θ^2*u i ≤ 2*d*Real.log (univ.lcm (g i) : ℕ)) ∧
    Often (fun p _ k _ _ _ => Core (charts hk) s T (b+4)
      (fun i => values (packet hk A n K).V (x i)) p k)

set_option maxHeartbeats 4000000 in
theorem collect (h : RichRows m d n M A θ)
    (hk : 2*(8*(b+4+1)+16+((M+1)^d+m+1)) ≤ Fintype.card I) :
    ∃ s T : ℕ, 0 < s ∧ s+1 ≤ T ∧
      ∀ K N : ℕ, 0 < K → ∀ W Λ : ℝ, 0 < W → 1 ≤ Λ →
      Collection hk A n d K N s T θ W Λ := by
  obtain ⟨s,T,B,hs,ht,hsamp⟩ := LabelSelection.select (b := b+4) (charts hk) (fun ν => enough ν hk)
  refine ⟨s,T,hs,ht,?_⟩
  intro K N hK W Λ hw hl
  obtain ⟨u,hu,hu'⟩ := sequence _ (get h B)
    (le_max_of_le_left (b := W) (c := max (K:ℝ) (m+2)) hw.le) hl N
  choose S hS hv hr using fun i => (hu i).2
  have h0 (i) : W ≤ u i ∧ (K:ℝ) ≤ u i ∧ (m:ℝ)+2 ≤ u i := by
    simpa only [max_le_iff] using (hu i).1
  have h1 (i) : {v | product (I := I) (S i) v}.Finite :=
    finite (W := Real.exp (A*u i)) fun v hs k => hv _ _ (hs k.1) k.2
  obtain ⟨v,hv',hc⟩ := hsamp (Fin N) _ h1 (fun i => power (hS i))
  choose g w t he hg hd using fun i => hr i I (fun j k => v i (j,k)) (hv' i)
  have hm (i) : Matches (v i) (g i) (w i) (t i) := he i
  have hb (i) (k : Address I m) : |(v i k:ℝ)| ≤ Real.exp (A*u i) := hv _ _ (hv' i k.1) k.2
  choose x hx he' hvx hg' using fun i =>
    pack hk hK (h0 i).2.1 (h0 i).2.2 (hb i) (hm i) (hg i)
  refine ⟨u,x,g,fun i => ⟨(h0 i).1,(h0 i).2.1⟩,hu',hx,he',hg',fun i => (hm i).pos,hd,?_⟩
  rw [show (fun i => values (packet hk A n K).V (x i)) = v from funext hvx]
  exact hc

end
end SpacedRows
end

section
namespace MatrixSavings
noncomputable section
open Classical Finset IntegerScales ProbeSamples

variable {n d m A s r T J b K N : ℕ} {W θ Λ G : ℝ}

def height (s r A : ℕ) (W : ℝ) := ((s:ℝ)+1) * scale r A W
def fraction (A n : ℕ) := (A:ℝ) / aux A n
def Large (d A n : ℕ) (θ : ℝ) := 1000000*(d:ℝ)*(d+2)*A ≤ n*θ^2

set_option maxHeartbeats 4000000 in
lemma exists_large (d A : ℕ) (h : 0 < θ) : ∃ n : ℕ, 0 < n ∧ Large d A n θ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1000000*(d:ℝ)*(d+2)*A/θ^2)
  exact ⟨n,Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn),
    ((div_lt_iff₀ (by positivity)).mp hn).le⟩

set_option maxHeartbeats 4000000 in
lemma fraction_pos (n : ℕ) (ha : 0 < A) : 0 < fraction A n ∧ fraction A n ≤ 1 := by
  have he := (aux_large A n).2.2
  exact ⟨div_pos (by positivity) (by positivity),
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (aux_large A n).1)⟩

set_option maxHeartbeats 4000000 in
lemma height_le (s r : ℕ) (ha : 0 < A) (hw : 0 ≤ W) : W ≤ height s r A W := by
  have h := scale_ge (r := r) ha hw
  exact h.trans (le_mul_of_one_le_left (hw.trans h) (by simp))

set_option maxHeartbeats 4000000 in
lemma ordered {u : Fin N → ℝ} (s r : ℕ) (ha : 0 < A) (hw : 0 ≤ W)
    (h : ∀ i, W ≤ u i) (hu : ∀ i j, i < j → Λ*u i ≤ u j) :
    Separated (fun i => height s r A (u i)) W Λ := by
  refine ⟨fun i => (h i).trans (height_le _ _ ha (hw.trans (h i))),?_⟩
  intro i j hij
  unfold height scale
  rw [← mul_assoc,← mul_assoc,show Λ*((s:ℝ)+1)*(100*(r+1)*A) =
    ((s:ℝ)+1)*(100*(r+1)*A)*Λ by ring,mul_assoc _ Λ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu i j hij) (by positivity)) (by positivity)

set_option maxHeartbeats 4000000 in
lemma equal (J s r A : ℕ) (W : ℝ) :
    (((s+1)*J:ℕ):ℝ) * scale r A W = J*height s r A W := by
  unfold height
  push_cast
  ring

set_option maxHeartbeats 4000000 in
lemma scaled (J s r A n : ℕ) (W : ℝ) :
    (((s+1)*J:ℕ):ℝ) * scale r A W = fraction A n * (J*height s r (aux A n) W) := by
  have h : 0 < (aux A n:ℝ) := Nat.cast_pos.mpr (aux_large A n).2.2
  unfold height fraction scale
  push_cast
  field_simp

set_option maxHeartbeats 4000000 in
lemma gain (hw : 0 ≤ W) (hd : 0 < d) (hn : Large d A n θ)
    (hg : n*θ^2*W ≤ 2*d*G) :
    500000*((d:ℝ)+2)*A*W ≤ G := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*(d:ℝ) by positivity)
  unfold Large at hn
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hn hw).trans hg)

set_option maxHeartbeats 4000000 in
lemma saving (hw : 0 ≤ W) (hd : 0 < d) (hn : Large d A n θ)
    (hg : n*θ^2*W ≤ 2*d*G) (hb : 2 ≤ b) (hj : J ≤ T)
    (hr : r+1 ≤ 130*b*(d+2)) :
    2*(T*scale r A W) ≤ ((b*T-J:ℕ):ℝ)*G := by
  have ht : 2*J ≤ b*T := Nat.mul_le_mul hb hj
  have h1 : (b:ℝ)*T ≤ 2*((b*T-J:ℕ):ℝ) := by exact_mod_cast (by omega : b*T ≤ 2*(b*T-J))
  have h2 : (r:ℝ)+1 ≤ 130*b*(d+2) := by exact_mod_cast hr
  have h3 := gain hw hd hn hg
  have hp : 0 ≤ G := le_trans (by positivity) h3
  unfold scale
  calc
    _ ≤ 2*(T*(100*(130*b*(d+2))*A*W)) := by gcongr
    _ ≤ (b:ℝ)*T/2*(500000*(d+2)*A*W) := by
      nlinarith [show 0 ≤ (b:ℝ)*T*d*A*W by positivity,show 0 ≤ (b:ℝ)*T*A*W by positivity]
    _ ≤ ((b*T-J:ℕ):ℝ)*G := mul_le_mul (by linarith) h3 (by positivity) (by positivity)

set_option maxHeartbeats 4000000 in
lemma saving' (s J : ℕ) (hw : 0 ≤ W) (hd : 0 < d) (hn : Large d A n θ)
    (hg : n*θ^2*W ≤ 2*d*G) (hb : 2 ≤ b) (hr : r+1 ≤ 130*b*(d+2)) :
    2*fraction A n*(J*height s r (aux A n) W) ≤ ((b*((s+1)*J)-J:ℕ):ℝ)*G := by
  rw [mul_assoc,← scaled]
  exact saving hw hd hn hg hb (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hr

set_option maxHeartbeats 4000000 in
lemma digit_ineq (A n K : ℕ) : digits A K ≤ digits (aux A n) K :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (aux_large A n).1) _

set_option maxHeartbeats 4000000 in
lemma label_size (s r : ℕ) {z : ℤ} (hK : 0 < K) (hW : (K:ℝ) ≤ W) (hA : 0 < A)
    (hz : |z| ≤ base W K) : |(z:ℝ)| ≤ Real.exp (3*(height s r A W / K)) := by
  have h : scale r A W ≤ height s r A W :=
    le_mul_of_one_le_left (((Nat.cast_nonneg _).trans hW).trans (scale_ge hA ((Nat.cast_nonneg _).trans hW)))
      (by simp)
  exact (z_bound (r := r) hK hW hA hz).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity)) (by norm_num)))

end
end MatrixSavings
end

section
namespace IntegerTests
noncomputable section
open Classical Finset ResidueCharts IntegerScales SpacedRows MatrixSavings
open PatternModuli PatternProbes LabelSelection ProbeSamples TaylorProbes
open IntegerDigits IntegralExpressions FreeRows
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm

variable {I : Type} [Fintype I]
variable {m M d A K b n N s T J₀ : ℕ} {W θ Λ : ℝ}
variable {hk : 2*(8*(b+4+1)+16+(M+m+1)) ≤ Fintype.card I}

abbrev budget (r s : ℕ) := width r s * (s+1)
abbrev rdim (I : Type) [Fintype I] (m : ℕ) := Fintype.card (Address I m)

set_option maxHeartbeats 4000000 in
lemma certify_all {x : Fin N → SpacedRows.many I M m A n K → ℤ}
    (hx : ∀ i, ExactAt (packet hk A n K) (x i))
    (hc : Often (fun p _ k _ _ _ => Core (charts hk) s T (b+4)
      (fun i => values (packet hk A n K).V (x i)) p k))
    {J : ℕ} (hm : T ∣ J) (hf : Fintype.card (SpacedRows.many I M m A n K) ≤ J) :
    Often (fun p _ k _ _ _ => Certified x
      (matrices (packet hk A n K) (digits A K) (digits (aux A n) K) b J ((s+1)*J) x)
      s (J*p^s) (budget (rdim I m) s*(J*p^s)) p k) := by
  apply hc.mono
  intro p hp k h1 h2 h3 h
  obtain ⟨u,hu⟩ := dvd_mul_of_dvd_right hm (s+1)
  have hc' := repeat_core _ h u
  rw [← hu] at hc'
  have hw : Fintype.card (SpacedRows.many I M m A n K) ≤ (s+1)*J :=
    hf.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hv : ValidCode (packet hk A n K) (digits A K) (digits (aux A n) K) :=
    valid (digit_ineq ..)
  have he := from_core hv hx le_rfl hw hc'
  exact Certified.mono he le_rfl (le_of_eq (by unfold budget rdim; ring))

abbrev cap (I : Type) [Fintype I] (M m A n K s J₀ : ℕ) :=
  ceiling (Pattern I M) (Fintype.card (SpacedRows.many I M m A n K))
    (ProbeSamples.slope (rdim I m) (digits (aux A n) K) s J₀)

set_option maxHeartbeats 4000000 in
lemma tests (ha : 0 < A) (hd : 0 < d) (hn : Large d A n θ)
    (hb : 2 ≤ b) (hbr : b ≤ rdim I m) (hr : rdim I m+1 ≤ 130*b*(d+2))
    (hK : 0 < K) (hW : 0 < W) (hJ : 0 < J₀) (hT : T ∣ J₀)
    (hf : Fintype.card (SpacedRows.many I M m A n K) ≤ J₀)
    (h : Collection hk A n d K N s T θ W Λ) :
    ∃ (x : Fin N → SpacedRows.many I M m A n K → ℤ) (H : Fin N → ℝ), Separated H W Λ ∧
      (∀ i j, |(x i j:ℝ)| ≤ Real.exp (3*(H i/K))) ∧
      ∀ t : ℕ, 0 < t → Batch (Pattern I M) x H s (budget (rdim I m) s)
        (J₀*t) (cap I M m A n K s J₀) (fraction A n) := by
  obtain ⟨u,x,g,hu,hu',hx,he,he',hp,hg,hc⟩ := h
  have ha' := (aux_large A n).2.2
  let r := rdim I m
  let H (i : Fin N) := height s r (aux A n) (u i)
  refine ⟨x,H,ordered s r ha' hW.le (fun i => (hu i).1) hu',
    fun i j => label_size s r hK (hu i).2 ha' (hx i j),?_⟩
  intro t ht
  let J := J₀*t
  let L := (s+1)*J
  have hj : J ≤ L := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hl := digit_ineq A n K
  have hd' := dimensions (β := Pattern I M) hf hJ (t := t)
    (length_le (s := s) (J₀ := J₀) hl (Nat.succ_pos _) hbr)
  let S := matrices (packet hk A n K) (digits A K) (digits (aux A n) K) b J L x
  refine ⟨_,_,inferInstance,inferInstance,S,hd'.1,hd'.2.1,hd'.2.2,?_,?_,?_,?_,?_⟩
  · exact fun i l k hl a q v => disjoint _ _ _ hl a q v
  · intro i l a q
    rw [show (((J₀*t):ℕ):ℝ)*H i = (L:ℝ)*scale r (aux A n) (u i) from
      (equal J s r (aux A n) (u i)).symm]
    exact ProbeSize.bound (c := charts hk) (hx i) hK (hu i).2 hbr hj ha' l hl (fun _ => le_rfl) a q
  · intro i a q
    rw [show fraction A n * (((J₀*t:ℕ):ℝ)*H i) = (L:ℝ)*scale r A (u i) from
      (scaled J s r A n (u i)).symm]
    exact ProbeSize.bound (c := charts hk) (hx i) hK (hu i).2 hbr hj ha none le_rfl
      (fun h => (h rfl).elim) a q
  · intro i
    refine ⟨b*L-J,g i,hp i,?_,saving' s J (hW.le.trans (hu i).1) hd hn (hg i) hb hr⟩
    intro l a q
    rw [← he' i l]
    exact ProbeSize.divisibility (b := b) (T := L) (C := packet hk A n K) l a q
  exact certify_all he hc (dvd_mul_of_dvd_left hT t) (hf.trans (Nat.le_mul_of_pos_right _ ht))

set_option maxHeartbeats 4000000 in
lemma rdim_eq (k m : ℕ) : rdim (Fin k) m = k*(m+2) := by
  simp [rdim,Address,Nat.add_assoc]

set_option maxHeartbeats 4000000 in
lemma dim_arith (hb : 2 ≤ b) (hm : m+1 ≤ d) :
    b ≤ rdim (Fin (128*b)) m ∧ rdim (Fin (128*b)) m + 1 ≤ 130*b*(d+2) := by
  rw [rdim_eq]
  constructor
  · nlinarith
  nlinarith [Nat.mul_le_mul_left b hm]

end
end IntegerTests
end

section
namespace RealSumProduct
noncomputable section
open Classical Finset Module ErdosSzemeredi.Corollaries.SumProduct
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm
open scoped Pointwise

variable {F : Type} [Field F] {A B C : Finset F} {N ε : ℝ} {n d m : ℕ}
variable {N₀ : ℕ → ℕ → ℕ}

def exponent (n : ℕ) := 1 / ((n:ℝ)+1)

set_option maxHeartbeats 4000000 in
lemma choose_loss (he : 0 < ε) : ∃ n : ℕ, 2*exponent n ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  refine ⟨n,?_⟩
  unfold exponent
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ he).mp hn]

set_option maxHeartbeats 4000000 in
lemma floors (hm : (1:ℝ) ≤ m) (hn : (m:ℝ) ≤ N) (he : 2*exponent n ≤ ε)
    (hl : (4:ℝ)^(n+1) ≤ N) :
    4*N^(-ε) ≤ (m:ℝ)^(-exponent n) := by
  have h1 := hm.trans hn
  have h0 : 0 < N := zero_lt_one.trans_le h1
  have hp : 0 < exponent n := by unfold exponent; positivity
  have ht : (4:ℝ) ≤ N^(exponent n) := by
    have hh := Real.rpow_le_rpow (by positivity) hl hp.le
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)] at hh
    have ht : ((n+1:ℕ):ℝ) * exponent n = 1 := by
      unfold exponent
      push_cast
      field_simp
    rwa [ht,Real.rpow_one] at hh
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ N^(-ε))).trans ?_
  rw [← Real.rpow_add h0]
  exact (Real.rpow_le_rpow_of_exponent_le h1 (show exponent n + -ε ≤ -exponent n by linarith)).trans
    (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hm) hn (neg_nonpos.mpr hp.le))

set_option maxHeartbeats 4000000 in
lemma trim (h : (A.erase 0).Nonempty) : (#A:ℝ) ≤ 2*#(A.erase 0) := by
  by_cases h0 : (0:F) ∈ A
  · have hp := Finset.card_pos.mpr h
    rw [card_erase_of_mem h0] at hp ⊢
    exact_mod_cast (by omega : #A ≤ 2*(#A-1))
  rw [erase_eq_of_notMem h0]
  linarith [Nat.cast_nonneg (α := ℝ) #A]

def Mixed : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ (A B C : Finset F) (N : ℝ), (N₀:ℝ) ≤ N →
    (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C)

def Iterated : Prop :=
  ∀ (d h : ℕ), 2 ≤ h → ∀ (ε : ℝ), 0 < ε → ∃ c : ℕ, 0 < c ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ A : Finset F, A.Nonempty →
    (#A:ℝ)^((h:ℝ)-ε) ≤ (c:ℝ)*max (#(sums h A):ℝ) (#(prods h A):ℝ)

set_option maxHeartbeats 4000000 in
lemma adjust {a b c d x y : ℝ} (ha : a ≤ 2*b) (hc : c ≤ 2*d)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hc' : 0 ≤ c) (hx : 0 ≤ x) (h : 4*x ≤ y) :
    a*c*x ≤ b*d*y := by
  exact (mul_le_mul_of_nonneg_right (mul_le_mul ha hc hc' (by positivity)) hx).trans
    ((le_of_eq (by ring : 2*b*(2*d)*x = b*d*(4*x))).trans
      (mul_le_mul_of_nonneg_left h (by positivity)))

set_option maxHeartbeats 4000000 in
theorem mixed (h : SumProductWith N₀) : Mixed := by
  intro d ε he
  obtain ⟨n,hn⟩ := choose_loss he
  let k := max 2 (max (N₀ d n) (4^(n+1)))
  have hk : 2 ≤ k := le_max_left ..
  refine ⟨k,hk,?_⟩
  intro F hF hNF hd A B C N hN hA hB hC ha hb hc
  let m := ⌊N⌋₊
  have hm : k ≤ m := Nat.le_floor hN
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h0 : (0:ℝ) ≤ N := le_trans (by positivity) hN
  have h4 : 4^(n+1) ≤ N := le_trans (by exact_mod_cast
    (show 4^(n+1) ≤ k from le_max_of_le_right (le_max_right ..))) hN
  have hv := floors h1 (Nat.floor_le h0) hn h4
  have hf := h d n F hd (A.erase 0) B (C.erase 0) m hA hB hC (notMem_erase _ _) (notMem_erase _ _)
    (card_erase_le.trans (Nat.le_floor ha)) (Nat.le_floor hb) (card_erase_le.trans (Nat.le_floor hc))
    ((le_max_of_le_right (le_max_left ..)).trans hm)
  rcases hf with hf|hf
  · left
    have hs : (#(A.erase 0+B):ℝ) ≤ #(A+B) :=
      Nat.cast_le.mpr (card_le_card (add_subset_add (erase_subset ..) (Subset.refl _)))
    have h' : (#B:ℝ) ≤ 2*#B := by linarith [Nat.cast_nonneg (α := ℝ) #B]
    exact lt_of_le_of_lt (adjust (trim hA) h' (by positivity) (by positivity) (by positivity)
      (by positivity) hv) (hf.trans_le hs)
  right
  have hs : (#(A.erase 0*C.erase 0):ℝ) ≤ #(A*C) :=
    Nat.cast_le.mpr (card_le_card (mul_subset_mul (erase_subset ..) (erase_subset ..)))
  exact lt_of_le_of_lt (adjust (trim hA) (trim hC) (by positivity) (by positivity) (by positivity)
    (by positivity) hv) (hf.trans_le hs)

set_option maxHeartbeats 4000000 in
theorem iterated {c : ℕ → ℕ → ℕ → ℕ} (h : ManyFoldWith c) : Iterated := by
  intro d j hj ε he
  obtain ⟨n,hn⟩ := choose_loss he
  have hp : 0 < exponent n := by unfold exponent; positivity
  refine ⟨c j d n + 1,Nat.succ_pos _,?_⟩
  intro F hF hNF hd A ha
  have h1 : (1:ℝ) ≤ #A := by exact_mod_cast (card_pos.mpr ha : 1 ≤ #A)
  have hv : (j:ℝ)-ε ≤ (j:ℝ)-exponent n := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le h1 hv).trans ((h j d n hj F hd A ha).trans ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)

def Integers : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (A B C : Finset ℤ) (N : ℝ),
    (N₀:ℝ) ≤ N → (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C)

def ClassicalBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ A : Finset ℤ, N₀ ≤ #A →
    (#A:ℝ)^(2-ε) < max (#(A+A):ℝ) (#(A*A):ℝ)

set_option maxHeartbeats 4000000 in
theorem integers (h : Mixed) : Integers := by
  intro ε he
  obtain ⟨n,hn,hh⟩ := h 1 ε he
  refine ⟨n,hn,?_⟩
  intro A B C N hN hA hB hC ha hb hc
  let _ : DecidableEq ℚ := fun a b => Classical.propDecidable (a = b)
  let f := Int.castRingHom ℚ
  have hi : Function.Injective f := Int.cast_injective
  have hf (X : Finset ℤ) : #(X.image f) = #X := card_image_of_injective _ hi
  have hz (X : Finset ℤ) (hx : (X.erase 0).Nonempty) : ((X.image f).erase 0).Nonempty := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨hz,hx⟩ := mem_erase.mp hx
    exact ⟨f x,mem_erase.mpr ⟨fun he => hz (hi (he.trans (map_zero f).symm)),mem_image_of_mem f hx⟩⟩
  have hv := hh ℚ (by simp) (A.image f) (B.image f) (C.image f) N hN
    (hz _ hA) (hB.image _) (hz _ hC) (by rwa [hf]) (by rwa [hf]) (by rwa [hf])
  rw [← image_add f,← image_mul f,hf,hf,hf,hf,hf] at hv
  exact hv

set_option maxHeartbeats 4000000 in
theorem classical_bound (h : Integers) : ClassicalBound := by
  intro ε he
  obtain ⟨n,hn,hh⟩ := h ε he
  refine ⟨n,?_⟩
  intro A ha
  have h0 : 2 ≤ #A := hn.trans ha
  have hA : (A.erase 0).Nonempty := by
    apply card_pos.mp
    by_cases h : (0:ℤ) ∈ A
    · rw [card_erase_of_mem h]
      omega
    rw [erase_eq_of_notMem h]
    omega
  have hp : 0 < (#A:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv := hh A A A #A (Nat.cast_le.mpr ha) hA (card_pos.mp (by omega)) hA le_rfl le_rfl le_rfl
  rw [sub_eq_add_neg,Real.rpow_add hp,Real.rpow_two,sq]
  exact lt_max_iff.mpr hv

end
end RealSumProduct
end

section
namespace PacketCore
noncomputable section
open Classical Finset PacketParameters PacketAssembly
open PacketWitness DyadicPlan RealSumProduct
open Real (log exp)
variable {ι b α : Type} [Fintype ι] [DecidableEq ι] [Fintype b] [Fintype α]
  {C r h n N k l a M : ℕ} {v ζ Z β Λ : ℝ}

structure ArrayData (b : Type) [Fintype b] (M a k l r h n N : ℕ)
    (ζ Z β Λ v : ℝ) where
  U : Type
  W : Type
  X : Type
  Y : Type
  [finU : Fintype U]
  [finW : Fintype W]
  [finX : Fintype X]
  [finY : Fintype Y]
  [inhU : Nonempty U]
  [inhW : Nonempty W]
  [inhX : Nonempty X]
  [inhY : Nonempty Y]
  H : Fin N → ℝ
  positive : ∀ i, 0 < H i
  sep : ∀ i j, i < j → Λ * H i ≤ H j
  S : Fin N → Option b → Matrix U W ℤ
  aspect : log (Fintype.card U) ≤ n + log (Fintype.card W)
  separate : ∀ i l k, l ≠ k → ∀ a q u, S i l a q * S i k a u = 0
  big : ∀ i l a q, |(S i l a q:ℝ)| ≤ exp (H i)
  small : ∀ i a q, |(S i none a q:ℝ)| ≤ exp (ζ*H i)
  factors : ∀ i, ∃ (e : ℕ) (g : b → ℕ), (∀ j, 0 < g j) ∧
    (∀ j a q, (g j:ℤ)^e ∣ S i (some j) a q) ∧ 2*ζ*H i ≤ e * log (univ.lcm g : ℕ)
  d : ℕ
  dp : 0 < d
  left : Fin d → X
  right : Fin d → Y
  uniformL : UniformLists.Uniform left
  uniformR : UniformLists.Uniform right
  symbolsL : log (Fintype.card X) ≤ M*r
  symbolsR : log (Fintype.card Y) ≤ M*unitSize r h
  R : Fin N → Fin n → Matrix (Fin d) (Fin d) ℤ
  regular : ∀ i j, (R i j).det ≠ 0
  bound : ∀ i j y x, |(R i j y x:ℝ)| ≤ exp (Z * H i/(4*n))
  tall : ∀ i, v * (1 + log (Fintype.card U) + log (Fintype.card W) + log d) ≤ H i
  packets : ∃ e : ℕ, ∀ z : ℕ, ∃ p > z, ∃ _ : Fact p.Prime,
    ∃ w : Witness _ _ _ _ _ p S none R left right a k l r (unitSize r h) β,
      Fintype.card w.V ≤ p^e

instance instP52ArrayDatafinU : (fun {α : Sort _} (_ : α) => α) (@ArrayData.finU) := @ArrayData.finU
instance instP52ArrayDatafinW : (fun {α : Sort _} (_ : α) => α) (@ArrayData.finW) := @ArrayData.finW
instance instP52ArrayDatafinX : (fun {α : Sort _} (_ : α) => α) (@ArrayData.finX) := @ArrayData.finX
instance instP52ArrayDatafinY : (fun {α : Sort _} (_ : α) => α) (@ArrayData.finY) := @ArrayData.finY
instance instP52ArrayDatainhU : (fun {α : Sort _} (_ : α) => α) (@ArrayData.inhU) := @ArrayData.inhU
instance instP52ArrayDatainhW : (fun {α : Sort _} (_ : α) => α) (@ArrayData.inhW) := @ArrayData.inhW
instance instP52ArrayDatainhX : (fun {α : Sort _} (_ : α) => α) (@ArrayData.inhX) := @ArrayData.inhX
instance instP52ArrayDatainhY : (fun {α : Sort _} (_ : α) => α) (@ArrayData.inhY) := @ArrayData.inhY

set_option maxHeartbeats 4000000 in
lemma rows {u w c n : ℕ} (hw : 0 < w) (hu : w ≤ u)
    (hb : u ≤ c*w) (hc : 0 < c) (hn : c ≤ n) : log u ≤ n + log w := by
  have hp := hw.trans_le hu
  have hm := Real.log_le_log (by positivity : (0:ℝ)<u) (Nat.cast_le.mpr hb)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hm
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<c),
    show (c:ℝ) ≤ n by exact_mod_cast hn]

def arrays (hn : 0 < N) (d : Output ι b α C r h n N ζ Z β Λ v) :
    ArrayData b (MatrixRoutes.sizeFactor ι) (ratio ι C) (HubRoutes.lowFee ι (loss ι C))
      (HubRoutes.roundFee ι (loss ι C)) r h n N ζ Z β Λ v where
  U := d.U
  W := d.W
  X := HubRoutes.Alphabet ι r
  Y := HubRoutes.Alphabet ι (unitSize r h)
  inhU := Fintype.card_pos_iff.mp (d.test.dim.trans_le (ProbeRank.size d.test ⟨0,hn⟩))
  inhW := Fintype.card_pos_iff.mp d.test.dim
  inhX := ⟨d.left ⟨0,d.dp⟩⟩
  inhY := ⟨d.right ⟨0,d.dp⟩⟩
  H i := d.J*d.H i
  positive i := mul_pos (Nat.cast_pos.mpr d.jpos) (zero_lt_one.trans_le (d.hp i))
  sep i j hij := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (d.sep i j hij) (Nat.cast_nonneg _)
  S := d.S
  aspect := rows d.test.dim (ProbeRank.size d.test ⟨0,hn⟩) d.test.ratio d.apos d.aspect
  separate := d.test.separate
  big := d.test.big
  small := d.test.small
  factors := d.test.factors
  d := d.d
  dp := d.dp
  left := d.left
  right := d.right
  uniformL := d.uniformL
  uniformR := d.uniformR
  symbolsL := PacketScales.box ι _
  symbolsR := PacketScales.box ι _
  R := d.R
  regular := d.regular
  bound := d.small
  tall := d.tall
  packets := ⟨_,d.packets⟩

set_option maxHeartbeats 4000000 in
lemma setup (hr : PacketScales.need ι b C ≤ r) : Setup ι C r := by
  unfold PacketScales.need at hr
  have hx := Nat.lt_two_pow_self (n:=r)
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

end
end PacketCore
end

section
namespace RationalInverses
noncomputable section
open Classical Finset
open scoped Kronecker
variable {B V U W : Type} [Fintype U] [Fintype V] [Fintype W]
  [DecidableEq W] {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fintype W] in
set_option maxHeartbeats 4000000 in
lemma column (P : Matrix V B K) (T : Matrix U W K) (D : Matrix (B × W) (V × U) K)
    (b : B) (Q : Matrix B B K) (h : D * (P ⊗ₖ T) = Q ⊗ₖ (1 : Matrix W W K))
    (hb : Q b b = 1) : ∃ L : Matrix W U K, L * T = 1 := by
  refine ⟨Matrix.of fun x u => ∑ v, D (b,x) (v,u) * P v b,?_⟩
  ext x y
  have he := congrArg (fun A => A (b,x) (b,y)) h
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,hb,one_mul] at he
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply,sum_mul,mul_assoc]
  exact (sum_comm).trans he

set_option maxHeartbeats 4000000 in
lemma invert {T : Matrix W W ℤ} (ht : T.det ≠ 0) :
    ∃ L : Matrix W W ℚ, L * T.map (Int.cast : ℤ → ℚ) = 1 := by
  let R := (Int.castRingHom ℚ).mapMatrix T
  have he : R.det ≠ 0 := by
    unfold R
    rw [← RingHom.map_det]
    simpa using ht
  exact ⟨R⁻¹,R.nonsing_inv_mul (isUnit_iff_ne_zero.mpr he)⟩

set_option maxHeartbeats 4000000 in
lemma transfer (T : Matrix U W ℤ) {D : Matrix W U (ZMod p)}
    (h : D * T.map (Int.cast : ℤ → ZMod p) = 1) :
    ∃ L : Matrix W U ℚ, L * T.map (Int.cast : ℤ → ℚ) = 1 := by
  let Q := D.map (fun z => (z.val:ℤ))
  have hq : Q.map (Int.castRingHom (ZMod p)) = D := by ext;simp [Q]
  have hp : (Int.castRingHom (ZMod p)).mapMatrix (Q*T) = 1 := by
    change (Q*T).map (Int.castRingHom (ZMod p)) = _
    rw [Matrix.map_mul,hq]
    exact h
  have hn : (Q*T).det ≠ 0 := by
    intro hn
    have he := (Int.castRingHom (ZMod p)).map_det (Q*T)
    rw [hn,map_zero,hp,Matrix.det_one] at he
    exact zero_ne_one he
  obtain ⟨V,hv⟩ := invert hn
  change V * (Q*T).map (Int.castRingHom ℚ) = 1 at hv
  rw [Matrix.map_mul,← Matrix.mul_assoc] at hv
  exact ⟨_,hv⟩

omit [Fintype W] in
set_option maxHeartbeats 4000000 in
lemma separate (T T' : Matrix U W ℤ) {D : Matrix W U ℚ} (h : D * T.map (Int.cast : ℤ → ℚ) = 1)
    (hd : ∀ u i j, T u i * T' u j = 0) :
    ∃ L : Matrix W U ℚ, L * (T - T').map (Int.cast : ℤ → ℚ) = 1 := by
  let L : Matrix W U ℚ := Matrix.of fun i u => if ∃ j, T u j ≠ 0 then D i u else 0
  refine ⟨L,Eq.trans ?_ h⟩
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : ∃ k, T u k ≠ 0
  · obtain ⟨k,hk⟩ := hu
    have hz := (mul_eq_zero.mp (hd u k j)).resolve_left hk
    simp [L,show ∃ l, T u l ≠ 0 from ⟨k,hk⟩,hz]
  · have hz : T u j = 0 := not_ne_iff.mp fun hn => hu ⟨j,hn⟩
    simp [L,hu,hz]

end
end RationalInverses
end

section
namespace PacketLeft
noncomputable section
open Classical Finset RationalInverses DecodingMatrices

variable {I J D U W X Y L : Type} [Fintype J]
    [Fintype D] [Fintype U] [DecidableEq W] {p r v k l a : ℕ}
    [Fact p.Prime] {β : ℝ}
    {S : I → L → Matrix U W ℤ} {q : L} {A : I → J → Matrix D D ℤ}
    {x : D → X} {y : D → Y}
    (w : PacketWitness.Witness I J L X Y p S q A x y a k l r v β)

include w in
set_option maxHeartbeats 4000000 in
lemma independent [Fintype W] [Nonempty Y] (hβ : 0 ≤ β) (i : I) :
    ∃ L : Matrix W U ℚ, L * (S i q).map (Int.cast : ℤ → ℚ) = 1 := by
  let y₀ (j : J) : Y := Classical.ofNonempty
  obtain ⟨D,hD⟩ := w.reads i y₀
  let P := fun j => w.G i j (y₀ j)
  have hb : ((∅ : Finset J).card:ℝ) ≤ β*Fintype.card J := by
    simp only [card_empty,Nat.cast_zero]; positivity
  have h := (hD i P ∅ hb (fun _ _ => rfl)).2 rfl
  let b : J → w.B := fun _ => Classical.ofNonempty
  let Q := together (fun j => w.π * P j)
  have he : Q b b = 1 := by
    refine prod_eq_one (f:=fun j => (w.π * P j) (b j) (b j)) fun j _ => ?_
    simp [P,w.post]
  obtain ⟨Z,hZ⟩ := column _ _ _ b Q h he
  exact transfer (S i q) (D:=Z) hZ

end
end PacketLeft
end

section
namespace Separate
noncomputable section
open Classical Finset

variable {K X Y U V I : Type} [Field K] {r s : ℕ}

 
def SumOf (r : ℕ) (A : X → Y → K) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : Fintype.card D ≤ r) (f : X → D → K) (g : Y → D → K),
    ∀ x y, A x y = ∑ d, f x d * g y d

set_option maxHeartbeats 4000000 in
lemma factor [Fintype Y] (A : Matrix X Y K) :
    ∃ (B : Matrix X (Fin A.rank) K) (C : Matrix (Fin A.rank) Y K), B * C = A := by
  let f := A.mulVecLin
  let e : LinearMap.range f ≃ₗ[K] (Fin A.rank → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi,Fintype.card_fin];rfl)
  let u := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let v := e.toLinearMap.comp f.rangeRestrict
  refine ⟨LinearMap.toMatrix' u,LinearMap.toMatrix' v,?_⟩
  have h : u.comp v = Matrix.toLin' A := by
    apply LinearMap.ext
    intro x
    simp [u,v,f]
  rw [← LinearMap.toMatrix'_comp,h,LinearMap.toMatrix'_toLin']

set_option maxHeartbeats 4000000 in
lemma of_matrix [Fintype Y] (A : Matrix X Y K) : SumOf A.rank (fun i j => A i j) := by
  obtain ⟨B,C,h⟩ := factor A
  refine ⟨Fin A.rank,inferInstance,by simp,fun i k => B i k,fun j k => C k j,fun i j => ?_⟩
  exact congrArg (fun M => M i j) h.symm

set_option maxHeartbeats 4000000 in
lemma unit (g : X → K) (f : Y → K) : SumOf 1 (fun i j => g i * f j) :=
  ⟨Unit,inferInstance,by simp,fun i _ => g i,fun j _ => f j,by simp⟩

set_option maxHeartbeats 4000000 in
lemma from_rows [Fintype X] (A : X → Y → K) :
    SumOf (Fintype.card X) A :=
  ⟨X,inferInstance,le_rfl,fun i k => if k = i then 1 else 0,fun j k => A k j,by simp⟩

set_option maxHeartbeats 4000000 in
lemma from_columns [Fintype Y] (A : X → Y → K) :
    SumOf (Fintype.card Y) A :=
  ⟨Y,inferInstance,le_rfl,fun i k => A i k,fun j k => if k = j then 1 else 0,by simp⟩

variable {A : X → Y → K}

set_option maxHeartbeats 4000000 in
lemma SumOf.mono (h : SumOf r A) (hr : r ≤ s) : SumOf s A := by
  obtain ⟨D,ht,hd,h⟩ := h
  exact ⟨D,ht,hd.trans hr,h⟩

set_option maxHeartbeats 4000000 in
lemma SumOf.zero (h : SumOf 0 A) : A = 0 := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  have : IsEmpty D := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
  funext i j
  simp [h]

set_option maxHeartbeats 4000000 in
lemma SumOf.pull (h : SumOf r A) (a : U → X) (b : V → Y) :
    SumOf r (fun i j => A (a i) (b j)) := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  exact ⟨D,ht,hd,f ∘ a,g ∘ b,fun _ _ => h ..⟩

set_option maxHeartbeats 4000000 in
lemma SumOf.swap (h : SumOf r A) : SumOf r (fun y x => A x y) := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  exact ⟨D,ht,hd,g,f,fun x y => (h _ _).trans (sum_congr rfl fun _ _ => mul_comm ..)⟩

set_option maxHeartbeats 4000000 in
lemma SumOf.neg (h : SumOf r A) : SumOf r (fun i j => -A i j) := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  exact ⟨D,ht,hd,fun i k => - f i k,g,by simp [h]⟩

variable [Fintype I] {F : I → X → Y → K} {n : I → ℕ}

set_option maxHeartbeats 4000000 in
lemma total (hf : ∀ i, SumOf (n i) (F i)) :
    SumOf (∑ i, n i) (fun x y => ∑ i, F i x y) := by
  choose D ht hd f g h using hf
  refine ⟨Σ i, D i,inferInstance,?_, fun x k => f k.1 x k.2,fun y k => g k.1 y k.2,?_⟩
  · rw [Fintype.card_sigma]
    exact sum_le_sum fun i _ => hd i
  · intro x y
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => h i x y

set_option maxHeartbeats 4000000 in
lemma combine (hf : ∀ i, SumOf (n i) (F i)) :
    SumOf (∏ i, n i) (fun x y => ∏ i, F i x y) := by
  choose D ht hd f g h using hf
  refine ⟨(i : I) → D i,inferInstance,?_, fun x d => ∏ i, f i x (d i),
    fun y d => ∏ i, g i y (d i),?_⟩
  · rw [Fintype.card_pi]
    exact prod_le_prod fun i _ => hd i
  · intro x y
    simp_rw [h]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun _ _ => prod_mul_distrib

set_option maxHeartbeats 4000000 in
lemma stack (hf : ∀ i, SumOf (n i) (F i)) :
    SumOf (∑ i, n i) (fun x (y : I × Y) => F y.1 x y.2) := by
  choose D ht hd f g h using hf
  refine ⟨Σ i, D i,inferInstance,?_,fun x k => f k.1 x k.2,
    fun y k => if k.1 = y.1 then g k.1 y.2 k.2 else 0,?_⟩
  · rw [Fintype.card_sigma]
    exact sum_le_sum fun i _ => hd i
  · intro x y
    rw [Fintype.sum_sigma,sum_eq_single_of_mem y.1 (mem_univ _)]
    · simpa using h y.1 x y.2
    intro i _ hi
    simp [hi]

set_option maxHeartbeats 4000000 in
lemma SumOf.plus {B : X → Y → K} (h : SumOf r A) (k : SumOf s B) :
    SumOf (r+s) (fun i j => A i j + B i j) := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  obtain ⟨E,hu,he,u,v,k⟩ := k
  refine ⟨D ⊕ E,inferInstance,by rw [Fintype.card_sum];omega,
    fun x => Sum.elim (f x) (u x),fun y => Sum.elim (g y) (v y),?_⟩
  intro x y
  simp [Fintype.sum_sum_type,h,k]

set_option maxHeartbeats 4000000 in
lemma SumOf.scale (h : SumOf r A) (c : X → K) :
    SumOf r (fun x y => c x * A x y) := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  refine ⟨D,ht,hd,fun x i => c x * f x i,g,?_⟩
  simp [h,mul_sum,mul_assoc]

end
end Separate
end

section
namespace SeparationCost
noncomputable section
open Classical Finset Separate
open Real (exp log)

variable {X Y U V I K : Type} [Field K] {A : X → Y → K} {a b : ℝ}

def Bound (a : ℝ) (A : X → Y → K) := ∃ r : ℕ, (r:ℝ) ≤ exp a ∧ SumOf r A

set_option maxHeartbeats 4000000 in
lemma Bound.mono (h : Bound a A) (ha : a ≤ b) : Bound b A := by
  obtain ⟨r,hr,h⟩ := h
  exact ⟨r,hr.trans (Real.exp_le_exp.mpr ha),h⟩

set_option maxHeartbeats 4000000 in
lemma Bound.pull (h : Bound a A) (x : U → X) (y : V → Y) :
    Bound a (fun i j => A (x i) (y j)) := by
  obtain ⟨r,hr,h⟩ := h
  exact ⟨r,hr,h.pull ..⟩

set_option maxHeartbeats 4000000 in
lemma card_exp (I : Type) [Fintype I] : (Fintype.card I:ℝ) ≤ exp (log (Fintype.card I)) := by
  rcases isEmpty_or_nonempty I with h|h
  · simp
  exact (Real.exp_log (Nat.cast_pos.mpr (Fintype.card_pos (α:=I)))).symm.le

set_option maxHeartbeats 4000000 in
lemma Bound.fore [Fintype X] (A : X → Y → K) :
    Bound (log (Fintype.card X)) A :=
  ⟨_,card_exp _,from_rows _⟩

set_option maxHeartbeats 4000000 in
lemma Bound.rear [Fintype Y] (A : X → Y → K) :
    Bound (log (Fintype.card Y)) A :=
  ⟨_,card_exp _,from_columns _⟩

set_option maxHeartbeats 4000000 in
lemma Bound.zero (a : ℝ) : Bound a (0 : X → Y → K) :=
  ⟨0,by rw [Nat.cast_zero];exact (Real.exp_pos _).le,Empty,inferInstance,by simp,0,0,by simp⟩

set_option maxHeartbeats 4000000 in
lemma rank [Fintype Y] (M : Matrix X Y K) (ha : (M.rank:ℝ) ≤ exp a) :
    Bound a (fun i j => M i j) :=
  ⟨_,ha,of_matrix M⟩

variable [Fintype I] {F : I → X → Y → K} {c : I → ℝ}

set_option maxHeartbeats 4000000 in
lemma product (h : ∀ i, Bound (c i) (F i)) :
    Bound (∑ i, c i) (fun x y => ∏ i, F i x y) := by
  choose n hn hs using h
  refine ⟨_,?_,combine hs⟩
  rw [Nat.cast_prod,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hn i

set_option maxHeartbeats 4000000 in
lemma total (h : ∀ i, Bound a (F i)) :
    Bound (log (Fintype.card I)+a) (fun x y => ∑ i, F i x y) := by
  choose n hn hs using h
  refine ⟨_,?_,Separate.total hs⟩
  rw [Nat.cast_sum,Real.exp_add]
  refine (sum_le_sum (g:=fun _ => exp a) fun i _ => hn i).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_exp I) (Real.exp_pos _).le

set_option maxHeartbeats 4000000 in
lemma stack (h : ∀ i, Bound a (F i)) :
    Bound (log (Fintype.card I)+a) (fun x (y : I × Y) => F y.1 x y.2) := by
  choose n hn hs using h
  refine ⟨_,?_,Separate.stack hs⟩
  rw [Nat.cast_sum,Real.exp_add]
  refine (sum_le_sum (g:=fun _ => exp a) fun i _ => hn i).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_exp I) (Real.exp_pos _).le

end
end SeparationCost
end
