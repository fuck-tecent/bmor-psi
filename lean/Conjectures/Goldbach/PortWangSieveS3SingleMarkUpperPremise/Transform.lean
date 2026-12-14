import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Bridge
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Window
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Geometry

section

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


def hybridShape : Shape := fun H ν α W T U =>
  ∀ q a b c, α q ≠ 0 → W a ≠ 0 → T b ≠ 0 → U c ≠ 0 →
    (2*r6Log H a + r6Log H b ≤ 1-2*ν-5/100000 ∨ a=1 ∧ b=1) ∧
      (r6Log H b/2 + r6Log H c ≤ 83051/1000000 ∨
        (r6Log H b/2 + r6Log H c ≤ 12401/100000 ∧
          r6Log H b/2 + r6Log H c +
            2*(r6Log H q + r6Log H a + r6Log H b + r6Log H c) - 1 +
            3/2*(ν-r6Log H q) ≤ 24889/100000)) ∧
      r6Log H q + r6Log H a + r6Log H b + r6Log H c ≤ 582505/1000000

theorem hybrid_stable : Stable hybridShape := by
  intro H ν α W T U α' W' T' U' h hq hw ht hu q a b c q' a' b' c'
  exact h q a b c (hq _ q') (hw _ a') (ht _ b') (hu _ c')

end WangS7
end

end

section

/-!
Transfer a second left factor before Fourier inversion.
Adapted from r5_first_integral in Dyadic2kLitHighModulusGhClosure,
logtrusoul and Goldbach-Proofs contributors, Apache-2.0.
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Block

def hybridAmp (H u : ℕ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) (x : ℝ) (p : R3Outer) : ℂ :=
  G ((p.q:ℝ)*p.w*u*x + (H:ℝ)/(M*p.n))

theorem transfer_integral (u : ℕ) (hu : 0 < u) {d : ℕ} (hd : 0 < d) (H e : ℕ) (t : ℤ)
    (G : 𝓢(ℝ, ℂ)) (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0)
    {M R Q Y : ℝ} (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q)
    (p : R3Outer) (hn : 0 < p.n) (hq : Q/2 ≤ (p.q:ℝ)*p.w*u)
    (hY : |(H:ℝ)/(M*p.n)| ≤ Y) (r : ℕ × ℕ) (hr : 0 < r.1 ∧ 0 < r.2)
    (c : ℕ × ℕ → ℂ) (j : ℤ) :
    c r * r5First H d e t G M p (u*r.1,r.2) j = ((M/((d:ℝ)*R):ℝ):ℂ) *
      ∫ x in r5Window Q Y, hybridAmp H u G M x p *
        (r5Xi d M R c x j r *
          dispersionInversePhase (p.v.1*r.2) ((H:ℤ)*e*t*p.f*j) (p.v.2*(u*r.1))) := by
  have h₁ := hr.1
  have h₂ := hr.2
  have hqw := (half_pos hQ).trans_le hq
  have hq' : 0 < (p.q:ℝ) := pos_of_mul_pos_left (pos_of_mul_pos_left hqw (by positivity)) (by positivity)
  have hw : 0 < (p.w:ℝ) := pos_of_mul_pos_right (pos_of_mul_pos_left hqw (by positivity)) (by positivity)
  have hmain := abl_moving_reciprocity_integral (G : ℝ → ℂ) hg
    (q := (p.q:ℝ)*p.w*u) (M := M) (n := (p.n:ℝ)) (d := (d:ℝ))
    (r₁ := (r.1:ℝ)) (r₂ := (r.2:ℝ)) (a := (H:ℝ)) (h := (j:ℝ)) hQ hq hM
    (by positivity) (by positivity) (by positivity) (by positivity) hY
  have hx : (j:ℝ) / r5Length d M p (u*r.1,r.2) = (j:ℝ)*M/((p.q:ℝ)*p.w*u*d*r.1*r.2) := by
    simp only [r5Length, Nat.cast_mul]; rw [div_div_eq_mul_div]; ring
  have hy : ((p.q*d:ℕ):ℝ)*((u*r.1:ℕ):ℝ)*((p.w*r.2:ℕ):ℝ)*p.n =
      (p.q:ℝ)*p.w*u*d*r.1*r.2*p.n := by push_cast; ring
  have hz : (r5Length d M p (u*r.1,r.2))⁻¹ =
      M/((d:ℝ)*R) * (R/((r.1:ℝ)*r.2)) * ((p.q:ℝ)*p.w*u)⁻¹ := by
    simp only [r5Length, Nat.cast_mul]
    field_simp
  let D := dispersionInversePhase (p.v.1*r.2) ((H:ℤ)*e*t*p.f*j) (p.v.2*(u*r.1))
  have hint : (∫ x in r5Window Q Y, hybridAmp H u G M x p * (r5Xi d M R c x j r * D)) =
      (c r * ((R/((r.1:ℝ)*r.2):ℝ):ℂ) * D) *
      ∫ x in r5Window Q Y, hybridAmp H u G M x p * crossCuspExp (-((j:ℝ)*M/((d:ℝ)*r.1*r.2))*x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold r5Xi
    ring
  rw [hint]
  unfold r5Window hybridAmp
  rw [← hmain, r5First, r5Phase]
  rw [hx,hy,hz]
  simp only [D, Complex.ofReal_mul]
  ring
 
end Block

end WangS7
end

end

section

/-!
Row arithmetic after the outer factors are moved across the phase.
Based on the Wang S4 distribution argument, using the modules
MoveBranch of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Block

def Outer.s (v : Outer) := v.b*v.u
def Outer.c (v : Outer) := v.n*v.w

variable {x : Block} {v : Outer} {r t : ℕ}

theorem outer_pos (hv : v ∈ x.left) :
    0 < v.q ∧ 0 < v.n ∧ 0 < v.b ∧ 0 < v.u ∧ 0 < v.w := by
  obtain ⟨⟨hq,hn,hb,hu,hw⟩,_⟩ := left_iff.mp hv
  exact ⟨(mem_filter.mp (mem_filter.mp hq).1).2.1.pos,
    Nat.zero_lt_of_lt (mem_Ioc.mp hn).1,Nat.zero_lt_of_lt (mem_Ioc.mp hb).1,
    (slice_info hu).2.1.pos,(slice_info hw).2.1.pos⟩

theorem inner_pos (hp : (r,t) ∈ x.right) : 0 < r ∧ 0 < t := by
  obtain ⟨⟨hr,ht⟩,_⟩ := right_iff.mp hp
  exact ⟨(slice_info hr).2.1.pos,(slice_info ht).2.1.pos⟩

def normQ (x : Block) := x.Q*(x.X*x.Y)*x.X

def bigN (x : Block) := x.N*(x.X*x.Y)
def bigC (x : Block) := x.N*x.X

theorem Positive.normQ_pos (hp : x.Positive) : 0 < x.normQ :=
  Nat.mul_pos (Nat.mul_pos hp.Q (Nat.mul_pos hp.X hp.Y)) hp.X

theorem triple_bounds (hv : v ∈ x.left) :
    x.normQ ≤ v.q*v.u*v.w ∧ v.q*v.u*v.w ≤ 16*x.normQ := by
  obtain ⟨⟨hq,_,_,hu,hw⟩,_⟩ := left_iff.mp hv
  have hq' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1
  have h₁ := us_box hu
  have h₂ := ws_box hw
  exact ⟨Nat.mul_le_mul (Nat.mul_le_mul hq'.1 h₁.1) h₂.1,
    (Nat.mul_le_mul (Nat.mul_le_mul hq'.2.le h₁.2.le) h₂.2.le).trans_eq
      (by unfold normQ; ring)⟩

def Allowed (x : Block) (E : ℕ) : Prop :=
  ∀ v ∈ x.left, v.c.Coprime E ∧ v.s % E = v.c % E

theorem one_allowed (x : Block) : x.Allowed 1 := by
  intro v _
  exact ⟨Nat.coprime_one_right _, Nat.mod_one _ |>.trans (Nat.mod_one _).symm⟩

theorem self_allowed {x : Block} (hu : ∀ u ∈ x.us, u = 1) (hw : ∀ w ∈ x.ws, w = 1) :
    x.Allowed x.e := by
  intro v hv
  obtain ⟨⟨_,_,_,hu',hw'⟩,_,hn,_,_,_,_,_,he,_⟩ := left_iff.mp hv
  simpa only [Outer.c,Outer.s,hu _ hu',hw _ hw',mul_one] using And.intro hn he.symm


def retained (x : Block) := if x.X = 1 ∧ x.Y = 1 then x.e else 1
def omitted (x : Block) := if x.X = 1 ∧ x.Y = 1 then 1 else x.e

theorem retained_mul (x : Block) : x.retained * x.omitted = x.e := by
  unfold retained omitted
  split <;> simp

theorem ret_pos (x : Block) : 0 < x.retained := by
  unfold retained
  split
  · exact x.he
  · decide

theorem om_pos (x : Block) : 0 < x.omitted := by
  unfold omitted
  split
  · decide
  · exact x.he

def index (x : Block) (v : Outer) := x.omitted * v.f x.e

theorem index_pos (hv : v ∈ x.left) : 0 < x.index v := Nat.mul_pos x.om_pos (shift_pos hv)

theorem ret_index (x : Block) (v : Outer) :
    x.retained * x.index v = x.e * v.f x.e := by rw [index,← mul_assoc,retained_mul]

theorem index_mul (hv : v ∈ x.left) :
    v.q*x.retained*x.index v = ((v.n:ℤ)-v.b).natAbs := by
  rw [mul_assoc,ret_index,← mul_assoc,shift_mul hv]

theorem index_eq (hv : v ∈ x.left) :
    (v.n:ℤ) = v.b + v.σ * x.retained * x.index v * v.q := by
  rw [mul_assoc v.σ,← Nat.cast_mul,ret_index,Nat.cast_mul,← mul_assoc,← shift_eq hv]

theorem index_bound (hv : v ∈ x.left) : x.Q*x.retained*x.index v < x.N := by
  rw [mul_assoc,ret_index,← mul_assoc]
  exact shift_bound hv

theorem allowed (x : Block) : x.Allowed x.retained := by
  unfold retained
  split
  next h =>
    apply self_allowed
    · intro u hu
      obtain ⟨i,j,hi,hj,he⟩ := pair_nonzero (a:=x.W) (b:=x.T) (slice_info hu).2.2.2
      have h₁ := x.boxW _ hi
      have h₂ := x.boxT _ hj
      rw [← he,show i=1 by omega,show j=1 by omega,one_mul]
    · intro w hw
      have := ws_box hw
      omega
  · exact one_allowed x

def group (x : Block) (σ : ℤ) (f : ℕ) := x.left.filter fun v =>
  v.σ = σ ∧ x.index v = f

def maxF (x : Block) := x.N / (x.Q*x.retained)

def Outer.pt (v : Outer) := (v.s,v.c)



theorem Positive.f_range (hp : x.Positive) (hv : v ∈ x.left) :
    x.index v ∈ Icc 1 x.maxF := by
  refine mem_Icc.mpr ⟨index_pos hv,(Nat.le_div_iff_mul_le (Nat.mul_pos hp.Q x.ret_pos)).mpr ?_⟩
  rw [mul_comm]
  exact (index_bound hv).le

theorem group_card (x : Block) (σ : ℤ) (f : ℕ) :
    (x.group σ f).card ≤ 16*x.N*x.normQ := by
  let S := range (2*x.Q) ×ˢ Ioc x.N (2*x.N) ×ˢ range (4*(x.X*x.Y)) ×ˢ range (2*x.X)
  have hc : S.card = 16*x.N*x.normQ := by
    simp only [S,normQ,card_product,card_range,Nat.card_Ioc,show 2*x.N-x.N=x.N by omega]
    ring
  rw [← hc]
  refine card_le_card_of_injOn (fun v => (v.q,v.n,v.u,v.w)) ?_ ?_
  · intro v hv
    obtain ⟨⟨hq,hn,_,hu,hw⟩,_⟩ := left_iff.mp (mem_filter.mp hv).1
    exact mem_product.mpr ⟨mem_range.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1).2,
      mem_product.mpr ⟨hn,mem_product.mpr ⟨mem_range.mpr (us_box hu).2,mem_range.mpr (ws_box hw).2⟩⟩⟩
  · rintro ⟨q,n,b,u,w⟩ ha ⟨q',n',b',u',w'⟩ hb he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    unfold group at ha hb
    obtain ⟨ha,hs,hf⟩ := mem_filter.mp ha
    obtain ⟨hb,hs',hf'⟩ := mem_filter.mp hb
    have h₁ := index_eq ha
    have h₂ := index_eq hb
    rw [hs,hf] at h₁
    rw [hs',hf'] at h₂
    dsimp only at h₁ h₂
    have : b = b' := by omega
    rw [this]

theorem outer_bounds (hv : v ∈ x.left) :
    (x.bigN ≤ v.s ∧ v.s ≤ 8*x.bigN) ∧ (x.bigC ≤ v.c ∧ v.c ≤ 4*x.bigC) := by
  obtain ⟨⟨_,hn,hb,hu,hw⟩,_⟩ := left_iff.mp hv
  have hn' := mem_Ioc.mp hn
  have hb' := mem_Ioc.mp hb
  have hx := us_box hu
  have hy := ws_box hw
  exact ⟨⟨Nat.mul_le_mul hb'.1.le hx.1,
    (Nat.mul_le_mul hb'.2 hx.2.le).trans_eq (by unfold bigN; ring)⟩,
    ⟨Nat.mul_le_mul hn'.1.le hy.1,
    (Nat.mul_le_mul hn'.2 hy.2.le).trans_eq (by unfold bigC; ring)⟩⟩

theorem outer_coprime (hv : v ∈ x.left) : v.s.Coprime v.c := by
  obtain ⟨_,_,_,_,_,_,hnu,hbw,_,_,hnb,huw⟩ := left_iff.mp hv
  exact (hnb.symm.mul_right (Nat.coprime_mul_iff_right.mp hbw).2).mul_left
      ((Nat.coprime_mul_iff_right.mp hnu).2.symm.mul_right huw)


theorem fiber_size (x : Block) (σ : ℤ) (f : ℕ) (p : ℕ × ℕ) :
    ((x.group σ f).filter fun v => v.pt = p).card ≤ p.1.divisors.card*p.2.divisors.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun v => (v.u,v.w)) ?_ ?_
  · intro v hv
    obtain ⟨hgroup,rfl⟩ := mem_filter.mp hv
    have hv₁ : v ∈ x.left := (mem_filter.mp hgroup).1
    obtain ⟨_,hn,hb,hu,hw⟩ := outer_pos hv₁
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,(Nat.mul_pos hb hu).ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,(Nat.mul_pos hn hw).ne'⟩⟩
  · rintro ⟨q,n,b,u,w⟩ ha ⟨q',n',b',u',w'⟩ hb h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨hb,he'⟩ := mem_filter.mp hb
    have heq := he.trans he'.symm
    simp only [Outer.pt,Outer.s,Outer.c,Prod.mk.injEq] at heq
    unfold group at ha hb
    obtain ⟨ha,hs,hf⟩ := mem_filter.mp ha
    obtain ⟨hb,hs',hf'⟩ := mem_filter.mp hb
    obtain ⟨_,_,_,hu,hw⟩ := outer_pos ha
    cases mul_right_cancel₀ hu.ne' heq.1
    cases mul_right_cancel₀ hw.ne' heq.2
    have h₁ := index_mul ha
    have h₂ := index_mul hb
    rw [hf] at h₁
    rw [hf'] at h₂
    have hpos := (index_pos ha).trans_eq hf
    have hq : q = q' := mul_right_cancel₀ x.ret_pos.ne'
      (mul_right_cancel₀ hpos.ne' (h₁.trans h₂.symm))
    rw [hq]

end Block

end WangS7
end

end

section

/-!
The unsmoothed cutoff is kept until the zero mode and the tail have been removed.
Uses Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Block

def ca (x : Block) (v : Outer) := x.A v.n * x.A v.b * x.WT v.u * x.W v.w
def cb (x : Block) (p : ℕ × ℕ) := x.U p.1 * x.TU p.2

def po (x : Block) (v : Outer) : R3Outer := ⟨v.f x.e,v.q,v.n,v.b,v.w⟩
def Outer.pr (v : Outer) (p : ℕ × ℕ) := (v.u*p.1,p.2)
def harmonic (x : Block) (v : Outer) (p : ℕ × ℕ) (j : ℤ) :=
  r5First x.L 1 x.e v.σ r5DispersionSchwartzTest x.M (x.po v) (v.pr p) j
def order (x : Block) := r6DispB x.M x.Q 1 x.R (r6BoxU x.H)
def approx (x : Block) (z : Point) : ℂ :=
  (x.ca z.1:ℂ) * x.cb z.2 * ∑ j ∈ r3SignedFrequencies x.order, x.harmonic z.1 z.2 j
def gap (x : Block) (v : Outer) (p : ℕ × ℕ) :=
  r5Sharp x.L 1 x.e x.he (r5MS x.M) r5DispersionSchwartzTest x.M (x.po v) (v.pr p) -
    r5Zero 1 r5DispersionSchwartzTest x.M (x.po v) (v.pr p)
def length (x : Block) (v : Outer) (p : ℕ × ℕ) :=
  r5Length 1 x.M (x.po v) (v.pr p)

variable {x : Block} {v : Outer} {p : ℕ × ℕ}

theorem admissible (hv : v ∈ x.left) :
    R3Admissible 1 x.e v.σ {v.f x.e} {v.q} {v.n} {v.w} (x.po v) := by
  obtain ⟨_,_,_,_,_,_,_,hb,_,_,hc,_⟩ := left_iff.mp hv
  obtain ⟨_,hn,_,_,hw⟩ := outer_pos hv
  refine ⟨mem_singleton_self _,mem_singleton_self _,mem_singleton_self _,mem_singleton_self _,
    shift_pos hv,hn,hw,hc,(Nat.coprime_mul_iff_right.mp hb).2.symm,?_⟩
  simp only [po,Nat.cast_one]
  linarith only [shift_eq hv]

theorem item_eq (hz : (v,p) ∈ x.dom) :
    x.item (v,p) = (x.ca v:ℂ) * x.cb p * x.gap v p := by
  obtain ⟨⟨hv,hp⟩,_⟩ := dom_iff.mp hz
  obtain ⟨_,_,_,hu,hw⟩ := outer_pos hv
  obtain ⟨hr,ht⟩ := inner_pos hp
  have h₁ := Nat.mul_pos hu hr
  have h₂ := Nat.mul_pos hw ht
  have he : v.n ≡ v.b [MOD v.q] := (left_iff.mp hv).2.2.2.2.2.2.2.2.2.1
  have hj : r5JJ x.L x.M v.q (v.n,v.u*p.1) (v.b,v.w*p.2) =
      ((v.u*p.1:ℕ):ℂ)*((v.w*p.2:ℕ):ℂ)*x.gap v p := by
    have h := r5_JJ_unfold (H:=x.L) (M:=x.M) (d:=1) x.he
      ⟨v.q,v.n,v.b,v.w⟩ (v.pr p) h₁ h₂
    simp only [Outer.pr,mul_one,he,ite_true] at h
    exact h
  have hu' : ((v.u*p.1:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have hw' : ((v.w*p.2:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  simp only [item,value,base,encode,hj,ca,cb,star_div₀,star_mul,star_natCast,
    Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]
  field_simp

theorem length_cap (hz : (v,p) ∈ x.cut) :
    x.length v p ≤ r5LengthCap x.M x.Q 1 x.R := by
  obtain ⟨hd,h₁,h₂⟩ := mem_filter.mp hz
  have hv := (dom_iff.mp hd).1.1
  have hq := (mem_Ico.mp (mem_filter.mp (mem_filter.mp (left_iff.mp hv).1.1).1).1).2
  simp only [length,r5Length,po,Outer.pr,r5LengthCap,mul_one,Nat.cast_one]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := Nat.mul_le_mul (Nat.mul_le_mul hq.le h₁.2.le) h₂.2.le
  exact_mod_cast h.trans (show 2*x.Q*(2*x.R)*(2*x.R) ≤ 32*x.Q*x.R*x.R by
    nlinarith [Nat.zero_le (x.Q*x.R*x.R)])

theorem Positive.truncate (hx : x.Positive) (hz : (v,p) ∈ x.cut) (k : ℕ)
    (hδ : 0 < r6BoxU x.H) :
    ‖x.gap v p - ∑ j ∈ r3SignedFrequencies x.order, x.harmonic v p j‖ ≤
      r3TailCost r5DispersionSchwartzTest k 1 (x.length v p) (r6BoxU x.H) := by
  obtain ⟨⟨hv,hp⟩,hc,hs⟩ := dom_iff.mp (mem_filter.mp hz).1
  obtain ⟨hq,_,_,hu,_⟩ := outer_pos hv
  obtain ⟨hr,ht⟩ := inner_pos hp
  have hrt := (right_iff.mp hp).2.2.2
  obtain ⟨_,_,_,_,_,_,hnu,_,_,_,_,huw⟩ := left_iff.mp hv
  have hu' := (Nat.coprime_mul_iff_right.mp hnu).2
  have hb : r6BoxU x.H * x.length v p ≤ x.order :=
    (mul_le_mul_of_nonneg_left (length_cap hz) hδ.le).trans (Nat.le_ceil _)
  rw [gap,sub_sub]
  exact r5_first_trunc (admissible hv) (by decide) x.he hq x.L (v.pr p)
    ⟨Nat.mul_pos hu hr,ht,((Nat.coprime_mul_iff_left.mp hs).2.mul_left hrt)⟩
    ⟨(hu'.mul_left huw.symm).mul_right hc,(Nat.coprime_mul_iff_left.mp hs).1⟩
    r5DispersionSchwartzTest (by exact_mod_cast hx.M) (r5MS x.M)
    (r5_sample_support hx.M) x.order k hδ hb

end Block

end WangS7
end

end

section

/-!
Control the divisor weights on both sides of the correlation.
Uses Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Block

def front (v : Outer) := (v.s.divisors.card:ℝ)*v.c.divisors.card
def rear (p : ℕ × ℕ) := (p.2.divisors.card:ℝ)*p.1.divisors.card

structure Small (x : Block) (T : ℝ) : Prop where
  huge : 120 ≤ T
  log : 1 ≤ Real.log x.H
  short : Real.log x.H ≤ T
  range : 2*x.R ≤ x.H
  a : ∀ v ∈ x.left, |x.ca v| ≤ T^20
  b : ∀ p ∈ x.right, |x.cb p| ≤ T^4
  front : ∀ v ∈ x.left, Block.front v ≤ T^2
  rear : ∀ p ∈ x.right, Block.rear p ≤ T^2


structure Caps (x : Block) (j : ℕ) (T : ℝ) : Prop where
  huge : 120 ≤ T
  log : 1 ≤ Real.log x.H
  short : Real.log x.H ≤ T
  range : 2*x.R ≤ x.H
  length : x.N ≤ x.H
  tau : ∀ n : ℕ, 0 < n → n ≤ (2*x.H)^2 →
    (n.divisors.card:ℝ) ≤ T ∧ (n.divisors.card:ℝ)^j ≤ T

variable {x : Block} {T : ℝ} {j P k : ℕ} {shape : Shape}

theorem Caps.short_tau (h : x.Caps j T) {m : ℕ} (hm : 0 < m) (hl : m ≤ 2*x.H) :
    (m.divisors.card:ℝ) ≤ T ∧ (m.divisors.card:ℝ)^j ≤ T :=
  h.tau _ hm (hl.trans (Nat.le_self_pow (by decide) _))

theorem Caps.pair (ht : x.Caps j T) {a b : ℕ → ℝ}
    (ha : ∀ n, |a n| ≤ (n.divisors.card:ℝ)^j)
    (hb : ∀ n, |b n| ≤ (n.divisors.card:ℝ)^j)
    {m : ℕ} (hm : 0 < m) (hl : m ≤ 2*x.H) :
    |divisorConvolution a b m| ≤ T^3 := by
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) ht.huge
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ m.divisors, T*T := by
      refine sum_le_sum fun d hd => ?_
      have hd' := Nat.pos_of_mem_divisors hd
      have hd₁ := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)
      have hd₂ := Nat.div_pos hd₁ hd'
      rw [abs_mul]
      exact mul_le_mul ((ha _).trans (ht.short_tau hd' (hd₁.trans hl)).2)
        ((hb _).trans (ht.short_tau hd₂ ((Nat.div_le_self ..).trans hl)).2)
        (abs_nonneg _) hT.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,show T^3=T*(T*T) by ring]
      exact mul_le_mul_of_nonneg_right (ht.short_tau hm hl).1 (by positivity)

theorem Caps.small (ht : x.Caps j T) (hr : Ready shape j P k x) : x.Small T := by
  obtain ⟨_,hph⟩ := hr.physical
  obtain ⟨_,hw,_⟩ := hr.plan
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) ht.huge
  have hw' (n : ℕ) := (hw.size n).1
  have ht' (n : ℕ) := (hw.size n).2.1
  have hu' (n : ℕ) := (hw.size n).2.2
  have hn (m : ℕ) (hm : m ∈ Ioc x.N (2*x.N)) :
      0 < m ∧ m ≤ 2*x.H :=
    ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hm).1,
      (mem_Ioc.mp hm).2.trans (Nat.mul_le_mul_left _ ht.length)⟩
  have hv (m : ℕ) (hm : m < 2*x.R) : m ≤ 2*x.H := (hm.le.trans ht.range).trans (by omega)
  have hA (m : ℕ) (hm : m ∈ Ioc x.N (2*x.N)) : |x.A m| ≤ T^8 := by
    have h := hn m hm
    refine (hph.shortWeight m).trans ?_
    rw [show T^8=(T*T)^4 by ring]
    exact pow_le_pow_left₀ (mul_nonneg (Real.log_natCast_nonneg _) (by positivity))
      (mul_le_mul ht.short (ht.short_tau h.1 h.2).1 (by positivity) hT.le) _
  refine ⟨ht.huge,ht.log,ht.short,ht.range,?_,?_,?_,?_⟩
  · intro v hm
    obtain ⟨⟨_,hvn,hvb,hvu,hvw⟩,_⟩ := left_iff.mp hm
    have h₁ := slice_info hvu
    have h₂ := slice_info hvw
    have h₃ : |x.WT v.u| ≤ T^3 := ht.pair hw' ht' h₁.2.1.pos (hv _ h₁.1)
    have h₄ : |x.W v.w| ≤ T := (hw' _).trans (ht.short_tau h₂.2.1.pos (hv _ h₂.1)).2
    simp only [ca,abs_mul]
    rw [show T^20=T^8*T^8*T^3*T by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hA _ hvn) (hA _ hvb) (abs_nonneg _) (by positivity))
      h₃ (abs_nonneg _) (by positivity)) h₄ (abs_nonneg _) (by positivity)
  · intro p hm
    obtain ⟨⟨hr,hs⟩,_⟩ := right_iff.mp hm
    have h₁ := slice_info hr
    have h₂ := slice_info hs
    have h₃ : |x.U p.1| ≤ T := (hu' _).trans (ht.short_tau h₁.2.1.pos (hv _ h₁.1)).2
    have h₄ : |x.TU p.2| ≤ T^3 := ht.pair ht' hu' h₂.2.1.pos (hv _ h₂.1)
    rw [cb,abs_mul,show T^4=T*T^3 by ring]
    exact mul_le_mul h₃ h₄ (abs_nonneg _) hT.le
  · intro v hm
    obtain ⟨⟨_,hvn,hvb,hvu,hvw⟩,_⟩ := left_iff.mp hm
    have h₁ := slice_info hvu
    have h₂ := slice_info hvw
    have hs : v.s ≤ (2*x.H)^2 := by
      rw [sq]; exact Nat.mul_le_mul (hn _ hvb).2 (hv _ h₁.1)
    have hc : v.c ≤ (2*x.H)^2 := by
      rw [sq]; exact Nat.mul_le_mul (hn _ hvn).2 (hv _ h₂.1)
    rw [front,sq]
    exact mul_le_mul (ht.tau _ (Nat.mul_pos (hn _ hvb).1 h₁.2.1.pos) hs).1
      (ht.tau _ (Nat.mul_pos (hn _ hvn).1 h₂.2.1.pos) hc).1 (by positivity) hT.le
  · intro p hm
    obtain ⟨⟨hr,hs⟩,_⟩ := right_iff.mp hm
    have h₁ := slice_info hr
    have h₂ := slice_info hs
    rw [rear,sq]
    exact mul_le_mul (ht.short_tau h₂.2.1.pos (hv _ h₂.1)).1
      (ht.short_tau h₁.2.1.pos (hv _ h₁.1)).1 (by positivity) hT.le


structure Quiet (j P a k H : ℕ) : Prop where
  large : R6Large H
  slow : R6Slow H k j
  huge : 120 ≤ (H:ℝ)^r6ι
  log : 1 ≤ Real.log H
  power : (Real.log H)^a ≤ (H:ℝ)^r6ι
  boost : 8*(Real.log H)^P ≤ (H:ℝ)^r6ι

theorem quiet_eventual (j P a : ℕ) : ∀ᶠ k : ℕ in atTop, Quiet j P a k (2^k) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  filter_upwards [ht.eventually r6_large,r6_slow j,
    hn.eventually ((tendsto_rpow_atTop r6_ιpos).eventually_ge_atTop 120),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
    hn.eventually (abl_eventually_logPower_mul_le_rpow a (C:=1) (by norm_num) r6_ιpos),
    hn.eventually (abl_eventually_logPower_mul_le_rpow P (C:=8) (by norm_num) r6_ιpos)]
    with k hg hs hh hl ha hp
  exact ⟨hg,hs,hh,hl,by simpa only [Function.comp_apply,one_mul] using ha,hp⟩

variable {x : Block} {j P a k H : ℕ} {shape : Shape}

theorem Quiet.tau (hq : Quiet j P a k H) {n : ℕ} (hn : 0 < n) (hle : n ≤ (2*H)^2) :
    (n.divisors.card:ℝ) ≤ (H:ℝ)^r6ι ∧ (n.divisors.card:ℝ)^j ≤ (H:ℝ)^r6ι := by
  let : R6Large H := hq.large
  have h : R6Up H n 10 := by
    have hu := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
      (r6_exact H 1)).power 2
    refine (hu.raise (by unfold r6ι; norm_num : (r6ι+1)*((2:ℕ):ℝ) ≤ 10)).of_le
      (Nat.cast_nonneg _) ?_
    rw [Real.rpow_one]
    exact_mod_cast hle
  have ht : (n.divisors.card:ℝ) ≤ (r3Tau n:ℝ) := Nat.cast_le.mpr (r3Tau_bound hn le_rfl)
  exact ⟨ht.trans (hq.slow.tau _ h).le,
    (pow_le_pow_left₀ (by positivity) ht j).trans (hq.slow.tauJ _ h).le⟩

theorem Quiet.caps (hq : Quiet j P a k x.H) (hr : Ready shape j P k x) :
    x.Caps j ((x.H:ℝ)^r6ι) := by
  let : R6Large x.H := hq.large
  obtain ⟨_,hp⟩ := hr.physical
  have hM := hr.pos.M
  have hN := hr.pos.N
  have hx : 332/1000 ≤ r4X x.H x.N :=
    (hbSplit_admissible (by linarith only [hp.exponent.1]) hp.exponent.2).1
  have hg : 2*x.R ≤ x.H := by
    have hR : R6Up x.H x.R (limit-r4X x.H x.N) := ⟨by positivity,hr.scale.rmax⟩
    have hu := (r6_cst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hR
    have hh := (hu.raise (b:=1) (by unfold limit r6ι; linarith only [hx])).le
    rw [Real.rpow_one] at hh
    exact_mod_cast hh
  refine ⟨hq.huge,hq.log,hq.slow.log.le,hg,
    (Nat.le_mul_of_pos_left x.N hM).trans hp.upper,fun _ h h' => hq.tau h h'⟩

end Block

end WangS7
end

end

section

/-!
Counting signed rows and the fibers of the physical three-coordinate map.
Uses Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Block
open WangS3.Geo

def signed (x : Block) (s : ℤ) := x.left.filter fun v => v.σ = s

def coord (x : Block) (v : Outer) := (x.index v,v.c,v.s)
def space (x : Block) :=
  Icc 1 x.maxF ×ˢ
    ((r3Congruent x.retained (slot x.bigC x.retained) (Ioc x.bigN (8*x.bigN))).filter
      fun v => v.1.Coprime v.2)

variable {x : Block} {v : Outer} {σ : ℤ} {T : ℝ}

theorem Positive.signed_card (hp : x.Positive) (s : ℤ) :
    (x.signed s).card ≤ x.maxF * (16*x.N*x.normQ) := by
  have hf (v : Outer) (hv : v ∈ x.signed s) : x.index v ∈ Icc 1 x.maxF :=
    hp.f_range (mem_filter.mp hv).1
  calc
    _ = ∑ _v ∈ x.signed s, (1:ℕ) := by simp
    _ ≤ ∑ _i ∈ Icc 1 x.maxF, 16*x.N*x.normQ := by
      rw [← sum_fiberwise_of_maps_to hf]
      refine sum_le_sum fun i _ => ?_
      simpa only [signed,filter_filter,group,sum_const,smul_eq_mul,mul_one] using group_card x s i
    _ = _ := by simp [Nat.card_Icc]

theorem Positive.coord_mem (hp : x.Positive) (hv : v ∈ x.left) : x.coord v ∈ x.space := by
  obtain ⟨hcop,he⟩ := allowed x _ hv
  obtain ⟨hb,hc⟩ := outer_bounds hv
  refine mem_product.mpr ⟨hp.f_range hv,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr hc,hcop.symm⟩,
    mem_Ioc.mpr ⟨?_,hb.2⟩⟩,he⟩,(outer_coprime hv).symm⟩⟩
  obtain ⟨⟨_,_,hb',hu,_⟩,_⟩ := left_iff.mp hv
  exact lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (mem_Ioc.mp hb').1 (Nat.mul_pos hp.X hp.Y))
    (Nat.mul_le_mul_left _ (us_box hu).1)

theorem coord_count (hs : x.Small T) (σ : ℤ) (p : ℕ × ℕ × ℕ) :
    (((x.signed σ).filter fun v => x.coord v = p).card:ℝ) ≤ T^2 := by
  let S := (x.signed σ).filter fun v => x.coord v = p
  by_cases hn : S.Nonempty
  swap
  · rw [show (x.signed σ).filter (fun v => x.coord v = p) = ∅ from
      not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨v,hv⟩ := hn
  obtain ⟨hvs,he⟩ := mem_filter.mp hv
  have hsub : S ⊆ (x.group σ p.1).filter fun w => w.pt = (p.2.2,p.2.1) := by
    intro w hw
    obtain ⟨hs',he'⟩ := mem_filter.mp hw
    obtain ⟨hl,hσ⟩ := mem_filter.mp hs'
    rw [← he']
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hσ,rfl⟩,rfl⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans (fiber_size x σ p.1 (p.2.2,p.2.1)))).trans ?_
  rw [Nat.cast_mul,← he]
  exact hs.front v (mem_filter.mp hvs).1

theorem Positive.lift_energy (hp : x.Positive) (hs : x.Small T) (σ : ℤ)
    (F : ℕ × ℕ × ℕ → ℝ) (hF : ∀ v, 0 ≤ F v) :
    ∑ v ∈ x.signed σ, F (x.coord v) ≤ T^2 * ∑ p ∈ x.space, F p := by
  have hm (v : Outer) (hv : v ∈ x.signed σ) : x.coord v ∈ x.space :=
    hp.coord_mem (mem_filter.mp hv).1
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun p _ => ?_
  calc
    _ = ∑ _v ∈ (x.signed σ).filter (fun v => x.coord v = p), F p := by
      refine sum_congr rfl fun v hv => ?_
      rw [(mem_filter.mp hv).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (coord_count hs σ p) (hF p)

end Block

end WangS7
end

end

section

/-!
Separation of the two dyadic bands with the primitive conditions intact.
Uses Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Block

variable {x : Block} {B : ℝ}

theorem separate (F : Point → ℂ) (hR : 1 ≤ x.R) (hH : 1 < (x.H:ℝ))
    (hl : 1 ≤ Real.log x.H) (hr : 2*x.R ≤ x.H) (hB : 0 ≤ B)
    (h : ∀ (a : Outer → ℂ) (b : ℕ × ℕ → ℂ),
      (∀ v ∈ x.left, ‖a v‖ ≤ 1) → (∀ p ∈ x.right, ‖b p‖ ≤ 1) →
      ‖∑ z ∈ x.dom, F z * a z.1 * b z.2‖ ≤ B) :
    ‖∑ z ∈ x.cut, F z‖ ≤ (120 * Real.log x.H)^2 * B := by
  have hu (z : Point) (hz : z ∈ x.dom) :
      0 < z.1.u ∧ z.1.u ≤ 2*x.R ∧ 0 < z.2.1 ∧ z.2.1 ≤ 2*x.R := by
    obtain ⟨⟨hv,hp⟩,_⟩ := dom_iff.mp hz
    have hv' := slice_info (left_iff.mp hv).1.2.2.2.1
    have hp' := slice_info (right_iff.mp hp).1.1
    exact ⟨hv'.2.1.pos,hv'.1.le,hp'.2.1.pos,hp'.1.le⟩
  let S := x.dom.filter fun z => x.R ≤ z.1.w*z.2.2 ∧ z.1.w*z.2.2 < 2*x.R
  have he : x.cut = S.filter fun z => x.R ≤ z.1.u*z.2.1 ∧ z.1.u*z.2.1 < 2*x.R := by
    unfold S cut
    rw [filter_filter]
    exact filter_congr (fun _ _ => and_comm)
  have hU : ((2*x.R:ℕ):ℝ) ≤ x.H := by exact_mod_cast hr
  rw [he,sum_filter,sq,mul_assoc]
  have hcut := WangS1.remove_band S (fun z => z.1.u) (fun z => z.2.1) F hR le_rfl hH hl hU
    (fun z hz => hu z (mem_filter.mp hz).1) (show 0 ≤ 120 * Real.log x.H * B by positivity)
  simp only [mul_ite,mul_one,mul_zero] at hcut
  apply hcut
  intro g a hg ha
  have hw (z : Point) (hz : z ∈ x.dom) :
      0 < z.1.w ∧ z.1.w ≤ 2*x.R ∧ 0 < z.2.2 ∧ z.2.2 ≤ 2*x.R := by
    obtain ⟨⟨hv,hp⟩,_⟩ := dom_iff.mp hz
    have hv' := slice_info (left_iff.mp hv).1.2.2.2.2
    have hp' := slice_info (right_iff.mp hp).1.2
    exact ⟨hv'.2.1.pos,hv'.1.le,hp'.2.1.pos,hp'.1.le⟩
  unfold S
  rw [sum_filter]
  have hx := WangS1.remove_band x.dom (fun z => z.1.w) (fun z => z.2.2)
    (fun z => F z * g z.1.u * a z.2.1) hR le_rfl hH hl hU hw hB
  simp only [mul_ite,mul_one,mul_zero] at hx
  refine hx fun k b hk hb => ?_
  let L (v : Outer) := g v.u * k v.w
  let D (p : ℕ × ℕ) := a p.1 * b p.2
  have hL (v : Outer) (_ : v ∈ x.left) : ‖L v‖ ≤ 1 := by
    unfold L
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans (hk _)
  have hD (p : ℕ × ℕ) (_ : p ∈ x.right) : ‖D p‖ ≤ 1 := by
    unfold D
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (hb _)
  refine le_trans (le_of_eq ?_) (h L D hL hD)
  exact congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl fun z _ => by unfold L D; ring)

def matched (x : Block) (v : Outer) :=
  x.right.filter fun p => v.c.Coprime p.1 ∧ v.s.Coprime p.2

theorem sum_dom (x : Block) (F : Point → ℂ) :
    ∑ z ∈ x.dom, F z = ∑ v ∈ x.left, ∑ p ∈ x.matched v, F (v,p) := by
  rw [dom,sum_filter,sum_product]
  refine sum_congr rfl fun v _ => ?_
  rw [matched,sum_filter]
  rfl

end Block

end WangS7
end

end

section

/-!
Uniform removal of the nonzero Poisson tail, prior to separating the bands.
Uses Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Block

variable {x : Block} {j P k i : ℕ} {shape : Shape}

theorem Ready.q_le (hr : Ready shape j P k x) [R6Large x.H] : x.Q ≤ x.H := by
  obtain ⟨_,hp⟩ := hr.physical
  have hu : r4X x.H x.N ≤ 14/25 :=
    (hbSplit_admissible (by linarith only [hp.exponent.1]) hp.exponent.2).2.1
  have h := hr.scale.qmax.trans (r6_mono (hu.trans (by norm_num : (14:ℝ)/25 ≤ 1)))
  rw [Real.rpow_one] at h
  exact_mod_cast h

theorem cut_card (hr : Ready shape j P k x) [R6Large x.H]
    (hc : x.Caps j ((x.H:ℝ)^r6ι)) : x.cut.card ≤ x.H^7 := by
  have hq : x.js.card ≤ x.H := by
    refine (card_le_card (show x.js ⊆ Ico x.Q (2*x.Q) from
      fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)).trans ?_
    rw [Nat.card_Ico]
    have := hr.q_le
    omega
  have hc' (u : ℕ → ℝ) : (slice x.L x.R u).card ≤ x.H := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    have := hc.range
    omega
  have hn : (Ioc x.N (2*x.N)).card ≤ x.H := by
    rw [Nat.card_Ioc]
    have := hc.length
    omega
  have h₁ : x.left.card ≤ x.H*(x.H*(x.H*(x.H*x.H))) := by
    unfold left
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    simp only [card_product]
    exact Nat.mul_le_mul hq (Nat.mul_le_mul hn (Nat.mul_le_mul hn
      (Nat.mul_le_mul (hc' _) (hc' _))))
  have h₂ : x.right.card ≤ x.H*x.H := by
    unfold right
    refine (card_filter_le _ _).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul (hc' _) (hc' _)
  unfold cut dom
  refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
  rw [card_product]
  exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)

theorem residual (hr : Ready shape j P k x) (hq : Quiet j P 1 k x.H)
    (ht : R6Rapid x.H i (r6BoxU x.H) (1/(x.H:ℝ)^9)) :
    ‖(∑ z ∈ x.cut, x.item z) - ∑ z ∈ x.cut, x.approx z‖ ≤ 1/(x.H:ℝ)^2 := by
  let : R6Large x.H := hq.large
  have hH : 0 < (x.H:ℝ) := r6_pos
  have hδ : 0 < r6BoxU x.H := by unfold r6BoxU; positivity
  have hc := hq.caps hr
  have hs := hc.small hr
  have hR : x.R ≤ x.H := by have := hc.range; omega
  have hcst : (32:ℝ) ≤ x.H := by
    have h := hq.huge.trans (r6_mono (by unfold r6ι; norm_num : r6ι ≤ 1))
    rw [Real.rpow_one] at h
    linarith
  have hlen : r5LengthCap x.M x.Q 1 x.R ≤ (x.H:ℝ)^8 := by
    unfold r5LengthCap
    rw [Nat.cast_one,mul_one]
    have h₁ : (1:ℝ) ≤ x.M := by exact_mod_cast hr.pos.M
    refine (div_le_self (by positivity) h₁).trans ?_
    have h₂ : (x.Q:ℝ) ≤ x.H := by exact_mod_cast hr.q_le
    have h₃ : (x.R:ℝ) ≤ x.H := by exact_mod_cast hR
    calc
      _ ≤ (x.H:ℝ)*x.H*x.H*x.H := by gcongr
      _ = (x.H:ℝ)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hq.large.large.le (by decide)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => 1/(x.H:ℝ)^9) ?_).trans ?_)
  · rintro ⟨v,p⟩ hz
    obtain ⟨⟨hv,hp⟩,_⟩ := dom_iff.mp (mem_filter.mp hz).1
    have hW : |x.ca v| * |x.cb p| ≤ (x.H:ℝ)^12 := by
      refine (mul_le_mul (hs.a _ hv) (hs.b _ hp) (abs_nonneg _) (by positivity)).trans ?_
      rw [← pow_add,← Real.rpow_mul_natCast (by positivity),← Real.rpow_natCast (x.H:ℝ) 12]
      exact r6_mono (by unfold r6ι; norm_num)
    have ht' := ht _ 1 (x.length v p) (by positivity) hW zero_le_one
      (one_le_pow₀ hq.large.large.le) (by unfold length r5Length; positivity)
      ((length_cap hz).trans hlen)
    rw [item_eq (mem_filter.mp hz).1,approx,← mul_sub,norm_mul,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hr.pos.truncate hz i hδ) (by positivity)).trans ht'
  · rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (x.H:ℝ)^7 * (1/(x.H:ℝ)^9) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cut_card hr hc) (by positivity)
      _ = _ := by field_simp

end Block

end WangS7
end

end

section

/-!
Place all Fourier modes in one integral over the common outer interval.
Adapted from the proof of r5_nonzero_integral.
Uses Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Block
open MeasureTheory
open scoped SchwartzMap

def normR (x : Block) := x.Z*(x.Y*x.Z)
def reach (x : Block) := (x.L:ℝ)/((x.M:ℝ)*x.N)
def win (x : Block) := r5Window x.normQ x.reach
def amp (x : Block) (v : Outer) (y : ℝ) :=
  hybridAmp x.L v.u r5DispersionSchwartzTest x.M y (x.po v)
def xi (x : Block) (b : ℕ × ℕ → ℂ) (y : ℝ) :=
  r5Xi 1 x.M x.normR b y
def wave (x : Block) (ξ : ℤ → ℕ × ℕ → ℂ) (v : Outer) :=
  r3Inner x.order ((x.L:ℤ)*x.retained*v.σ) x.right ξ (x.index v,v.c,v.s)

def oscillation (x : Block) (a : Outer → ℂ) (b : ℕ × ℕ → ℂ) (y : ℝ) :=
  ∑ v ∈ x.left, (a v * x.amp v y) * x.wave (x.xi b y) v

def sumMode (x : Block) (a : Outer → ℂ) (b : ℕ × ℕ → ℂ) :=
  ∑ v ∈ x.left, ∑ p ∈ x.matched v, a v * b p *
    ∑ j ∈ r3SignedFrequencies x.order, x.harmonic v p j

variable {x : Block} {v : Outer} {p : ℕ × ℕ}

theorem Positive.normR_pos (hp : x.Positive) : 0 < x.normR :=
  Nat.mul_pos hp.Z (Nat.mul_pos hp.Y hp.Z)

theorem Positive.reach_le (hp : x.Positive) (hv : v ∈ x.left) :
    |(x.L:ℝ)/((x.M:ℝ)*(x.po v).n)| ≤ x.reach := by
  have hn := (mem_Ioc.mp (left_iff.mp hv).1.2.1).1
  have := hp.M
  have := hp.N
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.le) (by positivity))

def rotor (x : Block) (v : Outer) (p : ℕ × ℕ) (j : ℤ) :=
  dispersionInversePhase (v.c*p.2) ((x.L:ℤ)*x.retained*v.σ*x.index v*j) (v.s*p.1)

theorem Positive.mode_eq (hp : x.Positive) (hv : v ∈ x.left) (hr : p ∈ x.right)
    (b : ℕ × ℕ → ℂ) (j : ℤ) :
    b p * x.harmonic v p j = (((x.M:ℝ)/x.normR:ℝ):ℂ) *
      ∫ y in x.win, x.amp v y * (x.xi b y j p * x.rotor v p j) := by
  obtain ⟨_,hn,_,hu,_⟩ := outer_pos hv
  have ht : (x.normQ:ℝ)/2 ≤ ((x.po v).q:ℝ)*(x.po v).w*v.u := by
    have h : (x.normQ:ℝ) ≤ (v.q:ℝ)*v.u*v.w := by exact_mod_cast (triple_bounds hv).1
    simp only [po]
    rw [mul_right_comm]
    linarith [Nat.cast_nonneg (α:=ℝ) x.normQ]
  have hm := transfer_integral v.u hu (d:=1) (by decide) x.L x.e v.σ
    r5DispersionSchwartzTest r5_test_closed (M:=x.M) (R:=x.normR) (Q:=x.normQ)
    (by exact_mod_cast hp.M) (by exact_mod_cast hp.normR_pos) (by exact_mod_cast hp.normQ_pos)
    (x.po v) hn ht (hp.reach_le hv) p (inner_pos hr) b j
  have hh : (x.L:ℤ)*x.e*v.σ*v.f x.e*j = (x.L:ℤ)*x.retained*v.σ*x.index v*j := by
    have H : (x.retained:ℤ)*x.index v = (x.e:ℤ)*v.f x.e := by exact_mod_cast ret_index x v
    linear_combination - (x.L:ℤ)*v.σ*j * H
  simp only [po,R3Outer.v,hh,← mul_assoc v.b,Nat.cast_one,one_mul] at hm
  exact hm

theorem Positive.integral (hp : x.Positive) (a : Outer → ℂ) (b : ℕ × ℕ → ℂ) :
    x.sumMode a b = (((x.M:ℝ)/x.normR:ℝ):ℂ) * ∫ y in x.win, x.oscillation a b y := by
  let f (v : Outer) (p : ℕ × ℕ) (j : ℤ) (y : ℝ) :=
    (a v * x.amp v y) * (x.xi b y j p * x.rotor v p j)
  have hint (v : Outer) (p : ℕ × ℕ) (j : ℤ) : IntegrableOn (f v p j) x.win := by
    apply Continuous.integrableOn_Icc
    have hG := r5DispersionSchwartzTest.continuous
    unfold f amp hybridAmp xi r5Xi crossCuspExp
    fun_prop
  let J := r3SignedFrequencies x.order
  have hint' (v : Outer) (p : ℕ × ℕ) : IntegrableOn (fun y => ∑ j ∈ J, f v p j y) x.win :=
    integrable_finsetSum _ fun j _ => hint v p j
  have hint'' (v : Outer) : IntegrableOn (fun y => ∑ p ∈ x.matched v, ∑ j ∈ J, f v p j y)
      x.win := integrable_finsetSum _ fun p _ => hint' v p
  have hh (v : Outer) (y : ℝ) : (a v * x.amp v y) * x.wave (x.xi b y) v =
      ∑ p ∈ x.matched v, ∑ j ∈ J, f v p j y := by
    simp only [wave,r3Inner,mul_sum]
    rfl
  unfold oscillation
  simp_rw [hh]
  rw [sumMode,integral_finsetSum _ (fun v _ => hint'' v),mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [integral_finsetSum _ (fun p _ => hint' v p),mul_sum]
  refine sum_congr rfl fun p hr => ?_
  rw [integral_finsetSum _ (fun j _ => hint v p j),mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc,hp.mode_eq hv (mem_filter.mp hr).1 b j]
  simp only [f,mul_assoc,integral_const_mul]
  ring

end Block

end WangS7
end

end

section

/-!
The Cauchy inequality is applied jointly in the shift and the two physical variables.
Uses Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Block
open WangS3.Geo

def SquareBound (x : Block) (Ω : ℝ) : Prop :=
  ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ j, ∀ p ∈ x.right, ‖ξ j p‖ ≤ 1) →
    physical x.L x.bigN x.bigC x.retained x.maxF x.order x.right ξ ≤ Ω

variable {x : Block} {σ : ℤ} {Ω T : ℝ} {ξ : ℤ → ℕ × ℕ → ℂ}

theorem Positive.signed_sq (hp : x.Positive) (hs : x.Small T) (hΩ : x.SquareBound Ω)
    (hσ : σ=1 ∨ σ= -1) (hξ : ∀ j, ∀ p ∈ x.right, ‖ξ j p‖ ≤ 1) :
    ∑ v ∈ x.signed σ, ‖x.wave ξ v‖^2 ≤ T^2*Ω := by
  let ξ' (j : ℤ) := ξ (σ*j)
  let F (p : ℕ × ℕ × ℕ) := ‖r3Inner x.order ((x.L:ℤ)*x.retained) x.right ξ' p‖^2
  calc
    _ = ∑ v ∈ x.signed σ, F (x.coord v) := by
      refine sum_congr rfl fun v hv => ?_
      rw [wave,(mem_filter.mp hv).2,r3_inner_sign _ _ _ _ _ hσ]
      rfl
    _ ≤ T^2 * ∑ p ∈ x.space, F p := hp.lift_energy hs σ F fun _ => sq_nonneg _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine le_trans (le_of_eq ?_) (hΩ ξ' (fun j => hξ _))
      rw [physical,← r3_inner_square]
      simp only [space,F,one_mul]

theorem Positive.signed_norm (hp : x.Positive) (hs : x.Small T) (hΩ : x.SquareBound Ω)
    (hσ : σ=1 ∨ σ= -1) (hξ : ∀ j, ∀ p ∈ x.right, ‖ξ j p‖ ≤ 1)
    {a : Outer → ℂ} {B : ℝ} (ha : ∀ v ∈ x.left, ‖a v‖ ≤ B) (hB : 0 ≤ B) (ho : 0 ≤ Ω) :
    ‖∑ v ∈ x.signed σ, a v * x.wave ξ v‖ ≤
      4 * B * T * Real.sqrt ((x.N:ℝ)*x.normQ*x.maxF*Ω) := by
  have hT : 0 ≤ T := le_trans (by norm_num) hs.huge
  have hc : (∑ v ∈ x.signed σ, ‖a v‖^2) ≤ (x.maxF:ℝ)*(16*x.N*x.normQ)*B^2 := by
    calc
      _ ≤ ∑ _v ∈ x.signed σ, B^2 :=
        sum_le_sum fun _ hv => pow_le_pow_left₀ (norm_nonneg _) (ha _ (mem_filter.mp hv).1) _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.signed_card σ) (sq_nonneg _)
  have hw := hp.signed_sq hs hΩ hσ hξ
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    ((mul_le_mul hc hw (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem Positive.wave_norm (hp : x.Positive) (hs : x.Small T) (hΩ : x.SquareBound Ω)
    (hξ : ∀ j, ∀ p ∈ x.right, ‖ξ j p‖ ≤ 1)
    {a : Outer → ℂ} {B : ℝ} (ha : ∀ v ∈ x.left, ‖a v‖ ≤ B) (hB : 0 ≤ B) (ho : 0 ≤ Ω) :
    ‖∑ v ∈ x.left, a v * x.wave ξ v‖ ≤
      8 * B * T * Real.sqrt ((x.N:ℝ)*x.normQ*x.maxF*Ω) := by
  have hg (v : Outer) (_ : v ∈ x.left) : v.σ ∈ ({1,-1} : Finset ℤ) := by
    simpa using v.σ_sign
  rw [← sum_fiberwise_of_maps_to hg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ ({1,-1} : Finset ℤ),
        4 * B * T * Real.sqrt ((x.N:ℝ)*x.normQ*x.maxF*Ω) := by
      refine sum_le_sum fun i hi => ?_
      exact hp.signed_norm hs hΩ (by simpa using hi) hξ ha hB ho
    _ = _ := by simp; ring

end Block

end WangS7
end

end

section

/-!
Cancellation of the transferred lengths against the Cauchy factor and the integral scale.
Uses Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Block

def saving (x : Block) := (x.H:ℝ)^(21/4*r6η)
def allowance (x : Block) := (x.bigN:ℝ)*x.bigC*(x.Z:ℝ)^2*((x.Y*x.Z:ℕ):ℝ)^2*
  x.retained / (x.H:ℝ)^(21/2*r6η)
def main (x : Block) := (x.M:ℝ)*x.N^2/x.Q

variable {x : Block} {j P k : ℕ} {shape : Shape}

theorem allowance_nn (x : Block) : 0 ≤ x.allowance := by unfold allowance; positivity

theorem Positive.sqrt_bound (_hp : x.Positive) [R6Large x.H] :
    Real.sqrt ((x.N:ℝ)*x.normQ*x.maxF*x.allowance) ≤
      ((x.N:ℝ)^2 * ((x.X:ℝ)*x.Y)*x.X*x.normR)/x.saving := by
  have hH : 0 < (x.H:ℝ) := r6_pos
  have hd : x.saving^2 = (x.H:ℝ)^(21/2*r6η) := by
    unfold saving
    rw [← Real.rpow_mul_natCast hH.le]
    congr 1
    push_cast
    ring
  have hm : (x.maxF:ℝ)*(x.Q*x.retained:ℝ) ≤ x.N := by
    exact_mod_cast Nat.div_mul_le_self x.N (x.Q*x.retained)
  have hs : 0 < x.saving := by unfold saving; positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,hd,allowance,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ = ((x.N:ℝ)*((x.X:ℝ)*x.Y)^2*x.X^2*(x.N:ℝ)^2*x.normR^2) *
        ((x.maxF:ℝ)*(x.Q*x.retained:ℝ)) := by
      unfold normQ normR bigN bigC
      push_cast
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)

theorem Positive.cancel (hp : x.Positive) (B : ℝ) :
    (x.M:ℝ)/x.normR * (2*((5+2*x.reach)/x.normQ) *
      (B * (((x.N:ℝ)^2 * ((x.X:ℝ)*x.Y)*x.X*x.normR)/x.saving))) =
    x.main * (2*(5+2*x.reach)*B) / x.saving := by
  have := hp.normR_pos
  have := hp.Q
  have := hp.X
  have := hp.Y
  unfold normQ main
  push_cast
  field_simp

theorem reach_le (hq : Quiet j P 1 k x.H) (hr : Ready shape j P k x) :
    x.reach ≤ (x.H:ℝ)^r6ι := by
  obtain ⟨_,hp⟩ := hr.physical
  have := hr.pos.M
  have := hr.pos.N
  refine le_trans (b:=4*(Real.log x.H)^P) ?_ ?_
  · unfold reach
    rw [div_le_iff₀ (by positivity)]
    exact (Nat.cast_le.mpr hr.hi).trans (hp.lower.trans_eq (by ring))
  · linarith only [hq.boost,one_le_pow₀ hq.log (n:=P)]

theorem main_nn (x : Block) : 0 ≤ x.main := by unfold main; positivity

theorem to_fee (hq : Quiet j P 1 k x.H) (hr : Ready shape j P k x) :
    x.main * ((x.H:ℝ)^r6ι)^32 / x.saving + 1/(x.H:ℝ)^2 ≤ fee x.H x.M x.N x.Q := by
  let : R6Large x.H := hq.large
  have hH : 0 < (x.H:ℝ) := r6_pos
  have hQ : 0 < (x.Q:ℝ) := by exact_mod_cast hr.pos.Q
  have hs : 0 < x.saving := by unfold saving; positivity
  have hs' : x.saving ≤ x.H := by
    have hh := r6_mono (H:=x.H) (by unfold r6η; norm_num : 21/4*r6η ≤ 1)
    rwa [Real.rpow_one] at hh
  have hn : (1:ℝ) ≤ x.N := by exact_mod_cast hr.pos.N
  have hm : (1:ℝ) ≤ x.M := by exact_mod_cast hr.pos.M
  have ht : (1:ℝ) ≤ (x.H:ℝ)^r6ι := le_trans (by norm_num) hq.huge
  have hh : 1/(x.H:ℝ) ≤ x.main :=
    div_le_div₀ (by positivity) (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hn))
      hQ (by exact_mod_cast hr.q_le)
  have hlow : 1/(x.H:ℝ)^2 ≤ x.main*((x.H:ℝ)^r6ι)^32/x.saving := by
    rw [sq,← div_div]
    exact div_le_div₀ (mul_nonneg x.main_nn (by positivity))
      (hh.trans (le_mul_of_one_le_right x.main_nn (one_le_pow₀ ht))) hs hs'
  refine (add_le_add le_rfl hlow).trans ?_
  rw [← two_mul,← mul_div_assoc,mul_left_comm]
  have hpow : 2*((x.H:ℝ)^r6ι)^32 ≤ ((x.H:ℝ)^r6ι)^37 := by
    rw [show (37:ℕ)=5+32 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right ((le_trans (by norm_num) hq.huge).trans
      (le_self_pow₀ ht (by decide))) (by positivity)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hpow hs.le).trans ?_) x.main_nn
  unfold saving
  rw [← Real.rpow_mul_natCast hH.le,← Real.rpow_sub hH]
  exact r6_mono (by unfold r6ι r6η; norm_num)

end Block

end WangS7
end

end

section

/-!
Pay for the integral, the separated bands, and the discarded tail.
Uses Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Block
open MeasureTheory

variable {x : Block} {T : ℝ}

theorem Positive.mode_bound (hp : x.Positive) [R6Large x.H] (hs : x.Small T) (hy : x.reach ≤ T)
    (hΩ : x.SquareBound x.allowance)
    (a : Outer → ℂ) (b : ℕ × ℕ → ℂ)
    (ha : ∀ v ∈ x.left, ‖a v‖ ≤ T^24) (hb : ∀ p ∈ x.right, ‖b p‖ ≤ 1) :
    ‖x.sumMode a b‖ ≤ x.main * T^28 / x.saving := by
  have ht : 120 ≤ T := hs.huge
  have hT : 0 < T := by linarith only [ht]
  have hy0 : 0 ≤ x.reach := by unfold reach; positivity
  have hH : 0 < (x.H:ℝ) := r6_pos
  have hs0 : 0 < x.saving := by unfold saving; positivity
  let L := (5+2*x.reach)/x.normQ
  let C := 8*T^24*T
  let D := ((x.N:ℝ)^2*((x.X:ℝ)*x.Y)*x.X*x.normR)/x.saving
  have hpt (y : ℝ) (_ : y ∈ Set.Icc (-L) L) : ‖x.oscillation a b y‖ ≤ C*D := by
    have hA (v : Outer) (hv : v ∈ x.left) : ‖a v*x.amp v y‖ ≤ T^24 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (r5_test_norm _)).trans (ha _ hv)
    have hξ (j : ℤ) (p : ℕ × ℕ) (hr : p ∈ x.right) : ‖x.xi b y j p‖ ≤ 1 := by
      obtain ⟨hr',ht⟩ := (right_iff.mp hr).1
      exact r5_xi_norm 1 _ (by exact_mod_cast hp.normR_pos) y j p
        (by exact_mod_cast Nat.mul_le_mul (rs_box hr').1 (ts_box ht).1) (hb _ hr)
    exact (hp.wave_norm hs hΩ hξ hA (by positivity) x.allowance_nn).trans
      (mul_le_mul_of_nonneg_left hp.sqrt_bound (by positivity))
  have hi := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ:=volume)) hpt
  have hL : 0 ≤ L := by unfold L; positivity
  rw [Real.volume_real_Icc_of_le (neg_le_self hL)] at hi
  rw [hp.integral,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hi' : ‖∫ y in x.win, x.oscillation a b y‖ ≤ 2*L * (C*D) :=
    hi.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hi' (by positivity)).trans ?_
  unfold L D
  rw [hp.cancel]
  apply div_le_div_of_nonneg_right _ hs0.le
  apply mul_le_mul_of_nonneg_left _ x.main_nn
  have h₁ : 2*(5+2*x.reach) ≤ T^2 := by nlinarith
  have h₂ : C ≤ T^26 := by
    unfold C
    calc
      _ ≤ T * T^24 * T := by gcongr; linarith only [ht]
      _ = _ := by ring
  exact (mul_le_mul h₁ h₂ (by unfold C; positivity) (by positivity)).trans_eq (by ring)

theorem Positive.band_bound (hp : x.Positive) [R6Large x.H] (hs : x.Small T) (hy : x.reach ≤ T)
    (hΩ : x.SquareBound x.allowance) (hR : 1 ≤ x.R) :
    ‖∑ z ∈ x.cut, x.approx z‖ ≤ x.main * T^32 / x.saving := by
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) hs.huge
  have hH : 0 < (x.H:ℝ) := r6_pos
  have hs0 : 0 < x.saving := by unfold saving; positivity
  have hm := x.main_nn
  have hB : 0 ≤ x.main * T^28 / x.saving := by positivity
  refine (separate x.approx hR (R6Large.large (H:=x.H)) hs.log hs.range hB ?_).trans ?_
  · intro a b ha hb
    let A (v : Outer) := (x.ca v:ℂ)*a v*(↑(T^4:ℝ):ℂ)
    let B (p : ℕ × ℕ) := (x.cb p:ℂ)*b p/(↑(T^4:ℝ):ℂ)
    have hA (v : Outer) (hv : v ∈ x.left) : ‖A v‖ ≤ T^24 := by
      simp only [A,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hT.le 4)]
      refine (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (abs_nonneg _) (ha v hv)).trans (hs.a _ hv)) (by positivity)).trans_eq ?_
      ring
    have hB' (p : ℕ × ℕ) (hp' : p ∈ x.right) : ‖B p‖ ≤ 1 := by
      simp only [B,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hT.le 4)]
      exact div_le_one_of_le₀
        ((mul_le_of_le_one_right (abs_nonneg _) (hb p hp')).trans (hs.b _ hp')) (by positivity)
    rw [sum_dom x]
    refine le_trans (le_of_eq ?_) (hp.mode_bound hs hy hΩ A B hA hB')
    refine congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl fun v _ => sum_congr rfl fun p _ => ?_)
    have hz : (↑(T^4:ℝ):ℂ) ≠ 0 := by exact_mod_cast (pow_pos hT 4).ne'
    unfold A B approx
    dsimp only
    field_simp
  · have hlog : (120 * Real.log x.H)^2 ≤ (T*T)^2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
        (mul_le_mul hs.huge hs.short (Real.log_natCast_nonneg _) hT.le) 2
    exact (mul_le_mul_of_nonneg_right hlog hB).trans_eq (by ring)

theorem conclusion {j P k i : ℕ} {shape : Shape} (hq : Quiet j P 1 k x.H)
    (hr : Ready shape j P k x)
    (ht : R6Rapid x.H i (r6BoxU x.H) (1/(x.H:ℝ)^9)) (hΩ : x.SquareBound x.allowance) :
    ‖∑ z ∈ x.cut, x.item z‖ ≤ fee x.H x.M x.N x.Q := by
  let : R6Large x.H := hq.large
  have hb := hr.pos.band_bound ((hq.caps hr).small hr) (reach_le hq hr) hΩ hr.scale.rpos
  have h := norm_sub_norm_le (∑ z ∈ x.cut, x.item z) (∑ z ∈ x.cut, x.approx z)
  exact (by linarith only [h,hb,residual hr hq ht,to_fee hq hr])

end Block

end WangS7
end

end
