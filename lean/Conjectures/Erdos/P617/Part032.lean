import Mathlib
import Conjectures.Erdos.P617.Part031
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay.Spire
open Strong Sample Infer Boost Coast Soft Track Arcs
open Fold (ask)
variable {γ ν z c k e T E P J F H Q u h f q m d : ℝ}
namespace Board
variable (s : Board δ H m T z Q b)
include s
lemma prices (a : ℝ) :
    ask δ z T ≤ fare b δ z T Q a ∧ fare b δ z T Q a ≤ ceiling b δ z T Q ∧
    (a ≤ 1.29 ∨ b = 2 ∨ z ≤ 0.035 → fare b δ z T Q a = ask δ z T) ∧
    (1.38 ≤ a → b ≠ 2 → 0.035 < z → fare b δ z T Q a = Haven.fee δ T Q) := by
  have h : ask δ z T ≤ ceiling b δ z T Q := by
    unfold ceiling
    split
    · exact le_rfl
    next w =>
      push Not at w
      exact s.above w.1 w.2.le
  have n : 0 ≤ dial a := le_max_left ..
  have u : dial a ≤ 1 := max_le zero_le_one (min_le_left ..)
  unfold fare
  refine ⟨le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr h)),?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr h)]
  · rintro (a₁|a₂)
    · have k : dial a = 0 :=
        max_eq_left ((min_le_right ..).trans (by linarith))
      rw [k,zero_mul,add_zero]
    rw [ceiling,ite_eq_left a₂,sub_self,mul_zero,add_zero]
  intro a₁ a₂ a₃
  rw [ceiling,ite_eq_right (by simp [a₂,not_le.mpr a₃]),dial,min_eq_left (by linarith : 1 ≤ 12*(a-1.29)),
    max_eq_right zero_le_one]
  ring

lemma bog (ne : b ≠ 2) (lz : 0.035 ≤ z) :
    T ≤ 0.59 ∧ H+m*z ≤ Bog.height T ∧ H ≤ Bog.short z T := by
  have a := s.triple ne
  have cap := s.cap
  unfold Pond.height at cap
  have c := Haven.slope_bound a s.nt s.ut (by norm_num : (0:ℝ) ≤ 29.99)
    (by linarith only [s.ud]) s.pal
  have w : 29.99*z+1-2.22*T ≤ m := by
    apply le_of_mul_le_mul_left _ (by linarith only [a] : 0 < m)
    linarith only [s.mz,c]
  unfold Bog.short Bog.height
  exact ⟨by linarith only [s.mz,mul_le_mul_of_nonneg_right a s.pz.le,cap,lz],
    by linarith only [cap,s.eq],by linarith only [s.eq,cap,mul_le_mul_of_nonneg_left w s.pz.le]⟩

end Board

def Route (δ z T Q H : ℝ) :=
  ∀ a, 1.38 ≤ a → a ≤ 4.001 → 0.035 < z →
    ∃ H₀, H ≤ H₀ ∧ ∃ s b m M Y w v, Table δ z (z*a) (Haven.reach δ z) T
      (Haven.fee δ T Q) (Haven.rate δ z T) Q H₀ (Haven.loss δ z Q) s b m M Y w v

lemma ask_for (s : Board δ H m T z Q b) (h : b ≠ 2 → Route δ z T Q H)
    (cp : Cap G X b)
    (r : Plan G X Y w l t g δ z γ ν 0 c k (step b δ z) T E P J H D)
    (var : variance Y w t ≤ δ) (eq : γ = fare b δ z T Q (k/z)) (fn : ν = factor b δ z T) :
    (k ≤ 1.35*z ∧ z ≤ D.total+ask δ z T*D.defect Y w l +
      ν*D.margin Y w (surplus G X w z)+Grove.loss δ z T (ask δ z T)) ∨
    z ≤ D.total+ceiling b δ z T Q*D.defect Y w l +
      ν*D.margin Y w (surplus G X w z)+levy b δ z Q := by
  obtain ⟨eg,_,at0,at1⟩ := s.prices (k/z)
  rw [← eq] at eg at0 at1
  have pk := r.powerful (s.strong.trans
    (mul_le_mul_of_nonneg_left eg (sub_nonneg.mpr s.sd.le))) s.sd
  have nk := mul_nonneg r.nν r.nJ
  have ek := div_mul_cancel₀ k s.pz.ne'
  have deal : 1-δ+variance Y w t ≤ 1 := by linarith only [var]
  have bud : ask δ z T*E+0.24999*k < z := by
    linarith only [r.budget,r.nP,nk,mul_le_mul_of_nonneg_right eg r.nE]
  have ud : δ ≤ 0.03334 := by linarith only [s.ud]
  rcases le_total (k/z) 1.29 with lo|hi
  · rw [at0 (.inl lo)] at r
    have f : Grove.Frame δ z (ask δ z T) c k (k/z) T E (P+ν*J) (variance Y w t) :=
      ⟨s.ld,ud,s.pz,by linarith only [s.bound],r.edge,pk,ek,s.nt,s.ut,rfl,
        r.nE,r.et,add_nonneg r.nP nk,s.room,lo,s.cone,deal,bud⟩
    obtain ⟨_,_,x⟩ := f.low (step b δ z) J
    have j := Shell.apply_claim r pk x
    rw [paid_eq] at j
    exact Or.inl ⟨by linarith only [(div_le_iff₀ s.pz).mp lo,s.pz],by simpa [add_assoc] using j⟩
  rcases le_or_gt z 0.035 with small|big
  · rw [at0 (.inr (.inr small))] at r
    have f : Fold.Spruce.Frame δ z (ask δ z T) c k (k/z) T E P (variance Y w t) :=
      ⟨s.ld,ud,s.pz,by linarith only [small],r.edge,pk,ek,s.nt,s.ut,rfl,
        r.nE,r.et,r.nP,s.sprout small,deal,bud⟩
    obtain ⟨_,x⟩ := f.near (H:=H) (e:=step b δ z) hi small r.nν (le_refl 0) r.nJ
    exfalso
    linarith only [r.bad,r.apply_claim pk x]
  have uc : c ≤ 1 := by linarith only [r.edge,(le_div_iff₀ s.pz).mp hi,s.pz]
  have ua : k/z ≤ 4.001 := (div_le_iff₀ s.pz).mpr (by
    linarith only [r.budget,r.nP,nk,mul_nonneg r.nγ r.nE,s.pz])
  have uk : k ≤ 1 := by linarith only [(div_le_iff₀ s.pz).mp ua,s.bound]
  have zz : z*(k/z)=k := mul_div_cancel₀ _ s.pz.ne'
  have cheap (R H₀ : ℝ) (bnd : H+m*z ≤ R) (low : H ≤ H₀)
      (tr : ∃ s b₀ m₀ M Y w v, Table δ z (z*(k/z)) (step b δ z) T
        (Bog.fee δ z T) ν R H₀ 0 s b₀ m₀ M Y w v) : False := by
    obtain ⟨_,_,_,_,_,_,_,tab⟩ := tr
    rw [zz] at tab
    have le := s.below.trans eg
    have st : Stage δ z k (step b δ z) T (Bog.fee δ z T) ν R H₀
        c E J (P+(γ-Bog.fee δ z T)*E) (variance Y w t) H m :=
      ⟨s.pd,s.sd,s.pz.le,pk,uk,s.ne,by
        have d := s.pd
        have n := s.nt
        have a := s.pz
        unfold Bog.fee
        positivity,
        r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,add_nonneg r.nP (mul_nonneg (sub_nonneg.mpr le) r.nE),
        by linarith only [r.budget],deal,bnd,low⟩
    have y := raise_cost le r.nE pk.le (st.deliver tab)
    linarith only [r.bad,Boost.apply_charge r cp s.bm pk y]
  by_cases t₂ : b = 2
  · have l := s.last t₂
    exfalso
    apply cheap (Inlet.height T) (Inlet.short z T)
    · unfold Inlet.height
      linarith only [s.eq,l]
    · unfold Inlet.short Inlet.height
      linarith only [s.eq,l,mul_le_mul_of_nonneg_right s.hm s.pz.le]
    rw [fn,factor,step,ite_eq_left t₂,ite_eq_left t₂]
    exact Inlet.reach s.ld ud hi ua big.le (by linarith only [l,s.base]) s.nt s.ut
  rcases le_total (k/z) 1.38 with mid|high
  · obtain ⟨ut,bnd,low⟩ := s.bog t₂ big.le
    exfalso
    apply cheap _ _ bnd low
    rw [fn,factor,step,ite_eq_right t₂,ite_eq_right t₂]
    exact Bog.reach s.ld ud hi mid big.le (by linarith only [s.bound]) s.nt ut
  obtain ⟨H₀,low,_,_,_,_,_,_,_,tab⟩ := h t₂ _ high ua big
  have f : γ = Haven.fee δ T Q := at1 high t₂ big
  have no : ¬ (b = 2 ∨ z ≤ 0.035) := by simp [t₂,not_le.mpr big]
  have st : Stage δ z k (step b δ z) T γ ν Q H₀ c E J P (variance Y w t) H m :=
    ⟨s.pd,s.sd,s.pz.le,pk,uk,s.ne,s.pos.trans_le eg,r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,r.nP,
      r.budget.le,deal,s.eq.le,low⟩
  have u : step b δ z = Haven.reach δ z := ite_eq_right t₂
  have p : ν = Haven.rate δ z T := fn.trans (ite_eq_right t₂)
  rw [zz,← u,← f,← p] at tab
  have x := Boost.apply_charge r cp s.bm pk (st.deliver tab)
  rw [paid_eq] at x
  right
  rw [ceiling,levy,ite_eq_right no,ite_eq_right no,← f]
  simpa [add_assoc] using x

def schedule (G : Web V) (X Y : Finset V) (w l : V → ℝ) (b : ℕ) (δ z T Q : ℝ) (t : V → ℝ) :=
  Track.price G X Y w l z (fare b δ z T Q (active Y w t/z)) (factor b δ z T) 0 t

lemma schedule_cont (G : Web V) (X Y : Finset V) (w l : V → ℝ) (b : ℕ) (δ z T Q : ℝ) :
    Continuous (schedule G X Y w l b δ z T Q) := by
  unfold schedule Track.price
  simp only [zero_mul,add_zero,fare,dial,active,rem]
  fun_prop


def limit (b : ℕ) (δ z T Q d : ℝ) :=
  if d = 1 then ask δ z T else ceiling b δ z T Q

structure Deal (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l : V → ℝ)
    (b : ℕ) (δ z T Q d : ℝ) : Prop where
  valid : D.Valid G Y w δ
  kind : d = 0 ∨ d = 1
  small : D.total ≤ z
  gain : speed d z D.total ≤ 2*D.total-4*D.total^2+
    (z^2+D.returned G Y+gone G Y (w-D.pay))
  cost : z ≤ D.total+limit b δ z T Q d*D.defect Y w l+
    factor b δ z T*D.margin Y w (surplus G X w z)+(if d = 1 then Grove.loss δ z T (ask δ z T) else levy b δ z Q)

lemma free [Fintype V] (nl : 0 ≤ levy b δ z Q) (r : D.Pattern G Y C w δ) (sm : D.total ≤ z)
    (cost : z ≤ D.total+ceiling b δ z T Q*D.defect Y w l+
      factor b δ z T*D.margin Y w (surplus G X w z)) :
    Deal D G X Y w l b δ z T Q 0 := by
  refine ⟨r.toValid,Or.inl rfl,sm,?_,by simpa [limit] using cost.trans (le_add_of_nonneg_right nl)⟩
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ r.residual)
  unfold speed
  linarith only [a,Savings.half r]

lemma offer [Fintype V] {b : ℕ} (h : WeightSys G X w l δ b) (box : Box G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (len : lengthCost X w l = T) (wide : Wide G X w (1+step b δ z))
    (s : Board δ (∑ i ∈ X,w i*surplus G X w z i) m T z Q b)
    (ht : b ≠ 2 → Route δ z T Q (∑ i ∈ X,w i*surplus G X w z i))
    (r : Chart G Y w (schedule G X Y w l b δ z T Q t) t g δ 0.49998 P D)
    (j : Savings.SpreadBound D Y (part Y t) w δ) (var : variance Y w t ≤ δ) :
    ∃ (D' : Arcs V W) (d : ℝ), Deal D' G X Y w l b δ z T Q d := by
  let c := ∑ i ∈ part Y t,main w t i
  let k := ∑ i ∈ tail Y t,rem w t i
  let γ := fare b δ z T Q (k/z)
  let ν := factor b δ z T
  have ng : 0 ≤ γ := (s.pos).le.trans (s.prices _).1
  have ug : γ ≤ ceiling b δ z T Q := (s.prices _).2.1
  have nv : 0 ≤ ν := s.nv
  have pw := h.pos.mono sub
  have nn : Nonneg Y (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  unfold schedule at r
  rw [active_eq r.cut] at r
  rcases le_total z D.total with u|u
  · obtain ⟨E,p,q,_⟩ := r.pat.thin s.sd.le s.pz u
    exact ⟨E,0,free s.nl p q.le (by
      linarith only [q,mul_nonneg (ng.trans ug) (p.defect_nn fun i hi => h.len _ (sub hi)),
        mul_nonneg nv (p.margin_nn nn)])⟩
  rcases le_or_gt z (D.total+D.margin Y w (price G X Y w l z γ ν 0 t)) with ok|bad
  · rw [paid_eq] at ok
    exact ⟨D,0,free s.nl r.pat u (by
      linarith only [ok,mul_le_mul_of_nonneg_right ug (r.pat.defect_nn fun i hi => h.len _ (sub hi))])⟩
  have y : Survey G X Y w l t δ c k (1+step b δ z) T :=
    ⟨h.pos,h.len,sub,r.cut,r.cl,rfl,rfl,(len_mono h.pos.nn h.len sub).trans_eq len,
      h.pal,box,wide,s.pd.le,s.sd.le⟩
  have pr : Plan G X Y w l t g δ z γ ν 0 c k (step b δ z) T (lengthCost (part Y t) (main w t) l) P
      (∑ i ∈ part Y t, main w t i * surplus G X w z i)
      (∑ i ∈ X,w i * surplus G X w z i) D :=
    ⟨y,r,j,s.pz.le,ng,nv,le_rfl,(r.cut.total w).trans mass,mi,le_rfl,rfl,rfl,bad⟩
  rcases ask_for s ht h.cap pr var rfl rfl with ⟨sm,paid⟩|paid
  case inr =>
    refine ⟨D,0,r.pat.toValid,Or.inl rfl,u,?_,by simpa [limit] using paid⟩
    have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ r.pat.residual)
    unfold speed
    linarith only [a,Savings.half r.pat]
  refine ⟨D,1,r.pat.toValid,Or.inr rfl,u,?_,by simpa [limit] using paid⟩
  have e := (Climb.rest_le r.cut pw).trans sm
  have sav := Savings.gain r.pat j (by linarith only [s.ud] : δ ≤ 0.06) u
    (by linarith only [s.bound] : z ≤ 0.224) (by linarith only [e,s.pz])
  have en := tight sav (by linarith only [e])
  unfold speed
  linarith only [en,sq_nonneg D.total]


section
open Multiply

variable [Fintype V] {n : ℕ} [NeZero n]

lemma obtain_offer (hs : WeightSys (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ b)
    (bx : Box (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ)
    (pw : Positive Y w) (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z)
    (mi : ∀ i ∈ Multiply.copies X n,
      1+z ≤ load (extend G n) (Multiply.copies X n) (divide w n) i)
    (len : lengthCost (Multiply.copies X n) (divide w n) (same l n) = T)
    (wide : Wide (extend G n) (Multiply.copies X n) (divide w n) (1+step b δ z))
    (s : Board δ (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i) m T z Q b)
    (ht : b ≠ 2 → Route δ z T Q (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i)) (big : 200 ≤ n) :
    ∃ (D : Arcs (Copies V n) (Copies V n × Copies V n)) (d : ℝ),
      Deal D (extend G n) (Multiply.copies X n) (Multiply.copies Y n) (divide w n) (same l n) b δ z T Q d := by
  have sd : δ < 1 := by linarith only [s.ud]
  have sub' : Multiply.copies Y n ⊆ Multiply.copies X n :=
    fun _ hi => Multiply.member.mpr (sub (Multiply.member.mp hi))
  let L := schedule (extend G n) (Multiply.copies X n) (Multiply.copies Y n)
    (divide w n) (same l n) b δ z T Q
  have pl (t : Copies V n → ℝ) : Nonneg (Multiply.copies Y n) (L t) := by
    intro i hi
    have c := sub_nonneg.mpr (hs.len _ (sub' hi))
    have u := sub_nonneg.mpr (mi _ (sub' hi))
    unfold L schedule Track.price
    rw [zero_mul,add_zero]
    exact add_nonneg (mul_nonneg ((s.pos).le.trans (s.prices _).1) c)
      (mul_nonneg (s.nv) u)
  obtain ⟨t,g,P,D,r,j,c⟩ := Multiply.acquire G pw n L (schedule_cont ..) pl
    (fun t => uniform_price w l z _ _ 0 t) sd (by norm_num : (0.49998:ℝ) < 1/2)
  exact offer hs bx sub' ((Multiply.total _ _ n).trans mass) mi len wide s ht r j
    (c.trans (by
      have u : (200:ℝ) ≤ n := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith only [u] : (0:ℝ)<n)).mpr
      linarith only [mass,s.ld,s.bound,mul_le_mul_of_nonneg_left u s.pd.le]))

end



theorem arrange [Fintype W] (h : WeightSys G X w l δ (a+1)) (sub : Y ⊆ X)
    (mass : (∑ i ∈ Y,w i) = 1+z)  
    (v : Deal D G X Y w l b δ z T Q d) :
    ∃ R, Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        speed d z D.total + 2*D.margin Y w (surplus G X w z) ≤ energy G X w (a+1) := by
  obtain ⟨R,e,s⟩ := v.valid.save_order
  refine ⟨R,e,?_⟩
  linarith only [v.valid.ordered_drop sub h.pos.nn a mass (R:=R) s,v.gain]


theorem route (s : Board δ H m T z Q b) (ne : b ≠ 2) : Route δ z T Q H :=
  fun _ la ua lz => Isle.collect Isle.wave5 Isle.wave6 s.ld s.ud la ua lz.le s.nt s.ut
    s.bm s.mb (s.triple ne) s.eq s.nh s.pal s.cap

end Bay.Spire

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Crest
open Bits
open Cascade (cv cv_n cv_u)
open March (den askN)

def quad (δ : ℝ) := 0.564+5.8*δ
def tilt (_δ : ℝ) : ℝ := 1.7
def pitch (δ : ℝ) := 2+1.04*δ
def spend (δ z T : ℝ) := (0.34*z*z+1.13*δ*z+0.021*δ)+(0.42-0.2*T-0.39*z)*Fold.ask δ z T*T
def spentN (δ z T : ℝ) :=
  den δ z*(0.34*z*z+1.13*δ*z+0.021*δ)+(0.42-0.2*T-0.39*z)*δ*askN z T*T
def phi (δ Q T : ℝ) := Q*(1.062+quad δ*Q)+T*(pitch δ+tilt δ*Q+T)
def psi (δ T : ℝ) := T*(pitch δ+T)

def floor (δ z T : ℝ) := z*z+δ*(1-2.22*T)*z
def spare (δ z T : ℝ) := δ*(1.004-1.57*T)-floor δ z T
def base (δ z T p : ℝ) := p*3*z*δ+(1-p)*floor δ z T
def factor (δ z T : ℝ) := 2.08*δ+(2.5-1.8*T)*z*z

def angle (δ z T D F G e ρ C V : ℝ) :=
  let y := z*(D-F)-δ*G*e
  let u := (z+ρ*z*z)*(D*D)+y*D-C*y*y
  let v := e*D-y
  u*(δ*1.062*(D*D)+quad δ*(2*V*(D*D)-δ*u)+δ*tilt δ*(T*D-v)*D) +
    v*(D*D)*(δ*pitch δ*D+tilt δ*V*D+δ*(2*T*D-v))+(y-z*D)*(D*D*D)

def finalTerm (δ z T e : ℝ) :=
  let D := den δ z
  let y := z*(D-spentN δ z T)-δ*askN z T*e
  let U := (T-e)*D+y
  δ*phi δ (2*z) T*(D*D)-δ*U*(pitch δ*D+U)+(y-z*D)*D

def rebate (δ z T p : ℝ) :=
  let n := factor δ z T
  (2-n)*(δ*1.062+quad δ*(2*base δ z T p-δ*(2*z+2*z*z)))+
    δ*n*(2-1.9*z)-n

def case0 (δ z T p : ℝ) :=
  angle δ z T (den δ z) (spentN δ z T) (askN z T) 0 0.84 2.9 (base δ z T p)
def case1 (δ z T p : ℝ) :=
  angle δ z T (den δ z) (spentN δ z T) (askN z T) T 0.84 2.9 (base δ z T p)
def case2 (δ z T p : ℝ) :=
  angle δ z T (den δ z) 0 (askN z T) 0 1 3.5 (base δ z T p)
def case3 (δ z T p : ℝ) :=
  angle δ z T (den δ z) 0 (askN z T) T 1 3.5 (base δ z T p)
def check (b : ℕ → ℕ → Block 3 → Bool) (B : Block 3) (i : ℕ) :=
  decide (i % 0x186a1 ≤ 0x186a0) && b (i % 0x186a1) (i/0x186a1) B

lemma verify (b : ℕ → ℕ → Block 3 → Bool) (j : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a c : ℕ, Proves 3 0x186a0 (b a c)
      (fun u => 0 ≤ j (u 0) (u 1) (u 2) (cv a) - cv c * spare (u 0) (u 1) (u 2)))
    {B : Block 3} (t : Tree 3) (ok : t.run (check b) B = true)
    {δ z T : ℝ} (ix : Inside 0x186a0 B ![δ,z,T]) (pos : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ j δ z T p := by
  refine Tree.good (P:=fun u => 0 ≤ spare (u 0) (u 1) (u 2) →
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ j (u 0) (u 1) (u 2) p) ?_ t ix ok pos
  intro u B i h q g
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at q
  exact ⟨_,cv_n _,cv_u q.1,(mul_nonneg (cv_n _) g).trans (sub_nonneg.mp (r _ _ _ _ h q.2))⟩





def cell2 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 325
  let a0 := IntWord.aff b 2 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 2
  let a4 := a3.plus a1
  let a5 := IntWord.const 1
  let a6 := IntWord.aff b 18 (B 0).1 (B 0).2
  let a7 := a5.times (IntWord.const 0x186a0)
  let a8 := a7.bump b 18
  let a9 := a8.minus a6
  let a10 := IntWord.const 2
  let a11 := a10.times a0
  let a12 := a5.times (IntWord.const 0x7a120)
  let a13 := a12.bump b 2
  let a14 := a13.minus a11
  let a15 := a9.times a14
  let a16 := a15.times a15
  let a17 := a4.times a16
  let a18 := a0.times a15
  let a19 := a18.times a15
  let a20 := a19.times (IntWord.const 0x186a0)
  let a21 := a20.bump b 2
  let a22 := a17.plus a21
  let a23 := IntWord.const 7
  let a24 := a23.times a18
  let a25 := a24.times a18
  let a26 := a22.times (IntWord.const 2)
  let a27 := a26.minus a25
  let a28 := IntWord.const 531
  let a29 := a6.times a28
  let a30 := a29.times a16
  let a31 := IntWord.const 141
  let a32 := IntWord.const 29
  let a33 := a32.times a6
  let a34 := a31.times (IntWord.const 0x7d0)
  let a35 := a34.bump b 18
  let a36 := a35.plus a33
  let a37 := IntWord.const 2
  let a38 := IntWord.const percent
  let a39 := IntWord.const 1
  let a40 := a38.times a39
  let a41 := IntWord.const 3
  let a42 := a40.times a41
  let a43 := a42.times a0
  let a44 := a43.times a6
  let a45 := a7.minus a40
  let a46 := IntWord.const 111
  let a47 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a48 := a46.times a47
  let a49 := a5.times (IntWord.const 0x4c4b40)
  let a50 := a49.bump b 1
  let a51 := a50.minus a48
  let a52 := a6.times a51
  let a53 := a52.times a0
  let a54 := a1.times (IntWord.const 0x4c4b40)
  let a55 := a54.bump b 18
  let a56 := a55.bump b 1
  let a57 := a53.bump b 2
  let a58 := a56.plus a57
  let a59 := a45.times a58
  let a60 := a44.times (IntWord.const 0x4c4b40)
  let a61 := a60.bump b 2
  let a62 := a61.bump b 1
  let a63 := a62.plus a59
  let a64 := a37.times a63
  let a65 := a64.times a16
  let a66 := a6.times a27
  let a67 := a66.times (IntWord.const 0x2625a0)
  let a68 := a67.bump b 1
  let a69 := a65.minus a68
  let a70 := a36.times a69
  let a71 := a30.times (IntWord.const 0x2b5e3af16b1880000)
  let a72 := a71.bump b 18
  let a73 := a72.bump b 2
  let a74 := a73.bump b 2
  let a75 := a74.bump b 1
  let a76 := a75.plus a70
  let a77 := IntWord.const 17
  let a78 := a6.times a77
  let a79 := a47.times a15
  let a80 := IntWord.const 0
  let a81 := a80.times (IntWord.const 0x11c37937e08000)
  let a82 := a81.bump b 18
  let a83 := a82.bump b 2
  let a84 := a83.bump b 2
  let a85 := a84.minus a18
  let a86 := a79.bump b 2
  let a87 := a85.bump b 1
  let a88 := a86.minus a87
  let a89 := a78.times a88
  let a90 := a89.times a15
  let a91 := a90.times (IntWord.const 0x58d15e17628000)
  let a92 := a91.bump b 18
  let a93 := a92.bump b 2
  let a94 := a76.plus a93
  let a95 := a27.times a94
  let a96 := a85.times a16
  let a97 := IntWord.const 26
  let a98 := a97.times a6
  let a99 := a37.times (IntWord.const 0x2625a0)
  let a100 := a99.bump b 18
  let a101 := a100.plus a98
  let a102 := a6.times a101
  let a103 := a102.times a15
  let a104 := a77.times a63
  let a105 := a104.times a15
  let a106 := a103.times (IntWord.const 0x2e90edd000)
  let a107 := a106.bump b 2
  let a108 := a107.bump b 2
  let a109 := a108.bump b 1
  let a110 := a105.bump b 18
  let a111 := a109.plus a110
  let a112 := a37.times a47
  let a113 := a112.times a15
  let a114 := a113.bump b 2
  let a115 := a114.minus a87
  let a116 := a6.times a115
  let a117 := a116.times (IntWord.const 0x48c27395000)
  let a118 := a117.bump b 18
  let a119 := a118.bump b 2
  let a120 := a111.plus a119
  let a121 := a96.times a120
  let a122 := a121.times (IntWord.const 0x2540be400)
  let a123 := a122.bump b 2
  let a124 := a95.plus a123
  let a125 := IntWord.const levy
  let a126 := a125.times a39
  let a127 := IntWord.const 251
  let a128 := IntWord.const 157
  let a129 := a128.times a47
  let a130 := a127.times (IntWord.const 0x9c40)
  let a131 := a130.bump b 1
  let a132 := a131.minus a129
  let a133 := a6.times a132
  let a134 := a133.times (IntWord.const 0xc350)
  let a135 := a134.bump b 2
  let a136 := a135.bump b 2
  let a137 := a136.minus a58
  let a138 := a126.times a137
  let a139 := a138.times (IntWord.const 0x9f4f2726179a224501d762422c946590d9100000000000000)
  let a140 := a139.bump b 18
  let a141 := a140.bump b 18
  let a142 := a141.bump b 18
  let a143 := a142.bump b 18
  let a144 := a143.bump b 18
  let a145 := a144.bump b 2
  let a146 := a145.bump b 2
  let a147 := a146.bump b 2
  let a148 := a147.bump b 2
  let a149 := a148.bump b 2
  let a150 := a149.bump b 2
  let a151 := a124.minus a150
  IntWord.pass b 126 a151

lemma cell2_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell2 percent levy) (fun u => 0 ≤ case2 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case2,angle,sub_self,add_zero,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![18,2,1]
  let b := 325
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 0
  have p7 := p5.scale 0x186a0
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p11 := p10.mul p0
  have p12 := p5.scale 0x7a120
  have p13 := p12.lift 1
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := p9.mul p14
  have p16 := p15.mul p15
  have p17 := p4.mul p16
  have p18 := p0.mul p15
  have p19 := p18.mul p15
  have p20 := p19.scale 0x186a0
  have p21 := p20.lift 1
  have p22 := p17.add p21 (by decide +kernel)
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p24 := p23.mul p18
  have p25 := p24.mul p18
  have p26 := p22.scale 2
  have p27 := p26.sub p25 (by decide +kernel)
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 531 500 1.062 (by norm_num)
  have p29 := p6.mul p28
  have p30 := p29.mul p16
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 141 250 0.564 (by norm_num)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 29 5 5.8 (by norm_num)
  have p33 := p32.mul p6
  have p34 := p31.scale 0x7d0
  have p35 := p34.lift 0
  have p36 := p35.add p33 (by decide +kernel)
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p40 := p38.mul p39
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p42 := p40.mul p41
  have p43 := p42.mul p0
  have p44 := p43.mul p6
  have p45 := p7.sub p40 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p47 := hr 2
  have p48 := p46.mul p47
  have p49 := p5.scale 0x4c4b40
  have p50 := p49.lift 2
  have p51 := p50.sub p48 (by decide +kernel)
  have p52 := p6.mul p51
  have p53 := p52.mul p0
  have p54 := p1.scale 0x4c4b40
  have p55 := p54.lift 0
  have p56 := p55.lift 2
  have p57 := p53.lift 1
  have p58 := p56.add p57 (by decide +kernel)
  have p59 := p45.mul p58
  have p60 := p44.scale 0x4c4b40
  have p61 := p60.lift 1
  have p62 := p61.lift 2
  have p63 := p62.add p59 (by decide +kernel)
  have p64 := p37.mul p63
  have p65 := p64.mul p16
  have p66 := p6.mul p27
  have p67 := p66.scale 0x2625a0
  have p68 := p67.lift 2
  have p69 := p65.sub p68 (by decide +kernel)
  have p70 := p36.mul p69
  have p71 := p30.scale 0x2b5e3af16b1880000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p74.lift 2
  have p76 := p75.add p70 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p78 := p6.mul p77
  have p79 := p47.mul p15
  have p80 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p81 := p80.scale 0x11c37937e08000
  have p82 := p81.lift 0
  have p83 := p82.lift 1
  have p84 := p83.lift 1
  have p85 := p84.sub p18 (by decide +kernel)
  have p86 := p79.lift 1
  have p87 := p85.lift 2
  have p88 := p86.sub p87 (by decide +kernel)
  have p89 := p78.mul p88
  have p90 := p89.mul p15
  have p91 := p90.scale 0x58d15e17628000
  have p92 := p91.lift 0
  have p93 := p92.lift 1
  have p94 := p76.add p93 (by decide +kernel)
  have p95 := p27.mul p94
  have p96 := p85.mul p16
  have p97 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p98 := p97.mul p6
  have p99 := p37.scale 0x2625a0
  have p100 := p99.lift 0
  have p101 := p100.add p98 (by decide +kernel)
  have p102 := p6.mul p101
  have p103 := p102.mul p15
  have p104 := p77.mul p63
  have p105 := p104.mul p15
  have p106 := p103.scale 0x2e90edd000
  have p107 := p106.lift 1
  have p108 := p107.lift 1
  have p109 := p108.lift 2
  have p110 := p105.lift 0
  have p111 := p109.add p110 (by decide +kernel)
  have p112 := p37.mul p47
  have p113 := p112.mul p15
  have p114 := p113.lift 1
  have p115 := p114.sub p87 (by decide +kernel)
  have p116 := p6.mul p115
  have p117 := p116.scale 0x48c27395000
  have p118 := p117.lift 0
  have p119 := p118.lift 1
  have p120 := p111.add p119 (by decide +kernel)
  have p121 := p96.mul p120
  have p122 := p121.scale 0x2540be400
  have p123 := p122.lift 1
  have p124 := p95.add p123 (by decide +kernel)
  have p125 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p126 := p125.mul p39
  have p127 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p128 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p129 := p128.mul p47
  have p130 := p127.scale 0x9c40
  have p131 := p130.lift 2
  have p132 := p131.sub p129 (by decide +kernel)
  have p133 := p6.mul p132
  have p134 := p133.scale 0xc350
  have p135 := p134.lift 1
  have p136 := p135.lift 1
  have p137 := p136.sub p58 (by decide +kernel)
  have p138 := p126.mul p137
  have p139 := p138.scale 0x9f4f2726179a224501d762422c946590d9100000000000000
  have p140 := p139.lift 0
  have p141 := p140.lift 0
  have p142 := p141.lift 0
  have p143 := p142.lift 0
  have p144 := p143.lift 0
  have p145 := p144.lift 1
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 1
  have p149 := p148.lift 1
  have p150 := p149.lift 1
  have p151 := p124.sub p150 (by decide +kernel)
  refine p151.yes (m:=126) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree2 : Tree 3 :=
  (.leaf 0)

theorem pass2 : tree2.run (check cell2) ![(0x8ae,0xb2a),(0,0x3cf0),(0,0xfa00)] = true := by
  decide +kernel

theorem result2 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0x8ae,0xb2a),(0,0x3cf0),(0,0xfa00)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case2 δ z T p :=
  verify cell2 case2 cell2_ok _ pass2 hx sp


def cell3 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 378
  let a0 := IntWord.aff b 9 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 9
  let a4 := a3.plus a1
  let a5 := IntWord.const 1
  let a6 := IntWord.aff b 81 (B 0).1 (B 0).2
  let a7 := a5.times (IntWord.const 0x186a0)
  let a8 := a7.bump b 81
  let a9 := a8.minus a6
  let a10 := IntWord.const 2
  let a11 := a10.times a0
  let a12 := a5.times (IntWord.const 0x7a120)
  let a13 := a12.bump b 9
  let a14 := a13.minus a11
  let a15 := a9.times a14
  let a16 := a15.times a15
  let a17 := a4.times a16
  let a18 := a0.times a15
  let a19 := IntWord.const 2
  let a20 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a21 := a19.times (IntWord.const 0x186a0)
  let a22 := a21.bump b 1
  let a23 := a22.plus a20
  let a24 := a7.bump b 9
  let a25 := a24.plus a0
  let a26 := a23.times a25
  let a27 := a6.times a26
  let a28 := a27.times a20
  let a29 := a18.times (IntWord.const 0x4e20)
  let a30 := a29.bump b 1
  let a31 := a30.bump b 1
  let a32 := a28.bump b 9
  let a33 := a31.minus a32
  let a34 := a33.times a15
  let a35 := a17.bump b 1
  let a36 := a35.bump b 1
  let a37 := a34.times (IntWord.const 5)
  let a38 := a37.bump b 9
  let a39 := a36.plus a38
  let a40 := IntWord.const 7
  let a41 := a40.times a33
  let a42 := a41.times a33
  let a43 := a39.times (IntWord.const 0x2faf0800)
  let a44 := a43.bump b 1
  let a45 := a44.bump b 1
  let a46 := a45.minus a42
  let a47 := IntWord.const 531
  let a48 := a6.times a47
  let a49 := a48.times a16
  let a50 := IntWord.const 141
  let a51 := IntWord.const 29
  let a52 := a51.times a6
  let a53 := a50.times (IntWord.const 0x7d0)
  let a54 := a53.bump b 81
  let a55 := a54.plus a52
  let a56 := IntWord.const percent
  let a57 := IntWord.const 1
  let a58 := a56.times a57
  let a59 := IntWord.const 3
  let a60 := a58.times a59
  let a61 := a60.times a0
  let a62 := a61.times a6
  let a63 := a7.minus a58
  let a64 := IntWord.const 111
  let a65 := a64.times a20
  let a66 := a5.times (IntWord.const 0x4c4b40)
  let a67 := a66.bump b 1
  let a68 := a67.minus a65
  let a69 := a6.times a68
  let a70 := a69.times a0
  let a71 := a1.times (IntWord.const 0x4c4b40)
  let a72 := a71.bump b 81
  let a73 := a72.bump b 1
  let a74 := a70.bump b 9
  let a75 := a73.plus a74
  let a76 := a63.times a75
  let a77 := a62.times (IntWord.const 0x4c4b40)
  let a78 := a77.bump b 9
  let a79 := a78.bump b 1
  let a80 := a79.plus a76
  let a81 := a19.times a80
  let a82 := a81.times a16
  let a83 := a6.times a46
  let a84 := a82.times (IntWord.const 160)
  let a85 := a84.bump b 1
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a87.minus a83
  let a89 := a55.times a88
  let a90 := a49.times (IntWord.const 0x1b1ae4d6e2ef5000000)
  let a91 := a90.bump b 81
  let a92 := a91.bump b 9
  let a93 := a92.bump b 9
  let a94 := a93.bump b 1
  let a95 := a94.bump b 1
  let a96 := a95.bump b 1
  let a97 := a96.bump b 1
  let a98 := a97.plus a89
  let a99 := IntWord.const 17
  let a100 := a6.times a99
  let a101 := a20.times a15
  let a102 := a101.times (IntWord.const 0x4e20)
  let a103 := a102.bump b 9
  let a104 := a103.bump b 1
  let a105 := a104.minus a33
  let a106 := a104.minus a105
  let a107 := a100.times a106
  let a108 := a107.times a15
  let a109 := a108.times (IntWord.const 0xb5e620f48000)
  let a110 := a109.bump b 81
  let a111 := a110.bump b 9
  let a112 := a111.bump b 1
  let a113 := a112.bump b 1
  let a114 := a98.plus a113
  let a115 := a46.times a114
  let a116 := a105.times a16
  let a117 := IntWord.const 26
  let a118 := a117.times a6
  let a119 := a19.times (IntWord.const 0x2625a0)
  let a120 := a119.bump b 81
  let a121 := a120.plus a118
  let a122 := a6.times a121
  let a123 := a122.times a15
  let a124 := a99.times a80
  let a125 := a124.times a15
  let a126 := a123.times (IntWord.const 0x2e90edd000)
  let a127 := a126.bump b 9
  let a128 := a127.bump b 9
  let a129 := a128.bump b 1
  let a130 := a125.bump b 81
  let a131 := a129.plus a130
  let a132 := a19.times a20
  let a133 := a132.times a15
  let a134 := a133.times (IntWord.const 0x4e20)
  let a135 := a134.bump b 9
  let a136 := a135.bump b 1
  let a137 := a136.minus a105
  let a138 := a6.times a137
  let a139 := a131.bump b 1
  let a140 := a138.times (IntWord.const 0xee6b280)
  let a141 := a140.bump b 81
  let a142 := a141.bump b 9
  let a143 := a139.plus a142
  let a144 := a116.times a143
  let a145 := a144.times (IntWord.const 0x71afd498d00000)
  let a146 := a145.bump b 9
  let a147 := a146.bump b 1
  let a148 := a147.bump b 1
  let a149 := a148.bump b 1
  let a150 := a149.bump b 1
  let a151 := a115.plus a150
  let a152 := a33.minus a31
  let a153 := a16.times a15
  let a154 := a152.times a153
  let a155 := a154.times (IntWord.const 0x4b3b4ca85a86c47a098a2240000000000)
  let a156 := a155.bump b 81
  let a157 := a156.bump b 81
  let a158 := a157.bump b 9
  let a159 := a158.bump b 9
  let a160 := a159.bump b 9
  let a161 := a160.bump b 1
  let a162 := a161.bump b 1
  let a163 := a162.bump b 1
  let a164 := a163.bump b 1
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a151.plus a166
  let a168 := IntWord.const levy
  let a169 := a168.times a57
  let a170 := IntWord.const 251
  let a171 := IntWord.const 157
  let a172 := a171.times a20
  let a173 := a170.times (IntWord.const 0x9c40)
  let a174 := a173.bump b 1
  let a175 := a174.minus a172
  let a176 := a6.times a175
  let a177 := a176.times (IntWord.const 0xc350)
  let a178 := a177.bump b 9
  let a179 := a178.bump b 9
  let a180 := a179.minus a75
  let a181 := a169.times a180
  let a182 := a181.times (IntWord.const 0x945e455f24fb1cf88fe8caa93e74ef6a4d363b9a800000000000000000)
  let a183 := a182.bump b 81
  let a184 := a183.bump b 81
  let a185 := a184.bump b 81
  let a186 := a185.bump b 81
  let a187 := a186.bump b 81
  let a188 := a187.bump b 9
  let a189 := a188.bump b 9
  let a190 := a189.bump b 9
  let a191 := a190.bump b 9
  let a192 := a191.bump b 9
  let a193 := a192.bump b 9
  let a194 := a193.bump b 1
  let a195 := a194.bump b 1
  let a196 := a195.bump b 1
  let a197 := a196.bump b 1
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a167.minus a200
  IntWord.pass b 567 a201

lemma cell3_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell3 percent levy) (fun u => 0 ≤ case3 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case3,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![81,9,1]
  let b := 378
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 0
  have p7 := p5.scale 0x186a0
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p11 := p10.mul p0
  have p12 := p5.scale 0x7a120
  have p13 := p12.lift 1
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := p9.mul p14
  have p16 := p15.mul p15
  have p17 := p4.mul p16
  have p18 := p0.mul p15
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p20 := hr 2
  have p21 := p19.scale 0x186a0
  have p22 := p21.lift 2
  have p23 := p22.add p20 (by decide +kernel)
  have p24 := p7.lift 1
  have p25 := p24.add p0 (by decide +kernel)
  have p26 := p23.mul p25
  have p27 := p6.mul p26
  have p28 := p27.mul p20
  have p29 := p18.scale 0x4e20
  have p30 := p29.lift 2
  have p31 := p30.lift 2
  have p32 := p28.lift 1
  have p33 := p31.sub p32 (by decide +kernel)
  have p34 := p33.mul p15
  have p35 := p17.lift 2
  have p36 := p35.lift 2
  have p37 := p34.scale 5
  have p38 := p37.lift 1
  have p39 := p36.add p38 (by decide +kernel)
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p41 := p40.mul p33
  have p42 := p41.mul p33
  have p43 := p39.scale 0x2faf0800
  have p44 := p43.lift 2
  have p45 := p44.lift 2
  have p46 := p45.sub p42 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 531 500 1.062 (by norm_num)
  have p48 := p6.mul p47
  have p49 := p48.mul p16
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 141 250 0.564 (by norm_num)
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 29 5 5.8 (by norm_num)
  have p52 := p51.mul p6
  have p53 := p50.scale 0x7d0
  have p54 := p53.lift 0
  have p55 := p54.add p52 (by decide +kernel)
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p58 := p56.mul p57
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p60 := p58.mul p59
  have p61 := p60.mul p0
  have p62 := p61.mul p6
  have p63 := p7.sub p58 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p65 := p64.mul p20
  have p66 := p5.scale 0x4c4b40
  have p67 := p66.lift 2
  have p68 := p67.sub p65 (by decide +kernel)
  have p69 := p6.mul p68
  have p70 := p69.mul p0
  have p71 := p1.scale 0x4c4b40
  have p72 := p71.lift 0
  have p73 := p72.lift 2
  have p74 := p70.lift 1
  have p75 := p73.add p74 (by decide +kernel)
  have p76 := p63.mul p75
  have p77 := p62.scale 0x4c4b40
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.add p76 (by decide +kernel)
  have p81 := p19.mul p80
  have p82 := p81.mul p16
  have p83 := p6.mul p46
  have p84 := p82.scale 160
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.lift 2
  have p88 := p87.sub p83 (by decide +kernel)
  have p89 := p55.mul p88
  have p90 := p49.scale 0x1b1ae4d6e2ef5000000
  have p91 := p90.lift 0
  have p92 := p91.lift 1
  have p93 := p92.lift 1
  have p94 := p93.lift 2
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 2
  have p98 := p97.add p89 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p100 := p6.mul p99
  have p101 := p20.mul p15
  have p102 := p101.scale 0x4e20
  have p103 := p102.lift 1
  have p104 := p103.lift 2
  have p105 := p104.sub p33 (by decide +kernel)
  have p106 := p104.sub p105 (by decide +kernel)
  have p107 := p100.mul p106
  have p108 := p107.mul p15
  have p109 := p108.scale 0xb5e620f48000
  have p110 := p109.lift 0
  have p111 := p110.lift 1
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p98.add p113 (by decide +kernel)
  have p115 := p46.mul p114
  have p116 := p105.mul p16
  have p117 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p118 := p117.mul p6
  have p119 := p19.scale 0x2625a0
  have p120 := p119.lift 0
  have p121 := p120.add p118 (by decide +kernel)
  have p122 := p6.mul p121
  have p123 := p122.mul p15
  have p124 := p99.mul p80
  have p125 := p124.mul p15
  have p126 := p123.scale 0x2e90edd000
  have p127 := p126.lift 1
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p125.lift 0
  have p131 := p129.add p130 (by decide +kernel)
  have p132 := p19.mul p20
  have p133 := p132.mul p15
  have p134 := p133.scale 0x4e20
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.sub p105 (by decide +kernel)
  have p138 := p6.mul p137
  have p139 := p131.lift 2
  have p140 := p138.scale 0xee6b280
  have p141 := p140.lift 0
  have p142 := p141.lift 1
  have p143 := p139.add p142 (by decide +kernel)
  have p144 := p116.mul p143
  have p145 := p144.scale 0x71afd498d00000
  have p146 := p145.lift 1
  have p147 := p146.lift 2
  have p148 := p147.lift 2
  have p149 := p148.lift 2
  have p150 := p149.lift 2
  have p151 := p115.add p150 (by decide +kernel)
  have p152 := p33.sub p31 (by decide +kernel)
  have p153 := p16.mul p15
  have p154 := p152.mul p153
  have p155 := p154.scale 0x4b3b4ca85a86c47a098a2240000000000
  have p156 := p155.lift 0
  have p157 := p156.lift 0
  have p158 := p157.lift 1
  have p159 := p158.lift 1
  have p160 := p159.lift 1
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.lift 2
  have p164 := p163.lift 2
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p151.add p166 (by decide +kernel)
  have p168 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p169 := p168.mul p57
  have p170 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p171 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p172 := p171.mul p20
  have p173 := p170.scale 0x9c40
  have p174 := p173.lift 2
  have p175 := p174.sub p172 (by decide +kernel)
  have p176 := p6.mul p175
  have p177 := p176.scale 0xc350
  have p178 := p177.lift 1
  have p179 := p178.lift 1
  have p180 := p179.sub p75 (by decide +kernel)
  have p181 := p169.mul p180
  have p182 := p181.scale 0x945e455f24fb1cf88fe8caa93e74ef6a4d363b9a800000000000000000
  have p183 := p182.lift 0
  have p184 := p183.lift 0
  have p185 := p184.lift 0
  have p186 := p185.lift 0
  have p187 := p186.lift 0
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p189.lift 1
  have p191 := p190.lift 1
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 2
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p196.lift 2
  have p198 := p197.lift 2
  have p199 := p198.lift 2
  have p200 := p199.lift 2
  have p201 := p167.sub p200 (by decide +kernel)
  refine p201.yes (m:=567) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=81) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree3 : Tree 3 :=
  (.leaf 0x186a0)

theorem pass3 : tree3.run (check cell3) ![(0x8ae,0xb2a),(0,0xdac),(0,0xfa00)] = true := by
  decide +kernel

theorem result3 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0x8ae,0xb2a),(0,0xdac),(0,0xfa00)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case3 δ z T p :=
  verify cell3 case3 cell3_ok _ pass3 hx sp


def cell8 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 179
  let a0 := IntWord.const 2
  let a1 := IntWord.const 52
  let a2 := IntWord.aff b 15 (B 0).1 (B 0).2
  let a3 := a1.times a2
  let a4 := IntWord.const 5
  let a5 := IntWord.const 9
  let a6 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a7 := a5.times a6
  let a8 := a4.times (IntWord.const 0x3d090)
  let a9 := a8.bump b 1
  let a10 := a9.minus a7
  let a11 := IntWord.aff b 3 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a12.times a11
  let a14 := a3.times (IntWord.const 0x77359400)
  let a15 := a14.bump b 3
  let a16 := a15.bump b 3
  let a17 := a16.bump b 1
  let a18 := a13.bump b 15
  let a19 := a17.plus a18
  let a20 := a0.times (IntWord.const 0x11c37937e08000)
  let a21 := a20.bump b 15
  let a22 := a21.bump b 3
  let a23 := a22.bump b 3
  let a24 := a23.bump b 1
  let a25 := a24.minus a19
  let a26 := IntWord.const 531
  let a27 := a2.times a26
  let a28 := IntWord.const 141
  let a29 := IntWord.const 29
  let a30 := a29.times a2
  let a31 := a28.times (IntWord.const 0x7d0)
  let a32 := a31.bump b 15
  let a33 := a32.plus a30
  let a34 := IntWord.const percent
  let a35 := IntWord.const 1
  let a36 := a34.times a35
  let a37 := IntWord.const 3
  let a38 := a36.times a37
  let a39 := a38.times a11
  let a40 := a39.times a2
  let a41 := IntWord.const 1
  let a42 := a41.times (IntWord.const 0x186a0)
  let a43 := a42.minus a36
  let a44 := a11.times a11
  let a45 := IntWord.const 111
  let a46 := a45.times a6
  let a47 := a41.times (IntWord.const 0x4c4b40)
  let a48 := a47.bump b 1
  let a49 := a48.minus a46
  let a50 := a2.times a49
  let a51 := a50.times a11
  let a52 := a44.times (IntWord.const 0x4c4b40)
  let a53 := a52.bump b 15
  let a54 := a53.bump b 1
  let a55 := a51.bump b 3
  let a56 := a54.plus a55
  let a57 := a43.times a56
  let a58 := a40.times (IntWord.const 0x4c4b40)
  let a59 := a58.bump b 3
  let a60 := a59.bump b 1
  let a61 := a60.plus a57
  let a62 := a0.times a61
  let a63 := a0.times a11
  let a64 := a63.times a11
  let a65 := a63.times (IntWord.const 0x186a0)
  let a66 := a65.bump b 3
  let a67 := a66.plus a64
  let a68 := a2.times a67
  let a69 := a68.times (IntWord.const 0x4c4b40)
  let a70 := a69.bump b 1
  let a71 := a62.minus a70
  let a72 := a33.times a71
  let a73 := a27.times (IntWord.const 0x2b5e3af16b1880000)
  let a74 := a73.bump b 15
  let a75 := a74.bump b 3
  let a76 := a75.bump b 3
  let a77 := a76.bump b 1
  let a78 := a77.plus a72
  let a79 := a25.times a78
  let a80 := a2.times a19
  let a81 := IntWord.const 19
  let a82 := a81.times a11
  let a83 := a0.times (IntWord.const 0xf4240)
  let a84 := a83.bump b 3
  let a85 := a84.minus a82
  let a86 := a80.times a85
  let a87 := a86.times (IntWord.const 0x58d15e17628000)
  let a88 := a87.bump b 15
  let a89 := a88.bump b 3
  let a90 := a89.bump b 1
  let a91 := a79.plus a90
  let a92 := a19.times (IntWord.const 0x813f3978f89409844000000)
  let a93 := a92.bump b 15
  let a94 := a93.bump b 15
  let a95 := a94.bump b 3
  let a96 := a95.bump b 3
  let a97 := a96.bump b 1
  let a98 := a91.minus a97
  let a99 := IntWord.const levy
  let a100 := a99.times a35
  let a101 := IntWord.const 251
  let a102 := IntWord.const 157
  let a103 := a102.times a6
  let a104 := a101.times (IntWord.const 0x9c40)
  let a105 := a104.bump b 1
  let a106 := a105.minus a103
  let a107 := a2.times a106
  let a108 := a107.times (IntWord.const 0xc350)
  let a109 := a108.bump b 3
  let a110 := a109.bump b 3
  let a111 := a110.minus a56
  let a112 := a100.times a111
  let a113 := a112.times (IntWord.const 0x878678326eac900000)
  let a114 := a113.bump b 15
  let a115 := a114.bump b 15
  let a116 := a115.bump b 3
  let a117 := a116.bump b 3
  let a118 := a117.bump b 1
  let a119 := a98.minus a118
  IntWord.pass b 60 a119

lemma cell8_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell8 percent levy) (fun u => 0 ≤ rebate (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![15,3,1]
  let b := 179
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p2 := hr 0
  have p3 := p1.mul p2
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p6 := hr 2
  have p7 := p5.mul p6
  have p8 := p4.scale 0x3d090
  have p9 := p8.lift 2
  have p10 := p9.sub p7 (by decide +kernel)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p12.mul p11
  have p14 := p3.scale 0x77359400
  have p15 := p14.lift 1
  have p16 := p15.lift 1
  have p17 := p16.lift 2
  have p18 := p13.lift 0
  have p19 := p17.add p18 (by decide +kernel)
  have p20 := p0.scale 0x11c37937e08000
  have p21 := p20.lift 0
  have p22 := p21.lift 1
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.sub p19 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 531 500 1.062 (by norm_num)
  have p27 := p2.mul p26
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 141 250 0.564 (by norm_num)
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 29 5 5.8 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p28.scale 0x7d0
  have p32 := p31.lift 0
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p36 := p34.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p38 := p36.mul p37
  have p39 := p38.mul p11
  have p40 := p39.mul p2
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p42 := p41.scale 0x186a0
  have p43 := p42.sub p36 (by decide +kernel)
  have p44 := p11.mul p11
  have p45 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p46 := p45.mul p6
  have p47 := p41.scale 0x4c4b40
  have p48 := p47.lift 2
  have p49 := p48.sub p46 (by decide +kernel)
  have p50 := p2.mul p49
  have p51 := p50.mul p11
  have p52 := p44.scale 0x4c4b40
  have p53 := p52.lift 0
  have p54 := p53.lift 2
  have p55 := p51.lift 1
  have p56 := p54.add p55 (by decide +kernel)
  have p57 := p43.mul p56
  have p58 := p40.scale 0x4c4b40
  have p59 := p58.lift 1
  have p60 := p59.lift 2
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p0.mul p61
  have p63 := p0.mul p11
  have p64 := p63.mul p11
  have p65 := p63.scale 0x186a0
  have p66 := p65.lift 1
  have p67 := p66.add p64 (by decide +kernel)
  have p68 := p2.mul p67
  have p69 := p68.scale 0x4c4b40
  have p70 := p69.lift 2
  have p71 := p62.sub p70 (by decide +kernel)
  have p72 := p33.mul p71
  have p73 := p27.scale 0x2b5e3af16b1880000
  have p74 := p73.lift 0
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p76.lift 2
  have p78 := p77.add p72 (by decide +kernel)
  have p79 := p25.mul p78
  have p80 := p2.mul p19
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p82 := p81.mul p11
  have p83 := p0.scale 0xf4240
  have p84 := p83.lift 1
  have p85 := p84.sub p82 (by decide +kernel)
  have p86 := p80.mul p85
  have p87 := p86.scale 0x58d15e17628000
  have p88 := p87.lift 0
  have p89 := p88.lift 1
  have p90 := p89.lift 2
  have p91 := p79.add p90 (by decide +kernel)
  have p92 := p19.scale 0x813f3978f89409844000000
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p91.sub p97 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p100 := p99.mul p35
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p102 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p103 := p102.mul p6
  have p104 := p101.scale 0x9c40
  have p105 := p104.lift 2
  have p106 := p105.sub p103 (by decide +kernel)
  have p107 := p2.mul p106
  have p108 := p107.scale 0xc350
  have p109 := p108.lift 1
  have p110 := p109.lift 1
  have p111 := p110.sub p56 (by decide +kernel)
  have p112 := p100.mul p111
  have p113 := p112.scale 0x878678326eac900000
  have p114 := p113.lift 0
  have p115 := p114.lift 0
  have p116 := p115.lift 1
  have p117 := p116.lift 1
  have p118 := p117.lift 2
  have p119 := p98.sub p118 (by decide +kernel)
  refine p119.yes (m:=60) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree8 : Tree 3 :=
  (.fork 1 0x1e78 (.leaf 0xf4c) (.leaf 0))

theorem pass8 : tree8.run (check cell8) ![(0x8ae,0xb2a),(0,0x3cf0),(0,0xfa00)] = true := by
  decide +kernel

theorem result8 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0x8ae,0xb2a),(0,0x3cf0),(0,0xfa00)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ rebate δ z T p :=
  verify cell8 rebate cell8_ok _ pass8 hx sp


def cell0 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 575
  let a0 := IntWord.aff b 13 (B 1).1 (B 1).2
  let a1 := IntWord.const 21
  let a2 := a1.times a0
  let a3 := a2.times a0
  let a4 := a0.times (IntWord.const 0x2625a0)
  let a5 := a4.bump b 13
  let a6 := a5.plus a3
  let a7 := IntWord.const 1
  let a8 := IntWord.aff b 221 (B 0).1 (B 0).2
  let a9 := a7.times (IntWord.const 0x186a0)
  let a10 := a9.bump b 221
  let a11 := a10.minus a8
  let a12 := IntWord.const 2
  let a13 := a12.times a0
  let a14 := a7.times (IntWord.const 0x7a120)
  let a15 := a14.bump b 13
  let a16 := a15.minus a13
  let a17 := a11.times a16
  let a18 := a17.times a17
  let a19 := a6.times a18
  let a20 := IntWord.const 17
  let a21 := a20.times a0
  let a22 := a21.times a0
  let a23 := IntWord.const 113
  let a24 := a23.times a8
  let a25 := a24.times a0
  let a26 := a22.times (IntWord.const 2)
  let a27 := a26.bump b 221
  let a28 := a25.bump b 13
  let a29 := a27.plus a28
  let a30 := IntWord.const 21
  let a31 := a30.times a8
  let a32 := a31.times (IntWord.const 0x2710)
  let a33 := a32.bump b 13
  let a34 := a33.bump b 13
  let a35 := a29.plus a34
  let a36 := a17.times a35
  let a37 := IntWord.const 21
  let a38 := IntWord.const 1
  let a39 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a40 := a38.times a39
  let a41 := a37.times (IntWord.const 0x2710)
  let a42 := a41.bump b 1
  let a43 := a42.minus a40
  let a44 := IntWord.const 39
  let a45 := a44.times a0
  let a46 := a43.times (IntWord.const 20)
  let a47 := a46.bump b 13
  let a48 := a45.bump b 1
  let a49 := a47.minus a48
  let a50 := a49.times a8
  let a51 := IntWord.const 2
  let a52 := a51.times (IntWord.const 0x186a0)
  let a53 := a52.bump b 1
  let a54 := a53.plus a39
  let a55 := a9.bump b 13
  let a56 := a55.plus a0
  let a57 := a54.times a56
  let a58 := a50.times a57
  let a59 := a58.times a39
  let a60 := a36.times (IntWord.const 0x4e20)
  let a61 := a60.bump b 1
  let a62 := a61.bump b 1
  let a63 := a62.bump b 1
  let a64 := a59.bump b 221
  let a65 := a64.bump b 13
  let a66 := a63.plus a65
  let a67 := a17.times (IntWord.const 0x470de4df820000)
  let a68 := a67.bump b 221
  let a69 := a68.bump b 13
  let a70 := a69.bump b 13
  let a71 := a70.bump b 1
  let a72 := a71.bump b 1
  let a73 := a72.bump b 1
  let a74 := a73.minus a66
  let a75 := a0.times a74
  let a76 := a75.times a17
  let a77 := a19.times (IntWord.const 0x1dcd65000)
  let a78 := a77.bump b 221
  let a79 := a78.bump b 13
  let a80 := a79.bump b 1
  let a81 := a80.bump b 1
  let a82 := a81.bump b 1
  let a83 := a82.plus a76
  let a84 := IntWord.const 29
  let a85 := a84.times a75
  let a86 := a85.times a75
  let a87 := a83.times (IntWord.const 0x43c33c1937564800000)
  let a88 := a87.bump b 221
  let a89 := a88.bump b 13
  let a90 := a89.bump b 13
  let a91 := a90.bump b 13
  let a92 := a91.bump b 1
  let a93 := a92.bump b 1
  let a94 := a93.bump b 1
  let a95 := a94.minus a86
  let a96 := IntWord.const 531
  let a97 := a8.times a96
  let a98 := a97.times a18
  let a99 := IntWord.const 141
  let a100 := IntWord.const 29
  let a101 := a100.times a8
  let a102 := a99.times (IntWord.const 0x7d0)
  let a103 := a102.bump b 221
  let a104 := a103.plus a101
  let a105 := IntWord.const percent
  let a106 := IntWord.const 1
  let a107 := a105.times a106
  let a108 := IntWord.const 3
  let a109 := a107.times a108
  let a110 := a109.times a0
  let a111 := a110.times a8
  let a112 := a9.minus a107
  let a113 := a0.times a0
  let a114 := IntWord.const 111
  let a115 := a114.times a39
  let a116 := a7.times (IntWord.const 0x4c4b40)
  let a117 := a116.bump b 1
  let a118 := a117.minus a115
  let a119 := a8.times a118
  let a120 := a119.times a0
  let a121 := a113.times (IntWord.const 0x4c4b40)
  let a122 := a121.bump b 221
  let a123 := a122.bump b 1
  let a124 := a120.bump b 13
  let a125 := a123.plus a124
  let a126 := a112.times a125
  let a127 := a111.times (IntWord.const 0x4c4b40)
  let a128 := a127.bump b 13
  let a129 := a128.bump b 1
  let a130 := a129.plus a126
  let a131 := a51.times a130
  let a132 := a131.times a18
  let a133 := a8.times a95
  let a134 := a132.times (IntWord.const 0x295be96e640669720000000)
  let a135 := a134.bump b 221
  let a136 := a135.bump b 221
  let a137 := a136.bump b 13
  let a138 := a137.bump b 13
  let a139 := a138.bump b 13
  let a140 := a139.bump b 13
  let a141 := a140.bump b 1
  let a142 := a141.bump b 1
  let a143 := a142.bump b 1
  let a144 := a143.bump b 1
  let a145 := a144.bump b 1
  let a146 := a145.minus a133
  let a147 := a104.times a146
  let a148 := a98.times (IntWord.const 0x701a97b150cf18376a85901bd69000000000000)
  let a149 := a148.bump b 221
  let a150 := a149.bump b 221
  let a151 := a150.bump b 221
  let a152 := a151.bump b 13
  let a153 := a152.bump b 13
  let a154 := a153.bump b 13
  let a155 := a154.bump b 13
  let a156 := a155.bump b 13
  let a157 := a156.bump b 13
  let a158 := a157.bump b 1
  let a159 := a158.bump b 1
  let a160 := a159.bump b 1
  let a161 := a160.bump b 1
  let a162 := a161.bump b 1
  let a163 := a162.bump b 1
  let a164 := a163.plus a147
  let a165 := IntWord.const 17
  let a166 := a8.times a165
  let a167 := a39.times a17
  let a168 := IntWord.const 0
  let a169 := a168.times (IntWord.const 0x4ee2d6d415b85acef8100000000)
  let a170 := a169.bump b 221
  let a171 := a170.bump b 221
  let a172 := a171.bump b 13
  let a173 := a172.bump b 13
  let a174 := a173.bump b 13
  let a175 := a174.bump b 13
  let a176 := a175.bump b 1
  let a177 := a176.bump b 1
  let a178 := a177.bump b 1
  let a179 := a178.minus a75
  let a180 := a167.times (IntWord.const 0x470de4df820000)
  let a181 := a180.bump b 221
  let a182 := a181.bump b 13
  let a183 := a182.bump b 13
  let a184 := a183.bump b 13
  let a185 := a184.bump b 1
  let a186 := a185.bump b 1
  let a187 := a186.minus a179
  let a188 := a166.times a187
  let a189 := a188.times a17
  let a190 := a189.times (IntWord.const 0x33b2e3c9fd0803ce8000000)
  let a191 := a190.bump b 221
  let a192 := a191.bump b 221
  let a193 := a192.bump b 13
  let a194 := a193.bump b 13
  let a195 := a194.bump b 13
  let a196 := a195.bump b 1
  let a197 := a196.bump b 1
  let a198 := a197.bump b 1
  let a199 := a164.plus a198
  let a200 := a95.times a199
  let a201 := a179.times a18
  let a202 := IntWord.const 26
  let a203 := a202.times a8
  let a204 := a51.times (IntWord.const 0x2625a0)
  let a205 := a204.bump b 221
  let a206 := a205.plus a203
  let a207 := a8.times a206
  let a208 := a207.times a17
  let a209 := a165.times a130
  let a210 := a209.times a17
  let a211 := a208.times (IntWord.const 0x2e90edd000)
  let a212 := a211.bump b 13
  let a213 := a212.bump b 13
  let a214 := a213.bump b 1
  let a215 := a210.bump b 221
  let a216 := a214.plus a215
  let a217 := a51.times a39
  let a218 := a217.times a17
  let a219 := a218.times (IntWord.const 0x470de4df820000)
  let a220 := a219.bump b 221
  let a221 := a220.bump b 13
  let a222 := a221.bump b 13
  let a223 := a222.bump b 13
  let a224 := a223.bump b 1
  let a225 := a224.bump b 1
  let a226 := a225.minus a179
  let a227 := a8.times a226
  let a228 := a216.times (IntWord.const 0xfa0)
  let a229 := a228.bump b 13
  let a230 := a229.bump b 1
  let a231 := a230.bump b 1
  let a232 := a231.plus a227
  let a233 := a201.times a232
  let a234 := a233.times (IntWord.const 0x88d8762bf324cd0fa5880a69fb6ac8000000000000)
  let a235 := a234.bump b 221
  let a236 := a235.bump b 221
  let a237 := a236.bump b 221
  let a238 := a237.bump b 13
  let a239 := a238.bump b 13
  let a240 := a239.bump b 13
  let a241 := a240.bump b 13
  let a242 := a241.bump b 13
  let a243 := a242.bump b 13
  let a244 := a243.bump b 1
  let a245 := a244.bump b 1
  let a246 := a245.bump b 1
  let a247 := a246.bump b 1
  let a248 := a247.bump b 1
  let a249 := a248.bump b 1
  let a250 := a200.plus a249
  let a251 := a0.times a17
  let a252 := a251.times (IntWord.const 0x470de4df820000)
  let a253 := a252.bump b 221
  let a254 := a253.bump b 13
  let a255 := a254.bump b 13
  let a256 := a255.bump b 1
  let a257 := a256.bump b 1
  let a258 := a257.bump b 1
  let a259 := a75.minus a258
  let a260 := a18.times a17
  let a261 := a259.times a260
  let a262 := a261.times (IntWord.const 0x586f329c466456d41d92d2afa194a5e5ddd697c5c65440000000000000000000)
  let a263 := a262.bump b 221
  let a264 := a263.bump b 221
  let a265 := a264.bump b 221
  let a266 := a265.bump b 221
  let a267 := a266.bump b 221
  let a268 := a267.bump b 13
  let a269 := a268.bump b 13
  let a270 := a269.bump b 13
  let a271 := a270.bump b 13
  let a272 := a271.bump b 13
  let a273 := a272.bump b 13
  let a274 := a273.bump b 13
  let a275 := a274.bump b 13
  let a276 := a275.bump b 13
  let a277 := a276.bump b 1
  let a278 := a277.bump b 1
  let a279 := a278.bump b 1
  let a280 := a279.bump b 1
  let a281 := a280.bump b 1
  let a282 := a281.bump b 1
  let a283 := a282.bump b 1
  let a284 := a283.bump b 1
  let a285 := a284.bump b 1
  let a286 := a250.plus a285
  let a287 := IntWord.const levy
  let a288 := a287.times a106
  let a289 := IntWord.const 251
  let a290 := IntWord.const 157
  let a291 := a290.times a39
  let a292 := a289.times (IntWord.const 0x9c40)
  let a293 := a292.bump b 1
  let a294 := a293.minus a291
  let a295 := a8.times a294
  let a296 := a295.times (IntWord.const 0xc350)
  let a297 := a296.bump b 13
  let a298 := a297.bump b 13
  let a299 := a298.minus a125
  let a300 := a288.times a299
  let a301 := a300.times (IntWord.const 0x9e9f11c4014dda7e2867e7fddcdd9afa33009545e9f00a0c32a88ab27dd3592c10136800000000000000000000000000000)
  let a302 := a301.bump b 221
  let a303 := a302.bump b 221
  let a304 := a303.bump b 221
  let a305 := a304.bump b 221
  let a306 := a305.bump b 221
  let a307 := a306.bump b 221
  let a308 := a307.bump b 221
  let a309 := a308.bump b 221
  let a310 := a309.bump b 221
  let a311 := a310.bump b 13
  let a312 := a311.bump b 13
  let a313 := a312.bump b 13
  let a314 := a313.bump b 13
  let a315 := a314.bump b 13
  let a316 := a315.bump b 13
  let a317 := a316.bump b 13
  let a318 := a317.bump b 13
  let a319 := a318.bump b 13
  let a320 := a319.bump b 13
  let a321 := a320.bump b 13
  let a322 := a321.bump b 13
  let a323 := a322.bump b 13
  let a324 := a323.bump b 13
  let a325 := a324.bump b 1
  let a326 := a325.bump b 1
  let a327 := a326.bump b 1
  let a328 := a327.bump b 1
  let a329 := a328.bump b 1
  let a330 := a329.bump b 1
  let a331 := a330.bump b 1
  let a332 := a331.bump b 1
  let a333 := a332.bump b 1
  let a334 := a333.bump b 1
  let a335 := a334.bump b 1
  let a336 := a286.minus a335
  IntWord.pass b 0x97f a336

lemma cell0_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell0 percent levy) (fun u => 0 ≤ case0 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case0,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![221,13,1]
  let b := 575
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 21 25 0.84 (by norm_num)
  have p2 := p1.mul p0
  have p3 := p2.mul p0
  have p4 := p0.scale 0x2625a0
  have p5 := p4.lift 1
  have p6 := p5.add p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p8 := hr 0
  have p9 := p7.scale 0x186a0
  have p10 := p9.lift 0
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p0
  have p14 := p7.scale 0x7a120
  have p15 := p14.lift 1
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p11.mul p16
  have p18 := p17.mul p17
  have p19 := p6.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p21.mul p0
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 113 100 1.13 (by norm_num)
  have p24 := p23.mul p8
  have p25 := p24.mul p0
  have p26 := p22.scale 2
  have p27 := p26.lift 0
  have p28 := p25.lift 1
  have p29 := p27.add p28 (by decide +kernel)
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 21 1000 0.021 (by norm_num)
  have p31 := p30.mul p8
  have p32 := p31.scale 0x2710
  have p33 := p32.lift 1
  have p34 := p33.lift 1
  have p35 := p29.add p34 (by decide +kernel)
  have p36 := p17.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 21 50 0.42 (by norm_num)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) 1 5 0.2 (by norm_num)
  have p39 := hr 2
  have p40 := p38.mul p39
  have p41 := p37.scale 0x2710
  have p42 := p41.lift 2
  have p43 := p42.sub p40 (by decide +kernel)
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 39 100 0.39 (by norm_num)
  have p45 := p44.mul p0
  have p46 := p43.scale 20
  have p47 := p46.lift 1
  have p48 := p45.lift 2
  have p49 := p47.sub p48 (by decide +kernel)
  have p50 := p49.mul p8
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p52 := p51.scale 0x186a0
  have p53 := p52.lift 2
  have p54 := p53.add p39 (by decide +kernel)
  have p55 := p9.lift 1
  have p56 := p55.add p0 (by decide +kernel)
  have p57 := p54.mul p56
  have p58 := p50.mul p57
  have p59 := p58.mul p39
  have p60 := p36.scale 0x4e20
  have p61 := p60.lift 2
  have p62 := p61.lift 2
  have p63 := p62.lift 2
  have p64 := p59.lift 0
  have p65 := p64.lift 1
  have p66 := p63.add p65 (by decide +kernel)
  have p67 := p17.scale 0x470de4df820000
  have p68 := p67.lift 0
  have p69 := p68.lift 1
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.lift 2
  have p73 := p72.lift 2
  have p74 := p73.sub p66 (by decide +kernel)
  have p75 := p0.mul p74
  have p76 := p75.mul p17
  have p77 := p19.scale 0x1dcd65000
  have p78 := p77.lift 0
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p80.lift 2
  have p82 := p81.lift 2
  have p83 := p82.add p76 (by decide +kernel)
  have p84 := QR.atom (x:=t) (s:=s) (b:=b) 29 10 2.9 (by norm_num)
  have p85 := p84.mul p75
  have p86 := p85.mul p75
  have p87 := p83.scale 0x43c33c1937564800000
  have p88 := p87.lift 0
  have p89 := p88.lift 1
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 2
  have p95 := p94.sub p86 (by decide +kernel)
  have p96 := QR.atom (x:=t) (s:=s) (b:=b) 531 500 1.062 (by norm_num)
  have p97 := p8.mul p96
  have p98 := p97.mul p18
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 141 250 0.564 (by norm_num)
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 29 5 5.8 (by norm_num)
  have p101 := p100.mul p8
  have p102 := p99.scale 0x7d0
  have p103 := p102.lift 0
  have p104 := p103.add p101 (by decide +kernel)
  have p105 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p106 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p107 := p105.mul p106
  have p108 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p109 := p107.mul p108
  have p110 := p109.mul p0
  have p111 := p110.mul p8
  have p112 := p9.sub p107 (by decide +kernel)
  have p113 := p0.mul p0
  have p114 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p115 := p114.mul p39
  have p116 := p7.scale 0x4c4b40
  have p117 := p116.lift 2
  have p118 := p117.sub p115 (by decide +kernel)
  have p119 := p8.mul p118
  have p120 := p119.mul p0
  have p121 := p113.scale 0x4c4b40
  have p122 := p121.lift 0
  have p123 := p122.lift 2
  have p124 := p120.lift 1
  have p125 := p123.add p124 (by decide +kernel)
  have p126 := p112.mul p125
  have p127 := p111.scale 0x4c4b40
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.add p126 (by decide +kernel)
  have p131 := p51.mul p130
  have p132 := p131.mul p18
  have p133 := p8.mul p95
  have p134 := p132.scale 0x295be96e640669720000000
  have p135 := p134.lift 0
  have p136 := p135.lift 0
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p138.lift 1
  have p140 := p139.lift 1
  have p141 := p140.lift 2
  have p142 := p141.lift 2
  have p143 := p142.lift 2
  have p144 := p143.lift 2
  have p145 := p144.lift 2
  have p146 := p145.sub p133 (by decide +kernel)
  have p147 := p104.mul p146
  have p148 := p98.scale 0x701a97b150cf18376a85901bd69000000000000
  have p149 := p148.lift 0
  have p150 := p149.lift 0
  have p151 := p150.lift 0
  have p152 := p151.lift 1
  have p153 := p152.lift 1
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 1
  have p157 := p156.lift 1
  have p158 := p157.lift 2
  have p159 := p158.lift 2
  have p160 := p159.lift 2
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.lift 2
  have p164 := p163.add p147 (by decide +kernel)
  have p165 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p166 := p8.mul p165
  have p167 := p39.mul p17
  have p168 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p169 := p168.scale 0x4ee2d6d415b85acef8100000000
  have p170 := p169.lift 0
  have p171 := p170.lift 0
  have p172 := p171.lift 1
  have p173 := p172.lift 1
  have p174 := p173.lift 1
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p176.lift 2
  have p178 := p177.lift 2
  have p179 := p178.sub p75 (by decide +kernel)
  have p180 := p167.scale 0x470de4df820000
  have p181 := p180.lift 0
  have p182 := p181.lift 1
  have p183 := p182.lift 1
  have p184 := p183.lift 1
  have p185 := p184.lift 2
  have p186 := p185.lift 2
  have p187 := p186.sub p179 (by decide +kernel)
  have p188 := p166.mul p187
  have p189 := p188.mul p17
  have p190 := p189.scale 0x33b2e3c9fd0803ce8000000
  have p191 := p190.lift 0
  have p192 := p191.lift 0
  have p193 := p192.lift 1
  have p194 := p193.lift 1
  have p195 := p194.lift 1
  have p196 := p195.lift 2
  have p197 := p196.lift 2
  have p198 := p197.lift 2
  have p199 := p164.add p198 (by decide +kernel)
  have p200 := p95.mul p199
  have p201 := p179.mul p18
  have p202 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p203 := p202.mul p8
  have p204 := p51.scale 0x2625a0
  have p205 := p204.lift 0
  have p206 := p205.add p203 (by decide +kernel)
  have p207 := p8.mul p206
  have p208 := p207.mul p17
  have p209 := p165.mul p130
  have p210 := p209.mul p17
  have p211 := p208.scale 0x2e90edd000
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p210.lift 0
  have p216 := p214.add p215 (by decide +kernel)
  have p217 := p51.mul p39
  have p218 := p217.mul p17
  have p219 := p218.scale 0x470de4df820000
  have p220 := p219.lift 0
  have p221 := p220.lift 1
  have p222 := p221.lift 1
  have p223 := p222.lift 1
  have p224 := p223.lift 2
  have p225 := p224.lift 2
  have p226 := p225.sub p179 (by decide +kernel)
  have p227 := p8.mul p226
  have p228 := p216.scale 0xfa0
  have p229 := p228.lift 1
  have p230 := p229.lift 2
  have p231 := p230.lift 2
  have p232 := p231.add p227 (by decide +kernel)
  have p233 := p201.mul p232
  have p234 := p233.scale 0x88d8762bf324cd0fa5880a69fb6ac8000000000000
  have p235 := p234.lift 0
  have p236 := p235.lift 0
  have p237 := p236.lift 0
  have p238 := p237.lift 1
  have p239 := p238.lift 1
  have p240 := p239.lift 1
  have p241 := p240.lift 1
  have p242 := p241.lift 1
  have p243 := p242.lift 1
  have p244 := p243.lift 2
  have p245 := p244.lift 2
  have p246 := p245.lift 2
  have p247 := p246.lift 2
  have p248 := p247.lift 2
  have p249 := p248.lift 2
  have p250 := p200.add p249 (by decide +kernel)
  have p251 := p0.mul p17
  have p252 := p251.scale 0x470de4df820000
  have p253 := p252.lift 0
  have p254 := p253.lift 1
  have p255 := p254.lift 1
  have p256 := p255.lift 2
  have p257 := p256.lift 2
  have p258 := p257.lift 2
  have p259 := p75.sub p258 (by decide +kernel)
  have p260 := p18.mul p17
  have p261 := p259.mul p260
  have p262 := p261.scale 0x586f329c466456d41d92d2afa194a5e5ddd697c5c65440000000000000000000
  have p263 := p262.lift 0
  have p264 := p263.lift 0
  have p265 := p264.lift 0
  have p266 := p265.lift 0
  have p267 := p266.lift 0
  have p268 := p267.lift 1
  have p269 := p268.lift 1
  have p270 := p269.lift 1
  have p271 := p270.lift 1
  have p272 := p271.lift 1
  have p273 := p272.lift 1
  have p274 := p273.lift 1
  have p275 := p274.lift 1
  have p276 := p275.lift 1
  have p277 := p276.lift 2
  have p278 := p277.lift 2
  have p279 := p278.lift 2
  have p280 := p279.lift 2
  have p281 := p280.lift 2
  have p282 := p281.lift 2
  have p283 := p282.lift 2
  have p284 := p283.lift 2
  have p285 := p284.lift 2
  have p286 := p250.add p285 (by decide +kernel)
  have p287 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p288 := p287.mul p106
  have p289 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p290 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p291 := p290.mul p39
  have p292 := p289.scale 0x9c40
  have p293 := p292.lift 2
  have p294 := p293.sub p291 (by decide +kernel)
  have p295 := p8.mul p294
  have p296 := p295.scale 0xc350
  have p297 := p296.lift 1
  have p298 := p297.lift 1
  have p299 := p298.sub p125 (by decide +kernel)
  have p300 := p288.mul p299
  have p301 := p300.scale 0x9e9f11c4014dda7e2867e7fddcdd9afa33009545e9f00a0c32a88ab27dd3592c10136800000000000000000000000000000
  have p302 := p301.lift 0
  have p303 := p302.lift 0
  have p304 := p303.lift 0
  have p305 := p304.lift 0
  have p306 := p305.lift 0
  have p307 := p306.lift 0
  have p308 := p307.lift 0
  have p309 := p308.lift 0
  have p310 := p309.lift 0
  have p311 := p310.lift 1
  have p312 := p311.lift 1
  have p313 := p312.lift 1
  have p314 := p313.lift 1
  have p315 := p314.lift 1
  have p316 := p315.lift 1
  have p317 := p316.lift 1
  have p318 := p317.lift 1
  have p319 := p318.lift 1
  have p320 := p319.lift 1
  have p321 := p320.lift 1
  have p322 := p321.lift 1
  have p323 := p322.lift 1
  have p324 := p323.lift 1
  have p325 := p324.lift 2
  have p326 := p325.lift 2
  have p327 := p326.lift 2
  have p328 := p327.lift 2
  have p329 := p328.lift 2
  have p330 := p329.lift 2
  have p331 := p330.lift 2
  have p332 := p331.lift 2
  have p333 := p332.lift 2
  have p334 := p333.lift 2
  have p335 := p334.lift 2
  have p336 := p286.sub p335 (by decide +kernel)
  refine p336.yes (m:=0x97f) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=221) rfl ?_
  refine Grid.next (n:=13) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree0 : Tree 3 :=
  (.fork 1 0x1e78 (.leaf 0) (.fork 1 0x2db4 (.leaf 0) (.fork 1 0x3552 (.leaf 0x15d6e05) (.leaf 0x473d7cb))))

theorem pass0 : tree0.run (check cell0) ![(0x8ae,0xb2a),(0,0x3cf0),(0,0xfa00)] = true := by
  decide +kernel

theorem result0 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0x8ae,0xb2a),(0,0x3cf0),(0,0xfa00)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case0 δ z T p :=
  verify cell0 case0 cell0_ok _ pass0 hx sp


def cell1 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 575
  let a0 := IntWord.aff b 13 (B 1).1 (B 1).2
  let a1 := IntWord.const 21
  let a2 := a1.times a0
  let a3 := a2.times a0
  let a4 := a0.times (IntWord.const 0x2625a0)
  let a5 := a4.bump b 13
  let a6 := a5.plus a3
  let a7 := IntWord.const 1
  let a8 := IntWord.aff b 221 (B 0).1 (B 0).2
  let a9 := a7.times (IntWord.const 0x186a0)
  let a10 := a9.bump b 221
  let a11 := a10.minus a8
  let a12 := IntWord.const 2
  let a13 := a12.times a0
  let a14 := a7.times (IntWord.const 0x7a120)
  let a15 := a14.bump b 13
  let a16 := a15.minus a13
  let a17 := a11.times a16
  let a18 := a17.times a17
  let a19 := a6.times a18
  let a20 := IntWord.const 17
  let a21 := a20.times a0
  let a22 := a21.times a0
  let a23 := IntWord.const 113
  let a24 := a23.times a8
  let a25 := a24.times a0
  let a26 := a22.times (IntWord.const 2)
  let a27 := a26.bump b 221
  let a28 := a25.bump b 13
  let a29 := a27.plus a28
  let a30 := IntWord.const 21
  let a31 := a30.times a8
  let a32 := a31.times (IntWord.const 0x2710)
  let a33 := a32.bump b 13
  let a34 := a33.bump b 13
  let a35 := a29.plus a34
  let a36 := a17.times a35
  let a37 := IntWord.const 21
  let a38 := IntWord.const 1
  let a39 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a40 := a38.times a39
  let a41 := a37.times (IntWord.const 0x2710)
  let a42 := a41.bump b 1
  let a43 := a42.minus a40
  let a44 := IntWord.const 39
  let a45 := a44.times a0
  let a46 := a43.times (IntWord.const 20)
  let a47 := a46.bump b 13
  let a48 := a45.bump b 1
  let a49 := a47.minus a48
  let a50 := a49.times a8
  let a51 := IntWord.const 2
  let a52 := a51.times (IntWord.const 0x186a0)
  let a53 := a52.bump b 1
  let a54 := a53.plus a39
  let a55 := a9.bump b 13
  let a56 := a55.plus a0
  let a57 := a54.times a56
  let a58 := a50.times a57
  let a59 := a58.times a39
  let a60 := a36.times (IntWord.const 0x4e20)
  let a61 := a60.bump b 1
  let a62 := a61.bump b 1
  let a63 := a62.bump b 1
  let a64 := a59.bump b 221
  let a65 := a64.bump b 13
  let a66 := a63.plus a65
  let a67 := a17.times (IntWord.const 0x470de4df820000)
  let a68 := a67.bump b 221
  let a69 := a68.bump b 13
  let a70 := a69.bump b 13
  let a71 := a70.bump b 1
  let a72 := a71.bump b 1
  let a73 := a72.bump b 1
  let a74 := a73.minus a66
  let a75 := a0.times a74
  let a76 := a8.times a57
  let a77 := a76.times a39
  let a78 := a77.times (IntWord.const 0xe8d4a51000)
  let a79 := a78.bump b 221
  let a80 := a79.bump b 13
  let a81 := a80.bump b 13
  let a82 := a81.bump b 13
  let a83 := a82.bump b 1
  let a84 := a75.minus a83
  let a85 := a84.times a17
  let a86 := a19.times (IntWord.const 0x1dcd65000)
  let a87 := a86.bump b 221
  let a88 := a87.bump b 13
  let a89 := a88.bump b 1
  let a90 := a89.bump b 1
  let a91 := a90.bump b 1
  let a92 := a91.plus a85
  let a93 := IntWord.const 29
  let a94 := a93.times a84
  let a95 := a94.times a84
  let a96 := a92.times (IntWord.const 0x43c33c1937564800000)
  let a97 := a96.bump b 221
  let a98 := a97.bump b 13
  let a99 := a98.bump b 13
  let a100 := a99.bump b 13
  let a101 := a100.bump b 1
  let a102 := a101.bump b 1
  let a103 := a102.bump b 1
  let a104 := a103.minus a95
  let a105 := IntWord.const 531
  let a106 := a8.times a105
  let a107 := a106.times a18
  let a108 := IntWord.const 141
  let a109 := IntWord.const 29
  let a110 := a109.times a8
  let a111 := a108.times (IntWord.const 0x7d0)
  let a112 := a111.bump b 221
  let a113 := a112.plus a110
  let a114 := IntWord.const percent
  let a115 := IntWord.const 1
  let a116 := a114.times a115
  let a117 := IntWord.const 3
  let a118 := a116.times a117
  let a119 := a118.times a0
  let a120 := a119.times a8
  let a121 := a9.minus a116
  let a122 := a0.times a0
  let a123 := IntWord.const 111
  let a124 := a123.times a39
  let a125 := a7.times (IntWord.const 0x4c4b40)
  let a126 := a125.bump b 1
  let a127 := a126.minus a124
  let a128 := a8.times a127
  let a129 := a128.times a0
  let a130 := a122.times (IntWord.const 0x4c4b40)
  let a131 := a130.bump b 221
  let a132 := a131.bump b 1
  let a133 := a129.bump b 13
  let a134 := a132.plus a133
  let a135 := a121.times a134
  let a136 := a120.times (IntWord.const 0x4c4b40)
  let a137 := a136.bump b 13
  let a138 := a137.bump b 1
  let a139 := a138.plus a135
  let a140 := a51.times a139
  let a141 := a140.times a18
  let a142 := a8.times a104
  let a143 := a141.times (IntWord.const 0x295be96e640669720000000)
  let a144 := a143.bump b 221
  let a145 := a144.bump b 221
  let a146 := a145.bump b 13
  let a147 := a146.bump b 13
  let a148 := a147.bump b 13
  let a149 := a148.bump b 13
  let a150 := a149.bump b 1
  let a151 := a150.bump b 1
  let a152 := a151.bump b 1
  let a153 := a152.bump b 1
  let a154 := a153.bump b 1
  let a155 := a154.minus a142
  let a156 := a113.times a155
  let a157 := a107.times (IntWord.const 0x701a97b150cf18376a85901bd69000000000000)
  let a158 := a157.bump b 221
  let a159 := a158.bump b 221
  let a160 := a159.bump b 221
  let a161 := a160.bump b 13
  let a162 := a161.bump b 13
  let a163 := a162.bump b 13
  let a164 := a163.bump b 13
  let a165 := a164.bump b 13
  let a166 := a165.bump b 13
  let a167 := a166.bump b 1
  let a168 := a167.bump b 1
  let a169 := a168.bump b 1
  let a170 := a169.bump b 1
  let a171 := a170.bump b 1
  let a172 := a171.bump b 1
  let a173 := a172.plus a156
  let a174 := IntWord.const 17
  let a175 := a8.times a174
  let a176 := a39.times a17
  let a177 := a176.times (IntWord.const 0x470de4df820000)
  let a178 := a177.bump b 221
  let a179 := a178.bump b 13
  let a180 := a179.bump b 13
  let a181 := a180.bump b 13
  let a182 := a181.bump b 1
  let a183 := a182.bump b 1
  let a184 := a183.minus a84
  let a185 := a183.minus a184
  let a186 := a175.times a185
  let a187 := a186.times a17
  let a188 := a187.times (IntWord.const 0x33b2e3c9fd0803ce8000000)
  let a189 := a188.bump b 221
  let a190 := a189.bump b 221
  let a191 := a190.bump b 13
  let a192 := a191.bump b 13
  let a193 := a192.bump b 13
  let a194 := a193.bump b 1
  let a195 := a194.bump b 1
  let a196 := a195.bump b 1
  let a197 := a173.plus a196
  let a198 := a104.times a197
  let a199 := a184.times a18
  let a200 := IntWord.const 26
  let a201 := a200.times a8
  let a202 := a51.times (IntWord.const 0x2625a0)
  let a203 := a202.bump b 221
  let a204 := a203.plus a201
  let a205 := a8.times a204
  let a206 := a205.times a17
  let a207 := a174.times a139
  let a208 := a207.times a17
  let a209 := a206.times (IntWord.const 0x2e90edd000)
  let a210 := a209.bump b 13
  let a211 := a210.bump b 13
  let a212 := a211.bump b 1
  let a213 := a208.bump b 221
  let a214 := a212.plus a213
  let a215 := a51.times a39
  let a216 := a215.times a17
  let a217 := a216.times (IntWord.const 0x470de4df820000)
  let a218 := a217.bump b 221
  let a219 := a218.bump b 13
  let a220 := a219.bump b 13
  let a221 := a220.bump b 13
  let a222 := a221.bump b 1
  let a223 := a222.bump b 1
  let a224 := a223.minus a184
  let a225 := a8.times a224
  let a226 := a214.times (IntWord.const 0xfa0)
  let a227 := a226.bump b 13
  let a228 := a227.bump b 1
  let a229 := a228.bump b 1
  let a230 := a229.plus a225
  let a231 := a199.times a230
  let a232 := a231.times (IntWord.const 0x88d8762bf324cd0fa5880a69fb6ac8000000000000)
  let a233 := a232.bump b 221
  let a234 := a233.bump b 221
  let a235 := a234.bump b 221
  let a236 := a235.bump b 13
  let a237 := a236.bump b 13
  let a238 := a237.bump b 13
  let a239 := a238.bump b 13
  let a240 := a239.bump b 13
  let a241 := a240.bump b 13
  let a242 := a241.bump b 1
  let a243 := a242.bump b 1
  let a244 := a243.bump b 1
  let a245 := a244.bump b 1
  let a246 := a245.bump b 1
  let a247 := a246.bump b 1
  let a248 := a198.plus a247
  let a249 := a0.times a17
  let a250 := a249.times (IntWord.const 0x470de4df820000)
  let a251 := a250.bump b 221
  let a252 := a251.bump b 13
  let a253 := a252.bump b 13
  let a254 := a253.bump b 1
  let a255 := a254.bump b 1
  let a256 := a255.bump b 1
  let a257 := a84.minus a256
  let a258 := a18.times a17
  let a259 := a257.times a258
  let a260 := a259.times (IntWord.const 0x586f329c466456d41d92d2afa194a5e5ddd697c5c65440000000000000000000)
  let a261 := a260.bump b 221
  let a262 := a261.bump b 221
  let a263 := a262.bump b 221
  let a264 := a263.bump b 221
  let a265 := a264.bump b 221
  let a266 := a265.bump b 13
  let a267 := a266.bump b 13
  let a268 := a267.bump b 13
  let a269 := a268.bump b 13
  let a270 := a269.bump b 13
  let a271 := a270.bump b 13
  let a272 := a271.bump b 13
  let a273 := a272.bump b 13
  let a274 := a273.bump b 13
  let a275 := a274.bump b 1
  let a276 := a275.bump b 1
  let a277 := a276.bump b 1
  let a278 := a277.bump b 1
  let a279 := a278.bump b 1
  let a280 := a279.bump b 1
  let a281 := a280.bump b 1
  let a282 := a281.bump b 1
  let a283 := a282.bump b 1
  let a284 := a248.plus a283
  let a285 := IntWord.const levy
  let a286 := a285.times a115
  let a287 := IntWord.const 251
  let a288 := IntWord.const 157
  let a289 := a288.times a39
  let a290 := a287.times (IntWord.const 0x9c40)
  let a291 := a290.bump b 1
  let a292 := a291.minus a289
  let a293 := a8.times a292
  let a294 := a293.times (IntWord.const 0xc350)
  let a295 := a294.bump b 13
  let a296 := a295.bump b 13
  let a297 := a296.minus a134
  let a298 := a286.times a297
  let a299 := a298.times (IntWord.const 0x9e9f11c4014dda7e2867e7fddcdd9afa33009545e9f00a0c32a88ab27dd3592c10136800000000000000000000000000000)
  let a300 := a299.bump b 221
  let a301 := a300.bump b 221
  let a302 := a301.bump b 221
  let a303 := a302.bump b 221
  let a304 := a303.bump b 221
  let a305 := a304.bump b 221
  let a306 := a305.bump b 221
  let a307 := a306.bump b 221
  let a308 := a307.bump b 221
  let a309 := a308.bump b 13
  let a310 := a309.bump b 13
  let a311 := a310.bump b 13
  let a312 := a311.bump b 13
  let a313 := a312.bump b 13
  let a314 := a313.bump b 13
  let a315 := a314.bump b 13
  let a316 := a315.bump b 13
  let a317 := a316.bump b 13
  let a318 := a317.bump b 13
  let a319 := a318.bump b 13
  let a320 := a319.bump b 13
  let a321 := a320.bump b 13
  let a322 := a321.bump b 13
  let a323 := a322.bump b 1
  let a324 := a323.bump b 1
  let a325 := a324.bump b 1
  let a326 := a325.bump b 1
  let a327 := a326.bump b 1
  let a328 := a327.bump b 1
  let a329 := a328.bump b 1
  let a330 := a329.bump b 1
  let a331 := a330.bump b 1
  let a332 := a331.bump b 1
  let a333 := a332.bump b 1
  let a334 := a284.minus a333
  IntWord.pass b 0x97f a334

lemma cell1_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell1 percent levy) (fun u => 0 ≤ case1 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case1,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![221,13,1]
  let b := 575
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 21 25 0.84 (by norm_num)
  have p2 := p1.mul p0
  have p3 := p2.mul p0
  have p4 := p0.scale 0x2625a0
  have p5 := p4.lift 1
  have p6 := p5.add p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p8 := hr 0
  have p9 := p7.scale 0x186a0
  have p10 := p9.lift 0
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p0
  have p14 := p7.scale 0x7a120
  have p15 := p14.lift 1
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p11.mul p16
  have p18 := p17.mul p17
  have p19 := p6.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p21.mul p0
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 113 100 1.13 (by norm_num)
  have p24 := p23.mul p8
  have p25 := p24.mul p0
  have p26 := p22.scale 2
  have p27 := p26.lift 0
  have p28 := p25.lift 1
  have p29 := p27.add p28 (by decide +kernel)
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 21 1000 0.021 (by norm_num)
  have p31 := p30.mul p8
  have p32 := p31.scale 0x2710
  have p33 := p32.lift 1
  have p34 := p33.lift 1
  have p35 := p29.add p34 (by decide +kernel)
  have p36 := p17.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 21 50 0.42 (by norm_num)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) 1 5 0.2 (by norm_num)
  have p39 := hr 2
  have p40 := p38.mul p39
  have p41 := p37.scale 0x2710
  have p42 := p41.lift 2
  have p43 := p42.sub p40 (by decide +kernel)
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 39 100 0.39 (by norm_num)
  have p45 := p44.mul p0
  have p46 := p43.scale 20
  have p47 := p46.lift 1
  have p48 := p45.lift 2
  have p49 := p47.sub p48 (by decide +kernel)
  have p50 := p49.mul p8
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p52 := p51.scale 0x186a0
  have p53 := p52.lift 2
  have p54 := p53.add p39 (by decide +kernel)
  have p55 := p9.lift 1
  have p56 := p55.add p0 (by decide +kernel)
  have p57 := p54.mul p56
  have p58 := p50.mul p57
  have p59 := p58.mul p39
  have p60 := p36.scale 0x4e20
  have p61 := p60.lift 2
  have p62 := p61.lift 2
  have p63 := p62.lift 2
  have p64 := p59.lift 0
  have p65 := p64.lift 1
  have p66 := p63.add p65 (by decide +kernel)
  have p67 := p17.scale 0x470de4df820000
  have p68 := p67.lift 0
  have p69 := p68.lift 1
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.lift 2
  have p73 := p72.lift 2
  have p74 := p73.sub p66 (by decide +kernel)
  have p75 := p0.mul p74
  have p76 := p8.mul p57
  have p77 := p76.mul p39
  have p78 := p77.scale 0xe8d4a51000
  have p79 := p78.lift 0
  have p80 := p79.lift 1
  have p81 := p80.lift 1
  have p82 := p81.lift 1
  have p83 := p82.lift 2
  have p84 := p75.sub p83 (by decide +kernel)
  have p85 := p84.mul p17
  have p86 := p19.scale 0x1dcd65000
  have p87 := p86.lift 0
  have p88 := p87.lift 1
  have p89 := p88.lift 2
  have p90 := p89.lift 2
  have p91 := p90.lift 2
  have p92 := p91.add p85 (by decide +kernel)
  have p93 := QR.atom (x:=t) (s:=s) (b:=b) 29 10 2.9 (by norm_num)
  have p94 := p93.mul p84
  have p95 := p94.mul p84
  have p96 := p92.scale 0x43c33c1937564800000
  have p97 := p96.lift 0
  have p98 := p97.lift 1
  have p99 := p98.lift 1
  have p100 := p99.lift 1
  have p101 := p100.lift 2
  have p102 := p101.lift 2
  have p103 := p102.lift 2
  have p104 := p103.sub p95 (by decide +kernel)
  have p105 := QR.atom (x:=t) (s:=s) (b:=b) 531 500 1.062 (by norm_num)
  have p106 := p8.mul p105
  have p107 := p106.mul p18
  have p108 := QR.atom (x:=t) (s:=s) (b:=b) 141 250 0.564 (by norm_num)
  have p109 := QR.atom (x:=t) (s:=s) (b:=b) 29 5 5.8 (by norm_num)
  have p110 := p109.mul p8
  have p111 := p108.scale 0x7d0
  have p112 := p111.lift 0
  have p113 := p112.add p110 (by decide +kernel)
  have p114 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p115 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p116 := p114.mul p115
  have p117 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p118 := p116.mul p117
  have p119 := p118.mul p0
  have p120 := p119.mul p8
  have p121 := p9.sub p116 (by decide +kernel)
  have p122 := p0.mul p0
  have p123 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p124 := p123.mul p39
  have p125 := p7.scale 0x4c4b40
  have p126 := p125.lift 2
  have p127 := p126.sub p124 (by decide +kernel)
  have p128 := p8.mul p127
  have p129 := p128.mul p0
  have p130 := p122.scale 0x4c4b40
  have p131 := p130.lift 0
  have p132 := p131.lift 2
  have p133 := p129.lift 1
  have p134 := p132.add p133 (by decide +kernel)
  have p135 := p121.mul p134
  have p136 := p120.scale 0x4c4b40
  have p137 := p136.lift 1
  have p138 := p137.lift 2
  have p139 := p138.add p135 (by decide +kernel)
  have p140 := p51.mul p139
  have p141 := p140.mul p18
  have p142 := p8.mul p104
  have p143 := p141.scale 0x295be96e640669720000000
  have p144 := p143.lift 0
  have p145 := p144.lift 0
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 1
  have p149 := p148.lift 1
  have p150 := p149.lift 2
  have p151 := p150.lift 2
  have p152 := p151.lift 2
  have p153 := p152.lift 2
  have p154 := p153.lift 2
  have p155 := p154.sub p142 (by decide +kernel)
  have p156 := p113.mul p155
  have p157 := p107.scale 0x701a97b150cf18376a85901bd69000000000000
  have p158 := p157.lift 0
  have p159 := p158.lift 0
  have p160 := p159.lift 0
  have p161 := p160.lift 1
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 1
  have p166 := p165.lift 1
  have p167 := p166.lift 2
  have p168 := p167.lift 2
  have p169 := p168.lift 2
  have p170 := p169.lift 2
  have p171 := p170.lift 2
  have p172 := p171.lift 2
  have p173 := p172.add p156 (by decide +kernel)
  have p174 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p175 := p8.mul p174
  have p176 := p39.mul p17
  have p177 := p176.scale 0x470de4df820000
  have p178 := p177.lift 0
  have p179 := p178.lift 1
  have p180 := p179.lift 1
  have p181 := p180.lift 1
  have p182 := p181.lift 2
  have p183 := p182.lift 2
  have p184 := p183.sub p84 (by decide +kernel)
  have p185 := p183.sub p184 (by decide +kernel)
  have p186 := p175.mul p185
  have p187 := p186.mul p17
  have p188 := p187.scale 0x33b2e3c9fd0803ce8000000
  have p189 := p188.lift 0
  have p190 := p189.lift 0
  have p191 := p190.lift 1
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 2
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p173.add p196 (by decide +kernel)
  have p198 := p104.mul p197
  have p199 := p184.mul p18
  have p200 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p201 := p200.mul p8
  have p202 := p51.scale 0x2625a0
  have p203 := p202.lift 0
  have p204 := p203.add p201 (by decide +kernel)
  have p205 := p8.mul p204
  have p206 := p205.mul p17
  have p207 := p174.mul p139
  have p208 := p207.mul p17
  have p209 := p206.scale 0x2e90edd000
  have p210 := p209.lift 1
  have p211 := p210.lift 1
  have p212 := p211.lift 2
  have p213 := p208.lift 0
  have p214 := p212.add p213 (by decide +kernel)
  have p215 := p51.mul p39
  have p216 := p215.mul p17
  have p217 := p216.scale 0x470de4df820000
  have p218 := p217.lift 0
  have p219 := p218.lift 1
  have p220 := p219.lift 1
  have p221 := p220.lift 1
  have p222 := p221.lift 2
  have p223 := p222.lift 2
  have p224 := p223.sub p184 (by decide +kernel)
  have p225 := p8.mul p224
  have p226 := p214.scale 0xfa0
  have p227 := p226.lift 1
  have p228 := p227.lift 2
  have p229 := p228.lift 2
  have p230 := p229.add p225 (by decide +kernel)
  have p231 := p199.mul p230
  have p232 := p231.scale 0x88d8762bf324cd0fa5880a69fb6ac8000000000000
  have p233 := p232.lift 0
  have p234 := p233.lift 0
  have p235 := p234.lift 0
  have p236 := p235.lift 1
  have p237 := p236.lift 1
  have p238 := p237.lift 1
  have p239 := p238.lift 1
  have p240 := p239.lift 1
  have p241 := p240.lift 1
  have p242 := p241.lift 2
  have p243 := p242.lift 2
  have p244 := p243.lift 2
  have p245 := p244.lift 2
  have p246 := p245.lift 2
  have p247 := p246.lift 2
  have p248 := p198.add p247 (by decide +kernel)
  have p249 := p0.mul p17
  have p250 := p249.scale 0x470de4df820000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 1
  have p254 := p253.lift 2
  have p255 := p254.lift 2
  have p256 := p255.lift 2
  have p257 := p84.sub p256 (by decide +kernel)
  have p258 := p18.mul p17
  have p259 := p257.mul p258
  have p260 := p259.scale 0x586f329c466456d41d92d2afa194a5e5ddd697c5c65440000000000000000000
  have p261 := p260.lift 0
  have p262 := p261.lift 0
  have p263 := p262.lift 0
  have p264 := p263.lift 0
  have p265 := p264.lift 0
  have p266 := p265.lift 1
  have p267 := p266.lift 1
  have p268 := p267.lift 1
  have p269 := p268.lift 1
  have p270 := p269.lift 1
  have p271 := p270.lift 1
  have p272 := p271.lift 1
  have p273 := p272.lift 1
  have p274 := p273.lift 1
  have p275 := p274.lift 2
  have p276 := p275.lift 2
  have p277 := p276.lift 2
  have p278 := p277.lift 2
  have p279 := p278.lift 2
  have p280 := p279.lift 2
  have p281 := p280.lift 2
  have p282 := p281.lift 2
  have p283 := p282.lift 2
  have p284 := p248.add p283 (by decide +kernel)
  have p285 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p286 := p285.mul p115
  have p287 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p288 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p289 := p288.mul p39
  have p290 := p287.scale 0x9c40
  have p291 := p290.lift 2
  have p292 := p291.sub p289 (by decide +kernel)
  have p293 := p8.mul p292
  have p294 := p293.scale 0xc350
  have p295 := p294.lift 1
  have p296 := p295.lift 1
  have p297 := p296.sub p134 (by decide +kernel)
  have p298 := p286.mul p297
  have p299 := p298.scale 0x9e9f11c4014dda7e2867e7fddcdd9afa33009545e9f00a0c32a88ab27dd3592c10136800000000000000000000000000000
  have p300 := p299.lift 0
  have p301 := p300.lift 0
  have p302 := p301.lift 0
  have p303 := p302.lift 0
  have p304 := p303.lift 0
  have p305 := p304.lift 0
  have p306 := p305.lift 0
  have p307 := p306.lift 0
  have p308 := p307.lift 0
  have p309 := p308.lift 1
  have p310 := p309.lift 1
  have p311 := p310.lift 1
  have p312 := p311.lift 1
  have p313 := p312.lift 1
  have p314 := p313.lift 1
  have p315 := p314.lift 1
  have p316 := p315.lift 1
  have p317 := p316.lift 1
  have p318 := p317.lift 1
  have p319 := p318.lift 1
  have p320 := p319.lift 1
  have p321 := p320.lift 1
  have p322 := p321.lift 1
  have p323 := p322.lift 2
  have p324 := p323.lift 2
  have p325 := p324.lift 2
  have p326 := p325.lift 2
  have p327 := p326.lift 2
  have p328 := p327.lift 2
  have p329 := p328.lift 2
  have p330 := p329.lift 2
  have p331 := p330.lift 2
  have p332 := p331.lift 2
  have p333 := p332.lift 2
  have p334 := p284.sub p333 (by decide +kernel)
  refine p334.yes (m:=0x97f) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=221) rfl ?_
  refine Grid.next (n:=13) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree1 : Tree 3 :=
  (.fork 1 0x1e78
    (.fork 2 0x7d00 (.fork 1 0xf3c (.leaf 0x186a0) (.leaf 0x35be)) (.leaf 0x186a0))
    (.fork 2 0x7d00 (.leaf 0) (.leaf 0x63d9c77)))

theorem pass1 : tree1.run (check cell1) ![(0x8ae,0xb2a),(0,0x3cf0),(0,0xfa00)] = true := by
  decide +kernel

theorem result1 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0x8ae,0xb2a),(0,0x3cf0),(0,0xfa00)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case1 δ z T p :=
  verify cell1 case1 cell1_ok _ pass1 hx sp


def cell6 (B : Block 3) : Bool :=
  let b := 404
  let a0 := IntWord.aff b 63 (B 0).1 (B 0).2
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 7 (B 1).1 (B 1).2
  let a3 := a0.times a2
  let a4 := a1.times a3
  let a5 := IntWord.const 531
  let a6 := IntWord.const 141
  let a7 := IntWord.const 29
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 0x7d0)
  let a10 := a9.bump b 63
  let a11 := a10.plus a8
  let a12 := a11.times a4
  let a13 := a5.times (IntWord.const 0x9184e72a000)
  let a14 := a13.bump b 63
  let a15 := a14.bump b 63
  let a16 := a15.bump b 7
  let a17 := a16.plus a12
  let a18 := a4.times a17
  let a19 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a20 := IntWord.const 26
  let a21 := a20.times a0
  let a22 := a1.times (IntWord.const 0x2625a0)
  let a23 := a22.bump b 63
  let a24 := a23.plus a21
  let a25 := IntWord.const 17
  let a26 := a25.times a4
  let a27 := a24.times (IntWord.const 0x9c40)
  let a28 := a27.bump b 7
  let a29 := a28.plus a26
  let a30 := a29.bump b 1
  let a31 := a19.times (IntWord.const 0xf4240)
  let a32 := a31.bump b 63
  let a33 := a32.bump b 7
  let a34 := a30.plus a33
  let a35 := a19.times a34
  let a36 := a18.bump b 1
  let a37 := a36.bump b 1
  let a38 := a35.times (IntWord.const 0x12a05f200)
  let a39 := a38.bump b 63
  let a40 := a39.bump b 63
  let a41 := a40.bump b 7
  let a42 := a37.plus a41
  let a43 := a0.times a42
  let a44 := IntWord.const 1
  let a45 := a44.times (IntWord.const 0x186a0)
  let a46 := a45.bump b 63
  let a47 := a46.minus a0
  let a48 := IntWord.const 2
  let a49 := a48.times a3
  let a50 := a44.times (IntWord.const 0xba43b7400)
  let a51 := a50.bump b 63
  let a52 := a51.bump b 7
  let a53 := a52.minus a49
  let a54 := a47.times a53
  let a55 := a54.times a54
  let a56 := a43.times a55
  let a57 := a19.times a54
  let a58 := IntWord.const 17
  let a59 := a58.times a3
  let a60 := a59.times a3
  let a61 := IntWord.const 113
  let a62 := a61.times a0
  let a63 := a62.times a3
  let a64 := a63.times (IntWord.const 0xc350)
  let a65 := a64.bump b 7
  let a66 := a60.plus a65
  let a67 := IntWord.const 21
  let a68 := a67.times a0
  let a69 := a68.times (IntWord.const 0x2d79883d2000)
  let a70 := a69.bump b 63
  let a71 := a70.bump b 7
  let a72 := a71.bump b 7
  let a73 := a66.plus a72
  let a74 := a54.times a73
  let a75 := IntWord.const 21
  let a76 := IntWord.const 1
  let a77 := a76.times a19
  let a78 := a75.times (IntWord.const 0x2710)
  let a79 := a78.bump b 1
  let a80 := a79.minus a77
  let a81 := IntWord.const 39
  let a82 := a81.times a3
  let a83 := a80.times (IntWord.const 0x1e8480)
  let a84 := a83.bump b 63
  let a85 := a84.bump b 7
  let a86 := a82.bump b 1
  let a87 := a85.minus a86
  let a88 := a87.times a0
  let a89 := a1.times (IntWord.const 0x186a0)
  let a90 := a89.bump b 1
  let a91 := a90.plus a19
  let a92 := a44.times (IntWord.const 0x2540be400)
  let a93 := a92.bump b 63
  let a94 := a93.bump b 7
  let a95 := a94.plus a3
  let a96 := a91.times a95
  let a97 := a88.times a96
  let a98 := a97.times a19
  let a99 := a74.times (IntWord.const 2)
  let a100 := a99.bump b 1
  let a101 := a100.bump b 1
  let a102 := a101.bump b 1
  let a103 := a98.times (IntWord.const 5)
  let a104 := a103.bump b 63
  let a105 := a104.bump b 7
  let a106 := a102.plus a105
  let a107 := a54.times (IntWord.const 0x21e19e0c9bab2400000)
  let a108 := a107.bump b 63
  let a109 := a108.bump b 63
  let a110 := a109.bump b 7
  let a111 := a110.bump b 7
  let a112 := a111.bump b 1
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.minus a106
  let a116 := a3.times a115
  let a117 := a57.times (IntWord.const 0x33b2e3c9fd0803ce8000000)
  let a118 := a117.bump b 63
  let a119 := a118.bump b 63
  let a120 := a119.bump b 63
  let a121 := a120.bump b 7
  let a122 := a121.bump b 7
  let a123 := a122.bump b 7
  let a124 := a123.bump b 1
  let a125 := a124.bump b 1
  let a126 := a125.plus a116
  let a127 := a0.times a126
  let a128 := a24.times a54
  let a129 := a128.times (IntWord.const 0x2116545850052128000000)
  let a130 := a129.bump b 63
  let a131 := a130.bump b 63
  let a132 := a131.bump b 7
  let a133 := a132.bump b 7
  let a134 := a133.bump b 7
  let a135 := a134.bump b 1
  let a136 := a135.bump b 1
  let a137 := a136.bump b 1
  let a138 := a137.plus a126
  let a139 := a127.times a138
  let a140 := a56.times (IntWord.const 0x96769950b50d88f41314448000000000)
  let a141 := a140.bump b 63
  let a142 := a141.bump b 63
  let a143 := a142.bump b 63
  let a144 := a143.bump b 7
  let a145 := a144.bump b 7
  let a146 := a145.bump b 7
  let a147 := a146.bump b 7
  let a148 := a147.bump b 1
  let a149 := a148.bump b 1
  let a150 := a149.bump b 1
  let a151 := a150.bump b 1
  let a152 := a151.minus a139
  let a153 := a3.times a54
  let a154 := a153.times (IntWord.const 0x21e19e0c9bab2400000)
  let a155 := a154.bump b 63
  let a156 := a155.bump b 63
  let a157 := a156.bump b 7
  let a158 := a157.bump b 7
  let a159 := a158.bump b 1
  let a160 := a159.bump b 1
  let a161 := a160.bump b 1
  let a162 := a116.minus a161
  let a163 := a162.times a54
  let a164 := a163.times (IntWord.const 0x785ee10d5da46d900f436a000000000)
  let a165 := a164.bump b 63
  let a166 := a165.bump b 63
  let a167 := a166.bump b 63
  let a168 := a167.bump b 63
  let a169 := a168.bump b 7
  let a170 := a169.bump b 7
  let a171 := a170.bump b 7
  let a172 := a171.bump b 1
  let a173 := a172.bump b 1
  let a174 := a173.bump b 1
  let a175 := a152.plus a174
  IntWord.pass b 756 a175

lemma cell6_ok : Proves 3 0x186a0 cell6 (fun u => 0 ≤ finalTerm (u 0) (u 0 * u 1) (u 2) 0) := by
  intro u B hx hc
  simp only [finalTerm,zero_mul,mul_zero,sub_zero,sub_self,zero_add]
  let s : Fin 3 → ℕ := ![63,7,1]
  let b := 404
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 1
  have p3 := p0.mul p2
  have p4 := p1.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 531 500 1.062 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 141 250 0.564 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 29 5 5.8 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 0x7d0
  have p10 := p9.lift 0
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := p11.mul p4
  have p13 := p5.scale 0x9184e72a000
  have p14 := p13.lift 0
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := p4.mul p17
  have p19 := hr 2
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p1.scale 0x2625a0
  have p23 := p22.lift 0
  have p24 := p23.add p21 (by decide +kernel)
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p26 := p25.mul p4
  have p27 := p24.scale 0x9c40
  have p28 := p27.lift 1
  have p29 := p28.add p26 (by decide +kernel)
  have p30 := p29.lift 2
  have p31 := p19.scale 0xf4240
  have p32 := p31.lift 0
  have p33 := p32.lift 1
  have p34 := p30.add p33 (by decide +kernel)
  have p35 := p19.mul p34
  have p36 := p18.lift 2
  have p37 := p36.lift 2
  have p38 := p35.scale 0x12a05f200
  have p39 := p38.lift 0
  have p40 := p39.lift 0
  have p41 := p40.lift 1
  have p42 := p37.add p41 (by decide +kernel)
  have p43 := p0.mul p42
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p45 := p44.scale 0x186a0
  have p46 := p45.lift 0
  have p47 := p46.sub p0 (by decide +kernel)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p49 := p48.mul p3
  have p50 := p44.scale 0xba43b7400
  have p51 := p50.lift 0
  have p52 := p51.lift 1
  have p53 := p52.sub p49 (by decide +kernel)
  have p54 := p47.mul p53
  have p55 := p54.mul p54
  have p56 := p43.mul p55
  have p57 := p19.mul p54
  have p58 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p59 := p58.mul p3
  have p60 := p59.mul p3
  have p61 := QR.atom (x:=t) (s:=s) (b:=b) 113 100 1.13 (by norm_num)
  have p62 := p61.mul p0
  have p63 := p62.mul p3
  have p64 := p63.scale 0xc350
  have p65 := p64.lift 1
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 21 1000 0.021 (by norm_num)
  have p68 := p67.mul p0
  have p69 := p68.scale 0x2d79883d2000
  have p70 := p69.lift 0
  have p71 := p70.lift 1
  have p72 := p71.lift 1
  have p73 := p66.add p72 (by decide +kernel)
  have p74 := p54.mul p73
  have p75 := QR.atom (x:=t) (s:=s) (b:=b) 21 50 0.42 (by norm_num)
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) 1 5 0.2 (by norm_num)
  have p77 := p76.mul p19
  have p78 := p75.scale 0x2710
  have p79 := p78.lift 2
  have p80 := p79.sub p77 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 39 100 0.39 (by norm_num)
  have p82 := p81.mul p3
  have p83 := p80.scale 0x1e8480
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p82.lift 2
  have p87 := p85.sub p86 (by decide +kernel)
  have p88 := p87.mul p0
  have p89 := p1.scale 0x186a0
  have p90 := p89.lift 2
  have p91 := p90.add p19 (by decide +kernel)
  have p92 := p44.scale 0x2540be400
  have p93 := p92.lift 0
  have p94 := p93.lift 1
  have p95 := p94.add p3 (by decide +kernel)
  have p96 := p91.mul p95
  have p97 := p88.mul p96
  have p98 := p97.mul p19
  have p99 := p74.scale 2
  have p100 := p99.lift 2
  have p101 := p100.lift 2
  have p102 := p101.lift 2
  have p103 := p98.scale 5
  have p104 := p103.lift 0
  have p105 := p104.lift 1
  have p106 := p102.add p105 (by decide +kernel)
  have p107 := p54.scale 0x21e19e0c9bab2400000
  have p108 := p107.lift 0
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 1
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p113.lift 2
  have p115 := p114.sub p106 (by decide +kernel)
  have p116 := p3.mul p115
  have p117 := p57.scale 0x33b2e3c9fd0803ce8000000
  have p118 := p117.lift 0
  have p119 := p118.lift 0
  have p120 := p119.lift 0
  have p121 := p120.lift 1
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 2
  have p125 := p124.lift 2
  have p126 := p125.add p116 (by decide +kernel)
  have p127 := p0.mul p126
  have p128 := p24.mul p54
  have p129 := p128.scale 0x2116545850052128000000
  have p130 := p129.lift 0
  have p131 := p130.lift 0
  have p132 := p131.lift 1
  have p133 := p132.lift 1
  have p134 := p133.lift 1
  have p135 := p134.lift 2
  have p136 := p135.lift 2
  have p137 := p136.lift 2
  have p138 := p137.add p126 (by decide +kernel)
  have p139 := p127.mul p138
  have p140 := p56.scale 0x96769950b50d88f41314448000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 0
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 1
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p148.lift 2
  have p150 := p149.lift 2
  have p151 := p150.lift 2
  have p152 := p151.sub p139 (by decide +kernel)
  have p153 := p3.mul p54
  have p154 := p153.scale 0x21e19e0c9bab2400000
  have p155 := p154.lift 0
  have p156 := p155.lift 0
  have p157 := p156.lift 1
  have p158 := p157.lift 1
  have p159 := p158.lift 2
  have p160 := p159.lift 2
  have p161 := p160.lift 2
  have p162 := p116.sub p161 (by decide +kernel)
  have p163 := p162.mul p54
  have p164 := p163.scale 0x785ee10d5da46d900f436a000000000
  have p165 := p164.lift 0
  have p166 := p165.lift 0
  have p167 := p166.lift 0
  have p168 := p167.lift 0
  have p169 := p168.lift 1
  have p170 := p169.lift 1
  have p171 := p170.lift 1
  have p172 := p171.lift 2
  have p173 := p172.lift 2
  have p174 := p173.lift 2
  have p175 := p152.add p174 (by decide +kernel)
  refine p175.yes (m:=756) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=63) rfl ?_
  refine Grid.next (n:=7) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

theorem pass6 : cell6 ![(0x8ae,0xb2a),(0,0x3e418),(0,0xfa00)] = true := by decide +kernel

theorem result6 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0x8ae,0xb2a),(0,0x3e418),(0,0xfa00)] ![δ,z,T]) :
    0 ≤ finalTerm δ (δ*z) T 0 :=
  by simpa using cell6_ok _ _ hx pass6


def cell7 (B : Block 3) : Bool :=
  let b := 404
  let a0 := IntWord.aff b 63 (B 0).1 (B 0).2
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 7 (B 1).1 (B 1).2
  let a3 := a0.times a2
  let a4 := a1.times a3
  let a5 := IntWord.const 531
  let a6 := IntWord.const 141
  let a7 := IntWord.const 29
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 0x7d0)
  let a10 := a9.bump b 63
  let a11 := a10.plus a8
  let a12 := a11.times a4
  let a13 := a5.times (IntWord.const 0x9184e72a000)
  let a14 := a13.bump b 63
  let a15 := a14.bump b 63
  let a16 := a15.bump b 7
  let a17 := a16.plus a12
  let a18 := a4.times a17
  let a19 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a20 := IntWord.const 26
  let a21 := a20.times a0
  let a22 := a1.times (IntWord.const 0x2625a0)
  let a23 := a22.bump b 63
  let a24 := a23.plus a21
  let a25 := IntWord.const 17
  let a26 := a25.times a4
  let a27 := a24.times (IntWord.const 0x9c40)
  let a28 := a27.bump b 7
  let a29 := a28.plus a26
  let a30 := a29.bump b 1
  let a31 := a19.times (IntWord.const 0xf4240)
  let a32 := a31.bump b 63
  let a33 := a32.bump b 7
  let a34 := a30.plus a33
  let a35 := a19.times a34
  let a36 := a18.bump b 1
  let a37 := a36.bump b 1
  let a38 := a35.times (IntWord.const 0x12a05f200)
  let a39 := a38.bump b 63
  let a40 := a39.bump b 63
  let a41 := a40.bump b 7
  let a42 := a37.plus a41
  let a43 := a0.times a42
  let a44 := IntWord.const 1
  let a45 := a44.times (IntWord.const 0x186a0)
  let a46 := a45.bump b 63
  let a47 := a46.minus a0
  let a48 := IntWord.const 2
  let a49 := a48.times a3
  let a50 := a44.times (IntWord.const 0xba43b7400)
  let a51 := a50.bump b 63
  let a52 := a51.bump b 7
  let a53 := a52.minus a49
  let a54 := a47.times a53
  let a55 := a54.times a54
  let a56 := a43.times a55
  let a57 := IntWord.const 17
  let a58 := a57.times a3
  let a59 := a58.times a3
  let a60 := IntWord.const 113
  let a61 := a60.times a0
  let a62 := a61.times a3
  let a63 := a62.times (IntWord.const 0xc350)
  let a64 := a63.bump b 7
  let a65 := a59.plus a64
  let a66 := IntWord.const 21
  let a67 := a66.times a0
  let a68 := a67.times (IntWord.const 0x2d79883d2000)
  let a69 := a68.bump b 63
  let a70 := a69.bump b 7
  let a71 := a70.bump b 7
  let a72 := a65.plus a71
  let a73 := a54.times a72
  let a74 := IntWord.const 21
  let a75 := IntWord.const 1
  let a76 := a75.times a19
  let a77 := a74.times (IntWord.const 0x2710)
  let a78 := a77.bump b 1
  let a79 := a78.minus a76
  let a80 := IntWord.const 39
  let a81 := a80.times a3
  let a82 := a79.times (IntWord.const 0x1e8480)
  let a83 := a82.bump b 63
  let a84 := a83.bump b 7
  let a85 := a81.bump b 1
  let a86 := a84.minus a85
  let a87 := a86.times a0
  let a88 := a1.times (IntWord.const 0x186a0)
  let a89 := a88.bump b 1
  let a90 := a89.plus a19
  let a91 := a44.times (IntWord.const 0x2540be400)
  let a92 := a91.bump b 63
  let a93 := a92.bump b 7
  let a94 := a93.plus a3
  let a95 := a90.times a94
  let a96 := a87.times a95
  let a97 := a96.times a19
  let a98 := a73.times (IntWord.const 2)
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a100.bump b 1
  let a102 := a97.times (IntWord.const 5)
  let a103 := a102.bump b 63
  let a104 := a103.bump b 7
  let a105 := a101.plus a104
  let a106 := a54.times (IntWord.const 0x21e19e0c9bab2400000)
  let a107 := a106.bump b 63
  let a108 := a107.bump b 63
  let a109 := a108.bump b 7
  let a110 := a109.bump b 7
  let a111 := a110.bump b 1
  let a112 := a111.bump b 1
  let a113 := a112.bump b 1
  let a114 := a113.minus a105
  let a115 := a3.times a114
  let a116 := a0.times a95
  let a117 := a116.times a19
  let a118 := a117.times (IntWord.const 0xa968163f0a57b400000)
  let a119 := a118.bump b 63
  let a120 := a119.bump b 63
  let a121 := a120.bump b 63
  let a122 := a121.bump b 7
  let a123 := a122.bump b 7
  let a124 := a123.bump b 7
  let a125 := a124.bump b 1
  let a126 := a115.minus a125
  let a127 := a0.times a126
  let a128 := a24.times a54
  let a129 := a128.times (IntWord.const 0x2116545850052128000000)
  let a130 := a129.bump b 63
  let a131 := a130.bump b 63
  let a132 := a131.bump b 7
  let a133 := a132.bump b 7
  let a134 := a133.bump b 7
  let a135 := a134.bump b 1
  let a136 := a135.bump b 1
  let a137 := a136.bump b 1
  let a138 := a137.plus a126
  let a139 := a127.times a138
  let a140 := a56.times (IntWord.const 0x96769950b50d88f41314448000000000)
  let a141 := a140.bump b 63
  let a142 := a141.bump b 63
  let a143 := a142.bump b 63
  let a144 := a143.bump b 7
  let a145 := a144.bump b 7
  let a146 := a145.bump b 7
  let a147 := a146.bump b 7
  let a148 := a147.bump b 1
  let a149 := a148.bump b 1
  let a150 := a149.bump b 1
  let a151 := a150.bump b 1
  let a152 := a151.minus a139
  let a153 := a3.times a54
  let a154 := a153.times (IntWord.const 0x21e19e0c9bab2400000)
  let a155 := a154.bump b 63
  let a156 := a155.bump b 63
  let a157 := a156.bump b 7
  let a158 := a157.bump b 7
  let a159 := a158.bump b 1
  let a160 := a159.bump b 1
  let a161 := a160.bump b 1
  let a162 := a126.minus a161
  let a163 := a162.times a54
  let a164 := a163.times (IntWord.const 0x785ee10d5da46d900f436a000000000)
  let a165 := a164.bump b 63
  let a166 := a165.bump b 63
  let a167 := a166.bump b 63
  let a168 := a167.bump b 63
  let a169 := a168.bump b 7
  let a170 := a169.bump b 7
  let a171 := a170.bump b 7
  let a172 := a171.bump b 1
  let a173 := a172.bump b 1
  let a174 := a173.bump b 1
  let a175 := a152.plus a174
  IntWord.pass b 756 a175

lemma cell7_ok : Proves 3 0x186a0 cell7 (fun u => 0 ≤ finalTerm (u 0) (u 0 * u 1) (u 2) (u 2)) := by
  intro u B hx hc
  simp only [finalTerm,zero_mul,mul_zero,sub_zero,sub_self,zero_add]
  let s : Fin 3 → ℕ := ![63,7,1]
  let b := 404
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 1
  have p3 := p0.mul p2
  have p4 := p1.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 531 500 1.062 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 141 250 0.564 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 29 5 5.8 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 0x7d0
  have p10 := p9.lift 0
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := p11.mul p4
  have p13 := p5.scale 0x9184e72a000
  have p14 := p13.lift 0
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := p4.mul p17
  have p19 := hr 2
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p1.scale 0x2625a0
  have p23 := p22.lift 0
  have p24 := p23.add p21 (by decide +kernel)
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p26 := p25.mul p4
  have p27 := p24.scale 0x9c40
  have p28 := p27.lift 1
  have p29 := p28.add p26 (by decide +kernel)
  have p30 := p29.lift 2
  have p31 := p19.scale 0xf4240
  have p32 := p31.lift 0
  have p33 := p32.lift 1
  have p34 := p30.add p33 (by decide +kernel)
  have p35 := p19.mul p34
  have p36 := p18.lift 2
  have p37 := p36.lift 2
  have p38 := p35.scale 0x12a05f200
  have p39 := p38.lift 0
  have p40 := p39.lift 0
  have p41 := p40.lift 1
  have p42 := p37.add p41 (by decide +kernel)
  have p43 := p0.mul p42
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p45 := p44.scale 0x186a0
  have p46 := p45.lift 0
  have p47 := p46.sub p0 (by decide +kernel)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p49 := p48.mul p3
  have p50 := p44.scale 0xba43b7400
  have p51 := p50.lift 0
  have p52 := p51.lift 1
  have p53 := p52.sub p49 (by decide +kernel)
  have p54 := p47.mul p53
  have p55 := p54.mul p54
  have p56 := p43.mul p55
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p58 := p57.mul p3
  have p59 := p58.mul p3
  have p60 := QR.atom (x:=t) (s:=s) (b:=b) 113 100 1.13 (by norm_num)
  have p61 := p60.mul p0
  have p62 := p61.mul p3
  have p63 := p62.scale 0xc350
  have p64 := p63.lift 1
  have p65 := p59.add p64 (by decide +kernel)
  have p66 := QR.atom (x:=t) (s:=s) (b:=b) 21 1000 0.021 (by norm_num)
  have p67 := p66.mul p0
  have p68 := p67.scale 0x2d79883d2000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 1
  have p72 := p65.add p71 (by decide +kernel)
  have p73 := p54.mul p72
  have p74 := QR.atom (x:=t) (s:=s) (b:=b) 21 50 0.42 (by norm_num)
  have p75 := QR.atom (x:=t) (s:=s) (b:=b) 1 5 0.2 (by norm_num)
  have p76 := p75.mul p19
  have p77 := p74.scale 0x2710
  have p78 := p77.lift 2
  have p79 := p78.sub p76 (by decide +kernel)
  have p80 := QR.atom (x:=t) (s:=s) (b:=b) 39 100 0.39 (by norm_num)
  have p81 := p80.mul p3
  have p82 := p79.scale 0x1e8480
  have p83 := p82.lift 0
  have p84 := p83.lift 1
  have p85 := p81.lift 2
  have p86 := p84.sub p85 (by decide +kernel)
  have p87 := p86.mul p0
  have p88 := p1.scale 0x186a0
  have p89 := p88.lift 2
  have p90 := p89.add p19 (by decide +kernel)
  have p91 := p44.scale 0x2540be400
  have p92 := p91.lift 0
  have p93 := p92.lift 1
  have p94 := p93.add p3 (by decide +kernel)
  have p95 := p90.mul p94
  have p96 := p87.mul p95
  have p97 := p96.mul p19
  have p98 := p73.scale 2
  have p99 := p98.lift 2
  have p100 := p99.lift 2
  have p101 := p100.lift 2
  have p102 := p97.scale 5
  have p103 := p102.lift 0
  have p104 := p103.lift 1
  have p105 := p101.add p104 (by decide +kernel)
  have p106 := p54.scale 0x21e19e0c9bab2400000
  have p107 := p106.lift 0
  have p108 := p107.lift 0
  have p109 := p108.lift 1
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p113.sub p105 (by decide +kernel)
  have p115 := p3.mul p114
  have p116 := p0.mul p95
  have p117 := p116.mul p19
  have p118 := p117.scale 0xa968163f0a57b400000
  have p119 := p118.lift 0
  have p120 := p119.lift 0
  have p121 := p120.lift 0
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.lift 2
  have p126 := p115.sub p125 (by decide +kernel)
  have p127 := p0.mul p126
  have p128 := p24.mul p54
  have p129 := p128.scale 0x2116545850052128000000
  have p130 := p129.lift 0
  have p131 := p130.lift 0
  have p132 := p131.lift 1
  have p133 := p132.lift 1
  have p134 := p133.lift 1
  have p135 := p134.lift 2
  have p136 := p135.lift 2
  have p137 := p136.lift 2
  have p138 := p137.add p126 (by decide +kernel)
  have p139 := p127.mul p138
  have p140 := p56.scale 0x96769950b50d88f41314448000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 0
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 1
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p148.lift 2
  have p150 := p149.lift 2
  have p151 := p150.lift 2
  have p152 := p151.sub p139 (by decide +kernel)
  have p153 := p3.mul p54
  have p154 := p153.scale 0x21e19e0c9bab2400000
  have p155 := p154.lift 0
  have p156 := p155.lift 0
  have p157 := p156.lift 1
  have p158 := p157.lift 1
  have p159 := p158.lift 2
  have p160 := p159.lift 2
  have p161 := p160.lift 2
  have p162 := p126.sub p161 (by decide +kernel)
  have p163 := p162.mul p54
  have p164 := p163.scale 0x785ee10d5da46d900f436a000000000
  have p165 := p164.lift 0
  have p166 := p165.lift 0
  have p167 := p166.lift 0
  have p168 := p167.lift 0
  have p169 := p168.lift 1
  have p170 := p169.lift 1
  have p171 := p170.lift 1
  have p172 := p171.lift 2
  have p173 := p172.lift 2
  have p174 := p173.lift 2
  have p175 := p152.add p174 (by decide +kernel)
  refine p175.yes (m:=756) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=63) rfl ?_
  refine Grid.next (n:=7) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

theorem pass7 : cell7 ![(0x8ae,0xb2a),(0,0x3e418),(0,0xfa00)] = true := by decide +kernel

theorem result7 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0x8ae,0xb2a),(0,0x3e418),(0,0xfa00)] ![δ,z,T]) :
    0 ≤ finalTerm δ (δ*z) T T :=
  by simpa using cell7_ok _ _ hx pass7

def mount (δ z T Q E : ℝ) :=
  let y := z-δ*(2.05+T+1.9*Q)*E-0.33*δ*z*Q
  let R := Q-((z+z*z)+y-3.5*y*y)
  δ*(phi δ Q T-phi δ R (T+y-E))-(z-y)

def checkTop (b : ℕ → ℕ → ℕ → Block 4 → Bool) (B : Block 4) (i : ℕ) :=
  b (i % 0x186a1) ((i/0x186a1) % 0x186a1) (i/0x186a1/0x186a1) B

lemma peak (b : ℕ → ℕ → ℕ → Block 4 → Bool) (j : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a c f : ℕ, Proves 4 0x186a0 (b a c f)
      (fun u => 0 ≤ mount (u 0) (u 1) (u 2) (u 3) (j (u 0) (u 1) (u 2) (u 3))-cv a*(u 3-3*u 1)
        -cv c*(u 0*u 3-floor (u 0) (u 1) (u 2))-cv f*(1.004-1.57*u 2-u 3)))
    {B : Block 4} (t : Tree 4) (ok : t.run (checkTop b) B = true)
    {δ z T Q : ℝ} (ix : Inside 0x186a0 B ![δ,z,T,Q])
    (l : 3*z ≤ Q) (m : floor δ z T ≤ δ*Q) (h : Q+1.57*T ≤ 1.004) :
    0 ≤ mount δ z T Q (j δ z T Q) := by
  have hg := Tree.good (f := checkTop b) (P:=fun u => 3*u 1 ≤ u 3 → floor (u 0) (u 1) (u 2) ≤ u 0*u 3 →
    u 3+1.57*u 2 ≤ 1.004 → 0 ≤ mount (u 0) (u 1) (u 2) (u 3) (j (u 0) (u 1) (u 2) (u 3)))
    (by
      intro u B i hy g s₁ s₂ s₃
      have x := r (i % 0x186a1) ((i/0x186a1) % 0x186a1) (i/0x186a1/0x186a1) u B hy g
      linarith only [x,mul_nonneg (cv_n (i % 0x186a1)) (sub_nonneg.mpr s₁),
        mul_nonneg (cv_n ((i/0x186a1) % 0x186a1)) (sub_nonneg.mpr s₂),
        mul_nonneg (cv_n (i/0x186a1/0x186a1)) (by linarith only [s₃] : 0 ≤ 1.004-1.57*u 2-u 3)]) t ix ok
  simp at hg
  exact hg l m h


def cell4 (ca cb cc : ℕ) (B : Block 4) : Bool :=
  let b := 323
  let a0 := IntWord.aff b 75 (B 0).1 (B 0).2
  let a1 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a2 := IntWord.const 531
  let a3 := IntWord.const 141
  let a4 := IntWord.const 29
  let a5 := a4.times a0
  let a6 := a3.times (IntWord.const 0x7d0)
  let a7 := a6.bump b 75
  let a8 := a7.plus a5
  let a9 := a8.times a1
  let a10 := a2.times (IntWord.const 0x5f5e100)
  let a11 := a10.bump b 75
  let a12 := a11.bump b 1
  let a13 := a12.plus a9
  let a14 := a1.times a13
  let a15 := IntWord.aff b 5 (B 2).1 (B 2).2
  let a16 := IntWord.const 2
  let a17 := IntWord.const 26
  let a18 := a17.times a0
  let a19 := a16.times (IntWord.const 0x2625a0)
  let a20 := a19.bump b 75
  let a21 := a20.plus a18
  let a22 := IntWord.const 17
  let a23 := a22.times a1
  let a24 := a21.times (IntWord.const 2)
  let a25 := a24.bump b 1
  let a26 := a23.times (IntWord.const 5)
  let a27 := a26.bump b 75
  let a28 := a25.plus a27
  let a29 := a28.bump b 5
  let a30 := a15.times (IntWord.const 50)
  let a31 := a30.bump b 75
  let a32 := a31.bump b 1
  let a33 := a29.plus a32
  let a34 := a15.times a33
  let a35 := a14.bump b 5
  let a36 := a35.bump b 5
  let a37 := a34.times (IntWord.const 0x2710)
  let a38 := a37.bump b 1
  let a39 := a36.plus a38
  let a40 := IntWord.aff b 15 (B 1).1 (B 1).2
  let a41 := a40.times a40
  let a42 := a40.times (IntWord.const 0x186a0)
  let a43 := a42.bump b 15
  let a44 := a43.plus a41
  let a45 := IntWord.const 33
  let a46 := a45.times a0
  let a47 := a46.times a40
  let a48 := a47.times a1
  let a49 := a40.times (IntWord.const 0xe8d4a51000)
  let a50 := a49.bump b 75
  let a51 := a50.bump b 1
  let a52 := a51.minus a48
  let a53 := a44.times (IntWord.const 0x989680)
  let a54 := a53.bump b 75
  let a55 := a54.bump b 1
  let a56 := a52.bump b 15
  let a57 := a55.plus a56
  let a58 := IntWord.const 7
  let a59 := a58.times a52
  let a60 := a59.times a52
  let a61 := a57.times (IntWord.const 0x2c68af0bb140000)
  let a62 := a61.bump b 75
  let a63 := a62.bump b 1
  let a64 := a63.minus a60
  let a65 := a1.times (IntWord.const 0x2863c1f5cdae42f9540000000)
  let a66 := a65.bump b 75
  let a67 := a66.bump b 75
  let a68 := a67.bump b 15
  let a69 := a68.bump b 15
  let a70 := a69.bump b 1
  let a71 := a70.minus a64
  let a72 := a8.times a71
  let a73 := a2.times (IntWord.const 0xf0bdc21abb48db201e86d4000000000)
  let a74 := a73.bump b 75
  let a75 := a74.bump b 75
  let a76 := a75.bump b 75
  let a77 := a76.bump b 15
  let a78 := a77.bump b 15
  let a79 := a78.bump b 1
  let a80 := a79.bump b 1
  let a81 := a80.plus a72
  let a82 := a71.times a81
  let a83 := a15.times (IntWord.const 0xe8d4a51000)
  let a84 := a83.bump b 75
  let a85 := a84.bump b 15
  let a86 := a85.bump b 1
  let a87 := a52.bump b 5
  let a88 := a86.plus a87
  let a89 := a22.times a71
  let a90 := a21.times (IntWord.const 0x1027e72f1f128130880000000)
  let a91 := a90.bump b 75
  let a92 := a91.bump b 15
  let a93 := a92.bump b 15
  let a94 := a93.bump b 1
  let a95 := a94.bump b 1
  let a96 := a95.plus a89
  let a97 := a96.bump b 5
  let a98 := a88.times (IntWord.const 0x1bc16d674ec80000)
  let a99 := a98.bump b 75
  let a100 := a99.bump b 15
  let a101 := a100.bump b 1
  let a102 := a97.plus a101
  let a103 := a88.times a102
  let a104 := a82.bump b 5
  let a105 := a104.bump b 5
  let a106 := a103.times (IntWord.const 0x21e19e0c9bab2400000)
  let a107 := a106.bump b 75
  let a108 := a107.bump b 75
  let a109 := a108.bump b 15
  let a110 := a109.bump b 1
  let a111 := a105.plus a110
  let a112 := a39.times (IntWord.const 0x65f537c675815d9ccdfa7c534fbb224839000000000000000)
  let a113 := a112.bump b 75
  let a114 := a113.bump b 75
  let a115 := a114.bump b 75
  let a116 := a115.bump b 75
  let a117 := a116.bump b 15
  let a118 := a117.bump b 15
  let a119 := a118.bump b 15
  let a120 := a119.bump b 15
  let a121 := a120.bump b 1
  let a122 := a121.bump b 1
  let a123 := a122.minus a111
  let a124 := a0.times a123
  let a125 := a51.minus a52
  let a126 := a125.times (IntWord.const 0x7c75d695c2706ac5e97044c3b2d3ef5929948000000000000000)
  let a127 := a126.bump b 75
  let a128 := a127.bump b 75
  let a129 := a128.bump b 75
  let a130 := a129.bump b 75
  let a131 := a130.bump b 75
  let a132 := a131.bump b 15
  let a133 := a132.bump b 15
  let a134 := a133.bump b 15
  let a135 := a134.bump b 5
  let a136 := a135.bump b 5
  let a137 := a136.bump b 1
  let a138 := a137.bump b 1
  let a139 := a138.bump b 1
  let a140 := a124.minus a139
  let a141 := IntWord.const ca
  let a142 := IntWord.const 1
  let a143 := a141.times a142
  let a144 := IntWord.const 3
  let a145 := a144.times a40
  let a146 := a1.bump b 15
  let a147 := a145.bump b 1
  let a148 := a146.minus a147
  let a149 := a143.times a148
  let a150 := a149.times (IntWord.const 0x4a2f22af927d8e7c47f465549f3a77b5269b1dcd400000000000000000)
  let a151 := a150.bump b 75
  let a152 := a151.bump b 75
  let a153 := a152.bump b 75
  let a154 := a153.bump b 75
  let a155 := a154.bump b 75
  let a156 := a155.bump b 75
  let a157 := a156.bump b 15
  let a158 := a157.bump b 15
  let a159 := a158.bump b 15
  let a160 := a159.bump b 5
  let a161 := a160.bump b 5
  let a162 := a161.bump b 1
  let a163 := a162.bump b 1
  let a164 := a163.bump b 1
  let a165 := a140.minus a164
  let a166 := IntWord.const cb
  let a167 := a166.times a142
  let a168 := a0.times a1
  let a169 := IntWord.const 1
  let a170 := IntWord.const 111
  let a171 := a170.times a15
  let a172 := a169.times (IntWord.const 0x4c4b40)
  let a173 := a172.bump b 5
  let a174 := a173.minus a171
  let a175 := a0.times a174
  let a176 := a175.times a40
  let a177 := a41.times (IntWord.const 0x4c4b40)
  let a178 := a177.bump b 75
  let a179 := a178.bump b 5
  let a180 := a176.bump b 15
  let a181 := a179.plus a180
  let a182 := a168.times (IntWord.const 0x4c4b40)
  let a183 := a182.bump b 15
  let a184 := a183.bump b 15
  let a185 := a184.bump b 5
  let a186 := a181.bump b 1
  let a187 := a185.minus a186
  let a188 := a167.times a187
  let a189 := a188.times (IntWord.const 0xa321f2d7226895c7aff72d52192b6a0d2800000000000000)
  let a190 := a189.bump b 75
  let a191 := a190.bump b 75
  let a192 := a191.bump b 75
  let a193 := a192.bump b 75
  let a194 := a193.bump b 75
  let a195 := a194.bump b 15
  let a196 := a195.bump b 15
  let a197 := a196.bump b 5
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a165.minus a200
  let a202 := IntWord.const cc
  let a203 := a202.times a142
  let a204 := IntWord.const 251
  let a205 := IntWord.const 157
  let a206 := a205.times a15
  let a207 := a204.times (IntWord.const 0x9c40)
  let a208 := a207.bump b 5
  let a209 := a208.minus a206
  let a210 := a209.bump b 1
  let a211 := a1.times (IntWord.const 100)
  let a212 := a211.bump b 5
  let a213 := a210.minus a212
  let a214 := a203.times a213
  let a215 := a214.times (IntWord.const 0xbde94e8e43d0c8ec3d52eeed1cbea3176d1237d00000000000000000)
  let a216 := a215.bump b 75
  let a217 := a216.bump b 75
  let a218 := a217.bump b 75
  let a219 := a218.bump b 75
  let a220 := a219.bump b 75
  let a221 := a220.bump b 75
  let a222 := a221.bump b 15
  let a223 := a222.bump b 15
  let a224 := a223.bump b 15
  let a225 := a224.bump b 15
  let a226 := a225.bump b 5
  let a227 := a226.bump b 1
  let a228 := a227.bump b 1
  let a229 := a228.bump b 1
  let a230 := a201.minus a229
  IntWord.pass b 525 a230

end Crest
end
end Packet617
end Bounty
