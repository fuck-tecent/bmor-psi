import Conjectures.Goldbach.PcDigitDiffProjection.Witness
import Conjectures.Goldbach.PcDigitDiffProjection.Checks

namespace DigitCover.Ribbon
open Finset

theorem every_get {f : ℕ → Bool} {n : ℕ} (h : every f n = true) (t : ℕ) (ht : t < n) : f t = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (show t ≤ n by omega) with hx | rfl
    · exact ih h.2 hx
    exact h.1

def depthX (m x : ℕ) := (m+1-x % 2)/2

def visits (m l x i : ℕ) :=
  let k := x/2+i
  let n := depthX m x
  let a := n+l-2-k
  min (min (k+1) (a+1)) (min n l)

variable {m l : ℕ} {w : Tier}

structure Ready (w : Tier) (m l : ℕ) : Prop where
  om : m % 2 = 1
  mp : 99 ≤ m
  mc : m ≤ 163
  shape : l = m/2 ∨ l = (m+1)/2
  rates : w.ratesOk m l = true
  bill : w.billOk l = true

theorem Ready.price (h : Ready w m l) :
    0<w.ρ ∧ w.ρ<D ∧ 0<w.σ ∧ w.σ<D ∧ 0<w.a ∧ 0<w.g ∧ 0<w.v ∧
    0<w.d ∧ w.cost ≤ 21*w.d ∧
    w.d*(D^(4*l+1)*l^3*w.v) + 2*T*(w.a*runMass w.ρ l l*w.v+w.g*runMass w.σ l l*1000)
      ≤ w.cost*(D^(4*l+1)*l^3*w.v) := by
  have hh := h.bill
  simp only [Tier.billOk,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.1

theorem Ready.quad (h : Ready w m l) {k : ℕ} (hk : k < l) :
    583*rayMass w.ρ l k ^2 ≤ 1000*(l-k)^2*w.ρ^(2*(l-1))*D^(2*(l+1)) := by
  have hh := h.bill
  simp only [Tier.billOk,Bool.and_eq_true] at hh
  exact of_decide_eq_true (every_get hh.2 _ hk)

theorem Ready.params (h : Ready w m l) :
    0 < l ∧ l ≤ 100 ∧ l ≤ m ∧ 0<w.d ∧ w.cost ≤ 21*w.d := by
  have := h.price;have := h.shape;have := h.mp;have := h.mc
  omega

theorem Ready.rate_le (h : Ready w m l) (k : ℕ) (hk : k ≤ m) :
    part 32 k w.rates * l * D^(2*k+1) ≤ unit*(w.a*w.ρ^(2*k) + w.g*w.σ^(2*k)) := by
  have hh := h.rates
  simp only [Tier.ratesOk,Bool.and_eq_true] at hh
  exact of_decide_eq_true (every_get hh.1.1 _ (by omega))

theorem Ready.visit (h : Ready w m l) {x i : ℕ} (hx : x < m) (hi : i < l) :
    w.bit x i ≤ unit ∧ w.bit x i = w.bit (m-1-x) (l-1-i) ∧
    unit ≤ w.bit x i + visits m l x i *
      (part 32 (x/2+i) w.rates + part 32 ((m-1-x)/2+(l-1-i)) w.rates) := by
  have hh := h.rates
  simp only [Tier.ratesOk,Bool.and_eq_true] at hh
  have om := h.om
  have h₀ : w.chop m l (x % 2) (x/2+i) = true := by
    rcases show x % 2=0 ∨ x % 2=1 by omega with he|he
    · rw [he]; exact every_get hh.1.2 _ (by omega)
    · rw [he]; exact every_get hh.2 _ (by omega)
  have hc : w.chord (x % 2) = w.chord x := by simp [Tier.chord]
  have hb : w.chord (m-1-x) = w.chord x := by
    rw [Tier.chord,Tier.chord,show (m-1-x) % 2 = x % 2 by omega]
  have ht : (m+1-x % 2)/2 + l - 2 - (x/2+i) = (m-1-x)/2+(l-1-i) := by omega
  simp only [Tier.chop,decide_eq_true_eq,hc,ht] at h₀
  simp only [Tier.bit,visits,depthX,ht,hb]
  exact h₀

theorem Ready.max (h : Ready w m l) : w.Max m l :=
  fun _ hx _ hi => (h.visit hx hi).1

theorem Ready.mirror (h : Ready w m l) : Rig.Mirror w m l :=
  fun _ hx _ hi => (h.visit hx hi).2.1.symm

namespace Rig
variable {r : Rig}

structure Params (r : Rig) : Prop extends Checked r where
  loReady : Ready r.p.lo r.p.m ((r.p.m+1)/2)
  hiReady : Ready r.p.hi r.p.m (r.p.m/2)
  price : r.p.priceOk = true
  gains : r.p.gainsOk = true

theorem check_signs (h : r.testSigns = true) : r.Reverses := by
  intro t ht x hx i hi
  have h₀ := every_get (every_get (every_get h x hx) t ht) i hi
  exact eq_of_beq h₀

theorem params_of_checks (h : r.tests = true) (hs : r.testSigns = true)
    (ht : r.RangeTest r.p.n) : r.Params := by
  simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hb,hc,hm,hm',hn,ho⟩,hl⟩,hg⟩,hp⟩,hr⟩,hr'⟩,hd⟩,hd'⟩
  have h₁ : Ready r.p.lo r.p.m ((r.p.m+1)/2) := ⟨ho,hm,hm'.trans hc,Or.inr rfl,hr,hd⟩
  have h₂ : Ready r.p.hi r.p.m (r.p.m/2) := ⟨ho,hm,hm'.trans hc,Or.inl rfl,hr',hd'⟩
  simp only [layout,Bool.and_eq_true,beq_iff_eq] at hl
  have he : Edges r := by
    constructor <;> intro k hk <;> have hh := every_get hl.2 k hk <;>
      simp only [Bool.and_eq_true,beq_iff_eq] at hh
    · exact hh.1
    · exact hh.2
  have h₃ : Data r := ⟨he,hb,hc,hm,hm',hn,hl.1,h₁.max,h₂.max,h₁.params.2.2.2.2,
    h₂.params.2.2.2.2,h₁.params.2.2.2.1,h₂.params.2.2.2.1⟩
  exact ⟨⟨⟨h₃,h₁.mirror,h₂.mirror⟩,check_signs hs,ht⟩,h₁,h₂,hp,hg⟩

end Rig

end DigitCover.Ribbon

namespace DigitCover.Ribbon.Rig
open Beam Finset

noncomputable section

variable {r : Rig} {p : Mesh} {w : Tier} {k m l : ℕ}

theorem floor_close (x : ℕ) {y : ℕ} (hy : 0 < y) :
    |(x:ℝ)/y - (↑(x/y:ℕ):ℝ)| ≤ 1 := by
  have hh : 0 < (y:ℝ) := by exact_mod_cast hy
  have h₁ := Nat.div_mul_le_self x y
  have h₂ := Nat.mod_add_div x y
  have h₃ := Nat.mod_lt x hy
  have ha : (↑(x/y:ℕ):ℝ) * y ≤ x := by exact_mod_cast h₁
  have hb : (x:ℝ) < (↑(x/y:ℕ):ℝ)*y + y := by
    exact_mod_cast (show x < x/y*y + y by rw [Nat.mul_comm (x/y)];omega)
  rw [abs_le]
  constructor
  · linarith only [(le_div_iff₀ hh).mpr ha]
  · have he : (x:ℝ)/y ≤ 1+↑(x/y:ℕ) := (div_le_iff₀ hh).mpr (by linarith)
    linarith only [he]

def ratio (p : Mesh) : ℝ := (p.C:ℝ)/100000000

def ticketPrice (p : Mesh) (pos : Bool) (k : ℕ) :=
  ((p.lo.ticket pos k+p.hi.ticket pos k:ℕ):ℝ) / ((T*D^(k+1)*1000000*(2*p.m):ℕ):ℝ)

def limitFee (p : Mesh) (t : ZMod p.b) :=
  ratio p * ((weight (min t.val (p.b-t.val)):ℝ) / 20000000000)

def lump (w : Tier) (m l x y : ℕ) :=
  ((w.charge l m x y*w.cost:ℕ):ℝ) / ((unit*m*w.d:ℕ):ℝ) / unit

def realFlat (p : Mesh) (x y : ℕ) :=
  lump p.lo p.m ((p.m+1)/2) x y + lump p.hi p.m (p.m/2) x y

def realPanel (p : Mesh) (x y i j : ℕ) :=
  let a := x/2+i/2
  let c := (p.m-1-x)/2 + (p.m-1-i)/2
  let d := y/2+j/2
  let e := (p.m-1-y)/2 + (p.m-1-j)/2
  ticketPrice p true (a+d) + ticketPrice p true (c+e) +
    ticketPrice p false (a+e) + ticketPrice p false (c+d)

def realBill (p : Mesh) (x y i j : ℕ) :=
  if x<p.m ∧ y<p.m ∧ i<p.m ∧ j<p.m ∧ x+y=i+j ∧ x % 2=i % 2 then
    realPanel p x y i j + (if x=i then realFlat p x y else 0)
  else 0

def trueCost (p : Mesh) (t x y : ZMod p.b) :=
  realBill p x.val (y+t).val (x+t).val y.val

theorem Params.fee_ok (h : Params r) (t : ZMod r.p.b) :
    |unit*limitFee r.p t - fee r.p t.val| ≤ 1 := by
  have hn := h.odd
  have ht : min t.val (r.p.b-t.val) < r.p.n := by omega
  have hh := h.gains
  rw [Mesh.gainsOk,Bool.and_eq_true] at hh
  have he := eq_of_beq (every_get hh.1 _ ht)
  rw [fee,he]
  refine (le_of_eq ?_).trans (floor_close (unit*r.p.C*weight (min t.val (r.p.b-t.val))) (by decide : 0 < 100000000*20000000000))
  rw [limitFee,ratio]
  push_cast
  congr 2
  ring

theorem Params.ticket_ok (h : Params r) (pos : Bool) (hk : k < 2*r.p.m-1) :
    |unit*ticketPrice r.p pos k - part 32 k (if pos then r.p.up else r.p.dn)| ≤ 1 := by
  have hm := h.mpos
  have hu := every_get h.price k hk
  simp only [Bool.and_eq_true,beq_iff_eq] at hu
  have he : part 32 k (if pos then r.p.up else r.p.dn) = r.p.exactPrice pos k := by
    cases pos
    · exact hu.2
    · exact hu.1
  rw [he,Mesh.exactPrice,ticketPrice,mul_div_assoc',← Nat.cast_mul]
  apply floor_close
  unfold T D
  positivity

theorem lump_ok (h : Ready w m l) {x y : ℕ} (hx : x < m) (hy : y < m) :
    |unit*lump w m l x y - w.overlap l m x y| ≤ 1 := by
  obtain ⟨hl,hc,hm,hd,_⟩ := h.params
  have hu : 0 < unit := by decide
  rw [lump,mul_div_cancel₀ _ (by exact_mod_cast hu.ne'),Tier.overlap_eq hl hc h.max hx hy]
  apply floor_close
  exact Nat.mul_pos (Nat.mul_pos hu (by omega)) hd

theorem Params.flat_ok (h : Params r) {x y : ℕ} (hx : x < r.p.m) (hy : y < r.p.m) :
    |unit*realFlat r.p x y - r.p.flat x y| ≤ 2 := by
  rw [realFlat,Mesh.flat,Nat.cast_add,mul_add]
  have ha := abs_le.mp (lump_ok h.loReady hx hy)
  have hb := abs_le.mp (lump_ok h.hiReady hx hy)
  rw [abs_le];constructor <;> linarith only [ha,hb]

theorem Params.panel_ok (h : Params r) {x y i j : ℕ} (hx : x < r.p.m) (hy : y < r.p.m)
    (hi : i < r.p.m) (hj : j < r.p.m) :
    |unit*realPanel r.p x y i j - r.p.panel x y i j| ≤ 4 := by
  have ha := abs_le.mp (h.ticket_ok true (k:=x/2+i/2+(y/2+j/2)) (by omega))
  have hb := abs_le.mp (h.ticket_ok true (k:=(r.p.m-1-x)/2+(r.p.m-1-i)/2+
    ((r.p.m-1-y)/2+(r.p.m-1-j)/2)) (by omega))
  have hc := abs_le.mp (h.ticket_ok false (k:=x/2+i/2+((r.p.m-1-y)/2+(r.p.m-1-j)/2)) (by omega))
  have hd := abs_le.mp (h.ticket_ok false (k:=(r.p.m-1-x)/2+(r.p.m-1-i)/2+(y/2+j/2)) (by omega))
  simp only [↓reduceIte,Bool.false_eq_true] at ha hb hc hd
  simp only [realPanel,Mesh.panel,Nat.cast_add,mul_add,abs_le]
  constructor <;> linarith only [ha,hb,hc,hd]

theorem Params.bill_ok (h : Params r) (x y i j : ℕ) :
    |unit*realBill r.p x y i j - r.p.bill x y i j| ≤ 7 := by
  unfold realBill Mesh.bill
  split
  · rename_i hh
    have ha := abs_le.mp (h.panel_ok hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1)
    have hb := abs_le.mp (h.flat_ok hh.1 hh.2.1)
    split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith only [ha,hb]
  norm_num

theorem Params.apply [NeZero r.p.b] (h : Params r) {ι : Type} (S : Finset ι) (F : ι → ZMod r.p.b → ℂ) :
    volume (trueCost r.p) (blade S F) ≤ ∑ t, limitFee r.p t * ‖∑ x, line (blade S F) t x‖^2 :=
  volume_bound h.toChecked h.fee_ok (fun _ _ _ => h.bill_ok ..) S F

end

end DigitCover.Ribbon.Rig

namespace DigitCover.Ribbon
open Finset

noncomputable section

def scaled (a : ℕ) := (a:ℝ) / D
def mass (z : ℝ) (l k : ℕ) := ∑ j ∈ range (l-k), z^(2*j+k)
def total (z : ℝ) (l : ℕ) := ∑ k ∈ range l, (if k=0 then 1 else 2) * mass z l k ^ 2

variable {l k u m : ℕ} {w : Tier}

theorem Dpos : 0 < (D:ℝ) := by norm_num [D]
theorem Tpos : 0 < (T:ℝ) := by norm_num [T]
theorem unitpos : 0 < (unit:ℝ) := by exact_mod_cast (show 0 < unit by decide)

theorem scaled_pos (h : 0 < u) : 0 < scaled u := div_pos (by positivity) Dpos

theorem mass_eq (hu : u < D) (hk : k < l) :
    (rayMass u l k:ℝ) = mass (scaled u) l k * D^(2*l) := by
  have ha : u^2 < D^2 := Nat.pow_lt_pow_left hu (by decide)
  have hb : (D^(2*(l-k)) - u^(2*(l-k))) / (D^2-u^2) =
      ∑ i ∈ range (l-k), (u^2)^i * (D^2)^(l-k-1-i) := by
    rw [pow_mul,pow_mul u,← geom_sum₂_mul_of_le ha.le]
    exact Nat.mul_div_cancel _ (Nat.sub_pos_of_lt ha)
  have hp := Dpos
  rw [rayMass,hb,mass]
  push_cast
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [scaled,div_pow,div_mul_eq_mul_div,eq_div_iff (by positivity),pow_add,
    ← pow_mul,← pow_mul]
  have h : (D:ℝ)^(k+2)*(D:ℝ)^(2*(l-k-1-i))*(D:ℝ)^(2*i+k)=(D:ℝ)^(2*l) := by
    rw [←pow_add,←pow_add]
    congr 1
    omega
  rw [← h]
  ring

theorem total_eq (hu : u < D) (l : ℕ) :
    (runMass u l l:ℝ) = total (scaled u) l * D^(4*l) := by
  unfold total
  suffices ∀ n ≤ l, (runMass u l n:ℝ) =
      (∑ k ∈ range n, (if k=0 then (1:ℝ) else 2) * mass (scaled u) l k ^ 2)*D^(4*l) from
    this _ le_rfl
  intro n hn
  induction n with
  | zero => simp [runMass]
  | succ n ih =>
    rw [runMass,sum_range_succ]
    push_cast
    rw [ih (by omega),mass_eq hu (by omega),mul_pow,←pow_mul,show 2*l*2=4*l by omega]
    ring

structure Roll where
  z : ℝ
  γ : ℝ
  v : ℝ
  α : ℝ

def Tier.first (w : Tier) : Roll := ⟨scaled w.ρ,scaled w.a,1,417/1000⟩
def Tier.second (w : Tier) : Roll := ⟨scaled w.σ,scaled w.g,w.v/1000,1⟩
def Tier.base (w : Tier) := (w.d:ℝ) / T
def Tier.price (w : Tier) := (w.cost:ℝ) / T
def Roll.pay (f : Roll) (l : ℕ) := 2*f.γ*total f.z l/(l^3*f.v)
def Roll.rate (f : Roll) (l k : ℕ) := f.γ / l * f.z^(2*k)
def Tier.rate (w : Tier) (l k : ℕ) := w.first.rate l k + w.second.rate l k
def Tier.extra (w : Tier) (x i : ℕ) := (w.bit x i:ℝ) / unit

structure Roll.Ok (f : Roll) (l : ℕ) : Prop where
  zp : 0 < f.z
  gp : 0 < f.γ
  vp : 0 < f.v
  ap : 0 ≤ f.α
  ac : f.α ≤ 1
  bound : ∀ k < l, (1-f.α) * mass f.z l k ^ 2 ≤
    (↑(l-k:ℕ):ℝ)^2 * f.z^(2*(l-1))

theorem Ready.first (h : Ready w m l) : w.first.Ok l := by
  obtain ⟨hu,hc,_,_,ha,_⟩ := h.price
  refine ⟨scaled_pos hu,scaled_pos ha,one_pos,by norm_num [Tier.first],by norm_num [Tier.first],?_⟩
  intro k hk
  have hp := Dpos
  have hh := h.quad hk
  have hh' : 583*(rayMass w.ρ l k:ℝ)^2 ≤
      1000*(↑(l-k:ℕ):ℝ)^2*(w.ρ:ℝ)^(2*(l-1))*D^(2*(l+1)) := by exact_mod_cast hh
  rw [mass_eq hc hk,mul_pow,←pow_mul] at hh'
  change (1-417/1000)*mass (scaled w.ρ) l k ^ 2 ≤
    (↑(l-k:ℕ):ℝ)^2 * ((w.ρ:ℝ)/D)^(2*(l-1))
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < 1000*(D:ℝ)^(2*(l+1)) by positivity)
  rw [show 2*l*2=2*(l-1)+2*(l+1) by omega,pow_add] at hh'
  linarith only [hh']

theorem Ready.second (h : Ready w m l) : w.second.Ok l := by
  obtain ⟨_,_,hu,_,_,ha,hv,_⟩ := h.price
  refine ⟨scaled_pos hu,scaled_pos ha,by simp only [Tier.second]; positivity,zero_le_one,le_rfl,?_⟩
  intro k hk
  simp only [Tier.second,sub_self,zero_mul]
  have := scaled_pos hu
  positivity


theorem Ready.pay (h : Ready w m l) :
    w.base + w.first.pay l + w.second.pay l ≤ w.price := by
  have hl := h.params.1
  obtain ⟨_,hu,_,hc,_,_,hv,_,_,hh⟩ := h.price
  have hp := Dpos
  have hT := Tpos
  have he : (w.d:ℝ)*(D^(4*l+1)*(l:ℝ)^3*w.v) +
      2*T*((w.a:ℝ)*runMass w.ρ l l*w.v+(w.g:ℝ)*runMass w.σ l l*1000) ≤
      (w.cost:ℝ)*(D^(4*l+1)*(l:ℝ)^3*w.v) := by exact_mod_cast hh
  rw [total_eq hu,total_eq hc,pow_succ] at he
  simp only [Tier.base,Tier.first,Tier.second,Roll.pay,Tier.price]
  generalize total (scaled w.ρ) l = X at *
  generalize total (scaled w.σ) l = Y at *
  unfold scaled
  field_simp
  exact le_of_mul_le_mul_right (by linarith only [he]) (show 0 < (D:ℝ)^(4*l) by positivity)

theorem Roll.Ok.pay_nn {f : Roll} (h : f.Ok l) : 0 ≤ f.pay l := by
  have := h.gp
  have := h.vp
  unfold pay total
  positivity

theorem Ready.pos (h : Ready w m l) : 0 < w.base ∧ 0 < w.price := by
  have hh := h.params.2.2.2.1
  have he : 0 < w.base := div_pos (by positivity) Tpos
  exact ⟨he, lt_of_lt_of_le (by linarith only [he,h.first.pay_nn,h.second.pay_nn]) h.pay⟩

theorem Ready.rd (h : Ready w m l) (k : ℕ) (hk : k ≤ m) :
    (part 32 k w.rates:ℝ) / unit ≤ w.rate l k := by
  have hl := h.params.1
  have h₁ := unitpos
  have h₂ := Dpos
  have ht : (part 32 k w.rates:ℝ) * l * D^(2*k+1) ≤
      (unit:ℝ)*((w.a:ℝ)*w.ρ^(2*k) + (w.g:ℝ)*w.σ^(2*k)) := by
    exact_mod_cast h.rate_le k hk
  rw [pow_succ] at ht
  simp only [Tier.rate,Roll.rate,Tier.first,Tier.second,scaled,div_pow]
  field_simp
  linarith only [ht]

theorem Ready.cover (h : Ready w m l) {x i : ℕ} (hx : x < m) (hi : i < l) :
    1 ≤ w.extra x i + (visits m l x i:ℝ) *
      (w.rate l (x/2+i) + w.rate l ((m-1-x)/2+(l-1-i))) := by
  have hs := h.shape
  have h₁ := h.rd (x/2+i) (by omega)
  have h₂ := h.rd ((m-1-x)/2+(l-1-i)) (by omega)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Nat.cast_nonneg _)))
  rw [Tier.extra,←add_div,←mul_div_assoc,←add_div,le_div_iff₀ unitpos,one_mul]
  exact_mod_cast (h.visit hx hi).2.2

end

end DigitCover.Ribbon

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {ι κ : Type}

def cash (a b x : ℝ) := 0 ≤ a ∧ 0 ≤ b ∧ x ≤ Real.sqrt (a*b)
variable {a b x c d y : ℝ}

theorem cash.weaken (h : cash a b x) (hx : y ≤ x) : cash a b y :=
  ⟨h.1,h.2.1,hx.trans h.2.2⟩

theorem cash.raise (h : cash a b x) (ha : a ≤ c) (hb : b ≤ d) : cash c d x :=
  ⟨h.1.trans ha,h.2.1.trans hb,h.2.2.trans (Real.sqrt_le_sqrt
    (mul_le_mul ha hb h.2.1 (h.1.trans ha)))⟩


theorem cash.of_sq (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x^2 ≤ a*b) : cash a b x := by
  refine ⟨ha,hb,(le_abs_self x).trans ?_⟩
  rw [←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

theorem cash.add (hx : cash a b x) (hy : cash c d y) : cash (a+c) (b+d) (x+y) := by
  obtain ⟨ha,hb,hx⟩ := hx
  obtain ⟨hc,hd,hy⟩ := hy
  apply cash.weaken _ (add_le_add hx hy)
  apply cash.of_sq (by positivity) (by positivity)
  rw [Real.sqrt_mul ha,Real.sqrt_mul hc]
  nlinarith only [sq_nonneg (Real.sqrt a*Real.sqrt d - Real.sqrt c*Real.sqrt b),
    Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,Real.sq_sqrt hd,
    congrArg₂ (· * ·) (Real.sq_sqrt ha) (Real.sq_sqrt hb),
    congrArg₂ (· * ·) (Real.sq_sqrt hc) (Real.sq_sqrt hd),
    congrArg₂ (· * ·) (Real.sq_sqrt ha) (Real.sq_sqrt hd),
    congrArg₂ (· * ·) (Real.sq_sqrt hc) (Real.sq_sqrt hb)]

theorem cash.scale {t u v : ℝ} (h : cash a b x) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (he : v^2=t*u) : cash (t*a) (u*b) (v*x) := by
  refine cash.weaken (cash.of_sq (mul_nonneg ht h.1) (mul_nonneg hu h.2.1) ?_)
    (mul_le_mul_of_nonneg_left h.2.2 hv)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg h.1 h.2.1),he]
  exact le_of_eq (by ring)

theorem cash.sum (S : Finset ι) {a b x : ι → ℝ} (h : ∀ i ∈ S, cash (a i) (b i) (x i)) :
    cash (∑ i ∈ S, a i) (∑ i ∈ S, b i) (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cash]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

def stack (S : Finset ι) (f : ι → ℂ) := Real.sqrt (∑ i ∈ S, ‖f i‖^2)

theorem stack_sq (S : Finset ι) (f : ι → ℂ) : stack S f ^2 = ∑ i ∈ S, ‖f i‖^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem stack_zero (S : Finset ι) : stack S (fun _ => 0) = 0 := by simp [stack]

theorem stack_add (S : Finset ι) (f g : ι → ℂ) :
    stack S (fun i => f i + g i) ≤ stack S f + stack S g := by
  have hh := sum_mul_sq_le_sq_mul_sq S (fun i => ‖f i‖) (fun i => ‖g i‖)
  have hm : ∑ i ∈ S, ‖f i‖ * ‖g i‖ ≤ stack S f * stack S g := by
    rw [stack,stack,←Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
    exact (cash.of_sq (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) hh).2.2
  have hn (h : ι → ℂ) : 0 ≤ stack S h := Real.sqrt_nonneg _
  refine le_of_sq_le_sq ?_ (add_nonneg (hn f) (hn g))
  rw [stack_sq,add_sq,stack_sq,stack_sq]
  apply le_trans (sum_le_sum (fun i (_:i ∈ S) =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i) (g i)) 2))
  simp only [add_sq,mul_assoc,sum_add_distrib,←mul_sum]
  linarith only [hm]

theorem stack_real (S : Finset ι) (f : ι → ℂ) (ha : 0 ≤ a) :
    stack S (fun i => (a:ℂ)*f i) = a*stack S f := by
  simp only [stack,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,
    mul_pow,←mul_sum,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {ι κ : Type}

def blend (α : ℝ) (x y : ℂ) :=
  α*(‖x‖^2+‖y‖^2) + (1-α)/2 * ‖x+y‖^2

theorem blend_nn {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ 1) (x y : ℂ) : 0 ≤ blend α x y := by
  unfold blend
  have := sub_nonneg.mpr hb
  positivity

theorem blend_eq (α : ℝ) (x y : ℂ) :
    blend α x y = ‖x‖^2+‖y‖^2 - (1-α)/2 * ‖x-y‖^2 := by
  simp only [blend,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem collapse_sq {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (x y : ℂ) :
    ‖(q:ℂ)*x + r*y‖^2 / (q+r) =
      q*‖x‖^2 + r*‖y‖^2 - q*r/(q+r)*‖x-y‖^2 := by
  field_simp
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

theorem inv_total (S : Finset κ) (f : κ → ℝ) (hp : ∀ i ∈ S, 0 < f i) :
    (S.card:ℝ)^2 ≤ (∑ i ∈ S, f i) * ∑ i ∈ S, (f i)⁻¹ := by
  have he (i) (hi : i ∈ S) : cash (f i) (f i)⁻¹ 1 := by
    have h := hp i hi
    exact cash.of_sq h.le (by positivity) (by rw [mul_inv_cancel₀ h.ne',one_pow])
  have hh := (cash.sum S he).2.2
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  exact (Real.le_sqrt (by positivity) (mul_nonneg (sum_nonneg (fun i hi => (hp i hi).le))
    (sum_nonneg fun i hi => inv_nonneg.mpr (hp i hi).le))).mp hh

variable {S : Finset κ} {q r : κ → ℝ} {α δ h : ℝ}

structure Weighted (S : Finset κ) (q r : κ → ℝ) (α h δ : ℝ) : Prop where
  lpos : ∀ i ∈ S, 0 < q i
  rpos : ∀ i ∈ S, 0 < r i
  lsum : ∑ i ∈ S, q i = h
  rsum : ∑ i ∈ S, r i = h
  hp : 0 < h
  ap : 0 ≤ α
  ac : α ≤ 1
  dp : 0 ≤ δ
  prod : ∀ i ∈ S, q i*r i = δ
  condition : (1-α)*h^2 ≤ (S.card:ℝ)^2 * δ

theorem Weighted.coeff (H : Weighted S q r α h δ) :
    h * ((1-α)/2) ≤ ∑ i ∈ S, q i*r i/(q i+r i) := by
  have hh := H.condition.trans (mul_le_mul_of_nonneg_right
    (inv_total S (fun i => q i+r i) (fun i hi => add_pos (H.lpos i hi) (H.rpos i hi))) H.dp)
  rw [sum_add_distrib,H.lsum,H.rsum] at hh
  have he : (∑ i ∈ S, q i*r i/(q i+r i)) = (∑ i ∈ S, (q i+r i)⁻¹)*δ := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [H.prod i hi,div_eq_inv_mul]
  rw [he]
  apply le_of_mul_le_mul_left _ H.hp
  linarith only [hh]

theorem Weighted.mix (H : Weighted S q r α h δ) (x y : ℂ) :
    ∑ i ∈ S, ‖(q i:ℂ)*x+r i*y‖^2/(q i+r i) ≤ h*blend α x y := by
  rw [sum_congr rfl (fun i hi => collapse_sq (H.lpos i hi) (H.rpos i hi) x y)]
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←sum_mul,←sum_mul,H.lsum,H.rsum,blend_eq]
  linarith only [mul_le_mul_of_nonneg_right H.coeff (sq_nonneg ‖x-y‖)]

theorem Weighted.alloy (H : Weighted S q r α h δ) (I : Finset ι) (x y : ι → ℂ) :
    cash (2*h^2) (∑ j ∈ I, blend α (x j) (y j))
      (∑ i ∈ S, stack I (fun j => (q i:ℂ)*x j + r i*y j)) := by
  have he (i) (hi : i ∈ S) :
      cash (q i+r i) (∑ j ∈ I, ‖(q i:ℂ)*x j + r i*y j‖^2/(q i+r i))
        (stack I (fun j => (q i:ℂ)*x j + r i*y j)) := by
    have hh := add_pos (H.lpos i hi) (H.rpos i hi)
    apply cash.of_sq hh.le (sum_nonneg fun j _ => by positivity)
    rw [←sum_div,mul_div_cancel₀ _ hh.ne',stack_sq]
  have h₀ := cash.sum S he
  have hh : ∑ i ∈ S, ∑ j ∈ I, ‖(q i:ℂ)*x j+r i*y j‖^2/(q i+r i) ≤
      h * ∑ j ∈ I, blend α (x j) (y j) := by
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun j _ => H.mix (x j) (y j)
  have hu := h₀.raise le_rfl hh
  rw [sum_add_distrib,H.lsum,H.rsum] at hu
  refine ⟨by positivity, sum_nonneg (fun _ _ => blend_nn H.ap H.ac _ _),hu.2.2.trans_eq ?_⟩
  congr 1
  ring

def twinWt (f : Roll) (l k j : ℕ) := f.z^(2*j+k)

theorem exp_weight {f : Roll} {l k : ℕ} (hf : f.Ok l) (hk : k < l) :
    Weighted (range (l-k)) (fun j => twinWt f l k (l-k-1-j)) (twinWt f l k) f.α
      (mass f.z l k) (f.z^(2*(l-1))) := by
  have hu := hf.zp
  have hh : 0 < mass f.z l k := by
    apply sum_pos (fun _ _ => pow_pos hu _)
    exact ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨fun _ _ => pow_pos hu _,fun _ _ => pow_pos hu _,?_,rfl,hh,hf.ap,hf.ac,
    by positivity,?_,by rw [card_range]; exact hf.bound _ hk⟩
  · rw [sum_range_reflect];rfl
  intro j hj
  rw [mem_range] at hj
  rw [twinWt,twinWt,←pow_add]
  congr 1;omega

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {b n l : ℕ} [NeZero b]

theorem triangular (l : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range l, ∑ j ∈ range l, if i ≤ j then f i j else 0) =
    ∑ k ∈ range l, ∑ i ∈ range (l-k), f i (i+k) := by
  have hh (i) : (∑ j ∈ range l, if i ≤ j then f i j else 0) =
      ∑ k ∈ range l, if i+k<l then f i (i+k) else 0 := by
    rw [←sum_filter,←sum_filter]
    refine sum_bij' (fun j _ => j-i) (fun k _ => i+k) ?_ ?_ ?_ ?_ ?_ <;>
      intro j hj <;> simp only [mem_filter,mem_range] at * <;> try omega
    rw [Nat.add_sub_of_le hj.2]
  simp_rw [hh]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have he : (range l).filter (fun i => i+k<l) = range (l-k) := by ext; simp only [mem_filter,mem_range];omega
  rw [←sum_filter,he]

theorem tri_split (l : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range l, ∑ j ∈ range l, f i j) =
    ∑ k ∈ range l, ((∑ i ∈ range (l-k), f i (i+k)) +
      if k=0 then 0 else ∑ i ∈ range (l-k), f (i+k) i) := by
  have hh (k) : (if k=0 then 0 else ∑ i ∈ range (l-k), f (i+k) i) =
      ∑ i ∈ range (l-k), if i=i+k then 0 else f (i+k) i := by
    by_cases he : k=0
    · simp [he]
    simp [he]
  simp_rw [hh]
  rw [sum_add_distrib,←triangular,←triangular l (fun i j => if i=j then 0 else f j i),
    sum_comm (f:=fun i j => if i ≤ j then (if i=j then 0 else f j i) else 0)]
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp_all <;> omega

def phaseLag (b : ℕ) (k : ℕ) := (↑(2*k:ℕ):ZMod b)

theorem all_lags (hb : b+1=2*n) (f : ZMod b → ℝ) :
    ∑ t, f t = ∑ k ∈ range n, (f (phaseLag b k) +
      if k=0 then 0 else f (-phaseLag b k)) := by
  have hh : (2:ZMod b)*n = 1 := by
    rw [←Nat.cast_ofNat (n:=2),←Nat.cast_mul,←hb,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]
  let e : ZMod b ≃ ZMod b :=
    ⟨fun t => 2*t, fun x => n*x,
      fun i => by simp [←mul_assoc,mul_comm (↑n:ZMod b) 2,hh],
      fun i => by simp [←mul_assoc,hh]⟩
  rw [← Equiv.sum_comp e f,Rig.cyclic_sum]
  simp only [e, Equiv.coe_fn_mk,phaseLag,Nat.cast_mul,Nat.cast_ofNat]
  cases n with
  | zero => omega
  | succ n =>
    conv_lhs => arg 1; rw [show b=n+1+n by omega]
    rw [sum_range_add,sum_add_distrib,sum_range_succ' (n:=n)
      (f:=fun k => if k=0 then 0 else f (-(2*(k:ZMod b))))]
    simp only [Nat.succ_ne_zero,↓reduceIte,add_zero]
    rw [← sum_range_reflect (fun i => f (2*(↑(n+1+i:ℕ):ZMod b))) n]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have ht : (↑(n+1+(n-1-i):ℕ):ZMod b) = -(↑(i+1:ℕ):ZMod b) := by
      rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,show n+1+(n-1-i)+(i+1)=b by omega,ZMod.natCast_self]
    rw [ht,mul_neg]

theorem cut_lags (hb : b+1=2*n) (hl : l ≤ n) (f : ZMod b → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ∑ k ∈ range l, (f (phaseLag b k) + if k=0 then 0 else f (-phaseLag b k)) ≤ ∑ t, f t := by
  rw [all_lags hb]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hl)
    (fun i _ _ => add_nonneg (hf _) (by split <;> [exact le_rfl;exact hf _]))


theorem by_shift (hb : b+1=2*n) (hl : l ≤ n) (a : ℕ → ℝ) (e : ZMod b → ℝ)
    (f : ℕ → ℕ → ℝ) (he : ∀ t, 0 ≤ e t)
    (hp : ∀ k < l, cash (a k) (e (phaseLag b k)) (∑ j ∈ range (l-k), f j (j+k)))
    (hm : ∀ k < l, cash (a k) (e (-phaseLag b k)) (∑ j ∈ range (l-k), f (j+k) j)) :
    cash (∑ k ∈ range l, (if k=0 then 1 else 2)*a k)
      (∑ t, e t) (∑ i ∈ range l, ∑ j ∈ range l, f i j) := by
  rw [tri_split]
  refine cash.raise (cash.sum (range l) ?_) le_rfl (cut_lags hb hl e he)
  intro k hk
  rw [mem_range] at hk
  by_cases h : k=0
  · simpa only [h,↓reduceIte,one_mul,add_zero] using hp k hk
  simp only [h,↓reduceIte,two_mul]
  exact (hp k hk).add (hm k hk)

def dropLag (b : ℕ) (i j : ℕ) := phaseLag b j - phaseLag b i

theorem rise (i k : ℕ) : dropLag b i (i+k) = phaseLag b k := by
  simp only [dropLag,phaseLag,Nat.mul_add,Nat.cast_add,add_sub_cancel_left]

theorem fall (i k : ℕ) : dropLag b (i+k) i = -phaseLag b k := by
  rw [←rise (b:=b) i k,dropLag,dropLag,neg_sub]

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {b n l k : ℕ} {f : Roll} {ι : Type} [NeZero b]

def twinOff (f : Roll) (l i j : ℕ) (u v : ZMod b → ℂ) :=
  ((f.γ / l:ℝ):ℂ) * ((f.z^((l-1-i)+(l-1-j)):ℝ) * u (dropLag b i j) +
    (f.z^(i+j):ℝ) * v (dropLag b i j))

def blendSum (f : Roll) (u v : ZMod b → ℂ) :=
  ∑ t, blend f.α (u t) (v t)

theorem blendSum_nn (hf : f.Ok l) (u v : ZMod b → ℂ) :
    0 ≤ blendSum f u v := sum_nonneg fun _ _ => blend_nn hf.ap hf.ac _ _

theorem rateScale (hf : f.Ok l) (hl : 0 < l) {z e a : ℝ} (h : cash (2*z^2) e a) :
    cash (2*f.γ*z^2/(l^3*f.v)) ((l:ℝ)*f.γ*f.v*e) (f.γ/l*a) := by
  have := hf.gp
  have := hf.vp
  have he := h.scale (t:=f.γ/(l^3*f.v)) (u:=(l:ℝ)*f.γ*f.v) (v:=f.γ/l)
    (by positivity) (by positivity) (by positivity) (by field_simp)
  rwa [show 2*f.γ*z^2/(l^3*f.v) = f.γ/(l^3*f.v)*(2*z^2) by ring]


theorem twinOff_bound (hb : b+1=2*n) (hl : l ≤ n) (hp : 0 < l) (hf : f.Ok l)
    (S : Finset ι) (u v : ι → ZMod b → ℂ) :
    cash (f.pay l) ((l:ℝ)*f.γ*f.v*∑ i ∈ S, blendSum f (u i) (v i))
      (∑ i ∈ range l, ∑ j ∈ range l, stack S (fun a => twinOff f l i j (u a) (v a))) := by
  let e := fun t => (l:ℝ)*f.γ*f.v * ∑ a ∈ S, blend f.α (u a t) (v a t)
  let c := fun k => 2*f.γ*mass f.z l k ^ 2 / (l^3*f.v)
  have he : (l:ℝ)*f.γ*f.v*(∑ i ∈ S, blendSum f (u i) (v i)) = ∑ t, e t := by
    unfold e blendSum
    rw [sum_comm, mul_sum]
  have hc : f.pay l = ∑ k ∈ range l, (if k=0 then 1 else 2)*c k := by
    unfold Roll.pay total c
    rw [mul_sum,sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [he,hc]
  have hg := hf.gp
  have hv := hf.vp
  have hh (k) (hk : k < l) (t : ZMod b) :
      cash (c k) (e t)
        (∑ j ∈ range (l-k), stack S (fun i => ((f.γ/l:ℝ):ℂ) *
          ((twinWt f l k (l-k-1-j):ℂ)*u i t + (twinWt f l k j:ℂ)*v i t))) := by
    simp_rw [stack_real S _ (show 0 ≤ f.γ/l by positivity)]
    rw [←mul_sum]
    exact rateScale hf hp ((exp_weight hf hk).alloy S (fun i => u i t) (fun i => v i t))
  apply by_shift hb hl c e
  · intro t
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => blend_nn hf.ap hf.ac _ _))
  · intro k hk
    apply (hh k hk (phaseLag b k)).weaken
    refine le_of_eq (sum_congr rfl fun j hj => ?_)
    rw [mem_range] at hj
    simp only [twinOff,rise,twinWt,show l-1-j+(l-1-(j+k))=2*(l-k-1-j)+k by omega,
      show j+(j+k)=2*j+k by omega]
  · intro k hk
    apply (hh k hk (-phaseLag b k)).weaken
    refine le_of_eq (sum_congr rfl fun j hj => ?_)
    rw [mem_range] at hj
    simp only [twinOff,fall,twinWt,show l-1-(j+k)+(l-1-j)=2*(l-k-1-j)+k by omega,
      show j+k+j=2*j+k by omega]

theorem on_diag {d : ℝ} (hl : 0 < l) (hd : 0 < d) (S : Finset ι)
    (U : ι → ℕ → ℂ) :
    cash d ((l:ℝ)*(∑ i ∈ S, (∑ j ∈ range l, ‖U i j‖^2)/d))
      (∑ i ∈ range l, ∑ j ∈ range l, stack S (fun a => if i=j then U a i else 0)) := by
  have he (i : ℕ) : (∑ j ∈ range l, stack S (fun a => if i=j then U a i else 0)) =
      (if i ∈ range l then stack S (fun a => U a i) else 0) := by
    rw [←sum_ite_eq (range l) i (fun _ => stack S (fun a => U a i))]
    apply sum_congr rfl
    intro j _
    split <;> simp_all [stack_zero]
  rw [sum_congr rfl (fun i hi => (he i).trans (ite_eq_left hi))]
  apply cash.of_sq hd.le (by positivity)
  have ht := sum_mul_sq_le_sq_mul_sq (range l) (fun _ => (1:ℝ)) (fun j => stack S (fun a => U a j))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_range,stack_sq] at ht
  apply ht.trans_eq
  rw [←sum_div,sum_comm (s:=range l)]
  field_simp

theorem joint_add (S : Finset ι) (l : ℕ) (f g : ι → ℕ → ℕ → ℂ) :
    (∑ i ∈ range l, ∑ j ∈ range l, stack S (fun a => f a i j + g a i j)) ≤
      (∑ i ∈ range l, ∑ j ∈ range l, stack S (fun a => f a i j)) +
      ∑ i ∈ range l, ∑ j ∈ range l, stack S (fun a => g a i j) := by
  simp only [←sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => stack_add _ _ _

variable {m : ℕ} {w : Tier}

structure Trail (b : ℕ) where
  up : ZMod b → ℂ
  dn : ZMod b → ℂ

def Trail.walk (g : Trail b) (f : Roll) (l i j : ℕ) :=
  twinOff f l i j g.up g.dn

def Trail.work [NeZero b] (g : Trail b) (f : Roll) :=
  f.γ*f.v*blendSum f g.up g.dn

def sweepFee (w : Tier) (l : ℕ) (u v : Trail b) (z : ℕ → ℂ) :=
  (∑ i ∈ range l, ‖z i‖^2)/w.base + u.work w.first + v.work w.second

def sweepValue (w : Tier) (l : ℕ) (u v : Trail b) (z : ℕ → ℂ) (i j : ℕ) :=
  ((if i=j then z i else 0) + u.walk w.first l i j) + v.walk w.second l i j

theorem sweep_bound (hb : b+1=2*n) (hl : l ≤ n) (hw : Ready w m l)
    (S : Finset ι) (u v : ι → Trail b) (z : ι → ℕ → ℂ) :
    cash w.price ((l:ℝ)*∑ i ∈ S, sweepFee w l (u i) (v i) (z i))
      (∑ i ∈ range l, ∑ j ∈ range l,
        stack S (fun a => sweepValue w l (u a) (v a) (z a) i j)) := by
  have hp := hw.params.1
  have ha := on_diag hp hw.pos.1 S z
  have hu := twinOff_bound hb hl hp hw.first S (fun i => (u i).up) (fun i => (u i).dn)
  have hv := twinOff_bound hb hl hp hw.second S (fun i => (v i).up) (fun i => (v i).dn)
  let D := fun (a : ι) i j => if i=j then z a i else 0
  let U := fun a => (u a).walk w.first l
  let V := fun a => (v a).walk w.second l
  have HH := ((ha.add hu).weaken (joint_add S l D U)).add hv
  refine (HH.weaken (joint_add S l (fun a i j => D a i j + U a i j) V)).raise hw.pay (le_of_eq ?_)
  simp only [sweepFee,Trail.work,sum_add_distrib,←mul_sum,mul_add,mul_assoc]

theorem sweep_final (hb : b+1=2*n) (hl : l ≤ n) (hw : Ready w m l)
    (S : Finset ι) (u v : ι → Trail b) (z : ι → ℕ → ℂ) :
    cash ((m:ℝ)*l) (∑ i ∈ S, w.price / m * sweepFee w l (u i) (v i) (z i))
      (∑ i ∈ range l, ∑ j ∈ range l,
        stack S (fun a => sweepValue w l (u a) (v a) (z a) i j)) := by
  have hm : 0 < (m:ℝ) := by have := hw.mp;exact_mod_cast (show 0 < m by omega)
  have hp := hw.params.1
  have ht := hw.pos.2
  have hh := (sweep_bound hb hl hw S u v z).scale (t:=m*l/w.price)
    (u:=w.price/(m*l)) (v:=1) (by positivity) (by positivity) zero_le_one (by field_simp)
  rw [one_mul,div_mul_cancel₀ _ ht.ne',←mul_assoc (w.price / _),show w.price /
    ((m:ℝ)*l)*l=w.price/m by field_simp,mul_sum] at hh
  exact hh

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

abbrev Sheet (b : ℕ) := ZMod b → ZMod b → ℂ

variable {b : ℕ} [NeZero b]

def valid (m : ℕ) (x i : ZMod b) := x.val < m ∧ i.val < m ∧ x.val % 2=i.val % 2

instance decValid (m : ℕ) (x i : ZMod b) : Decidable (valid m x i) := by
  unfold valid
  infer_instance

def slice (m : ℕ) (z : ℝ) (x i : ZMod b) :=
  if valid m x i then z^(x.val/2+i.val/2) else 0

def flipped (m : ℕ) (z : ℝ) (x i : ZMod b) :=
  if valid m x i then z^((m-1-x.val)/2+(m-1-i.val)/2) else 0

def masked (q : ZMod b → ZMod b → ℝ) (U : Sheet b) (t : ZMod b) :=
  ∑ x, (q x (x+t):ℂ) * U x (x+t)

def lens (m : ℕ) (f : Roll) (U : Sheet b) : Trail b :=
  ⟨masked (slice m f.z) U,masked (flipped m f.z) U⟩

def dropD (w : Tier) (m l j : ℕ) (x : ZMod b) :=
  if x.val < m then w.extra x.val (l-1-j) else 0

def flatD (w : Tier) (m l : ℕ) (U : Sheet b) (j : ℕ) :=
  ∑ x, (dropD w m l j x:ℂ)*U x x

def expFee (w : Tier) (m l : ℕ) (U : Sheet b) :=
  w.price/m * sweepFee w l (lens m w.first U) (lens m w.second U) (flatD w m l U)

def expValue (w : Tier) (m l : ℕ) (U : Sheet b) (i j : ℕ) :=
  sweepValue w l (lens m w.first U) (lens m w.second U) (flatD w m l U) i j

def boundFee (p : Mesh) (U : Sheet p.b) [NeZero p.b] :=
  expFee p.lo p.m ((p.m+1)/2) U + expFee p.hi p.m (p.m/2) U


theorem bound_parts {r : Rig} [NeZero r.p.b] (h : r.Params) {ι : Type} (S : Finset ι)
    (U : ι → Sheet r.p.b) :
    cash ((r.p.m:ℝ)^2) (∑ a ∈ S, boundFee r.p (U a))
      ((∑ i ∈ range ((r.p.m+1)/2), ∑ j ∈ range ((r.p.m+1)/2),
        stack S (fun a => expValue r.p.lo r.p.m ((r.p.m+1)/2) (U a) i j)) +
       (∑ i ∈ range (r.p.m/2), ∑ j ∈ range (r.p.m/2),
        stack S (fun a => expValue r.p.hi r.p.m (r.p.m/2) (U a) i j))) := by
  have hh := h.odd
  have hm := h.mcap
  have hs : (r.p.m:ℝ)^2 =
      (r.p.m:ℝ)*↑((r.p.m+1)/2:ℕ) + (r.p.m:ℝ)*↑(r.p.m/2:ℕ) := by
    rw [sq,←mul_add,←Nat.cast_add,show (r.p.m+1)/2+r.p.m/2=r.p.m by omega]
  rw [hs]
  simp only [boundFee,expFee,expValue,sum_add_distrib]
  exact (sweep_final h.odd (by omega) h.loReady S _ _ _).add
    (sweep_final h.odd (by omega) h.hiReady S _ _ _)

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Rig

def duo (α a b c d : ℝ) :=
  α*(a*c+b*d) + (1-α)/2*((a+b)*(c+d))

variable {b m l : ℕ} {w : Tier} [NeZero b]

def pairCost (f : Roll) (m : ℕ) (t x y : ZMod b) :=
  f.γ*f.v*duo f.α (slice m f.z x (x+t)) (flipped m f.z x (x+t))
    (slice m f.z y (y+t)) (flipped m f.z y (y+t))

def stepD (w : Tier) (m l : ℕ) (x y : ZMod b) :=
  (∑ j ∈ range l, dropD w m l j x * dropD w m l j y)/w.base

def tab (w : Tier) (m l : ℕ) (t x y : ZMod b) :=
  w.price / m * ((if t=0 then stepD w m l x y else 0) +
    pairCost w.first m t x y + pairCost w.second m t x y)

theorem blend_expand {ι : Type} [Fintype ι] (α : ℝ) (u : ι → ℂ) (a b : ι → ℝ) :
    blend α (∑ i, (a i:ℂ)*u i) (∑ i, (b i:ℂ)*u i) =
      ∑ i, ∑ j, duo α (a i) (b i) (a j) (b j) * (u i*conj (u j)).re := by
  have hh : (∑ i, (a i:ℂ)*u i) + (∑ i, (b i:ℂ)*u i) =
      ∑ i, ((a i + b i:ℝ):ℂ)*u i := by simp only [Complex.ofReal_add,add_mul,sum_add_distrib]
  rw [blend,hh,sq_wt,sq_wt,sq_wt]
  simp only [duo,add_mul,mul_add,sum_add_distrib,mul_sum,mul_assoc]


theorem pairCost_eq (f : Roll) (m : ℕ) (U : Sheet b) :
    (lens m f U).work f = volume (pairCost f m) U := by
  unfold Trail.work blendSum volume
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  change f.γ*f.v*blend f.α (∑ x, (slice m f.z x (x+t):ℂ) * line U t x)
      (∑ x, (flipped m f.z x (x+t):ℂ) * line U t x) = _
  rw [blend_expand]
  simp only [pairCost,couple,mul_sum,mul_assoc]

theorem stepD_eq (w : Tier) (m l : ℕ) (U : Sheet b) :
    (∑ i ∈ range l, ‖flatD w m l U i‖^2) / w.base =
      volume (fun t x y => if t=0 then stepD w m l x y else 0) U := by
  rw [volume,sum_eq_single (0:ZMod b)]
  · simp only [↓reduceIte,stepD,div_mul_eq_mul_div,couple,line,add_zero,←sum_div,
      flatD,sq_wt,sum_mul]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  · intro t _ ht
    simp [ht]
  simp

theorem tab_eq (w : Tier) (m l : ℕ) (U : Sheet b) :
    expFee w m l U = volume (tab w m l) U := by
  rw [expFee,sweepFee,stepD_eq,pairCost_eq,pairCost_eq]
  simp only [tab,volume,mul_sum,add_mul,sum_add_distrib,mul_add,mul_assoc]

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Rig

variable {b m l : ℕ} {w : Tier} [NeZero b] {r : Rig}

theorem wrap (x y : ZMod b) :
    x.val + y.val = (x+y).val ∨ x.val + y.val = (x+y).val + b := by
  have := x.val_lt
  have := y.val_lt
  rw [ZMod.val_add]
  by_cases h : x.val+y.val < b
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem lag_eq {n : ℕ} (hb : b+1=2*n) {x i y j : ZMod b} (he : x+y=i+j)
    (hx : x.val % 2=i.val % 2) (hy : y.val % 2=j.val % 2) :
    x.val+y.val=i.val+j.val := by
  have h1 := wrap x y
  have h2 := wrap i j
  rw [he] at h1
  omega

theorem flateq (hw : Ready w m l) {x y : ZMod b} (hx : x.val < m) (hy : y.val < m) :
    w.price/m * stepD w m l x y = lump w m l x.val y.val := by
  have he : (∑ j ∈ range l, dropD w m l j x * dropD w m l j y) =
      (w.charge l m x.val y.val:ℝ)/unit^2 := by
    unfold Tier.charge
    rw [Nat.cast_sum,sum_div]
    simp only [dropD,hx,hy,↓reduceIte,Tier.extra]
    rw [←sum_other l (fun i =>
      (w.bit x.val (l-1-i):ℝ)/unit*((w.bit y.val (l-1-i):ℝ)/unit))]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [hw.mirror _ hy i hi,show l-1-(l-1-i)=i by omega,Nat.cast_mul]
    ring
  rw [stepD,he,Tier.price,Tier.base,lump]
  push_cast
  have := Tpos
  have := unitpos
  have := hw.mp
  have := hw.params.2.2.2.1
  have hm : 0 < m := by omega
  field_simp

def token (f : Roll) (pos : Bool) (k : ℕ) :=
  f.γ * f.v * (if pos then (1+f.α)/2 else (1-f.α)/2) * f.z^k

def stub (w : Tier) (m : ℕ) (pos : Bool) (k : ℕ) :=
  w.price / m * (token w.first pos k + token w.second pos k)

theorem ticket_eq (w : Tier) (m : ℕ) (hm : 0 < m) (pos : Bool) (k : ℕ) :
    stub w m pos k = (w.ticket pos k:ℝ) / ((T*D^(k+1)*1000000*(2*m):ℕ):ℝ) := by
  have := Tpos
  have := Dpos
  cases pos <;>
    simp only [stub,token,Tier.price,Tier.first,Tier.second,Tier.ticket,scaled,div_pow,↓reduceIte,
      Bool.false_eq_true] <;> push_cast <;> rw [pow_succ] <;> field_simp <;> ring


theorem price_split (h : r.Params) (pos : Bool) (k : ℕ) :
    ticketPrice r.p pos k =
      stub r.p.lo r.p.m pos k + stub r.p.hi r.p.m pos k := by
  have hm : 0 < r.p.m := lt_of_lt_of_le (by decide) h.mpos
  rw [ticket_eq _ _ hm,ticket_eq _ _ hm,ticketPrice,Nat.cast_add,add_div]

def inner (f : Roll) (a c d e : ℕ) :=
  f.γ*f.v*duo f.α (f.z^a) (f.z^c) (f.z^d) (f.z^e)

theorem inner_eq (f : Roll) (a c d e : ℕ) :
    inner f a c d e =
      token f true (a+d) + token f true (c+e) +
      token f false (a+e) + token f false (c+d) := by
  simp only [inner,duo,token,↓reduceIte,Bool.false_eq_true,pow_add]
  ring

theorem pair_eq (f : Roll) {m : ℕ} {t x y : ZMod b} (hx : valid m x (x+t)) (hy : valid m y (y+t)) :
    pairCost f m t x y = inner f (x.val/2+(x+t).val/2)
      ((m-1-x.val)/2+(m-1-(x+t).val)/2) ((y+t).val/2+y.val/2)
      ((m-1-(y+t).val)/2+(m-1-y.val)/2) := by
  rw [pairCost,slice,flipped,slice,flipped,ite_eq_left hx,ite_eq_left hx,ite_eq_left hy,ite_eq_left hy,
    Nat.add_comm (y.val/2),add_comm ((m-1-y.val)/2)]
  rfl

theorem panel_eq [NeZero r.p.b] (h : r.Params) {t x y : ZMod r.p.b}
    (hx : valid r.p.m x (x+t)) (hy : valid r.p.m y (y+t)) :
    realPanel r.p x.val (y+t).val (x+t).val y.val =
      r.p.lo.price / r.p.m * (pairCost r.p.lo.first r.p.m t x y + pairCost r.p.lo.second r.p.m t x y) +
      r.p.hi.price / r.p.m * (pairCost r.p.hi.first r.p.m t x y + pairCost r.p.hi.second r.p.m t x y) := by
  simp only [realPanel,price_split h,stub,pair_eq _ hx hy,inner_eq]
  ring

theorem val_shift (x t : ZMod b) : x.val = (x+t).val ↔ t=0 := by
  constructor
  · intro he
    have hh := congrArg (Nat.cast : ℕ → ZMod b) he
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hh
    exact add_left_cancel (show x+t=x+0 by rw [←hh,add_zero])
  rintro rfl
  simp

theorem active_iff {n : ℕ} (hb : b+1=2*n) (t x y : ZMod b) :
    (x.val < m ∧ (y+t).val < m ∧ (x+t).val < m ∧ y.val < m ∧
      x.val+(y+t).val=(x+t).val+y.val ∧ x.val % 2=(x+t).val % 2) ↔
      valid m x (x+t) ∧ valid m y (y+t) := by
  unfold valid
  constructor
  · intro h
    omega
  rintro ⟨⟨hx,hi,h1⟩,⟨hy,hj,h2⟩⟩
  exact ⟨hx,hj,hi,hy,lag_eq hb (by abel) h1 h2.symm,h1⟩

theorem tab_zero (w : Tier) (m l : ℕ) {t x y : ZMod b}
    (hz : ¬ (valid m x (x+t) ∧ valid m y (y+t))) :
    tab w m l t x y = 0 := by
  have hq (f : Roll) : pairCost f m t x y = 0 := by
    rcases not_and_or.mp hz with h|h <;>
      simp [pairCost,slice,flipped,duo,h]
  have he : (if t=0 then stepD w m l x y else 0) = 0 := by
    split
    · subst t
      simp only [valid,add_zero,and_self,and_true] at hz
      rcases not_and_or.mp hz with h|h <;> simp [stepD,dropD,h]
    rfl
  rw [tab,he,hq,hq,add_zero,add_zero,mul_zero]

theorem bill_eq [NeZero r.p.b] (h : r.Params) (t x y : ZMod r.p.b) :
    trueCost r.p t x y =
      tab r.p.lo r.p.m ((r.p.m+1)/2) t x y + tab r.p.hi r.p.m (r.p.m/2) t x y := by
  rw [trueCost,realBill]
  simp only [active_iff h.odd,val_shift]
  split
  · rename_i ha
    rw [panel_eq h ha.1 ha.2,tab,tab]
    split
    · subst t
      simp only [add_zero,realFlat,←flateq h.loReady ha.1.1 ha.2.1,
        ←flateq h.hiReady ha.1.1 ha.2.1]
      ring
    ring
  rename_i ha
  rw [tab_zero _ _ _ ha,tab_zero _ _ _ ha,add_zero]

theorem bound_eq [NeZero r.p.b] (h : r.Params) (U : Sheet r.p.b) :
    boundFee r.p U = volume (trueCost r.p) U := by
  simp only [boundFee,tab_eq,volume,bill_eq h,add_mul,sum_add_distrib]

theorem certificate [NeZero r.p.b] (h : r.Params) {ι : Type} (S : Finset ι)
    (F : ι → ZMod r.p.b → ℂ) :
    boundFee r.p (blade S F) ≤ ∑ t, limitFee r.p t * ‖∑ x, line (blade S F) t x‖^2 := by
  rw [bound_eq h]
  exact h.apply S F

end

end DigitCover.Quartic
