import Conjectures.Goldbach.PcDigitDiffProjection.Algebra
import Conjectures.Goldbach.PcDigitDiffProjection.Ground

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Rig

variable {b n m l i j : ℕ} [NeZero b]

def centerRate (w : Tier) (m l i x : ℕ) :=
  w.rate l (x/2+(l-1-i)) + w.rate l ((m-1-x)/2+i)

def boxEntry (w : Tier) (m l i j : ℕ) (x a : ZMod b) :=
  if valid m x a ∧ x.val+2*j=a.val+2*i then
    (if i=j then w.extra x.val (l-1-i) else 0) + centerRate w m l i x.val
  else 0

def evaluation (K : ZMod b → ZMod b → ℝ) (U : Sheet b) :=
  ∑ x, ∑ a, (K x a:ℂ)*U x a

def screen (m l i j : ℕ) (f : Roll) (x a : ZMod b) :=
  f.γ/l * (f.z^((l-1-i)+(l-1-j))*slice m f.z x a + f.z^(i+j)*flipped m f.z x a)

theorem screen_eq {x a : ZMod b} (f : Roll) (hi : i < l) (hj : j < l)
    (hx : valid m x a) (he : x.val+2*j=a.val+2*i) :
    screen m l i j f x a =
      f.rate l (x.val/2+(l-1-i)) + f.rate l ((m-1-x.val)/2+i) := by
  have hv := hx
  unfold valid at hv
  rw [screen,slice,flipped,ite_eq_left hx,ite_eq_left hx,←pow_add,←pow_add,
    show l-1-i+(l-1-j)+(x.val/2+a.val/2)=2*(x.val/2+(l-1-i)) by omega,
    show i+j+((m-1-x.val)/2+(m-1-a.val)/2)=2*((m-1-x.val)/2+i) by omega,
    Roll.rate,Roll.rate,mul_add]

theorem boxEntry_at (hb : b+1=2*n) (hl : l ≤ n) (hi : i < l) (hj : j < l)
    (w : Tier) (m : ℕ) (x : ZMod b) :
    boxEntry w m l i j x (x+dropLag b i j) =
      ((if i=j then dropD w m l i x else 0) +
      screen m l i j w.first x (x+dropLag b i j)) +
      screen m l i j w.second x (x+dropLag b i j) := by
  let a := x+dropLag b i j
  have ii : (phaseLag b i).val = 2*i := by
    rw [phaseLag,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have jj : (phaseLag b j).val = 2*j := by
    rw [phaseLag,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  by_cases hx : valid m x a
  · have he := lag_eq hb (show x+phaseLag b j=a+phaseLag b i by unfold a dropLag;abel)
      hx.2.2 (by rw [ii,jj];omega)
    rw [ii,jj] at he
    rw [boxEntry,ite_eq_left ⟨hx,he⟩,screen_eq _ hi hj hx he,screen_eq _ hi hj hx he,
      dropD,ite_eq_left hx.1,centerRate,Tier.rate,Tier.rate]
    ring
  have hd : (if i=j then dropD w m l i x else 0) = 0 := by
    split
    · subst j
      simp [a,dropLag,valid] at hx
      simp [dropD,hx]
    exact rfl
  dsimp only [a] at hx
  simp [boxEntry,hx,hd,screen,slice,flipped]

theorem boxEntry_off (w : Tier) (m l i j : ℕ) (x a : ZMod b) (ha : a ≠ x+dropLag b i j) :
    boxEntry w m l i j x a = 0 := by
  apply ite_eq_right
  intro he
  have ht := congrArg (Nat.cast : ℕ → ZMod b) he.2
  rw [Nat.cast_add,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at ht
  exact ha (by rw [dropLag,phaseLag,phaseLag,← add_sub_assoc,ht,add_sub_cancel_right])

theorem line_screen (f : Roll) (m l i j : ℕ) (U : Sheet b) :
    (∑ x, (screen m l i j f x (x+dropLag b i j):ℂ)*U x (x+dropLag b i j)) =
    (lens m f U).walk f l i j := by
  simp only [Trail.walk,twinOff,lens,masked,screen,mul_sum,Complex.ofReal_mul,
    Complex.ofReal_add,mul_add,add_mul,mul_assoc,sum_add_distrib]

theorem eval_boxEntry (hb : b+1=2*n) (hl : l ≤ n) (hi : i < l) (hj : j < l)
    (w : Tier) (m : ℕ) (U : Sheet b) :
    evaluation (boxEntry w m l i j) U = expValue w m l U i j := by
  have he (x : ZMod b) :
      (∑ a, (boxEntry w m l i j x a:ℂ)*U x a) =
      (boxEntry w m l i j x (x+dropLag b i j):ℂ)*U x (x+dropLag b i j) := by
    rw [sum_eq_single (x+dropLag b i j)]
    · intro a _ ha
      rw [boxEntry_off w m l i j x a ha,Complex.ofReal_zero,zero_mul]
    simp
  simp only [evaluation,he,boxEntry_at hb hl hi hj,Complex.ofReal_add,add_mul,
    sum_add_distrib,line_screen,expValue,sweepValue]
  by_cases hij : i=j
  · subst j
    simp [dropLag,flatD]
  simp [hij]

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Rig

def tier (p : Mesh) (y : ℕ) := if y % 2=0 then p.lo else p.hi
def depth (m y : ℕ) := (m+1-y % 2)/2

def gate (p : Mesh) (i j : ℕ) (x a : ZMod p.b) :=
  if i % 2=j % 2 then boxEntry (tier p i) p.m (depth p.m i) (i/2) (j/2) x a else 0

theorem parity_sum (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range m, f i =
      (∑ i ∈ range ((m+1)/2), f (2*i)) + ∑ i ∈ range (m/2), f (2*i+1) := by
  have hi : (∑ i ∈ range m with i % 2=0, f i) = ∑ i ∈ range ((m+1)/2), f (2*i) := by
    refine sum_bij' (fun i _ => i/2) (fun j _ => 2*j) ?_ ?_ ?_ ?_ ?_ <;>
      intro i h <;> simp only [mem_range,mem_filter] at * <;> try omega
    congr 1; omega
  have hj : (∑ i ∈ range m with ¬ i % 2=0, f i) = ∑ i ∈ range (m/2), f (2*i+1) := by
    refine sum_bij' (fun i _ => i/2) (fun j _ => 2*j+1) ?_ ?_ ?_ ?_ ?_ <;>
      intro i h <;> simp only [mem_range,mem_filter] at * <;> try omega
    congr 1; omega
  rw [←hi,←hj,sum_filter_add_sum_filter_not]

theorem parity_square (m : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i j, i % 2 ≠ j % 2 → f i j = 0) :
    (∑ i ∈ range m, ∑ j ∈ range m, f i j) =
      (∑ i ∈ range ((m+1)/2), ∑ j ∈ range ((m+1)/2), f (2*i) (2*j)) +
      ∑ i ∈ range (m/2), ∑ j ∈ range (m/2), f (2*i+1) (2*j+1) := by
  rw [parity_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [parity_sum]
    simp [show ∀ j, f (2*i) (2*j+1)=0 from fun j => hf _ _ (by omega)]
  apply sum_congr rfl
  intro i hi
  rw [parity_sum]
  simp [show ∀ j, f (2*i+1) (2*j)=0 from fun j => hf _ _ (by omega)]

variable {r : Rig} [NeZero r.p.b]

theorem gate_bound (h : r.Params) {ι : Type} (S : Finset ι) (U : ι → Sheet r.p.b) :
    cash ((r.p.m:ℝ)^2) (∑ a ∈ S, boundFee r.p (U a))
      (∑ i ∈ range r.p.m, ∑ j ∈ range r.p.m,
        stack S (fun a => evaluation (gate r.p i j) (U a))) := by
  have he (i j) (hij : i % 2≠ j % 2) :
      stack S (fun a => evaluation (gate r.p i j) (U a))=0 := by
    simp [evaluation,gate,hij,stack]
  rw [parity_square r.p.m _ he]
  refine (bound_parts h S U).weaken (le_of_eq ?_)
  have := h.odd
  have := h.mcap
  congr 1
  · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [mem_range] at hi hj
    unfold gate
    simp only [tier,depth,Nat.mul_mod_right,↓reduceIte,Nat.sub_zero,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      eval_boxEntry h.odd (by omega) hi hj]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  unfold gate
  simp only [tier,depth,show (2*i+1) % 2=1 by omega,show (2*j+1) % 2=1 by omega,
    show (2*i+1)/2=i by omega,show (2*j+1)/2=j by omega,
    one_ne_zero,↓reduceIte,Nat.add_sub_cancel,eval_boxEntry h.odd (by omega) hi hj]

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {b m x y i j : ℕ} {p : Site} {r : Rig}

def spanX (p : Site) := if p.pin then 1 else p.m
def start (p : Site) := if p.pin then p.a else p.s
def second (p : Site) := if p.pin then p.a' else p.s

theorem mem_left (p : Site) (x : ℕ) : x ∈ p.left ↔ start p ≤ x ∧ x < start p + spanX p := by
  by_cases hp : p.pin = true <;> simp [Site.left,hp,start,spanX] <;> omega

theorem mem_right (p : Site) (x : ℕ) : x ∈ p.right ↔ second p ≤ x ∧ x < second p + spanX p := by
  by_cases hp : p.pin = true <;> simp [Site.right,hp,second,spanX] <;> omega

theorem span_le (hp : p.Good b) (hb : 0 < b) : spanX p ≤ b := by
  unfold Site.Good at hp
  unfold spanX
  split at hp <;> split <;> omega

theorem samekey (hp : p.pin ≠ true) (x i y j : ℕ) :
    p.lab 2 (start p+x) (second p+i) = p.lab 2 (start p+y) (second p+j) ↔
      i % 2=j % 2 ∧ x % 2=y % 2 ∧ x+j=y+i := by
  have h0 : p.pin = false := Bool.eq_false_iff.mpr hp
  simp [Site.lab,h0,start,second,Prod.ext_iff]
  change (↑x - (i:ℤ) = ↑y - (j:ℤ) ∧ (p.s+x) % 2=(p.s+y) % 2 ∧ (p.s+i) % 2=(p.s+j) % 2) ↔ _
  omega

def countSite (p : Site) (x i : ℕ) :=
  (p.pieces 2 (p.lab 2 (start p+x) (second p+i))).card

theorem visit_le (hp : p.pin ≠ true) (hx : x < p.m) (hi : i < p.m) :
    visits p.m (depth p.m i) x (depth p.m i-1-i/2) ≤ countSite p x i := by
  let idx := fun k => i % 2+2*((i/2-x/2)+k)
  let loc := fun k => (x+idx k)-i
  rw [←card_range (visits ..), countSite]
  apply card_le_card_of_injOn (fun k => second p + idx k)
  · intro k hk
    simp only [coe_range,Set.mem_Iio,visits,depthX,depth] at hk
    rw [Finset.mem_coe,Site.pieces,mem_filter]
    refine ⟨(mem_right p _).mpr ?_,start p + loc k,(mem_left p _).mpr ?_,?_⟩
    · dsimp only [spanX,idx]
      rw [ite_eq_right hp]
      omega
    · unfold spanX loc idx
      rw [ite_eq_right hp]
      omega
    · rw [samekey hp]
      unfold loc idx
      omega
  intro a _ b _ hab
  dsimp only [idx] at hab
  omega

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

structure Port (b : ℕ) where
  K : ℕ → ℕ → ZMod b → ZMod b → ℝ
  a : ℕ → ℕ → ℝ
  d : ℕ → ℕ → ℝ

variable {b m l x y i j : ℕ} {p : Site} {r : Rig} {w : Tier}

def label (p : Site) (x i : ℕ) := p.lab 2 (start p+x) (second p+i)

structure Guards (p : Site) (u : Port b) : Prop where
  nn : ∀ x < spanX p, ∀ i < spanX p, 0 ≤ u.a x i ∧ 0 ≤ u.d x i
  row : ∀ x < spanX p, ∀ i < spanX p, 1 ≤ u.d x i + countSite p x i * u.a x i
  fixed : ∀ x < spanX p, ∀ i < spanX p, ∀ y < spanX p, ∀ j < spanX p,
    label p x i = label p y j → u.a x i = u.a y j ∧ u.d x i = u.d y j
  exactK : ∀ i < spanX p, ∀ j < spanX p, ∀ x y,
    u.K i j x y = if x.val < spanX p ∧ y.val < spanX p ∧ label p x.val i = label p y.val j then
      u.a x.val i + if i=j then u.d x.val i else 0
    else 0


def plain (b : ℕ) : Port b where
  K := fun _ _ x y => if x.val=0 ∧ y.val=0 then 1 else 0
  a := fun _ _ => 0
  d := fun _ _ => 1

theorem plain_guards (hp : p.pin = true) : Guards p (plain b) := by
  constructor
  · simp [plain]
  · simp [plain]
  · simp [plain]
  intro i hi j hj x y
  simp only [spanX,hp,↓reduceIte] at hi hj
  have he : i=j := by omega
  simp [plain,spanX,hp,he,label,Site.lab]

def bright (p : Mesh) : Port p.b where
  K := gate p
  a := fun x i => centerRate (tier p i) p.m (depth p.m i) (i/2) x
  d := fun x i => (tier p i).extra x (depth p.m i-1-i/2)

theorem tier_ready (hr : r.Params) (i : ℕ) :
    Ready (tier r.p i) r.p.m (depth r.p.m i) := by
  by_cases h : i % 2=0
  · simpa [tier,depth,h] using hr.loReady
  simpa [tier,depth,show i % 2=1 by omega] using hr.hiReady

theorem center_nn (h : Ready w m l) (i x : ℕ) : 0 ≤ centerRate w m l i x := by
  have h1 := h.first.gp
  have h2 := h.second.gp
  have h3 := h.first.zp
  have h4 := h.second.zp
  unfold centerRate Tier.rate Roll.rate
  positivity

theorem rate_cover (h : Ready w m l) (h1 : x < m) (h2 : i < l) :
    1 ≤ w.extra x (l-1-i) + visits m l x (l-1-i) * centerRate w m l i x := by
  have hh := h.cover h1 (show l-1-i < l by omega)
  rw [show l-1-(l-1-i)=i by omega] at hh
  exact hh

theorem rate_fixed (h : Ready w m l) (hx : x < m) (hi : i < l) (hy : y < m) (hj : j < l)
    (he : x+2*j=y+2*i) :
    centerRate w m l i x = centerRate w m l j y ∧
    w.extra x (l-1-i) = w.extra y (l-1-j) := by
  have ho := h.om
  have h1 : x/2+(l-1-i)=y/2+(l-1-j) := by omega
  have h2 : (m-1-x)/2+i=(m-1-y)/2+j := by omega
  have h3 : x % 2=y % 2 := by omega
  simp only [centerRate,Tier.extra,Tier.bit,Tier.chord,h1,h2,h3,and_self]

theorem bright_fixed (hp : p.pin ≠ true) (hm : p.m = r.p.m) (h : r.Params)
    (hx : x < spanX p) (hi : i < spanX p) (hy : y < spanX p) (hj : j < spanX p)
    (he : label p x i = label p y j) :
    (bright r.p).a x i = (bright r.p).a y j ∧ (bright r.p).d x i = (bright r.p).d y j := by
  rw [label,label,samekey hp] at he
  simp only [spanX,ite_eq_right hp,hm] at hx hi hy hj
  have ha := tier_ready h i
  have hb : tier r.p j = tier r.p i := by rw [tier,tier,he.1]
  have hc : depth r.p.m j = depth r.p.m i := by rw [depth,depth,he.1]
  simp only [bright,hb,hc]
  exact rate_fixed ha hx (by unfold depth; omega) hy (by unfold depth;omega) (by omega)

theorem bright_exact (hp : p.pin ≠ true) (hm : p.m = r.p.m) (i j : ℕ)
    (x y : ZMod r.p.b) :
    (bright r.p).K i j x y = if x.val < spanX p ∧ y.val < spanX p ∧ label p x.val i = label p y.val j then
      (bright r.p).a x.val i + if i=j then (bright r.p).d x.val i else 0
    else 0 := by
  simp only [bright,gate,boxEntry,spanX,ite_eq_right hp,hm,label,samekey hp,valid]
  by_cases he : i % 2=j % 2
  · have eq1 : x.val+2*(j/2)=y.val+2*(i/2) ↔ x.val+j=y.val+i := by omega
    have eq2 : i/2=j/2 ↔ i=j := by omega
    simp only [he,eq1,eq2,↓reduceIte,true_and,and_assoc,add_comm (_:ℝ)]
  simp [he]

theorem bright_guards (hp : p.pin ≠ true) (hm : p.m = r.p.m) (h : r.Params) :
    Guards p (bright r.p) := by
  constructor
  · intro x _ i _
    exact ⟨center_nn (tier_ready h i) _ _,div_nonneg (Nat.cast_nonneg _) unitpos.le⟩
  · intro x hx i hi
    simp only [spanX,ite_eq_right hp] at hx hi
    have hh := visit_le hp hx hi
    rw [hm] at hx hi hh
    have ha := tier_ready h i
    have he : i/2 < depth r.p.m i := by unfold depth;omega
    exact (rate_cover ha hx he).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (center_nn ha _ _)))
  · intro x hx i hi y hy j hj he
    exact bright_fixed hp hm h hx hi hy hj he
  intro i _ j _ x y
  exact bright_exact hp hm i j x y

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {ι κ : Type} {h : ℕ}

theorem split_cost (S : Finset ι) (T : Finset κ) [DecidableEq κ] (g : ι → κ)
    (hg : ∀ i ∈ S, g i ∈ T) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖^2 ≤ (T.card:ℝ) *
      ∑ i ∈ S, ∑ j ∈ S, (if g i = g j then (f i * conj (f j)).re else 0) := by
  let F := fun t => ∑ i ∈ S with g i=t, f i
  have hx : (∑ i ∈ S, f i) = ∑ t ∈ T, F t := (sum_fiberwise_of_maps_to hg f).symm
  have hc : ‖∑ t ∈ T, F t‖^2 ≤ (T.card:ℝ)*∑ t ∈ T, ‖F t‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T F) 2).trans
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => ‖F i‖)
  rw [hx]
  refine hc.trans_eq (congrArg ((T.card:ℝ)*·) ?_)
  rw [← sum_fiberwise_of_maps_to hg (fun i => ∑ j ∈ S,
    if g i=g j then (f i*conj (f j)).re else 0)]
  apply sum_congr rfl
  intro t _
  have he : ‖F t‖^2=(F t*conj (F t)).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [he]
  unfold F
  rw [map_sum,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum,Complex.re_sum,(mem_filter.mp hi).2,sum_filter]
  simp only [eq_comm (a:=t)]

def mark (J : Finset (Fin h)) (y : DigitCover.D h) : DigitCover.D h :=
  fun i => if i ∈ J then y i else 0

theorem mark_eq (J : Finset (Fin h)) (x y : DigitCover.D h) :
    mark J x = mark J y ↔ ∀ i ∈ J, x i=y i := by
  constructor
  · intro hh i hi
    simpa [mark,hi] using congrFun hh i
  intro hh
  funext i
  unfold mark
  split
  · exact hh i ‹_›
  rfl

theorem sector (S : Finset ι) (T : Fin h → Finset ℕ) (g : ι → DigitCover.D h)
    (hg : ∀ x ∈ S, ∀ j, g x j ∈ T j) (f : ι → ℂ) (J : Finset (Fin h)) :
    ‖∑ x ∈ S, f x‖^2 ≤ (∏ j ∈ J, ((T j).card:ℝ)) *
      ∑ x ∈ S, ∑ y ∈ S,
        (if ∀ i ∈ J, g x i = g y i then (f x * conj (f y)).re else 0) := by
  let M := fun i => if i ∈ J then T i else {0}
  have hm : ∀ x ∈ S, mark J (g x) ∈ Fintype.piFinset M := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro j
    unfold mark M
    split
    · exact hg x hx j
    simp
  have ht := split_cost S (Fintype.piFinset M) _ hm f
  rw [Fintype.card_piFinset,Nat.cast_prod] at ht
  have hi (i : Fin h) : ((M i).card:ℝ) = if i ∈ J then ((T i).card:ℝ) else 1 := by
    by_cases hij : i ∈ J <;> simp [M,hij]
  simpa only [hi,mark_eq,prod_ite_mem,univ_inter] using ht

def comb (a d : Fin h → ℝ) (x y : DigitCover.D h) :=
  ∏ i, ((if x i=y i then d i else 0) + a i)

theorem single_cost (S : Finset ι) (T : Fin h → Finset ℕ) (g : ι → DigitCover.D h)
    (hg : ∀ x ∈ S, ∀ j, g x j ∈ T j) (hs : (S.card:ℝ) = ∏ i, ((T i).card:ℝ))
    (f : ι → ℂ) (a d : Fin h → ℝ) (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i)
    (J : Finset (Fin h)) :
    ((∏ i ∈ J, d i) * ∏ i ∈ Jᶜ, a i*(T i).card) * ‖∑ x ∈ S, f x‖^2 ≤
    (S.card:ℝ) * ∑ x ∈ S, ∑ y ∈ S,
      ((∏ i ∈ J, (if g x i=g y i then d i else 0)) * ∏ i ∈ Jᶜ, a i) *
        (f x * conj (f y)).re := by
  have hh : 0 ≤ (∏ i ∈ J, d i) * ∏ i ∈ Jᶜ, a i*(T i).card :=
    mul_nonneg (prod_nonneg fun i _ => hd i)
      (prod_nonneg fun i _ => mul_nonneg (ha i) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left (sector S T g hg f J) hh).trans_eq ?_
  have ht : (∏ i ∈ J, ((T i).card:ℝ)) * ∏ i ∈ Jᶜ, ((T i).card:ℝ) = S.card := by
    rw [prod_mul_prod_compl,hs]
  rw [←ht,prod_mul_distrib]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [prod_ite_zero]
  split <;> ring

theorem combined (S : Finset ι) (T : Fin h → Finset ℕ) (g : ι → DigitCover.D h)
    (hg : ∀ x ∈ S, ∀ j, g x j ∈ T j) (hs : (S.card:ℝ) = ∏ i, ((T i).card:ℝ))
    (hS : S.Nonempty)
    (f : ι → ℂ) (a d : Fin h → ℝ) (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i, 1 ≤ d i + a i*(T i).card) :
    (S.card:ℝ)⁻¹ * ‖∑ x ∈ S, f x‖^2 ≤
      ∑ x ∈ S, ∑ y ∈ S, comb a d (g x) (g y) * (f x * conj (f y)).re := by
  have hp : 1 ≤ ∏ i, (d i + a i*(T i).card) :=
    one_le_prod₀ (fun i _ => he i)
  have hpos : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  rw [inv_mul_le_iff₀ hpos]
  refine (le_mul_of_one_le_left (sq_nonneg _) hp).trans ?_
  rw [Fintype.prod_add,sum_mul]
  refine (sum_le_sum (s:=univ) (fun J _ => single_cost S T g hg hs f a d ha hd J)).trans_eq ?_
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [comb,Fintype.prod_add,sum_mul]

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {b h : ℕ}

abbrev Point (h : ℕ) := DigitCover.D h × DigitCover.D h
abbrev Panel (b h : ℕ) := Fin h → Port b

variable {p : Board h} {P : Panel b h} {u v : Point h} {z : Lab h}

def locX (p : Board h) (u : Point h) (i : Fin h) := u.1 i - start (p i)
def locY (p : Board h) (u : Point h) (i : Fin h) := u.2 i - second (p i)

theorem local_mem (hu : u ∈ box p) (i : Fin h) :
    locX p u i < spanX (p i) ∧ locY p u i < spanX (p i) ∧
    start (p i) + locX p u i = u.1 i ∧ second (p i)+locY p u i = u.2 i := by
  have hx := (mem_left _ _).mp (get_left hu i)
  have hy := (mem_right _ _).mp (get_right hu i)
  unfold locX locY
  omega

theorem label_val (hu : u ∈ box p) (i : Fin h) :
    label (p i) (locX p u i) (locY p u i) = key p 2 u i := by
  rw [label,(local_mem hu i).2.2.1,(local_mem hu i).2.2.2]
  rfl

def productK (p : Board h) (P : Panel b h) (u v : Point h) :=
  ∏ i, (P i).K (locY p u i) (locY p v i) (locX p u i) (locX p v i)

def offAt (p : Board h) (P : Panel b h) (u : Point h) (i : Fin h) :=
  (P i).a (locX p u i) (locY p u i)

def diagAt (p : Board h) (P : Panel b h) (u : Point h) (i : Fin h) :=
  (P i).d (locX p u i) (locY p u i)


variable [NeZero b]

theorem factor_K (hp : ∀ i, (p i).Good b) (hg : ∀ i, Guards (p i) (P i))
    (hu : u ∈ box p) (hv : v ∈ box p) (i : Fin h) :
    (P i).K (locY p u i) (locY p v i) (locX p u i) (locX p v i) =
     if key p 2 u i = key p 2 v i then
       (if u.2 i=v.2 i then diagAt p P u i else 0) + offAt p P u i
     else 0 := by
  have h := span_le (hp i) (NeZero.pos b)
  obtain ⟨h1,h2,_,h3⟩ := local_mem hu i
  obtain ⟨h4,h5,_,h6⟩ := local_mem hv i
  have he : locY p u i = locY p v i ↔ u.2 i=v.2 i := by omega
  rw [(hg i).exactK _ h2 _ h5,ZMod.val_natCast,Nat.mod_eq_of_lt (h1.trans_le h),
    ZMod.val_natCast,Nat.mod_eq_of_lt (h4.trans_le h),label_val hu,label_val hv]
  simp only [h1,h4,true_and,he,offAt,diagAt,add_comm]


theorem productK_zero (hp : ∀ i, (p i).Good b) (hg : ∀ i, Guards (p i) (P i))
    (hu : u ∈ box p) (hv : v ∈ box p) (hne : key p 2 u ≠ key p 2 v) :
    productK p P u v = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine prod_eq_zero (mem_univ i) ?_
  rw [factor_K hp hg hu hv,ite_eq_right hi]

theorem off_diag_eq (hg : ∀ i, Guards (p i) (P i))
    (hu : u ∈ box p) (hv : v ∈ box p) (he : key p 2 u = key p 2 v) :
    offAt p P u = offAt p P v ∧ diagAt p P u = diagAt p P v := by
  have ht (i : Fin h) := (hg i).fixed _ (local_mem hu i).1 _ (local_mem hu i).2.1
    _ (local_mem hv i).1 _ (local_mem hv i).2.1 (by rw [label_val hu,label_val hv,he])
  exact ⟨funext fun i => (ht i).1,funext fun i => (ht i).2⟩


theorem productK_comb (hp : ∀ i, (p i).Good b) (hg : ∀ i, Guards (p i) (P i))
    (hu : u ∈ box p) (hv : v ∈ box p) (he : key p 2 u = key p 2 v) :
    productK p P u v = comb (offAt p P u) (diagAt p P u) u.2 v.2 := by
  apply prod_congr rfl
  intro i _
  rw [factor_K hp hg hu hv,he,ite_eq_left rfl]

def bill (p : Board h) (P : Panel b h) (f : Point h → ℂ) (u v : Point h) :=
  productK p P u v * (f u * conj (f v)).re

theorem at_key (hp : ∀ i, (p i).Good b) (hg : ∀ i, Guards (p i) (P i))
    (hz : z ∈ (box p).image (fun u => key p 2 u)) (f : Point h → ℂ) :
    ((fiber p 2 z).card:ℝ)⁻¹ * ‖∑ u ∈ fiber p 2 z, f u‖^2 ≤
      ∑ u ∈ fiber p 2 z, ∑ v ∈ fiber p 2 z, bill p P f u v := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  let S := fiber p 2 (key p 2 t)
  let T := fun i => (p i).pieces 2 (key p 2 t i)
  have ht' : S.Nonempty := ⟨t,mem_filter.mpr ⟨ht,rfl⟩⟩
  have hs : (S.card:ℝ) = ∏ i, ((T i).card:ℝ) := by
    unfold S
    rw [← card_image_of_injOn snd_inj, snd_image,Fintype.card_piFinset,Nat.cast_prod]
  have hy (u : Point h) (hu : u ∈ S) (i) : u.2 i ∈ T i := by
    have hh := mem_image_of_mem Prod.snd hu
    unfold S at hh
    rw [snd_image] at hh
    exact Fintype.mem_piFinset.mp hh i
  have ha i := (hg i).nn _ (local_mem ht i).1 _ (local_mem ht i).2.1
  have hd (i) : 1 ≤ diagAt p P t i + offAt p P t i * (T i).card := by
    have hh := (hg i).row _ (local_mem ht i).1 _ (local_mem ht i).2.1
    rw [countSite,←label,label_val ht,mul_comm] at hh
    exact hh
  refine (combined S T Prod.snd hy hs ht' f (offAt p P t) (diagAt p P t)
    (fun i => (ha i).1) (fun i => (ha i).2) hd).trans_eq ?_
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  obtain ⟨hu,eu⟩ := mem_filter.mp hu
  obtain ⟨hv,ev⟩ := mem_filter.mp hv
  obtain ⟨h1,h2⟩ := off_diag_eq hg hu ht eu
  rw [bill,productK_comb hp hg hu hv (eu.trans ev.symm),h1,h2]


def totalK (p : Board h) (P : Panel b h) (f : Point h → ℂ) :=
  ∑ u ∈ box p, ∑ v ∈ box p, bill p P f u v

theorem total_compare (hp : ∀ i, (p i).Good b) (hg : ∀ i, Guards (p i) (P i))
    (F G : ℕ → ℂ) :
    (∑ z ∈ (box p).image (key p 2), term p b 2 F G z) ≤
    totalK p P (fun u => F (vals b u.1) * conj (G (vals b u.2))) := by
  let f := fun u : Point h => F (vals b u.1) * conj (G (vals b u.2))
  refine (sum_le_sum fun z hz => at_key hp hg hz f).trans_eq ?_
  rw [totalK,←sum_fiberwise_of_maps_to (fun u hu => mem_image_of_mem (key p 2) hu)]
  refine sum_congr rfl fun z _ => sum_congr rfl fun u hu => ?_
  apply sum_subset (filter_subset ..)
  intro v hv hv'
  have he := mem_filter.mp hu
  have hn : key p 2 u ≠ key p 2 v := fun h' =>
    hv' (mem_filter.mpr ⟨hv,h'.symm.trans he.2⟩)
  rw [bill,productK_zero hp hg he.1 hv hn,zero_mul]

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {h b : ℕ}

abbrev Axes (b h : ℕ) := Fin h → ZMod b
abbrev AY (p : Board h) := Fintype.piFinset (fun i => range (spanX (p i)))
def shown (p : Board h) (x : Axes b h) (y : DigitCover.D h) : Point h :=
  (fun i => start (p i)+(x i).val,fun i => second (p i)+y i)

def active (p : Board h) (x : Axes b h) := ∀ i, (x i).val < spanX (p i)

instance decActive (p : Board h) (x : Axes b h) : Decidable (active p x) := by
  unfold active
  infer_instance

variable {p : Board h} [NeZero b]

theorem seen_box {x : Axes b h} {y : DigitCover.D h} (hx : active p x) (hy : y ∈ AY p) :
    shown p x y ∈ box p := by
  apply mem_product.mpr
  constructor <;> apply Fintype.mem_piFinset.mpr <;> intro i
  · rw [mem_left]
    simp only [shown]
    exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (hx i) _⟩
  rw [mem_right]
  simp only [shown]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (mem_range.mp (Fintype.mem_piFinset.mp hy i)) _⟩

theorem ax_box (hp : ∀ i, (p i).Good b) (f : Point h → ℝ) :
    ∑ u ∈ box p, f u = ∑ y ∈ AY p, ∑ x : Axes b h, if active p x then f (shown p x y) else 0 := by
  rw [←sum_product']
  symm
  rw [←sum_filter]
  refine sum_bij' (fun a _ => shown p a.2 a.1)
    (fun u _ => (locY p u,fun i => (locX p u i:ZMod b))) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact seen_box (mem_filter.mp ha).2 (mem_product.mp (mem_filter.mp ha).1).1
  · intro u hu
    refine mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i => mem_range.mpr (local_mem hu i).2.1),mem_univ _⟩,?_⟩
    intro i
    have hx := (local_mem hu i).1
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (hx.trans_le (span_le (hp i) (NeZero.pos b)))]
    exact hx
  · intro a _
    apply Prod.ext <;> funext i <;> simp [shown,locX,locY]
  · intro u hu
    apply Prod.ext <;> funext i
    · have hx := (local_mem hu i).1
      simp only [shown,ZMod.val_natCast,Nat.mod_eq_of_lt (hx.trans_le (span_le (hp i) (NeZero.pos b))),
        (local_mem hu i).2.2.1]
    exact (local_mem hu i).2.2.2
  · intro a ha
    rfl

def block (P : Panel b h) (y z : DigitCover.D h) (x u : Axes b h) :=
  ∏ i, (P i).K (y i) (z i) (x i) (u i)

theorem shown_K (p : Board h) (P : Panel b h) (y z : DigitCover.D h) (x u : Axes b h) :
    productK p P (shown p x y) (shown p u z) = block P y z x u := by
  apply prod_congr rfl
  intro i _
  simp [shown,locX,locY]

theorem block_off {P : Panel b h} (hg : ∀ i, Guards (p i) (P i))
    {y z : DigitCover.D h} (hy : y ∈ AY p) (hz : z ∈ AY p) {x u : Axes b h}
    (hn : ¬ (active p x ∧ active p u)) : block P y z x u = 0 := by
  have he : ∃ i, ¬((x i).val < spanX (p i) ∧ (u i).val < spanX (p i)) := by
    by_contra! hq
    exact hn ⟨fun i => (hq i).1,fun i => (hq i).2⟩
  obtain ⟨i,hi⟩ := he
  refine prod_eq_zero (mem_univ i) ?_
  rw [(hg i).exactK _ (mem_range.mp (Fintype.mem_piFinset.mp hy i))
    _ (mem_range.mp (Fintype.mem_piFinset.mp hz i)),ite_eq_right
    (fun hq => hi ⟨hq.1,hq.2.1⟩)]

variable {P : Panel b h}

def physical (p : Board h) (F : ℕ → ℂ) (x : Axes b h) :=
  F (vals b (fun i => start (p i)+(x i).val))
def rightVal (p : Board h) (b : ℕ) (G : ℕ → ℂ) (y : DigitCover.D h) :=
  G (vals b (fun i => second (p i)+y i))

def expand (P : Panel b h) (y z : DigitCover.D h) (F : Axes b h → ℂ) :=
  ∑ x, ∑ u, (block P y z x u:ℂ) * (F x*conj (F u))

theorem total_reindex (hp : ∀ i, (p i).Good b) (hg : ∀ i, Guards (p i) (P i))
    (F G : ℕ → ℂ) :
    totalK p P (fun u => F (vals b u.1) * conj (G (vals b u.2))) =
    ∑ y ∈ AY p, ∑ z ∈ AY p, (expand P y z (physical p F) *
      (conj (rightVal p b G y)*rightVal p b G z)).re := by
  rw [totalK,ax_box hp]
  apply sum_congr rfl
  intro y hy
  simp_rw [ax_box hp]
  simp only [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [expand,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro u _
  by_cases h : active p x ∧ active p u
  · rw [ite_eq_left h.1,ite_eq_left h.2,bill,shown_K]
    simp only [shown,physical,rightVal,map_mul,starRingEnd_self_apply,mul_assoc,Complex.re_ofReal_mul]
    congr 2
    ring
  rw [block_off hg hy hz h,Complex.ofReal_zero,zero_mul,zero_mul,Complex.zero_re]
  rcases not_and_or.mp h with hh|hh <;> simp [hh]


def burden (p : Board h) (P : Panel b h) (F : Axes b h → ℂ) :=
  ∑ y ∈ AY p, ∑ z ∈ AY p, ‖expand P y z F‖

theorem total_bound (hp : ∀ i, (p i).Good b) (hg : ∀ i, Guards (p i) (P i))
    (F G : ℕ → ℂ) {M : ℝ} (hG : ∀ y ∈ range (b^h), ‖G y‖ ≤ M) :
    (∑ z ∈ (box p).image (key p 2), term p b 2 F G z) ≤
      burden p P (physical p F) * M^2 := by
  have hv (y) (hy : y ∈ AY p) : ‖rightVal p b G y‖ ≤ M := by
    apply hG
    rw [mem_range]
    apply digit_lt
    intro i
    have := mem_range.mp (Fintype.mem_piFinset.mp hy i)
    exact (p i).right_lt b (hp i) ((mem_right _ _).mpr (by omega))
  refine (total_compare hp hg F G).trans ?_
  rw [total_reindex hp hg,burden,sum_mul]
  apply sum_le_sum
  intro y hy
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  apply le_trans (Complex.re_le_norm _)
  rw [norm_mul,norm_mul,Complex.norm_conj,pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hv y hy) (hv z hz)
    (norm_nonneg _) ((norm_nonneg _).trans (hv y hy))) (norm_nonneg _)

end

end DigitCover.Quartic
