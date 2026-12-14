import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.CrestShear

/-!
Apply CrestSample to true Farey packet heights without discarding
the first horizontal frequency. Linear polygon gates, the residue filter,
and both versions of the cell constraints preserve an affine phase shift
Aq+Bb+C, so same-q differences only see B(b'-b), independent of q.
The modular gap then gives the third-coordinate saving of CrestShear.
-/

/- RibbonCourse2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider


open Crest
variable {a : Loom} {D R t F X β H B r T : ℝ} {J : Finset Rider}
  {S : Finset Ray} {σ : ℤ} {m n : ℕ} {x y : Rider}


def buck (D F : ℝ) := 128*D/F
def waist (a : Loom) (F : ℝ) := F*a.L/a.M
def race (a : Loom) (R F : ℝ) := 256*R^2/waist a F
def invoice (a : Loom) (D R F X : ℝ) :=
  132*D*R^2+2*10^36*D*R^2*buck D F/X+7500000*D^2*(race a R F)^2

def orbit (a : Loom) (t : ℝ) := fun x : Rider => x.depth (depthScale t a.M a.L)
def bank (σ : ℤ) := fun x : Rider => x.lean σ

structure Scope (a : Loom) (J : Finset Rider) (σ : ℤ) (D R t F X : ℝ) : Prop extends Fleet D R J where
  sign : |σ|=1
  pulse : Guard D R t X a.M (buck D F)
  positive : 0< F
  frequency : F≤ D*R^2
  bottom : ∀ x ∈ J,F≤ orbit a t x
  top : ∀ x ∈ J,orbit a t x≤ a.Z
  position : ∀ x ∈ J,0≤ bank σ x ∧ bank σ x≤ 1
  deep : 16≤ a.S

namespace Scope
variable (p : Scope a J σ D R t F X)
include p

theorem ready (hb : ∀ x ∈ S,a.Box x) : a.Values J S (bank σ) (orbit a t) :=
  ⟨hb,p.deep,fun x hx => p.positive.le.trans (p.bottom x hx),p.top,p.position⟩

theorem central : 0< waist a F ∧ waist a F≤ F := by
  have hm := a.hm
  have hl := a.hl
  have hf := p.positive
  rw [waist]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left a.lm hf.le)⟩

theorem gauge : 0≤ race a R F ∧ buck D F*R^2≤ D*race a R F := by
  have hF := p.positive
  have hD := p.hD
  have ⟨hf,hu⟩ := p.central
  rw [race,buck]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ D*(256*R^2/F) := by field_simp;linarith only [sq_nonneg R]
    _ ≤ _ := by gcongr

theorem distance (hx : x ∈ J) (hy : y ∈ J)
    (he : |orbit a t x-orbit a t y|≤ 1) :
    |y.level-x.level|≤ buck D F*R^2 := by
  have hD := zero_lt_one.trans_le p.hD
  have hR := zero_lt_one.trans_le p.pulse.size
  have ht := p.pulse.time
  have hK : 0≤ depthScale t a.M a.L := by unfold depthScale;positivity
  have hf := p.positive
  obtain ⟨x1,x2⟩ := (p.mark _ hx).level_box hR hD
  obtain ⟨y1,y2⟩ := (p.mark _ hy).level_box hR hD
  have hx0 : 0< x.level := lt_of_lt_of_le (by positivity) x1
  have hy0 : 0< y.level := lt_of_lt_of_le (by positivity) y1
  rw [buck,div_mul_eq_mul_div,le_div_iff₀ hf]
  rw [orbit,orbit,abs_le] at he
  rcases le_total x.level y.level with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hh := depth_spacing_one hK hx0 h (p.bottom _ hy) (by linarith only [he])
    linarith only [hh,x2,hx0]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have hh := depth_spacing_one hK hy0 h (p.bottom _ hx) (by linarith only [he])
  linarith only [hh,y2,hy0]

theorem lean_gap (hx : x ∈ J) :
    |bank σ x-σ*(x.r/(x.q:ℝ))|≤ 16/waist a F := by
  have hD := zero_lt_one.trans_le p.hD
  have hR := zero_lt_one.trans_le p.pulse.size
  have h1 := p.central.2.trans p.frequency
  have h0 := p.central.1
  have hs : |(σ:ℝ)|=1 := by exact_mod_cast p.sign
  have hh := ((p.mark _ hx).level_box hR hD).1
  have hl : 0< x.level := lt_of_lt_of_le (by positivity) hh
  rw [bank,(p.mark _ hx).lean_diff hR hD,abs_div,hs,
    abs_of_pos (by positivity : 0< 2*x.level),div_le_div_iff₀ (by positivity) h0]
  linarith only [h1,hh]

theorem side (hx : x ∈ J) (hy : y ∈ J)
    (he : orbit a t x*a.W*|bank σ x-bank σ y|≤ 2*a.S) :
    |((x.rel y).r:ℝ)| ≤ race a R F := by
  have hf := p.positive
  have hh := p.central.1
  have hl := a.hl
  have hm := a.hm
  have hw := a.hw
  have h1 : |bank σ x-bank σ y|≤ 2/waist a F := by
    rw [le_div_iff₀ hh,waist]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (p.bottom _ hx) (Nat.cast_nonneg (α:=ℝ) a.W)) (abs_nonneg (bank σ x-bank σ y))
    have h3 : (a.S:ℝ)*a.L≤ a.M*(a.W:ℝ) := by exact_mod_cast a.spread
    field_simp
    apply le_of_mul_le_mul_right _ (show 0<(a.W:ℝ) by positivity)
    linarith only [mul_le_mul_of_nonneg_right (h2.trans he) (Nat.cast_nonneg (α:=ℝ) a.L),h3]
  have hσ : |(σ:ℝ)|=1 := by exact_mod_cast p.sign
  have h3 : |(σ:ℝ)*(y.r/(y.q:ℝ)) - σ*(x.r/(x.q:ℝ))| ≤ 34/waist a F := by
    have hu := p.lean_gap hx
    have hv := p.lean_gap hy
    rw [abs_le] at hu hv h1 ⊢
    simp only [div_eq_mul_inv] at hu hv h1 ⊢
    constructor <;> linarith only [hu,hv,h1]
  have hr := zero_lt_one.trans_le p.pulse.size
  have hqx := (p.mark _ hx).qpos hr
  have hqy := (p.mark _ hy).qpos hr
  rw [←mul_sub,abs_mul,hσ,one_mul,div_sub_div _ _ hqy.ne' hqx.ne',
    abs_div,abs_of_pos (by positivity : 0<(y.q:ℝ)*x.q),
    div_le_iff₀ (by positivity)] at h3
  have h4 : ((x.rel y).r:ℝ)=(y.r:ℝ)*x.q-y.q*x.r := by simp [rel,mul_comm]
  rw [h4,race]
  calc
    _ ≤ 34/waist a F * (y.q*x.q:ℝ) := h3
    _ ≤ 34/waist a F * (2*R*(2*R)) := by
      gcongr;exact (p.mark _ hy).qhi;exact (p.mark _ hx).qhi
    _ ≤ _ := by field_simp;norm_num

end Scope

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RibbonPaint -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider


def Shape (a : Rider → ℝ) : Prop :=
  ∃ u v w : ℝ,∀ X,a X=u*X.q+v*X.b+w
theorem Shape.constant (w : ℝ) : Shape (fun _ => w) :=
  ⟨0,0,w,by intro _;ring⟩
theorem Shape.qb (u v : ℝ) : Shape (fun X => u*X.q+v*X.b) :=
  ⟨u,v,0,by intro _;ring⟩
theorem Shape.base : Shape (fun X => (X.b:ℝ)) :=
  ⟨0,1,0,by intro _;ring⟩
theorem Shape.add {a b : Rider → ℝ} (ha : Shape a) (hb : Shape b) : Shape (a+b) := by
  obtain ⟨u,v,w,h⟩ := ha
  obtain ⟨u',v',w',h'⟩ := hb
  refine ⟨u+u',v+v',w+w',?_⟩
  intro X
  rw [Pi.add_apply,h,h']
  ring
theorem Shape.scale {a : Rider → ℝ} (ha : Shape a) (s : ℝ) : Shape (fun i => a i*s) := by
  obtain ⟨u,v,w,h⟩ := ha
  exact ⟨u*s,v*s,w*s,by intro X;dsimp only;rw [h];ring⟩
theorem Shape.neg {a : Rider → ℝ} (ha : Shape a) : Shape (fun i => -a i) := by
  simpa only [mul_neg_one] using ha.scale (-1)

def Ribbon (J : Finset Rider) (S : Finset Ray) (ξ : Rider → ℕ)
    (f : Rider → Ray → ℂ) (B : ℝ) :=
  ∀ a b : Rider → ℝ, Shape a → ColumnCap J S ξ (fun i x => f i x*hRay (a i) (b i) x) B

variable {J : Finset Rider} {S : Finset Ray} {ξ : Rider → ℕ}
  {M L C Z : ℕ} {B A : ℝ} {f g : Rider → Ray → ℂ}


theorem Ribbon.congr (h : Ribbon J S ξ f B)
    (he : ∀ i ∈ J,∀ x ∈ S,f i x=g i x) : Ribbon J S ξ g B := by
  intro α β ha
  refine Crest.Loom.move_column (h _ β ha) ?_
  intro i hi x hx
  rw [he i hi x hx]
theorem Ribbon.pin (h : Ribbon J S ξ f B) (hB : 0≤ B) (hp : Pin J S ξ g A) :
    Ribbon J S ξ (f*g) (B*A) := by
  intro α β ha
  have he : (fun i x => (f*g) i x*hRay (α i) (β i) x) =
      (fun i x => f i x*hRay (α i) (β i) x)*g := by
    funext i x
    simp only [Pi.mul_apply];ring
  rw [he]
  exact hp.2 _ _ hB (h α β ha)

theorem Ribbon.phase (h : Ribbon J S ξ f B) (a b : Rider → ℝ) (hs : Shape a) :
    Ribbon J S ξ (fun i x => f i x*hRay (a i) (b i) x) B := by
  intro α β ha
  have he : (fun i x => f i x*hRay (a i) (b i) x*hRay (α i) (β i) x) =
      (fun i x => f i x*hRay (a i+α i) (b i+β i) x) := by
    funext i x
    rw [hRay,hRay,hRay,mul_assoc,←e_add];congr 2;ring
  rw [he]
  exact h (a+α) (b+β) (hs.add ha)

theorem Ribbon.sum {κ : Type*} (I : Finset κ) {w : κ → Rider → Ray → ℂ} {K : κ → ℝ}
    (h : ∀ i ∈ I,Ribbon J S ξ (w i) (K i)) :
    Ribbon J S ξ (fun i x => ∑ j ∈ I,w j i x) (∑ j ∈ I,K j) := by
  intro α β ha b hb
  refine le_trans ?_ (sum_le_sum (s:=I) (fun j hj => h j hj α β ha b hb))
  unfold traceL
  rw [sum_comm (s:=I)]
  refine sum_le_sum fun i _ => ?_
  simp only [sum_mul]
  rw [sum_comm]
  exact norm_sum_le _ _

theorem Ribbon.multiphase {κ : Type*} (I : Finset κ)
    (a b : κ → Rider → ℝ) (r : κ → Rider → ℂ) (W : κ → ℝ)
    (h : Ribbon J S ξ f B) (hB : 0≤ B)
    (hw : ∀ j ∈ I,0 ≤ W j) (hr : ∀ j ∈ I,∀ i ∈ J,‖r j i‖ ≤ W j)
    (hs : ∀ j ∈ I,Shape (a j))
    (he : ∀ i ∈ J,∀ x ∈ S,g i x=f i x*∑ j ∈ I,hRay (a j i) (b j i) x*r j i) :
    Ribbon J S ξ g (B*∑ j ∈ I,W j) := by
  rw [mul_sum]
  have hh := Ribbon.sum (J:=J) (S:=S) (ξ:=ξ) I
    (w:=fun j => (fun i x => f i x*hRay (a j i) (b j i) x)*(fun i (_:Ray) => r j i))
    (K:=fun j => B*W j)
    (fun j hj => (h.phase (a j) (b j) (hs j hj)).pin hB (Pin.scalar _ (hw j hj) (hr j hj)))
  refine hh.congr (fun i hi x hx => ?_)
  rw [he _ hi _ hx,mul_sum]
  exact sum_congr rfl fun j _ => by simp only [Pi.mul_apply,mul_assoc]

def railGate (J : Finset Rider) (S : Finset Ray) (P : Rider → Ray → Prop) (q : ℕ) :=
  ∃ (a b t : Rider → ℝ) (m : Rider → Ray → ℕ) (K : Rider → ℕ),
    Shape a ∧ ∀ i ∈ J, ∀ x ∈ S, m i x < q ∧ K i ≤ q ∧ (P i x ↔ m i x < K i) ∧
    (m i x:ℝ)=a i*x.1+b i*x.2+t i

theorem Ribbon.mono (h : Ribbon J S ξ f B) (hBA : B ≤ A) :
    Ribbon J S ξ f A := fun α β ha b hb => (h α β ha b hb).trans hBA
set_option maxHeartbeats 500000 in
theorem Ribbon.clip {P : Rider → Ray → Prop} {q : ℕ}
    (h : Ribbon J S ξ f B) (hB : 0≤ B) (hq : 1≤ q)
    (hg : railGate J S P q) :
    Ribbon J S ξ (clipRay P f) (B*(3*(1+Real.log q))) := by
  classical
  obtain ⟨a,b,t,m,K,ha,hg⟩ := hg
  let z := fun j i => e (t i*grid q j) * (star (wave (min (K i) q) q j)/(q:ℂ))
  refine Ribbon.mono ?_ (mul_le_mul_of_nonneg_left (taperWave_sum hq) hB)
  refine h.multiphase (range q) (fun j i => a i*grid q j) (fun j i => b i*grid q j)
    z (taperWave q) hB (fun j _ => taperWave_pos _ _) ?_ (fun _ _ => ha.scale _) ?_
  · intro j hj i _
    unfold z
    rw [norm_mul,norm_e,one_mul]
    exact taperWave_le (mem_range.mp hj) (min_le_right _ _)
  intro i hi x hx
  obtain ⟨hm,hk,he,hlin⟩ := hg i hi x hx
  have hh : clipRay P f i x=f i x*(if m i x< K i then 1 else 0) := by
    simp [clipRay,he,mul_ite]
  rw [hh,hard_gate hm hk]
  exact congrArg (fun v => f i x*v) (sum_congr rfl (fun j _ => gate_rotate hlin hk))


def rails (J : Finset Rider) (S : Finset Ray) (P : Rider → Ray → Prop) (R : ℕ) :=
  ∃ a b t : Rider → ℤ, Shape (fun i => (a i:ℝ)) ∧ ∀ i ∈ J, ∀ x ∈ S,
    (a i*x.1+b i*x.2+t i).natAbs ≤ R ∧
    (P i x ↔ 0≤ a i*x.1+b i*x.2+t i)

theorem rails.gate {P : Rider → Ray → Prop} {R : ℕ} (h : rails J S P R) :
    railGate J S P (2*R+1) := by
  obtain ⟨a,b,t,ha,h⟩ := h
  refine ⟨fun i => -(a i:ℝ),fun i => -(b i:ℝ),fun i => (R:ℝ)-t i,
    fun i x => ((R:ℤ)-(a i*x.1+b i*x.2+t i)).toNat,fun _ => R+1,ha.neg,?_⟩
  intro i hi x hx
  obtain ⟨h1,h2⟩ := h i hi x hx
  dsimp only
  have h0 : 0≤(R:ℤ)-(a i*x.1+b i*x.2+t i) := by omega
  refine ⟨by omega,by omega,by rw [h2];omega,?_⟩
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0≤(R:ℤ)-(a i*x.1+b i*x.2+t i))]
  push_cast;ring

theorem Ribbon.half {P : Rider → Ray → Prop} {R : ℕ}
    (h : Ribbon J S ξ f B) (hB : 0≤ B) (hp : rails J S P R) :
    Ribbon J S ξ (clipRay P f) (B*cropRate R) :=
  h.clip hB (by omega) hp.gate

theorem Ribbon.take_trace (h : Ribbon J S ξ f B) :
    traceL J S f ≤ B := by
  have h0 := h (fun _ => 0) (fun _ => 0) (Shape.constant _) (fun _ _ => 1) (by simp)
  simpa only [hRay,mul_zero,zero_add,show e 0=1 by simp [e],mul_one] using h0

theorem Ribbon.residue {r : ℕ} (hr : r< 4)
    (h : Ribbon J S ξ f B) (hB : 0≤ B)
    (m : Rider → Ray → ℕ) (a b : Rider → ℝ)
    (ha : Shape a)
    (hm : ∀ i ∈ J,∀ x ∈ S,(m i x:ℝ)=a i*x.1+b i*x.2) :
    Ribbon J S ξ (clipRay (fun i x => m i x % 4=r) f) B := by
  classical
  let w := fun j (_:Rider) => star (ph 4 r j)/4
  have hh := h.multiphase (g:=clipRay (fun i x => m i x % 4=r) f) (range 4)
    (fun j i => a i*grid 4 j) (fun j i => b i*grid 4 j)
    w (fun _ => (1:ℝ)/4) hB (fun _ _ => by norm_num)
    (fun j _ _ _ => by unfold w;norm_num [norm_div,norm_star,ph,norm_e]) (fun _ _ => ha.scale _)
  rw [show (∑ _j ∈ range 4,(1:ℝ)/4)=1 by norm_num [nsmul_eq_mul],mul_one] at hh
  refine hh (fun i hi x hx => ?_)
  have he : clipRay (fun i x => m i x % 4=r) f i x=f i x*(if m i x % 4=r then 1 else 0) := by
    simp [clipRay,mul_ite]
  rw [he,gate_four hr]
  have hph (j : ℕ) : ph 4 (m i x) j=hRay (a i*grid 4 j) (b i*grid 4 j) x := by
    rw [ph,hRay,hm i hi x hx]
    congr 1;ring
  simp only [hph,w]


theorem Ribbon.cuts {κ : Type*} (K : Finset κ) (P : κ → Rider → Ray → Prop)
    {R : ℕ} (h : Ribbon J S ξ f B) (hB : 0≤ B)
    (hp : ∀ j ∈ K,rails J S (P j) R) :
    Ribbon J S ξ (clipRay (fun i x => ∀ j ∈ K,P j i x) f) (B*(cropRate R)^K.card) := by
  classical
  have h0 := zero_lt_one.trans_le (cropRate_one R)
  induction K using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero,mul_one]
    exact h.congr fun i _ x _ => by simp [clipRay]
  | @insert j K hj ih =>
    have hh := (ih (fun t ht => hp t (mem_insert_of_mem ht))).half (by positivity)
      (hp j (mem_insert_self _ _))
    rw [card_insert_of_notMem hj,pow_succ,←mul_assoc]
    rw [clip_join] at hh
    exact hh.congr fun i _ x _ => by simp [clipRay]


variable {Q σ : ℤ} {P : Finset Ray} {W L k r : ℕ}
theorem Crate.slanted (g : Crate Q σ W J S) {a b t : ℤ} (ha : |a|≤ W) (hb : |b|≤ W)
    (ht : |t|≤ W) :
    rails J S (fun X x => 0≤ a*(lift σ X x).1+b*(lift σ X x).2+t) (border W) := by
  refine ⟨fun X => a*X.q+b*X.b,fun X => a*σ*X.r+b*σ*X.s,fun _ => t,?_,?_⟩
  · exact ⟨a,b,0,by intro X;dsimp only;push_cast;ring⟩
  intro X hX x hx
  obtain ⟨h1,h2,h3,h4⟩ := g.dims X hX x hx
  have he :
      (a*X.q+b*X.b)*x.1+(a*σ*X.r+b*σ*X.s)*x.2+t=
      a*(lift σ X x).1+b*(lift σ X x).2+t := by simp only [lift];ring
  dsimp only
  rw [he]
  refine ⟨?_,Iff.rfl⟩
  rw [←Int.ofNat_le,Int.natCast_natAbs]
  refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) ht) ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_nonneg h2]
  exact (add_le_add_left (add_le_add (mul_le_mul ha h3 h1 (by positivity))
    (mul_le_mul hb h4 h2 (by positivity))) _).trans (by linarith [(border_bound g.one).1])

theorem Crate.rail_cell (g : Crate Q σ W J S) :
    rails J S (fun _ x => indent σ ≤ x.2) (border W) ∧
    rails J S (fun X x => (winding Q σ X+1)*x.2+indent σ ≤ x.1) (border W) := by
  have h0 := indent_nonneg σ
  have h1 : indent σ≤ 1 := by unfold indent;split <;> decide
  have hh := (border_bound g.one).2
  have hw : (1:ℤ)≤ W := by exact_mod_cast g.one
  have hw2 := sq_nonneg (W:ℤ)
  constructor
  · refine ⟨fun _ => 0,fun _ => 1,fun _ => -indent σ,Shape.constant _,?_⟩
    intro X hX x hx
    obtain ⟨_,_,ha,hb⟩ := g.body x hx
    dsimp only
    rw [←Int.ofNat_le,Int.natCast_natAbs,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,by constructor <;> intro <;> linarith⟩
  · refine ⟨fun _ => 1,fun X => -(winding Q σ X+1),fun _ => -indent σ,Shape.constant _,?_⟩
    intro X hX x hx
    obtain ⟨ha,hb,hc,hd⟩ := g.body x hx
    have h2 := (g.ready X hX).wind.1
    have ha' := mul_le_mul (add_le_add_left (g.wind X hX) 1) hd hc (by positivity)
    have hb' := mul_nonneg h2 hc
    dsimp only
    rw [←Int.ofNat_le,Int.natCast_natAbs,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,by constructor <;> intro <;> linarith⟩


theorem Crate.curtain (g : Crate Q σ W J S) (hp : Polygon P W r k)
    {ξ : Rider → ℕ} {f : Rider → Ray → ℂ} {B : ℝ}
    (h : Ribbon J S ξ f B) (hb : 0≤ B) :
    Ribbon J S ξ (clipRay (passes Q σ P) f) (B*(cropRate (border W))^(k+2)) := by
  obtain ⟨hr,a,b,t,hw,he⟩ := hp
  let F := fun i X x => 0≤ a i*(lift σ X x).1+b i*(lift σ X x).2+t i
  have hp (i : Fin k) (_ : i ∈ (univ:Finset (Fin k))) : rails J S (F i) (border W) :=
    g.slanted (hw i).1 (hw i).2.1 (hw i).2.2
  have hm (X : Rider) (hX : X ∈ J) (x : Ray) (hx : x ∈ S) :
      (((lift σ X x).2.toNat:ℕ):ℝ)=(X.b:ℝ)*x.1+σ*(X.s:ℝ)*x.2 := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (g.dims X hX x hx).2.1]
    simp [lift]
  have hres := h.residue hr hb (fun X x => (lift σ X x).2.toNat)
    (fun X => X.b) (fun X => (σ:ℝ)*X.s) Shape.base hm
  have hcut := hres.cuts univ F hb hp
  have hrate := zero_lt_one.trans_le (cropRate_one (border W))
  have h1 := hcut.half (by positivity) g.rail_cell.2
  have h2 := h1.half (by positivity) g.rail_cell.1
  rw [card_univ,Fintype.card_fin,clip_join,clip_join,clip_join,mul_assoc B,mul_assoc B,
    ←pow_succ,←pow_succ] at h2
  exact h2.congr (fun X _ x _ => by simp [clipRay,passes,Cell,F,he,and_assoc])

theorem Crate.rail_next {A : ℤ} (g : Crate A (-σ) W J S) (hL : L≤ 2*W) :
    rails J S (fun _ x => (L:ℤ)< x.1) (border W) ∧
    rails J S (fun _ x => x.2< x.1) (border W) ∧
    rails J S (fun Y x => curb Q σ Y≤ x.2) (border W) := by
  have h1 : (1:ℤ)≤ W := by exact_mod_cast g.one
  have h2 : (L:ℤ)≤ 2*W := by exact_mod_cast hL
  have h3 := (border_bound g.one).2
  have h4 := sq_nonneg (W:ℤ)
  have h5 : 2*W+1≤(border W:ℤ) := by linarith
  refine ⟨⟨fun _ => 1,fun _ => 0,fun _ => -(L:ℤ)-1,Shape.constant _,?_⟩,
    ⟨fun _ => 1,fun _ => -1,fun _ => -1,Shape.constant _,?_⟩,
    ⟨fun _ => 0,fun _ => 1,fun Y => -curb Q σ Y,Shape.constant _,?_⟩⟩
  all_goals
    intro Y hY x hx
    obtain ⟨ha,hb,hc,hd⟩ := g.body x hx
    obtain ⟨he,hf⟩ := curb_bounds Q σ Y
    dsimp only
    rw [←Int.ofNat_le,Int.natCast_natAbs,abs_le]
    simp only [one_mul,zero_mul,neg_mul]
    omega

theorem Crate.next_curtain {A : ℤ} (g : Crate A (-σ) W J S) (hp : Polygon P W r k)
    {ξ : Rider → ℕ} {f : Rider → Ray → ℂ} {B : ℝ}
    (hL : L≤ 2*W) (Q : ℤ)
    (h : Ribbon J S ξ f B) (hb : 0≤ B) :
    Ribbon J S ξ (clipRay (passed Q σ L P) f) (B*(cropRate (border W))^(k+3)) := by
  obtain ⟨hr,a,b,t,hw,he⟩ := hp
  let F := fun i X x => 0≤ a i*(lift (-σ) X x).1+b i*(lift (-σ) X x).2+t i
  have hp (i : Fin k) (_ : i ∈ (univ:Finset (Fin k))) : rails J S (F i) (border W) :=
    g.slanted (hw i).1 (hw i).2.1 (hw i).2.2
  have hm (X : Rider) (hX : X ∈ J) (x : Ray) (hx : x ∈ S) :
      (((lift (-σ) X x).2.toNat:ℕ):ℝ)=(X.b:ℝ)*x.1+(-(σ:ℝ))*(X.s:ℝ)*x.2 := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (g.dims X hX x hx).2.1]
    simp [lift]
  have hres := h.residue hr hb (fun X x => (lift (-σ) X x).2.toNat)
    (fun X => X.b) (fun X => (-(σ:ℝ))*X.s) Shape.base hm
  have hcut := hres.cuts univ F hb hp
  have hrate := zero_lt_one.trans_le (cropRate_one (border W))
  have h1 := hcut.half (by positivity) g.rail_cell.2
  have h2 := h1.half (by positivity) g.rail_cell.1
  rw [card_univ,Fintype.card_fin,clip_join,clip_join,clip_join,mul_assoc B,mul_assoc B,
    ←pow_succ,←pow_succ] at h2
  have hh := g.rail_next (Q:=Q) hL
  have h1 := hcut.half (by positivity) hh.2.2
  have h2 := h1.half (by positivity) hh.2.1
  have h3 := h2.half (by positivity) hh.1
  rw [card_univ,Fintype.card_fin,clip_join,clip_join,clip_join,clip_join,mul_assoc B,mul_assoc B,
    mul_assoc B,←pow_succ,←pow_succ,←pow_succ] at h3
  exact h3.congr (fun Y _ x _ => by simp [clipRay,passed,nextCell,F,he,and_assoc])


end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider


open Crest
variable {a : Loom} {D R t F X β H B r T : ℝ} {J : Finset Rider}
  {S : Finset Ray} {σ : ℤ} {m n : ℕ} {x y : Rider}


def fore (t h : ℝ) (α : Rider → ℝ) (x : Rider) :=
  -h*x.q-t*Real.sqrt x.level+α x
def aft (t h : ℝ) (σ : ℤ) (γ : Rider → ℝ) (x : Rider) :=
  -h*σ*x.r-t*Real.sqrt x.level*x.lean σ+γ x

namespace Scope
variable (p : Scope a J σ D R t F X)
include p

theorem returns (h : ℝ) (α γ : Rider → ℝ) (ha : Shape α) :
    repeats J a.sample (a.stamp (bank σ) (orbit a t)
      (fore t h α) (aft t h σ γ)) ≤ invoice a D R F X := by
  let u := fore t h α
  let v := aft t h σ γ
  have h0 := p.ready (S:=∅) (by simp)
  obtain ⟨f,g,k,hg⟩ := ha
  refine p.toFleet.recurrence (β:= -g) p.pulse p.gauge.1 p.gauge.2 _
    (fun _ _ => a.encoded _ _ _ _ _ (a.cell_mem _)) ?_
  intro x hx y hy he
  refine ⟨hx,hy,p.distance hx hy (h0.depth_gap hx hy he),
    p.side hx hy (h0.slope_gap hx hy he),?_⟩
  intro hq
  change x.q=y.q at hq
  have hh : u x-u y=drift t (-g) (x,y) := by
    simp only [u,fore,drift,hg,hq]
    ring
  obtain ⟨b,hb⟩ := Loom.horizontal_gap he
  change |u x-u y-b|≤ 1/(a.M:ℝ) at hb
  rw [hh] at hb
  exact (distToInt_le_abs_sub_int _ b).trans hb

theorem ribbon (h : ℝ) (hb : ∀ x ∈ S,a.Box x) (hz : Bow.Zoom a.M a.Z B)
    (e' : Profile a.area a.L (1/(a.S:ℝ)) r m n) (ht : 0≤ T)
    (hc : (J.card:ℝ)^2*invoice a D R F X*a.rip B r m n ≤ T^4) :
    Ribbon J S (a.block (bank σ)) (reflected t h a.M a.L σ)
      (Loom.bill J r m n T*Real.exp 168) := by
  intro α γ ha
  have hu := mul_le_mul_of_nonneg_left (p.returns h α γ ha) (sq_nonneg (J.card:ℝ))
  have hh := (p.ready hb).adapt hz e' ht
    ((mul_le_mul_of_nonneg_right hu (a.rip_nn hz.gain.le r m n)).trans hc)
  refine Crest.Loom.move_column hh ?_
  intro x _ y _
  simp only [fore,aft,hRay,←e_add,reflected,orbit,bank,crest,baseLine,lift]
  push_cast
  congr 1; ring

end Scope


end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
