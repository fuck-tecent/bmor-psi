import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.FareyCells

/-!
One B-transformed root packet on a true unimodular Farey grid.
A second-order exact rationalization gives the reciprocal tilt and a
uniform L1 bound for the accumulated phase remainder on the entire grid.
The sign, integral half-planes, residue gate and twist are kept.
-/

/- FareyPhase2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider

/-- The product frequency on the untransformed root packet. -/
def rootProduct (p : Ray) : ℝ := p.1*(p.2:ℝ)
def crest (σ : ℤ) (X : Rider) (x : Ray) := Real.sqrt X.level * baseLine (X.lean σ) x
def depthScale (t M L : ℝ) := 8*L^2*t/M

theorem parallelogram {q b : ℝ} (hq : 0< q) (hb : 0< b) (r s u v : ℝ) :
    (q*b)*(u+((r/q+s/b)/2)*v)^2-(q*u+r*v)*(b*u+s*v) =
      (q*s-b*r)^2*v^2/(4*(q*b)) := by
  field_simp;ring

theorem sqrt_twice {z y w : ℝ} (hz : 0< z) (hy : 0≤ y) (hw : z^2-y=w) :
    |z-Real.sqrt y-w/(2*z)| ≤ w^2/(2*z^3) := by
  have hr := Real.sqrt_nonneg y
  have hp : 0< z+Real.sqrt y := by positivity
  have h1 : z-Real.sqrt y=w/(z+Real.sqrt y) := by
    rw [eq_div_iff hp.ne']
    nlinarith [Real.sq_sqrt hy]
  have h2 : z-Real.sqrt y-w/(2*z)=w^2/(2*z*(z+Real.sqrt y)^2) := by
    rw [show z-Real.sqrt y-w/(2*z)=w*((z-Real.sqrt y)/(2*z*(z+Real.sqrt y))) by
        conv_lhs => rw [h1]
        field_simp
        ring,h1]
    field_simp
  rw [h2,abs_of_nonneg (by positivity)]
  refine div_le_div₀ (by positivity) le_rfl (by positivity) ?_
  calc
    _ = 2*z*z^2 := by ring
    _ ≤ _ := by gcongr;linarith

theorem e_distance (a b : ℝ) : ‖e a-e b‖ ≤ 8* |a-b| := by
  rw [show e a-e b=(e (a-b)-1)*e b by rw [sub_mul,one_mul,←e_add,sub_add_cancel],
    norm_mul,norm_e,mul_one]
  exact phase_eight _

variable {Q σ : ℤ} {X : Rider} {x : Ray} {D R t M L : ℝ}

theorem Ready.crest_eq (h : Ready Q σ X) (hb : 0< X.b) (x : Ray) :
    (crest σ X x)^2 - rootProduct (lift σ X x) = (x.2:ℝ)^2/(4*X.level) := by
  have hq : (0:ℝ)< X.q := by exact_mod_cast h.pos
  have hb' : (0:ℝ)< X.b := by exact_mod_cast hb
  have h1 : (X.q:ℝ)*((σ:ℝ)*X.s)-X.b*((σ:ℝ)*X.r)=σ := by
    have hd : (X.q:ℝ)*X.s-X.r*X.b=1 := by
      exact_mod_cast (show X.q*X.s-X.r*X.b=1 from h.unit)
    linear_combination (σ:ℝ)*hd
  have h2 : (σ:ℝ)^2=1 := by rcases eq_or_eq_neg_of_abs_eq h.sign with rfl|rfl <;> norm_num
  have h3 : X.lean σ = ((σ:ℝ)*X.r/X.q+(σ:ℝ)*X.s/X.b)/2 := by unfold lean;ring
  have he := parallelogram hq hb' ((σ:ℝ)*X.r) ((σ:ℝ)*X.s) x.1 x.2
  rw [h1,h2,one_mul] at he
  rw [crest,mul_pow,Real.sq_sqrt (by unfold level;positivity),baseLine,h3]
  simp only [rootProduct,lift,level]
  push_cast
  exact he

theorem Ready.positive (h : Ready Q σ X) (hq : 2≤ X.q) (hb : 0< X.b)
    (hx : RayBox M L x) :
    0≤(lift σ X x).1 ∧ 0≤(lift σ X x).2 := by
  have hm := hx.hv.trans_le hx.hvu
  have hu : 0≤ x.1 := by exact_mod_cast ((by positivity : 0≤ M/8).trans hx.lo)
  have hv : 0≤ x.2 := by exact_mod_cast hx.bot
  exact ⟨add_nonneg (mul_nonneg h.pos.le hu) (mul_nonneg h.right.le hv), add_nonneg (mul_nonneg hb.le hu) (mul_nonneg (h.lean_box hq hb).1 hv)⟩

theorem crest_subtract (hℓ : 0< X.level) (hc : 0≤ X.lean σ)
    (hx : RayBox M L x) (t : ℝ) :
    depth (depthScale t M L) X * tilt M L (X.lean σ) x =
      t*((x.2:ℝ)^2/(4*X.level)/(2*crest σ X x)) := by
  have hl := hx.hv
  have hm := hl.trans_le hx.hvu
  have h1 : 0< baseLine (X.lean σ) x :=
    lt_of_lt_of_le (show 0< M/8 by positivity)
      (hx.lo.trans (le_add_of_nonneg_right (mul_nonneg hc hx.bot)))
  have hs := Real.sqrt_pos_of_pos hℓ
  unfold depth depthScale tilt bend crest
  field_simp
  rw [Real.sq_sqrt hℓ.le];ring

theorem crest_error {m : ℝ} (hm : 0< m) {r : ℝ} (hr : 0< r)
    {z : ℝ} (hz : r*(m/8) ≤ z) {v : ℝ} (hv : 0≤ v) {l : ℝ} (hl : v≤ l) :
    (v^2/(4*r^2))^2/(2*z^3) ≤ 16*l^4/(r^7*m^3) := by
  calc
    _ ≤ (l^2/(4*r^2))^2/(2*(r*(m/8))^3) := by gcongr
    _ = _ := by field_simp;ring

theorem Ready.pulse (h : Ready Q σ X) (hq : 2≤ X.q) (hb : 0< X.b)
    (hx : RayBox M L x) (ht : 0≤ t) (w : ℝ) :
    ‖e (w-t*Real.sqrt (rootProduct (lift σ X x))) -
       e (w-t*crest σ X x+depth (depthScale t M L) X*tilt M L (X.lean σ) x)‖ ≤
      128*t*L^4/((Real.sqrt X.level)^7*M^3) := by
  have hℓ : 0< X.level := by
    unfold level
    have h0 := h.pos
    positivity
  have hc := (h.lean_box hq hb).2.2.1
  obtain ⟨ha,hb'⟩ := h.positive hq hb hx
  have hp : 0 ≤ rootProduct (lift σ X x) := by unfold rootProduct;positivity
  have hm := hx.hv.trans_le hx.hvu
  have hl := Real.sqrt_pos_of_pos hℓ
  have hlow : Real.sqrt X.level*(M/8) ≤ crest σ X x := by
    unfold crest
    exact mul_le_mul_of_nonneg_left (hx.lo.trans
      (le_add_of_nonneg_right (mul_nonneg hc hx.bot))) hl.le
  have hz := lt_of_lt_of_le (show 0< Real.sqrt X.level*(M/8) by positivity) hlow
  have hh := sqrt_twice hz hp (h.crest_eq hb x)
  have hhi := crest_error hm hl hlow hx.bot hx.top
  rw [Real.sq_sqrt hℓ.le] at hhi
  refine (e_distance _ _).trans ?_
  rw [crest_subtract hℓ hc hx,
    show w-t*Real.sqrt (rootProduct (lift σ X x)) -
        (w-t*crest σ X x+t*((x.2:ℝ)^2/(4*X.level)/(2*crest σ X x))) =
        t*(crest σ X x-Real.sqrt (rootProduct (lift σ X x))-
        (x.2:ℝ)^2/(4*X.level)/(2*crest σ X x)) by ring,
    abs_mul,abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh.trans hhi) ht)
    (by norm_num : (0:ℝ)≤ 8)).trans (by ring_nf;exact le_rfl)

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FareyCrop2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
open scoped Classical

/-- A finite integer polygon, including the fixed mod-four twist class. -/
def Polygon (P : Finset Ray) (W r k : ℕ) : Prop :=
  r< 4 ∧ ∃ A B T : Fin k → ℤ,
    (∀ i, |A i|≤ W ∧ |B i|≤ W ∧ |T i|≤ W) ∧
    ∀ p : Ray, p ∈ P ↔ (∀ i, 0≤ A i*p.1+B i*p.2+T i) ∧ p.2.toNat % 4=r

def border (W : ℕ) := 200*W^4

/-- Coordinate and winding bounds needed on the whole enclosing rectangle,
    before applying the aperture conditions. -/
structure Crate (Q σ : ℤ) (W : ℕ) (J : Finset Rider) (S : Finset Ray) : Prop where
  one : 1≤ W
  ready : ∀ X ∈ J, Ready Q σ X
  wind : ∀ X ∈ J, winding Q σ X ≤ W
  body : ∀ x ∈ S, 0≤ x.1 ∧ x.1≤ 2*(W:ℤ) ∧ 0≤ x.2 ∧ x.2≤ 2*(W:ℤ)
  dims : ∀ X ∈ J,∀ x ∈ S,0≤(lift σ X x).1 ∧ 0≤(lift σ X x).2 ∧
    (lift σ X x).1 ≤ 4*(W:ℤ)^2 ∧ (lift σ X x).2 ≤ 128*(W:ℤ)^3

variable {P S : Finset Ray} {J : Finset Rider} {Q σ : ℤ} {W r k : ℕ} {D H : ℝ} {j : ℕ}

theorem Trail.crate (g : Trail Q D H P) (hi : (σ,j) ∈ P.image (index Q))
    (hj : 2 ≤ shell j) (hD : D≤ W) (hH : H≤ W) :
    Crate Q σ W (team Q P σ j) (carriage (span H (shell j)) (span H Q)) := by
  have hQW : Q≤ W := by exact_mod_cast g.hH.trans hH
  have hr := (g.bounds hi).2
  have hm : (span H (shell j):ℝ) ≤ 2*W := by
    refine (span_range (shell_pos _) (hr.trans g.hH)).2.2.trans ?_
    exact (div_le_self (mul_nonneg (by norm_num) g.Hpos.le) (shell_one j)).trans (by gcongr)
  have hg : (span H (shell j):ℤ) ≤ 2*(W:ℤ) := by exact_mod_cast hm
  have hbody (x : Ray) (hx : x ∈ carriage (span H (shell j)) (span H Q)) :
      0≤ x.1 ∧ x.1≤ 2*(W:ℤ) ∧ 0≤ x.2 ∧ x.2≤ 2*(W:ℤ) := by
    have h := carriage_mem.mp hx
    obtain ⟨h1,h2,h3,h4⟩ := h.in_square
    exact ⟨h1,h3.trans hg,h2,by exact_mod_cast h4.trans (h.hvu.trans hm)⟩
  refine ⟨by exact_mod_cast g.hD.trans hD,fun _ hx => (g.group hx).1,?_,hbody,?_⟩
  · intro X hX
    have h := (g.group hX).1
    have hq : 1≤ X.q := h.pos
    have hh := le_mul_of_one_le_right h.wind.1 hq
    have hu := h.wind.2.1
    unfold neighbor at hu
    linarith [h.right]
  · intro X hX x hx
    obtain ⟨h,hm⟩ := g.group hX
    have hq : 2≤ X.q := by exact_mod_cast hj.trans hm.qlo
    have hd : 0< D := by linarith [g.hD]
    have hb : 0< X.b := by exact_mod_cast hm.bpos (shell_pos _) hd
    have hs := h.lean_box hq hb
    have hq' := h.small.trans hQW
    have hb' : X.b ≤ 32*(W:ℤ)^2 := by
      have hle : (X.b:ℝ) ≤ 32*(W:ℝ)^2 := by
        refine hm.bhi.trans ?_
        rw [sq,←mul_assoc]
        have hr' := hr.trans (g.hH.trans hH)
        gcongr
      exact_mod_cast hle
    obtain ⟨h1,h2,h3,h4⟩ := hbody x hx
    obtain ⟨ha,hb0⟩ := h.positive hq hb (carriage_mem.mp hx)
    refine ⟨ha,hb0,?_,?_⟩
    · simp only [lift]
      linarith [mul_le_mul hq' h2 h1 (by positivity),
        mul_le_mul (h.inside.trans hq') h4 h3 (by positivity)]
    · simp only [lift]
      linarith [mul_le_mul hb' h2 h1 (by positivity),
        mul_le_mul (hs.2.1.trans hb') h4 h3 (by positivity)]

theorem border_bound (h : 1≤ W) :
    4*(W:ℤ)^3 + 128*(W:ℤ)^4 + W ≤ (border W:ℤ) ∧
    2*(W:ℤ) + (W+1:ℤ)*(2*W)+1 ≤ (border W:ℤ) := by
  have h1 : 1 ≤ (W:ℤ) := by exact_mod_cast h
  have h2 : (W:ℤ) ≤ (W:ℤ)^4 := le_self_pow₀ h1 (by decide)
  have h3 : (W:ℤ)^2 ≤ (W:ℤ)^4 := pow_le_pow_right₀ h1 (by decide)
  have h4 : (W:ℤ)^3 ≤ (W:ℤ)^4 := pow_le_pow_right₀ h1 (by decide)
  unfold border;push_cast;constructor <;> linarith

theorem Crate.planes (g : Crate Q σ W J S) {a b t : ℤ} (ha : |a|≤ W) (hb : |b|≤ W)
    (ht : |t|≤ W) :
    halfPlane J S (fun X x => 0≤ a*(lift σ X x).1+b*(lift σ X x).2+t) (border W) := by
  refine ⟨fun X => a*X.q+b*X.b,fun X => a*σ*X.r+b*σ*X.s,fun _ => t,?_⟩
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

theorem Crate.cell_planes (g : Crate Q σ W J S) :
    halfPlane J S (fun _ x => indent σ ≤ x.2) (border W) ∧
    halfPlane J S (fun X x => (winding Q σ X+1)*x.2+indent σ ≤ x.1) (border W) := by
  have h0 := indent_nonneg σ
  have h1 : indent σ≤ 1 := by unfold indent;split <;> decide
  have hh := (border_bound g.one).2
  have hw : (1:ℤ)≤ W := by exact_mod_cast g.one
  have hw2 := sq_nonneg (W:ℤ)
  constructor
  · refine ⟨fun _ => 0,fun _ => 1,fun _ => -indent σ,?_⟩
    intro X hX x hx
    obtain ⟨_,_,ha,hb⟩ := g.body x hx
    dsimp only
    rw [←Int.ofNat_le,Int.natCast_natAbs,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,by constructor <;> intro <;> linarith⟩
  · refine ⟨fun _ => 1,fun X => -(winding Q σ X+1),fun _ => -indent σ,?_⟩
    intro X hX x hx
    obtain ⟨ha,hb,hc,hd⟩ := g.body x hx
    have h2 := (g.ready X hX).wind.1
    have ha' := mul_le_mul (add_le_add_left (g.wind X hX) 1) hd hc (by positivity)
    have hb' := mul_nonneg h2 hc
    dsimp only
    rw [←Int.ofNat_le,Int.natCast_natAbs,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,by constructor <;> intro <;> linarith⟩


theorem Crate.clip (g : Crate Q σ W J S) (hp : Polygon P W r k)
    {ξ : Rider → ℕ} {f : Rider → Ray → ℂ} {B : ℝ}
    (h : HorizontalCap J S ξ f B) (hb : 0≤ B) :
    HorizontalCap J S ξ (clipRay (passes Q σ P) f) (B*(cropRate (border W))^(k+2)) := by
  obtain ⟨hr,a,b,t,hw,he⟩ := hp
  let F := fun i X x => 0≤ a i*(lift σ X x).1+b i*(lift σ X x).2+t i
  have hp (i : Fin k) (_ : i ∈ (univ:Finset (Fin k))) : halfPlane J S (F i) (border W) :=
    g.planes (hw i).1 (hw i).2.1 (hw i).2.2
  have hm (X : Rider) (hX : X ∈ J) (x : Ray) (hx : x ∈ S) :
      (((lift σ X x).2.toNat:ℕ):ℝ)=(X.b:ℝ)*x.1+σ*(X.s:ℝ)*x.2 := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (g.dims X hX x hx).2.1]
    simp [lift]
  have hres := h.residue hr hb (fun X x => (lift σ X x).2.toNat)
    (fun X => X.b) (fun X => (σ:ℝ)*X.s) hm
  have hcut := hres.cuts univ F hb hp
  have hrate := zero_lt_one.trans_le (cropRate_one (border W))
  have h1 := hcut.half (by positivity) g.cell_planes.2
  have h2 := h1.half (by positivity) g.cell_planes.1
  rw [card_univ,Fintype.card_fin,clip_join,clip_join,clip_join,mul_assoc B,mul_assoc B,
    ←pow_succ,←pow_succ] at h2
  exact h2.congr (fun X _ x _ => by simp [clipRay,passes,Cell,F,he,and_assoc])

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FareyDirect -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
open scoped Classical

def tone (t a : ℝ) (p : Ray) := e (a*p.1+t*Real.sqrt (rootProduct p))
def mirror (t a : ℝ) (σ : ℤ) (X : Rider) (x : Ray) :=
  e (-a*(lift σ X x).1-t*Real.sqrt (rootProduct (lift σ X x)))
def reflected (t a M L : ℝ) (σ : ℤ) (X : Rider) (x : Ray) :=
  e (-a*(lift σ X x).1-t*crest σ X x+
    depth (depthScale t M L) X*tilt M L (X.lean σ) x)

variable {Q σ : ℤ} {X : Rider} {J : Finset Rider} {P S : Finset Ray}
  {D R H t a F B E : ℝ} {M L C Z W r k j : ℕ}

theorem Focus.rephase (h : Focus J σ D R (depthScale t M L) F C Z)
    (hl : 1≤ L) (hml : L≤ M) (hmc : M^2 ≤ C) (hmz : M*L^2 ≤ Z)
    (hc : 16≤ C) (hs : Z*L ≤ M*C) (hb : ∀ x ∈ S,RayBox M L x)
    (hB : 0≤ B) (hcost : freight D R M L C Z ≤ B^4) (a : ℝ) :
    HorizontalCap J S (hue C σ) (reflected t a M L σ) (B*Real.exp 160) := by
  have hh := h.estimate hl hml hmc hmz hc hs hb hB hcost
  let α := fun X : Rider => -a*X.q-t*Real.sqrt X.level
  let β := fun X : Rider => -a*σ*X.r-t*Real.sqrt X.level*X.lean σ
  refine (hh.phase α β).congr ?_
  intro X _ x _
  simp only [hRay,←e_add,reflected,α,β,crest,baseLine,lift]
  push_cast
  congr 1;ring

theorem packet_error {f g : Rider → Ray → ℂ} {A : Rider → Ray → Prop}
    (he : ∀ X ∈ J,∀ x ∈ S, ‖f X x-g X x‖ ≤ E) (hE : 0≤ E) :
    traceL J S (clipRay A f) ≤ traceL J S (clipRay A g)+(J.card:ℝ)*S.card*E := by
  unfold traceL
  rw [mul_assoc,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  refine sum_le_sum fun X hX => sub_le_iff_le_add'.mp ?_
  refine le_trans (norm_sub_norm_le _ _) ?_
  rw [←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
  refine le_trans (norm_sum_le _ _) (sum_le_sum ?_)
  intro x hx
  by_cases h : A X x
  · simpa only [clipRay,ite_eq_left h] using he X hX x hx
  · simpa [clipRay,h] using hE

theorem Trail.mirror (g : Trail Q D H P) (σ : ℤ) (j : ℕ) (t a : ℝ) :
    ‖∑ p ∈ route Q P σ j,tone t a p‖ ≤
      traceL (team Q P σ j) (carriage (span H (shell j)) (span H Q))
        (clipRay (passes Q σ P) (Rider.mirror t a σ)) := by
  rw [←norm_star,star_sum,g.dispatch]
  refine (norm_sum_le _ _).trans_eq ?_
  unfold traceL
  refine sum_congr rfl fun X _ => congrArg norm (sum_congr rfl fun x _ => ?_)
  by_cases h : passes Q σ P X x
  · simp [clipRay,h,tone,Rider.mirror,e_neg]
    congr 1;ring
  · simp [clipRay,h]

theorem Trail.direct (g : Trail Q D H P)
    (hi : (σ,j) ∈ P.image (index Q)) (hj : 2 ≤ shell j)
    (hp : Polygon P W r k) (hD : D≤ W) (hH : H≤ W)
    (hM : M=span H (shell j)) (hL : L=span H Q)
    (h : Focus (team Q P σ j) σ D (shell j) (depthScale t M L) F C Z)
    (hmc : M^2 ≤ C) (hmz : M*L^2 ≤ Z)
    (hc : 16≤ C) (hs : Z*L ≤ M*C)
    (hB : 0≤ B) (hcost : freight D (shell j) M L C Z ≤ B^4)
    (hE : 0≤ E) (he : ∀ X ∈ team Q P σ j,
      128*t*L^4/((Real.sqrt X.level)^7*M^3) ≤ E)
    (ht : 0≤ t) (a : ℝ) :
    ‖∑ p ∈ route Q P σ j,tone t a p‖ ≤
      B*Real.exp 160*(cropRate (border W))^(k+2)+1188*D*(shell j)^2*M*L*E := by
  have hr := (g.bounds hi).2
  have hq := (shell_pos j).trans_le hr
  have hl : 1≤ L := hL ▸ (span_range hq g.hH).1
  have hm : L≤ M := by rw [hL,hM];exact span_order (shell_pos j) hr g.Hpos
  have box (x : Ray) (hx : x ∈ carriage M L) := carriage_mem.mp hx
  have hmain := h.rephase hl hm hmc hmz hc hs box hB hcost a
  have hcrate := g.crate hi hj hD hH
  have htrace := g.mirror σ j t a
  rw [←hM,←hL] at hcrate htrace
  have hap := (hcrate.clip hp hmain (by positivity)).take_trace
  have herr (X : Rider) (hX : X ∈ team Q P σ j) (x : Ray) (hx : x ∈ carriage M L) :
      ‖Rider.mirror t a σ X x-reflected t a M L σ X x‖ ≤ E := by
    obtain ⟨h1,h2⟩ := g.group hX
    have hq2 : 2≤ X.q := by exact_mod_cast hj.trans h2.qlo
    have hb : 0< X.b := by exact_mod_cast h2.bpos (shell_pos j) (by linarith [g.hD])
    exact (h1.pulse hq2 hb (box x hx) ht (-a*(lift σ X x).1)).trans (he X hX)
  refine htrace.trans ((packet_error herr hE).trans (add_le_add hap ?_))
  have hd0 : 0< D := by linarith [g.hD]
  refine mul_le_mul_of_nonneg_right ?_ hE
  refine (mul_le_mul h.toFleet.card (carriage_card hl (hl.trans hm)) (by positivity)
    (by positivity)).trans ?_
  ring_nf
  exact le_rfl

theorem Trail.loose (g : Trail Q D H P) (hi : (σ,j) ∈ P.image (index Q)) (t a : ℝ) :
    ‖∑ p ∈ route Q P σ j,tone t a p‖ ≤
      1188*D*(shell j)^2*(span H (shell j))*(span H Q) := by
  refine le_trans (norm_sum_le _ _) ?_
  simpa [tone,norm_e] using g.route_size hi

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
