import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.SwitchFlank

/-!
Euclidean recentering of short-denominator Farey cells. For u=d v+w,
q'=d q+σ r> Q and the transverse denominator becomes q. The exact transformed
gate keeps the integral tie w=0 iff the old side admitted it. Short and long
ranges split disjointly, including v=0 on the short side. The original
denominator count bounds the size of each recentered family.
-/

/- RotateEuclid2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider
open scoped Classical
variable {Q σ : ℤ} {L j i W r k M C Z : ℕ} {X Y : Rider} {p x y : Ray} {P S : Finset Ray}
  {D H R T t a E F B : ℝ} {J : Finset Rider}


/-- Replace the nearer Farey basis by its neighbor on the other side of p.
The old denominator, not the new one, becomes the transverse vector. -/
def pivot (σ : ℤ) (X : Rider) (d : ℤ) : Rider :=
  ⟨d*X.q+σ*X.r, d*X.b+σ*X.s, -σ*X.q,-σ*X.b⟩

def step (x : Ray) := x.1/x.2
def rotate (x : Ray) : Ray := (x.2,x.1 % x.2)
def reverseStep (d : ℤ) (y : Ray) : Ray := (d*y.1+y.2,y.1)

def curb (Q σ : ℤ) (Y : Rider) : ℤ :=
  if Y.q≤ Q+ -σ*Y.r then indent σ else 0

def nextCell (Q σ : ℤ) (L : ℕ) (Y : Rider) (y : Ray) : Prop :=
  (L:ℤ)< y.1 ∧ y.2< y.1 ∧ curb Q σ Y ≤ y.2

theorem unit_pivot (h : Ready Q σ X) (d : ℤ) : (pivot σ X d).det=1 := by
  have hu := h.unit
  unfold det at hu
  rcases eq_or_eq_neg_of_abs_eq h.sign with rfl|rfl <;>
    simp only [det,pivot] <;> linear_combination hu

theorem pivot_cross (h : |σ|=1) (X : Rider) (d : ℤ) :
    -σ*(pivot σ X d).r=X.q ∧ -σ*(pivot σ X d).s=X.b := by
  rcases eq_or_eq_neg_of_abs_eq h with rfl|rfl <;> simp [pivot]

theorem lift_reverse (h : |σ|=1) (X : Rider) (d : ℤ) (y : Ray) :
    lift σ X (reverseStep d y)=lift (-σ) (pivot σ X d) y := by
  have hc := pivot_cross h X d
  simp only [lift,hc.1,hc.2,reverseStep]
  ext <;> simp only [pivot] <;> ring

theorem step_reverse (d : ℤ) (hv : 0< y.1) (hw : 0≤ y.2) (hh : y.2< y.1) :
    step (reverseStep d y) = d ∧ rotate (reverseStep d y) = y := by
  simp only [step,rotate,reverseStep]
  have h1 : (d*y.1+y.2)/y.1=d := by
    rw [add_comm,Int.add_mul_ediv_right _ _ hv.ne',Int.ediv_eq_zero_of_lt hw hh,zero_add]
  have h2 : (d*y.1+y.2) % y.1 = y.2 := by rw [Int.emod_def,h1];ring
  exact ⟨h1,by rw [h2]⟩

theorem reverse_rotate (x : Ray) : reverseStep (step x) (rotate x)=x := by
  ext
  · simp only [reverseStep,step,rotate];rw [Int.emod_def];ring
  rfl

theorem Ready.beyond (h : Ready Q σ X) {d : ℤ} :
    Q<(pivot σ X d).q ↔ winding Q σ X+1≤ d := by
  obtain ⟨_,h1,h2⟩ := h.wind
  unfold neighbor at h1 h2
  simp only [pivot]
  constructor
  · intro he
    by_contra! hh
    have h3 := mul_le_mul_of_nonneg_right (show d≤ winding Q σ X by omega) h.pos.le
    linarith
  intro he
  have h3 := mul_le_mul_of_nonneg_right he h.pos.le
  linarith

theorem Ready.pivot_ready (h : Ready Q σ X) {d A : ℤ} (hb : Q<(pivot σ X d).q)
    (ha : (pivot σ X d).q≤ A) : Ready A (-σ) (pivot σ X d) := by
  refine ⟨by rw [abs_neg,h.sign],unit_pivot h d,lt_trans (h.pos.trans_le h.small) hb,ha,?_,?_⟩
  · rw [(pivot_cross h.sign X d).1];exact h.pos
  rw [(pivot_cross h.sign X d).1];exact h.small.trans hb.le

theorem Ready.cell_reverse (h : Ready Q σ X) {d : ℤ} (hb : Q<(pivot σ X d).q)
    (hL : (L:ℤ)< y.1) (hw : 0≤ y.2) (hh : y.2< y.1) :
    Cell Q σ X (reverseStep d y) ↔ nextCell Q σ L (pivot σ X d) y := by
  have hd := h.beyond.mp hb
  have hv : 1≤ y.1 := by omega
  have hi : indent σ≤ 1 := by unfold indent;split <;> decide
  simp only [Cell,reverseStep,nextCell,hL,hh,true_and,curb,(pivot_cross h.sign X d).1]
  by_cases he : d=winding Q σ X+1
  · subst d
    have hq : (pivot σ X (winding Q σ X+1)).q≤ Q+X.q := by
      have hq := h.wind.2.1
      unfold neighbor at hq
      simp only [pivot];linarith
    rw [ite_eq_left hq]
    omega
  have hd' : winding Q σ X+1+1≤ d := by omega
  have hq : ¬(pivot σ X d).q≤ Q+X.q := by
    have hq := h.wind.2.2
    unfold neighbor at hq
    simp only [pivot]
    linarith [mul_le_mul_of_nonneg_right hd' h.pos.le]
  rw [ite_eq_right hq]
  exact iff_of_true ⟨by omega,by linarith [mul_le_mul_of_nonneg_right hd' (by omega : 0≤ y.1)]⟩ hw

theorem rotate_cell (h : Ready Q σ X) (hc : Cell Q σ X x) (hL : (L:ℤ)< x.2) :
    Q<(pivot σ X (step x)).q ∧ nextCell Q σ L (pivot σ X (step x)) (rotate x) := by
  have hv : 0< x.2 := by omega
  have hb : Q<(pivot σ X (step x)).q := h.beyond.mpr
    ((Int.le_ediv_iff_mul_le hv).mpr (by linarith [hc.2,indent_nonneg σ]))
  refine ⟨hb,(h.cell_reverse hb hL (Int.emod_nonneg x.1 hv.ne')
    (Int.emod_lt_of_pos x.1 hv)).mp ?_⟩
  rw [reverse_rotate];exact hc


theorem curb_bounds (Q σ : ℤ) (Y : Rider) : 0≤ curb Q σ Y ∧ curb Q σ Y≤ 1 := by
  unfold curb indent;split_ifs <;> omega

theorem next_coords (h : nextCell Q σ L Y y) :
    0< y.1 ∧ 0≤ y.2 ∧ y.2< y.1 :=
  ⟨lt_of_le_of_lt (by positivity) h.1,(curb_bounds _ _ _).1.trans h.2.2,h.2.1⟩

theorem pivot_start (h : Ready Q σ X) {d : ℤ} (hb : Q<(pivot σ X d).q)
    (hc : nextCell Q σ L (pivot σ X d) y) :
    Assigned Q σ X (lift (-σ) (pivot σ X d) y) ∧
      lower σ X (lift (-σ) (pivot σ X d) y)=reverseStep d y := by
  have he : lower σ X (lift (-σ) (pivot σ X d) y)=reverseStep d y := by
    rw [←lift_reverse h.sign,lower_lift h.sign h.unit]
  refine ⟨⟨h,?_⟩,he⟩
  rw [he]
  exact (h.cell_reverse hb hc.1 (next_coords hc).2.1 hc.2.1).mpr hc

def passed (Q σ : ℤ) (L : ℕ) (P : Finset Ray) (Y : Rider) (y : Ray) :=
  nextCell Q σ L Y y ∧ lift (-σ) Y y ∈ P

def shortLeg (Q σ : ℤ) (p : Ray) := (embark Q σ p).2.2
def nextRider (Q σ : ℤ) (p : Ray) :=
  pivot σ (station Q p).2 (step (embark Q σ p).2)
def nextRay (Q σ : ℤ) (p : Ray) := rotate (embark Q σ p).2
def nextIndex (Q σ : ℤ) (p : Ray) := (nextRider Q σ p).q.toNat.log2
def shortPart (Q σ : ℤ) (P : Finset Ray) (j L : ℕ) :=
  (route Q P σ j).filter (fun p => shortLeg Q σ p≤ L)
def longPart (Q σ : ℤ) (P : Finset Ray) (j L : ℕ) :=
  (route Q P σ j).filter (fun p => (L:ℤ)< shortLeg Q σ p)
def classPart (Q σ : ℤ) (P : Finset Ray) (j L i : ℕ) :=
  (longPart Q σ P j L).filter (fun p => nextIndex Q σ p=i)
def newTeam (Q σ : ℤ) (P : Finset Ray) (j L i : ℕ) :=
  (classPart Q σ P j L i).image (nextRider Q σ)

theorem Trail.pivot_forward (g : Trail Q D H P) (hp : p ∈ longPart Q σ P j L) :
    Q<(nextRider Q σ p).q ∧ passed Q σ L P (nextRider Q σ p) (nextRay Q σ p) ∧
      lift (-σ) (nextRider Q σ p) (nextRay Q σ p)=p := by
  obtain ⟨hp,hL⟩ := mem_filter.mp hp
  have h := (g.lane hp).1
  obtain ⟨hb,hc⟩ := rotate_cell h.1 h.2 hL
  have he : lift (-σ) (nextRider Q σ p) (nextRay Q σ p)=p := by
    rw [nextRider,nextRay,←lift_reverse h.1.sign,reverse_rotate]
    exact g.to_ray hp
  exact ⟨hb,⟨hc,he.symm ▸ (mem_filter.mp hp).1⟩,he⟩

theorem Trail.pivot_inverse (g : Trail Q D H P) (hy : Y ∈ newTeam Q σ P j L i)
    (h : passed Q σ L P Y y) :
    let p := lift (-σ) Y y
    p ∈ classPart Q σ P j L i ∧ nextRider Q σ p=Y ∧ nextRay Q σ p=y := by
  obtain ⟨p0,h0,rfl⟩ := mem_image.mp hy
  obtain ⟨h0,hi⟩ := mem_filter.mp h0
  have hb := (g.pivot_forward h0).1
  have hp := (mem_filter.mp h0).1
  have hs := (g.lane hp).1.1
  obtain ⟨ha,he⟩ := pivot_start hs hb h.1
  let p := lift (-σ) (nextRider Q σ p0) y
  have hm : p ∈ P := h.2
  have hs' : station Q p=(σ,(station Q p0).2) := station_eq ha ((g.cone p hm).npos g.Hpos)
  have hi0 : (station Q p0).2.q.toNat.log2=j := (Prod.mk.inj (mem_filter.mp hp).2).2
  have hr : p ∈ route Q P σ j := mem_filter.mpr ⟨hm,by simp [index,hs',hi0]⟩
  have he' : (embark Q σ p).2=reverseStep (step (embark Q σ p0).2) y := by
    simp only [embark,hs'];exact he
  obtain ⟨hv,hw,hh⟩ := next_coords h.1
  obtain ⟨hst,hro⟩ := step_reverse (step (embark Q σ p0).2) hv hw hh
  have hn : nextRider Q σ p=nextRider Q σ p0 := by
    rw [nextRider,he',hst,hs'];rfl
  have hL : (L:ℤ)< shortLeg Q σ p := by rw [shortLeg,he'];exact h.1.1
  have hn' : nextIndex Q σ p=i := by rw [nextIndex,hn];exact hi
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hL⟩,hn'⟩,hn,by
    change nextRay Q σ p=y
    rw [nextRay,he',hro]⟩

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RotateLanding4 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider
open scoped Classical
variable {Q σ : ℤ} {L j i W r k M C Z : ℕ} {X Y : Rider} {p x y : Ray} {P S : Finset Ray}
  {D H R T t a E F B : ℝ} {J : Finset Rider}


theorem rider_shell {q : ℤ} (hq : 0< q) (hi : q.toNat.log2=i) :
    shell i ≤ q ∧ (q:ℝ)≤ 2*shell i := by
  subst i
  have hl := Nat.log2_self_le (by omega : q.toNat≠0)
  have hu := Nat.lt_log2_self (n:=q.toNat)
  rw [pow_succ,mul_comm] at hu
  have hq' : ((q.toNat:ℕ):ℝ)=(q:ℝ) := by rw [←Int.cast_natCast,Int.toNat_of_nonneg hq.le]
  unfold shell
  constructor
  · rw [←hq'];exact_mod_cast hl
  · rw [←hq'];exact_mod_cast hu.le

theorem next_first (hb : Q< Y.q) (hQ : 16≤ Q)
    (hu : Y.det=1) (hs : |σ|=1) (h : 0< -σ*Y.r) (hr : -σ*Y.r ≤ Q)
    (hc : nextCell Q σ L Y y) (he : lift (-σ) Y y=p) :
    Y.q*y.1 ≤ p.1 ∧ p.1≤ 2*Y.q*y.1 ∧
      16*|Y.q*p.2-Y.b*p.1|< p.1 := by
  obtain ⟨hv,hw,hh⟩ := next_coords hc
  have h1 : p.1=Y.q*y.1+ -σ*Y.r*y.2 := by rw [←he];rfl
  have h2 := mul_nonneg h.le hw
  have h3 := mul_le_mul (hr.trans hb.le) hh.le hw (by linarith)
  have h4 : |Y.q*p.2-Y.b*p.1|=y.2 := by
    have h5 : Y.q*p.2-Y.b*p.1= -σ*y.2 := by
      rw [←he];simp only [lift]
      unfold det at hu
      linear_combination -σ*y.2*hu
    rw [h5,abs_mul,abs_neg,hs,abs_of_nonneg hw,one_mul]
  rw [h4];exact ⟨by linarith,by linarith,by linarith [mul_le_mul_of_nonneg_right (hQ.trans hb.le) hv.le]⟩

theorem next_mark (hc : Cone D H p) (hD : 1≤ D) (hH : 0< H)
    (hq0 : 0< Y.q) (hunit : Y.det=1) (h16' : 16*|Y.q*p.2-Y.b*p.1|< p.1)
    (hl : R ≤ Y.q) (hu : (Y.q:ℝ) ≤ 2*R) : Mark D R Y := by
  have hn := hc.npos hH
  have hnr : (0:ℝ)< p.1 := by exact_mod_cast hn
  have hq : (1:ℝ)≤ Y.q := by exact_mod_cast hq0
  have h16 : (16:ℝ)* |(Y.q:ℝ)*p.2-Y.b*p.1| < p.1 := by exact_mod_cast h16'
  have hqD := one_le_mul_of_one_le_of_one_le hD hq
  have hD0 : 0< D := by linarith
  have hnD := le_mul_of_one_le_left hnr.le hqD
  have hq0 : (0:ℝ)≤ Y.q := by linarith
  have hr : 0< R := by linarith
  have h1 := mul_le_mul_of_nonneg_left hc.bot hq0
  have h2 := mul_le_mul_of_nonneg_left hc.top hq0
  refine ⟨hunit,hl,hu,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hnr
    linarith [le_abs_self ((Y.q:ℝ)*p.2-Y.b*p.1),mul_le_mul_of_nonneg_right hl
      (show 0≤ D*p.1 by positivity),mul_nonneg (show 0≤ D*R by positivity) hnr.le]
  · apply le_of_mul_le_mul_right _ hnr
    linarith [neg_le_abs ((Y.q:ℝ)*p.2-Y.b*p.1),mul_le_mul_of_nonneg_right hu
      (show 0≤ D*p.1 by positivity),mul_nonneg (show 0≤ D*R by positivity) hnr.le]

theorem next_box (hR : 0< R) (hH : R≤ H) (hc : Cone D H p)
    (hY : Mark D R Y) (hv : 0< y.1) (hw : 0≤ y.2) (hh : y.2< y.1)
    (ha : Y.q*y.1 ≤ p.1) (hb : p.1≤ 2*Y.q*y.1) :
    y ∈ carriage (span H R) (span H R) := by
  have hq : (0:ℝ)< Y.q := hY.qpos hR
  have hv0 : (0:ℝ)≤ y.1 := by exact_mod_cast hv.le
  have ha' : (Y.q:ℝ)*y.1 ≤ p.1 := by exact_mod_cast ha
  have hb' : (p.1:ℝ)≤ 2*Y.q*(y.1:ℝ) := by exact_mod_cast hb
  have hl : (span H R:ℝ)≤ 8*y.1 := by
    refine (span_range hR hH).2.2.trans ((div_le_iff₀ hR).mpr ?_)
    linarith [mul_le_mul_of_nonneg_right hY.qhi hv0,hc.lo]
  have hu : (y.1:ℝ) ≤ span H R := by
    have h1 : (y.1:ℝ)≤ 2*H/R := (le_div_iff₀ hR).mpr
      (by linarith [mul_le_mul_of_nonneg_right hY.qlo hv0,hc.hi])
    have hy : (y.1.toNat:ℝ)=(y.1:ℝ) := by rw [←Int.cast_natCast,Int.toNat_of_nonneg hv.le]
    rw [←hy] at h1 ⊢
    exact_mod_cast Nat.le_floor h1
  exact carriage_mem.mpr ⟨by exact_mod_cast (show 0< span H R from (span_range hR hH).1),
    le_rfl,(div_le_iff₀ (by norm_num)).mpr (by linarith),hu,
    by exact_mod_cast hw,(by exact_mod_cast hh.le : (y.2:ℝ)≤ y.1).trans hu⟩

structure Landed (Q σ : ℤ) (D H R : ℝ) (L : ℕ) (Y : Rider) (y : Ray) : Prop where
  ready : Ready ⌊H⌋ (-σ) Y
  mark : Mark D R Y
  lead : Q< Y.q
  lane : y ∈ carriage (span H R) (span H R)
  crown : (Y.q:ℝ)*(L+1)≤ 2*H

theorem Trail.landed (g : Trail Q D H P) (hL : 1≤ L) (hp : p ∈ classPart Q σ P j L i) :
    Landed Q σ D H (shell i) L (nextRider Q σ p) (nextRay Q σ p) := by
  obtain ⟨hl,hi⟩ := mem_filter.mp hp
  obtain ⟨hb,hc,he⟩ := g.pivot_forward hl
  let Y := nextRider Q σ p
  let y := nextRay Q σ p
  have hr := (mem_filter.mp hl).1
  have h := (g.lane hr).1.1
  have hm := g.cone p (mem_filter.mp hr).1
  have hq : 0< Y.q := h.pos.trans_le (h.small.trans hb.le)
  have hn : Y.det=1 := unit_pivot h _
  have h1 : -σ*Y.r=(station Q p).2.q := (pivot_cross h.sign _ _).1
  obtain ⟨h2,h3,h4⟩ := next_first hb g.hQ hn h.sign (h1.symm ▸ h.pos)
    (h1.symm ▸ h.small) hc.1 he
  obtain ⟨hv,hw,hh⟩ := next_coords hc.1
  have hy : (L:ℤ)+1 ≤ y.1 := by exact Int.add_one_le_of_lt hc.1.1
  have h5 : Y.q*((L:ℤ)+1) ≤ p.1 := (mul_le_mul_of_nonneg_left hy hq.le).trans h2
  have h6 : (Y.q:ℝ)*(L+1)≤ 2*H := (by exact_mod_cast h5 : (Y.q:ℝ)*(L+1) ≤ p.1).trans hm.hi
  have h7 : (Y.q:ℝ) ≤ H := by
    have hu : (2:ℝ)≤ L+1 := by exact_mod_cast (show 2≤ L+1 by omega)
    linarith [mul_le_mul_of_nonneg_left hu (by exact_mod_cast hq.le : (0:ℝ) ≤ Y.q)]
  obtain ⟨hl',hu'⟩ := rider_shell hq hi
  have hmark := next_mark hm g.hD g.Hpos hq hn h4 hl' hu'
  exact ⟨h.pivot_ready hb (Int.le_floor.mpr h7),hmark,hb,
    next_box (shell_pos _) (hl'.trans h7) hm hmark hv hw hh h2 h3,h6⟩


theorem Trail.new_group (g : Trail Q D H P) (hL : 1≤ L)
    (hy : Y ∈ newTeam Q σ P j L i) :
    Ready ⌊H⌋ (-σ) Y ∧ Mark D (shell i) Y ∧ Q< Y.q ∧ (Y.q:ℝ)*(L+1)≤ 2*H := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  have h := g.landed hL hp
  exact ⟨h.ready,h.mark,h.lead,h.crown⟩

theorem Trail.new_fleet (g : Trail Q D H P) (hL : 1≤ L) (σ : ℤ) (j i : ℕ) :
    Fleet D (shell i) (newTeam Q σ P j L i) :=
  ⟨g.hD,by linarith [shell_one i],fun _ hi => (g.new_group hL hi).2.1,
    fun _ hi _ hk => (g.new_group hL hi).1.same (g.new_group hL hk).1⟩

theorem Trail.new_total (g : Trail Q D H P) (hL : 1≤ L) (σ : ℤ) (j i : ℕ)
    (f : Ray → ℂ) :
    (∑ p ∈ classPart Q σ P j L i,f p) =
      ∑ Y ∈ newTeam Q σ P j L i,∑ y ∈ carriage (span H (shell i)) (span H (shell i)),
        clipRay (passed Q σ L P) (fun Y y => f (lift (-σ) Y y)) Y y := by
  let S := (newTeam Q σ P j L i ×ˢ carriage (span H (shell i)) (span H (shell i))).filter
    (fun u => passed Q σ L P u.1 u.2)
  let A := fun p => (nextRider Q σ p,nextRay Q σ p)
  let B := fun u : Rider × Ray => lift (-σ) u.1 u.2
  have hA (p : Ray) (hp : p ∈ classPart Q σ P j L i) : A p ∈ S :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem (nextRider Q σ) hp,(g.landed hL hp).lane⟩,
      (g.pivot_forward (mem_filter.mp hp).1).2.1⟩
  have hB (u : Rider × Ray) (hu : u ∈ S) : B u ∈ classPart Q σ P j L i ∧ A (B u)=u := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hu
    have he := g.pivot_inverse (mem_product.mp h1).1 h2
    exact ⟨he.1,Prod.ext he.2.1 he.2.2⟩
  have h (p : Ray) (hp : p ∈ classPart Q σ P j L i) : B (A p)=p :=
    (g.pivot_forward (mem_filter.mp hp).1).2.2
  have he : (∑ p ∈ classPart Q σ P j L i,f p) = ∑ t ∈ S,f (B t) :=
    sum_bij' (fun p _ => A p) (fun u _ => B u)
      hA (fun _ hu => (hB _ hu).1) h (fun _ hu => (hB _ hu).2) (fun _ hp => by rw [h _ hp])
  rw [he]
  unfold S
  rw [sum_filter,sum_product]
  rfl


theorem Trail.short_total (g : Trail Q D H P) (hL : 1≤ L)
    (hL' : L≤ span H Q) (σ : ℤ) (j : ℕ) (f : Ray → ℂ) :
    (∑ p ∈ shortPart Q σ P j L,f p) =
      ∑ X ∈ team Q P σ j,∑ x ∈ carriage (span H (shell j)) L,
        clipRay (passes Q σ P) (fun X x => f (lift σ X x)) X x := by
  let S := (team Q P σ j ×ˢ carriage (span H (shell j)) L).filter
    (fun u => passes Q σ P u.1 u.2)
  have hA (p : Ray) (hp : p ∈ shortPart Q σ P j L) : embark Q σ p ∈ S := by
    obtain ⟨hp,hpL⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_filter.mp (g.load hp)
    obtain ⟨h3,h4⟩ := mem_product.mp h1
    obtain ⟨_,h6,h7,h8,h9,_⟩ := carriage_mem.mp h4
    have hlr : (L:ℝ)≤ span H Q := by exact_mod_cast hL'
    have hleg : ((embark Q σ p).2.2:ℝ) ≤ L := by unfold shortLeg at hpL;exact_mod_cast hpL
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h3,carriage_mem.mpr
      ⟨by positivity,hlr.trans h6,h7,h8,h9,hleg⟩⟩,h2⟩
  have hB (u : Rider × Ray) (hu : u ∈ S) :
      unload σ u ∈ shortPart Q σ P j L ∧ embark Q σ (unload σ u)=u := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hu
    obtain ⟨h3,h4⟩ := mem_product.mp h1
    have h5 := (g.group h3).1
    obtain ⟨_,h6,h7,h8,h9,h10⟩ := carriage_mem.mp h4
    have h11 : span H Q≤ span H (shell j) := span_order (shell_pos j) ((g.group h3).2.qlo.trans
      (by exact_mod_cast h5.small)) g.Hpos
    have h12 : u ∈ shipment Q σ P H j := mem_filter.mpr ⟨mem_product.mpr ⟨h3,
      carriage_mem.mpr ⟨by exact_mod_cast (show 0< span H (Q:ℝ) from hL.trans hL'),
        by exact_mod_cast h11,h7,h8,h9,h10.trans (by exact_mod_cast hL')⟩⟩,h2⟩
    obtain ⟨h13,h14⟩ := g.ship h12
    exact ⟨mem_filter.mpr ⟨h13,by rw [shortLeg,h14];exact_mod_cast h10⟩,h14⟩
  have h (p : Ray) (hp : p ∈ shortPart Q σ P j L) : unload σ (embark Q σ p)=p :=
    g.to_ray (mem_filter.mp hp).1
  have he : (∑ p ∈ shortPart Q σ P j L,f p) = ∑ t ∈ S,f (unload σ t) :=
    sum_bij' (fun p _ => embark Q σ p) (fun u _ => unload σ u)
      hA (fun _ hu => (hB _ hu).1) h (fun _ hu => (hB _ hu).2) (fun _ hp => by rw [h _ hp])
  rw [he]
  unfold S
  rw [sum_filter,sum_product]
  rfl

theorem Trail.new_card (g : Trail Q D H P) (hL : 1≤ L) (σ : ℤ) (j i : ℕ) :
    ((newTeam Q σ P j L i).card:ℝ) ≤ 264*D*shell j*shell i := by
  let T := ⌊2*shell i/shell j⌋₊
  have h1 : newTeam Q σ P j L i ⊆
      (team Q P σ j ×ˢ Icc 1 T).image (fun u => pivot σ u.1 u.2) := by
    intro Y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    let X := (station Q p).2
    let d := step (embark Q σ p).2
    have h := g.landed hL hp
    have hr := (mem_filter.mp (mem_filter.mp hp).1).1
    have hx : X ∈ team Q P σ j := mem_image_of_mem _ hr
    obtain ⟨h0,hx'⟩ := g.group hx
    have hd : 1≤ d := by linarith [h0.wind.1,h0.beyond.mp h.lead]
    have h4 : (d:ℝ)*X.q≤(nextRider Q σ p).q := by
      have h4 : d*X.q ≤ (pivot σ X d).q := by simp only [pivot];linarith [h0.right]
      exact_mod_cast h4
    have hd' : (d.toNat:ℝ)=(d:ℝ) := by rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    have h5 : d.toNat ≤ T := Nat.le_floor (by
      rw [hd',le_div_iff₀ (shell_pos _)]
      exact (mul_le_mul_of_nonneg_left hx'.qlo
        (by exact_mod_cast (show 0≤ d by omega) : (0:ℝ)≤ d)).trans (h4.trans h.mark.qhi))
    refine mem_image.mpr ⟨(X,d.toNat),mem_product.mpr ⟨hx,mem_Icc.mpr ⟨by omega,h5⟩⟩,?_⟩
    dsimp only
    rw [Int.toNat_of_nonneg (by omega : 0≤ d)]
    rfl
  have ht : (T:ℝ)≤ 2*shell i/shell j :=
    Nat.floor_le (div_nonneg (by linarith [shell_pos i]) (shell_pos _).le)
  have hd : 0< D := by linarith [g.hD]
  have hj := shell_pos j
  have h2 := (card_le_card h1).trans card_image_le
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at h2
  calc
    _ ≤ ((team Q P σ j).card:ℝ)*T := by exact_mod_cast h2
    _ ≤ 132*D*(shell j)^2*(2*shell i/shell j) :=
      mul_le_mul (g.fleet σ j).card ht (by positivity) (by positivity)
    _ = _ := by field_simp;ring


theorem Trail.new_size (g : Trail Q D H P) (hL : 1≤ L) (hH : H≤ W)
    (σ : ℤ) (j : ℕ) :
    ((longPart Q σ P j L).image (nextIndex Q σ)).card ≤ W.log2+1 := by
  have h : (longPart Q σ P j L).image (nextIndex Q σ) ⊆ range (W.log2+1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have hh := g.landed hL (mem_filter.mpr ⟨hp,rfl⟩ :
      p ∈ classPart Q σ P j L (nextIndex Q σ p))
    have hq := hh.ready.pos
    have h1 : ((nextRider Q σ p).q:ℝ) ≤ W :=
      (Int.le_floor.mp hh.ready.small).trans hH
    have h2 : (nextRider Q σ p).q ≤ (W:ℤ) := by exact_mod_cast h1
    have h3 : (nextRider Q σ p).q.toNat ≤ W := by omega
    rw [mem_range,Nat.lt_succ_iff]
    exact (Nat.le_log2 (by omega : W≠0)).mpr
      ((Nat.log2_self_le (by omega : (nextRider Q σ p).q.toNat≠0)).trans h3)
  exact (card_le_card h).trans_eq (card_range _)

theorem Trail.split_total (g : Trail Q D H P) (hL : 1≤ L) (hH : H≤ W)
    {f : Ray → ℂ} (hb : 0≤ B)
    (hs : ‖∑ p ∈ shortPart Q σ P j L,f p‖ ≤ B)
    (hl : ∀ i ∈ (longPart Q σ P j L).image (nextIndex Q σ),
      ‖∑ p ∈ classPart Q σ P j L i,f p‖ ≤ B) :
    ‖∑ p ∈ route Q P σ j,f p‖ ≤ ((W.log2:ℝ)+2)*B := by
  have he : ∑ p ∈ route Q P σ j,f p =
      (∑ p ∈ shortPart Q σ P j L,f p)+(∑ p ∈ longPart Q σ P j L,f p) := by
    simpa only [shortPart,longPart,not_le] using
      (sum_filter_add_sum_filter_not (route Q P σ j) (fun p => shortLeg Q σ p≤ L) f).symm
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hm : ∀ p ∈ longPart Q σ P j L,nextIndex Q σ p ∈
      (longPart Q σ P j L).image (nextIndex Q σ) := fun _ hp => mem_image_of_mem _ hp
  rw [←sum_fiberwise_of_maps_to hm]
  refine (add_le_add hs ((norm_sum_le _ _).trans (sum_le_sum hl))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hh : (((longPart Q σ P j L).image (nextIndex Q σ)).card:ℝ) ≤ W.log2+1 :=
    by exact_mod_cast g.new_size hL hH σ j
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hb)).trans_eq (by ring)

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
