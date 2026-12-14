import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.RiderMoment

/-!
Exact one-sided Farey dissection of finite root packets.
At ties the positive residual wins. A signed unimodular cone has the
two linear conditions v ≥ δ and u ≥ (floor((Q−σr)/q)+1)v+δ,
where δ is zero for positive orientation and one otherwise.
All primitive directions, including denominator 1, are assigned exactly once.
-/

/- FareyBest2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider

/-- Positive side wins exact ties, including exact lattice points. -/
def penalty (t : ℤ) : ℤ := if 0≤ t then 2*t else -2*t+1

theorem penalty_scale {g : ℤ} (hg : 1≤ g) (t : ℤ) : penalty t ≤ penalty (g*t) := by
  by_cases ht : 0≤ t
  · have hgt : t ≤ g*t := le_mul_of_one_le_left ht hg
    simp only [penalty,ite_eq_left ht,ite_eq_left (ht.trans hgt)]
    omega
  · have hgt : g*t ≤ t := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hg) (le_of_not_ge ht)]
    simp only [penalty,ite_eq_right ht,ite_eq_right (by omega : ¬0≤ g*t)]
    omega

theorem best_reduced {Q : ℤ} (hQ : 1≤ Q) (n k : ℤ) :
    ∃ q b : ℤ, 0< q ∧ q≤ Q ∧ q.gcd b=1 ∧
    ∀ d e : ℤ,0< d → d≤ Q → penalty (q*k-b*n) ≤ penalty (d*k-e*n) := by
  let P := fun t => ∃ q b : ℤ,0< q ∧ q≤ Q ∧ t=penalty (q*k-b*n)
  have hp : ∃ t,P t := ⟨_,1,0,by decide,hQ,rfl⟩
  have hl : ∃ z,∀ t,P t → z≤ t := by
    refine ⟨0,?_⟩
    rintro _ ⟨q,b,_,_,rfl⟩
    unfold penalty;split <;> omega
  obtain ⟨t,⟨q,b,hq,hq',he⟩,hmin⟩ := Int.exists_least_of_bdd hl hp
  let W := fun q => ∃ b : ℤ,0< q ∧ q≤ Q ∧ t=penalty (q*k-b*n)
  have hw : ∃ q,W q := ⟨q,b,hq,hq',he⟩
  have hw0 : ∃ z,∀ q,W q → z≤ q := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,h,_,_⟩
    exact h.le
  obtain ⟨q,⟨b,hq,hq',he⟩,hm⟩ := Int.exists_least_of_bdd hw0 hw
  refine ⟨q,b,hq,hq',?_,fun d e hd hd' => he.symm.le.trans (hmin _ ⟨d,e,hd,hd',rfl⟩)⟩
  let g := (q.gcd b:ℤ)
  have hg : 0< g := by unfold g;exact_mod_cast Int.gcd_pos_of_ne_zero_left b hq.ne'
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left q b
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right q b
  change q=g*x at hx
  change b=g*y at hy
  have hx0 : 0< x := pos_of_mul_pos_right (hx ▸ hq : 0< g*x) hg.le
  have hxq : x≤ q := (le_mul_of_one_le_left hx0.le (by omega : 1≤ g)).trans hx.ge
  have ht : t=penalty (x*k-y*n) := by
    refine le_antisymm (hmin _ ⟨x,y,hx0,hxq.trans hq',rfl⟩) ?_
    rw [he,hx,hy,show g*x*k-g*y*n=g*(x*k-y*n) by ring]
    exact penalty_scale (by omega) _
  have hh := hm x ⟨y,hx0,hxq.trans hq',ht⟩
  have h1 : g=1 := mul_right_cancel₀ hx0.ne' (show g*x=1*x by rw [one_mul];omega)
  unfold g at h1
  exact_mod_cast h1

def lift (σ : ℤ) (X : Rider) (x : Ray) : Ray :=
  (X.q*x.1+σ*X.r*x.2,X.b*x.1+σ*X.s*x.2)

def lower (σ : ℤ) (X : Rider) (p : Ray) : Ray :=
  (X.s*p.1-X.r*p.2,σ*(X.q*p.2-X.b*p.1))

theorem lift_lower {σ : ℤ} {X : Rider} (hσ : |σ|=1) (hx : X.det=1) (p : Ray) :
    lift σ X (lower σ X p)=p := by
  have hs : σ=1 ∨ σ= -1 := eq_or_eq_neg_of_abs_eq hσ
  unfold det at hx
  rcases hs with rfl|rfl <;> apply Prod.ext <;> simp only [lift,lower] <;>
    first | linear_combination p.1*hx | linear_combination p.2*hx

theorem lower_lift {σ : ℤ} {X : Rider} (hσ : |σ|=1) (hx : X.det=1) (x : Ray) :
    lower σ X (lift σ X x)=x := by
  have hs : σ=1 ∨ σ= -1 := eq_or_eq_neg_of_abs_eq hσ
  unfold det at hx
  rcases hs with rfl|rfl <;> apply Prod.ext <;> simp only [lift,lower] <;>
    first | linear_combination x.1*hx | linear_combination x.2*hx

structure Ready (Q σ : ℤ) (X : Rider) : Prop where
  sign : |σ|=1
  unit : X.det=1
  pos : 0< X.q
  small : X.q≤ Q
  right : 0< σ*X.r
  inside : σ*X.r≤ X.q

theorem normalize {Q σ q b : ℤ} (hσ : |σ|=1) (hq : 0< q) (hQ : q≤ Q)
    (hg : q.gcd b=1) : ∃ X : Rider,Ready Q σ X ∧ X.q=q ∧ X.b=b := by
  let r := -q.gcdB b
  let s := q.gcdA b
  have h : q*s-r*b=1 := by
    have hu := Int.gcd_eq_gcd_ab q b
    rw [hg,Nat.cast_one] at hu
    unfold r s
    linarith
  let t := (σ*r-1)/q
  let X : Rider := ⟨q,b,r-σ*t*q,s-σ*t*b⟩
  have he : σ*X.r = (σ*r-1) % q + 1 := by
    have h1 := Int.emod_add_mul_ediv (σ*r-1) q
    have hs : σ=1 ∨ σ= -1 := eq_or_eq_neg_of_abs_eq hσ
    change σ*(r-σ*((σ*r-1)/q)*q)=_
    rw [show (σ*r-1) % q = σ*r-1-q*((σ*r-1)/q) by linarith]
    rcases hs with rfl|rfl <;> ring
  have h0 := Int.emod_nonneg (σ*r-1) hq.ne'
  have h1 := Int.emod_lt_of_pos (σ*r-1) hq
  refine ⟨X,⟨hσ,?_,hq,hQ,by omega,?_⟩,rfl,rfl⟩
  · simp only [det,X];linear_combination h
  · change σ*X.r≤ q
    omega

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FareyCell3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider

def indent (σ : ℤ) : ℤ := if σ=1 then 0 else 1
def winding (Q σ : ℤ) (X : Rider) := (Q-σ*X.r)/X.q
def neighbor (Q σ : ℤ) (X : Rider) := σ*X.r+winding Q σ X * X.q

def Cell (Q σ : ℤ) (X : Rider) (x : Ray) : Prop :=
  indent σ ≤ x.2 ∧ (winding Q σ X+1)*x.2+indent σ ≤ x.1

def Assigned (Q σ : ℤ) (X : Rider) (p : Ray) : Prop :=
  Ready Q σ X ∧ Cell Q σ X (lower σ X p)

variable {Q σ : ℤ} {X : Rider} {p x : Ray}

theorem indent_nonneg (σ : ℤ) : 0 ≤ indent σ := by unfold indent;split <;> decide

theorem Ready.wind (h : Ready Q σ X) :
    0 ≤ winding Q σ X ∧ neighbor Q σ X ≤ Q ∧ Q < neighbor Q σ X + X.q := by
  have h1 := Int.ediv_mul_le (Q-σ*X.r) h.pos.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (Q-σ*X.r) h.pos
  unfold neighbor winding
  exact ⟨Int.ediv_nonneg (sub_nonneg.mpr (h.inside.trans h.small)) h.pos.le,
    by linarith,by linarith⟩

theorem penalty_rival {u v : ℤ} (hσ : |σ|=1) (hv : indent σ≤ v)
    (hu : -v< u) (hp : penalty (σ*v) ≤ penalty (-σ*u)) :
    v+indent σ ≤ u := by
  rcases eq_or_eq_neg_of_abs_eq hσ with rfl|rfl <;>
    norm_num [indent,penalty] at * <;> split_ifs at hp <;> omega

theorem Ready.rival (h : Ready Q σ X)
    (hbest : ∀ d e : ℤ,0< d → d≤ Q →
      penalty (X.q*p.2-X.b*p.1) ≤ penalty (d*p.2-e*p.1))
    (j : ℤ) (hj : 0≤ j) (hj' : j≤ winding Q σ X) :
    penalty (σ*(lower σ X p).2) ≤ penalty (-σ*((lower σ X p).1-j*(lower σ X p).2)) := by
  have hd : 0 < σ*X.r+j*X.q := add_pos_of_pos_of_nonneg h.right (mul_nonneg hj h.pos.le)
  have hu : σ*X.r+j*X.q ≤ Q :=
    (add_le_add_right (mul_le_mul_of_nonneg_right hj' h.pos.le) _).trans h.wind.2.1
  have hh := hbest _ (σ*X.s+j*X.b) hd hu
  have h1 : σ*(lower σ X p).2=X.q*p.2-X.b*p.1 := by
    rcases eq_or_eq_neg_of_abs_eq h.sign with rfl|rfl <;> simp [lower]
  have h2 : -σ*((lower σ X p).1-j*(lower σ X p).2) =
      (σ*X.r+j*X.q)*p.2-(σ*X.s+j*X.b)*p.1 := by
    rcases eq_or_eq_neg_of_abs_eq h.sign with rfl|rfl <;> simp only [lower] <;> ring
  rw [h1,h2];exact hh

theorem Ready.cell (h : Ready Q σ X) (hn : 0< p.1)
    (hv : indent σ ≤ (lower σ X p).2)
    (hbest : ∀ d e : ℤ,0< d → d≤ Q →
      penalty (X.q*p.2-X.b*p.1) ≤ penalty (d*p.2-e*p.1)) :
    Cell Q σ X (lower σ X p) := by
  let v := (lower σ X p).2
  let u := (lower σ X p).1
  have h0 := indent_nonneg σ
  have hv0 : 0≤ v := h0.trans hv
  have hu : -v< u := by
    have h1 : 0< X.q*u+σ*X.r*v := by
      change 0<(lift σ X (lower σ X p)).1
      rwa [lift_lower h.sign h.unit]
    by_contra! he
    linarith [mul_le_mul_of_nonneg_left he h.pos.le,mul_le_mul_of_nonneg_right h.inside hv0]
  have hstep (j : ℕ) (hj : (j:ℤ)≤ winding Q σ X) : v+indent σ ≤ u-j*v := by
    induction j with
    | zero =>
      refine penalty_rival h.sign hv ?_ (h.rival hbest _ (by simp) hj)
      simpa using hu
    | succ j ih =>
      have hi := ih (by omega)
      apply penalty_rival h.sign hv _ (h.rival hbest _ (by omega) hj)
      push_cast
      change -v < u-((j:ℤ)+1)*v
      by_cases hz : v=0
      · rw [hz] at hu ⊢;simpa using hu
      · have hp : 0< v := by omega
        linarith
  have hw := h.wind.1
  have hfin := hstep (winding Q σ X).toNat (by omega)
  rw [Int.toNat_of_nonneg hw] at hfin
  refine ⟨hv,?_⟩
  change (winding Q σ X+1)*v+indent σ≤ u
  linarith

theorem assign {Q : ℤ} (hQ : 1≤ Q) (hn : 0< p.1) :
    ∃ σ X,Assigned Q σ X p := by
  obtain ⟨q,b,hq,hq',hg,hmin⟩ := best_reduced hQ p.1 p.2
  let σ : ℤ := if 0≤ q*p.2-b*p.1 then 1 else -1
  have hσ : |σ|=1 := by unfold σ;split <;> decide
  obtain ⟨X,hx,h1,h2⟩ := normalize hσ hq hq' hg
  refine ⟨σ,X,hx,hx.cell hn ?_ ?_⟩
  · simp only [lower,h1,h2]
    unfold σ indent
    split_ifs <;> norm_num <;> omega
  · rw [h1,h2];exact hmin

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FareyUnique2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
variable {Q σ τ : ℤ} {X Y : Rider} {p x : Ray}

theorem Ready.same (hx : Ready Q σ X) (hy : Ready Q σ Y)
    (hq : X.q=Y.q) (hb : X.b=Y.b) : X=Y := by
  have h1 := hx.unit
  have h2 := hy.unit
  unfold det at h1 h2
  rw [←hq,←hb] at h2
  have hd : X.q ∣ X.r-Y.r := by
    refine ⟨X.r*Y.s-Y.r*X.s,?_⟩
    linear_combination Y.r*h1-X.r*h2
  have hr : X.r=Y.r := by
    refine sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ?_)
    have h3 := hx.right
    have h4 := hx.inside
    have h5 := hy.right
    have h6 := hy.inside
    rcases eq_or_eq_neg_of_abs_eq hx.sign with rfl|rfl <;> norm_num at h3 h4 h5 h6 <;> omega
  rw [←hr] at h2
  exact Rider.ext hq hb hr (mul_left_cancel₀ hx.pos.ne' (by linarith))

theorem Ready.adjacent (hx : Ready Q σ X) (hy : Y.q≤ Q)
    (he : X.q*Y.b-X.b*Y.q=σ) : Y.q≤ neighbor Q σ X := by
  let j := Y.q*X.s-Y.b*X.r
  have hu : Y.q=σ*X.r+j*X.q := by
    have h := hx.unit
    unfold det at h
    unfold j
    linear_combination -Y.q*h+X.r*he
  have hm : j≤ winding Q σ X := (Int.le_ediv_iff_mul_le hx.pos).mpr (by linarith)
  unfold neighbor
  exact hu.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right hm hx.pos.le) _)

def residual (X : Rider) (p : Ray) := X.q*p.2-X.b*p.1

theorem Assigned.orient (h : Assigned Q σ X p) :
    (lower σ X p).2=|X.residual p| ∧
      (σ=1 ∧ 0≤ X.residual p ∨ σ= -1 ∧ X.residual p< 0) := by
  have hv := h.2.1
  have he : (lower σ X p).2 = σ*X.residual p := rfl
  rw [he] at hv ⊢
  rcases eq_or_eq_neg_of_abs_eq h.1.sign with rfl|rfl
  · norm_num [indent] at hv ⊢
    exact ⟨(abs_of_nonneg hv).symm,hv⟩
  · norm_num [indent] at hv ⊢
    exact ⟨(abs_of_neg (by omega : X.residual p< 0)).symm,by omega⟩

theorem Assigned.house (h : Assigned Q σ X p) :
    (X.q+neighbor Q σ X)* |X.residual p|+X.q*indent σ ≤ p.1 := by
  rw [← h.orient.1]
  have he : X.q*(lower σ X p).1+σ*X.r*(lower σ X p).2=p.1 :=
    congrArg Prod.fst (lift_lower h.1.sign h.1.unit p)
  have hh := mul_le_mul_of_nonneg_left h.2.2 h.1.pos.le
  unfold neighbor
  linarith

theorem Assigned.short (h : Assigned Q σ X p) (hn : 0< p.1) :
    Q* |X.residual p| < p.1 := by
  by_cases hz : |X.residual p|=0
  · rw [hz,mul_zero];exact hn
  have hv := (abs_nonneg _).lt_of_ne (Ne.symm hz)
  have hb := mul_lt_mul_of_pos_right h.1.wind.2.2 hv
  linarith [h.house,mul_nonneg h.1.pos.le (indent_nonneg σ)]

theorem Assigned.lower_box (h : Assigned Q σ X p) (hn : 0< p.1) :
    0≤(lower σ X p).2 ∧ Q*(lower σ X p).2 < p.1 ∧
      X.q*(lower σ X p).1 ≤ p.1 ∧ p.1 ≤ 2*X.q*(lower σ X p).1 := by
  have hv := (indent_nonneg σ).trans h.2.1
  have he : X.q*(lower σ X p).1+σ*X.r*(lower σ X p).2=p.1 :=
    congrArg Prod.fst (lift_lower h.1.sign h.1.unit p)
  have hu : (lower σ X p).2 ≤ (lower σ X p).1 := by
    linarith [mul_nonneg h.1.wind.1 hv,h.2.2,indent_nonneg σ]
  refine ⟨hv,by rw [h.orient.1];exact h.short hn,?_,?_⟩
  · linarith [mul_nonneg h.1.right.le hv]
  · linarith [mul_le_mul h.1.inside hu hv h.1.pos.le]

theorem Assigned.not_right (hx : Assigned Q σ X p) (hy : Assigned Q τ Y p)
    (hn : 0< p.1) : X.q*Y.b-X.b*Y.q≤ 0 := by
  by_contra! ha
  have h1 := (mul_le_mul_of_nonneg_right hy.1.small (abs_nonneg _)).trans_lt (hx.short hn)
  have h2 := (mul_le_mul_of_nonneg_right hx.1.small (abs_nonneg _)).trans_lt (hy.short hn)
  have h3 := (mul_le_mul_of_nonneg_left (le_abs_self (X.residual p)) hy.1.pos.le).trans_lt h1
  have h4 := (mul_le_mul_of_nonneg_left (neg_le_abs (Y.residual p)) hx.1.pos.le).trans_lt h2
  have he : (X.q*Y.b-X.b*Y.q)*p.1=Y.q*X.residual p+X.q*(-Y.residual p) := by
    unfold residual;ring
  have h5 : X.q*Y.b-X.b*Y.q=1 := by
    by_contra! ht
    linarith [mul_le_mul_of_nonneg_right (by omega : 2≤ X.q*Y.b-X.b*Y.q) hn.le]
  rw [h5,one_mul] at he
  have hs : σ=1 := by
    rcases hx.orient.2 with h|h
    · exact h.1
    · linarith [mul_neg_of_pos_of_neg hy.1.pos h.2]
  have ht : τ= -1 := by
    rcases hy.orient.2 with h|h
    · linarith [mul_nonneg hx.1.pos.le h.2]
    · exact h.1
  subst σ τ
  have hx1 := hx.1.adjacent hy.1.small h5
  have hy1 := hy.1.adjacent hx.1.small (by linarith)
  have hu : (X.q+Y.q)*X.residual p ≤ p.1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _)
      (add_nonneg hx.1.pos.le hy.1.pos.le)) ?_
    have h := hx.house
    norm_num [indent] at h
    exact (mul_le_mul_of_nonneg_right (add_le_add_right hx1 _) (abs_nonneg _)).trans h
  have hv : (X.q+Y.q)*(-Y.residual p) < p.1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (neg_le_abs _)
      (add_nonneg hx.1.pos.le hy.1.pos.le)) ?_
    have h := hy.house
    norm_num [indent] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith :
      X.q+Y.q≤ Y.q+neighbor Q (-1) Y) (abs_nonneg _)) (by linarith [hy.1.pos])
  linarith [mul_le_mul_of_nonneg_left hu hy.1.pos.le,mul_lt_mul_of_pos_left hv hx.1.pos,
    congrArg (fun t => (X.q+Y.q)*t) he]

theorem Assigned.unique (hx : Assigned Q σ X p) (hy : Assigned Q τ Y p)
    (hn : 0< p.1) : σ=τ ∧ X=Y := by
  have h := hx.not_right hy hn
  have h' := hy.not_right hx hn
  obtain ⟨h1,h2⟩ := equal_first hx.1.unit hy.1.unit hx.1.pos hy.1.pos (by linarith)
  have he : X.residual p=Y.residual p := by rw [residual,residual,h1,h2]
  have hs : σ=τ := by
    rcases hx.orient.2 with h|h <;> rcases hy.orient.2 with g|g <;> omega
  subst τ
  exact ⟨rfl,hx.1.same hy.1 h1 h2⟩

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FareyScale -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider

variable {Q σ : ℤ} {X : Rider} {p x : Ray} {D H R : ℝ} {M L : ℕ}

/-- A root block and its ambient cone, with D=N/a². -/
structure Cone (D H : ℝ) (p : Ray) : Prop where
  lo : H ≤ p.1
  hi : (p.1:ℝ) ≤ 2*H
  bot : D*p.1/4 ≤ p.2
  top : (p.2:ℝ) ≤ 4*D*p.1

theorem Cone.npos (h : Cone D H p) (hH : 0< H) : 0< p.1 :=
  by exact_mod_cast hH.trans_le h.lo

theorem Assigned.mark (h : Assigned Q σ X p) (hc : Cone D H p)
    (hQ : 16 ≤ Q) (hD : 1≤ D) (hH : 0< H)
    (hl : R ≤ X.q) (hu : (X.q:ℝ) ≤ 2*R) : Mark D R X := by
  have hn := hc.npos hH
  have hnr : (0:ℝ)< p.1 := by exact_mod_cast hn
  have hq : (1:ℝ)≤ X.q := by exact_mod_cast h.1.pos
  have h16 : (16:ℝ)* |(X.q:ℝ)*p.2-X.b*p.1| < p.1 := by
    have h16 := (mul_le_mul_of_nonneg_right hQ (abs_nonneg _)).trans_lt (h.short hn)
    unfold residual at h16
    exact_mod_cast h16
  have hqD := one_le_mul_of_one_le_of_one_le hD hq
  have hD0 : 0< D := by linarith
  have hnD := le_mul_of_one_le_left hnr.le hqD
  have hq0 : (0:ℝ)≤ X.q := by linarith
  have hr : 0< R := by linarith
  have h1 := mul_le_mul_of_nonneg_left hc.bot hq0
  have h2 := mul_le_mul_of_nonneg_left hc.top hq0
  refine ⟨h.1.unit,hl,hu,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hnr
    linarith [le_abs_self ((X.q:ℝ)*p.2-X.b*p.1),mul_le_mul_of_nonneg_right hl
      (show 0≤ D*p.1 by positivity),mul_nonneg (show 0≤ D*R by positivity) hnr.le]
  · apply le_of_mul_le_mul_right _ hnr
    linarith [neg_le_abs ((X.q:ℝ)*p.2-X.b*p.1),mul_le_mul_of_nonneg_right hu
      (show 0≤ D*p.1 by positivity),mul_nonneg (show 0≤ D*R by positivity) hnr.le]

theorem Ready.lean_box (h : Ready Q σ X) (hq : 2≤ X.q) (hb : 0< X.b) :
    0≤ σ*X.s ∧ σ*X.s≤ X.b ∧ 0 ≤ X.lean σ ∧ X.lean σ≤ 1 := by
  have h1 : σ*X.r< X.q := by
    refine lt_of_le_of_ne h.inside ?_
    intro he
    have hd : X.q ∣ (1:ℤ) := by
      refine ⟨X.s-σ*X.b,?_⟩
      have hi := h.unit
      unfold det at hi
      rcases eq_or_eq_neg_of_abs_eq h.sign with rfl|rfl <;>
        norm_num at he ⊢ <;> rw [←he] at hi ⊢ <;> linarith
    have hi := Int.le_of_dvd (by decide : (0:ℤ)< 1) hd
    omega
  have h2 : X.q*(σ*X.s) = X.b*(σ*X.r)+σ := by
    have h2 := h.unit
    unfold det at h2
    linear_combination σ*h2
  have h3 : 0≤ σ*X.s := by
    apply le_of_mul_le_mul_left _ h.pos
    have h3 := mul_le_mul_of_nonneg_left (show 1≤ σ*X.r from h.right) hb.le
    linarith [neg_le_abs σ,h.sign]
  have h4 : σ*X.s≤ X.b := by
    apply le_of_mul_le_mul_left _ h.pos
    have h4 := mul_le_mul_of_nonneg_left (show σ*X.r+1≤ X.q from h1) hb.le
    linarith [le_abs_self σ,h.sign]
  refine ⟨h3,h4,?_⟩
  have hq0 : (0:ℝ)< X.q := by exact_mod_cast h.pos
  have hb0 : (0:ℝ)< X.b := by exact_mod_cast hb
  have h5 : (0:ℝ) ≤ (σ:ℝ)*X.r := by exact_mod_cast h.right.le
  have h6 : (0:ℝ) ≤ (σ:ℝ)*X.s := by exact_mod_cast h3
  have h7 : (σ:ℝ)*X.r/X.q ≤ 1 := (div_le_one hq0).mpr (by exact_mod_cast h.inside)
  have h8 : (σ:ℝ)*X.s/X.b ≤ 1 := (div_le_one hb0).mpr (by exact_mod_cast h4)
  rw [lean,←mul_div_assoc,mul_add,←mul_div_assoc,←mul_div_assoc]
  exact ⟨by positivity,by linarith⟩

/-- Local dimensions, using floors so the lower edge is exactly M/8. -/
def span (H R : ℝ) := ⌊2*H/R⌋₊

theorem span_range (hR : 0< R) (h : R≤ H) :
    1 ≤ span H R ∧ H/R ≤ span H R ∧ (span H R:ℝ)≤ 2*H/R := by
  have hH := hR.trans_le h
  have h1 : 1≤ H/R := (one_le_div hR).mpr h
  have h2 : 2*H/R < span H R+1 := Nat.lt_floor_add_one _
  rw [mul_div_assoc] at h2
  have h3 : H/R ≤ span H R := by linarith
  exact ⟨by exact_mod_cast h1.trans h3,h3,Nat.floor_le (by positivity)⟩

theorem span_order (hR : 0< R) {W : ℝ} (hw : R≤ W) (hH : 0< H) :
    span H W ≤ span H R := Nat.floor_mono (by gcongr)

theorem Assigned.frame_box (h : Assigned Q σ X p) (hc : Cone D H p)
    (hR : 0< R) (hQ : (Q:ℝ) ≤ H) (hl : R ≤ X.q) (hu : (X.q:ℝ) ≤ 2*R) :
    RayBox (span H R) (span H Q) (lower σ X p) := by
  have hqQ : (X.q:ℝ)≤ Q := by exact_mod_cast h.1.small
  have hRQ := hl.trans hqQ
  have hQ0 := hR.trans_le hRQ
  have hH := hQ0.trans_le hQ
  have hn := hc.npos hH
  obtain ⟨hv,hv',hu',hu''⟩ := h.lower_box hn
  let x := lower σ X p
  have hu0 : 0≤ x.1 := (pos_of_mul_pos_right (lt_of_lt_of_le hn hu'')
    (mul_nonneg (by decide) h.1.pos.le)).le
  have hv0 : (0:ℝ)≤ x.2 := by exact_mod_cast hv
  have hu1 : (0:ℝ)≤ x.1 := by exact_mod_cast hu0
  have hb : (Q:ℝ)*x.2 ≤ p.1 := by exact_mod_cast hv'.le
  have ha : (X.q:ℝ)*x.1 ≤ p.1 := by exact_mod_cast hu'
  have ha' : (p.1:ℝ) ≤ 2*X.q*(x.1:ℝ) := by exact_mod_cast hu''
  have ha1 : (x.1:ℝ)≤ 2*H/R :=
    (le_div_iff₀ hR).mpr (by linarith [mul_le_mul_of_nonneg_right hl hu1,hc.hi])
  have hb1 : (x.2:ℝ)≤ 2*H/Q :=
    (le_div_iff₀ hQ0).mpr (by linarith [hc.hi])
  have hc1 : (span H R:ℝ) ≤ 8*x.1 := by
    refine (span_range hR (hRQ.trans hQ)).2.2.trans ((div_le_iff₀ hR).mpr ?_)
    linarith [mul_le_mul_of_nonneg_right hu hu1,hc.lo]
  have hfloor (a : ℤ) (f : ℝ) (h : (a:ℝ)≤ f) : (a:ℝ) ≤ ⌊f⌋₊ := by
    have hu := Nat.lt_floor_add_one f
    by_contra! ht
    have h1 : (⌊f⌋₊:ℤ)< a := by exact_mod_cast ht
    have h2 : (⌊f⌋₊:ℝ)+1 ≤ a := by exact_mod_cast Int.add_one_le_of_lt h1
    linarith
  exact ⟨by exact_mod_cast (show 0< span H (Q:ℝ) from (span_range hQ0 hQ).1),
    by exact_mod_cast span_order hR hRQ hH,(div_le_iff₀ (by norm_num)).mpr (by linarith),
    hfloor x.1 _ ha1,hv0,hfloor x.2 _ hb1⟩

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FareyTrail2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
open scoped Classical
variable {Q σ : ℤ} {X : Rider} {P : Finset Ray} {p x : Ray} {D H R : ℝ} {M L : ℕ}

def carriage (M L : ℕ) := (axisBox M ×ˢ axisBox L).filter (RayBox M L)

theorem carriage_mem : x ∈ carriage M L ↔ RayBox M L x := by
  rw [carriage,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨h1,h2,h3,h4⟩ := h.in_square
  have h4' : x.2≤ L := by exact_mod_cast h4
  rw [mem_product,axisBox_mem,axisBox_mem]
  omega

theorem carriage_card (hL : 1≤ L) (hM : 1≤ M) :
    ((carriage M L).card:ℝ) ≤ 9*(M:ℝ)*L := by
  have h := card_filter_le (axisBox M ×ˢ axisBox L) (RayBox M L)
  rw [card_product,axisBox_card,axisBox_card] at h
  change (carriage M L).card ≤ _ at h
  have h1 : 2*M+1≤ 3*M := by omega
  have h2 : 2*L+1≤ 3*L := by omega
  exact_mod_cast (h.trans (Nat.mul_le_mul h1 h2)).trans (by ring_nf;exact le_rfl :
    3*M*(3*L) ≤ 9*M*L)

def station (Q : ℤ) (p : Ray) : ℤ × Rider :=
  if h : ∃ i : ℤ × Rider,Assigned Q i.1 i.2 p then h.choose else (1,⟨1,0,1,1⟩)

theorem station_proof (hQ : 1≤ Q) (hp : 0< p.1) :
    Assigned Q (station Q p).1 (station Q p).2 p := by
  obtain ⟨σ,X,h⟩ := assign hQ hp
  have hh : ∃ i : ℤ × Rider,Assigned Q i.1 i.2 p := ⟨(σ,X),h⟩
  rw [station,dite_eq_left hh];exact hh.choose_spec

theorem station_eq (h : Assigned Q σ X p) (hp : 0< p.1) :
    station Q p=(σ,X) := by
  have hQ : 1≤ Q := h.1.pos.trans_le h.1.small
  exact Prod.ext_iff.mpr ((station_proof hQ hp).unique h hp)

def index (Q : ℤ) (p : Ray) := ((station Q p).1,(station Q p).2.q.toNat.log2)
def route (Q : ℤ) (P : Finset Ray) (σ : ℤ) (j : ℕ) :=
  P.filter (fun p => index Q p=(σ,j))
def team (Q : ℤ) (P : Finset Ray) (σ : ℤ) (j : ℕ) :=
  (route Q P σ j).image (fun p => (station Q p).2)
def shell (j : ℕ) : ℝ := 2^j

structure Trail (Q : ℤ) (D H : ℝ) (P : Finset Ray) : Prop where
  hQ : 16≤ Q
  hD : 1≤ D
  hH : (Q:ℝ)≤ H
  cone : ∀ p ∈ P,Cone D H p

theorem Trail.Qpos (g : Trail Q D H P) : 1≤ Q := by linarith [g.hQ]
theorem Trail.Hpos (g : Trail Q D H P) : 0< H := by
  have h : (1:ℝ)≤ Q := by exact_mod_cast g.Qpos
  linarith [g.hH]

variable {j : ℕ}

theorem Trail.lane (g : Trail Q D H P) (hp : p ∈ route Q P σ j) :
    Assigned Q σ (station Q p).2 p ∧ shell j ≤ (station Q p).2.q ∧
      ((station Q p).2.q:ℝ) ≤ 2*shell j := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have h := station_proof g.Qpos ((g.cone _ hp).npos g.Hpos)
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  rw [←h1,←h2]
  have hq := h.1.pos
  have hl := Nat.log2_self_le (by omega : (station Q p).2.q.toNat≠0)
  have hu := Nat.lt_log2_self (n:=(station Q p).2.q.toNat)
  rw [pow_succ,mul_comm] at hu
  have hq' : (((station Q p).2.q.toNat:ℕ):ℝ)=((station Q p).2.q:ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hq.le]
  refine ⟨h,?_,?_⟩
  · unfold shell
    rw [←hq'];exact_mod_cast hl
  · unfold shell
    rw [←hq'];exact_mod_cast hu.le

theorem Trail.group (g : Trail Q D H P) (hx : X ∈ team Q P σ j) :
    Ready Q σ X ∧ Mark D (shell j) X := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨h,h1,h2⟩ := g.lane hp
  exact ⟨h.1,h.mark (g.cone _ (mem_filter.mp hp).1) g.hQ g.hD g.Hpos h1 h2⟩

theorem shell_one (j : ℕ) : 1≤ shell j := one_le_pow₀ (by norm_num)
theorem shell_pos (j : ℕ) : 0< shell j := zero_lt_one.trans_le (shell_one j)

theorem Trail.fleet (g : Trail Q D H P) (σ : ℤ) (j : ℕ) :
    Fleet D (shell j) (team Q P σ j) :=
  ⟨g.hD,by linarith [shell_one j],fun _ hi => (g.group hi).2,
    fun _ hi _ hk => (g.group hi).1.same (g.group hk).1⟩

theorem Trail.bounds (g : Trail Q D H P) (h : (σ,j) ∈ P.image (index Q)) :
    |σ|=1 ∧ shell j ≤ Q := by
  obtain ⟨p,hp,he⟩ := mem_image.mp h
  have h1 : p ∈ route Q P σ j := mem_filter.mpr ⟨hp,he⟩
  obtain ⟨ha,hb,_⟩ := g.lane h1
  exact ⟨ha.1.sign,hb.trans (by exact_mod_cast ha.1.small)⟩

theorem Trail.route_carriage (g : Trail Q D H P) (hp : p ∈ route Q P σ j) :
    lower σ (station Q p).2 p ∈ carriage (span H (shell j)) (span H Q) := by
  obtain ⟨h,h1,h2⟩ := g.lane hp
  exact carriage_mem.mpr (h.frame_box (g.cone _ (mem_filter.mp hp).1)
    (shell_pos _) g.hH h1 h2)

theorem Trail.index_size (g : Trail Q D H P) :
    (P.image (index Q)).card ≤ 2*(Q.toNat.log2+1) := by
  have h : P.image (index Q) ⊆ ({1,-1} : Finset ℤ) ×ˢ range (Q.toNat.log2+1) := by
    rintro ⟨σ,j⟩ hi
    obtain ⟨hs,hj⟩ := g.bounds hi
    rw [mem_product,mem_insert,mem_singleton,mem_range,Nat.lt_succ_iff]
    have hp := g.Qpos
    refine ⟨eq_or_eq_neg_of_abs_eq hs,(Nat.le_log2 (by omega)).mpr ?_⟩
    unfold shell at hj
    have h' : (2:ℤ)^j ≤ Q := by exact_mod_cast hj
    exact_mod_cast h'.trans (Int.self_le_toNat _)
  exact (card_le_card h).trans (by simp [card_product])

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FareyShip3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
open scoped Classical
variable {Q σ : ℤ} {X : Rider} {P : Finset Ray} {p x : Ray} {D H R : ℝ} {j : ℕ}

def embark (Q σ : ℤ) (p : Ray) := ((station Q p).2,lower σ (station Q p).2 p)
def unload (σ : ℤ) (t : Rider × Ray) := lift σ t.1 t.2
def passes (Q σ : ℤ) (P : Finset Ray) (X : Rider) (x : Ray) :=
  Cell Q σ X x ∧ lift σ X x ∈ P
def shipment (Q σ : ℤ) (P : Finset Ray) (H : ℝ) (j : ℕ) :=
  (team Q P σ j ×ˢ carriage (span H (shell j)) (span H Q)).filter
    (fun t => passes Q σ P t.1 t.2)

theorem Trail.to_ray (g : Trail Q D H P) (hp : p ∈ route Q P σ j) :
    unload σ (embark Q σ p)=p := by
  have h := (g.lane hp).1.1
  exact lift_lower h.sign h.unit p

theorem Trail.load (g : Trail Q D H P) (hp : p ∈ route Q P σ j) :
    embark Q σ p ∈ shipment Q σ P H j := by
  have hx : (station Q p).2 ∈ team Q P σ j :=
    mem_image_of_mem (fun p => (station Q p).2) hp
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,g.route_carriage hp⟩,(g.lane hp).1.2,?_⟩
  change unload σ (embark Q σ p) ∈ P
  rw [g.to_ray hp]
  exact (mem_filter.mp hp).1

theorem Trail.ship (g : Trail Q D H P) {t : Rider × Ray} (ht : t ∈ shipment Q σ P H j) :
    unload σ t ∈ route Q P σ j ∧ embark Q σ (unload σ t)=t := by
  rcases t with ⟨X,x⟩
  obtain ⟨ht,hg⟩ := mem_filter.mp ht
  obtain ⟨hx,_⟩ := mem_product.mp ht
  change X ∈ team Q P σ j at hx
  have h := (g.group hx).1
  change Cell Q σ X x ∧ lift σ X x ∈ P at hg
  have hp : Assigned Q σ X (lift σ X x) := ⟨h,by rw [lower_lift h.sign h.unit];exact hg.1⟩
  have he := station_eq hp ((g.cone _ hg.2).npos g.Hpos)
  simp only [unload]
  have hix : X.q.toNat.log2=j := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (Prod.mk.inj (mem_filter.mp hu).2).2
  refine ⟨mem_filter.mpr ⟨hg.2,?_⟩,?_⟩
  · simp [index,he,hix]
  · simp [embark,he,lower_lift h.sign h.unit]

theorem Trail.dispatch (g : Trail Q D H P) (σ : ℤ) (j : ℕ) (f : Ray → ℂ) :
    (∑ p ∈ route Q P σ j,f p) =
      ∑ X ∈ team Q P σ j, ∑ x ∈ carriage (span H (shell j)) (span H Q),
        clipRay (passes Q σ P) (fun X x => f (lift σ X x)) X x := by
  have h : (∑ p ∈ route Q P σ j,f p) = ∑ t ∈ shipment Q σ P H j,f (unload σ t) :=
    sum_bij' (fun p _ => embark Q σ p) (fun t _ => unload σ t)
      (fun _ hp => g.load hp) (fun _ ht => (g.ship ht).1)
      (fun _ hp => g.to_ray hp) (fun _ ht => (g.ship ht).2)
      (fun _ hp => by rw [g.to_ray hp])
  rw [h,shipment,sum_filter,sum_product]
  rfl

theorem Trail.route_size (g : Trail Q D H P) (hi : (σ,j) ∈ P.image (index Q)) :
    ((route Q P σ j).card:ℝ) ≤
      1188*D*(shell j)^2*(span H (shell j))*(span H Q) := by
  have h1 : (route Q P σ j).card ≤ (shipment Q σ P H j).card := by
    refine card_le_card_of_injOn (embark Q σ) (fun _ hp => g.load hp) ?_
    intro p hp p' hp' he
    exact (g.to_ray hp).symm.trans ((congrArg (unload σ) he).trans (g.to_ray hp'))
  have h2 := h1.trans (card_filter_le _ _)
  rw [card_product] at h2
  have hd : 0< D := by linarith [g.hD]
  have hr := (g.bounds hi).2
  have hs := shell_pos j
  have ht := (g.fleet σ j).card
  have hc := carriage_card (span_range (hs.trans_le hr) g.hH).1
    (span_range hs (hr.trans g.hH)).1
  calc
    _ ≤ ((team Q P σ j).card:ℝ) * (carriage (span H (shell j)) (span H Q)).card :=
      by exact_mod_cast h2
    _ ≤ (132*D*shell j^2)*(9*(span H (shell j):ℝ)*(span H Q)) := by gcongr
    _ = _ := by ring

theorem Trail.total (g : Trail Q D H P) {f : Ray → ℂ} {B : ℝ} (hb : 0≤ B)
    (h : ∀ σ j,(σ,j) ∈ P.image (index Q) → ‖∑ p ∈ route Q P σ j,f p‖ ≤ B) :
    ‖∑ p ∈ P,f p‖ ≤ 2*((Q.toNat.log2:ℝ)+1)*B := by
  have hm : ∀ p ∈ P,index Q p ∈ P.image (index Q) := fun _ hp => mem_image_of_mem _ hp
  rw [←sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast g.index_size : ((P.image (index Q)).card:ℝ) ≤ 2*((Q.toNat.log2:ℝ)+1)) hb))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun i hi => h i.1 i.2 hi

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
