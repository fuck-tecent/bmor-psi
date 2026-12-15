import Conjectures.Goldbach.Anon16Fermat5p59.Part7Chains

/- Adapted from Anon16Fermat5p37, Part9Local, Part9Layers, Part9Masks, Part9Transfer, Part9Dyadic. -/

noncomputable section
namespace F559Curve.Local
open Polynomial NumberField IsDedekindDomain F559Half F559Half.COverlap
open F559Half.LocalTwo (B up down upP downKer M)
open scoped NumberField NNReal
local instance : Fact (Irreducible f) := ⟨irr⟩
local instance : CharZero B := baseZero

theorem ultra (x y : D) : ‖x+y‖ ≤ max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_le_max _ _

theorem fixedSquare {a : D} (ha : ‖a‖ < 1) : IsSquare (1+4*a) := by
  let S := Metric.closedBall (0:D) ‖a‖
  let F := fun z : D => a-z^2
  have hm : Set.MapsTo F S S := by
    intro z hz
    have hz' : ‖z‖ ≤ ‖a‖ := by simpa [S] using hz
    have h : ‖F z‖ ≤ ‖a‖ := by
      unfold F
      rw [sub_eq_add_neg]
      apply (ultra _ _).trans
      rw [norm_neg,norm_pow,sq]
      exact max_le le_rfl ((mul_le_of_le_one_right (norm_nonneg _) (hz'.trans ha.le)).trans hz')
    simpa [S] using h
  have hc : ContractingWith ‖a‖₊ (hm.restrict F S S) := by
    refine ⟨ha,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (a-x.val^2) (a-y.val^2) ≤ ‖a‖ * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm,show a-x.val^2-(a-y.val^2)= -(x.val+y.val)*(x.val-y.val) by ring,
      norm_mul,norm_neg]
    have hx : ‖x.val‖ ≤ ‖a‖ := by simpa only [S,Metric.mem_closedBall,dist_zero_right] using x.property
    have hy : ‖y.val‖ ≤ ‖a‖ := by simpa only [S,Metric.mem_closedBall,dist_zero_right] using y.property
    exact mul_le_mul_of_nonneg_right ((ultra _ _).trans (max_le hx hy)) (norm_nonneg _)
  obtain ⟨z,_,hz,_⟩ := ContractingWith.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) hm hc (x:=0) (by simp [S]) (edist_ne_top _ _)
  change a-z^2=z at hz
  exact ⟨1+2*z,by linear_combination 4*hz⟩

def b := loc β
def r := loc θ
def ι : B →+* D := loc.comp ((algebraMap ℚ T).comp up)
def ev : B[X] →+* D := eval₂RingHom ι r

theorem bpow : b^59=2 := by unfold b;rw [←map_pow,beta_pow,map_ofNat]
theorem br : b^2*r= -5 := by unfold b r;rw [←map_pow,←map_mul,beta_theta,map_neg,map_ofNat]
theorem bsmall : ‖b‖ < 1 := by
  exact (FinitePlace.norm_lt_one_iff_mem T dyadic betaInt).mpr
    (Ideal.subset_span (Set.mem_singleton _))

set_option maxRecDepth 6000 in
theorem twoSmall : ‖(2:D)‖ < 1 := by
  rw [←bpow,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) bsmall (by decide)

theorem bne : b ≠ 0 := by
  intro h
  have hh := bpow
  rw [h,zero_pow (by decide : 59 ≠ 0)] at hh
  exact (map_ne_zero_iff loc loc.injective |>.mpr (show (2:T) ≠ 0 by norm_num)) (by rw [map_ofNat];exact hh.symm)

theorem normInt (z : ℤ) : ‖(z:D)‖ ≤ 1 := by
  have h := FinitePlace.norm_le_one T dyadic (z:𝓞 T)
  rw [map_intCast,map_intCast] at h
  exact h

theorem normOne {a x : D} (hx : ‖x‖ = 1) (ha : ‖a-x‖ < 1) : ‖a‖ = 1 := by
  have h := ultra (a-x) x
  rw [sub_add_cancel,hx,max_eq_right ha.le] at h
  have h' := ultra (-(a-x)) a
  rw [neg_sub,sub_add_cancel,norm_sub_rev,hx] at h'
  exact h.antisymm ((le_max_iff.mp h').resolve_left ha.not_ge)

theorem normOddInt (z : ℤ) (hz : (z:ZMod 2) ≠ 0) : ‖(z:D)‖ = 1 := by
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z-1) 2).mp
    (by rw [Int.cast_sub,Int.cast_one,(by decide : ∀ z : ZMod 2, z ≠ 0 → z=1) _ hz,sub_self])
  apply normOne (norm_one (α:=D))
  rw [←Int.cast_one (R:=D),←Int.cast_sub,hw,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (normInt w)).trans_lt twoSmall

theorem nFive : ‖(-5:D)‖ = 1 := by simpa using normOddInt (-5) (by decide)

theorem nBase (a : B) : ‖ι a‖ ≤ 1 ∧ (down a ≠ 0 → ‖ι a‖=1) := by
  obtain ⟨m,s,rfl⟩ := IsLocalization.exists_mk'_eq M a
  have he := IsLocalization.mk'_spec B m s
  rw [show algebraMap ℤ B = Int.castRingHom B from Subsingleton.elim _ _] at he
  let a := IsLocalization.mk' B m s
  change a * (s.val:B) = (m:B) at he
  have hu := congrArg ι he
  rw [map_mul,map_intCast,map_intCast] at hu
  have h := congrArg (fun y : D => ‖y‖) hu
  rw [norm_mul,normOddInt s.val s.prop,mul_one] at h
  change ‖ι a‖ ≤ 1 ∧ (down a ≠ 0 → ‖ι a‖=1)
  rw [h]
  refine ⟨normInt _,fun ha => normOddInt _ ?_⟩
  have hd := congrArg down he
  rw [map_mul,map_intCast,map_intCast] at hd
  rw [←hd];exact mul_ne_zero ha s.prop

theorem sumBound {s : Finset ℕ} {f : ℕ → D} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j ∈ s, ‖f j‖ ≤ t) : ‖∑ j ∈ s, f j‖ ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (ultra _ _).trans (max_le (h _ (by simp)) (ih (fun j hj => h j (by simp [hj]))))

def W (n : ℕ) (p : B[X]) := b^(2*n)*ev p

/- Weighted evaluation, adapted from kkkkkkyle’s A024. -/
theorem expansion {p : B[X]} {n : ℕ} (hd : p.natDegree ≤ n) :
    W n p = ∑ j ∈ Finset.range (n+1), ι (p.coeff j)*(-5)^j*b^(2*(n-j)) := by
  unfold W
  change b^(2*n)*p.eval₂ ι r = _
  rw [eval₂_eq_sum_range' _ (show p.natDegree < n+1 by omega),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [←br,mul_pow,←pow_mul,show 2*n=2*j+2*(n-j) by omega,pow_add]
  ring

theorem unitW {p : B[X]} {n : ℕ} (hd : p.natDegree=n) (hu : IsUnit p.leadingCoeff) :
    ‖W n p‖ = 1 := by
  subst n
  let n := p.natDegree
  let x := ι (p.coeff n)*(-5)^n
  have hx : ‖x‖=1 := by
    unfold x
    rw [norm_mul,norm_pow,nFive,one_pow,mul_one]
    exact (nBase _).2 (hu.map down).ne_zero
  apply normOne hx
  rw [expansion le_rfl,←Finset.add_sum_erase _ _ (Finset.self_mem_range_succ n)]
  rw [show p.natDegree-n=0 from Nat.sub_self _,mul_zero,pow_zero,mul_one,
    show ι (p.coeff n)*(-5)^n=x from rfl,add_sub_cancel_left]
  apply lt_of_le_of_lt _ bsmall
  apply sumBound (norm_nonneg _)
  intro j hj
  have h := Finset.mem_erase.mp hj
  have hj' : j<n := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp h.2)) h.1
  rw [norm_mul,norm_mul,norm_pow,nFive,one_pow,mul_one,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (nBase _).1).trans
    (pow_le_of_le_one (norm_nonneg _) bsmall.le (by omega))

theorem twoNeD : (2:D) ≠ 0 := bpow ▸ pow_ne_zero 59 bne

set_option maxRecDepth 6000 in
theorem smallW {p : B[X]} {n : ℕ} (hd : p.natDegree ≤ n+29)
    (hz : p.coeff (n+29)=0) (hlo : Lo n (p.map down)) :
    ‖W (n+29) p‖ < ‖(2:D)‖ := by
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr bne
  have h2 : ‖(2:D)‖=‖b‖^59 := by rw [←norm_pow,bpow]
  rw [expansion hd,h2]
  refine lt_of_le_of_lt (b:=‖b‖^60) ?_ ?_
  swap
  · rw [pow_succ ‖b‖ 59];exact mul_lt_of_lt_one_right (by positivity) bsmall
  apply sumBound (by positivity)
  intro j hj
  have hj' := Finset.mem_range.mp hj
  by_cases htop : j=n+29
  · rw [htop,hz,map_zero,zero_mul,zero_mul,norm_zero]; positivity
  rw [norm_mul,norm_mul,norm_pow,nFive,one_pow,mul_one,norm_pow]
  by_cases h : n ≤ j
  · rw [Lo,degree_lt_iff_coeff_zero] at hlo
    have hh := hlo j h
    rw [coeff_map] at hh
    obtain ⟨q,hq⟩ := downKer.mp hh
    rw [hq,map_mul,map_ofNat,norm_mul,h2]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (by positivity : 0 ≤ ‖b‖^59) (nBase q).1) (by positivity)) ?_
    rw [←pow_add]
    exact pow_le_pow_of_le_one hb.le bsmall.le (by omega)
  · exact (mul_le_of_le_one_left (by positivity) (nBase _).1).trans
      (pow_le_pow_of_le_one hb.le bsmall.le (by omega))

theorem WnormSquare (n : ℕ) (G : CLocalTwo.Integral) : IsSquare (W n G.norm) := by
  have he : r^59= -(5^59/4) := by
    unfold r
    rw [←map_pow,theta_pow,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat]
  have hf : 4*(r^59+5^58)+5^58=0 := by
    have h4 : (4:D) ≠ 0 := by rw [show (4:D)=2^2 by ring];exact pow_ne_zero _ twoNeD
    rw [he]
    field_simp
    ring
  have hG : G.norm=G.re^2-186264514923095703125*G.re*G.im-(X^59+5^58)*G.im^2 := by
    rw [QuadraticAlgebra.norm_def];ring
  refine ⟨b^n*(ev G.re-5^29/2*ev G.im),?_⟩
  rw [W,hG,map_sub,map_sub,map_pow,map_mul,map_mul,map_ofNat,map_mul,map_add,
    map_pow,show ev X=r from eval₂_X _ _,map_pow,map_ofNat,map_pow,mul_comm 2 n,pow_mul]
  have h2 := twoNeD
  field_simp
  linear_combination -(b^n*ev G.im)^2*hf

theorem windowW {n : ℕ} {E G T : B[X]} {z : D} (hE : E.natDegree ≤ n)
    (hE' : E.coeff n=0) (hG : G.natDegree=n) (ht : T.natDegree < 29)
    (hv : W 29 T=(-5)^29*z)
    (h : Lo n (E.map down*X^29-G.map down*T.map down)) :
    ‖W n E-W n G*z‖ < ‖(2:D)‖ := by
  let P := E*X^29-G*T
  have hgt : (G*T).natDegree < n+29 := by
    apply natDegree_mul_le.trans_lt
    omega
  have hd : P.natDegree ≤ n+29 := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) hgt.le)
    rw [natDegree_X_pow];omega
  have hx : P.coeff (n+29) = 0 := by
    rw [show P=E*X^29-G*T from rfl,coeff_sub,coeff_mul_X_pow,hE',
      coeff_eq_zero_of_natDegree_lt hgt,sub_zero]
  have hlo : Lo n (P.map down) := by
    unfold P
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,map_X]
    exact h
  have hs := smallW hd hx hlo
  have hh : W (n+29) P = (-5)^29*(W n E-W n G*z) := by
    have h18 : b^(2*29)*r^29=(-5)^29 := by rw [pow_mul,←mul_pow,br]
    unfold W at hv ⊢
    unfold P
    rw [map_sub,map_mul,map_mul,map_pow,show ev X=r from eval₂_X _ _,mul_add,pow_add]
    linear_combination b^(2*n)*ev E*h18 - b^(2*n)*ev G*hv
  rw [hh,norm_mul,norm_pow,nFive,one_pow,one_mul] at hs
  exact hs

theorem nearSquare {x y : D} (hy : ‖y‖=1) (h : ‖x-y‖ < ‖(2:D)‖^2) : IsSquare (x/y) := by
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy];exact one_ne_zero)
  have h4 : (4:D) ≠ 0 := by rw [show (4:D)=2^2 by ring];exact pow_ne_zero _ twoNeD
  have hs : ‖(x-y)/(4*y)‖ < 1 := by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (mul_ne_zero h4 hy0)),norm_mul,hy,
      mul_one,show (4:D)=2^2 by ring,norm_pow]
    exact h
  rw [show x/y=1+4*((x-y)/(4*y)) by field_simp;ring]
  exact fixedSquare hs

theorem windowSquare {n : ℕ} {E G T : B[X]} {z : D} (hE : E.natDegree ≤ n)
    (hE' : E.coeff n=0) (hG : G.natDegree=n) (hu : IsUnit G.leadingCoeff)
    (ht : T.natDegree < 29) (hv : W 29 T=(-5)^29*z) (hz : ‖z‖ ≤ 1)
    (h : Lo n (E.map down*X^29-G.map down*T.map down)) :
    IsSquare (W n (G+2*E)/(W n G*(1+2*z))) := by
  have hu' : ‖1+2*z‖=1 := by
    apply normOne (norm_one (α:=D))
    rw [add_sub_cancel_left,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt twoSmall
  apply nearSquare (by rw [norm_mul,unitW hG hu,hu',one_mul])
  have he : W n (G+2*E)-W n G*(1+2*z)=2*(W n E-W n G*z) := by
    unfold W
    rw [map_add,map_mul,map_ofNat];ring
  rw [he,norm_mul,sq]
  exact mul_lt_mul_of_pos_left (windowW hE hE' hG ht hv h) (norm_pos_iff.mpr twoNeD)

end F559Curve.Local

end


/- Full coefficient comparison, adapted from kkkkkkyle’s A113. -/
noncomputable section
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559Profile
open LocalTwo (B down)
local instance : CharZero B := baseZero

structure Signal (I : Ideal Integral) (p : B[X]) (H : Integral) (k : ℕ) (t : K[X]) : Prop where
  depth : 0 < k
  near : Near I k H
  degree : H.norm.natDegree = p.natDegree
  unit : IsUnit H.norm.leadingCoeff
  error : Window k p.natDegree (C H.norm.leadingCoeff * p) H.norm t

variable {t w : K[X]} {I L : Ideal Rational} {J : Ideal Integral} {p q : B[X]} {H G u : Integral} {k n d i j : ℕ}

theorem Signal.full (a : Signal J p H k t) : Full down p.natDegree H.norm := by
  apply full_unit a.degree
  rw [←a.degree,coeff_natDegree]
  exact a.unit

theorem Signal.odd (a : Signal J p H k t) :
    Signal (J^exponent) (p^exponent) (H^exponent) k t := by
  refine ⟨a.depth,a.near.pow _,?_,?_,?_⟩
  · rw [map_pow,natDegree_pow,natDegree_pow,a.degree]
  · rw [map_pow,leadingCoeff_pow];exact a.unit.pow _
  · have h := a.error.odd a.full a.depth exponent_odd
    rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm exponent]
    rw [mul_pow] at h;exact h

theorem Signal.rise (a : Signal J p H 1 t) (n : ℕ)
    (ht : if n=0 then t=w else Lo 29 (t*X^29+t^2-w*X^29)) :
    Signal (J^(2^n)) (p^(2^n)) (H^(2^n)) (n+1) w := by
  refine ⟨Nat.succ_pos n,a.near.rise n,?_,?_,?_⟩
  · rw [map_pow,natDegree_pow,natDegree_pow,a.degree]
  · rw [map_pow,leadingCoeff_pow];exact a.unit.pow _
  · have h := a.error
    rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm (2^n:ℕ)]
    rw [←mul_pow]
    cases n with
    | zero => simp at ht;subst w;simpa using h
    | succ n => simp only [Nat.succ_ne_zero,ite_false] at ht;exact h.rise a.full ht n

theorem Signal.scale (a : Signal J p H k t) (hu : IsUnit u.norm.leadingCoeff)
    (he : u.norm*p=C u.norm.leadingCoeff*q) (hp : p.Monic) :
    Signal (Ideal.span {u}*J) q (u*H) k t := by
  have hun : u.norm ≠ 0 := leadingCoeff_ne_zero.mp hu.ne_zero
  have hn : H.norm ≠ 0 := leadingCoeff_ne_zero.mp a.unit.ne_zero
  have hd : u.norm.natDegree+p.natDegree=q.natDegree := by
    rw [←natDegree_mul hun hp.ne_zero,he,natDegree_C_mul hu.ne_zero]
  refine ⟨a.depth,a.near.scale _,?_,?_,?_⟩
  · rw [map_mul,natDegree_mul hun hn,a.degree,hd]
  · rw [map_mul,leadingCoeff_mul];exact hu.mul a.unit
  · have h := a.error.mul_left (full_unit (q:=u.norm) rfl (by rw [coeff_natDegree];exact hu))
    rw [map_mul QuadraticAlgebra.norm,leadingCoeff_mul,map_mul,←hd]
    rw [show C u.norm.leadingCoeff*C H.norm.leadingCoeff*q =
        u.norm*(C H.norm.leadingCoeff*p) by rw [mul_left_comm u.norm, he];ring]
    exact h

theorem Signal.red_ne (a : Signal J p H k t) : red H ≠ 0 := by
  intro h
  apply a.full.1
  change LocalTwo.downP H.norm=0
  rw [←redNorm,h];simp [QuadraticAlgebra.norm_def]

theorem Signal.agree (a : Signal J p H k t) (b : Signal J p G k w) (hp : p.Monic)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hs : ∀ t : Integral, 2*t ∈ J → t ∈ J) : t=w := by
  have htop := compare he hs b.near (b.degree.trans hd.symm).le b.red_ne a.near
    (a.degree.trans hd.symm).le a.depth
  dsimp at htop
  rw [hd,←a.degree,coeff_natDegree,a.degree,←b.degree,coeff_natDegree,b.degree] at htop
  have h1 := full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact b.unit)
  have h2 := full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact a.unit)
  have ha := (a.error.flip a.depth).mul_left h1
  have hb := (b.error.flip b.depth).mul_left h2
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at ha
  rw [zero_add] at hb
  have hf := h2.mul (h1.mul (full_unit (q:=p) rfl (by rw [hp.coeff_natDegree];exact isUnit_one)))
  rw [zero_add,zero_add] at hf
  exact ha.agree hb hf htop

theorem poleBits (ho : Origin I p H k d 29) :
    Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm 1 := by
  obtain ⟨_,_,_,hd,_,_,hD,hu,⟨E,he,hE,hn⟩,_⟩ := ho
  have hf := full_unit hD hu
  rw [hd,←coeff_natDegree,hD]
  refine ⟨E,he,?_⟩
  rw [mul_one]
  have hd' : (E.map down*X^29).natDegree = d := by
    rw [natDegree_mul hE (pow_ne_zero _ X_ne_zero),natDegree_X_pow];exact hn
  have hm (q : K[X]) (hne : q ≠ 0) : q.leadingCoeff=1 :=
    (by decide : ∀ a : K, a ≠ 0 → a=1) _ (leadingCoeff_ne_zero.mpr hne)
  rw [Lo,degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_sub,sub_eq_zero]
  rcases hj.eq_or_lt with rfl|h
  · trans (1:K)
    · rw [←hd',coeff_natDegree];exact hm _ (mul_ne_zero hE (pow_ne_zero _ X_ne_zero))
    · rw [←hf.2,coeff_natDegree,hm _ hf.1]
  · rw [coeff_eq_zero_of_natDegree_lt (hd'.trans_lt h),
      coeff_eq_zero_of_natDegree_lt (hf.2.trans_lt h)]

theorem Origin.layer (ho : Origin I p H k d i) (hn : n < k) :
    Signal (I.comap inc) p H (n+1)
      (if n+1=k then if i=1 then allBits else 1 else 0) := by
  obtain ⟨hk,hi,_,hd,_,hnear,hD,hu,he,_⟩ := id ho
  subst d
  rw [←hD,coeff_natDegree] at hu
  refine ⟨Nat.succ_pos _,hnear.weaken hn,hD,hu,?_⟩
  split
  · next heq =>
      subst k
      rcases hi with rfl|rfl
      · exact Origin.bits ho
      · exact poleBits ho
  · next hne =>
      obtain ⟨E,he,_⟩ := he
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show n+1+1 ≤ k by omega)
      rw [←hD,coeff_natDegree] at he
      refine ⟨2^(r+1)*E,by rw [he,hr,show n+1+1+r=n+1+(r+1) by omega,pow_add];ring,?_⟩
      simp [Lo,Polynomial.map_mul,Polynomial.map_pow,two_poly (by decide : (2:K)=0)]

theorem Ready.layer {E : B[X]} (a : Ready L p G E) :
    ∃ t : K[X], t.natDegree < 29 ∧ Signal ((L.comap inc)^exponent) (p^exponent) G 1 t := by
  let g := G.norm.map down
  let b := E.map down * X^29
  let m := (p^exponent).natDegree
  have hfull : Full down m G.norm := full_unit a.degree (by
    unfold m;rw [←a.degree,coeff_natDegree];exact a.unit)
  have hg : g ≠ 0 := hfull.1
  have hd : g.natDegree = m := hfull.2
  have hm : g.Monic := (by decide : ∀ x : K, x ≠ 0 → x=1) _ (leadingCoeff_ne_zero.mpr hg)
  refine ⟨b /ₘ g,?_,by decide,a.near,a.degree,a.unit,E,by rw [pow_one];exact a.error,?_⟩
  · by_cases hz : E=0
    · simp [b,hz]
    have hlt : E.natDegree < m := lt_of_le_of_ne a.height (by
      intro h;exact leadingCoeff_ne_zero.mpr hz (by rw [←coeff_natDegree,h];exact a.vanish))
    have he : (E.map down).natDegree < m := natDegree_map_le.trans_lt hlt
    rw [natDegree_divByMonic b hm,hd]
    have hd' : b.natDegree ≤ (E.map down).natDegree + 29 := by
      unfold b
      exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_X_pow (R:=K) 29).le _)
    omega
  · change Lo m (b-g*(b /ₘ g))
    rw [←modByMonic_eq_sub_mul_div,Lo,←hd]
    exact (degree_modByMonic_lt b hm).trans_le degree_le_natDegree

def mask : K[X] := X^28+X^26+X^25+X^24+X^22+X^20+X^18+X^17+X^16+X^14+X^13+X^12+X^10+X^9+X^8+X^6+X^4+X^2+X+1

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
theorem maskStep : Lo 29 (mask*X^29+mask^2-allBits*X^29) := by
  have ht := two_poly (by decide : (2:K)=0)
  have he : mask*X^29+mask^2-allBits*X^29 =
      X^28+X^26+X^24+X^20+X^18+X^16+X^12+X^8+X^4+X^2+1 := by
    unfold mask allBits
    simp only [CharTwo.add_sq]
    ring
  rw [he]
  exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)

theorem stepInj {s : K[X]} (ht : t.natDegree < 29) (hs : s.natDegree < 29)
    (ha : Lo 29 (t*X^29+t^2-w*X^29)) (hb : Lo 29 (s*X^29+s^2-w*X^29)) : t = s := by
  by_contra hne
  have h := ha.sub hb
  have he : t*X^29+t^2-w*X^29-(s*X^29+s^2-w*X^29) = (t-s)*X^29+(t-s)^2 := by
    rw [show (t-s)^2=t^2-s^2 by rw [CharTwo.sub_eq_add,CharTwo.add_sq,CharTwo.sub_eq_add]]
    ring
  have hd := (natDegree_sub_le t s).trans_lt (max_lt ht hs)
  have hlt : ((t-s)^2).natDegree < ((t-s)*X^29).natDegree := by
    rw [natDegree_pow,natDegree_mul (sub_ne_zero.mpr hne) (pow_ne_zero _ X_ne_zero),
      natDegree_X_pow];omega
  rw [he] at h
  have hx : ((t-s)*X^29+(t-s)^2).natDegree < 29 := by
    by_cases hz : (t-s)*X^29+(t-s)^2=0
    · simp [hz]
    exact (natDegree_lt_iff_degree_lt hz).mpr h
  rw [natDegree_add_eq_left_of_natDegree_lt hlt,natDegree_mul (sub_ne_zero.mpr hne)
    (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hx
  omega

def target (k n i : ℕ) : K[X] :=
  if n+1=k then if i=1 then if n=0 then allBits else mask else 1 else 0

theorem target_spec (k n i : ℕ) :
    (target k n i).natDegree < 29 ∧
    (if n=0 then target k n i=(if n+1=k then if i=1 then allBits else 1 else 0)
     else Lo 29 (target k n i*X^29+(target k n i)^2-
       (if n+1=k then if i=1 then allBits else 1 else 0)*X^29)) := by
  have ha : allBits.natDegree < 29 := by unfold allBits;compute_degree!
  have hm : mask.natDegree < 29 := by unfold mask;compute_degree!
  have h1 : Lo 29 ((1:K[X])*X^29+1^2-1*X^29) := by
    rw [add_sub_cancel_left];simp [Lo]
  unfold target
  split_ifs <;> simp only [ha,hm,maskStep,h1,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,
    sub_zero,natDegree_zero,natDegree_one,and_true] <;> first | decide | simp [Lo];decide

theorem Ready.window {E : B[X]} (a : Ready L q G E) (hq : q.Monic) (hpin : Pinned L q)
    (ho : Origin I p H k d i) (hn : n < k) (hu : IsUnit u.norm.leadingCoeff)
    (he : (L.comap inc)^(2^n)=Ideal.span {u}*(I.comap inc)) :
    Window 1 (q^exponent).natDegree (C G.norm.leadingCoeff*q^exponent) G.norm (target k n i) := by
  have hp := ho.2.2.1
  have hlink := norm_link ho.2.2.2.2.1 hp hpin hq he
  have hA := ((ho.layer hn).scale hu hlink hp).odd
  rw [←he,←pow_mul,←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul,pow_mul q] at hA
  obtain ⟨t,ht,hG⟩ := a.layer
  let w := if n=0 then t else (t*X^29+t^2) /ₘ X^29
  have hw : if n=0 then t=w else Lo 29 (t*X^29+t^2-w*X^29) := by
    unfold w
    split_ifs
    · rfl
    rw [mul_comm (_ /ₘ _),←modByMonic_eq_sub_mul_div,Lo]
    exact (degree_modByMonic_lt _ (monic_X_pow 29)).trans_le
      (by rw [degree_X_pow])
  have hB := hG.rise n hw
  obtain ⟨g,_,hg⟩ := residuePrincipal L (hpin.good hq)
  have hg' : (((L.comap inc)^exponent)^(2^n)).map red = Ideal.span {g^(2^n)} := by
    rw [Ideal.map_pow,Ideal.map_pow,hg,Ideal.span_singleton_pow]
  have hd : (g^(2^n)).norm.natDegree=((q^exponent)^(2^n)).natDegree := by
    rw [map_pow,pin_fiber hpin hq hg,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
      hq.natDegree_map]
  have hs : ∀ t : Integral, 2*t ∈ ((L.comap inc)^exponent)^(2^n) →
      t ∈ ((L.comap inc)^exponent)^(2^n) := by
    rw [←pow_mul,mul_comm exponent,pow_mul,←contractPow]
    exact cancelTwo _
  have hwt := hB.agree hA ((hq.pow _).pow _) hg' hd hs
  obtain ⟨hz,hz'⟩ := target_spec k n i
  rw [hwt] at hw
  have heq : t=target k n i := by
    split at hw <;> rename_i h
    · rw [ite_eq_left h] at hz';exact hw.trans hz'.symm
    · rw [ite_eq_right h] at hz';exact stepInj ht hz hw hz'
  rw [←heq]
  exact hG.error

end F559Half.COverlap

end


noncomputable section
namespace F559Curve.Local
open Polynomial F559Half F559Half.COverlap F559Half.GoodTwo
open F559Half.LocalTwo (B down)
local instance : Fact (Irreducible f) := ⟨irr⟩
local instance : CharZero B := baseZero

def term (j : ℕ) : B[X] := C ((-5)^(j+1)) * X^(28-j)
def liftMask (s : Finset ℕ) := ∑ j ∈ s, term j
def code (s : Finset ℕ) : D := ∑ j ∈ s, b^(2*(j+1))

theorem maskSmall {s : Finset ℕ} : ‖code s‖ ≤ 1 := by
  apply sumBound zero_le_one
  intro j _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) bsmall.le

theorem liftDegree (s : Finset ℕ) : (liftMask s).natDegree < 29 := by
  apply Nat.lt_succ_of_le
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow];omega)

theorem liftEval {s : Finset ℕ} (h : s ⊆ Finset.range 29) :
    W 29 (liftMask s) = (-5)^29*code s := by
  rw [W,liftMask,code,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := Finset.mem_range.mp (h hj)
  rw [term,map_mul,show ev (C _) = ι ((-5)^(j+1)) from eval₂_C _ _,
    map_pow,map_neg,map_ofNat,map_pow,show ev X = r from eval₂_X _ _,←br,mul_pow,mul_pow,
    ←pow_mul,←pow_mul]
  have he : r^(j+1)*r^(28-j)=r^29 := by rw [←pow_add,show j+1+(28-j)=29 by omega]
  linear_combination b^(2*29)*b^(2*(j+1))*he

theorem liftRed (s : Finset ℕ) :
    (liftMask s).map down = ∑ j ∈ s, (X:K[X])^(28-j) := by
  change mapRingHom down (∑ j ∈ s, term j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (term j).map down=_
  rw [term,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,map_pow,map_neg,map_ofNat,
    show (-5:K)=1 by decide,one_pow,map_one,one_mul]

def selected := (Finset.range 29).filter (fun j => Even (padicValNat 2 (j+1)))

theorem allRed : (liftMask (Finset.range 29)).map down = allBits := by
  rw [liftRed]
  norm_num [Finset.sum_range_succ,allBits]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem selectedRed : (liftMask selected).map down = mask := by
  rw [liftRed,selected,Finset.sum_filter]
  have e0 : Even (padicValNat 2 (0+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (0+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e1 : ¬ Even (padicValNat 2 (1+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (1+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e2 : Even (padicValNat 2 (2+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (2+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e3 : Even (padicValNat 2 (3+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (3+1) = 2 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e4 : Even (padicValNat 2 (4+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (4+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e5 : ¬ Even (padicValNat 2 (5+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (5+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e6 : Even (padicValNat 2 (6+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (6+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e7 : ¬ Even (padicValNat 2 (7+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (7+1) = 3 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e8 : Even (padicValNat 2 (8+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (8+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e9 : ¬ Even (padicValNat 2 (9+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (9+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e10 : Even (padicValNat 2 (10+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (10+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e11 : Even (padicValNat 2 (11+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (11+1) = 2 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e12 : Even (padicValNat 2 (12+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (12+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e13 : ¬ Even (padicValNat 2 (13+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (13+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e14 : Even (padicValNat 2 (14+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (14+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e15 : Even (padicValNat 2 (15+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (15+1) = 4 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e16 : Even (padicValNat 2 (16+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (16+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e17 : ¬ Even (padicValNat 2 (17+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (17+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e18 : Even (padicValNat 2 (18+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (18+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e19 : Even (padicValNat 2 (19+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (19+1) = 2 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e20 : Even (padicValNat 2 (20+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (20+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e21 : ¬ Even (padicValNat 2 (21+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (21+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e22 : Even (padicValNat 2 (22+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (22+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e23 : ¬ Even (padicValNat 2 (23+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (23+1) = 3 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e24 : Even (padicValNat 2 (24+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (24+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e25 : ¬ Even (padicValNat 2 (25+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (25+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e26 : Even (padicValNat 2 (26+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (26+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e27 : Even (padicValNat 2 (27+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (27+1) = 2 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e28 : Even (padicValNat 2 (28+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (28+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,ite_true,ite_false]
  norm_num [mask]

theorem codeOne : loc zOne = 1+2*code (Finset.range 29) := by
  unfold zOne code b
  rw [map_add,map_one,map_mul,map_ofNat,map_sum]
  simp only [map_pow]

theorem codeTwo : loc zTwo = 1+2*code selected := by
  unfold zTwo code selected b
  rw [map_add,map_one,map_mul,map_ofNat,map_sum,Finset.sum_filter]
  simp only [apply_ite loc,map_pow,map_zero]

theorem codePole : loc zInf = 1+2*code {28} := by
  unfold zInf code b
  rw [map_add,map_one,map_pow,Finset.sum_singleton,←bpow]
  unfold b
  rw [←pow_add]

end F559Curve.Local

end


noncomputable section
namespace F559Curve.Local
open Polynomial F559Half F559Half.COverlap F559Half.CLocalTwo
open F559Half.LocalTwo (B up down upP upInj)
open F513Half.Ideals F559BoundedPole
local instance : Fact (Irreducible f) := ⟨irr⟩
local instance : CharZero B := baseZero
local instance : IsDomain A := rationalDomain

theorem rationalSign (G : A) :
    ∃ a : ℚ, G.norm.leadingCoeff=(-1)^G.norm.natDegree*a^2 := by
  have hN : G.norm=normPoly f 0 G.re G.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hh : (0:ℚ[X]).natDegree ≤ 29 := by simp
  rw [hN]
  by_cases him : G.im=0
  · refine ⟨G.re.leadingCoeff,?_⟩
    simp [normPoly,him,leadingCoeff_pow,natDegree_pow,pow_mul]
  by_cases hv : G.re=0 ∨ 2*G.re.natDegree < 2*G.im.natDegree+59
  · obtain ⟨hd,hl⟩ := norm_odd degree monic hh him hv
    refine ⟨G.im.leadingCoeff,?_⟩
    rw [hl,hd,pow_add,pow_mul];ring
  push Not at hv
  obtain ⟨hd,hl⟩ := norm_even degree hh hv.1 (b:=G.im) (Or.inr (by omega))
  exact ⟨G.re.leadingCoeff,by rw [hl,hd,pow_mul];ring⟩

def signed (q : B[X]) : D := (-1)^q.natDegree * ev q

theorem evaluated (q : B[X]) :
    loc (AdjoinRoot.mk f ((-1)^(upP q).natDegree*upP q)) = signed q := by
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change loc ((-1:T)^(q.map up).natDegree*eval₂ (algebraMap ℚ T) θ (q.map up)) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map,map_mul,map_pow,map_neg,map_one,
    Polynomial.hom_eval₂]
  rfl

theorem signedNe {q : B[X]} (hq : q.Monic) : signed q ≠ 0 := by
  have hw := unitW (p:=q) rfl (by rw [hq.leadingCoeff];exact isUnit_one)
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro h
  rw [W,h,mul_zero,norm_zero] at hw
  exact zero_ne_one hw

theorem normSigned {s : A} (hs : s ≠ 0) {q : ℚ[X]} (hq : q.Monic)
    (hh : Ideal.span {embed f s.norm}=Ideal.span {embed f q}) :
    IsSquare (AdjoinRoot.mk f ((-1)^q.natDegree*q)) := by
  have h1 := reflectDvd f _ _ (Ideal.span_singleton_le_span_singleton.mp hh.le)
  have h2 := reflectDvd f _ _ (Ideal.span_singleton_le_span_singleton.mp hh.ge)
  have he := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hq h1
    (natDegree_le_of_dvd h2 hq.ne_zero)
  have hs' := curveNormNe degree hs
  have hd := le_antisymm (natDegree_le_of_dvd h2 hq.ne_zero) (natDegree_le_of_dvd h1 hs')
  obtain ⟨a,ha⟩ := rationalSign s
  have ha0 : a ≠ 0 := by
    intro hz
    exact (leadingCoeff_ne_zero.mpr hs') (by rw [ha,hz];simp)
  rw [ha,hd,map_mul,map_pow,map_neg,map_one,map_pow] at he
  have hv : AdjoinRoot.mk f s.norm = (AdjoinRoot.mk f s.re)^2 := by
    rw [QuadraticAlgebra.norm_def,map_sub,map_add,map_mul,map_mul,map_mul,map_mul,
      map_mul,map_zero,AdjoinRoot.mk_self]
    ring
  have hc : AdjoinRoot.mk f (C a) ≠ 0 := by
    rw [AdjoinRoot.mk_C]
    exact (map_ne_zero_iff _ (algebraMap ℚ T).injective).mpr ha0
  rw [he,map_mul,map_mul,map_pow,map_pow,map_neg,map_one] at hv
  refine ⟨AdjoinRoot.mk f s.re/AdjoinRoot.mk f (C a),?_⟩
  rw [←sq,div_pow,eq_div_iff (pow_ne_zero _ hc),map_mul,map_pow,map_neg,map_one,←hv]
  ring

theorem productSigned {L J : Ideal A} {q : B[X]} {P : Pair} (hq : q.Monic)
    (hpin : Pinned L q) (hJ : J * bar J = Ideal.span {embed f P.u})
    (h : Same (L*J) 1) : IsSquare (signed q * loc P.value) := by
  obtain ⟨s,hs,he⟩ := principalOfSame h
  have hp : L * bar L = Ideal.span {embed f (upP q)} := by
    unfold Pinned at hpin
    rw [inc_affine] at hpin
    exact hpin
  have hh : Ideal.span {embed f s.norm}=Ideal.span {embed f (upP q * P.u)} := by
    change Ideal.span {algebraMap ℚ[X] A s.norm}=_
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    change Ideal.span {s * conjugate f s}=_
    rw [←Ideal.span_singleton_mul_span_singleton]
    have hb : Ideal.span {conjugate f s}=bar (L*J) := by
      unfold bar;rw [he,Ideal.map_span,Set.image_singleton]
    rw [hb,←he,show bar (L*J)=bar L*bar J from Ideal.map_mul _ _ _,
      mul_mul_mul_comm,hp,hJ,Ideal.span_singleton_mul_span_singleton,map_mul]
  have hm : (upP q).Monic := hq.map up
  have hn := normSigned hs (hm.mul P.mu) hh
  rw [natDegree_mul hm.ne_zero P.mu.ne_zero,pow_add,mul_mul_mul_comm,map_mul] at hn
  rw [←evaluated,Pair.value,←map_mul]
  obtain ⟨z,hz⟩ := hn
  exact ⟨loc z,by rw [hz,map_mul]⟩

theorem sameSigned {L : Ideal A} {q : B[X]} {P : Pair} (hq : q.Monic)
    (hpin : Pinned L q) (h : Same L P.ideal ∨ Same L (bar P.ideal)) :
    IsSquare (signed q * loc P.value) := by
  have hp : P.ideal * bar P.ideal = Ideal.span {embed f P.u} :=
    F559Half.Ideals.pair_conj sep11 P.div
  rcases h with h|h
  · apply productSigned (J:=bar P.ideal) hq hpin
    · rw [show bar (bar P.ideal) = P.ideal from doubleBar _,mul_comm,hp]
    exact (h.mul (Same.refl _)).trans P.cancel
  · apply productSigned hq hpin hp
    apply (h.mul (Same.refl _)).trans
    rw [mul_comm];exact P.cancel

theorem imageSigned {L : Ideal Rational} {q E : B[X]} {G : Integral} (a : Ready L q G E)
    {z : D} (h : IsSquare (W (q^exponent).natDegree (G.norm+2*E)/(W (q^exponent).natDegree G.norm*z)))
    (hq : q.Monic) : IsSquare (signed q / z) := by
  have hG := unitW a.degree a.unit
  have hG' : W (q^exponent).natDegree G.norm ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hG];exact one_ne_zero)
  have h' := (WnormSquare (q^exponent).natDegree G).mul h
  rw [←a.error,←div_div,←mul_div_assoc,mul_div_cancel₀ _ hG'] at h'
  obtain ⟨v,hv⟩ := leading_sign G
  have hv0 : ι v ≠ 0 := by
    have hu := (a.unit.map ι).ne_zero
    rw [hv,map_mul,map_pow,map_pow] at hu
    exact fun hz => hu (by rw [hz];simp)
  obtain ⟨m,hm⟩ := exponent_odd
  let n := (q^exponent).natDegree
  have he : W n (C G.norm.leadingCoeff*q^exponent) =
      (b^n * ι v * (signed q)^m)^2 * signed q := by
    have hn : (-1:D)^n=((-1:D)^q.natDegree)^exponent := by
      unfold n;rw [natDegree_pow,mul_comm,pow_mul]
    rw [W,map_mul,show ev (C _) = ι G.norm.leadingCoeff from eval₂_C _ _,hv,
      a.degree,map_mul,map_pow,map_pow,map_neg,map_one,map_pow]
    rw [hn]
    unfold signed
    rw [hm]
    ring
  rw [he,mul_div_assoc] at h'
  let y := b^n * ι v * (signed q)^m
  have hy : y ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ bne) hv0)
    (pow_ne_zero _ (signedNe hq))
  have hh := h'.div (IsSquare.sq y)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hy)] at hh
  exact hh

end F559Curve.Local

end


noncomputable section
namespace F559Curve
open NumberField IsDedekindDomain F513Half.Ideals
open scoped NumberField
local instance : Fact (Irreducible f) := ⟨irr⟩

open Polynomial F559Half F559Half.COverlap F559Half.CLocalTwo
open F559Half.LocalTwo (B up down upP)
local instance : IsDomain A := rationalDomain

def gapIndex : Disk → ℕ
  | .pole => 29
  | _ => 1

theorem switchRel {R I : Ideal A} {P : Pair} {m : ℕ} (h : Same (R*I) 1)
    (e : Same R (P.ideal^m) ∨ Same R ((bar P.ideal)^m)) :
    Same I (P.ideal^m) ∨ Same I ((bar P.ideal)^m) := by
  have hp := P.cancel.pow m
  rw [mul_pow,one_pow] at hp
  rcases e with e|e
  · exact .inr (h.cancel ((e.mul (Same.refl _)).trans hp))
  · rw [mul_comm] at hp
    exact .inl (h.cancel ((e.mul (Same.refl _)).trans hp))

theorem chart {x y : ℚ} {k n : ℕ} {d : Disk} {P : Pair}
    (h : Start x y k d) (c : Chain (origin x y d) n P) :
    ∃ I : Ideal A, ∃ p H r, Origin I p H k r (gapIndex d) ∧
      (Same I (P.ideal^(2^n)) ∨ Same I ((bar P.ideal)^(2^n))) := by
  have e := c.classRel
  obtain ⟨hc,hx,hk,hd⟩ := h
  cases d with
  | pole =>
    obtain ⟨I,p,H,ho,hr⟩ := poleStart hc hk hd
    exact ⟨I,p,H,59,ho,switchRel hr e⟩
  | pos =>
    obtain ⟨p,H,ho⟩ := finiteStart hc hx hk hd.1 hd.2
    exact ⟨_,p,H,2,ho,e⟩
  | neg =>
    have hy : ‖((-y-1:ℚ):Padic 2)‖ ≤ (1:ℝ)/4 := by
      rw [show -y-1= -(y+1) by ring,Rat.cast_neg,norm_neg];exact hd.2
    obtain ⟨p,H,ho⟩ := finiteStart (y:=-y) (by rw [neg_sq];exact hc) hx hk hd.1 hy
    refine ⟨pt x (-y)*pt 1 (-1),p,H,2,ho,?_⟩
    have hm : bar (origin x y .neg) = pt x (-y)*pt 1 (-1) := by
      unfold origin bar
      rw [Ideal.map_mul];exact congrArg₂ (· * ·) (barPoint x y) (barPoint 1 1)
    rw [←hm]
    rcases e with e|e
    · right
      have hb := e.barMap
      unfold bar at *
      rwa [Ideal.map_pow] at hb
    · left
      have hb := e.barMap
      rw [show bar ((bar P.ideal)^(2^n)) = (bar (bar P.ideal))^(2^n) from Ideal.map_pow _ _ _,
        show bar (bar P.ideal) = P.ideal from doubleBar _] at hb
      exact hb

theorem chainData {x y : ℚ} {k n : ℕ} {d : Disk} {P : Pair}
    (h : Start x y k d) (c : Chain (origin x y d) n P) :
    ∃ I : Ideal A, ∃ p H r, ∃ (L : Ideal A) (u : Integral),
      Origin I p H k r (gapIndex d) ∧ Good L ∧
      (Same L P.ideal ∨ Same L (bar P.ideal)) ∧ red u ≠ 0 ∧
      (∃ q : B[X], q.Monic ∧ u ∣ affine q) ∧
      (L.comap inc)^(2^n) = Ideal.span {u} * (I.comap inc) := by
  obtain ⟨I,p,H,r,ho,e⟩ := chart h c
  have hp := ho.2.2.1
  have hi := ho.2.2.2.2.1
  have hn : P.ideal * bar P.ideal ≠ ⊥ := by
    unfold bar Pair.ideal
    rw [F559Half.Ideals.pair_conj (f:=f) sep11 P.div,Ne,Ideal.span_singleton_eq_bot]
    exact fun he => P.mu.ne_zero (congrArg QuadraticAlgebra.re he)
  rcases e with e|e
  · obtain ⟨L,u,hL,hr,hu,hq,he⟩ :=
      liftPower hp hi (by positivity) (left_ne_zero_of_mul hn) e
    exact ⟨I,p,H,r,L,u,ho,hL,.inl hr,hu,hq,he⟩
  · obtain ⟨L,u,hL,hr,hu,hq,he⟩ :=
      liftPower hp hi (by positivity) (right_ne_zero_of_mul hn) e
    exact ⟨I,p,H,r,L,u,ho,hL,.inr hr,hu,hq,he⟩

/-- No class in this chain is divisible by 2^k from the center.
In the integral chart compare the first nonzero coefficient of the
normalized norm after killing the odd order of the special fiber. -/
theorem depth_bound {x y : ℚ} {k n : ℕ} {d : Disk} {P : Pair}
    (h : Start x y k d) (c : Chain (origin x y d) n P) : n < k := by
  obtain ⟨I,p,H,r,L,u,ho,hL,_,hu,hq,he⟩ := chainData h c
  by_contra! hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  apply ho.not_deep (goodPower hL (2^m)) hu hq
  rw [pow_add,mul_comm (2^k : ℕ),pow_mul] at he
  exact (congrArg (fun J : Ideal Integral => J^(2^k)) (contractPow L (2^m))).trans he

open Local
local instance : CharZero B := baseZero

theorem profileCode (k n : ℕ) (d : Disk) :
    ∃ s : Finset ℕ, s ⊆ Finset.range 29 ∧
      (liftMask s).map down = target k n (gapIndex d) ∧
      (1+2*code s=1 ∨ 1+2*code s=loc (lastClass k d)) := by
  by_cases h : n+1=k
  · subst k
    have hf : ∃ s : Finset ℕ, s ⊆ Finset.range 29 ∧
        (liftMask s).map down = target (n+1) n 1 ∧
        (1+2*code s=1 ∨ 1+2*code s=loc (if n+1=1 then zOne else zTwo)) := by
      by_cases hn : n=0
      · subst n
        exact ⟨Finset.range 29,Finset.Subset.refl _,allRed,.inr codeOne.symm⟩
      refine ⟨selected,Finset.filter_subset _ _,?_,.inr ?_⟩
      · simp [target,hn,selectedRed]
      · simpa [hn] using codeTwo.symm
    cases d with
    | pos => exact hf
    | neg => exact hf
    | pole =>
      refine ⟨{28},by simp,?_,.inr codePole.symm⟩
      simp [liftRed,target,gapIndex]
  refine ⟨∅,Finset.empty_subset _,?_,.inl ?_⟩
  · simp [liftRed,target,h]
  · simp [Local.code]

theorem combineSquares {x y z : D} (hy : y ≠ 0) (h : IsSquare (y*x))
    (g : IsSquare (y/z)) : IsSquare (x/z) := by
  have e : y*x*(y/z)=y^2*(x/z) := by ring
  have t := (h.mul g).div (IsSquare.sq y)
  rw [e,mul_div_cancel_left₀ _ (pow_ne_zero 2 hy)] at t
  exact t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem profileLift {L : Ideal A} {P : Pair} {q E : B[X]} {G : Integral}
    {s : Finset ℕ} (hs : s ⊆ Finset.range 29) (hq : q.Monic) (hpin : Pinned L q)
    (hP : Same L P.ideal ∨ Same L (bar P.ideal)) (a : Ready L q G E)
    (ht : Window 1 (q^exponent).natDegree (C G.norm.leadingCoeff*q^exponent)
      G.norm ((liftMask s).map down)) : IsSquare (loc P.value / (1+2*code s)) := by
  obtain ⟨E',he,hlo⟩ := ht
  rw [a.error,pow_one] at he
  have he' : E=E' := mul_left_cancel₀ (show (2:B[X]) ≠ 0 by norm_num) (add_left_cancel he)
  subst E'
  rw [liftRed] at hlo
  have hs' := windowSquare a.height a.vanish a.degree a.unit (liftDegree s)
    (liftEval hs) maskSmall (by rw [liftRed];exact hlo)
  exact combineSquares (signedNe hq) (sameSigned hq hpin hP) (imageSigned a hs' hq)

/-- At layers ≥ 2 the image is a local square. The last doubling into
layer two acts on the coefficient vector by the triangular halving
operator, hence the parity mask in zTwo. -/
theorem local_profile {x y : ℚ} {k n : ℕ} {d : Disk} {P : Pair}
    (h : Start x y k d) (c : Chain (origin x y d) n P) (hn : n < k) :
    IsSquare (loc P.value) ∨ IsSquare (loc P.value / loc (lastClass k d)) := by
  obtain ⟨I,p,H,r,L,u,ho,hL,hP,_,⟨l,hl,hlu⟩,he⟩ := chainData h c
  obtain ⟨_,_,_,q,_,_,_,_,hq,hpin,_⟩ := hL.normal
  obtain ⟨G,E,a⟩ := hpin.prepare hq
  have ht := a.window hq hpin ho hn (normUnit hl hlu) he
  obtain ⟨s,hs,hmask,hclass⟩ := profileCode k n d
  rw [←hmask] at ht
  have hsq := profileLift hs hq hpin hP a ht
  rcases hclass with heq|heq
  · left
    rwa [heq,div_one] at hsq
  · right
    rwa [heq] at hsq

theorem terminal {x y : ℚ} {k : ℕ} {d : Disk} (h : Start x y k d) :
    ∃ P : Pair, ¬ IsSquare P.value ∧
      (IsSquare (loc P.value) ∨ IsSquare (loc P.value / loc (lastClass k d))) := by
  let reached (n : ℕ) : Prop := ∃ P, Chain (origin x y d) n P
  have h0 : ∃ n, reached n := by
    obtain ⟨P,hP⟩ := represent _ (initial h)
    exact ⟨0,P,.base hP⟩
  have hb : ∀ n, reached n → n ≤ k := fun _ ⟨_,c⟩ => (depth_bound h c).le
  classical
  let n := Nat.findGreatest reached k
  obtain ⟨P,c⟩ : reached n := Nat.findGreatest_spec (hb _ (Classical.choose_spec h0))
    (Classical.choose_spec h0)
  refine ⟨P,?_,local_profile h c (depth_bound h c)⟩
  intro he
  have hnext : reached (n+1) := advance c (P.half he)
  exact Nat.not_succ_le_self n (Nat.le_findGreatest (hb _ hnext) hnext)

end F559Curve

end
