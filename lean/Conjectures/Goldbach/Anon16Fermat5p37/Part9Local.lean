import Conjectures.Goldbach.Anon16Fermat5p37.Part9Window

noncomputable section
namespace F537Curve.Local
open Polynomial NumberField IsDedekindDomain F537Half F537Half.COverlap
open F537Half.LocalTwo (B up down upP downKer M)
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

theorem bpow : b^37=2 := by unfold b;rw [←map_pow,beta_pow,map_ofNat]
theorem br : b^2*r= -5 := by unfold b r;rw [←map_pow,←map_mul,beta_theta,map_neg,map_ofNat]
theorem bsmall : ‖b‖ < 1 := by
  exact (FinitePlace.norm_lt_one_iff_mem T dyadic betaInt).mpr
    (Ideal.subset_span (Set.mem_singleton _))

theorem twoSmall : ‖(2:D)‖ < 1 := by
  rw [←bpow,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) bsmall (by decide)

theorem bne : b ≠ 0 := by
  intro h
  have hh := bpow
  rw [h,zero_pow (by decide : 37 ≠ 0)] at hh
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

theorem twoNeD : (2:D) ≠ 0 := bpow ▸ pow_ne_zero 37 bne

theorem smallW {p : B[X]} {n : ℕ} (hd : p.natDegree ≤ n+18)
    (hz : p.coeff (n+18)=0) (hlo : Lo n (p.map down)) :
    ‖W (n+18) p‖ < ‖(2:D)‖ := by
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr bne
  have h2 : ‖(2:D)‖=‖b‖^37 := by rw [←norm_pow,bpow]
  rw [expansion hd,h2]
  refine lt_of_le_of_lt (b:=‖b‖^38) ?_ ?_
  swap
  · rw [pow_succ ‖b‖ 37];exact mul_lt_of_lt_one_right (by positivity) bsmall
  apply sumBound (by positivity)
  intro j hj
  have hj' := Finset.mem_range.mp hj
  by_cases htop : j=n+18
  · rw [htop,hz,map_zero,zero_mul,zero_mul,norm_zero]; positivity
  rw [norm_mul,norm_mul,norm_pow,nFive,one_pow,mul_one,norm_pow]
  by_cases h : n ≤ j
  · rw [Lo,degree_lt_iff_coeff_zero] at hlo
    have hh := hlo j h
    rw [coeff_map] at hh
    obtain ⟨q,hq⟩ := downKer.mp hh
    rw [hq,map_mul,map_ofNat,norm_mul,h2]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (by positivity : 0 ≤ ‖b‖^37) (nBase q).1) (by positivity)) ?_
    rw [←pow_add]
    exact pow_le_pow_of_le_one hb.le bsmall.le (by omega)
  · exact (mul_le_of_le_one_left (by positivity) (nBase _).1).trans
      (pow_le_pow_of_le_one hb.le bsmall.le (by omega))

theorem WnormSquare (n : ℕ) (G : CLocalTwo.Integral) : IsSquare (W n G.norm) := by
  have he : r^37= -(5^37/4) := by
    unfold r
    rw [←map_pow,theta_pow,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat]
  have hf : 4*(r^37+5^36)+5^36=0 := by
    have h4 : (4:D) ≠ 0 := by rw [show (4:D)=2^2 by ring];exact pow_ne_zero _ twoNeD
    rw [he]
    field_simp
    ring
  have hG : G.norm=G.re^2-3814697265625*G.re*G.im-(X^37+5^36)*G.im^2 := by
    rw [QuadraticAlgebra.norm_def];ring
  refine ⟨b^n*(ev G.re-5^18/2*ev G.im),?_⟩
  rw [W,hG,map_sub,map_sub,map_pow,map_mul,map_mul,map_ofNat,map_mul,map_add,
    map_pow,show ev X=r from eval₂_X _ _,map_pow,map_ofNat,map_pow,mul_comm 2 n,pow_mul]
  have h2 := twoNeD
  field_simp
  linear_combination -(b^n*ev G.im)^2*hf

theorem windowW {n : ℕ} {E G T : B[X]} {z : D} (hE : E.natDegree ≤ n)
    (hE' : E.coeff n=0) (hG : G.natDegree=n) (ht : T.natDegree < 18)
    (hv : W 18 T=(-5)^18*z)
    (h : Lo n (E.map down*X^18-G.map down*T.map down)) :
    ‖W n E-W n G*z‖ < ‖(2:D)‖ := by
  let P := E*X^18-G*T
  have hgt : (G*T).natDegree < n+18 := by
    apply natDegree_mul_le.trans_lt
    omega
  have hd : P.natDegree ≤ n+18 := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) hgt.le)
    rw [natDegree_X_pow];omega
  have hx : P.coeff (n+18) = 0 := by
    rw [show P=E*X^18-G*T from rfl,coeff_sub,coeff_mul_X_pow,hE',
      coeff_eq_zero_of_natDegree_lt hgt,sub_zero]
  have hlo : Lo n (P.map down) := by
    unfold P
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,map_X]
    exact h
  have hs := smallW hd hx hlo
  have hh : W (n+18) P = (-5)^18*(W n E-W n G*z) := by
    have h18 : b^(2*18)*r^18=(-5)^18 := by rw [pow_mul,←mul_pow,br]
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
    (ht : T.natDegree < 18) (hv : W 18 T=(-5)^18*z) (hz : ‖z‖ ≤ 1)
    (h : Lo n (E.map down*X^18-G.map down*T.map down)) :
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

end F537Curve.Local
