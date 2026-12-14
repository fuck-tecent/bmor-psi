import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part054AspectGainBoundary
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part046HeckeRegularProfileWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part053AspectGainBox
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part039AnnularDistinctCross

-- CrossPhysical
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private unit_interval from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
open private slice_opp from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part054AspectGainBoundary
open private detect detect_congruence from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector
open private sign_iff from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

set_option maxHeartbeats 850000 in
noncomputable def hurwitzCrossUnits (q a b:ℕ):ℝ:=
  ∑v∈Ioc a b,if v.Coprime q then (1:ℝ) else 0

set_option maxHeartbeats 850000 in
noncomputable def hurwitzCrossProduct (p a b A B x X y Y:ℕ):ℝ:=
  (1/(p:ℝ))*(∑k∈Ioc a b,hurwitzCrossUnits k (max x k) X)*
    (∑l∈Ioc (max A y) B,hurwitzCrossUnits l y (min Y (l-1)))

set_option maxHeartbeats 850000 in
private theorem cross_units_bound {q:ℕ} (qp:0<q) (a b:ℕ):
    |hurwitzCrossUnits q a b-(q.totient:ℝ)/q*(b-a:ℕ)|≤2*(q.divisors.card:ℝ):=by
  rcases le_total a b with ab|ba
  · have h:=unit_interval q a b qp ab
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_comm] at h
    exact h
  · rw [hurwitzCrossUnits,Ioc_eq_empty_of_le ba,sum_empty,Nat.sub_eq_zero_of_le ba,
      Nat.cast_zero,mul_zero,sub_zero,abs_zero];positivity

set_option maxHeartbeats 850000 in
private theorem cross_units_row {a b p W:ℕ} (bp:b≤p) {C:ℝ} (cp:0≤C)
    (divisor:∀k:ℕ,0<k→k≤p→(k.divisors.card:ℝ)≤C)
    (x X:ℕ→ℕ) (XW:∀k∈Ioc a b,X k≤W):
    let u:=∑k∈Ioc a b,hurwitzCrossUnits k (x k) (X k)
    let v:=∑k∈Ioc a b,(k.totient:ℝ)/k*((X k-x k:ℕ):ℝ)
    |u-v|≤2*b*C ∧ |u|≤(b:ℝ)*W ∧ |v|≤(b:ℝ)*W:=by
  dsimp only
  have agg {F:ℕ→ℝ} {D:ℝ} (d0:0≤D) (f:∀k∈Ioc a b,|F k|≤D):
      |∑k∈Ioc a b,F k|≤(b:ℝ)*D:=by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum f).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) d0
  refine ⟨?_,?_,?_⟩
  · rw [←sum_sub_distrib,mul_assoc,mul_left_comm]
    apply agg (by positivity)
    intro k hk;obtain ⟨ak,kb⟩:=mem_Ioc.mp hk
    have kp:=Nat.zero_lt_of_lt ak
    exact (cross_units_bound kp _ _).trans
      (mul_le_mul_of_nonneg_left (divisor k kp (kb.trans bp)) (by norm_num))
  · apply agg (by positivity);intro k hk
    unfold hurwitzCrossUnits
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑_v∈Ioc (x k) (X k),(1:ℝ):=by
        apply sum_le_sum;intro v _;split <;> simp
      _ ≤ _:=by rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc];exact_mod_cast (Nat.sub_le ..).trans (XW k hk)
  · apply agg (by positivity);intro k hk
    have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1)
    rw [abs_of_nonneg (by positivity)]
    apply (mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one kp).mpr
      (Nat.cast_le.mpr (Nat.totient_le k)))).trans
    exact Nat.cast_le.mpr ((Nat.sub_le ..).trans (XW k hk))

set_option maxHeartbeats 850000 in
theorem hurwitz_cross_independent_count {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p a b A B x X y Y:ℕ),0<p → b≤p → B≤p →
      |hurwitzCrossProduct p a b A B x X y Y-hurwitzCrossTotientBox p a b A B x X y Y|≤
       C*(p:ℝ)^ε*((b:ℝ)*B*(X+Y:ℝ)/p):=by
  obtain ⟨C,cp,divisor⟩:=QuarticEqualGapDivisors.card_divisors_le_rpow ep
  refine ⟨2*C,by positivity,?_⟩
  intro p a b A B x X y Y pp bp Bp
  have bd (k:ℕ) (kp:0<k) (kb:k≤p):(k.divisors.card:ℝ)≤C*(p:ℝ)^ε:=
    (divisor k kp.ne').trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr kb) ep.le) cp.le)
  let U:=∑k∈Ioc a b,hurwitzCrossUnits k (max x k) X
  let V:=∑l∈Ioc (max A y) B,hurwitzCrossUnits l y (min Y (l-1))
  let U':=∑k∈Ioc a b,(k.totient:ℝ)/k*((X-max x k:ℕ):ℝ)
  let V':=∑l∈Ioc (max A y) B,(l.totient:ℝ)/l*((min Y (l-1)-y:ℕ):ℝ)
  obtain ⟨ua,_,ub⟩:=cross_units_row (a:=a) bp (by positivity) bd (fun k=>max x k) (fun _=>X) (fun _ _=>le_rfl)
  obtain ⟨va,vb,_⟩:=cross_units_row (a:=max A y) Bp (by positivity) bd (fun _=>y)
    (fun l=>min Y (l-1)) (fun _ _=>min_le_left ..)
  change |1/(p:ℝ)*U*V-1/(p:ℝ)*U'*V'|≤_
  rw [show 1/(p:ℝ)*U*V-1/(p:ℝ)*U'*V'=1/(p:ℝ)*((U-U')*V+U'*(V-V')) by ring,
    abs_mul,abs_of_nonneg (by positivity:0≤1/(p:ℝ))]
  apply mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity:0≤1/(p:ℝ)) |>.trans
  rw [abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul ua vb (abs_nonneg _) (by positivity))
    (mul_le_mul ub va (abs_nonneg _) (by positivity))) (by positivity:0≤1/(p:ℝ))).trans_eq (by ring)

end YoungWu

namespace YoungWu
open private detect detect_congruence from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector
open private sign_iff from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
open private slice_opp from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part054AspectGainBoundary

noncomputable def hurwitzCrossPoint (p:ℕ) (s:Bool) (k l h j:ℕ):ℝ:=
  if k<h ∧ j<l then
    if h.Coprime k ∧ j.Coprime l then
      (if HurwitzModularHit p s (h,k) (j,l) then 1 else 0)-1/p
    else 0
  else 0

theorem hurwitz_cross_point_residue {p:ℕ} [Fact p.Prime] (p3:3≤p) {k l h j:ℕ}
    (kh:k<h) (jl:j<l) (jp:0<j) (uh:¬p∣h) (ul:¬p∣l) (uj:¬p∣j)
    (hk:h.Coprime k) (jlc:j.Coprime l) (w z:Bool):
    hurwitzCrossPoint p (w.xor z) k l h j=
      (if (h,k)≠(j,l) ∧ hurwitzSignedRayResidue p ((h,k),w)=hurwitzSignedRayResidue p ((j,l),z)
      then (1:ℝ) else 0)-1/p:=by
  have hp:=Nat.zero_lt_of_lt kh
  have lp:=jp.trans jl
  have un (n:ℕ) (a:¬p∣n):(n:ZMod p)≠0:=fun e=>a ((ZMod.natCast_eq_zero_iff ..).mp e)
  have neq (e:(h,k)=(j,l)):False:=by simp only [Prod.mk.injEq] at e;omega
  have diff:h*l≠j*k:=by
    have t:=lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left kh jp) (Nat.mul_le_mul_right h jl.le)
    rw [mul_comm h l];exact t.ne'
  have sign:hurwitzSignedRayResidue p ((h,k),w)=hurwitzSignedRayResidue p ((j,l),z) ↔
      ((h*l:ℕ):ZMod p)=(if w.xor z then -((j*k:ℕ):ZMod p) else ((j*k:ℕ):ZMod p)):=by
    rw [sign_iff p w z (un h uh) (un j uj),Nat.cast_mul,Nat.cast_mul,
      mul_comm (h:ZMod p),mul_comm (j:ZMod p),neg_mul]
  have e:HurwitzModularHit p (w.xor z) (h,k) (j,l) ↔
      (h,k)≠(j,l) ∧ hurwitzSignedRayResidue p ((h,k),w)=hurwitzSignedRayResidue p ((j,l),z):=by
    rw [sign,and_iff_right neq]
    exact (detect_congruence (by omega) hp lp uh ul _).symm.trans (and_iff_right diff)
  rw [hurwitzCrossPoint,ite_eq_left (And.intro kh jl),ite_eq_left (And.intro hk jlc)]
  simp only [e]

private theorem cross_fiber {p k l x X y Y:ℕ} (hp:p.Prime) (kb:k<p) (lb:l<p)
    (xp:X≤p^2) (yp:Y≤p^2) (s:Bool):
    (∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzCrossPoint p s k l h j)=
      (∑n∈hurwitzCompactLevels (p^3),
        ((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s (max x k) X y (min Y (l-1))).card:ℝ))-
      1/(p:ℝ)*hurwitzCrossUnits k (max x k) X*hurwitzCrossUnits l y (min Y (l-1)):=by
  let H:=Ioc (max x k) X;let J:=Ioc y (min Y (l-1));let S:=hurwitzCompactLevels (p^3)
  let F:=hurwitzDeterminantForm k l s
  let G (h j:ℕ):=(if h.Coprime k ∧ j.Coprime l then
      (if HurwitzModularHit p s (h,k) (j,l) then (1:ℝ) else 0)-1/p else 0)
  let A (h j:ℕ) (n:ℤ):=if h.Coprime k ∧ j.Coprime l ∧ F h j=(p:ℤ)*n then (1:ℝ) else 0
  let U (q v:ℕ):=if v.Coprime q then (1:ℝ) else 0
  have each (h:ℕ) (hh:h∈H) (j:ℕ) (hj:j∈J):
      G h j=(∑n∈S,A h j n)-1/(p:ℝ)*U k h*U l j:=by
    have h2:=(mem_Ioc.mp hh).2.trans xp
    have j2:=((mem_Ioc.mp hj).2.trans (min_le_left ..)).trans yp
    have cap:h*l+j*k≤p*p^3:=hurwitz_modular_compact_cap hp kb lb h2 j2
    have ht:|F h j|≤(p:ℤ)*(p^3:ℕ):=by
      apply (abs_add_le ..).trans
      rw [Nat.mul_comm h,Nat.mul_comm j] at cap
      cases s <;> simpa [hurwitzDetSign,abs_mul] using
        (show (l:ℤ)*h+k*j≤(p:ℤ)*(p^3:ℕ) by exact_mod_cast cap)
    by_cases u:h.Coprime k
    · by_cases v:j.Coprime l
      · simp only [G,A,U,and_iff_right u,and_iff_right v,ite_eq_left u,ite_eq_left v,
          ite_eq_left (And.intro u v),mul_one]
        congr 1
        refine Eq.trans ?_ (detect hp.pos ht)
        by_cases hit:HurwitzModularHit p s (h,k) (j,l)
        · rw [ite_eq_left hit]
          change F h j ≠ 0 ∧ (p:ℤ)∣F h j at hit
          rw [ite_eq_left hit]
        · rw [ite_eq_right hit]
          change ¬(F h j ≠ 0 ∧ (p:ℤ)∣F h j) at hit
          rw [ite_eq_right hit]
      · simp [G,A,U,v]
    · simp [G,A,U,u]
  have count (n:ℤ):(∑h∈H,∑j∈J,A h j n)=
      ((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s (max x k) X y (min Y (l-1))).card:ℝ):=by
    let Q:=(H×ˢJ).filter (fun z=>z.1.Coprime k ∧ z.2.Coprime l ∧ F z.1 z.2=(p:ℤ)*n)
    have eq:Q=hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s (max x k) X y (min Y (l-1)):=by
      ext z;simp only [Q,H,J,hurwitzPrimitiveDeterminantPoints,mem_filter,mem_product,F];tauto
    rw [←sum_product (f:=fun z:ℕ×ℕ=>A z.1 z.2 n)]
    dsimp only [A]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,←eq]
  unfold hurwitzCrossPoint
  rw [slice_opp k l x X y Y G]
  trans ∑h∈H,∑j∈J,((∑n∈S,A h j n)-1/(p:ℝ)*U k h*U l j)
  · exact sum_congr rfl (fun h hh=>sum_congr rfl (each h hh))
  · simp_rw [sum_sub_distrib,←mul_sum,←sum_mul]
    simp_rw [sum_comm (s:=J) (t:=S)]
    rw [sum_comm (s:=H) (t:=S)]
    simp_rw [count]
    rw [←mul_sum]
    rfl

end YoungWu

namespace YoungWu

theorem hurwitz_cross_point_box {p a b A B x X y Y:ℕ} (hp:p.Prime)
    (bp:b<p) (Bp:B<p) (xp:X≤p^2) (yp:Y≤p^2) (s:Bool):
    (∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzCrossPoint p s k l h j)=
      hurwitzCrossSum p s a b A B x X y Y (p^3)+hurwitzCrossDensityBox p s a b A B x X y Y (p^3)-
      hurwitzCrossProduct p a b A B x X y Y:=by
  let I:=Ioc (max A y) B
  let J:=Ioc a b
  let N:=hurwitzCompactLevels (p^3)
  let P (k l:ℕ):=∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzCrossPoint p s k l h j
  let C (k l:ℕ) (n:ℤ):=((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s (max x k) X y
      (min Y (l-1))).card:ℝ)
  have zero (l:ℕ) (ly:l≤y) (k:ℕ):P k l=0:=by
    apply sum_eq_zero;intro h _;apply sum_eq_zero;intro j hj
    have e:¬(k<h ∧ j<l):=fun t=>(not_lt.mpr (ly.trans (mem_Ioc.mp hj).1.le)) t.2
    exact ite_eq_right e
  rw [sum_comm]
  trans ∑l∈I,∑k∈J,P k l
  · symm;apply sum_subset
    · intro l hl;obtain ⟨h,u⟩:=mem_Ioc.mp hl;exact mem_Ioc.mpr ⟨(max_lt_iff.mp h).1,u⟩
    · intro l hl no;apply sum_eq_zero;intro k _
      exact zero _ (by simp only [I,mem_Ioc] at hl no;omega) _
  trans ∑l∈I,∑k∈J,((∑n∈N,C k l n)-1/(p:ℝ)*hurwitzCrossUnits k (max x k) X*
    hurwitzCrossUnits l y (min Y (l-1)))
  · apply sum_congr rfl;intro l hl;apply sum_congr rfl;intro k hk
    exact cross_fiber hp ((mem_Ioc.mp hk).2.trans_lt bp) ((mem_Ioc.mp hl).2.trans_lt Bp) xp yp s
  · simp_rw [sum_sub_distrib]
    congr 1
    · unfold hurwitzCrossSum hurwitzCrossDensityBox hurwitzModularPrimeError
      simp_rw [sum_sub_distrib,sub_add_cancel]
      apply sum_congr rfl;intro l _;rw [sum_comm]
    · simp_rw [←sum_mul]
      rw [←mul_sum,←mul_sum];rfl

private theorem cross_independent_scale {p R T Z b B X Y:ℝ} (sc:HurwitzCrossScale p R T Z b B X Y):
    b*B*(X+Y)/p≤2*R*Z/T:=by
  obtain ⟨t,r,pp,_,_,_,b7⟩:=sc.base
  have b0:=sc.b0;have y0:=sc.y0;have z0:=sc.z0;have B0:=y0.trans sc.yB
  have x0:=b0.trans sc.bx
  have a:T^9≤T^14:=by gcongr <;> first | exact sc.t1 | norm_num
  rw [le_div_iff₀ t,div_mul_eq_mul_div,div_le_iff₀ pp]
  calc
    _ ≤ b*B*(X+X)*T:=by gcongr;exact sc.yB.trans sc.order
    _ = 2*b*(X*B)*T:=by ring
    _ ≤ 2*(R*T^7)*(Z*T)*T:=by
      apply mul_le_mul_of_nonneg_right _ t.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left b7 (by norm_num)) sc.near (by positivity) (by positivity)
    _ = 2*R*Z*T^9:=by ring
    _ ≤ _:=by rw [←sc.p14];exact mul_le_mul_of_nonneg_left a (by positivity)

set_option maxHeartbeats 1000000 in
theorem hurwitz_cross_real_prefix {ε:ℝ} (ep:0<ε):
    ∃K:ℝ,0≤K ∧ ∀(p:ℕ) [Fact p.Prime] (s:Bool) (a b A B x X y Y U W V L:ℕ),
      a≤b → A≤B → b≤U → B≤W → X≤V → Y≤L → U<p → W<p → W≤2*(A+1) → V≤p^2 → L≤p^2 →
      x≤X → y≤Y → ∀{R Z:ℝ},
      HurwitzCrossScale p R ((p:ℝ)^(1/14:ℝ)) Z U W V L →
      |(∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzCrossPoint p s k l h j)-
        (hurwitzCrossRealBox p s a b A B x X y Y (p^3)-hurwitzCrossIndependentBox p a b A B x X y Y)|≤
        K*R^3*Z*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨C,c0,H⟩:=hurwitz_cross_prefix ep
  obtain ⟨E,e0,F⟩:=hurwitz_cross_mean_prefix
  obtain ⟨D,d0,G⟩:=hurwitz_cross_independent_count ep
  refine ⟨C+E+2*D,by positivity,?_⟩
  intro p _ s a b A B x X y Y U W V L ab AB bu bw xv yl up wp dy vp lp xx yy R Z sc
  have hp:=(Fact.out:p.Prime)
  have pr:0<(p:ℝ):=by exact_mod_cast hp.pos
  have po:1≤(p:ℝ):=by exact_mod_cast hp.one_le
  have r1:=sc.r1;have rp:=zero_lt_one.trans_le r1;have z0:=sc.z0
  have u:=H p s a b A B x X y Y U W V L bu bw xv yl up wp dy vp lp xx yy sc
  have v:=F p s a b A B x X y Y U W V L (p^3) ab AB bu bw xv yl up wp sc
  have w:=G p a b A B x X y Y hp.pos (bu.trans up.le) (bw.trans wp.le)
  let Q:=R^3*Z*(p:ℝ)^(-(1/14)+ε:ℝ)
  have v1:E*R^2*Z*(p:ℝ)^(-(1/7):ℝ)≤E*Q:=by
    dsimp only [Q];rw [←mul_assoc,←mul_assoc];gcongr <;> linarith
  have w1:D*(p:ℝ)^ε*((b:ℝ)*B*(X+Y:ℝ)/p)≤2*D*Q:=by
    have z:=(show (b:ℝ)*B*(X+Y:ℝ)/p≤(U:ℝ)*W*(V+L:ℝ)/p by gcongr).trans
      (cross_independent_scale sc)
    apply (mul_le_mul_of_nonneg_left z (show 0≤D*(p:ℝ)^ε by positivity)).trans
    calc
      _ = 2*D*(R*Z*(p:ℝ)^(-(1/14)+ε:ℝ)):=by rw [rpow_add pr,rpow_neg pr.le];ring
      _ ≤ _:=by dsimp only [Q];gcongr;exact le_self_pow₀ r1 (by decide)
  rw [hurwitz_cross_point_box hp (bu.trans_lt up) (bw.trans_lt wp) (xv.trans vp) (yl.trans lp)]
  have tri' (a b c d e f:ℝ):|a+b-c-(d-e)|≤|a|+(|b-d|+|f-e|)+|c-f|:=by
    rw [show a+b-c-(d-e)=a+((b-d)-(f-e))-(c-f) by ring]
    exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add le_rfl (abs_sub ..))) le_rfl)
  exact (tri' _ _ _ _ _ (hurwitzCrossTotientBox p a b A B x X y Y)).trans
    ((add_le_add (add_le_add u (v.trans v1)) (w.trans w1)).trans_eq (by dsimp only [Q];ring))

end YoungWu

namespace YoungWu

noncomputable def hurwitzCrossPhysicalValue (p:ℕ) (s w z:Bool) (k l h j:ℕ):ℂ:=
  hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
    ((hurwitzCrossPoint p s k l h j-hurwitzCrossMeanAtom p s (p^3) k l h j:ℝ):ℂ)

theorem hurwitz_cross_physical_weighted {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (s w z:Bool) (a b A B x X y Y:ℕ),
      a<b→b≤2*(a+1)→A<B→B≤2*(A+1)→x<X→X≤2*(x+1)→y<Y→Y≤2*(y+1)→
      b≤X→Y≤B→B≤X→b<p→B<p→X≤p^2→
      (X:ℝ)*B ≤ sqrt (X*b*((Y:ℝ)*B))*(p:ℝ)^(1/14:ℝ)→
      ‖∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzCrossPhysicalValue p s w z k l h j‖≤
        C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  let η:=min (ε/4) (1/4)
  have et:0<η:=by dsimp only [η];positivity
  have es:η<1/2:=lt_of_le_of_lt (min_le_right ..) (by norm_num)
  let α:=ε-2*η
  have ap:0<α:=by dsimp only [α];linarith only [ep,show η≤ε/4 from min_le_left ..]
  obtain ⟨E,e0,pref⟩:=hurwitz_cross_real_prefix ap
  obtain ⟨W,w0,weight⟩:=hurwitz_modular_weighted_axes et es
  refine ⟨W*E,by positivity,?_⟩
  intro p _ s w z a b A B x X y Y ab da AB dA xX dx yY dy bx yB BX bp Bp xp near
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  let F:=E*(p:ℝ)^(-(1/14)+α:ℝ)
  have f0:0≤F:=by dsimp only [F];positivity
  apply le_trans _ (show W*F*(p:ℝ)^(2*η)=W*E*(p:ℝ)^(-(1/14)+ε:ℝ) by
    dsimp only [F];rw [show -(1/14)+ε=(-(1/14)+α)+2*η by dsimp only [α];ring,rpow_add pr _ (2*η)];ring).le
  refine weight pp ab da xX dx AB dA yY dy (fun k l h j=>((hurwitzCrossPoint p s k l h j-hurwitzCrossMeanAtom p s (p^3) k l h j:ℝ):ℂ)) f0 ?_ w z
  let U:ℝ:=(X:ℝ)*b
  let V:ℝ:=(Y:ℝ)*B
  let R:=hurwitzModularRadius p U*hurwitzModularRadius p V
  have u0:0≤U:=by dsimp only [U];positivity
  have v0:0≤V:=by dsimp only [V];positivity
  obtain ⟨u1,ub⟩:=hurwitz_modular_radius (U:=U) pr
  obtain ⟨v1,vb⟩:=hurwitz_modular_radius (U:=V) pr
  have r1:1≤R:=one_le_mul_of_one_le_of_one_le u1 v1
  have ru:U≤R*p:=ub.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans u1) v1) pr.le)
  have rv:V≤R*p:=vb.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans v1) u1) pr.le)
  have sc:HurwitzCrossScale p R ((p:ℝ)^(1/14:ℝ)) (sqrt (U*V)) b B X Y:=by
    refine ⟨one_le_rpow (by exact_mod_cast pp) (by norm_num),?_,r1,sqrt_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,
      by exact_mod_cast bx,by exact_mod_cast yB,by exact_mod_cast BX,?_,rv,sq_sqrt (mul_nonneg u0 v0),near⟩
    · rw [←rpow_mul_natCast pr.le,show (1/14:ℝ)*(14:ℕ)=1 by norm_num,rpow_one]
    · rw [mul_comm];exact ru
  intro i hi m hm r hr t ht
  obtain ⟨ai,ib⟩:=mem_Ioc.mp hi
  obtain ⟨Am,mB⟩:=mem_Ioc.mp hm
  obtain ⟨xr,rX⟩:=mem_Ioc.mp hr
  obtain ⟨yt,tY⟩:=mem_Ioc.mp ht
  simp only [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sum_sub_distrib]
  rw [←hurwitz_cross_mean_cells p s (p^3) ai.le Am.le xr.le yt.le]
  apply (pref p s a i A m x r y t b B X Y ai.le Am.le ib mB rX tY bp Bp dA xp
    (yB.trans (BX.trans xp)) xr.le yt.le sc).trans
  calc
    _ = F*R^3*sqrt (U*V):=by dsimp only [F];ring
    _ ≤ F*R^4*sqrt (U*V):=by gcongr;norm_num

end YoungWu
end

-- CrossRefine
section
open Finset Real
open scoped Classical
namespace YoungWu

structure HurwitzCrossSpan where
  lo:ℝ
  hi:ℝ
  lo0:0≤lo
  ord:lo≤hi

namespace HurwitzCrossSpan

theorem sameEnds {I J : HurwitzCrossSpan} (lo : I.lo = J.lo) (hi : I.hi = J.hi) : I = J := by
  cases I
  cases J
  simp only at lo hi
  subst_vars
  rfl

variable (I J K:HurwitzCrossSpan)

def meet : HurwitzCrossSpan:=
  ⟨max I.lo J.lo,max (max I.lo J.lo) (min I.hi J.hi),le_max_of_le_left I.lo0,le_max_left ..⟩

theorem meet_comm:I.meet J=J.meet I:=by
  apply HurwitzCrossSpan.sameEnds <;> simp only [meet,max_comm I.lo J.lo,min_comm I.hi J.hi]

theorem meet_assoc:(I.meet J).meet K=I.meet (J.meet K):=by
  apply HurwitzCrossSpan.sameEnds <;> simp only [meet,max_assoc]
  grind

theorem meet_of_cover (low:J.lo≤I.lo) (high:I.hi≤J.hi):I.meet J=I:=by
  apply HurwitzCrossSpan.sameEnds <;> simp [meet,max_eq_left low,min_eq_left high,max_eq_right I.ord]

theorem meet_bounds (e:(I.meet J).lo<(I.meet J).hi):
    I.lo<(I.meet J).hi ∧ (I.meet J).hi≤I.hi ∧ J.lo<(I.meet J).hi ∧ (I.meet J).hi≤J.hi:=by
  simp only [meet] at e ⊢;grind

def segment (I:HurwitzCrossSpan) (x y:ℝ) (xy:x≤y):HurwitzCrossSpan:=
  let f:ℝ→ℝ:=fun t=>min I.hi (max I.lo t)
  ⟨f x,f y,le_min (I.lo0.trans I.ord) (le_max_of_le_left I.lo0),
    min_le_min le_rfl (max_le_max le_rfl xy)⟩

def radial (r:ℝ) (rp:0≤r) (a b:ℕ):HurwitzCrossSpan:=
  ⟨a*r,max (a*r) (b*r),by positivity,le_max_left ..⟩

def piece (r:ℝ) (rp:0≤r) (k:ℕ):HurwitzCrossSpan:=radial r rp (k-1) k

theorem radial_lo {r:ℝ} {rp:0≤r} {a b:ℕ}:(radial r rp a b).lo=a*r:=rfl
theorem radial_hi {r:ℝ} {rp:0≤r} {a b:ℕ} (ab:a≤b):(radial r rp a b).hi=b*r:=
  max_eq_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ab) rp)

theorem piece_lo {r:ℝ} {rp:0≤r} {k:ℕ}:(piece r rp k).lo=(k-1:ℕ)*r:=rfl
theorem piece_hi {r:ℝ} {rp:0≤r} {k:ℕ}:(piece r rp k).hi=k*r:=
  radial_hi (Nat.sub_le ..)

def Cuts (f:HurwitzCrossSpan→ℝ):Prop:=
  ∀I J K:HurwitzCrossSpan,I.lo=J.lo→I.hi=K.hi→J.hi=K.lo→f I=f J+f K

namespace Cuts
variable {f:HurwitzCrossSpan→ℝ} (ad:Cuts f)
include ad

theorem zero {I:HurwitzCrossSpan} (e:I.lo=I.hi):f I=0:=by
  have u:=ad I I I rfl rfl e.symm
  linarith only [u]

theorem clip (J I:HurwitzCrossSpan):
    f (J.meet I)=f (J.segment I.lo I.hi I.ord):=by
  by_cases h:I.lo≤J.hi
  · apply congrArg f
    have ja:=J.ord
    have ia:=I.ord
    apply HurwitzCrossSpan.sameEnds <;> simp only [meet,segment] <;> grind
  · rw [ad.zero (I:=J.meet I) (by simp only [meet];grind)]
    exact (ad.zero (I:=J.segment I.lo I.hi I.ord) (by have:=I.ord;simp only [segment];grind)).symm

theorem meet (W:HurwitzCrossSpan):Cuts (fun I=>f (W.meet I)):=by
  intro I J K a b c
  dsimp only
  rw [ad.clip,ad.clip,ad.clip]
  apply ad <;> simp only [segment,a,b,c]

theorem pieces {r:ℝ} (rp:0≤r) {a b:ℕ} (ab:a≤b):
    f (radial r rp a b)=∑k∈Ioc a b,f (piece r rp k):=by
  induction b,ab using Nat.le_induction with
  | base=>rw [ad.zero (by rw [radial_hi le_rfl,radial_lo]),Ioc_self,sum_empty]
  | succ n h ih=>
    rw [ad (radial r rp a (n+1)) (radial r rp a n) (piece r rp (n+1)) rfl
      (by rw [radial_hi (h.trans (Nat.le_succ _)),piece_hi]) (by rw [radial_hi h,piece_lo,Nat.add_sub_cancel]),
      ih,sum_Ioc_succ_top h]

end Cuts
end HurwitzCrossSpan

structure HurwitzCrossTile where
  k:HurwitzCrossSpan
  l:HurwitzCrossSpan
  h:HurwitzCrossSpan
  j:HurwitzCrossSpan

abbrev HurwitzCrossIndex:=ℕ×ℕ×ℕ×ℕ
def hurwitzCrossIndices (a b A B x X y Y:ℕ):Finset HurwitzCrossIndex:=
  (Ioc a b)×ˢ(Ioc A B)×ˢ(Ioc x X)×ˢ(Ioc y Y)

namespace HurwitzCrossTile
open HurwitzCrossSpan

def meet (I J:HurwitzCrossTile):HurwitzCrossTile:=
  ⟨I.k.meet J.k,I.l.meet J.l,I.h.meet J.h,I.j.meet J.j⟩

theorem meet_comm (I J:HurwitzCrossTile):I.meet J=J.meet I:=by
  simp only [meet,HurwitzCrossSpan.meet_comm I.k,HurwitzCrossSpan.meet_comm I.l,
    HurwitzCrossSpan.meet_comm I.h,HurwitzCrossSpan.meet_comm I.j]

theorem meet_assoc (I J K:HurwitzCrossTile):(I.meet J).meet K=I.meet (J.meet K):=by
  simp only [meet,HurwitzCrossSpan.meet_assoc]

def active (I:HurwitzCrossTile):Prop:=
  I.k.lo<I.k.hi ∧ I.l.lo<I.l.hi ∧ I.h.lo<I.h.hi ∧ I.j.lo<I.j.hi

def grid (r:ℝ) (rp:0≤r) (a b A B x X y Y:ℕ):HurwitzCrossTile:=
  ⟨radial r rp a b,radial r rp A B,radial r rp x X,radial r rp y Y⟩

def unitGrid (r:ℝ) (rp:0≤r) (i:HurwitzCrossIndex):HurwitzCrossTile:=
  ⟨piece r rp i.1,piece r rp i.2.1,piece r rp i.2.2.1,piece r rp i.2.2.2⟩

structure Cuts (F:HurwitzCrossTile→ℝ):Prop where
  k : ∀l h j,HurwitzCrossSpan.Cuts (fun k=>F ⟨k,l,h,j⟩)
  l : ∀k h j,HurwitzCrossSpan.Cuts (fun l=>F ⟨k,l,h,j⟩)
  h : ∀k l j,HurwitzCrossSpan.Cuts (fun h=>F ⟨k,l,h,j⟩)
  j : ∀k l h,HurwitzCrossSpan.Cuts (fun j=>F ⟨k,l,h,j⟩)

namespace Cuts
variable {F:HurwitzCrossTile→ℝ} (ad:Cuts F)
include ad

theorem meet (W:HurwitzCrossTile):Cuts (fun I=>F (W.meet I)):=
  ⟨fun l h j=>(ad.k (W.l.meet l) (W.h.meet h) (W.j.meet j)).meet W.k,
   fun k h j=>(ad.l (W.k.meet k) (W.h.meet h) (W.j.meet j)).meet W.l,
   fun k l j=>(ad.h (W.k.meet k) (W.l.meet l) (W.j.meet j)).meet W.h,
   fun k l h=>(ad.j (W.k.meet k) (W.l.meet l) (W.h.meet h)).meet W.j⟩

theorem zero {I:HurwitzCrossTile} (e:¬I.active):F I=0:=by
  rcases I with ⟨k,l,h,j⟩
  simp only [active] at e
  rcases lt_or_eq_of_le k.ord with kp|kp
  · rcases lt_or_eq_of_le l.ord with lp|lp
    · rcases lt_or_eq_of_le h.ord with hp|hp
      · exact (ad.j k l h).zero (I:=j) (j.ord.antisymm (le_of_not_gt (fun a=>e ⟨kp,lp,hp,a⟩)))
      · exact (ad.h k l j).zero hp
    · exact (ad.l k h j).zero lp
  · exact (ad.k l h j).zero kp

theorem pieces {r:ℝ} (rp:0≤r) {a b A B x X y Y:ℕ} (ab:a≤b) (AB:A≤B) (xx:x≤X) (yy:y≤Y):
    F (grid r rp a b A B x X y Y)=∑i∈hurwitzCrossIndices a b A B x X y Y,F (unitGrid r rp i):=by
  simp only [hurwitzCrossIndices,sum_product,grid,unitGrid]
  rw [(ad.k _ _ _).pieces rp ab]
  apply sum_congr rfl;intro k _
  rw [(ad.l _ _ _).pieces rp AB]
  apply sum_congr rfl;intro l _
  rw [(ad.h _ _ _).pieces rp xx]
  apply sum_congr rfl;intro h _
  exact (ad.j _ _ _).pieces rp yy

end Cuts
end HurwitzCrossTile

end YoungWu

namespace YoungWu
namespace HurwitzCrossTile

def eval (F:ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ) (I:HurwitzCrossTile):ℝ:=
  F I.k.lo I.k.hi I.l.lo I.l.hi I.h.lo I.h.hi I.j.lo I.j.hi

theorem cuts_eval {F:ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ} (hf:HurwitzCrossAdditive F):Cuts (eval F):=by
  constructor
  · intro l h j I J K a b c
    dsimp only [eval]
    rw [a,b,c]
    exact hf.cut_k J.lo0 (J.ord.trans_eq c) K.ord l.lo0 l.ord h.lo0 h.ord j.lo0 j.ord
  · intro k h j I J K a b c
    dsimp only [eval]
    rw [a,b,c]
    exact hf.cut_l k.lo0 k.ord J.lo0 (J.ord.trans_eq c) K.ord h.lo0 h.ord j.lo0 j.ord
  · intro k l j I J K a b c
    dsimp only [eval]
    rw [a,b,c]
    exact hf.cut_h k.lo0 k.ord l.lo0 l.ord J.lo0 (J.ord.trans_eq c) K.ord j.lo0 j.ord
  · intro k l h I J K a b c
    dsimp only [eval]
    rw [a,b,c]
    exact hf.cut_j k.lo0 k.ord l.lo0 l.ord h.lo0 h.ord J.lo0 (J.ord.trans_eq c) K.ord

def cube (I:HurwitzCrossSpan):HurwitzCrossTile:=⟨I,I,I,I⟩

theorem meet_cover {r:ℝ} {rp:0≤r} {n:ℕ} (I:HurwitzCrossSpan) (cap:I.hi≤n*r):
    (cube I).meet (grid r rp 0 n 0 n 0 n 0 n)=cube I:=by
  have c:I.meet (HurwitzCrossSpan.radial r rp 0 n)=I:=by
    apply HurwitzCrossSpan.meet_of_cover
    · rw [HurwitzCrossSpan.radial_lo,Nat.cast_zero,zero_mul];exact I.lo0
    · rw [HurwitzCrossSpan.radial_hi (Nat.zero_le _)];exact cap
  simp only [grid,cube,meet,c]

theorem common {F:HurwitzCrossTile→ℝ} (hf:Cuts F) {r:ℝ} (rp:0≤r) {n:ℕ} (J:HurwitzCrossSpan)
    (cap:J.hi≤n*r) (I:HurwitzCrossTile):
    F ((cube J).meet I)=∑j∈hurwitzCrossIndices 0 n 0 n 0 n 0 n,F (((cube J).meet I).meet (unitGrid r rp j)):=by
  have e:= (hf.meet ((cube J).meet I)).pieces rp (Nat.zero_le n) (Nat.zero_le n) (Nat.zero_le n) (Nat.zero_le n)
  rw [meet_comm (cube J) I,meet_assoc I,meet_cover J cap,meet_comm I (cube J)] at e
  exact e

theorem double {F:HurwitzCrossTile→ℝ} (hf:Cuts F)
    {r t:ℝ} (rp:0≤r) (tp:0≤t) {m n:ℕ} (J:HurwitzCrossSpan)
    (mr:J.hi ≤ m*r) (nt:J.hi≤n*t) (f g:HurwitzCrossIndex→ℂ):
    let U:=(hurwitzCrossIndices 0 m 0 m 0 m 0 m)
    let V:=(hurwitzCrossIndices 0 n 0 n 0 n 0 n)
    let A:=unitGrid r rp
    let B:=unitGrid t tp
    (∑i∈U,f i*F ((cube J).meet (A i)))-(∑j∈V,g j*F ((cube J).meet (B j)))=
      ∑i∈U,∑j∈V,(f i-g j)*F (((cube J).meet (A i)).meet (B j)):=by
  intro U V A B
  simp_rw [sub_mul,sum_sub_distrib]
  congr 1
  · apply sum_congr rfl;intro i _
    rw [common hf tp J nt,Complex.ofReal_sum,mul_sum]
  · rw [sum_comm (s:=U)]
    apply sum_congr rfl;intro j _
    rw [common hf rp J mr,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl;intro i _
    rw [meet_assoc,meet_assoc,meet_comm (B j) (A i)]

end HurwitzCrossTile

end YoungWu
end

-- CrossMesh
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private profile_turn from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part053AspectGainBox
open HurwitzCrossTile HurwitzCrossSpan

noncomputable def hurwitzCrossCore (T:ℝ) (t1:1≤T):HurwitzCrossSpan:=
  ⟨(T^3)⁻¹,T^3,by have:=zero_lt_one.trans_le t1;positivity,by
    have w:1≤T^3:=one_le_pow₀ t1
    exact (inv_le_one_of_one_le₀ w).trans w⟩

private def close (T x y:ℝ):Prop:=
  0<x ∧ 0<y ∧ x≤(1+1/T^4)*y ∧ y≤(1+1/T^4)*x

private theorem close_piece {T r t:ℝ} (t1:1≤T) (rp:0≤r) (tp:0≤t) (rc:r*T^7≤1) (tc:t*T^7≤1)
    (i j:ℕ)
    (h:(((hurwitzCrossCore T t1).meet (piece r rp i)).meet (piece t tp j)).lo<
      (((hurwitzCrossCore T t1).meet (piece r rp i)).meet (piece t tp j)).hi):
    close T (i*r) (j*t):=by
  let I:=((hurwitzCrossCore T t1).meet (piece r rp i)).meet (piece t tp j)
  let u:=I.hi
  have T0:0<T:=zero_lt_one.trans_le t1
  have hc:(T^3)⁻¹≤u ∧ (i-1:ℕ)*r≤u ∧ (j-1:ℕ)*t≤u ∧ u≤(i:ℝ)*r ∧ u≤(j:ℝ)*t:=by
    change I.lo<I.hi at h
    dsimp only [u,I,HurwitzCrossSpan.meet,hurwitzCrossCore] at h ⊢
    simp only [piece_hi,piece_lo] at h ⊢
    grind
  obtain ⟨low,u1,u2,x,y⟩:=hc
  have u0:0<u:=(by positivity:0<(T^3)⁻¹).trans_le low
  have side (a b:ℝ) (i:ℕ) (a0:0≤a) (ac:a*T^7≤1)
      (up:(i-1:ℕ)*a≤u) (ub:u≤b): (i:ℝ)*a≤(1+1/T^4)*b:=by
    have le:(i:ℝ)≤(i-1:ℕ)+1:=by exact_mod_cast (show i ≤ i-1+1 by omega)
    have small:a≤1/T^4*b:=by
      have v:a≤1/T^7:=(le_div_iff₀ (by positivity:T^7>0)).mpr ac
      exact v.trans ((show 1/T^7=1/T^4*(T^3)⁻¹ by field_simp).le.trans
        (mul_le_mul_of_nonneg_left (low.trans ub) (by positivity)))
    apply (mul_le_mul_of_nonneg_right le a0).trans
    linarith only [up,ub,small]
  exact ⟨u0.trans_le x,u0.trans_le y,side r _ i rp rc u1 y,side t _ j tp tc u2 x⟩

private theorem close_pair {T x y u v:ℝ} (t1:1≤T) (a:close T x y) (b:close T u v):
    0<x*u ∧ 0<y*v ∧ x*u≤(1+3/T^4)*(y*v) ∧ y*v≤(1+3/T^4)*(x*u):=by
  obtain ⟨x0,y0,f,g⟩:=a;obtain ⟨u0,v0,k,l⟩:=b
  have tp:=zero_lt_one.trans_le t1
  have e:(1+1/T^4)*(1+1/T^4)≤1+3/T^4:=by
    have q:1/T^4≤1:=one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ t1) |>.trans_eq (by norm_num)
    rw [show 3/T^4=3*(1/T^4) by ring]
    linarith only [mul_le_mul_of_nonneg_left q (by positivity:0≤1/T^4)]
  refine ⟨mul_pos x0 u0,mul_pos y0 v0,?_,?_⟩
  · apply (mul_le_mul f k u0.le (by positivity)).trans
    rw [mul_mul_mul_comm];exact mul_le_mul_of_nonneg_right e (by positivity)
  · apply (mul_le_mul g l v0.le (by positivity)).trans
    rw [mul_mul_mul_comm];exact mul_le_mul_of_nonneg_right e (by positivity)

private theorem mesh_modulus:
    ∃C:ℝ,0≤C ∧ ∀{T x y:ℝ},1≤T → 0<x → 0<y → x≤(1+3/T^4)*y → y≤(1+3/T^4)*x → ∀w:Bool,
    ‖hurwitzNormalizedSignedProfile w x‖*x≤C ∧
    ‖hurwitzNormalizedSignedProfile w y‖*x≤C ∧
    ‖hurwitzNormalizedSignedProfile w x-hurwitzNormalizedSignedProfile w y‖*x≤C/T:=by
  obtain ⟨B,b0,turn⟩:=profile_turn
  obtain ⟨D,d0,size⟩:=hurwitz_height_profile_power (by norm_num:3/4≤(1:ℝ))
  refine ⟨8*B+4*D,by positivity,?_⟩
  intro T x y t1 xp yp xy yx w
  have tp:=zero_lt_one.trans_le t1
  have bd:1+3/T^4≤4:=by
    have h:=one_le_pow₀ (n:=4) t1
    have z:3/T^4≤3:=(div_le_iff₀ (by positivity:T^4>0)).mpr (by linarith)
    linarith
  have f (a:ℝ) (ap:0<a) (ha:x≤4*a):‖hurwitzNormalizedSignedProfile w a‖*x≤8*B+4*D:=by
    have t:=size w ap
    rw [rpow_neg_one] at t
    apply (mul_le_mul t ha xp.le (by positivity)).trans
    rw [show D*a⁻¹*(4*a)=4*D by field_simp];linarith
  refine ⟨f x xp (by linarith),f y yp (xy.trans (mul_le_mul_of_nonneg_right bd yp.le)),?_⟩
  have step (a b:ℝ) (ap:0<a) (ab:a≤b) (ba:b≤(1+3/T^4)*a) (ha:x≤4*a):
      ‖hurwitzNormalizedSignedProfile w b-hurwitzNormalizedSignedProfile w a‖*x≤(8*B+4*D)/T:=by
    let d:=b/a
    have da:a*d=b:=mul_div_cancel₀ _ ap.ne'
    have d1:1≤d:=(one_le_div ap).mpr ab
    have sd:(d-1)^(1/3:ℝ)≤2/T:=by
      have g:d-1≤(2/T)^3:=by
        have h:d≤1+3/T^4:=(div_le_iff₀ ap).mpr ba
        apply (sub_le_iff_le_add.mpr (h.trans_eq (add_comm _ _))).trans
        field_simp
        linarith
      exact (rpow_le_rpow (sub_nonneg.mpr d1) g (by norm_num:0≤(1/3:ℝ))).trans_eq
        (by rw [←rpow_natCast_mul (by positivity:0≤2/T),show (3:ℕ)*(1/3:ℝ)=1 by norm_num,rpow_one])
    have z:=turn w ap d1
    rw [da] at z
    have r:=(mul_le_mul (mul_le_mul_of_nonneg_left sd b0) (hurwitz_aspect_envelope_inv ap)
      (hurwitz_compact_area_envelope_nonneg _) (by positivity))
    apply (mul_le_mul (z.trans r) ha xp.le (by positivity)).trans
    rw [show B*(2/T)*a⁻¹*(4*a)=8*B/T by field_simp;ring]
    exact div_le_div_of_nonneg_right (by linarith) tp.le
  rcases le_total x y with h|h
  · rw [norm_sub_rev];exact step x y xp h yx (by linarith)
  · exact step y x yp h xy (xy.trans (mul_le_mul_of_nonneg_right bd yp.le))

end YoungWu

namespace YoungWu
open HurwitzCrossTile HurwitzCrossSpan
noncomputable def hurwitzCrossVolume (I:HurwitzCrossTile):ℝ:=I.h.hi*I.k.hi*(I.j.hi*I.l.hi)
noncomputable def hurwitzCrossSample (w z:Bool) (I:HurwitzCrossTile):ℂ:=
  hurwitzNormalizedSignedProfile w (I.h.hi*I.k.hi)*conj (hurwitzNormalizedSignedProfile z (I.j.hi*I.l.hi))

private theorem two_products {a b c d:ℂ} {x y C T:ℝ} (xp:0<x) (yp:0<y) (tp:0<T) (cp:0≤C)
    (ax:‖a-c‖*x≤C/T) (cx:‖c‖*x≤C) (by':‖b‖*y≤C) (dy:‖b-d‖*y≤C/T):
    ‖a*conj b-c*conj d‖≤2*C^2/T/(x*y):=by
  apply (le_div_iff₀ (mul_pos xp yp)).mpr
  have e:a*conj b-c*conj d=(a-c)*conj b+c*conj (b-d):=by rw [map_sub];ring
  rw [e]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (mul_pos xp yp).le).trans
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
  calc
    _=‖a-c‖*x*(‖b‖*y)+‖c‖*x*(‖b-d‖*y):=by ring
    _≤C/T*C+C*(C/T):=add_le_add (mul_le_mul ax by' (by positivity) (by positivity))
      (mul_le_mul cx dy (by positivity) cp)
    _=2*C^2/T:=by ring

theorem hurwitz_cross_sample_modulus:
    ∃C:ℝ,0≤C ∧ ∀{T r t:ℝ} (t1:1≤T) (rp:0≤r) (tp:0≤t), r*T^7≤1 → t*T^7≤1 →
      ∀ (i j:HurwitzCrossIndex) (w z:Bool),
      (((cube (hurwitzCrossCore T t1)).meet (unitGrid r rp i)).meet (unitGrid t tp j)).active →
      ‖hurwitzCrossSample w z (unitGrid r rp i)-hurwitzCrossSample w z (unitGrid t tp j)‖≤
        C/T/hurwitzCrossVolume (unitGrid r rp i):=by
  obtain ⟨C,cp,bd⟩:=mesh_modulus
  refine ⟨2*C^2,by positivity,?_⟩
  intro T r t t1 rp tp rc tc i j w z h
  obtain ⟨hk,hl,hh,hj⟩:=h
  have k:=close_piece t1 rp tp rc tc i.1 j.1 hk
  have l:=close_piece t1 rp tp rc tc i.2.1 j.2.1 hl
  have a:=close_piece t1 rp tp rc tc i.2.2.1 j.2.2.1 hh
  have b:=close_piece t1 rp tp rc tc i.2.2.2 j.2.2.2 hj
  obtain ⟨x0,y0,xy,yx⟩:=close_pair t1 a k
  obtain ⟨u0,v0,uv,vu⟩:=close_pair t1 b l
  obtain ⟨_,c,d⟩:=bd t1 x0 y0 xy yx w
  obtain ⟨e,_,f⟩:=bd t1 u0 v0 uv vu z
  simp only [hurwitzCrossSample,hurwitzCrossVolume,unitGrid,piece_hi]
  exact two_products x0 u0 (zero_lt_one.trans_le t1) cp d c e f

end YoungWu
end

-- CrossMeshBudget
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open HurwitzCrossTile HurwitzCrossSpan
namespace HurwitzCrossTile

theorem volume_le {I J:HurwitzCrossTile} (k:I.k.hi≤J.k.hi) (l:I.l.hi≤J.l.hi)
    (h:I.h.hi≤J.h.hi) (j:I.j.hi≤J.j.hi):hurwitzCrossVolume I≤hurwitzCrossVolume J:=by
  have k0:=I.k.lo0.trans I.k.ord;have l0:=I.l.lo0.trans I.l.ord
  have h0:=I.h.lo0.trans I.h.ord;have j0:=I.j.lo0.trans I.j.ord
  have K:=k0.trans k;have L:=l0.trans l;have H:=h0.trans h;have J':=j0.trans j
  unfold hurwitzCrossVolume
  gcongr

theorem volume_meet {I J:HurwitzCrossTile} (e:(I.meet J).active):
    hurwitzCrossVolume (I.meet J)≤hurwitzCrossVolume J:=
  volume_le (I.k.meet_bounds J.k e.1).2.2.2 (I.l.meet_bounds J.l e.2.1).2.2.2
    (I.h.meet_bounds J.h e.2.2.1).2.2.2 (I.j.meet_bounds J.j e.2.2.2).2.2.2

theorem grid_pos {r:ℝ} (rp:0<r) {a b A B x X y Y:ℕ}
    (ab:a<b) (AB:A<B) (xx:x<X) (yy:y<Y):
    0<hurwitzCrossVolume (grid r rp.le a b A B x X y Y):=by
  have b0:=Nat.zero_lt_of_lt ab;have B0:=Nat.zero_lt_of_lt AB
  have X0:=Nat.zero_lt_of_lt xx;have Y0:=Nat.zero_lt_of_lt yy
  simp only [hurwitzCrossVolume,grid,radial_hi ab.le,radial_hi AB.le,radial_hi xx.le,radial_hi yy.le]
  positivity

theorem unit_volume {r:ℝ} (rp:0<r) {a b A B x X y Y:ℕ}
    (ab:a<b) (da:b≤2*(a+1)) (AB:A<B) (dA:B≤2*(A+1))
    (xx:x<X) (dx:X≤2*(x+1)) (yy:y<Y) (dy:Y≤2*(y+1))
    {i:HurwitzCrossIndex} (hi:i∈hurwitzCrossIndices a b A B x X y Y):
    hurwitzCrossVolume (grid r rp.le a b A B x X y Y)≤16*hurwitzCrossVolume (unitGrid r rp.le i):=by
  simp only [hurwitzCrossIndices,mem_product,mem_Ioc] at hi
  obtain ⟨⟨ia,_⟩,⟨iA,_⟩,⟨ix,_⟩,⟨iy,_⟩⟩:=hi
  have h {a b k:ℕ} (da:b≤2*(a+1)) (ia:a<k):(b:ℝ)*r≤2*((k:ℝ)*r):=by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show b≤2*k by omega)) rp.le
  simp only [hurwitzCrossVolume,grid,unitGrid,radial_hi ab.le,radial_hi AB.le,radial_hi xx.le,radial_hi yy.le,piece_hi]
  apply (mul_le_mul (mul_le_mul (h dx ix) (h da ia) (by positivity) (by positivity))
    (mul_le_mul (h dy iy) (h dA iA) (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq
  ring

theorem split {p m:ℕ} (mp:m≤p^2) (f:HurwitzCrossIndex→ℂ) {D:ℝ} (d0:0≤D)
    (bd:∀a b A B x X y Y:ℕ,a<b→b ≤ m→b≤2*(a+1)→A<B→B ≤ m→B≤2*(A+1)→
      x<X→X ≤ m→X≤2*(x+1)→y<Y→Y ≤ m→Y≤2*(y+1)→
      ‖∑i∈hurwitzCrossIndices a b A B x X y Y,f i‖≤D):
    ‖∑i∈hurwitzCrossIndices 0 m 0 m 0 m 0 m,f i‖≤(hurwitzModularDepth p:ℝ)^4*D:=by
  simp only [hurwitzCrossIndices,sum_product] at bd ⊢
  exact hurwitz_modular_split_four mp mp (fun k l h j=>f (k,l,h,j)) d0 bd

structure Controlled (G:HurwitzCrossTile→ℝ):Prop extends HurwitzCrossTile.Cuts G where
  pos : ∀I,0≤G I
  bound : ∀I,G I≤3*hurwitzCrossVolume I

theorem Controlled.budget {G:HurwitzCrossTile→ℝ} (hg:Controlled G)
    {r:ℝ} (rp:0<r) {p m:ℕ} (mp:m≤p^2) (W:HurwitzCrossTile):
    ∑i∈hurwitzCrossIndices 0 m 0 m 0 m 0 m,
      G (W.meet (unitGrid r rp.le i))/hurwitzCrossVolume (unitGrid r rp.le i)≤
      (hurwitzModularDepth p:ℝ)^4*48:=by
  let U:=unitGrid r rp.le
  let f (i:HurwitzCrossIndex):=G (W.meet (U i))/hurwitzCrossVolume (U i)
  have f0 (i:HurwitzCrossIndex):0≤f i:=by
    unfold f
    apply div_nonneg (hg.pos _)
    simp only [U,unitGrid,hurwitzCrossVolume,piece_hi]
    positivity
  apply le_trans (le_abs_self _)
  change |∑i∈hurwitzCrossIndices 0 m 0 m 0 m 0 m,f i|≤_
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sum]
  refine split mp (fun i=>(f i:ℂ)) (by norm_num) ?_
  intro a b A B x X y Y ab _ da AB _ dA xx _ dx yy _ dy
  rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun i _=>f0 i))]
  let I:=grid r rp.le a b A B x X y Y
  have v:0<hurwitzCrossVolume I:=grid_pos rp ab AB xx yy
  calc
    _≤∑i∈hurwitzCrossIndices a b A B x X y Y,16*G (W.meet (U i))/hurwitzCrossVolume I:=by
      apply sum_le_sum;intro i hi
      have u:hurwitzCrossVolume I≤16*hurwitzCrossVolume (U i):=unit_volume rp ab da AB dA xx dx yy dy hi
      have vp:0<hurwitzCrossVolume (U i):=by linarith only [u,v]
      apply (div_le_div_iff₀ vp v).mpr
      rw [mul_assoc 16,mul_left_comm 16]
      exact mul_le_mul_of_nonneg_left u (hg.pos _)
    _=16*G (W.meet I)/hurwitzCrossVolume I:=by
      rw [←sum_div,←mul_sum]
      have h:=(hg.toCuts.meet W).pieces rp.le ab.le AB.le xx.le yy.le
      rw [←h]
    _≤48:=by
      apply (div_le_iff₀ v).mpr
      by_cases e:(W.meet I).active
      · linarith only [hg.bound (W.meet I),volume_meet e]
      rw [hg.toCuts.zero e];linarith only [v]

end HurwitzCrossTile

end YoungWu
end

-- CrossMeshCompare
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open HurwitzCrossTile

noncomputable def hurwitzCrossClippedIntegral (F:HurwitzCrossTile→ℝ) (w z:Bool)
    (W:HurwitzCrossTile) {r:ℝ} (rp:0≤r) (m:ℕ):ℂ:=
  ∑i∈hurwitzCrossIndices 0 m 0 m 0 m 0 m,
    hurwitzCrossSample w z (unitGrid r rp i)*F (W.meet (unitGrid r rp i))

private theorem compare:
    ∃C:ℝ,0≤C ∧ ∀{T r t:ℝ} (t1:1≤T) (rp:0<r) (tp:0<t),r*T^7≤1 → t*T^7≤1 →
      ∀{p m n:ℕ},m≤p^2 → T^3 ≤ m*r → T^3 ≤ n*t →
      ∀(F:HurwitzCrossTile→ℝ) (w z:Bool),Controlled F →
      let W:=cube (hurwitzCrossCore T t1)
      ‖hurwitzCrossClippedIntegral F w z W rp.le m-hurwitzCrossClippedIntegral F w z W tp.le n‖≤
        C*(hurwitzModularDepth p:ℝ)^4/T:=by
  obtain ⟨C,c0,modulus⟩:=hurwitz_cross_sample_modulus
  refine ⟨48*C,by positivity,?_⟩
  intro T r t t1 rp tp rc tc p m n mp mr nt F w z hf W
  have T0:=zero_lt_one.trans_le t1
  let U:=hurwitzCrossIndices 0 m 0 m 0 m 0 m
  let V:=hurwitzCrossIndices 0 n 0 n 0 n 0 n
  let A:=unitGrid r rp.le
  let B:=unitGrid t tp.le
  let f (i:HurwitzCrossIndex):=hurwitzCrossSample w z (A i)
  let g (j:HurwitzCrossIndex):=hurwitzCrossSample w z (B j)
  have e:hurwitzCrossClippedIntegral F w z W rp.le m-hurwitzCrossClippedIntegral F w z W tp.le n=
      ∑i∈U,∑j∈V,(f i-g j)*F ((W.meet (A i)).meet (B j)):=
    HurwitzCrossTile.double (m:=m) (n:=n) hf.toCuts rp.le tp.le (hurwitzCrossCore T t1) mr nt f g
  rw [e]
  apply (norm_sum_le ..).trans
  calc
    _≤∑i∈U,C/T*(F (W.meet (A i))/hurwitzCrossVolume (A i)):=by
      apply sum_le_sum;intro i _
      apply (norm_sum_le ..).trans
      calc
        _≤∑j∈V,C/T/hurwitzCrossVolume (A i)*F ((W.meet (A i)).meet (B j)):=by
          apply sum_le_sum;intro j _
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf.pos _)]
          by_cases h:((W.meet (A i)).meet (B j)).active
          · exact mul_le_mul_of_nonneg_right (modulus t1 rp.le tp.le rc tc i j w z h) (hf.pos _)
          rw [hf.toCuts.zero h,mul_zero,mul_zero]
        _=C/T*(F (W.meet (A i))/hurwitzCrossVolume (A i)):=by
          rw [←mul_sum]
          have h:F (W.meet (A i))=∑j∈V,F ((W.meet (A i)).meet (B j)):=
            common (n:=n) hf.toCuts tp.le (hurwitzCrossCore T t1) nt _
          rw [←h];ring
    _≤_:=by
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (hf.budget rp mp W) (by positivity:0≤C/T)).trans_eq (by ring)

theorem hurwitz_cross_haar_controlled (s:Bool) (D:ℕ):
    Controlled (eval (hurwitzCrossHaarBox 1 s D)):=by
  refine ⟨cuts_eval (hurwitz_cross_haar_additive 1 s D),?_,?_⟩
  · intro I
    exact hurwitz_cross_haar_nonneg zero_lt_one s D I.k.lo0 I.k.ord I.l.lo0 I.l.ord
      I.h.lo0 I.h.ord I.j.lo0 I.j.ord
  intro I
  apply ((le_abs_self _).trans (hurwitz_cross_haar_bound zero_lt_one s D I.k.lo0 I.k.ord
    I.l.lo0 I.l.ord I.h.lo0 I.h.ord I.j.lo0 I.j.ord)).trans
  have k:=I.k.lo0.trans I.k.ord;have l:=I.l.lo0.trans I.l.ord
  have h:=I.h.lo0.trans I.h.ord;have j:=I.j.lo0.trans I.j.ord
  rw [div_one,show 2*I.k.hi*I.l.hi*I.h.hi*I.j.hi=2*hurwitzCrossVolume I by unfold hurwitzCrossVolume;ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold hurwitzCrossVolume;positivity)

theorem hurwitz_cross_flat_controlled:Controlled (eval (hurwitzCrossFlatBox 1)):=by
  refine ⟨cuts_eval (hurwitz_cross_flat_additive 1),?_,?_⟩
  · intro I
    exact hurwitz_cross_flat_nonneg zero_lt_one I.k.lo0 I.k.ord I.l.lo0 I.l.ord
      I.h.lo0 I.h.ord I.j.lo0 I.j.ord
  intro I
  apply ((le_abs_self _).trans (hurwitz_cross_flat_bound zero_lt_one I.k.lo0 I.k.ord
    I.l.lo0 I.l.ord I.h.lo0 I.h.ord I.j.lo0 I.j.ord)).trans
  have k:=I.k.lo0.trans I.k.ord;have l:=I.l.lo0.trans I.l.ord
  have h:=I.h.lo0.trans I.h.ord;have j:=I.j.lo0.trans I.j.ord
  rw [div_one,show I.k.hi*I.l.hi*I.h.hi*I.j.hi=hurwitzCrossVolume I by unfold hurwitzCrossVolume;ring]
  exact le_mul_of_one_le_left (by unfold hurwitzCrossVolume;positivity) (by norm_num)

end YoungWu

namespace YoungWu
open HurwitzCrossTile

private theorem compare_diff (s w z:Bool) (D m:ℕ) (W:HurwitzCrossTile) {r:ℝ} (rp:0≤r):
    hurwitzCrossClippedIntegral (eval (hurwitzCrossGapBox 1 s D)) w z W rp m=
    hurwitzCrossClippedIntegral (eval (hurwitzCrossHaarBox 1 s D)) w z W rp m-
    hurwitzCrossClippedIntegral (eval (hurwitzCrossFlatBox 1)) w z W rp m:=by
  simp only [hurwitzCrossClippedIntegral,eval,hurwitzCrossGapBox,Complex.ofReal_sub,mul_sub,sum_sub_distrib]

theorem hurwitz_cross_mesh_compare:
    ∃C:ℝ,0≤C ∧ ∀{T r t:ℝ} (t1:1≤T) (rp:0<r) (tp:0<t),r*T^7≤1 → t*T^7≤1 →
      ∀{p m n:ℕ},m≤p^2 → T^3 ≤ m*r → T^3 ≤ n*t → ∀(s w z:Bool) (D:ℕ),
      let W:=cube (hurwitzCrossCore T t1)
      let F:=eval (hurwitzCrossGapBox 1 s D)
      ‖hurwitzCrossClippedIntegral F w z W rp.le m-hurwitzCrossClippedIntegral F w z W tp.le n‖≤
        C*(hurwitzModularDepth p:ℝ)^4/T:=by
  obtain ⟨C,c0,h⟩:=compare
  refine ⟨2*C,by positivity,?_⟩
  intro T r t t1 rp tp rc tc p m n mp mr nt s w z D W F
  have a:=h t1 rp tp rc tc mp mr nt _ w z (hurwitz_cross_haar_controlled s D)
  have b:=h t1 rp tp rc tc mp mr nt _ w z hurwitz_cross_flat_controlled
  dsimp only [F]
  rw [compare_diff,compare_diff,sub_sub_sub_comm]
  exact ((norm_sub_le ..).trans (add_le_add a b)).trans_eq (by ring)

end YoungWu
end

-- CrossMeshScale
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
namespace HurwitzCrossSpan

def stretch (I:HurwitzCrossSpan) {d:ℝ} (dp:0<d):HurwitzCrossSpan:=
  ⟨d*I.lo,d*I.hi,mul_nonneg dp.le I.lo0,mul_le_mul_of_nonneg_left I.ord dp.le⟩

theorem stretch_meet (I J:HurwitzCrossSpan) {d:ℝ} (dp:0<d):
    (I.meet J).stretch dp=(I.stretch dp).meet (J.stretch dp):=by
  apply HurwitzCrossSpan.sameEnds <;> simp only [stretch,meet,mul_max_of_nonneg _ _ dp.le,mul_min_of_nonneg _ _ dp.le]

theorem stretch_piece {d:ℝ} (dp:0<d) (i:ℕ):
    (piece d⁻¹ (inv_pos.mpr dp).le i).stretch dp=piece 1 zero_le_one i:=by
  apply HurwitzCrossSpan.sameEnds <;> simp only [stretch,piece_lo,piece_hi,mul_one] <;> field_simp

end HurwitzCrossSpan
namespace HurwitzCrossTile

def stretch (I:HurwitzCrossTile) {d:ℝ} (dp:0<d):HurwitzCrossTile:=
  ⟨I.k.stretch dp,I.l.stretch dp,I.h.stretch dp,I.j.stretch dp⟩

theorem stretch_unit {d:ℝ} (dp:0<d) (I:HurwitzCrossTile) (i:HurwitzCrossIndex):
    (I.meet (unitGrid d⁻¹ (inv_pos.mpr dp).le i)).stretch dp=
      (I.stretch dp).meet (unitGrid 1 zero_le_one i):=by
  simp only [stretch,meet,unitGrid,HurwitzCrossSpan.stretch_meet,HurwitzCrossSpan.stretch_piece]

theorem stretch_gap {d:ℝ} (dp:0<d) (s:Bool) (D:ℕ) (I:HurwitzCrossTile):
    eval (hurwitzCrossGapBox (d^2) s D) (I.stretch dp)=d^2*eval (hurwitzCrossGapBox 1 s D) I:=by
  have h:=hurwitz_cross_gap_dilate 1 s D dp I.k.lo I.k.hi I.l.lo I.l.hi I.h.lo I.h.hi I.j.lo I.j.hi
  rw [mul_one] at h
  exact h

end HurwitzCrossTile
open HurwitzCrossTile HurwitzCrossSpan

noncomputable def hurwitzCrossMellinProduct (p:ℕ) (w z:Bool) (i:HurwitzCrossIndex):ℂ:=
  hurwitzMellinAreaWeight p w (i.2.2.1*i.1)*conj (hurwitzMellinAreaWeight p z (i.2.2.2*i.2.1))

theorem hurwitz_cross_sample_exact {p:ℕ} (pp:0<p) {d:ℝ} (dp:0<d) (ds:d^2=p)
    (w z:Bool) (i:HurwitzCrossIndex):
    hurwitzCrossSample w z (unitGrid d⁻¹ (inv_pos.mpr dp).le i)=hurwitzCrossMellinProduct p w z i*(↑(d^2:ℝ):ℂ):=by
  have t (h k:ℕ) (s:Bool):hurwitzNormalizedSignedProfile s ((h:ℝ)*d⁻¹*(k*d⁻¹))=
      (d:ℂ)*hurwitzMellinAreaWeight p s (h*k):=by
    rw [show (h:ℝ)*d⁻¹*(k*d⁻¹)=h*k/(p:ℝ) by rw [←ds];ring,←hurwitz_signed_profile_exact p pp]
    rw [show sqrt p=d by rw [←ds,sqrt_sq dp.le]]
    rfl
  simp only [hurwitzCrossSample,unitGrid,piece_hi,t,map_mul,Complex.conj_ofReal,hurwitzCrossMellinProduct,
    Complex.ofReal_pow];ring

noncomputable def hurwitzCrossMeshSum (p:ℕ) (s w z:Bool) (m D:ℕ):ℂ:=
  ∑k∈Ioc 0 m,∑l∈Ioc 0 m,∑h∈Ioc 0 m,∑j∈Ioc 0 m,
    hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
      hurwitzCrossMeanAtom p s D k l h j

noncomputable def hurwitzCrossMeshOutside (p:ℕ) (s:Bool) (D:ℕ) (W:HurwitzCrossTile) (i:HurwitzCrossIndex):ℝ:=
  let F:=eval (hurwitzCrossGapBox p s D)
  let I:=unitGrid 1 zero_le_one i
  F I-F (W.meet I)

theorem hurwitz_cross_mesh_outside {p:ℕ} (pp:0<p) {d:ℝ} (dp:0<d) (ds:d^2=p)
    (s w z:Bool) (m D:ℕ) (W:HurwitzCrossTile):
    hurwitzCrossMeshSum p s w z m D-
      hurwitzCrossClippedIntegral (eval (hurwitzCrossGapBox 1 s D)) w z W (inv_pos.mpr dp).le m=
    ∑i∈hurwitzCrossIndices 0 m 0 m 0 m 0 m,hurwitzCrossMellinProduct p w z i*
      hurwitzCrossMeshOutside p s D (W.stretch dp) i:=by
  have id:hurwitzCrossMeshSum p s w z m D=
      ∑i∈hurwitzCrossIndices 0 m 0 m 0 m 0 m,hurwitzCrossMellinProduct p w z i*
        eval (hurwitzCrossGapBox p s D) (unitGrid 1 zero_le_one i):=by
    simp only [hurwitzCrossIndices,sum_product,hurwitzCrossMellinProduct,eval,unitGrid,
      piece_hi,piece_lo,mul_one]
    rfl
  rw [id,hurwitzCrossClippedIntegral,←sum_sub_distrib]
  apply sum_congr rfl;intro i _
  dsimp only [hurwitzCrossMeshOutside]
  rw [Complex.ofReal_sub,mul_sub,hurwitz_cross_sample_exact pp dp ds, mul_assoc]
  have e:=stretch_gap dp s D (W.meet (unitGrid d⁻¹ (inv_pos.mpr dp).le i))
  rw [stretch_unit,ds] at e
  rw [e,ds,Complex.ofReal_mul]

end YoungWu
end

-- CrossMeshEdge
section
open Real Finset
open scoped Classical
namespace YoungWu
open HurwitzCrossTile HurwitzCrossSpan

def HurwitzCrossIn (d T:ℝ) (a b:ℕ):Prop:=d*(T^3)⁻¹≤a ∧ (b:ℝ)≤d*T^3

private theorem edge_pair {d T R:ℝ} (dp:0<d) (t1:1≤T) (dt:T^3≤d) (r1:1≤R)
    {a b x X:ℕ} (da:b≤2*(a+1)) (dx:X≤2*(x+1)) (ax:a<X)
    (area:(X:ℝ)*b≤R*d^2):
    (b:ℝ)≤2*R*d ∧ ((¬(HurwitzCrossIn d T a b ∧ HurwitzCrossIn d T x X)) →
      (b:ℝ)*T^2≤8*R*d):=by
  have tp:=zero_lt_one.trans_le t1
  have rp:=zero_lt_one.trans_le r1
  have bx:(b:ℝ)≤2*X:=by exact_mod_cast (show b≤2*X by omega)
  have v:(b:ℝ)^2≤(2*R*d)^2:=by
    calc
      _≤2*((X:ℝ)*b):=by rw [sq,←mul_assoc];gcongr
      _≤2*(R*d^2):=by gcongr
      _≤(2*R*d)^2:=by
        rw [mul_pow,mul_pow,←mul_assoc]
        gcongr <;> nlinarith
  refine ⟨le_of_sq_le_sq v (by positivity),?_⟩
  have t23:T^2≤T^3:=pow_le_pow_right₀ t1 (by decide)
  have low {u v:ℕ} (dv:v≤2*(u+1)) (lt:(u:ℝ)<d*(T^3)⁻¹):
      (v:ℝ)*T^3≤4*d:=by
    have e:(u:ℝ)*T^3≤d:=(lt_div_iff₀ (by positivity:T^3>0)).mp (by rw [div_eq_mul_inv];exact lt) |>.le
    have g:(v:ℝ)≤2*((u:ℝ)+1):=by exact_mod_cast dv
    linarith only [mul_le_mul_of_nonneg_right g (by positivity:0≤T^3),dt,e]
  have high (h:d*T^3≤2*X):(b:ℝ)*T^3≤2*R*d:=by
    apply le_of_mul_le_mul_left _ dp
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg b),area]
  have g:2*R*d≤8*R*d:=by gcongr;norm_num
  have e:8*d≤8*R*d:=by gcongr;linarith
  intro out
  apply (mul_le_mul_of_nonneg_left t23 (Nat.cast_nonneg b)).trans
  unfold HurwitzCrossIn at out
  push Not at out
  by_cases ha:d*(T^3)⁻¹≤a
  · by_cases hb:(b:ℝ)≤d*T^3
    · by_cases hx:d*(T^3)⁻¹≤x
      · exact (high (by linarith only [out ⟨ha,hb⟩ hx])).trans g
      have u:=low dx (lt_of_not_ge hx)
      apply le_trans _ e
      linarith only [mul_le_mul_of_nonneg_right bx (by positivity:0≤T^3),u]
    exact (high ((le_of_not_ge hb).trans bx)).trans g
  exact (low da (lt_of_not_ge ha)).trans ((show 4*d≤8*d by linarith).trans e)

theorem hurwitz_cross_edge_bound {d T R:ℝ} (dp:0<d) (t1:1≤T) (dt:T^3≤d) (r1:1≤R)
    {a b A B x X y Y:ℕ} (da:b≤2*(a+1)) (dA:B≤2*(A+1)) (dx:X≤2*(x+1)) (dy:Y≤2*(y+1))
    (ax:a<X) (yb:y<B) (u:(X:ℝ)*b≤R*d^2) (v:(Y:ℝ)*B≤R*d^2)
    (out:¬(HurwitzCrossIn d T a b ∧ HurwitzCrossIn d T x X) ∨
      ¬(HurwitzCrossIn d T y Y ∧ HurwitzCrossIn d T A B)):
    (b:ℝ)*Y*T^2≤16*R^2*d^2:=by
  have rp:=zero_lt_one.trans_le r1
  have tp:=zero_lt_one.trans_le t1
  obtain ⟨e,f⟩:=edge_pair dp t1 dt r1 da dx ax u
  obtain ⟨g,h⟩:=edge_pair dp t1 dt r1 dy dA yb ((mul_comm ..).le.trans v)
  rcases out with a|a
  · rw [mul_right_comm]
    exact (mul_le_mul (f a) g (by positivity) (by positivity)).trans_eq (by ring)
  rw [mul_assoc]
  exact (mul_le_mul e (h a) (by positivity) (by positivity)).trans_eq (by ring)

theorem hurwitz_cross_edge_gain {Z p L M R T:ℝ} (zp:0≤Z) (pp:0<p)
    (l1:1≤L) (r1:1≤R) (t1:1≤T) (e:M*T^2≤16*R^2*p)
    {a:ℝ} (v:|a|≤3*Z^2/p) (b:|a|≤18*M*L):
    |a|≤32*L/T*R^4*Z:=by
  have rp:=zero_lt_one.trans_le r1
  have tp:=zero_lt_one.trans_le t1
  have lp:=zero_lt_one.trans_le l1
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (le_div_iff₀ tp).mpr
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _=|a| * |a| * T^2:=by ring
    _≤3*Z^2/p*(18*M*L)*T^2:=mul_le_mul_of_nonneg_right
      (mul_le_mul v b (abs_nonneg _) (by positivity)) (sq_nonneg _)
    _=54*Z^2*L/p*(M*T^2):=by ring
    _≤54*Z^2*L/p*(16*R^2*p):=by gcongr
    _=864*L*R^2*Z^2:=by field_simp;ring
    _≤(32*L*R^4*Z)^2:=by
      rw [mul_pow,mul_pow,mul_pow,←pow_mul]
      gcongr <;> norm_num <;> nlinarith

end YoungWu
end

-- CrossMeshGap
section
open Real Finset
open scoped Classical
namespace YoungWu
open HurwitzCrossTile HurwitzCrossSpan

theorem hurwitz_cross_height_log {p D:ℕ} (p2:2≤p) (pd:p^3≤D) {b B X Y:ℝ}
    (b0:0≤b) (B0:0≤B) (X0:0≤X) (Y0:0≤Y) (bp:b≤p) (Bp:B≤p) (Xp:X≤p) (Yp:Y≤p):
    ⌊(X*B+b*Y)/p⌋₊≤D ∧ 1+log (2+(X*B+b*Y)/p)≤4*(1+log (p:ℝ)):=by
  have pr:2≤(p:ℝ):=by exact_mod_cast p2
  have pp:0<(p:ℝ):=by linarith
  have e:(X*B+b*Y)/p≤2*p:=by
    apply (div_le_iff₀ pp).mpr
    linarith only [mul_le_mul Xp Bp B0 pp.le,mul_le_mul bp Yp Y0 pp.le]
  constructor
  · apply Nat.floor_le_of_le
    have g:2*(p:ℝ)≤(p:ℝ)^3:=by
      rw [pow_succ];gcongr;nlinarith
    exact e.trans (g.trans (by exact_mod_cast pd))
  have g:=log_le_log (by positivity:0<2+(X*B+b*Y)/p) (show 2+(X*B+b*Y)/p≤4*p by linarith)
  rw [log_mul (by norm_num) pp.ne'] at g
  linarith only [g,log_nonneg (by linarith:1≤(p:ℝ)),log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)]

theorem hurwitz_cross_gap_simple {p:ℝ} (pp:0<p) (s:Bool) (D:ℕ) (I:HurwitzCrossTile):
    |eval (hurwitzCrossGapBox p s D) I|≤3*hurwitzCrossVolume I/p:=by
  apply (abs_sub ..).trans
  apply (add_le_add (hurwitz_cross_haar_bound pp s D I.k.lo0 I.k.ord I.l.lo0 I.l.ord I.h.lo0 I.h.ord
    I.j.lo0 I.j.ord) (hurwitz_cross_flat_bound pp I.k.lo0 I.k.ord I.l.lo0 I.l.ord I.h.lo0 I.h.ord
    I.j.lo0 I.j.ord)).trans_eq
  unfold hurwitzCrossVolume;ring

theorem hurwitz_cross_gap_range {p D:ℕ} (p2:2≤p) (pd:p^3≤D) (s:Bool) {d R T:ℝ}
    (dp:0<d) (ds:d^2=p) (r1:1≤R) (t1:1≤T) {a b A B X y Y:ℕ}
    (dA:B≤2*(A+1)) (bp:b≤p) (Bp:B≤p) (Xp:X≤p) (Yp:Y≤p)
    (edge:a<X → y<B → (b:ℝ)*Y*T^2≤16*R^2*d^2)
    (I:HurwitzCrossTile) (ak:(a:ℝ)≤I.k.lo) (Al:(A:ℝ)≤I.l.lo) (yj:(y:ℝ)≤I.j.lo)
    (kb:I.k.hi≤b) (lB:I.l.hi≤B) (hX:I.h.hi≤X) (jY:I.j.hi≤Y) (j1:1≤I.j.hi):
    |eval (hurwitzCrossGapBox p s D) I|≤
      (128*(1+log (p:ℝ))/T)*R^4*sqrt ((X:ℝ)*b*(Y*B:ℝ)):=by
  have pp:0<p:=by omega
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have l0:=log_nonneg (show 1≤(p:ℝ) by exact_mod_cast pp)
  have rp:=zero_lt_one.trans_le r1;have tp:=zero_lt_one.trans_le t1
  by_cases off:I.h.hi≤I.k.lo ∨ I.l.hi≤I.j.lo
  · rw [eval,hurwitz_cross_gap_zero pr s D I.k.lo0 I.k.ord I.l.lo0 I.l.ord I.h.lo0 I.h.ord
      I.j.lo0 I.j.ord off,abs_zero]
    positivity
  push Not at off
  have ax:a<X:=Nat.cast_lt.mp (ak.trans_lt (off.1.trans_le hX))
  have yb:y<B:=Nat.cast_lt.mp (yj.trans_lt (off.2.trans_le lB))
  have e:=edge ax yb
  rw [ds] at e
  let L:=4*(1+log (p:ℝ))
  have l1:1≤L:=by dsimp only [L];linarith
  let Z:=sqrt ((X:ℝ)*b*(Y*B:ℝ))
  have z2:Z^2=(X:ℝ)*b*(Y*B:ℝ):=sq_sqrt (by positivity)
  rw [show 128*(1+log (p:ℝ))=32*L by dsimp only [L];ring]
  refine hurwitz_cross_edge_gain (sqrt_nonneg _) pr l1 r1 t1 e ?_ ?_
  · apply (hurwitz_cross_gap_simple pr s D I).trans
    rw [z2]
    have k0:=I.k.lo0.trans I.k.ord;have h0:=I.h.lo0.trans I.h.ord
    have j0:=I.j.lo0.trans I.j.ord;have l0':=I.l.lo0.trans I.l.ord
    unfold hurwitzCrossVolume;gcongr
  have k0:=I.k.lo0.trans I.k.ord;have h0:=I.h.lo0.trans I.h.ord
  have j0:=I.j.lo0.trans I.j.ord;have l0':=I.l.lo0.trans I.l.ord
  obtain ⟨md,lg⟩:=hurwitz_cross_height_log p2 pd k0 l0' h0 j0
    (kb.trans (Nat.cast_le.mpr bp)) (lB.trans (Nat.cast_le.mpr Bp)) (hX.trans (Nat.cast_le.mpr Xp))
    (jY.trans (Nat.cast_le.mpr Yp))
  have dy:I.l.hi≤2*(I.l.lo+I.j.hi):=by
    have z:(B:ℝ)≤2*((A:ℝ)+1):=by exact_mod_cast dA
    linarith
  apply (hurwitz_cross_gap_tail pr s D I.k.lo0 I.k.ord I.l.lo0 I.l.ord I.h.lo0 I.h.ord
    I.j.lo0 I.j.ord dy md).trans
  rw [←mul_assoc (18:ℝ) (b:ℝ)]
  exact mul_le_mul (by gcongr) lg
    (add_nonneg zero_le_one (log_nonneg ((show (1:ℝ)≤2 by norm_num).trans
      (le_add_of_nonneg_right (by positivity))))) (by positivity)

end YoungWu
end

-- CrossMeshPrefix
section
open Finset Real
open scoped Classical
namespace YoungWu
open HurwitzCrossTile HurwitzCrossSpan

private theorem inside {T d:ℝ} (t1:1≤T) (dp:0<d) {a b i:ℕ} (ai:a ≤ i) (ib:i≤b)
    (b0:HurwitzCrossIn d T a b):
    ((hurwitzCrossCore T t1).stretch dp).meet (radial 1 zero_le_one a i)=radial 1 zero_le_one a i:=by
  rw [HurwitzCrossSpan.meet_comm]
  apply HurwitzCrossSpan.meet_of_cover
  · rw [radial_lo,mul_one];exact b0.1
  rw [radial_hi ai,mul_one]
  exact (Nat.cast_le.mpr ib).trans b0.2

theorem hurwitz_cross_mesh_prefix {p D:ℕ} (p2:2≤p) (pd:p^3≤D) (s:Bool) {d R T:ℝ}
    (dp:0<d) (ds:d^2=p) (r1:1≤R) (t1:1≤T) (dt:T^3≤d)
    {a b A B x X y Y:ℕ} (da:b≤2*(a+1)) (dA:B≤2*(A+1)) (dx:X≤2*(x+1)) (dy:Y≤2*(y+1))
    (bp:b≤p) (Bp:B≤p) (Xp:X≤p) (Yp:Y≤p)
    (u:(X:ℝ)*b≤R*d^2) (v:(Y:ℝ)*B≤R*d^2)
    {i m r t:ℕ} (hi:i∈Ioc a b) (hm:m∈Ioc A B) (hr:r∈Ioc x X) (ht:t∈Ioc y Y):
    let W:=(cube (hurwitzCrossCore T t1)).stretch dp
    |∑k∈Ioc a i,∑l∈Ioc A m,∑h∈Ioc x r,∑j∈Ioc y t,hurwitzCrossMeshOutside p s D W (k,l,h,j)|≤
      (256*(1+log (p:ℝ))/T)*R^4*sqrt ((X:ℝ)*b*(Y*B:ℝ)):=by
  intro W
  obtain ⟨ai,ib⟩:=mem_Ioc.mp hi
  obtain ⟨Am,mB⟩:=mem_Ioc.mp hm
  obtain ⟨xr,rX⟩:=mem_Ioc.mp hr
  obtain ⟨yt,tY⟩:=mem_Ioc.mp ht
  let I:=grid 1 zero_le_one a i A m x r y t
  let F:=eval (hurwitzCrossGapBox p s D)
  have add:HurwitzCrossTile.Cuts F:=cuts_eval (hurwitz_cross_gap_additive p s D)
  have id:(∑k∈Ioc a i,∑l∈Ioc A m,∑h∈Ioc x r,∑j∈Ioc y t,hurwitzCrossMeshOutside p s D W (k,l,h,j))=
      F I-F (W.meet I):=by
    have e:=add.pieces zero_le_one ai.le Am.le xr.le yt.le
    have g:=(add.meet W).pieces zero_le_one ai.le Am.le xr.le yt.le
    dsimp only [I]
    rw [e,g]
    simp only [hurwitzCrossIndices,sum_product,hurwitzCrossMeshOutside,sum_sub_distrib,F]
  rw [id]
  have pp:0<p:=by omega
  have l0:=log_nonneg (by exact_mod_cast pp:1≤(p:ℝ))
  have tp:=zero_lt_one.trans_le t1;have rp:=zero_lt_one.trans_le r1
  by_cases h:(HurwitzCrossIn d T a b ∧ HurwitzCrossIn d T x X) ∧
      (HurwitzCrossIn d T y Y ∧ HurwitzCrossIn d T A B)
  · have e:W.meet I=I:=by
      simp only [W,I,HurwitzCrossTile.stretch,cube,grid,HurwitzCrossTile.meet,
        inside t1 dp ai.le ib h.1.1,inside t1 dp Am.le mB h.2.2,inside t1 dp xr.le rX h.1.2,
        inside t1 dp yt.le tY h.2.1]
    rw [e,sub_self,abs_zero]
    positivity
  have edge (ax:a<X) (yb:y<B):=hurwitz_cross_edge_bound dp t1 dt r1 da dA dx dy ax yb u v (not_and_or.mp h)
  let C:=(128*(1+log (p:ℝ))/T)*R^4*sqrt ((X:ℝ)*b*(Y*B:ℝ))
  have c0:0≤C:=by dsimp only [C];positivity
  have e:=hurwitz_cross_gap_range p2 pd s dp ds r1 t1 dA bp Bp Xp Yp edge
  have ia:I.k.lo=(a:ℝ):=by simp only [I,grid,radial_lo,mul_one]
  have iA:I.l.lo=(A:ℝ):=by simp only [I,grid,radial_lo,mul_one]
  have iy:I.j.lo=(y:ℝ):=by simp only [I,grid,radial_lo,mul_one]
  have ik:I.k.hi≤b:=by simp only [I,grid,radial_hi ai.le,mul_one];exact Nat.cast_le.mpr ib
  have il:I.l.hi≤B:=by simp only [I,grid,radial_hi Am.le,mul_one];exact Nat.cast_le.mpr mB
  have ih:I.h.hi≤X:=by simp only [I,grid,radial_hi xr.le,mul_one];exact Nat.cast_le.mpr rX
  have ij:I.j.hi≤Y:=by simp only [I,grid,radial_hi yt.le,mul_one];exact Nat.cast_le.mpr tY
  have j1:1≤I.j.hi:=by simp only [I,grid,radial_hi yt.le,mul_one];exact_mod_cast (show 1≤t by omega)
  have n:|F I|≤C:=e I ia.symm.le iA.symm.le iy.symm.le ik il ih ij j1
  have c:|F (W.meet I)|≤C:=by
    by_cases g:(W.meet I).active
    · have low:1≤W.j.lo:=by
        change 1≤d*(T^3)⁻¹
        rw [←div_eq_mul_inv];exact (one_le_div (by positivity:T^3>0)).mpr dt
      exact e (W.meet I)
        (ia.symm.le.trans (le_max_right ..)) (iA.symm.le.trans (le_max_right ..))
        (iy.symm.le.trans (le_max_right ..))
        ((W.k.meet_bounds I.k g.1).2.2.2.trans ik) ((W.l.meet_bounds I.l g.2.1).2.2.2.trans il)
        ((W.h.meet_bounds I.h g.2.2.1).2.2.2.trans ih) ((W.j.meet_bounds I.j g.2.2.2).2.2.2.trans ij)
        (low.trans (W.j.meet_bounds I.j g.2.2.2).1.le)
    rw [add.zero g,abs_zero];exact c0
  exact ((abs_sub ..).trans (add_le_add n c)).trans_eq (by dsimp only [C];ring)

end YoungWu
end

-- CrossMeshOutside
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu
open HurwitzCrossTile

theorem hurwitz_cross_mesh_outside_weighted {η:ℝ} (ep:0<η) (es:η<1/2):
    ∃C:ℝ,0≤C ∧ ∀{p D m:ℕ},2≤p → p^3≤D → m≤p →
    ∀{d T:ℝ} (dp:0<d), d^2=p → ∀(t1:1≤T), T^3≤d → ∀s w z:Bool,
    ‖hurwitzCrossMeshSum p s w z m D-
      hurwitzCrossClippedIntegral (eval (hurwitzCrossGapBox 1 s D)) w z
        (cube (hurwitzCrossCore T t1)) (inv_pos.mpr dp).le m‖≤C*(p:ℝ)^(7*η)/T:=by
  obtain ⟨W,w0,weight⟩:=hurwitz_modular_weighted_axes ep es
  obtain ⟨H,h0,depth⟩:=hurwitz_modular_depth ep
  obtain ⟨L,l0,lg⟩:=hurwitz_modular_log_budget ep
  refine ⟨H^4*(W*(256*L)),by positivity,?_⟩
  intro p D m p2 pd mp d T dp ds t1 dt s w z
  have pp:0<p:=by omega
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have tp:=zero_lt_one.trans_le t1
  have mp':m≤p^2:=mp.trans (by rw [sq];exact Nat.le_mul_of_pos_right _ pp)
  have l:=log_nonneg (by exact_mod_cast pp:1≤(p:ℝ))
  let E:=256*(1+log (p:ℝ))/T
  have e0:0≤E:=by unfold E;positivity
  let I:=(cube (hurwitzCrossCore T t1)).stretch dp
  let f (i:HurwitzCrossIndex):=hurwitzCrossMellinProduct p w z i*hurwitzCrossMeshOutside p s D I i
  have box (a b A B x X y Y:ℕ) (ab:a<b) (bm:b ≤ m) (da:b≤2*(a+1))
      (AB:A<B) (Bm:B ≤ m) (dA:B≤2*(A+1)) (xX:x<X) (Xm:X ≤ m) (dx:X≤2*(x+1))
      (yY:y<Y) (Ym:Y ≤ m) (dy:Y≤2*(y+1)):
      ‖∑i∈hurwitzCrossIndices a b A B x X y Y,f i‖≤W*E*(p:ℝ)^(2*η):=by
    simp only [hurwitzCrossIndices,sum_product,f,hurwitzCrossMellinProduct]
    refine weight pp ab da xX dx AB dA yY dy (fun k l h j=>(hurwitzCrossMeshOutside p s D I (k,l,h,j):ℂ))
      e0 ?_ w z
    let U:ℝ:=(X:ℝ)*b
    let V:ℝ:=(Y:ℝ)*B
    let R:=hurwitzModularRadius p U*hurwitzModularRadius p V
    intro i hi n hn r hr t ht
    obtain ⟨u1,ub⟩:=hurwitz_modular_radius (U:=U) pr
    obtain ⟨v1,vb⟩:=hurwitz_modular_radius (U:=V) pr
    have r1:1≤R:=one_le_mul_of_one_le_of_one_le u1 v1
    have ru:U≤R*d^2:=by
      rw [ds]
      exact ub.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (zero_le_one.trans u1) v1) pr.le)
    have rv:V≤R*d^2:=by
      rw [ds]
      exact vb.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (zero_le_one.trans v1) u1) pr.le)
    simp only [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    exact hurwitz_cross_mesh_prefix p2 pd s dp ds r1 t1 dt da dA dx dy
      (bm.trans mp) (Bm.trans mp) (Xm.trans mp) (Ym.trans mp) ru rv hi hn hr ht
  rw [hurwitz_cross_mesh_outside pp dp ds]
  apply (HurwitzCrossTile.split mp' f (by positivity) box).trans
  calc
    _≤(H*(p:ℝ)^η)^4*(W*(256*(L*(p:ℝ)^η)/T)*(p:ℝ)^(2*η)):=by
      have a:=(lg pp).1
      dsimp only [E];gcongr;exact depth pp
    _=H^4*(W*(256*L))*(p:ℝ)^(7*η)/T:=by
      rw [mul_pow,←rpow_mul_natCast pr.le,show 7*η=η*(↑(4:ℕ):ℝ)+η+2*η by push_cast;ring,
        rpow_add pr _ (2*η),rpow_add pr _ η]
      ring

end YoungWu
end

-- CrossMeshConductor
section
open Real Finset
open scoped Classical
namespace YoungWu
open HurwitzCrossTile

noncomputable def hurwitzCrossModel (s w z:Bool) (p:ℕ):ℂ:=
  hurwitzCrossMeshSum p s w z (p-1) (p^3)

theorem hurwitz_cross_mesh_model {p D:ℕ} (p2:2≤p) (pd:p^3≤D) (s w z:Bool):
    hurwitzCrossMeshSum p s w z (p-1) D=hurwitzCrossModel s w z p:=by
  have pp:0<p:=by omega
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  unfold hurwitzCrossModel hurwitzCrossMeshSum
  apply sum_congr rfl;intro k hk
  apply sum_congr rfl;intro l hl
  apply sum_congr rfl;intro h hh
  apply sum_congr rfl;intro j hj
  have u {i:ℕ} (hi:i∈Ioc 0 (p-1)):(i:ℝ)≤p:=Nat.cast_le.mpr ((mem_Ioc.mp hi).2.trans (Nat.sub_le ..))
  have md:=(hurwitz_cross_height_log p2 (le_refl (p^3)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (u hk) (u hl) (u hh) (u hj)).1
  have e:=hurwitz_cross_haar_truncate pr s (p^3) D
    (Nat.cast_nonneg (k-1)) (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg (l-1)) (Nat.cast_le.mpr (Nat.sub_le ..))
    (Nat.cast_nonneg (h-1)) (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg (j-1)) (Nat.cast_le.mpr (Nat.sub_le ..)) md pd
  rw [hurwitz_cross_haar_nat,hurwitz_cross_haar_nat] at e
  rw [hurwitzCrossMeanAtom,hurwitzCrossMeanAtom,e]

private theorem conductor_cap {p:ℕ} {T:ℝ} (t2:2≤T) (c:T^14≤p):
    0<sqrt p ∧ T^3 ≤ sqrt p ∧ (sqrt p)⁻¹*T^7≤1 ∧ T^3≤(p-1:ℕ)*(sqrt p)⁻¹:=by
  have tp:0<T:=by linarith
  have t1:1≤T:=by linarith
  have t4:2≤T^4:=t2.trans (le_self_pow₀ t1 (by decide))
  have z:1<T^14:=one_lt_pow₀ (by linarith) (by decide)
  have p1:1≤p:=by exact_mod_cast (z.le.trans c)
  have p2:2≤p:=by exact_mod_cast (t2.trans (le_self_pow₀ t1 (by decide)) |>.trans c)
  have pr:0<(p:ℝ):=by linarith
  have d:=sqrt_pos.mpr pr
  have e:T^7 ≤ sqrt p:=le_of_sq_le_sq (by rw [sq_sqrt pr.le,←pow_mul];exact c) d.le
  have a:2*T^3 ≤ sqrt p:=by
    apply le_trans _ e
    rw [show 7=4+3 by norm_num,pow_add]
    exact mul_le_mul_of_nonneg_right t4 (by positivity)
  refine ⟨d,by linarith,?_,?_⟩
  · rw [mul_comm,←div_eq_mul_inv];exact (div_le_one d).mpr e
  rw [←div_eq_mul_inv,le_div_iff₀ d,Nat.cast_sub p1,Nat.cast_one]
  have s:=mul_le_mul_of_nonneg_right a d.le
  have ps:2≤(p:ℝ):=by exact_mod_cast p2
  linarith only [s,ps,sq_sqrt pr.le]

theorem hurwitz_cross_mesh_local {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(s w z:Bool) {p q:ℕ},2^14≤p → p≤q → q≤p^2 →
    ‖hurwitzCrossModel s w z p-hurwitzCrossModel s w z q‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  let η:=min (ε/14) (1/4)
  have et:0<η:=by unfold η;positivity
  have es:η<1/2:=(min_le_right ..).trans_lt (by norm_num)
  obtain ⟨E,e0,tail⟩:=hurwitz_cross_mesh_outside_weighted et es
  obtain ⟨C,c0,cmp⟩:=hurwitz_cross_mesh_compare
  obtain ⟨H,h0,depth⟩:=hurwitz_modular_depth et
  refine ⟨E+(C*H^4+E),by positivity,?_⟩
  intro s w z p q pn pq qp
  have p2:2≤p:=by omega
  have pp:0<p:=by omega
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have po:1≤(p:ℝ):=by exact_mod_cast pp
  let T:=(p:ℝ)^(1/14:ℝ)
  have tc:T^14=p:=by
    unfold T
    rw [←rpow_mul_natCast pr.le,show (1/14:ℝ)*(14:ℕ)=1 by norm_num,rpow_one]
  have t2:2≤T:=by
    apply le_of_pow_le_pow_left₀ (n:=14) (by decide) (by unfold T;positivity)
    rw [tc];exact_mod_cast pn
  have t1:1≤T:=by linarith
  have tp:0<T:=by linarith
  obtain ⟨dp,da,dt,dc⟩:=conductor_cap (p:=p) t2 tc.le
  obtain ⟨dq,db,du,de⟩:=conductor_cap (p:=q) t2 (tc.le.trans (Nat.cast_le.mpr pq))
  have mp:p-1≤p^2:=(Nat.sub_le p 1).trans (by rw [sq];exact Nat.le_mul_of_pos_right _ pp)
  have x:=tail p2 (pow_le_pow_left₀ (Nat.zero_le p) pq 3) (Nat.sub_le p 1) dp (sq_sqrt pr.le) t1 da s w z
  have y:=tail (p2.trans pq) (le_refl (q^3)) (Nat.sub_le q 1) dq (sq_sqrt (Nat.cast_nonneg _)) t1 db s w z
  rw [hurwitz_cross_mesh_model p2 (pow_le_pow_left₀ (Nat.zero_le p) pq 3)] at x
  rw [hurwitz_cross_mesh_model (p2.trans pq) le_rfl] at y
  have b:=cmp t1 (inv_pos.mpr dp) (inv_pos.mpr dq) dt du mp dc de s w z (q^3)
  let V:=(p:ℝ)^ε/T
  have ex:14*η≤ε:=by linarith only [show η≤ε/14 from min_le_left ..]
  have ep':E*(p:ℝ)^(7*η)/T≤E*V:=by unfold V;rw [←mul_div_assoc];gcongr;linarith
  have eq':E*(q:ℝ)^(7*η)/T≤E*V:=by
    have e:(q:ℝ)^(7*η)≤(p:ℝ)^ε:=by
      apply (rpow_le_rpow (Nat.cast_nonneg q) (show (q:ℝ)≤(p:ℝ)^2 by exact_mod_cast qp) (by positivity:0≤7*η)).trans
      rw [←rpow_natCast_mul pr.le]
      exact rpow_le_rpow_of_exponent_le po (by push_cast;linarith)
    unfold V;rw [←mul_div_assoc];gcongr
  have em:C*(hurwitzModularDepth p:ℝ)^4/T≤C*H^4*V:=by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Nat.cast_nonneg _) (depth pp) 4) c0) tp.le).trans
    unfold V;rw [mul_pow,←rpow_mul_natCast pr.le,←mul_div_assoc,←mul_assoc]
    gcongr;push_cast;linarith
  have tri {a b c d:ℂ}:‖a-b‖≤‖a-c‖+(‖c-d‖+‖b-d‖):=by
    apply (norm_sub_le_norm_sub_add_norm_sub a c b).trans
    exact add_le_add le_rfl ((norm_sub_le_norm_sub_add_norm_sub c d b).trans_eq (by rw [norm_sub_rev d b]))
  apply (tri.trans (add_le_add (x.trans ep') (add_le_add (b.trans em) (y.trans eq')))).trans_eq
  unfold V T
  rw [rpow_add pr,rpow_neg pr.le];ring

end YoungWu
end

-- CrossCauchy
section
open Real Filter Finset
open scoped Classical Topology
namespace YoungWu

theorem hurwitz_cross_cauchy {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀(s w z:Bool) {p q:ℕ},2^14≤p → p≤q →
    ‖hurwitzCrossModel s w z p-hurwitzCrossModel s w z q‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  let η:=min ε (1/28)
  have et:0<η:=by dsimp only [η];positivity
  let α:= -(1/14:ℝ)+η
  have an:α<0:=by unfold α;linarith only [show η≤1/28 from min_le_right ..]
  let r:=(2:ℝ)^α
  have r1:r<1:=rpow_lt_one_of_one_lt_of_neg (by norm_num) an
  have r0:0<r:=by unfold r;positivity
  obtain ⟨E,e0,small⟩:=hurwitz_cross_mesh_local et
  let C:=(E+1)/(1-r)
  have cp:0<C:=by unfold C;positivity
  have e:E+C*r≤C:=by
    have a:C*(1-r)=E+1:=div_mul_cancel₀ _ (sub_pos.mpr r1).ne'
    linarith only [a]
  refine ⟨C,cp,?_⟩
  intro s w z p q pn pq
  let rec localPower (p q:ℕ) (pn:2^14≤p) (pq:p≤q):
      ‖hurwitzCrossModel s w z p-hurwitzCrossModel s w z q‖≤C*(p:ℝ)^α:=by
    have pp:0<p:=by omega
    have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
    have hp:2*p≤p^2:=by rw [sq];exact Nat.mul_le_mul_right p (by omega)
    by_cases short:q≤p^2
    · exact (small s w z pn pq short).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (mul_pos cp r0).le).trans e) (by positivity))
    have step:=small s w z pn (show p≤2*p by omega) hp
    have next:=localPower (2*p) q (by omega) (by omega)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (hurwitzCrossModel s w z (2*p)) _).trans
    apply (add_le_add step next).trans
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_rpow (by norm_num) pr.le]
    exact (show E*(p:ℝ)^α+C*((2:ℝ)^α*(p:ℝ)^α)=(E+C*r)*(p:ℝ)^α by unfold r;ring).le.trans
      (mul_le_mul_of_nonneg_right e (by positivity))
  termination_by q-p
  decreasing_by omega
  apply (localPower p q pn pq).trans
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1≤p by omega)) (add_le_add le_rfl (min_le_left ..))) cp.le

theorem hurwitz_cross_model_tendsto (s w z:Bool):
    ∃c:ℂ,Tendsto (hurwitzCrossModel s w z) atTop (𝓝 c):=by
  obtain ⟨C,_,bd⟩:=hurwitz_cross_cauchy (by norm_num:0<(1/28:ℝ))
  have lim:Tendsto (fun p:ℕ=>C*(p:ℝ)^(-(1/28):ℝ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num:0<(1/28:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε ep
  obtain ⟨n,hn,he⟩:=((eventually_ge_atTop (2^14:ℕ)).and (lim.eventually (gt_mem_nhds ep))).exists
  refine ⟨n,fun m nm=>?_⟩
  rw [dist_comm,dist_eq_norm_sub]
  have e:=bd s w z hn nm
  rw [show -(1/14:ℝ)+1/28= -(1/28) by norm_num] at e
  exact e.trans_lt he

noncomputable def hurwitzCrossConstant (s w z:Bool):ℂ:=
  (hurwitz_cross_model_tendsto s w z).choose

theorem hurwitz_cross_model_power (s w z:Bool) {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀p:ℕ,1≤p →
    ‖hurwitzCrossModel s w z p-hurwitzCrossConstant s w z‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨C,cp,bd⟩:=hurwitz_cross_cauchy ep
  have t:Tendsto (hurwitzCrossModel s w z) atTop (𝓝 (hurwitzCrossConstant s w z)):=
    (hurwitz_cross_model_tendsto s w z).choose_spec
  let α:= -(1/14:ℝ)+ε
  let M (p:ℕ):=‖hurwitzCrossModel s w z p-hurwitzCrossConstant s w z‖/(p:ℝ)^α
  have m0 (p:ℕ):0≤M p:=by unfold M;positivity
  have b0:0≤∑p∈range (2^14),M p:=sum_nonneg (fun p _=>m0 p)
  refine ⟨C+∑p∈range (2^14),M p,by positivity,?_⟩
  intro p pp
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  by_cases big:2^14≤p
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right b0) (by positivity))
    apply le_of_tendsto ((tendsto_const_nhds (x:=hurwitzCrossModel s w z p)).sub t).norm
    filter_upwards [eventually_ge_atTop p] with q pq
    exact bd s w z big pq
  apply (div_le_iff₀ (by positivity:0<(p:ℝ)^α)).mp
  exact (single_le_sum (f:=M) (fun i _=>m0 i) (mem_range.mpr (lt_of_not_ge big))).trans
    (le_add_of_nonneg_left cp.le)

end YoungWu
end

-- CrossReduction
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private hz_prime_add from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

noncomputable def hurwitzCrossMain (p:ℕ) (w z:Bool):ℂ:=hurwitzCrossModel (w.xor z) w z p
noncomputable def hurwitzCrossLimit (w z:Bool):ℂ:=hurwitzCrossConstant (w.xor z) w z
noncomputable def hurwitzCrossMainConstant:ℝ:=
  2*(hurwitzFourSignMass (fun _=>hurwitzCrossLimit) 0).re
noncomputable def hurwitzCrossDefect (p:ℕ):ℝ:=
  2*((hurwitzFourSignMass hurwitzTrueOppositeMass p).re-(hurwitzFourSignMass hurwitzCrossMain p).re)

theorem hurwitz_cross_main_error:HurwitzPrimeError (fun p _=>
    2*(hurwitzFourSignMass hurwitzCrossMain p).re-hurwitzCrossMainConstant):=by
  intro ε ep
  have e (w z:Bool):∃C:ℝ,0<C ∧ ∀p:ℕ,1≤p →
      |(hurwitzCrossMain p w z).re-(hurwitzCrossLimit w z).re|≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
    obtain ⟨C,cp,h⟩:=hurwitz_cross_model_power (w.xor z) w z ep
    refine ⟨C,cp,fun p pp=>?_⟩
    rw [←Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h p pp)
  obtain ⟨A,a,fa⟩:=e false false
  obtain ⟨B,b,fb⟩:=e true true
  obtain ⟨C,c,fc⟩:=e false true
  obtain ⟨D,d,fd⟩:=e true false
  refine ⟨2*(A+B+C+D),by positivity,?_⟩
  intro p _ hp
  have pp:1≤p:=by omega
  let F (w z:Bool):=(hurwitzCrossMain p w z).re-(hurwitzCrossLimit w z).re
  have eq:2*(hurwitzFourSignMass hurwitzCrossMain p).re-hurwitzCrossMainConstant=
      2*(F false false+F true true+F false true+F true false):=by
    simp only [F,hurwitzCrossMainConstant,hurwitzFourSignMass,Complex.add_re];ring
  dsimp only
  rw [eq,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),mul_assoc,add_mul,add_mul,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (fa p pp) (fb p pp))) (fc p pp))) (fd p pp))

theorem hurwitz_cross_direction_error:HurwitzPrimeError (fun p _=>
    hurwitzFourDirectionRemainder p-
      (hurwitzModularForwardConstant+hurwitzCrossMainConstant+hurwitzCrossDefect p)):=by
  intro ε ep
  obtain ⟨C,cp,h⟩:=hz_prime_add hurwitz_modular_forward_error hurwitz_cross_main_error ε ep
  refine ⟨C,cp,fun p _ hp=>?_⟩
  convert h p hp using 2
  dsimp only [hurwitzFourDirectionRemainder,hurwitzCrossDefect];ring

end YoungWu
end

-- CrossLongGrid
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private residue from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part039AnnularDistinctCross

theorem hurwitz_cross_long_point {p:ℕ} [Fact p.Prime] (s:Bool) {k l h j:ℕ} (kh:k<h):
    (hurwitzCrossPoint p s k l h j:ℂ)=hurwitzCrossLongTest (hurwitzModularSign p s) k l h j:=by
  by_cases jl:j<l
  · have q:(k:ℤ)*j<(l:ℤ)*h:=by
      have u:=(Nat.mul_le_mul_left k jl.le).trans_lt (Nat.mul_lt_mul_of_pos_right kh (Nat.zero_lt_of_lt jl))
      rw [mul_comm h l] at u;exact_mod_cast u
    have pos:0<hurwitzDeterminantForm k l s h j:=by
      cases s <;>simp [hurwitzDeterminantForm,hurwitzDetSign] <;>
        linarith [show 0≤(k:ℤ)*j by positivity]
    have hit:HurwitzModularHit p s (h,k) (j,l) ↔
        (h:ZMod p)*l=(hurwitzModularSign p s:ZMod p)*k*j:=by
      rw [residue];exact and_iff_right pos.ne'
    simp only [hurwitzCrossPoint,hurwitzCrossLongTest,hurwitzUnequalKernel,kh,jl,and_true,ite_true,hit,
      apply_ite,Complex.ofReal_sub,one_div,Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_one,Complex.ofReal_zero]
    split_ifs <;>rfl
  · simp [hurwitzCrossPoint,hurwitzCrossLongTest,jl]

theorem hurwitz_cross_long_point_swap (p:ℕ) (s:Bool) (k l h j:ℕ):
    hurwitzCrossPoint p s j h l k=hurwitzCrossPoint p s k l h j:=by
  have e:hurwitzDeterminantForm j h s l k=hurwitzDeterminantForm k l s h j:=by
    cases s <;>simp [hurwitzDeterminantForm,hurwitzDetSign] <;>ring
  have f:HurwitzModularHit p s (l,j) (k,h) ↔ HurwitzModularHit p s (h,k) (j,l):=by
    simp only [HurwitzModularHit,e]
  simp only [hurwitzCrossPoint,f,@Nat.coprime_comm l j,@Nat.coprime_comm k h,
    and_comm (a:=j<l),and_comm (a:=j.Coprime l)]

noncomputable def hurwitzCrossLongTerm (p:ℕ) (w z:Bool) (k l h j:ℕ):ℂ:=
  hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
    (hurwitzCrossPoint p (w.xor z) k l h j:ℂ)

noncomputable def hurwitzCrossLongGrid (p:ℕ) (w z:Bool) (H:ℕ):ℂ:=
  ∑k∈Ioc 0 (p-1),∑l∈Ioc 0 H,∑h∈Ioc 0 H,∑j∈Ioc 0 (p-1),hurwitzCrossLongTerm p w z k l h j

private theorem weighted_swap (p:ℕ) (w z:Bool) (k l h j:ℕ):
    conj (hurwitzCrossLongTerm p z w j h l k)=hurwitzCrossLongTerm p w z k l h j:=by
  have e:z.xor w=w.xor z:=by cases w <;>cases z <;>rfl
  unfold hurwitzCrossLongTerm
  rw [e,hurwitz_cross_long_point_swap,mul_comm l j,mul_comm k h]
  simp only [map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
  ring

private theorem weighted_mask {p:ℕ} [Fact p.Prime] (w z:Bool) {k:ℕ} (kp:k<p) (T l h j:ℕ):
    hurwitzCrossLongValue p (w.xor z) w z T k l h j=
      if p≤h ∧ l≤T then hurwitzCrossLongTerm p w z k l h j else 0:=by
  unfold hurwitzCrossLongValue hurwitzCrossLongMask hurwitzCrossLongTerm
  split
  next u=>rw [hurwitz_cross_long_point _ (kp.trans_le u.1)]
  next=>rw [mul_zero]

private theorem reverse_grid (S U:Finset ℕ) (f:ℕ→ℕ→ℕ→ℕ→ℂ):
    (∑k∈S,∑l∈U,∑h∈U,∑j∈S,f k l h j)=∑j∈S,∑h∈U,∑l∈U,∑k∈S,f k l h j:=by
  simp_rw [sum_comm (s:=U) (t:=S)]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  rw [sum_comm]
  simp_rw [sum_comm (s:=S) (t:=U)]
  rw [sum_comm]

private theorem separate (p:ℕ) [Fact p.Prime] (w z:Bool):
    hurwitzCrossLongGrid p w z (p^2)-hurwitzCrossLongGrid p w z (p-1)=
    (∑k∈Ioc 0 (p-1),∑l∈Ioc 0 (p^2),∑h∈Ioc 0 (p^2),∑j∈Ioc 0 (p-1),
      hurwitzCrossLongValue p (w.xor z) w z (p^2) k l h j)+
    conj (∑k∈Ioc 0 (p-1),∑l∈Ioc 0 (p^2),∑h∈Ioc 0 (p^2),∑j∈Ioc 0 (p-1),
      hurwitzCrossLongValue p (z.xor w) z w (p-1) k l h j):=by
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pq:p≤p^2:=by rw [sq];exact Nat.le_mul_of_pos_right _ pp
  have e:Ioc 0 (p-1)=(Ioc 0 (p^2)).filter (fun l=>l<p):=by
    ext l;simp only [mem_Ioc,mem_filter];omega
  have row (k:ℕ):(∑l∈Ioc 0 (p-1),∑h∈Ioc 0 (p-1),∑j∈Ioc 0 (p-1),hurwitzCrossLongTerm p w z k l h j)=
      ∑l∈Ioc 0 (p^2),∑h∈Ioc 0 (p^2),∑j∈Ioc 0 (p-1),
        if l<p then if h<p then hurwitzCrossLongTerm p w z k l h j else 0 else 0:=by
    simp only [e,sum_filter,ite_sum_zero]
    apply sum_congr rfl;intro l _
    apply sum_congr rfl;intro h _
    apply sum_congr rfl;intro j _
    split_ifs <;>rfl
  rw [reverse_grid _ _ (hurwitzCrossLongValue p (z.xor w) z w (p-1))]
  simp only [hurwitzCrossLongGrid,row,map_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl;intro k hk
  apply sum_congr rfl;intro l hl
  apply sum_congr rfl;intro h _
  apply sum_congr rfl;intro j hj
  have k1:=(mem_Ioc.mp hk).2
  have j1:=(mem_Ioc.mp hj).2
  have l2:=(mem_Ioc.mp hl).2
  rw [weighted_mask w z (show k<p by omega),weighted_mask z w (show j<p by omega)]
  simp only [apply_ite (conj : ℂ→ℂ),map_zero,weighted_swap]
  split_ifs <;> first | omega | ring

theorem hurwitz_cross_long_grid:
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (w z:Bool),
    ‖hurwitzCrossLongGrid p w z (p^2)-hurwitzCrossLongGrid p w z (p-1)‖≤C*(p:ℝ)^(-(1/14):ℝ):=by
  obtain ⟨C,c0,h⟩:=hurwitz_cross_long_weighted
  refine ⟨C+C,by positivity,?_⟩
  intro p _ w z
  rw [separate,add_mul]
  apply (norm_add_le ..).trans
  rw [RCLike.norm_conj]
  exact add_le_add (h p _ _ _ _) (h p _ _ _ _)

end YoungWu
end

-- CrossBox
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

structure HurwitzCrossBox where
  a:ℕ
  b:ℕ
  A:ℕ
  B:ℕ
  x:ℕ
  X:ℕ
  y:ℕ
  Y:ℕ
deriving DecidableEq

namespace HurwitzCrossBox
variable (I:HurwitzCrossBox)

def swap:HurwitzCrossBox:=⟨I.y,I.Y,I.x,I.X,I.A,I.B,I.a,I.b⟩

@[simp] theorem swap_swap:I.swap.swap=I:=rfl

noncomputable def Z:ℝ:=sqrt ((I.X:ℝ)*I.b*(I.Y*I.B:ℝ))

theorem swap_Z:I.swap.Z=I.Z:=by
  simp only [Z,swap];congr 1;ring

structure Valid (p:ℕ):Prop where
  ab:I.a<I.b
  AB:I.A<I.B
  xx:I.x<I.X
  yy:I.y<I.Y
  da:I.b≤2*(I.a+1)
  dA:I.B≤2*(I.A+1)
  dx:I.X≤2*(I.x+1)
  dy:I.Y≤2*(I.y+1)
  bx:I.b≤I.X
  yB:I.Y≤I.B
  xp:I.X<p
  Bp:I.B<p

namespace Valid
variable {I} {p:ℕ} (h:I.Valid p)
include h

theorem flipped:I.swap.Valid p:=
  ⟨h.yy,h.xx,h.AB,h.ab,h.dy,h.dx,h.dA,h.da,h.yB,h.bx,h.Bp,h.xp⟩
theorem bpos:0<I.b:=Nat.zero_lt_of_lt h.ab
theorem ypos:0<I.Y:=Nat.zero_lt_of_lt h.yy
theorem xpos:0<I.X:=Nat.zero_lt_of_lt h.xx
theorem Bpos:0<I.B:=Nat.zero_lt_of_lt h.AB
theorem zpos:0<I.Z:=by
  have b:=h.bpos;have y:=h.ypos;have x:=h.xpos;have l:=h.Bpos
  unfold Z;positivity
theorem primepos:0<p:=h.xpos.trans h.xp

end Valid

theorem zsq:I.Z^2=(I.X:ℝ)*I.b*(I.Y*I.B:ℝ):=sq_sqrt (by positivity)

noncomputable def value (f:ℕ→ℕ→ℕ→ℕ→ℂ):ℂ:=
  ∑k∈Ioc I.a I.b,∑l∈Ioc I.A I.B,∑h∈Ioc I.x I.X,∑j∈Ioc I.y I.Y,f k l h j

theorem value_flip (f:ℕ→ℕ→ℕ→ℕ→ℂ):
    I.swap.value f=I.value (fun k l h j=>f j h l k):=by
  simp only [value,swap]
  rw [sum_comm]
  simp_rw [sum_comm (s:=Ioc I.y I.Y) (t:=Ioc I.A I.B)]
  rw [sum_comm]
  simp_rw [sum_comm (s:=Ioc I.y I.Y) (t:=Ioc I.a I.b),
    sum_comm (s:=Ioc I.x I.X) (t:=Ioc I.a I.b)]
  rw [sum_comm]

noncomputable def weighted (p:ℕ) (w z:Bool) (F:ℕ→ℕ→ℕ→ℕ→ℝ):ℂ:=
  I.value (fun k l h j=>hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
    (F k l h j:ℂ))

noncomputable def actual (p:ℕ) (s w z:Bool):ℂ:=I.weighted p w z (hurwitzCrossPoint p s)
noncomputable def model (p:ℕ) (s w z:Bool):ℂ:=I.weighted p w z (hurwitzCrossMeanAtom p s (p^3))

theorem weighted_flip (p:ℕ) (w z:Bool) (F:ℕ→ℕ→ℕ→ℕ→ℝ)
    (e:∀k l h j,F j h l k=F k l h j):
    I.swap.weighted p z w F=conj (I.weighted p w z F):=by
  rw [weighted,weighted,value_flip]
  simp only [value,map_sum]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro l _
  apply sum_congr rfl;intro h _
  apply sum_congr rfl;intro j _
  rw [e k l h j,map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,mul_comm j l,mul_comm h k]
  ring

theorem actual_flip (p:ℕ) (s w z:Bool):I.swap.actual p s z w=conj (I.actual p s w z):=
  I.weighted_flip p w z _ (hurwitz_cross_long_point_swap p s)

theorem model_flip {p:ℕ} (pp:0<p) (s w z:Bool):I.swap.model p s z w=conj (I.model p s w z):=
  I.weighted_flip p w z _ (fun k l h j=>(hurwitz_cross_mean_atom_swap pp s (p^3) k l h j).symm)

theorem diff_eq (p:ℕ) (s w z:Bool):
    I.actual p s w z-I.model p s w z=I.value (hurwitzCrossPhysicalValue p s w z):=by
  simp only [actual,model,weighted,value,hurwitzCrossPhysicalValue,Complex.ofReal_sub,mul_sub,sum_sub_distrib]

def Near (p:ℕ):Prop:=(I.X:ℝ)*I.B≤I.Z*(p:ℝ)^(1/14:ℝ)
def Slender (p:ℕ):Prop:=(I.b:ℝ)*I.B*(p:ℝ)^(1/14:ℝ)≤I.Z

theorem near_flip (p:ℕ):I.swap.Near p↔I.Near p:=by
  rw [Near,Near,swap_Z];simp only [swap,mul_comm (I.B:ℝ) (I.X:ℝ)]

theorem off {p:ℕ} (pp:0<p) (h:I.X≤I.a ∨ I.B≤I.y) (s w z:Bool):
    I.actual p s w z=0 ∧ I.model p s w z=0:=by
  have g {F:ℕ→ℕ→ℕ→ℕ→ℝ} (e:∀k l r t,I.a<k → I.A<l → I.x<r → I.y<t →
      k≤I.b → l≤I.B → r≤I.X → t≤I.Y → F k l r t=0):I.weighted p w z F=0:=by
    unfold weighted value
    apply sum_eq_zero;intro k hk
    apply sum_eq_zero;intro l hl
    apply sum_eq_zero;intro r hr
    apply sum_eq_zero;intro t ht
    dsimp only
    rw [e k l r t (mem_Ioc.mp hk).1 (mem_Ioc.mp hl).1 (mem_Ioc.mp hr).1 (mem_Ioc.mp ht).1
      (mem_Ioc.mp hk).2 (mem_Ioc.mp hl).2 (mem_Ioc.mp hr).2 (mem_Ioc.mp ht).2,Complex.ofReal_zero,mul_zero]
  constructor
  · apply g
    intro k l r t ak _ _ yt _ lb rx _
    exact ite_eq_right (by omega)
  apply g
  intro k l r t ak _ _ yt _ lb rx _
  apply hurwitz_cross_gap_zero (Nat.cast_pos.mpr pp) s (p^3)
    (Nat.cast_nonneg (k-1)) (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg (l-1)) (Nat.cast_le.mpr (Nat.sub_le ..))
    (Nat.cast_nonneg (r-1)) (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg (t-1)) (Nat.cast_le.mpr (Nat.sub_le ..))
  exact_mod_cast (show r≤k-1 ∨ l≤t-1 by omega)

end HurwitzCrossBox

end YoungWu
end

-- CrossAngles
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu.HurwitzCrossBox

theorem price {η:ℝ} (ep:0<η) (es:η<1/2):
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ} {I:HurwitzCrossBox},I.Valid p → ∀F:ℕ→ℕ→ℕ→ℕ→ℝ,∀{D:ℝ},0≤D →
      (∀i∈Ioc I.a I.b,∀m∈Ioc I.A I.B,∀r∈Ioc I.x I.X,∀t∈Ioc I.y I.Y,
      |∑k∈Ioc I.a i,∑l∈Ioc I.A m,∑h∈Ioc I.x r,∑j∈Ioc I.y t,F k l h j|≤D*I.Z) →
      ∀w z:Bool,‖I.weighted p w z F‖≤C*D*(p:ℝ)^(2*η):=by
  obtain ⟨C,c0,h⟩:=hurwitz_modular_weighted_axes ep es
  refine ⟨C,c0,?_⟩
  intro p I v F D d0 H w z
  refine h v.primepos v.ab v.da v.xx v.dx v.AB v.dA v.yy v.dy (fun k l h j=>(F k l h j:ℂ)) d0 ?_ w z
  intro i hi m hm r hr t ht
  simp only [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr v.primepos
  have e (U V:ℝ):1≤(hurwitzModularRadius p U*hurwitzModularRadius p V)^4:=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (hurwitz_modular_radius pr).1 (hurwitz_modular_radius pr).1)
  exact (H i hi m hm r hr t ht).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right d0 (e _ _)) v.zpos.le)

theorem Valid.far {p:ℕ} {I:HurwitzCrossBox} (v:I.Valid p) (f:¬I.Near p):
    (I.b:ℝ)*I.Y≤(p:ℝ)^(-(1/14):ℝ)*I.Z:=by
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr v.primepos
  rw [rpow_neg pr.le,←div_eq_inv_mul,le_div_iff₀ (by positivity)]
  unfold Near at f
  apply le_of_mul_le_mul_left _ v.zpos
  linarith only [I.zsq,mul_le_mul_of_nonneg_right (le_of_not_ge f)
    (by positivity:0≤(I.b:ℝ)*I.Y)]

theorem near_estimate {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ} [Fact p.Prime] {I:HurwitzCrossBox},I.Valid p → I.Near p →
      ∀s w z:Bool,‖I.actual p s w z-I.model p s w z‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨C,c0,h⟩:=hurwitz_cross_physical_weighted ep
  refine ⟨C,c0,?_⟩
  intro p _ I v f s w z
  have side (J:HurwitzCrossBox) (a:J.Valid p) (b:J.Near p) (u:J.B≤J.X) (w z:Bool):
      ‖J.actual p s w z-J.model p s w z‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
    rw [diff_eq]
    exact h p s w z _ _ _ _ _ _ _ _ a.ab a.da a.AB a.dA a.xx a.dx a.yy a.dy a.bx a.yB u
      (a.bx.trans_lt a.xp) a.Bp (a.xp.le.trans (by rw [sq];exact Nat.le_mul_of_pos_right _ a.primepos)) b
  rcases le_total I.B I.X with u|u
  · exact side I v f u w z
  have b:=side I.swap v.flipped ((I.near_flip p).mpr f) u z w
  rwa [actual_flip,model_flip _ v.primepos,←map_sub,RCLike.norm_conj] at b

theorem model_price {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ} [Fact p.Prime] {I:HurwitzCrossBox},I.Valid p → (I.b:ℝ)*I.Y≤8*((p:ℝ)^(-(1/14):ℝ)*I.Z) →
      ∀s w z:Bool,‖I.model p s w z‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  let η:=min (ε/3) (1/4)
  have et:0<η:=by unfold η;positivity
  have es:η<1/2:=(min_le_right ..).trans_lt (by norm_num)
  obtain ⟨C,c0,h⟩:=price et es
  obtain ⟨L,l0,lg⟩:=hurwitz_modular_log_budget et
  refine ⟨C*((72*8)*L),by positivity,?_⟩
  intro p _ I v f s w z
  have pp:=v.primepos
  have po:1≤(p:ℝ):=by exact_mod_cast pp
  have pr:=zero_lt_one.trans_le po
  let D:=(72*8)*L*(p:ℝ)^η*(p:ℝ)^(-(1/14):ℝ)
  have d0:0≤D:=by unfold D;positivity
  apply le_trans _ (show C*D*(p:ℝ)^(2*η)≤C*((72*8)*L)*(p:ℝ)^(-(1/14)+ε:ℝ) by
    rw [show C*D*(p:ℝ)^(2*η)=C*((72*8)*L)*(p:ℝ)^(-(1/14)+η+2*η:ℝ) by
      unfold D;rw [rpow_add pr _ (2*η),rpow_add pr _ η];ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply rpow_le_rpow_of_exponent_le po
    linarith only [show η≤ε/3 from min_le_left ..])
  refine h v (hurwitzCrossMeanAtom p s (p^3)) d0 ?_ w z
  intro i hi m hm r hr t ht
  obtain ⟨ai,ib⟩:=mem_Ioc.mp hi
  obtain ⟨Am,mB⟩:=mem_Ioc.mp hm
  obtain ⟨xr,rX⟩:=mem_Ioc.mp hr
  obtain ⟨yt,tY⟩:=mem_Ioc.mp ht
  rw [←hurwitz_cross_mean_cells p s (p^3) ai.le Am.le xr.le yt.le,←hurwitz_cross_gap_nat]
  obtain ⟨md,g⟩:=hurwitz_cross_height_log (Fact.out:p.Prime).two_le (le_refl (p^3))
    (Nat.cast_nonneg i) (Nat.cast_nonneg m) (Nat.cast_nonneg r) (Nat.cast_nonneg t)
    (Nat.cast_le.mpr (ib.trans (v.bx.trans v.xp.le))) (Nat.cast_le.mpr (mB.trans v.Bp.le))
    (Nat.cast_le.mpr (rX.trans v.xp.le)) (Nat.cast_le.mpr (tY.trans (v.yB.trans v.Bp.le)))
  have dy:(m:ℝ)≤2*((I.A:ℝ)+t):=by
    have u:=v.dA
    exact_mod_cast (show m≤2*(I.A+t) by omega)
  apply (hurwitz_cross_gap_tail pr s (p^3) (Nat.cast_nonneg _) (Nat.cast_le.mpr ai.le)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr Am.le) (Nat.cast_nonneg _) (Nat.cast_le.mpr xr.le)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr yt.le) dy md).trans
  have a:18*(i:ℝ)*t≤18*(8*((p:ℝ)^(-(1/14):ℝ)*I.Z)):=by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((show (i:ℝ)*t≤(I.b:ℝ)*I.Y by gcongr).trans f) (by norm_num)
  apply (mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left (lg pp).1
    (show (0:ℝ)≤4 by norm_num))) (by positivity:0≤18*(i:ℝ)*t)).trans
  exact (mul_le_mul_of_nonneg_right a (by positivity:0≤4*(L*(p:ℝ)^η))).trans_eq (by unfold D;ring)

end YoungWu.HurwitzCrossBox

namespace YoungWu.HurwitzCrossBox

theorem slender_price {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ} [Fact p.Prime] {I:HurwitzCrossBox},I.Valid p → I.b≤I.x → (I.b:ℝ)*I.B≤8*((p:ℝ)^(-(1/14):ℝ)*I.Z) →
      ∀s w z:Bool,‖I.actual p s w z‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  let η:=min (ε/5) (1/4)
  have et:0<η:=by unfold η;positivity
  have es:η<1/2:=(min_le_right ..).trans_lt (by norm_num)
  obtain ⟨C,c0,h⟩:=price et es
  obtain ⟨L,l0,lg⟩:=hurwitz_cross_long_fourier et
  refine ⟨C*(8*L),by positivity,?_⟩
  intro p _ I v bx f s w z
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr v.primepos
  have po:1≤(p:ℝ):=by exact_mod_cast v.primepos
  let D:=8*L*(p:ℝ)^(3*η)*(p:ℝ)^(-(1/14):ℝ)
  have d0:0≤D:=by unfold D;positivity
  apply le_trans _ (show C*D*(p:ℝ)^(2*η)≤C*(8*L)*(p:ℝ)^(-(1/14)+ε:ℝ) by
    rw [show C*D*(p:ℝ)^(2*η)=C*(8*L)*(p:ℝ)^(-(1/14)+3*η+2*η:ℝ) by
      unfold D;rw [rpow_add pr _ (2*η),rpow_add pr _ (3*η)];ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply rpow_le_rpow_of_exponent_le po
    linarith only [show η≤ε/5 from min_le_left ..])
  refine h v (hurwitzCrossPoint p s) d0 ?_ w z
  intro i hi m hm r hr t ht
  obtain ⟨_,ib⟩:=mem_Ioc.mp hi
  obtain ⟨_,mB⟩:=mem_Ioc.mp hm
  have id:((∑k∈Ioc I.a i,∑l∈Ioc I.A m,∑h∈Ioc I.x r,∑j∈Ioc I.y t,
    hurwitzCrossPoint p s k l h j:ℝ):ℂ)=hurwitzCrossLongBox (hurwitzModularSign p s) I.a i I.A m I.x r I.y t:=by
    simp only [Complex.ofReal_sum,hurwitzCrossLongBox]
    apply sum_congr rfl;intro k hk
    apply sum_congr rfl;intro l _
    apply sum_congr rfl;intro h hh
    apply sum_congr rfl;intro j _
    exact hurwitz_cross_long_point s (((mem_Ioc.mp hk).2.trans (ib.trans bx)).trans_lt (mem_Ioc.mp hh).1)
  rw [←Real.norm_eq_abs,←Complex.norm_real,id]
  apply (lg p (hurwitzModularSign p s) _ _ _ _ _ _ _ _ (ib.trans_lt (v.bx.trans_lt v.xp)) (mB.trans_lt v.Bp)).trans
  rw [mul_assoc (L*_)]
  exact (mul_le_mul_of_nonneg_left ((show (i:ℝ)*m≤(I.b:ℝ)*I.B by gcongr).trans f)
    (by positivity:0≤L*(p:ℝ)^(3*η))).trans_eq (by unfold D;ring)

end YoungWu.HurwitzCrossBox
end

-- CrossLongFrame
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

open private subframe union_sum pair_factor norm_pos from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part054AspectGainBoundary

set_option maxHeartbeats 850000 in
noncomputable def hurwitzCrossLongFrame (p:ℕ) (w z:Bool) (S:Finset (ℕ×ℕ)):ℂ:=
  ∑a∈S×ˢS,hurwitzCrossLongTerm p w z a.1.2 a.2.1 a.1.1 a.2.2

set_option maxHeartbeats 850000 in
private theorem frame_norm {p:ℕ} [Fact p.Prime] {u v:ℕ×ℕ}
    (hu:u∈hurwitzModularFrame p) (hv:v∈hurwitzModularFrame p) (w z:Bool):
    let M:=hurwitzModularNorm p w u*hurwitzModularNorm p z v
    let N:=‖hurwitzCrossLongTerm p w z u.2 v.1 u.1 v.2‖
    N≤M ∧ (p∣u.1 ∨ p∣v.1 → N≤M*(p:ℝ)⁻¹):=by
  obtain ⟨h,k⟩:=u;obtain ⟨l,j⟩:=v
  obtain ⟨kp,kb,kh,_,hk⟩:=hurwitz_modular_frame_mem.mp hu
  obtain ⟨jp,jb,jl,_,lj⟩:=hurwitz_modular_frame_mem.mp hv
  let c:=(hurwitzModularSign p (w.xor z):ZMod p)
  have pn:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have inv:0≤(p:ℝ)⁻¹:=by positivity
  have il:(p:ℝ)⁻¹≤1:=inv_le_one_of_one_le₀ pn
  have unit {k:ℕ} (a:0<k) (b:k<p):(k:ZMod p)≠0:=fun e=>
    Nat.not_dvd_of_pos_of_lt a b ((ZMod.natCast_eq_zero_iff ..).mp e)
  have cn:c*k*j≠0:=mul_ne_zero (mul_ne_zero (hurwitzModularSign p (w.xor z)).ne_zero
    (unit kp kb)) (unit jp jb)
  have eq:‖hurwitzCrossLongTerm p w z k l h j‖=
      hurwitzModularNorm p w (h,k)*hurwitzModularNorm p z (l,j)*
      |(if (h:ZMod p)*l=c*k*j then (1:ℝ) else 0)-(p:ℝ)⁻¹|:=by
    rw [hurwitzCrossLongTerm,hurwitz_cross_long_point _ kh,norm_mul,norm_mul,Complex.norm_conj]
    have id:hurwitzCrossLongTest (hurwitzModularSign p (w.xor z)) k l h j=
        (((if (h:ZMod p)*l=c*k*j then (1:ℝ) else 0)-(p:ℝ)⁻¹:ℝ):ℂ):=by
      simp only [hurwitzCrossLongTest,ite_eq_left (And.intro hk (And.intro lj.symm jl)),
        hurwitzUnequalKernel,c,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast,
        apply_ite,Complex.ofReal_one,Complex.ofReal_zero]
    rw [id,Complex.norm_real,Real.norm_eq_abs,mul_comm j l]
    rfl
  dsimp only
  rw [eq]
  constructor
  · apply mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    split <;>rw [abs_le] <;>constructor <;>linarith
  · intro axis
    have hz:(h:ZMod p)*l=0:=by
      rcases axis with u|u
      · exact mul_eq_zero_of_left ((ZMod.natCast_eq_zero_iff ..).mpr u) _
      · exact mul_eq_zero_of_right _ ((ZMod.natCast_eq_zero_iff ..).mpr u)
    rw [ite_eq_right (fun u=>cn (u.symm.trans hz)),zero_sub,abs_neg,abs_of_nonneg inv]

set_option maxHeartbeats 850000 in
theorem hurwitz_cross_long_extend:
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (w z:Bool),
    ‖hurwitzCrossLongFrame p w z (hurwitzForwardRays p)-
      hurwitzCrossLongFrame p w z (hurwitzModularFrame p)‖≤C*(p:ℝ)^(-(1/14):ℝ):=by
  obtain ⟨C,c0,F⟩:=hurwitz_modular_tail_mass (ε:=1/4) (by norm_num)
  refine ⟨4*C^2,by positivity,?_⟩
  intro p _ w z
  let S:=hurwitzModularFrame p
  let T:=hurwitzForwardRays p
  let D:=C*sqrt p*(p:ℝ)^(1/4:ℝ)
  let A:=S.filter (fun u=>p∣u.1)
  let B:=S.filter (fun u=>p^2<u.1*u.2)
  let Y (a:(ℕ×ℕ)×(ℕ×ℕ)):=hurwitzModularNorm p w a.1*hurwitzModularNorm p z a.2
  let G (a:(ℕ×ℕ)×(ℕ×ℕ)):=‖hurwitzCrossLongTerm p w z a.1.2 a.2.1 a.1.1 a.2.2‖
  let U (R:Finset (ℕ×ℕ)):=R×ˢS ∪ S×ˢR
  have d0:0≤D:=by dsimp only [D];positivity
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have p1:1≤(p:ℝ):=by exact_mod_cast pp
  have m0:∀a,0≤Y a:=fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have g0:∀a,0≤G a:=fun _=>norm_nonneg _
  have st:T⊆S:=subframe p
  have diff {u:ℕ×ℕ} (us:u∈S) (ut:u∉T):u∈A ∨ u∈B:=by
    rw [show T=S.filter (fun v=>v.1*v.2≤p^2 ∧ ¬p∣v.1) from hurwitz_modular_forward_frame p,
      mem_filter] at ut
    by_cases e:p∣u.1
    · exact .inl (mem_filter.mpr ⟨us,e⟩)
    · exact .inr (mem_filter.mpr ⟨us,lt_of_not_ge (fun t=>ut ⟨us,t,e⟩)⟩)
  have cover:(S×ˢS) \ (T×ˢT)⊆U A ∪ U B:=by
    rintro ⟨u,v⟩ huv
    obtain ⟨s,t⟩:=mem_sdiff.mp huv
    obtain ⟨us,vs⟩:=mem_product.mp s
    simp only [U,mem_union,mem_product] at t ⊢
    by_cases ut:u∈T
    · rcases diff vs (fun h=>t ⟨ut,h⟩) with a|b
      · exact .inl (.inr ⟨us,a⟩)
      · exact .inr (.inr ⟨us,b⟩)
    · rcases diff us ut with a|b
      · exact .inl (.inl ⟨a,vs⟩)
      · exact .inr (.inl ⟨b,vs⟩)
  have all (b:Bool):(∑u∈S,hurwitzModularNorm p b u)≤D:=(F pp b).1
  have budget {R:Finset (ℕ×ℕ)} {L:ℝ} (lp:0≤L)
      (mass:∀b:Bool,(∑u∈R,hurwitzModularNorm p b u)≤L):
      (∑a∈U R,Y a)≤2*L*D:=by
    apply (union_sum _ _ Y m0).trans
    dsimp only [Y]
    rw [pair_factor,pair_factor]
    exact (add_le_add (mul_le_mul (mass w) (all z) (norm_pos ..) lp)
      (mul_le_mul (all w) (mass z) (norm_pos ..) d0)).trans_eq (by ring)
  have ba:(∑a∈U A,G a)≤2*(D/p)*D*(p:ℝ)⁻¹:=by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (budget (R:=A) (L:=D/p) (by positivity) (fun b=>(F pp b).2.1)) (by positivity))
    rw [sum_mul]
    apply sum_le_sum;intro a ha
    rcases mem_union.mp ha with u|u
    · obtain ⟨v,r⟩:=mem_product.mp u
      exact (frame_norm (mem_filter.mp v).1 r w z).2 (.inl (mem_filter.mp v).2)
    · obtain ⟨r,v⟩:=mem_product.mp u
      exact (frame_norm r (mem_filter.mp v).1 w z).2 (.inr (mem_filter.mp v).2)
  have bb:(∑a∈U B,G a)≤2*(D/(p:ℝ)^2)*D:=by
    apply le_trans _ (budget (R:=B) (L:=D/(p:ℝ)^2) (by positivity) (fun b=>(F pp b).2.2))
    apply sum_le_sum;intro a ha
    rcases mem_union.mp ha with u|u
    · obtain ⟨v,r⟩:=mem_product.mp u
      exact (frame_norm (mem_filter.mp v).1 r w z).1
    · obtain ⟨r,v⟩:=mem_product.mp u
      exact (frame_norm r (mem_filter.mp v).1 w z).1
  rw [norm_sub_rev,hurwitzCrossLongFrame,hurwitzCrossLongFrame,←sum_sdiff_eq_sub (product_subset_product st st)]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum_of_subset_of_nonneg cover (fun _ _ _=>g0 _)).trans
  apply (union_sum _ _ G g0).trans ((add_le_add ba bb).trans _)
  calc
    _ = 4*D^2/(p:ℝ)^2:=by ring
    _ = 4*C^2*(p:ℝ)^(-(1/2):ℝ):=by
      dsimp only [D]
      rw [mul_pow,mul_pow,sq_sqrt pr.le,←rpow_mul_natCast pr.le,
        show (-(1/2):ℝ)=(1/4)*(↑(2:ℕ):ℝ)-1 by norm_num,rpow_sub pr,rpow_one]
      field_simp
    _ ≤ _:=mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p1 (by norm_num)) (by positivity)

end YoungWu
end

-- CrossLongPhysical
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private sign_iff from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

set_option maxHeartbeats 850000 in
private def cut (p H:ℕ):Finset (ℕ×ℕ):=
  ((Ioc 0 H)×ˢ(Ioc 0 (p-1))).filter (fun v=>v.2<v.1 ∧ v.1.Coprime v.2)

set_option maxHeartbeats 850000 in
private theorem cut_grid (p H:ℕ) (w z:Bool):
    hurwitzCrossLongFrame p w z (cut p H)=hurwitzCrossLongGrid p w z H:=by
  rw [hurwitzCrossLongFrame,sum_product,hurwitzCrossLongGrid]
  simp only [cut,sum_filter,sum_product,ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl;intro k _
  rw [sum_comm]
  apply sum_congr rfl;intro l _
  apply sum_congr rfl;intro h _
  apply sum_congr rfl;intro j _
  simp only [hurwitzCrossLongTerm,hurwitzCrossPoint,@Nat.coprime_comm l j]
  split_ifs <;>simp <;>grind

set_option maxHeartbeats 850000 in
private theorem signed_point {p:ℕ} [Fact p.Prime] {h k l j:ℕ}
    (hu:(h,k)∈hurwitzForwardRays p) (hv:(l,j)∈hurwitzForwardRays p) (w z:Bool):
    (hurwitzCrossPoint p (w.xor z) k l h j:ℂ)=
      (if hurwitzSignedRayResidue p ((h,k),w)=hurwitzSignedRayResidue p ((j,l),z) then 1 else 0)-(p:ℂ)⁻¹:=by
  rw [hurwitz_modular_forward_frame] at hu hv
  obtain ⟨a,_,hu⟩:=mem_filter.mp hu
  obtain ⟨b,_⟩:=mem_filter.mp hv
  obtain ⟨_,_,kh,_,hk⟩:=hurwitz_modular_frame_mem.mp a
  obtain ⟨jp,jb,jl,_,lj⟩:=hurwitz_modular_frame_mem.mp b
  have hn:(h:ZMod p)≠0:=fun e=>hu ((ZMod.natCast_eq_zero_iff ..).mp e)
  have jn:(j:ZMod p)≠0:=fun e=>Nat.not_dvd_of_pos_of_lt jp jb ((ZMod.natCast_eq_zero_iff ..).mp e)
  have hit:hurwitzSignedRayResidue p ((h,k),w)=hurwitzSignedRayResidue p ((j,l),z) ↔
      (h:ZMod p)*l=(hurwitzModularSign p (w.xor z):ZMod p)*k*j:=by
    rw [sign_iff p w z hn jn,mul_comm (h:ZMod p)]
    cases w.xor z <;>simp [hurwitzModularSign]
  rw [hurwitz_cross_long_point _ kh,hurwitzCrossLongTest,
    ite_eq_left (And.intro hk (And.intro lj.symm jl)),hurwitzUnequalKernel]
  simp only [hit]

set_option maxHeartbeats 850000 in
private theorem physical_replacement:
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {S:Finset (ℕ×ℕ)},S⊆hurwitzForwardRays p → ∀w z:Bool,
      ‖hurwitzDistinctPhysicalDiscrepancy p (S×ˢS.image Prod.swap) w z (hurwitzSignedRayWeight p (p^2))-
        hurwitzCrossLongFrame p w z S‖≤C*(p:ℝ)^(-(1/14):ℝ):=by
  obtain ⟨C,c0,F⟩:=hurwitz_centered_mellin_replacement (B:=1/14) (by norm_num)
  refine ⟨C,c0,?_⟩
  intro p _ S sub w z
  let T:=S×ˢS.image Prod.swap
  have incl:T⊆hurwitzPhysicalOppositePairs p:=product_subset_product sub (image_mono Prod.swap sub)
  have rays:T⊆hurwitzRayPairs p (p^2):=fun _ h=>(hurwitz_physical_opposite_facts (incl h)).1
  have center:‖(p:ℂ)⁻¹‖≤1:=by
    rw [norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out:p.Prime).one_le)
  have true_eq:hurwitzDistinctPhysicalDiscrepancy p T w z (hurwitzSignedRayWeight p (p^2))=
      hurwitzCenteredPairSum p (p:ℂ)⁻¹ T w z (hurwitzSignedRayWeight p (p^2)):=by
    apply sum_congr rfl;intro a ha
    have ne:=(hurwitz_physical_opposite_facts (incl ha)).2.2.2
    simp only [and_iff_right ne,Complex.ofReal_sub,one_div,Complex.ofReal_inv,Complex.ofReal_natCast,
      apply_ite,Complex.ofReal_one,Complex.ofReal_zero]
  have mellin_eq:hurwitzCenteredPairSum p (p:ℂ)⁻¹ T w z (hurwitzMellinSignedRayWeight p)=
      hurwitzCrossLongFrame p w z S:=by
    unfold hurwitzCenteredPairSum T hurwitzCrossLongFrame
    rw [sum_product,sum_product]
    apply sum_congr rfl;intro u hu
    rw [sum_image (fun _ _ _ _ h=>Prod.swap_injective h)]
    apply sum_congr rfl;intro v hv
    obtain ⟨h,k⟩:=u;obtain ⟨l,j⟩:=v
    simp only [Prod.swap,hurwitzCrossLongTerm,signed_point (sub hu) (sub hv)]
    rfl
  rw [show S×ˢS.image Prod.swap=T from rfl,true_eq,←mellin_eq]
  exact F p T rays w z center

set_option maxHeartbeats 850000 in
theorem hurwitz_cross_long_physical:
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (w z:Bool),
    ‖hurwitzTrueOppositeMass p w z-
      ∑k∈Ioc 0 (p-1),∑l∈Ioc 0 (p-1),∑h∈Ioc 0 (p-1),∑j∈Ioc 0 (p-1),
        hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
          (hurwitzCrossPoint p (w.xor z) k l h j:ℂ)‖≤C*(p:ℝ)^(-(1/14):ℝ):=by
  obtain ⟨C,c0,c⟩:=physical_replacement
  obtain ⟨D,d0,d⟩:=hurwitz_cross_long_extend
  obtain ⟨E,e0,e⟩:=hurwitz_cross_long_grid
  refine ⟨C+(D+E),by positivity,?_⟩
  intro p _ w z
  have g:hurwitzCrossLongFrame p w z (hurwitzModularFrame p)=hurwitzCrossLongGrid p w z (p^2):=
    cut_grid p (p^2) w z
  rw [hurwitzTrueOppositeMass,dite_eq_left (Fact.out:p.Prime),add_mul,add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (hurwitzCrossLongFrame p w z (hurwitzForwardRays p)) _).trans
  apply add_le_add (c p (Subset.refl _) w z)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (hurwitzCrossLongFrame p w z (hurwitzModularFrame p)) _).trans
  apply add_le_add (d p w z)
  rw [g]
  exact e p w z

end YoungWu
end
