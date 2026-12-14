import Conjectures.Goldbach.FctCube10.OneData
import Conjectures.Goldbach.FctCube10.Class
import Conjectures.Goldbach.FctCube10.Norm

section
-- C10PlusOneTri
namespace FctCube10.PureCubic.Five.PlusOne
namespace Tri
noncomputable section
variable {R:Type} [CommRing R] [IsDomain R] {p a b : R} {n m:ℕ}
set_option maxHeartbeats 1200000 in
def Close (p:R) (n:ℕ) (a:R) : Prop := p^n ∣ a-1
set_option maxHeartbeats 1200000 in
def Exact (p:R) (n:ℕ) (a:R) : Prop := Close p n a ∧ ¬Close p (n+1) a
set_option maxHeartbeats 1200000 in
theorem exact_of_factor (hp:Prime p) (h:a-1=p^n*b) (hb:¬p∣b) : Exact p n a := by
  refine ⟨⟨b,h⟩,?_⟩
  unfold Close
  rw [h,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)]
  exact hb
set_option maxHeartbeats 1200000 in
theorem Close.le (ha:Close p n a) (h:m≤n) : Close p m a :=
  dvd_trans (pow_dvd_pow _ h) ha
set_option maxHeartbeats 1200000 in
theorem Close.mul (ha:Close p n a) (hb:Close p n b) : Close p n (a*b) := by
  unfold Close at *
  rw [show a*b-1=(a-1)+a*(b-1) by ring]
  exact dvd_add ha (dvd_mul_of_dvd_right hb _)
set_option maxHeartbeats 1200000 in
theorem Exact.mul (ha:Exact p n a) (hb:Close p (n+1) b) : Exact p n (a*b) := by
  refine ⟨ha.1.mul (hb.le (by omega)),fun h => ha.2 ?_⟩
  unfold Close at *
  rw [show a-1=(a*b-1)-a*(b-1) by ring]
  exact dvd_sub h (dvd_mul_of_dvd_right hb _)
set_option maxHeartbeats 1200000 in
theorem sq_step (hp:Prime p) (n:ℕ) (x:R) (h:p^(2*n+1)∣x^2) : p^(2*n+2)∣x^2 := by
  induction n generalizing x with
  | zero =>
    simp only [mul_zero,zero_add,pow_one] at *
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2
  | succ n ih =>
    obtain ⟨z,rfl⟩:=hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (by omega : 2*(n+1)+1≠0)) h)
    rw [show 2*(n+1)+1=2+(2*n+1) by omega,pow_add,mul_pow,
      mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at h
    rw [show 2*(n+1)+2=2+(2*n+2) by omega,pow_add,mul_pow]
    exact mul_dvd_mul_left _ (ih z h)
set_option maxHeartbeats 1200000 in
def Obstruct (p a:R) : Prop := ∀ x y:R, ¬p∣y → ¬p^10 ∣ a*y^2-x^2
set_option maxHeartbeats 1200000 in
theorem Exact.obstruct (ha:Exact p n a) (hp:Prime p) (h2:p^10∣2) (hn:Odd n) (hm:n<10) :
    Obstruct p a := by
  intro x y hy hh
  obtain ⟨k,rfl⟩:=hn
  obtain ⟨z,hz⟩:=ha.1
  have hh' : p^(2*k+2) ∣ (a-1)*y^2-(x-y)^2 := by
    rw [show (a-1)*y^2-(x-y)^2=(a*y^2-x^2)+2*(x*y-y^2) by ring]
    exact dvd_trans (pow_dvd_pow p (by omega : 2*k+2≤10))
      (dvd_add hh (dvd_mul_of_dvd_left h2 _))
  have hs : p^(2*k+1)∣(x-y)^2 := by
    rw [show (x-y)^2 = (a-1)*y^2-((a-1)*y^2-(x-y)^2) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ha.1 _)
      (dvd_trans (pow_dvd_pow _ (by omega : 2*k+1≤2*k+2)) hh')
  have hd := dvd_add hh' (sq_step hp k _ hs)
  rw [sub_add_cancel,hz,mul_assoc,show 2*k+2=2*k+1+1 by omega,pow_succ _ (2*k+1),
    mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at hd
  have h1 := (hp.dvd_or_dvd hd).resolve_right (fun h => hy (hp.dvd_of_dvd_pow h))
  apply ha.2
  unfold Close
  rw [hz,pow_succ]
  exact mul_dvd_mul_left _ h1
set_option maxHeartbeats 1200000 in
def pick (x:R) (b:Bool) : R := if b then x else 1
set_option maxHeartbeats 1200000 in
theorem Close.pick (ha:Close p n a) (b:Bool) : Close p n (pick a b) := by
  cases b
  · change p^n∣(1:R)-1; simp
  · exact ha
set_option maxHeartbeats 1200000 in
def row (a b c d e:R) (r s u v w:Bool) : R :=
  pick a r * (pick b s * (pick c u * (pick d v * pick e w)))
set_option maxHeartbeats 1200000 in
theorem triangular (hp:Prime p) (h2:p^10∣2) {a b c d e:R}
    (ha:Exact p 1 a) (hb:Exact p 3 b) (hc:Exact p 5 c) (hd:Exact p 7 d) (he:Exact p 9 e)
    {r s u v w:Bool} (hne:r || s || u || v || w) : Obstruct p (row a b c d e r s u v w) := by
  have he' := he.1.pick w
  have hd' := (hd.1.pick v).mul (he'.le (by decide))
  have hc' := (hc.1.pick u).mul (hd'.le (by decide))
  have hb' := (hb.1.pick s).mul (hc'.le (by decide))
  cases r
  · cases s
    · cases u
      · cases v
        · cases w
          · contradiction
          · simpa [row,pick] using he.obstruct hp h2 (by decide) (by decide)
        · simpa [row,pick] using (hd.mul (he'.le (by decide))).obstruct hp h2 (by decide) (by decide)
      · simpa [row,pick] using (hc.mul (hd'.le (by decide))).obstruct hp h2 (by decide) (by decide)
    · simpa [row,pick] using (hb.mul (hc'.le (by decide))).obstruct hp h2 (by decide) (by decide)
  · exact (ha.mul (hb'.le (by decide))).obstruct hp h2 (by decide) (by decide)
end
end Tri
end FctCube10.PureCubic.Five.PlusOne
end
section
-- C10PlusOneObstruction
namespace FctCube10.PureCubic.Five.PlusOne.Halve
open NumberField IsDedekindDomain WithZero
noncomputable section
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7500 in
theorem at_of_exact {n:ℕ} {z:𝓞 L} (hz:Tri.Exact pi n z) : At ((z:L)-1) n := by
  obtain ⟨⟨w,hw⟩,h'⟩ := hz
  have hw0 : ¬pi∣w := by
    intro h
    apply h'
    rw [Tri.Close,hw,pow_succ]
    exact mul_dvd_mul_left _ h
  have hw1 : w∉place.asIdeal := by rw [place_def,Ideal.mem_span_singleton];exact hw0
  have hw2 : w≠0 := by intro h;apply hw0;rw [h];simp
  have hw3 : At (w:L) 0 := by
    refine ⟨by exact_mod_cast hw2,?_⟩
    change -log (place.valuation L (algebraMap (𝓞 L) L w))=0
    rw [place.valuation_of_algebraMap,place.intValuation_eq_one_iff.mpr hw1,log_one,neg_zero]
  have he : (z:L)-1=P^n*(w:L) := by
    change algebraMap (𝓞 L) L z-1=algebraMap (𝓞 L) L pi ^ n*algebraMap (𝓞 L) L w
    rw [←map_one (algebraMap (𝓞 L) L),←map_sub,hw,map_mul,map_pow]
  rw [he]
  simpa using (atP.pow n).mul hw3
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7500 in
theorem tri_obstruction {z:𝓞 L} {n:ℕ} (hn:Odd n) (hm:n<22)
    (hz:Tri.Exact pi n z) (u a:Lˣ) (ha:(u:L)=(z:L)*(a:L)^2)
    (hd:(u:L)-1=0 ∨ 22≤v ((u:L)-1)) : False := by
  have hu : Ge ((u:L)-1) 22 := hd
  have hu0 : At (u:L) 0 := by simpa using at1.add hu (by decide)
  have hh := ((at_of_exact hz).sub hu (by omega)).div hu0
  rw [sub_zero,show ((z:L)-1-((u:L)-1))/(u:L)=(z:L)/(u:L)-1^2 by
    have := u.ne_zero; field_simp;ring] at hh
  have hn' : Odd (n:ℤ) := by exact_mod_cast hn
  apply no_nearby at1 hh hn' (by omega)
  refine ⟨(a:L)⁻¹,?_⟩
  rw [div_eq_iff u.ne_zero,ha,←pow_two,inv_pow]
  have := a.ne_zero
  field_simp
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end
section
-- C10PMuCard
open NumberField Module IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open FctCube10.PureCubic FctCube10.PureCubic.Five
namespace FctCube10.PureCubic.Five.PlusOne.Halve
noncomputable section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem card512 {E : Type} [Field E] [NumberField E] [IsPrincipalIdealRing (𝓞 E)]
    (hu : Nat.card (Units.ModPow (𝓞 E) 2)=256)
    (q:HeightOneSpectrum (𝓞 E)) :
    Finite (selmerGroup (R:=𝓞 E) (K:=E) (S:={q}) (n:=2)) ∧
    Nat.card (selmerGroup (R:=𝓞 E) (K:=E) (S:={q}) (n:=2)) ≤ 512 := by
  classical
  let S := selmerGroup (R:=𝓞 E) (K:=E) (S:={q}) (n:=2)
  let F := Multiplicative (ZMod 2)
  let w : S → F := fun x => q.valuationOfNeZeroMod 2 x.val
  let r : F → S := fun y => if h:∃x:S, w x=y then h.choose else 1
  have hr (x:S) : w (r (w x))=w x := by
    unfold r
    rw [dite_eq_left (show ∃y:S,w y=w x from ⟨x,rfl⟩)]
    exact (show ∃y:S,w y=w x from ⟨x,rfl⟩).choose_spec
  let U := Units.ModPow.map (algebraMap (𝓞 E) E : (𝓞 E) →* E) 2
  have ex (x:S) : ∃ z:Units.ModPow (𝓞 E) 2, U z=x.val/(r (w x)).val := by
    change x.val/(r (w x)).val ∈ U.range
    rw [show U.range =_ from (FctCube10.PCheck.even_range E).symm]
    intro p _
    rw [map_div]
    by_cases h:p=q
    · subst p;exact div_eq_one.mpr (hr x).symm
    · have h' : p∉({q}:Set (HeightOneSpectrum (𝓞 E))) := by simpa using h
      rw [x.property p h',(r (w x)).property p h',div_one]
  choose g hg using ex
  let i : S → F × Units.ModPow (𝓞 E) 2 := fun x => (w x,g x)
  have hi : Function.Injective i := by
    intro x y e
    have hw : w x=w y := congrArg Prod.fst e
    have hz : g x=g y := congrArg Prod.snd e
    have eq := congrArg U hz
    rw [hg,hg,hw] at eq
    exact Subtype.ext (div_left_inj.mp eq)
  let _ : Finite (Units.ModPow (𝓞 E) 2) := Nat.finite_of_card_ne_zero (by omega)
  have hF : Nat.card F=2 := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2),
      Nat.card_eq_fintype_card,ZMod.card]
  refine ⟨Finite.of_injective i hi,(Nat.card_le_card_of_injective i hi).trans_eq ?_⟩
  rw [Nat.card_prod,hu,hF]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem selmer_card [IsPrincipalIdealRing (𝓞 L)] (q:HeightOneSpectrum (𝓞 L)) :
    Finite (selmerGroup (R:=𝓞 L) (K:=L) (S:={q}) (n:=2)) ∧
    Nat.card (selmerGroup (R:=𝓞 L) (K:=L) (S:={q}) (n:=2)) ≤ 512 :=
  card512 (FctCube10.PCheck.unit_classes_card (s:=1) (plus:=true)
    (AlgEquiv.refl (R:=K) (A₁:=L)) rfl) q
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end
section
-- C10PSpanning
open NumberField IsDedekindDomain WithZero
open FctCube10.PureCubic FctCube10.PureCubic.Five
namespace FctCube10.PCheck.Sm.Ladder
noncomputable section
variable {L:Type} [Field L] [NumberField L] {p u:𝓞 L}
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 7500 in
set_option synthInstance.maxSize 2048 in
abbrev Near (q:HeightOneSpectrum (𝓞 L)) :=
  selmerGroup (R:=𝓞 L) (K:=L) (S:={q}) (n:=2)
variable (q:HeightOneSpectrum (𝓞 L)) {n:ℕ}
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 7500 in
set_option synthInstance.maxSize 2048 in
private theorem plain [IsPrincipalIdealRing (𝓞 L)] (hn:n<9) (hz:Lead p n u)
    (hu:IsUnit u) : ∃c:Classes L,c∈Near q ∧ Depth p n c := by
  let b:=Units.map (algebraMap (𝓞 L) L : (𝓞 L) →* L) hu.unit
  refine ⟨(b:Classes L),?_,hn,u,hz,b,rfl,rfl⟩
  apply selmerGroup.monotone (Set.empty_subset _)
  rw [even_range]
  exact ⟨(hu.unit:Units.ModPow (𝓞 L) 2),rfl⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 7500 in
set_option synthInstance.maxSize 2048 in
private theorem quart (hn:n<9) (hz:Lead p n u) (hq:Ideal.span {u}=q.asIdeal) :
    ∃c:Classes L,c∈Near q ∧ Depth p n c := by
  have hu : u ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (hq.trans_ne q.ne_bot)
  have hu' : (u:L) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 L) L) RingOfIntegers.coe_injective).mpr hu
  let b:=Units.mk0 (u:L) hu'
  refine ⟨(b:Classes L),?_,hn,u,hz,b,rfl,rfl⟩
  intro x he
  rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
      HeightOneSpectrum.valuationOfNeZero_eq_one_of_span_eq hq (show (b:L)=(u:L) from rfl)
        (by simpa using he)]
  exact dvd_zero _
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 7500 in
set_option synthInstance.maxSize 2048 in
theorem packing [IsPrincipalIdealRing (𝓞 L)] {a:𝓞 L} (ha:a^3=2) (hx:p^5=a-a^2) (hp:Prime p)
    (hq:Ideal.span {qu a p}=q.asIdeal) : Pack p (Near q) 0 512 := by
  have hu0:=unit0 ha hx
  have hu1:=unit1 ha hx
  have hu2:=unit2 ha hx
  have hu3:=unit3 ha hx
  have hu4:=unit4 ha hx
  have hu5:=unit5 ha hx
  have hu6:=unit6 ha hx
  obtain ⟨c0,h0,d0⟩:=plain q (n:=0) (by decide) (ld0 ha hx hp) hu3
  obtain ⟨c1,h1,d1⟩:=plain q (n:=1) (by decide) (ld1 ha hx hp) hu2
  obtain ⟨c2,h2,d2⟩:=plain q (n:=2) (by decide) (ld2 ha hx hp) hu0
  obtain ⟨c3,h3,d3⟩:=plain q (n:=3) (by decide) (ld3 ha hx hp) ((hu5.mul hu2).mul hu3)
  obtain ⟨c4,h4,d4⟩:=plain q (n:=4) (by decide) (ld4 ha hx hp) hu1
  obtain ⟨c5,h5,d5⟩:=plain q (n:=5) (by decide) (new5 ha hx hp) (hu2.mul hu4)
  obtain ⟨c6,h6,d6⟩:=quart q (n:=6) (by decide) (new6 ha hx hp)
    ((Ideal.span_singleton_mul_left_unit (hu2.mul hu4) _).trans hq)
  obtain ⟨c7,h7,d7⟩:=plain q (n:=7) (by decide) (ld7 ha hx hp) isUnit_one.neg
  obtain ⟨c8,h8,d8⟩:=plain q (n:=8) (by decide) (new8 ha hx hp) (((hu0.mul hu4).mul hu5).mul hu6)
  have a8:=(pack_one p (Near q)).step hp h8 d8 (by decide)
  have a7:=a8.step hp h7 d7 (by decide)
  have a6:=a7.step hp h6 d6 (by decide)
  have a5:=a6.step hp h5 d5 (by decide)
  have a4:=a5.step hp h4 d4 (by decide)
  have a3:=a4.step hp h3 d3 (by decide)
  have a2:=a3.step hp h2 d2 (by decide)
  have a1:=a2.step hp h1 d1 (by decide)
  exact a1.step hp h0 d0 (by decide)
variable [Algebra K L]
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 7500 in
set_option synthInstance.maxSize 2048 in
theorem q_span : quartIdeal false p =
    Ideal.span {qu (algebraMap (𝓞 K) (𝓞 L) A) p} := by
  have hm (a b:ℕ):Nat.mod a b=a % b:=rfl
  have hd (a b:ℕ):Nat.div a b=a/b:=rfl
  rw [quartIdeal]
  congr 2
  norm_num [elt,tri,quartCode,hm,hd,qu]
  ring
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 7500 in
set_option synthInstance.maxSize 2048 in
theorem trivial18_aux [IsPrincipalIdealRing (𝓞 L)] (e:AdjoinRoot (f (-2)) ≃ₐ[K] L)
    (hx:p^5=algebraMap (𝓞 K) (𝓞 L) (twist false))
    {w:Valuation L ℤᵐ⁰} (hs:Local18 p w)
    (u:Lˣ) (h:(u:Classes L)∈(μ e).range)
    (hd:High w 18 ((u:L)-1)) : (u:Classes L)=1 := by
  have deg:=FctCube10.Ramification.ext_degree e
  obtain ⟨q,hq,h3,h4⟩:=quart_place p hx deg
  obtain ⟨hf,hn⟩:=PlusOne.Halve.card512 (unit_classes_card (plus:=false) e rfl) q
  let a:=algebraMap (𝓞 K) (𝓞 L) A
  have ha : a^3=2 := by rw [show a=algebraMap (𝓞 K) (𝓞 L) A from rfl,←map_pow,
    sub_eq_zero.mp A_relation,map_ofNat]
  have hx' : p^5=a-a^2 := by rw [hx];simp [twist,a]
  refine (packing q ha hx' hs.hp (hq.trans q_span).symm).unique hs hf hn u ?_ hd
  exact only_quartic (plus:=false) e rfl p hx deg q hq h3 h4 h
end
end FctCube10.PCheck.Sm.Ladder
end
section
-- C10PlusOneMatrix
namespace FctCube10.PureCubic.Five.PlusOne
namespace Tri
noncomputable section
variable {R:Type} [CommRing R] [IsDomain R] {p t:R}
set_option maxHeartbeats 2200000 in
private theorem unit_of_inv {x y:R} (h:x*y=1) : IsUnit x :=
  ⟨⟨x,y,h,by rw [mul_comm,h]⟩,rfl⟩
set_option maxHeartbeats 2200000 in
private theorem mod_p (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    let ρ := Ideal.Quotient.mk (Ideal.span ({p}:Set R))
    ρ p=0 ∧ ρ t=0 ∧ ρ 2=0 ∧ ∀ z:R, ρ z=1 → ¬p∣z := by
  intro ρ
  have hi : (Ideal.span ({p}:Set R)).IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
  have he : ρ p=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p)
  have ht' : ρ t=0 := by rw [wt hp ht,map_mul,map_pow,he,zero_pow (by decide : 5≠0),zero_mul]
  have h2 : ρ 2=0 := by rw [←ht,map_pow,ht',zero_pow (by decide : 3≠0)]
  refine ⟨he,ht',h2,?_⟩
  intro z hz hd
  exact one_ne_zero (hz.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)))
set_option maxHeartbeats 2200000 in
theorem u1_exact (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    Exact p 1 (eta p t) := by
  refine exact_of_factor hpr (b:=etaTail p t) (by rw [pow_one];exact eta_depth p t) ?_
  obtain ⟨h1,h2,_,h3⟩:=mod_p hpr hp ht
  apply h3
  simp [etaTail,h1,h2]
set_option maxHeartbeats 2200000 in
theorem u5_exact (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    Exact p 5 (1-t) := by
  refine exact_of_factor hpr (b:=-(invE t)^2) ?_ ?_
  · rw [mul_neg,←wt hp ht];ring
  · have hu : IsUnit (invE t) := unit_of_inv (by rw [mul_comm,E_inv ht] : invE t*(1-t)=1)
    exact fun h => hpr.not_unit (isUnit_of_dvd_unit h (hu.pow 2).neg)
set_option maxHeartbeats 2200000 in
def u3 (p t:R) := p^4*(t^2 + t) + p^3*(t^2 + 2*t + 1) - p^2*t^2 + p*(2 - t) + t^2 - 3*t + 1
set_option maxHeartbeats 2200000 in
def inv3 (p t:R) := p^4*(t^2 + 2*t + 2) + p^3*(2*t + 1) + 2*p^2*t^2 + p*t^2 - 2*t^2 - t + 5
set_option maxHeartbeats 2200000 in
def tail3 (p t:R) := p^4*(-4*t^2 - 5*t - 6) + p^3*(2*t^2 + 2*t + 3) + p^2*(-5*t^2 - 7*t - 9) + p*(t^2 + t) + t^2 + 2*t + 1
set_option maxHeartbeats 2200000 in
theorem u3_mul (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    u3 p t * inv3 p t = 1 := by
  unfold u3 inv3
  linear_combination (p^3*(t^4 + 3*t^3 + 4*t^2 + 2*t) + p^2*(t^4 + 6*t^3 + 10*t^2 + 7*t + 2) + p*(t^4 + 2*t^3 + 3*t^2 + 4*t + 1) + 3*t^4 + 2*t^3 + t^2 + 2*t + 4)*hp +
    (p^4*(-2*t - 2) + p^3*(t^4 + t^3 - t^2 - 4*t - 3) + p^2*(t^4 + 4*t^3 - t^2 - t) + p*(t^4 + 3*t - 5) + 3*t^4 - 4*t^3 + 6*t - 2)*ht
set_option maxHeartbeats 2200000 in
theorem u3_depth (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    u3 p t - 1 = p^3 * tail3 p t := by
  unfold u3 tail3
  linear_combination (p^2*(4*t^2 + 5*t + 6) + p*(-2*t^2 - 2*t - 3) + 5*t^2 + 7*t + 9)*hp +
    (p^2*(4*t^2 - 3*t) + p*(-2*t^2 + 2*t - 1) + 5*t^2 - 3*t)*ht
set_option maxHeartbeats 2200000 in
theorem u3_exact (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    Exact p 3 (u3 p t) := by
  refine exact_of_factor hpr (u3_depth hp ht) ?_
  obtain ⟨h1,h2,h4,h3⟩:=mod_p hpr hp ht
  apply h3
  rw [map_ofNat] at h4
  simp only [tail3,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_one,h1,h2,
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,neg_zero]
set_option maxHeartbeats 2200000 in
def u7 (p t:R) := p^4*(-3*t^2 + t + 8) + p^3*(6 - 7*t^2) + p^2*(-9*t^2 + 3*t + 8) + p*(-12*t^2 + 8*t + 10) - 16*t^2 + 14*t + 9
set_option maxHeartbeats 2200000 in
def inv7 (p t:R) := p^4*(16*t^2 + t - 20) + p^3*(-21*t^2 + 22*t + 8) + p^2*(13*t^2 - 39*t + 28) + p*(16*t^2 + 34*t - 66) - 54*t^2 + 10*t + 73
set_option maxHeartbeats 2200000 in
def tail7 (p t:R) := p^4*(30*t^2 + 37*t + 48) + p^3*(7*t^2 + 8*t + 12) + p^2*(11*t^2 + 13*t + 19) + p*(-13*t^2 - 17*t - 18) - 7*t^2 - 9*t - 7
set_option maxHeartbeats 2200000 in
theorem u7_mul (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    u7 p t * inv7 p t = 1 := by
  unfold u7 inv7
  linear_combination (p^3*(-48*t^4 + 13*t^3 + 189*t^2 - 12*t - 160) + p^2*(-49*t^4 - 94*t^3 + 66*t^2 + 190*t - 56) + p*(-36*t^4 + 15*t^3 + 110*t^2 - 204*t + 112) - 142*t^4 + 42*t^3 + 476*t^2 + 22*t - 496)*hp +
    (p^4*(-71*t - 156) + p^3*(-48*t^4 + 109*t^3 + 115*t^2 - 59*t - 131) + p^2*(-49*t^4 + 4*t^3 + 205*t^2 - 48*t - 88) + p*(-36*t^4 + 87*t^3 + 44*t^2 - 89*t - 68) - 142*t^4 + 326*t^3 + 250*t^2 - 308*t - 328)*ht
set_option maxHeartbeats 2200000 in
theorem u7_depth (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    u7 p t - 1 = p^7 * tail7 p t := by
  unfold u7 tail7
  linear_combination (p^6*(-30*t^2 - 37*t - 48) + p^5*(-7*t^2 - 8*t - 12) + p^4*(-11*t^2 - 13*t - 19) + p^3*(13*t^2 + 17*t + 18) + p^2*(7*t^2 + 9*t + 7) + p*(-30*t^5 + 23*t^4 - 4*t^3 + 59*t^2 - 48*t) - 7*t^5 + 6*t^4 - 3*t^3 + 16*t^2 - 12*t)*hp +
    (p^4*(-11*t^2 + 9*t - 4) + p^3*(13*t^2 - 9*t - 3) + p^2*(7*t^2 - 5*t - 4) + p*(-30*t^5 + 83*t^4 - 80*t^3 + 30*t^2 - 4*t - 5) - 7*t^5 + 20*t^4 - 22*t^3 + 14*t^2 - 7*t - 4)*ht
set_option maxHeartbeats 2200000 in
theorem u7_exact (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    Exact p 7 (u7 p t) := by
  refine exact_of_factor hpr (u7_depth hp ht) ?_
  obtain ⟨h1,h2,h4,h3⟩:=mod_p hpr hp ht
  apply h3
  rw [map_ofNat] at h4
  simp only [tail7,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_one,h1,h2,
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,neg_zero]
  <;> linear_combination (-4)*h4
set_option maxHeartbeats 2200000 in
def u9 (p t:R) := p^4*(-198*t^2 + 219*t + 38) + p^3*(-91*t^2 - 146*t + 328) + p^2*(-14*t^2 - 330*t + 438) + p*(540*t^2 - 358*t - 406) + 277*t^2 + 136*t - 611
set_option maxHeartbeats 2200000 in
def inv9 (p t:R) := p^4*(-8*t^2 + 17*t - 98) + p^3*(175*t^2 + 98*t + 142) + p^2*(4*t^2 - 90*t + 118) + p*(-94*t^2 + 78*t + 146) - 25*t^2 + 218*t - 143
set_option maxHeartbeats 2200000 in
def tail9 (p t:R) := p^4*(-3*t^2 - 22*t - 23) + p^3*(13*t^2 - 5*t - 14) + p^2*(-t^2 + 33*t - 20) + p*(-42*t^2 - 16*t - 43) - 40*t^2 + 59
set_option maxHeartbeats 2200000 in
theorem u9_mul (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    u9 p t * inv9 p t = 1 := by
  unfold u9 inv9
  linear_combination (p^3*(1584*t^4 - 5118*t^3 + 22823*t^2 - 20816*t - 3724) + p^2*(-33922*t^4 + 18542*t^3 + 3808*t^2 + 54706*t - 26748) + p*(-16605*t^4 - 13370*t^3 - 20494*t^2 + 73620*t + 8136) + 11478*t^4 - 75502*t^3 - 25120*t^2 + 12436*t + 146236)*hp +
    (p^4*(105732*t - 48182) + p^3*(1584*t^4 - 8286*t^3 + 34643*t^2 - 14186*t + 58813) + p^2*(-33922*t^4 + 86386*t^3 - 67198*t^2 - 51514*t + 97004) + p*(-16605*t^4 + 19840*t^3 - 10359*t^2 + 28490*t + 15574) + 11478*t^4 - 98458*t^3 + 137362*t^2 + 3205*t - 43686)*ht
set_option maxHeartbeats 2200000 in
theorem u9_depth (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    u9 p t - 1 = p^9 * tail9 p t := by
  unfold u9 tail9
  linear_combination (p^8*(3*t^2 + 22*t + 23) + p^7*(-13*t^2 + 5*t + 14) + p^6*(t^2 - 33*t + 20) + p^5*(42*t^2 + 16*t + 43) + p^4*(40*t^2 - 59) + p^3*(3*t^5 + 16*t^4 - 18*t^3 - 24*t^2 + 23*t) + p^2*(-13*t^5 + 31*t^4 - 9*t^3 - 23*t^2 + 14*t) + p*(t^5 - 35*t^4 + 87*t^3 - 73*t^2 + 20*t) + 42*t^5 - 68*t^4 + 53*t^3 - 70*t^2 + 43*t)*hp +
    (p^4*(40*t^2 - 80*t - 19) + p^3*(3*t^5 + 10*t^4 - 47*t^3 + 34*t^2 + 73*t - 164) + p^2*(-13*t^5 + 57*t^4 - 84*t^3 + 165*t - 219) + p*(t^5 - 37*t^4 + 158*t^3 - 280*t^2 + 179*t + 203) + 42*t^5 - 152*t^4 + 231*t^3 - 160*t^2 - 68*t + 306)*ht
set_option maxHeartbeats 2200000 in
theorem u9_exact (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    Exact p 9 (u9 p t) := by
  refine exact_of_factor hpr (u9_depth hp ht) ?_
  obtain ⟨h1,h2,h4,h3⟩:=mod_p hpr hp ht
  apply h3
  rw [map_ofNat] at h4
  simp only [tail9,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_one,h1,h2,
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,neg_zero]
  <;> linear_combination (29)*h4
set_option maxHeartbeats 2200000 in
theorem generators (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    IsUnit (eta p t) ∧ IsUnit (u3 p t) ∧ IsUnit (1-t) ∧ IsUnit (u7 p t) ∧ IsUnit (u9 p t) := by
  exact ⟨eta_unit p t hp ht, unit_of_inv (u3_mul hp ht),
    unit_of_inv (E_inv ht), unit_of_inv (u7_mul hp ht),
    unit_of_inv (u9_mul hp ht)⟩
set_option maxHeartbeats 2200000 in
theorem unit_matrix (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2)
    {r s u v w:Bool} (hne:r || s || u || v || w) :
    Obstruct p (row (eta p t) (u3 p t) (1-t) (u7 p t) (u9 p t) r s u v w) := by
  have h2 : p^10∣2 := dvd_trans (pow_dvd_pow _ (by decide : 10≤15)) ⟨_,wt2 hp ht⟩
  exact triangular hpr h2 (u1_exact hpr hp ht) (u3_exact hpr hp ht) (u5_exact hpr hp ht)
    (u7_exact hpr hp ht) (u9_exact hpr hp ht) hne
end
end Tri
end FctCube10.PureCubic.Five.PlusOne
end
section
-- C10PlusOneHigh
namespace FctCube10.PureCubic.Five.PlusOne
namespace Tri
noncomputable section
variable {R:Type} [CommRing R] [IsDomain R] {p t:R}
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
private theorem high_unit_of_inv {x y:R} (h:x*y=1) : IsUnit x :=
  ⟨⟨x,y,h,by rw [mul_comm,h]⟩,rfl⟩
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
private theorem high_mod_p (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    let ρ := Ideal.Quotient.mk (Ideal.span ({p}:Set R))
    ρ p=0 ∧ ρ t=0 ∧ ρ 2=0 ∧ ∀ z:R, ρ z=1 → ¬p∣z := by
  intro ρ
  have hi : (Ideal.span ({p}:Set R)).IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
  have he : ρ p=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p)
  have ht' : ρ t=0 := by rw [wt hp ht,map_mul,map_pow,he,zero_pow (by decide : 5≠0),zero_mul]
  have h2 : ρ 2=0 := by rw [←ht,map_pow,ht',zero_pow (by decide : 3≠0)]
  refine ⟨he,ht',h2,?_⟩
  intro z hz hd
  exact one_ne_zero (hz.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)))
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
theorem u15_exact (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    Exact p 15 (-1:R) := by
  refine exact_of_factor hpr (b:=-(invE t)^6) ?_ ?_
  · rw [mul_neg,←wt2 hp ht];ring
  · have hu : IsUnit (invE t) := high_unit_of_inv (by rw [mul_comm,E_inv ht] : invE t*(1-t)=1)
    exact fun h => hpr.not_unit (isUnit_of_dvd_unit h (hu.pow 6).neg)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
def u11 (p t:R) := p^4*(35*t^2 + 42*t + 57) + p^3*(-22*t^2 - 29*t - 32) + p^2*(7*t^2 + 8*t + 16) + p*(-t^2 - 3*t + 4) - 5*t^2 - 6*t + 3
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
def adj11 (p t:R) := p^3 + p^2 - 2*t^2 + t + 3
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
def tail11 (p t:R) := p^4*(-9872*t^2 - 12446*t - 15674) + p^3*(8103*t^2 + 10198*t + 12860) + p^2*(-4410*t^2 - 5569*t - 7000) + p*(1297*t^2 + 1618*t + 2065) + 342*t^2 + 412*t + 555
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
def inv11 (p t:R) := p^4*(24*t^2 + 26*t + 57) + p^3*(18*t^2 + 34*t + 6) + p^2*(17*t^2 - 6*t + 28) + p*(-15*t^2 + 39*t + 4) + 31*t^2 - 24*t - 1
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
theorem u11_unit (hp:p^5=t*(1-t)^2) (ht:t^3=2) : IsUnit (u11 p t) := by
  refine high_unit_of_inv (y:=inv11 p t) ?_
  unfold u11 inv11
  linear_combination (p^3*(840*t^4 + 1918*t^3 + 4455*t^2 + 3876*t + 3249) + p^2*(102*t^4 + 678*t^3 - 112*t^2 - 295*t - 1482) + p*(367*t^4 - 392*t^3 + 994*t^2 + 444*t + 2316) - 797*t^4 + 658*t^3 + 500*t^2 + 2296*t - 344)*hp +
    (p^4*(1396*t - 229) + p^3*(840*t^4 + 238*t^3 + 1459*t^2 - 2330*t - 113) + p^2*(102*t^4 + 474*t^3 - 1366*t^2 + 958*t - 42) + p*(367*t^4 - 1126*t^3 + 2145*t^2 - 1158*t - 4) - 797*t^4 + 2252*t^3 - 1613*t^2 + 205*t + 2)*ht
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
theorem u11_depth (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    u11 p t * adj11 p t ^ 2 - 1 = p^11 * tail11 p t := by
  unfold u11 adj11 tail11
  linear_combination (p^10*(9872*t^2 + 12446*t + 15674) + p^9*(-8103*t^2 - 10198*t - 12860) + p^8*(4410*t^2 + 5569*t + 7000) + p^7*(-1297*t^2 - 1618*t - 2065) + p^6*(-342*t^2 - 412*t - 555) + p^5*(9872*t^5 - 7298*t^4 + 654*t^3 - 18867*t^2 + 15716*t + 57) + p^4*(-8103*t^5 + 6008*t^4 - 567*t^3 + 15570*t^2 - 12805*t + 82) + p^3*(4410*t^5 - 3251*t^4 + 272*t^3 - 8433*t^2 + 6992*t + 9) + p^2*(-1297*t^5 + 836*t^4 - 224*t^3 + 2569*t^2 - 1715*t + 346) + p*(-342*t^5 + 220*t^4 - 99*t^3 + 702*t^2 - 431*t + 177) + 9872*t^8 - 27042*t^7 + 25122*t^6 - 27473*t^5 + 54164*t^4 - 50188*t^3 + 15523*t^2 - 116*t - 86)*hp +
    (p^4*(-8103*t^5 + 22214*t^4 - 20546*t^3 + 6534*t^2 - 433*t - 318) + p^3*(4410*t^5 - 12071*t^4 + 11096*t^3 - 3436*t^2 + 242*t + 123) + p^2*(-1297*t^5 + 3430*t^4 - 3165*t^3 + 1263*t^2 - 242*t - 81) + p*(-342*t^5 + 904*t^4 - 885*t^3 + 428*t^2 - 87*t - 18) + 9872*t^8 - 46786*t^7 + 89078*t^6 - 85015*t^5 + 40660*t^4 - 7853*t^3 + 29*t^2 + 61*t - 13)*ht
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
theorem u11_exact (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    Exact p 11 (u11 p t * adj11 p t ^ 2) := by
  refine exact_of_factor hpr (u11_depth hp ht) ?_
  obtain ⟨h1,h2,h4,h3⟩:=high_mod_p hpr hp ht
  apply h3
  rw [map_ofNat] at h4
  simp only [tail11,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_one,h1,h2,
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,neg_zero]
  linear_combination (277)*h4
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
def u17 (p t:R) := p^4*(-3*t^2 - 6*t - 7) + p^3*(20*t^2 + 23*t + 30) + p^2*(-16*t^2 - 24*t - 27) + p*(12*t^2 + 10*t + 16) - 2*t^2 - 8*t - 3
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
def adj17 (p t:R) := p^3 + p + 1
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
def tail17 (p t:R) := p^4*(53958*t^2 + 67983*t + 85653) + p^3*(-75674*t^2 - 95343*t - 120125) + p^2*(51076*t^2 + 64352*t + 81078) + p*(-23743*t^2 - 29914*t - 37690) + 4296*t^2 + 5413*t + 6819
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
def inv17 (p t:R) := p^4*(34*t^2 + 42*t + 52) + p^3*(18*t^2 + 24*t + 26) + p^2*(10*t^2 + 16*t + 19) + p*(6*t^2 + 11*t + 16) + 6*t^2 + 2*t + 13
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
theorem u17_unit (hp:p^5=t*(1-t)^2) (ht:t^3=2) : IsUnit (u17 p t) := by
  refine high_unit_of_inv (y:=inv17 p t) ?_
  unfold u17 inv17
  linear_combination (p^3*(-102*t^4 - 330*t^3 - 646*t^2 - 606*t - 364) + p^2*(626*t^4 + 1442*t^3 + 2678*t^2 + 2132*t + 1378) + p*(-214*t^4 - 702*t^3 - 1369*t^2 - 1290*t - 757) + 302*t^4 + 509*t^3 + 1002*t^2 + 664*t + 588)*hp +
    (p^4*(90*t - 68) + p^3*(-102*t^4 - 126*t^3 - 88*t^2 + 260*t - 92) + p^2*(626*t^4 + 190*t^3 + 420*t^2 - 574*t + 76) + p*(-214*t^4 - 274*t^3 - 179*t^2 + 378*t - 80) + 302*t^4 - 95*t^3 + 286*t^2 - 239*t + 20)*ht
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
theorem u17_depth (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    u17 p t * adj17 p t ^ 2 - 1 = p^17 * tail17 p t := by
  unfold u17 adj17 tail17
  linear_combination (p^16*(-53958*t^2 - 67983*t - 85653) + p^15*(75674*t^2 + 95343*t + 120125) + p^14*(-51076*t^2 - 64352*t - 81078) + p^13*(23743*t^2 + 29914*t + 37690) + p^12*(-4296*t^2 - 5413*t - 6819) + p^11*(-53958*t^5 + 39933*t^4 - 3645*t^3 + 103323*t^2 - 85653*t) + p^10*(75674*t^5 - 56005*t^4 + 5113*t^3 - 144907*t^2 + 120125*t) + p^9*(-51076*t^5 + 37800*t^4 - 3450*t^3 + 97804*t^2 - 81078*t) + p^8*(23743*t^5 - 17572*t^4 + 1605*t^3 - 45466*t^2 + 37690*t) + p^7*(-4296*t^5 + 3179*t^4 - 289*t^3 + 8225*t^2 - 6819*t) + p^6*(-53958*t^8 + 147849*t^7 - 137469*t^6 + 150546*t^5 - 295944*t^4 + 274629*t^3 - 85653*t^2) + p^5*(75674*t^8 - 207353*t^7 + 192797*t^6 - 211138*t^5 + 415052*t^4 - 385157*t^3 + 120122*t^2 - 6*t - 7) + p^4*(-51076*t^8 + 139952*t^7 - 130126*t^6 + 142504*t^5 - 280136*t^4 + 259960*t^3 - 81058*t^2 + 23*t + 30) + p^3*(23743*t^8 - 65058*t^7 + 60492*t^6 - 66248*t^5 + 130227*t^4 - 120846*t^3 + 37668*t^2 - 36*t - 41) + p^2*(-4296*t^8 + 11771*t^7 - 10943*t^6 + 11982*t^5 - 23558*t^4 + 21863*t^3 - 6773*t^2 + 44*t + 62) + p*(-53958*t^11 + 255765*t^10 - 487125*t^9 + 573333*t^8 - 734505*t^7 + 1017063*t^6 - 930855*t^5 + 445935*t^4 - 85653*t^3 + 3*t^2 - 16*t - 4) + 75674*t^11 - 358701*t^10 + 683177*t^9 - 804085*t^8 + 1030125*t^7 - 1426399*t^6 + 1305488*t^5 - 625407*t^4 + 120127*t^3 + 14*t^2 - 24*t - 6)*hp +
    (p^4*(-51076*t^8 + 242104*t^7 - 461106*t^6 + 440556*t^5 - 211062*t^4 + 40524*t^3 - 2*t^2 - 25*t - 26) + p^3*(23743*t^8 - 112544*t^7 + 214351*t^6 - 204804*t^5 + 98127*t^4 - 18846*t^3 - 21*t^2 + 36*t + 7) + p^2*(-4296*t^8 + 20363*t^7 - 38781*t^6 + 37047*t^5 - 17739*t^4 + 3399*t^3 + 37*t^2 - 25*t - 1) + p*(-53958*t^11 + 363681*t^10 - 1052613*t^9 + 1695432*t^8 - 1640934*t^7 + 954180*t^6 - 308622*t^5 + 42840*t^4 - 18*t^3 + 5*t - 5) + 75674*t^11 - 510049*t^10 + 1476253*t^9 - 2377792*t^8 + 2301374*t^7 - 1338228*t^6 + 432827*t^5 - 60034*t^4 - 27*t^3 + 7*t^2 + 7*t + 2)*ht
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
theorem u17_exact (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    Exact p 17 (u17 p t * adj17 p t ^ 2) := by
  refine exact_of_factor hpr (u17_depth hp ht) ?_
  obtain ⟨h1,h2,h4,h3⟩:=high_mod_p hpr hp ht
  apply h3
  rw [map_ofNat] at h4
  simp only [tail17,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_one,h1,h2,
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,neg_zero]
  linear_combination (3409)*h4
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
def u21 (p t:R) := p^4*(5*t^2 + 6*t + 5) + p^3*(-2*t^2 - 4*t) + p^2*(4*t - 1) + p*(2*t^2 - 4*t + 2) - 5*t^2 + 4*t + 1
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
def adj21 (p t:R) := p^4*(-2*t^2 + t + 3) + p^3 + p^2*(-2*t^2 + t + 2) + p*(-2*t^2 + t + 3) - 9*t^2 + 13*t - 1
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
def tail21 (p t:R) := p^4*(21579*t^2 + 27186*t + 34254) + p^3*(26079*t^2 + 32857*t + 41399) + p^2*(7501*t^2 + 9448*t + 11906) + p*(16856*t^2 + 21236*t + 26761) - 7844*t^2 - 9884*t - 12451
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
theorem u21_depth (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    u21 p t * adj21 p t ^ 2 - 1 = p^21 * tail21 p t := by
  unfold u21 adj21 tail21
  linear_combination (p^20*(-21579*t^2 - 27186*t - 34254) + p^19*(-26079*t^2 - 32857*t - 41399) + p^18*(-7501*t^2 - 9448*t - 11906) + p^17*(-16856*t^2 - 21236*t - 26761) + p^16*(7844*t^2 + 9884*t + 12451) + p^15*(-21579*t^5 + 15972*t^4 - 1461*t^3 + 41322*t^2 - 34254*t) + p^14*(-26079*t^5 + 19301*t^4 - 1764*t^3 + 49941*t^2 - 41399*t) + p^13*(-7501*t^5 + 5554*t^4 - 511*t^3 + 14364*t^2 - 11906*t) + p^12*(-16856*t^5 + 12476*t^4 - 1145*t^3 + 32286*t^2 - 26761*t) + p^11*(7844*t^5 - 5804*t^4 + 527*t^3 - 15018*t^2 + 12451*t) + p^10*(-21579*t^8 + 59130*t^7 - 54984*t^6 + 60216*t^5 - 118359*t^4 + 109830*t^3 - 34254*t^2) + p^9*(-26079*t^8 + 71459*t^7 - 66445*t^6 + 72770*t^5 - 143045*t^4 + 132739*t^3 - 41399*t^2) + p^8*(-7501*t^8 + 20556*t^7 - 19120*t^6 + 20940*t^5 - 41145*t^4 + 38176*t^3 - 11906*t^2) + p^7*(-16856*t^8 + 46188*t^7 - 42933*t^6 + 47056*t^5 - 92537*t^4 + 85752*t^3 - 26735*t^2 + 84*t + 45) + p^6*(7844*t^8 - 21492*t^7 + 19971*t^6 - 21884*t^5 + 43032*t^4 - 39902*t^3 + 12431*t^2 + 10*t + 30) + p^5*(-21579*t^11 + 102288*t^10 - 194823*t^9 + 229314*t^8 - 293775*t^7 + 406804*t^6 - 372249*t^5 + 178228*t^4 - 34380*t^3 + 50*t^2 + 134*t + 56) + p^4*(-26079*t^11 + 123617*t^10 - 235442*t^9 + 277119*t^8 - 355030*t^7 + 491631*t^6 - 449954*t^5 + 215469*t^4 - 41441*t^3 - 18*t^2 + 148*t + 122) + p^3*(-7501*t^11 + 35558*t^10 - 67733*t^9 + 79736*t^8 - 102145*t^7 + 141570*t^6 - 129481*t^5 + 61648*t^4 - 12122*t^3 + 259*t^2 + 410*t + 28) + p^2*(-16856*t^11 + 79900*t^10 - 152165*t^9 + 179110*t^8 - 229582*t^7 + 317858*t^6 - 290796*t^5 + 139476*t^4 - 27004*t^3 - 250*t^2 + 337*t + 60) + p*(7844*t^11 - 37180*t^10 + 70799*t^9 - 83318*t^8 + 106771*t^7 - 147690*t^6 + 135305*t^5 - 65253*t^4 + 12241*t^3 + 318*t^2 + 236*t + 78) - 21579*t^14 + 145446*t^13 - 420978*t^12 + 721248*t^11 - 947226*t^10 + 1223668*t^9 - 1479632*t^8 + 1329530*t^7 - 762945*t^6 + 246688*t^5 - 34004*t^4 - 482*t^3 - 196*t^2 + 634*t - 10)*hp +
    (p^4*(-26079*t^11 + 175775*t^10 - 508755*t^9 + 819462*t^8 - 793160*t^7 + 461300*t^6 - 149322*t^5 + 20688*t^4 + 416*t^3 - 357*t^2 - 58*t - 12) + p^3*(-7501*t^11 + 50560*t^10 - 146350*t^9 + 235758*t^8 - 228230*t^7 + 132896*t^6 - 43250*t^5 + 5720*t^4 + 771*t^3 - 297*t^2 - 46*t - 13) + p^2*(-16856*t^11 + 113612*t^10 - 328821*t^9 + 529628*t^8 - 512743*t^7 + 298490*t^6 - 96838*t^5 + 13440*t^4 + 100*t^3 + 128*t^2 - 171*t + 4) + p*(7844*t^11 - 52868*t^10 + 153003*t^9 - 246408*t^8 + 238470*t^7 - 138544*t^6 + 44640*t^5 - 6613*t^4 + 946*t^3 - 435*t^2 - 37*t + 2) - 21579*t^14 + 188604*t^13 - 733449*t^12 + 1665492*t^11 - 2433492*t^10 + 2372470*t^9 - 1543210*t^8 + 645478*t^7 - 156697*t^6 + 15688*t^5 + 631*t^4 + 415*t^3 - 366*t^2 + 16*t)*ht
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3700000 in
theorem u21_exact (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    Exact p 21 (u21 p t * adj21 p t ^ 2) := by
  refine exact_of_factor hpr (u21_depth hp ht) ?_
  obtain ⟨h1,h2,h4,h3⟩:=high_mod_p hpr hp ht
  apply h3
  rw [map_ofNat] at h4
  simp only [tail21,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_one,h1,h2,
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,neg_zero]
  linear_combination (-6226)*h4
end
end Tri
end FctCube10.PureCubic.Five.PlusOne
end
section
-- C10PlusOnePack
open NumberField IsDedekindDomain
namespace FctCube10.PureCubic.Five.PlusOne.Halve
noncomputable section
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
abbrev Classes := Units.ModPow L 2
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
def Depth (n:ℕ) (c:Classes) : Prop :=
  Odd n ∧ n<22 ∧ ∃ z:𝓞 L, Tri.Exact pi n z ∧ ∃ u:Lˣ, (u:L)=(z:L) ∧ (u:Classes)=c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
def High (n:ℕ) (c:Classes) := ∃ i:ℕ, n ≤ i ∧ Depth i c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
def Pack (G:Subgroup Classes) (n k:ℕ) : Prop :=
  ∃ ι:Type, Finite ι ∧ Nat.card ι=k ∧ ∃ f:ι→Classes, (∀ i, f i ∈ G) ∧
    ∀ i j, i≠j → High n (f i * f j)
variable {n m k:ℕ} {c d:Classes} {G:Subgroup Classes}
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem Depth.obstruction (h:Depth n c) (u:Lˣ) (hu:(u:Classes)=c)
    (hd:(u:L)-1=0 ∨ 22≤v ((u:L)-1)) : False := by
  obtain ⟨hn,hm,z,hz,b,hb,he⟩:=h
  obtain ⟨a,ha⟩:=Units.ModPow.mk_eq_mk_iff.mp (hu.trans he.symm)
  refine tri_obstruction hn hm hz u a ?_ hd
  rw [ha,Units.val_mul,Units.val_pow_eq_pow_val,hb]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem Depth.mul (h:Depth n c) (h':Depth m d) (hlt:n<m) : Depth n (c*d) := by
  obtain ⟨hn,hm,z,hz,b,hb,he⟩:=h
  obtain ⟨_,_,z',hz',b',hb',he'⟩:=h'
  refine ⟨hn,hm,z*z',hz.mul (hz'.1.le hlt),b*b',?_,?_⟩
  · rw [Units.val_mul,hb,hb'];rfl
  · rw [QuotientGroup.mk_mul,he,he']
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem pack_one (G:Subgroup Classes) : Pack G 22 1 := by
  exact ⟨Unit,inferInstance,by simp,fun _=>1,fun _=>G.one_mem,
    fun i j h=>False.elim (h (Subsingleton.elim i j))⟩
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem twice (c:Classes) : c*c=1 := by rw [←sq];exact Units.ModPow.pow_eq_one c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem Pack.step (h:Pack G m k) (hc:c∈G) (hn:Depth n c) (hgap:n<m) :
    Pack G n (2*k) := by
  obtain ⟨ι,hi,hk,f,hf,hf'⟩:=h
  let g : Bool × ι → Classes := fun i => (if i.1 then c else 1)*f i.2
  have old (i j:ι) (hne:i≠j) : High n (f i*f j) := by
    obtain ⟨d,hd,hd'⟩:=hf' i j hne
    exact ⟨d,hgap.le.trans hd,hd'⟩
  have fresh (i j:ι) : High n (c*(f i*f j)) := by
    by_cases h:i=j
    · rw [h,twice,mul_one];exact ⟨n,le_rfl,hn⟩
    obtain ⟨d,hd,hd'⟩:=hf' i j h
    exact ⟨n,le_rfl,hn.mul hd' (hgap.trans_le hd)⟩
  refine ⟨Bool×ι,inferInstance,?_,g,?_,?_⟩
  · rw [Nat.card_prod,hk];simp
  · intro i
    apply G.mul_mem _ (hf _)
    split_ifs
    · exact hc
    · exact G.one_mem
  · rintro ⟨(_|_),i⟩ ⟨(_|_),j⟩ hne <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,one_mul]
    · exact old i j (fun e=>hne (by rw [e]))
    · rw [mul_left_comm];exact fresh i j
    · rw [mul_assoc];exact fresh i j
    · rw [mul_mul_mul_comm,twice,one_mul];exact old i j (fun e=>hne (by rw [e]))
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem Pack.unique (h:Pack G n k) (hfin:Finite G) (hsize:Nat.card G≤k)
    (u:Lˣ) (hu:(u:Classes)∈G) (hd:(u:L)-1=0 ∨ 22≤v ((u:L)-1)) :
    (u:Classes)=1 := by
  obtain ⟨ι,hi,hk,f,hf,hf'⟩:=h
  let g : ι → G := fun i => ⟨f i,hf i⟩
  have inj : Function.Injective g := by
    intro i j he
    by_contra hne
    obtain ⟨d,_,hD⟩:=hf' i j hne
    have ee : f i=f j := congrArg Subtype.val he
    rw [ee,twice] at hD
    exact hD.obstruction 1 (by simp) (by simp)
  have hs : Function.Surjective g :=
    ((Nat.bijective_iff_injective_and_card g).mpr
      ⟨inj,le_antisymm (Nat.card_le_card_of_injective _ inj) (by rw [hk];exact hsize)⟩).2
  obtain ⟨i,hi⟩:=hs ⟨_,hu⟩
  obtain ⟨j,hj⟩:=hs 1
  have hi' : f i=(u:Classes) := congrArg Subtype.val hi
  have hj' : f j=1 := congrArg Subtype.val hj
  by_cases h:i=j
  · exact hi'.symm.trans (h ▸ hj')
  obtain ⟨d,_,hD⟩:=hf' i j h
  rw [hi',hj',mul_one] at hD
  exact (hD.obstruction u rfl hd).elim
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end
section
-- C10PMuClosed
open NumberField Module IsDedekindDomain
open FctCube10.PCheck
namespace FctCube10.PureCubic.Five.PlusOne.Halve
noncomputable section
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
abbrev NearGroup (q:HeightOneSpectrum (𝓞 L)) :=
  selmerGroup (R:=𝓞 L) (K:=L) (S:={q}) (n:=2)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
private theorem t_eq_A : algebraMap (𝓞 K) (𝓞 L) A=t := by
  apply RingOfIntegers.coe_injective
  rw [←IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,IsScalarTower.algebraMap_apply (𝓞 K) K L]
  exact t_eq.symm
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem pi_twist : pi^5=algebraMap (𝓞 K) (𝓞 L) (twist true) := by
  rw [pi_relation,twist,if_pos rfl,map_sub,map_add,map_mul,map_pow,map_ofNat,t_eq_A]
  linear_combination t_cube'
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem q21_span : quartIdeal true pi=Ideal.span {Tri.u21 pi t} := by
  have hm (a b:ℕ):Nat.mod a b=a % b:=rfl
  have hd (a b:ℕ):Nat.div a b=a/b:=rfl
  rw [quartIdeal,t_eq_A]
  congr 2
  norm_num [elt,tri,quartCode,hm,hd,Tri.u21]
  ring
variable {q:HeightOneSpectrum (𝓞 L)} {n:ℕ} {u y:𝓞 L}
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
private theorem adjusted (hn:Odd n) (hm:n<22) (hz:Tri.Exact pi n (u*y^2))
    (hu:∀ a:Lˣ, (a:L)=(u:L) → (a:Classes)∈NearGroup q) :
    ∃ c:Classes, c∈NearGroup q ∧ Depth n c := by
  have hne : u*y^2≠0 := by
    intro h
    have he:=hz.1
    unfold Tri.Close at he
    rw [h,zero_sub,dvd_neg] at he
    exact pi_prime.not_unit (isUnit_of_dvd_one
      (dvd_trans (dvd_pow_self _ hn.pos.ne') he))
  have hu0 : (u:L)≠0 := by
    apply (map_ne_zero_iff (algebraMap (𝓞 L) L) RingOfIntegers.coe_injective).mpr
    exact left_ne_zero_of_mul hne
  have hy0 : (y:L)≠0 := by
    apply (map_ne_zero_iff (algebraMap (𝓞 L) L) RingOfIntegers.coe_injective).mpr
    intro h;apply hne;rw [h];simp
  let a:=Units.mk0 (u:L) hu0
  let b:=Units.mk0 (y:L) hy0
  refine ⟨(a:Classes),hu a rfl,hn,hm,u*y^2,hz,a*b^2,?_,?_⟩
  · rw [Units.val_mul,Units.val_pow_eq_pow_val];rfl
  · rw [QuotientGroup.mk_mul,QuotientGroup.mk_pow,Units.ModPow.pow_eq_one]
    exact mul_one (a : Classes)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
private theorem global [IsPrincipalIdealRing (𝓞 L)] (hn:Odd n) (hm:n<22) (hz:Tri.Exact pi n (u*y^2))
    (hu:IsUnit u) : ∃ c:Classes, c∈NearGroup q ∧ Depth n c := by
  apply adjusted hn hm hz
  intro a ha
  have hh : (a:Classes) ∈ selmerGroup (R:=𝓞 L) (K:=L) (S:=∅) (n:=2) := by
    rw [even_range]
    refine ⟨(hu.unit:Units.ModPow (𝓞 L) 2),?_⟩
    rw [Units.ModPow.map_mk]
    exact congrArg (fun v:Lˣ=>(v:Classes)) (Units.ext ha.symm)
  exact selmerGroup.monotone (Set.empty_subset _) hh
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
private theorem plain [IsPrincipalIdealRing (𝓞 L)] (hn:Odd n) (hm:n<22)
    (hz:Tri.Exact pi n u) (hu:IsUnit u) : ∃ c:Classes, c∈NearGroup q ∧ Depth n c :=
  global (y:=1) hn hm (by simpa using hz) hu
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem packing [IsPrincipalIdealRing (𝓞 L)] (hq:q.asIdeal=quartIdeal true pi) :
    Pack (NearGroup q) 1 512 := by
  obtain ⟨hu1,hu3,hu5,hu7,hu9⟩:=Tri.generators pi_relation t_cube'
  obtain ⟨c1,h1,d1⟩:=plain (q:=q) (by decide : Odd 1) (by decide)
    (Tri.u1_exact pi_prime pi_relation t_cube') hu1
  obtain ⟨c3,h3,d3⟩:=plain (q:=q) (by decide : Odd 3) (by decide)
    (Tri.u3_exact pi_prime pi_relation t_cube') hu3
  obtain ⟨c5,h5,d5⟩:=plain (q:=q) (by decide : Odd 5) (by decide)
    (Tri.u5_exact pi_prime pi_relation t_cube') hu5
  obtain ⟨c7,h7,d7⟩:=plain (q:=q) (by decide : Odd 7) (by decide)
    (Tri.u7_exact pi_prime pi_relation t_cube') hu7
  obtain ⟨c9,h9,d9⟩:=plain (q:=q) (by decide : Odd 9) (by decide)
    (Tri.u9_exact pi_prime pi_relation t_cube') hu9
  obtain ⟨c11,h11,d11⟩:=global (q:=q) (by decide : Odd 11) (by decide)
    (Tri.u11_exact pi_prime pi_relation t_cube') (Tri.u11_unit pi_relation t_cube')
  obtain ⟨c15,h15,d15⟩:=plain (q:=q) (by decide : Odd 15) (by decide)
    (Tri.u15_exact pi_prime pi_relation t_cube') isUnit_one.neg
  obtain ⟨c17,h17,d17⟩:=global (q:=q) (by decide : Odd 17) (by decide)
    (Tri.u17_exact pi_prime pi_relation t_cube') (Tri.u17_unit pi_relation t_cube')
  have hq' : Ideal.span {Tri.u21 pi t}=q.asIdeal := (hq.trans q21_span).symm
  have hq21 (a:Lˣ) (ha:(a:L)=(Tri.u21 pi t:L)) : (a:Classes)∈NearGroup q := by
    intro w hw
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
      HeightOneSpectrum.valuationOfNeZero_eq_one_of_span_eq hq' ha (by simpa using hw)]
    exact dvd_zero _
  obtain ⟨c21,h21,d21⟩:=adjusted (q:=q) (by decide : Odd 21) (by decide)
    (Tri.u21_exact pi_prime pi_relation t_cube') hq21
  have a21:=(pack_one (NearGroup q)).step h21 d21 (by decide)
  have a17:=a21.step h17 d17 (by decide)
  have a15:=a17.step h15 d15 (by decide)
  have a11:=a15.step h11 d11 (by decide)
  have a9:=a11.step h9 d9 (by decide)
  have a7:=a9.step h7 d7 (by decide)
  have a5:=a7.step h5 d5 (by decide)
  have a3:=a5.step h3 d3 (by decide)
  exact a3.step h1 d1 (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem trivial22 [IsPrincipalIdealRing (𝓞 L)] (j : ImageElt 1) (u:Lˣ)
    (h:SignedImage.project (f 1) j=(u:Units.ModPow L 2))
    (hd:(u:L)-1=0 ∨ 22≤v ((u:L)-1)) : (u:Units.ModPow L 2)=1 := by
  have hdeg:finrank K L=5:=finrank_ext 1
  obtain ⟨q,hq,h3,h4⟩:=quart_place pi pi_twist hdeg
  obtain ⟨hf,hn⟩:=selmer_card q
  refine (packing hq).unique hf hn u ?_ hd
  let e:=AlgEquiv.refl (R:=K) (A₁:=L)
  apply only_quartic (s:=1) e rfl pi pi_twist hdeg q hq h3 h4
  refine ⟨j,?_⟩
  change τ (s:=1) e (SignedImage.project (f 1) j) = _
  rw [h,τ,Units.ModPow.congr_mk]
  rfl
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end
