import Conjectures.Goldbach.Anon16Fermat5p37.Part9Window

/- Full coefficient comparison, adapted from kkkkkkyle’s A113. -/
noncomputable section
namespace F537Half.COverlap
open Polynomial GoodTwo CLocalTwo F537Profile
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
    (ht : if n=0 then t=w else Lo 18 (t*X^18+t^2-w*X^18)) :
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

theorem poleBits (ho : Origin I p H k d 18) :
    Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm 1 := by
  obtain ⟨_,_,_,hd,_,_,hD,hu,⟨E,he,hE,hn⟩,_⟩ := ho
  have hf := full_unit hD hu
  rw [hd,←coeff_natDegree,hD]
  refine ⟨E,he,?_⟩
  rw [mul_one]
  have hd' : (E.map down*X^18).natDegree = d := by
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
    ∃ t : K[X], t.natDegree < 18 ∧ Signal ((L.comap inc)^exponent) (p^exponent) G 1 t := by
  let g := G.norm.map down
  let b := E.map down * X^18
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
    have hd' : b.natDegree ≤ (E.map down).natDegree + 18 := by
      unfold b
      exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_X_pow (R:=K) 18).le _)
    omega
  · change Lo m (b-g*(b /ₘ g))
    rw [←modByMonic_eq_sub_mul_div,Lo,←hd]
    exact (degree_modByMonic_lt b hm).trans_le degree_le_natDegree

def mask : K[X] := X^17+X^15+X^14+X^13+X^11+X^9+X^7+X^6+X^5+X^3+X^2+X

set_option maxHeartbeats 1500000 in
theorem maskStep : Lo 18 (mask*X^18+mask^2-allBits*X^18) := by
  have ht := two_poly (by decide : (2:K)=0)
  have he : mask*X^18+mask^2-allBits*X^18 =
      X^14+X^12+X^10+X^6+X^4+X^2 := by
    unfold mask allBits
    simp only [CharTwo.add_sq]
    ring
  rw [he]
  exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)

theorem stepInj {s : K[X]} (ht : t.natDegree < 18) (hs : s.natDegree < 18)
    (ha : Lo 18 (t*X^18+t^2-w*X^18)) (hb : Lo 18 (s*X^18+s^2-w*X^18)) : t = s := by
  by_contra hne
  have h := ha.sub hb
  have he : t*X^18+t^2-w*X^18-(s*X^18+s^2-w*X^18) = (t-s)*X^18+(t-s)^2 := by
    rw [show (t-s)^2=t^2-s^2 by rw [CharTwo.sub_eq_add,CharTwo.add_sq,CharTwo.sub_eq_add]]
    ring
  have hd := (natDegree_sub_le t s).trans_lt (max_lt ht hs)
  have hlt : ((t-s)^2).natDegree < ((t-s)*X^18).natDegree := by
    rw [natDegree_pow,natDegree_mul (sub_ne_zero.mpr hne) (pow_ne_zero _ X_ne_zero),
      natDegree_X_pow];omega
  rw [he] at h
  have hx : ((t-s)*X^18+(t-s)^2).natDegree < 18 := by
    by_cases hz : (t-s)*X^18+(t-s)^2=0
    · simp [hz]
    exact (natDegree_lt_iff_degree_lt hz).mpr h
  rw [natDegree_add_eq_left_of_natDegree_lt hlt,natDegree_mul (sub_ne_zero.mpr hne)
    (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hx
  omega

def target (k n i : ℕ) : K[X] :=
  if n+1=k then if i=1 then if n=0 then allBits else mask else 1 else 0

theorem target_spec (k n i : ℕ) :
    (target k n i).natDegree < 18 ∧
    (if n=0 then target k n i=(if n+1=k then if i=1 then allBits else 1 else 0)
     else Lo 18 (target k n i*X^18+(target k n i)^2-
       (if n+1=k then if i=1 then allBits else 1 else 0)*X^18)) := by
  have ha : allBits.natDegree < 18 := by unfold allBits;compute_degree!
  have hm : mask.natDegree < 18 := by unfold mask;compute_degree!
  have h1 : Lo 18 ((1:K[X])*X^18+1^2-1*X^18) := by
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
  let w := if n=0 then t else (t*X^18+t^2) /ₘ X^18
  have hw : if n=0 then t=w else Lo 18 (t*X^18+t^2-w*X^18) := by
    unfold w
    split_ifs
    · rfl
    rw [mul_comm (_ /ₘ _),←modByMonic_eq_sub_mul_div,Lo]
    exact (degree_modByMonic_lt _ (monic_X_pow 18)).trans_le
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

end F537Half.COverlap
