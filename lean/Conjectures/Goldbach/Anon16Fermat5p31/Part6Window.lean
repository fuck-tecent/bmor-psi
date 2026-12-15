import Conjectures.Goldbach.Anon16Fermat5p31.Part6Descent

/- The eleven-coefficient comparison adapts FWindow, FColor, FMatch,
   FFinite and A113 of Anon16Fermat5p13. The inverse at the first
   doubling is unique by the degree of its difference polynomial. -/
noncomputable section
namespace F531Half.COverlap
open Polynomial GoodTwo F531Profile
open LocalTwo (B down)

def Lo (n : ℕ) (p : K[X]) := p.degree < (n : WithBot ℕ)

variable {n m k : ℕ} {a b c t w : K[X]}

theorem Lo.add (ha : Lo n a) (hb : Lo n b) : Lo n (a+b) :=
  degree_add_le _ _ |>.trans_lt (max_lt ha hb)

theorem Lo.sub (ha : Lo n a) (hb : Lo n b) : Lo n (a-b) :=
  degree_sub_le _ _ |>.trans_lt (max_lt ha hb)

theorem Lo.mul (ha : Lo n a) (hb : b.natDegree ≤ m) : Lo (n+m) (a*b) := by
  unfold Lo
  rw [degree_mul,Nat.cast_add]
  exact lt_of_le_of_lt (add_le_add_right (degree_le_of_natDegree_le hb) _)
    (WithBot.add_lt_add_right (by simp) ha)

theorem Lo.shift (ha : Lo (n+11) (a*X^11)) : Lo n a := by
  rw [Lo,degree_lt_iff_coeff_zero] at ha ⊢
  intro i hi
  rw [←coeff_mul_X_pow a 11 i]
  exact ha _ (by omega)

theorem Lo.sq (ha : Lo n a) : Lo (n+n) (a^2) := by
  by_cases hz : a=0
  · simp [hz,Lo]
  rw [pow_two]
  exact ha.mul ((natDegree_lt_iff_degree_lt hz).mpr ha).le

theorem square_slice (ha : a.natDegree = n) (he : Lo n (b*X^11-a*t))
    (ht : Lo 11 (t*X^11+t^2-w*X^11)) : Lo (n*2) ((a*b+b^2)*X^11-a^2*w) := by
  have hs := (he.mul ha.le).mul (show (X^11:K[X]).natDegree ≤ 11 by rw [natDegree_X_pow])
  have hh := (hs.add (he.sq.mul (show (1:K[X]).natDegree ≤ 11 by simp))).add
    (show Lo (n+n+11) ((t*X^11+t^2-w*X^11)*a^2) by
      rw [add_comm (n+n)]
      exact ht.mul (by rw [natDegree_pow,ha,two_mul]))
  rw [mul_one,show (b*X^11-a*t)^2=(b*X^11)^2-(a*t)^2 by rw [CharTwo.sub_eq_add,CharTwo.add_sq,CharTwo.sub_eq_add]] at hh
  apply Lo.shift
  rw [mul_two]
  convert hh using 1
  ring

def Window (k n : ℕ) (f g : B[X]) (t : K[X]) : Prop :=
  ∃ E : B[X], f=g+2^k*E ∧ Lo n (E.map down*X^11-g.map down*t)

variable {f g p : B[X]}

theorem Window.mul_left (h : Window k n f g t) (hp : Full down m p) :
    Window k (m+n) (p*f) (p*g) t := by
  obtain ⟨E,he,ht⟩ := h
  refine ⟨p*E,by rw [he];ring,?_⟩
  rw [Polynomial.map_mul,Polynomial.map_mul,add_comm m n]
  convert ht.mul hp.2.le using 1
  ring

theorem Window.odd (h : Window k n f g t) (hg : Full down n g)
    (hk : 0 < k) {r : ℕ} (hr : Odd r) : Window k (n*r) (f^r) (g^r) t := by
  obtain ⟨E,he,ht⟩ := h
  have hfg : f.map down=g.map down := by
    rw [he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
      two_poly (by decide : (2:K)=0),zero_pow hk.ne',zero_mul,add_zero]
  let T := ∑ j ∈ Finset.range r, f^j*g^(r-1-j)
  have hm : T.map down = (g.map down)^(r-1) := by
    change mapRingHom down (∑ j ∈ Finset.range r, f^j*g^(r-1-j)) = _
    rw [map_sum]
    simp only [map_mul,map_pow,show mapRingHom down f = f.map down from rfl,
      show mapRingHom down g = g.map down from rfl,hfg]
    rw [geom_sum₂_self]
    obtain ⟨s,rfl⟩ := hr
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two_poly (by decide : (2:K)=0),
      zero_mul,zero_add,Nat.cast_one,one_mul]
  refine ⟨E*T,?_,?_⟩
  · rw [← sub_eq_iff_eq_add',← mul_assoc,← sub_eq_iff_eq_add'.mpr he]
    exact (Commute.all f g).mul_geom_sum₂ r |>.symm
  rw [Polynomial.map_mul,hm,Polynomial.map_pow]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.pos.ne'
  rw [Nat.succ_sub_one,pow_succ (g.map down) s,Nat.mul_succ,add_comm]
  convert ht.mul (m:=n*s) (b:=(g.map down)^s) (by rw [natDegree_pow,hg.2,mul_comm]) using 1
  ring

end F531Half.COverlap
noncomputable section
namespace F531Half.COverlap
open Polynomial GoodTwo F531Profile
open LocalTwo (B down)

def allBits : K[X] := X^10+X^9+X^8+X^7+X^6+X^5+X^4+X^3+X^2+X+1
def halfBits : K[X] := X^10+X^8+X^7+X^6+X^4+X^2+1
def Choice (t : K[X]) := t ≠ allBits ∧ t ≠ halfBits

variable {n m k : ℕ} {t w : K[X]} {f g p : B[X]}

theorem Window.sqOne (h : Window 1 n f g t) (hg : Full down n g)
    (ht : Lo 11 (t*X^11+t^2-w*X^11)) : Window 2 (n*2) (f^2) (g^2) w := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨g*E+E^2,by rw [he];ring,?_⟩
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow]
  exact square_slice hg.2 hs ht

theorem Window.sqHigh (h : Window (k+2) n f g t) (hg : Full down n g) :
    Window (k+2+1) (n*2) (f^2) (g^2) t := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨g*E+2^(k+1)*E^2,?_,?_⟩
  · rw [he,pow_succ (2:B[X]) (k+2),pow_succ (2:B[X]) (k+1)];ring
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,two_poly (by decide : (2:K)=0),zero_pow (Nat.succ_ne_zero _),
    zero_mul,add_zero,Polynomial.map_pow,mul_two]
  convert hs.mul hg.2.le using 1
  ring

theorem Window.high (h : Window 2 n f g t) (hg : Full down n g) (r : ℕ) :
    Window (r+2) (n*2^r) (f^(2^r)) (g^(2^r)) t := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_mul,← mul_assoc]
    exact ih.sqHigh (hg.pow _)

theorem Window.rise (h : Window 1 n f g t) (hg : Full down n g)
    (ht : Lo 11 (t*X^11+t^2-w*X^11)) (r : ℕ) :
    Window (r+2) (n*2^(r+1)) (f^(2^(r+1))) (g^(2^(r+1))) w := by
  rw [pow_succ' (2:ℕ),←mul_assoc,pow_mul,pow_mul g]
  exact (h.sqOne hg ht).high (hg.pow _) r

end F531Half.COverlap
noncomputable section
namespace F531Half.COverlap
open Polynomial GoodTwo F531Profile
open LocalTwo (B down)

variable {n k m : ℕ} {t w : K[X]} {f g p : B[X]}

local instance : CharZero B := baseZero

theorem Window.short {i : ℕ} (h : Window 1 n f g t) (hg : Full down n g)
    (hp : Perturb down 1 n i f g) (hi : 0 < i) : Lo 11 t := by
  obtain ⟨E,rfl,hE⟩ := h
  obtain ⟨F,he,hf,hn⟩ := hp
  have hEF : E = F := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2:B[X]) ≠ 0))
    (add_left_cancel he)
  subst F
  have hs : Lo (n+11) (E.map down*X^11) := by
    have hl : Lo n (E.map down) := (natDegree_lt_iff_degree_lt hf).mp (by omega)
    exact hl.mul (by rw [natDegree_X_pow])
  have he' : Lo (n+11) (E.map down*X^11-g.map down*t) :=
    lt_of_lt_of_le hE (by exact_mod_cast Nat.le_add_right n 11)
  have hgt : Lo (n+11) (g.map down*t) := by
    simpa only [sub_sub_cancel] using hs.sub he'
  by_cases hz : t=0
  · exact degree_le_natDegree.trans_lt (by norm_cast;rw [hz,natDegree_zero];decide)
  have hd := (natDegree_lt_iff_degree_lt (mul_ne_zero hg.1 hz)).mpr hgt
  rw [natDegree_mul hg.1 hz,hg.2] at hd
  exact (natDegree_lt_iff_degree_lt hz).mp (by omega)

theorem Choice.change (h : Choice t) (ht : Lo 11 t) :
    ∃ w : K[X], w ≠ allBits ∧ Lo 11 (t*X^11+t^2-w*X^11) := by
  let p := t*X^11+t^2
  let w := p /ₘ X^11
  have hw : Lo 11 (p-w*X^11) := by
    have hr := degree_modByMonic_lt p (monic_X_pow 11)
    rw [modByMonic_eq_sub_mul_div,degree_X_pow,mul_comm] at hr
    exact hr
  refine ⟨w,?_,hw⟩
  intro he
  have hb : Lo 11 (halfBits*X^11+halfBits^2-allBits*X^11) := by
    rw [show halfBits*X^11+halfBits^2-allBits*X^11=X^8+X^4+1 by
      unfold halfBits allBits
      simp only [CharTwo.add_sq]
      ring]
    exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)
  rw [he] at hw
  have hd : Lo 11 ((t-halfBits)*(X^11+(t-halfBits))) := by
    convert hw.sub hb using 1
    unfold p
    rw [sub_sub_sub_cancel_right,mul_add,← pow_two,CharTwo.sub_eq_add,CharTwo.add_sq]
    simp only [CharTwo.sub_eq_add]
    ring
  have hs : Lo 11 halfBits := degree_le_natDegree.trans_lt (by
    norm_cast; unfold halfBits;compute_degree!)
  have hl : (t-halfBits).natDegree < 11 :=
    (natDegree_lt_iff_degree_lt (sub_ne_zero.mpr h.2)).mpr (ht.sub hs)
  have hdeg : (X^11+(t-halfBits)).natDegree=11 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]),natDegree_X_pow]
  have hn := ne_zero_of_natDegree_gt (show 0 < (X^11+(t-halfBits)).natDegree by omega)
  have hx := (natDegree_lt_iff_degree_lt (mul_ne_zero (sub_ne_zero.mpr h.2) hn)).mpr hd
  rw [natDegree_mul (sub_ne_zero.mpr h.2) hn,hdeg] at hx
  omega

theorem Window.lifted (h : Window 1 n f g t) (hg : Full down n g) (ht : Choice t) (hts : Lo 11 t) (r : ℕ) :
    ∃ w : K[X], w ≠ allBits ∧ Window (r+1) (n*2^r) (f^(2^r)) (g^(2^r)) w := by
  cases r with
  | zero => exact ⟨t,ht.1,by simpa using h⟩
  | succ r =>
    obtain ⟨w,hw,hs⟩ := ht.change hts
    exact ⟨w,hw,h.rise hg hs r⟩

theorem Window.flip (h : Window k n f g t) (hk : 0 < k) : Window k n g f t := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨-E,by rw [he];ring,?_⟩
  rw [Polynomial.map_neg,he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,two_poly (by decide : (2:K)=0),zero_pow hk.ne',zero_mul,add_zero,
    CharTwo.neg_eq]
  exact hs



theorem Window.agree (h : Window k n f g t) (h' : Window k n p g w)
    (hg : Full down n g) (ha : TopAgree k n f p) : t=w := by
  obtain ⟨E,rfl,hE⟩ := h
  obtain ⟨F,rfl,hF⟩ := h'
  have hs : Lo n ((E.map down-F.map down)*X^11) := by
    rw [Lo,degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_mul_X_pow']
    split
    · rw [coeff_sub,sub_eq_zero]
      exact ha.eq_residual (by decide : (2:K)=0) _ (by omega)
    · rfl
  have hh : Lo n (g.map down*(t-w)) := by
    convert hs.sub (hE.sub hF) using 1
    ring
  by_contra hne
  have hd := (natDegree_lt_iff_degree_lt (mul_ne_zero hg.1 (sub_ne_zero.mpr hne))).mpr hh
  rw [natDegree_mul hg.1 (sub_ne_zero.mpr hne),hg.2] at hd
  omega

end F531Half.COverlap
noncomputable section
namespace F531Half.COverlap
open Polynomial GoodTwo CLocalTwo F531Profile
open LocalTwo (B down)
local instance : CharZero B := baseZero

private theorem linear_at_one {a : K[X]} (ha : a.natDegree=1) (he : a.eval 1 = 0) :
    a=X-1 := by
  have hn := ne_zero_of_natDegree_gt (show 0 < a.natDegree by omega)
  have hu : a.leadingCoeff = 1 := (by decide : ∀ t : K, t≠0 → t=1) _ (leadingCoeff_ne_zero.mpr hn)
  have hd := dvd_iff_isRoot.mpr (show a.IsRoot 1 from he)
  have hm := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C 1) hd
    (show a.natDegree ≤ (X-C 1:K[X]).natDegree by rw [ha,natDegree_X_sub_C])
  rwa [hu,map_one,one_mul] at hm

theorem Origin.bits {I : Ideal Rational} {p : B[X]} {H : Integral} {k d : ℕ}
    (ho : Origin I p H k d 1) :
    Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits := by
  obtain ⟨_,_,_,hd,_,_,hD,_,⟨E,he,hE,hn⟩,hh⟩ := ho
  obtain ⟨rfl,hg,hp⟩ := hh rfl
  have hv : E.eval 5=0 := by
    have h := congrArg (fun a : B[X] => a.eval 5) he
    simp only [eval_mul,eval_add,eval_C,eval_pow,eval_ofNat,hp,hg,eval_sub,eval_X,
      sub_self,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have he' : E.map down=X-1 := by
    apply linear_at_one (by omega)
    rw [←show down 5=1 by rw [map_ofNat];decide,eval_map_apply,hv,map_zero]
  rw [hd,←coeff_natDegree,hD]
  refine ⟨E,he,?_⟩
  rw [he',hg,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,map_ofNat,show (5:K)=1 by decide,map_one]
  rw [show (X-1)*X^11-(X-1)*(X-1)*allBits=(X-1:K[X]) by unfold allBits;ring]
  exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)

end F531Half.COverlap
section
namespace F531Half.COverlap
open Polynomial GoodTwo CLocalTwo F531Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
variable {I L : Ideal Rational} {J : Ideal Integral} {p q : B[X]} {H G u : Integral} {k n d i j : ℕ}

theorem scaleBits (hu : IsUnit u.norm.leadingCoeff)
    (he : u.norm*p=C u.norm.leadingCoeff*q) (hp : p.Monic)
    (ht : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits) :
    Window k q.natDegree (C (u*H).norm.leadingCoeff*q) (u*H).norm allBits := by
  have hun : u.norm ≠ 0 := leadingCoeff_ne_zero.mp hu.ne_zero
  have hd : u.norm.natDegree+p.natDegree=q.natDegree := by
    rw [←natDegree_mul hun hp.ne_zero,he,natDegree_C_mul hu.ne_zero]
  rw [map_mul QuadraticAlgebra.norm,leadingCoeff_mul,map_mul,←hd]
  rw [show C u.norm.leadingCoeff*C H.norm.leadingCoeff*q =
        u.norm*(C H.norm.leadingCoeff*p) by rw [mul_left_comm u.norm, he];ring]
  exact ht.mul_left (full_unit (q:=u.norm) rfl (by rw [coeff_natDegree];exact hu))

theorem Signal.oddBits (a : Signal J p H k i)
    (ht : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits) :
    Window k (p^exponent).natDegree (C (H^exponent).norm.leadingCoeff*p^exponent)
      (H^exponent).norm allBits := by
  have h := ht.odd a.full a.depth exponent_odd
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm exponent]
  rw [mul_pow] at h
  exact h

theorem Signal.riseBits (a : Signal J p H 1 i) (n : ℕ)
    (ht : ∃ t : K[X], Choice t ∧ Window 1 p.natDegree (C H.norm.leadingCoeff*p) H.norm t) :
    ∃ w : K[X], w ≠ allBits ∧ Window (n+1) (p^(2^n)).natDegree
      (C (H^(2^n)).norm.leadingCoeff*p^(2^n)) (H^(2^n)).norm w := by
  obtain ⟨t,hc,ht⟩ := ht
  obtain ⟨w,hw,h⟩ := ht.lifted a.full hc (ht.short a.full a.error a.gap.1) n
  refine ⟨w,hw,?_⟩
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm (2^n:ℕ)]
  rw [mul_pow] at h
  exact h

theorem Signal.distinguish (a : Signal J p H k i) (b : Signal J p G n j)
    (ha : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits)
    {w : K[X]} (hw : w ≠ allBits)
    (hb : Window n p.natDegree (C G.norm.leadingCoeff*p) G.norm w)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hs : ∀ t : Integral, 2*t ∈ J → t ∈ J) : False := by
  have htop := compare he hs (b.near.weaken (min_le_right k n))
    (b.degree.trans hd.symm).le b.red_ne (a.near.weaken (min_le_left k n))
    (a.degree.trans hd.symm).le (lt_min a.depth b.depth)
  dsimp at htop
  rw [hd,←a.degree,coeff_natDegree,a.degree,←b.degree,coeff_natDegree,b.degree] at htop
  have h1 := full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact b.unit)
  have h2 := full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact a.unit)
  have hA := (PerturbFlip a.error).mul_left h1
  have hB := (PerturbFlip b.error).mul_left h2
  have hA' := (ha.flip a.depth).mul_left h1
  have hB' := (hb.flip b.depth).mul_left h2
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at hA hA'
  rw [zero_add] at hB hB'
  rcases lt_trichotomy k n with hkn|rfl|hkn
  · rw [min_eq_left hkn.le] at htop
    exact hA.no_top a.gap.2 (by decide) (htop.trans (top_of_perturb hkn hB))
  · rw [min_self] at htop
    have hf := h2.mul (b.full.left b.error b.depth (by decide))
    rw [zero_add] at hf
    exact hw (hB'.agree hA' hf htop.symm)
  · rw [min_eq_right hkn.le] at htop
    exact hB.no_top b.gap.2 (by decide) (htop.symm.trans (top_of_perturb hkn hA))

end
end F531Half.COverlap

end

section
namespace F531Half.COverlap
open Polynomial GoodTwo CLocalTwo F531Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

def WindowFrontier (L : Ideal Rational) : Prop :=
  ∃ (q : B[X]) (G : Integral) (j : ℕ), q.Monic ∧ Pinned L q ∧ (0 < j ∧ j < 15) ∧
    Signal ((L.comap inc)^exponent) (q^exponent) G 1 j ∧
    (j=1 → ∃ t : GoodTwo.K[X], Choice t ∧ Window 1 (q^exponent).natDegree
      (C G.norm.leadingCoeff*q^exponent) G.norm t)

theorem window_escape {x y : ℚ} (hy : 5*y^2=4*x^31+1) (hn : x ≠ 1) :
    ∃ L : Ideal Rational, Good L ∧ ¬HasHalf L ∧ ¬WindowFrontier L := by
  obtain ⟨I,p,H,k,d,i,ho,n,L,u,_,hstop,hL,hu,⟨r,hr,hru⟩,he⟩ := maximal_obstruction hy hn
  refine ⟨L,hL,hstop,?_⟩
  rintro ⟨q,G,j,hq,hpin,hj,hG,hbits⟩
  have hp := ho.2.2.1
  have hi := ho.2.1
  have hlink := norm_link ho.2.2.2.2.1 hp hpin hq he
  have hA := (ho.signal.scale (normUnit hr hru) hlink hp).odd
  rw [←he,←pow_mul,←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul,pow_mul q] at hA
  have hB := hG.rise n
  obtain ⟨g,_,hg⟩ := residuePrincipal L hL
  have hg' : (((L.comap inc)^exponent)^(2^n)).map red = Ideal.span {g^(2^n)} := by
    rw [Ideal.map_pow,Ideal.map_pow,hg,Ideal.span_singleton_pow]
  have hd : (g^(2^n)).norm.natDegree=((q^exponent)^(2^n)).natDegree := by
    rw [map_pow,pin_fiber hpin hq hg,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
      hq.natDegree_map]
  have hs : ∀ t : Integral, 2*t ∈ ((L.comap inc)^exponent)^(2^n) →
      t ∈ ((L.comap inc)^exponent)^(2^n) := by
    rw [←pow_mul,mul_comm exponent,pow_mul,←contractPow]
    exact cancelTwo _
  by_cases hij : i=j
  · have hi' : i=1 := by omega
    subst hi'
    obtain ⟨w,hw,hb⟩ := hG.riseBits n (hbits (by omega))
    have ha := (ho.signal.scale (normUnit hr hru) hlink hp).oddBits
      (scaleBits (normUnit hr hru) hlink hp ho.bits)
    rw [←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul q] at ha
    exact hA.distinguish hB ha hw hb hg' hd hs
  exact hA.clash hB hij hg' hd hs

theorem c31_of_window (h : ∀ L : Ideal Rational, Good L → ¬HasHalf L → WindowFrontier L)
    {x y : ℚ} (hy : 5*y^2=4*x^31+1) : x=1 := by
  by_contra hn
  obtain ⟨L,hL,hl,hf⟩ := window_escape hy hn
  exact hf (h L hL hl)

end
end F531Half.COverlap

end
