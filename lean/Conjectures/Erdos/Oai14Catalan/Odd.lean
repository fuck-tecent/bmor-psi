import Conjectures.Erdos.Oai14Catalan.Assembly

namespace CatalanOdd

lemma unmix {A B C p : ℕ} (co : A.Coprime B) (eq : A*B=C^p) : ∃ U : ℕ, A=U^p := by
  apply exists_eq_pow_of_mul_eq_pow ?_ eq
  change IsUnit (Nat.gcd A B)
  rw [co.gcd_eq_one]
  exact isUnit_one

lemma no_common {A B q : ℕ} (co : A.Coprime B) (hq : q.Prime)
    (da : q ∣ A) (db : q ∣ B) : False :=
  Nat.not_coprime_of_dvd_of_dvd hq.one_lt da db co

lemma root_pos {p a : ℕ} (hp : 0 < p) (h : 0 < a^p) : 0 < a := by
  by_contra! he
  rw [show a=0 by omega,zero_pow hp.ne'] at h
  omega

private lemma cubic_tail {R : Type*} [CommRing R] (x d : R) (e : ℕ) :
    d^3 ∣ (x+d)^e - (x^e + (e:R)*x^(e-1)*d + (e.choose 2:R)*x^(e-2)*d^2) := by
  induction e with
  | zero => norm_num [Nat.choose]
  | succ e ih =>
    by_cases he : 2 ≤ e
    · obtain ⟨w,hw⟩ := ih
      refine ⟨w*(x+d)+(e.choose 2:R)*x^(e-2),?_⟩
      rw [pow_succ (x+d) e, pow_succ x e, Nat.choose_succ_succ' e 1,
        Nat.choose_one_right, show e+1-1=e by omega, show e+1-2=e-1 by omega]
      push_cast
      have ex : x^e=x^(e-1)*x := by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
      have ex' : x^(e-1)=x^(e-2)*x := by rw [←pow_succ,show e-2+1=e-1 by omega]
      rw [ex,ex'] at hw ⊢
      linear_combination (x+d)*hw
    · rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
      · norm_num [Nat.choose]
      · refine ⟨0,?_⟩
        norm_num [Nat.choose]
        ring

lemma third_order {R : Type*} [CommRing R] (x d : R) {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) :
    ∃ L M : R, (x+d)^p=x^p+d*((p:R)*x^(p-1)+(p:R)*d*L+d^2*M) := by
  obtain ⟨M,hM⟩ := cubic_tail x d p
  obtain ⟨t,ht⟩ := hp.dvd_choose_self (by decide : (2:ℕ) ≠ 0) (by omega : 2 < p)
  refine ⟨(t:R)*x^(p-2),M,?_⟩
  rw [ht,Nat.cast_mul] at hM
  linear_combination hM

def Leading (a S p : ℕ) (D : ℤ) : Prop :=
  ∃ L M : ℤ, D=(p:ℤ)*(a:ℤ)^(p-1)+(p:ℤ)*(S:ℤ)*L+(S:ℤ)^2*M

lemma joint_prime {a S p q : ℕ} {D : ℤ} (hp : p.Prime) (co : a.Coprime S)
    (hd : Leading a S p D) (hq : q.Prime) (sq : q ∣ S) (dq : q ∣ D.natAbs) :
    q=p := by
  obtain ⟨L,M,e⟩ := hd
  have md : (q:ℤ) ∣ (S:ℤ) := Int.natCast_dvd_natCast.mpr sq
  have h : (q:ℤ) ∣ (p:ℤ)*(a:ℤ)^(p-1) := by
    have hh := Int.natCast_dvd.mpr dq
    rw [show (p:ℤ)*(a:ℤ)^(p-1)=D-(S:ℤ)*((p:ℤ)*L+(S:ℤ)*M) by
      linear_combination -e]
    exact dvd_sub hh (dvd_mul_of_dvd_left md _)
  have h' : q ∣ p*a^(p-1) := by exact_mod_cast h
  rcases hq.dvd_mul.mp h' with h|h
  · exact ((hp.dvd_iff_eq hq.ne_one).mp h).symm
  exact (no_common co hq (hq.dvd_of_dvd_pow h) sq).elim

lemma unramified_quotient {a S p : ℕ} {D : ℤ} (hp : p.Prime) (co : a.Coprime S)
    (hd : Leading a S p D) (sp : p ∣ S) :
    ∃ J : ℕ, D.natAbs=p*J ∧ ¬p ∣ J := by
  have ap : ¬p ∣ a := fun d => no_common co hp d sp
  obtain ⟨L,M,e⟩ := hd
  obtain ⟨u,hu⟩ := sp
  let J := (a:ℤ)^(p-1)+(p:ℤ)*((u:ℤ)*L+(u:ℤ)^2*M)
  have h : D=(p:ℤ)*J := by
    rw [e,hu,Nat.cast_mul]
    dsimp [J]
    ring
  refine ⟨J.natAbs,by rw [h,Int.natAbs_mul,Int.natAbs_natCast],?_⟩
  intro bad
  have h' : (p:ℤ) ∣ (a:ℤ)^(p-1) := by
    rw [show (a:ℤ)^(p-1)=J-(p:ℤ)*((u:ℤ)*L+(u:ℤ)^2*M) by dsimp [J]; ring]
    exact dvd_sub (Int.natCast_dvd.mpr bad) (dvd_mul_right _ _)
  have dn : p ∣ a^(p-1) := by exact_mod_cast h'
  exact ap (hp.dvd_of_dvd_pow dn)

lemma index_shape {a S p k C : ℕ} {D : ℤ} (hp : p.Prime) (lo : 5 ≤ p)
    (co : a.Coprime S) (pos : 0 < S) (ev : k=0 ∨ 2 ∣ S)
    (hd : Leading a S p D) (eq : S*D.natAbs = 2^k*C^p) :
    ∃ r U : ℕ, (r=1 ∨ r=p) ∧ 0 < U ∧ S=2^k*r^(p-1)*U^p := by
  have div : 2^k ∣ S := by
    rcases ev with hk|he
    · simp [hk]
    have oc : Nat.Coprime 2 D.natAbs := Nat.prime_two.coprime_iff_not_dvd.mpr <| by
      intro h
      have := joint_prime hp co hd Nat.prime_two he h
      omega
    exact (oc.pow_left k).dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right _ _)
  obtain ⟨T,hT⟩ := div
  have e : T*D.natAbs=C^p := by
    apply mul_left_cancel₀ (show 2^k ≠ (0:ℕ) by positivity)
    rw [←mul_assoc,←hT,eq]
  have dt : T ∣ S := by rw [hT]; exact dvd_mul_left _ _
  have finish (r U : ℕ) (rr : r=1 ∨ r=p) (h : T=r^(p-1)*U^p) :
      ∃ b V : ℕ, (b=1 ∨ b=p) ∧ 0 < V ∧ S=2^k*b^(p-1)*V^p := by
    refine ⟨r,U,rr,?_,by rw [hT,h,mul_assoc]⟩
    by_contra! he
    rw [hT,h,show U=0 by omega,zero_pow hp.ne_zero,mul_zero,mul_zero] at pos
    omega
  by_cases sp : p ∣ S
  · obtain ⟨J,hJ,jp⟩ := unramified_quotient hp co hd sp
    have tc : (T*p).Coprime J := by
      apply Nat.Coprime.mul_left _ (hp.coprime_iff_not_dvd.mpr jp)
      apply Nat.coprime_of_dvd
      intro q hq qt qj
      have qd : q ∣ D.natAbs := by rw [hJ]; exact dvd_mul_of_dvd_right qj _
      have := joint_prime hp co hd hq (qt.trans dt) qd
      exact jp (this ▸ qj)
    obtain ⟨W,hW⟩ := unmix tc (show T*p*J=C^p by rw [mul_assoc,←hJ,e])
    have pw : p ∣ W := hp.dvd_of_dvd_pow (hW ▸ (dvd_mul_left p T))
    obtain ⟨U,hU⟩ := pw
    refine finish p U (.inr rfl) ?_
    apply mul_right_cancel₀ hp.ne_zero
    rw [hW,hU,mul_pow,mul_right_comm (p^(p-1)),←pow_succ,Nat.sub_add_cancel hp.pos]
  have tc : T.Coprime D.natAbs := by
    apply Nat.coprime_of_dvd
    intro q hq qt qd
    have h := joint_prime hp co hd hq (qt.trans dt) qd
    exact sp (h ▸ qt.trans dt)
  obtain ⟨U,hU⟩ := unmix tc e
  exact finish 1 U (.inl rfl) (by simpa using hU)

end CatalanOdd

namespace CatalanOdd

structure RealData (p : ℕ) where
  A : ℕ
  S : ℕ
  C : ℕ
  k : ℕ
  r : ℕ
  U : ℕ
  large : 1 < A
  pos : 0 < S
  ne : S ≠ A
  cp : 0 < C
  sm : S < 2*A
  co : A.Coprime ((S:ℤ)-A).natAbs
  kk : k=1 ∨ k=p-2
  rr : r=1 ∨ r=p
  up : 0 < U
  hs : S=2^k*r^(p-1)*U^p
  he : (A:ℤ)^p+((S:ℤ)-A)^p=2^k*(C:ℤ)^p

lemma real_shape {A S C p k : ℕ} (hp : p.Prime) (lo : 5 ≤ p)
    (ap : 1 < A) (pos : 0 < S) (ne : S ≠ A) (cp : 0 < C) (sm : S < 2*A)
    (co : A.Coprime ((S:ℤ)-A).natAbs) (cs : A.Coprime S) (ev : 2 ∣ S)
    (kk : k=1 ∨ k=p-2) (he : (A:ℤ)^p+((S:ℤ)-A)^p=2^k*(C:ℤ)^p) :
    Nonempty (RealData p) := by
  obtain ⟨L,M,e⟩ := third_order (-(A:ℤ)) (S:ℤ) hp lo
  have odd := hp.odd_of_ne_two (by omega)
  have ev' : Even (p-1) := by obtain ⟨n,hn⟩ := odd; exact ⟨n,by omega⟩
  rw [odd.neg_pow,ev'.neg_pow,show -(A:ℤ)+(S:ℤ)=(S:ℤ)-A by ring] at e
  let D := (p:ℤ)*(A:ℤ)^(p-1)+(p:ℤ)*(S:ℤ)*L+(S:ℤ)^2*M
  have eq : (S:ℤ)*D=2^k*(C:ℤ)^p := by dsimp [D];linear_combination he-e
  have ep : S*D.natAbs=2^k*C^p := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,show (2:ℤ).natAbs=2 by decide] using
      congrArg Int.natAbs eq
  obtain ⟨r,U,rr,up,hs⟩ := index_shape hp lo cs pos (Or.inr ev) ⟨L,M,rfl⟩ ep
  exact ⟨⟨A,S,C,k,r,U,ap,pos,ne,cp,sm,co,kk,rr,up,hs,he⟩⟩

lemma real_diff {A B C p k : ℕ} (hp : p.Prime) (lo : 5 ≤ p)
    (bp : 0 < B) (cp : 0 < C) (co : A.Coprime B) (oa : ¬ 2 ∣ A) (ob : ¬ 2 ∣ B)
    (kk : k=1 ∨ k=p-2) (e : A^p = B^p+2^k*C^p) :
    Nonempty (RealData p) := by
  have ab : B < A := by
    by_contra! h
    have a := Nat.pow_le_pow_left h p
    have : 0 < 2^k*C^p := by positivity
    omega
  have diff : ((A-B:ℕ):ℤ)-(A:ℤ)= -(B:ℤ) := by omega
  refine real_shape hp lo (k:=k) (A:=A) (S:=A-B) (by omega) (by omega) (by omega)
    cp (by omega) ?_ ((Nat.coprime_self_sub_right ab.le).mpr co) (by omega) kk ?_
  · rw [diff,Int.natAbs_neg,Int.natAbs_natCast]
    exact co
  · rw [diff,(hp.odd_of_ne_two (by omega)).neg_pow]
    have hh : (A:ℤ)^p=(B:ℤ)^p+2^k*(C:ℤ)^p := by exact_mod_cast e
    linear_combination hh

lemma real_sum {A B C p k : ℕ} (hp : p.Prime) (lo : 5 ≤ p)
    (ap : 0 < A) (bp : 0 < B) (cp : 0 < C) (co : A.Coprime B)
    (oa : ¬ 2 ∣ A) (ob : ¬ 2 ∣ B) (ne : A ≠ B)
    (kk : k=1 ∨ k=p-2) (e : A^p+B^p=2^k*C^p) :
    Nonempty (RealData p) := by
  have step (a b : ℕ) (ab : b < a) (bp' : 0 < b) (cd : a.Coprime b)
      (ee : 2 ∣ a+b) (h : a^p+b^p=2^k*C^p) : Nonempty (RealData p) := by
    refine real_shape hp lo (A:=a) (S:=a+b) (by omega) (by omega) (by omega)
      cp (by omega) ?_ (Nat.coprime_self_add_right.mpr cd) ee kk ?_
    · rw [show ((a+b:ℕ):ℤ)-(a:ℤ)=b by omega,Int.natAbs_natCast]
      exact cd
    · rw [show ((a+b:ℕ):ℤ)-(a:ℤ)=b by omega]
      exact_mod_cast h
  rcases lt_or_gt_of_ne ne with h|h
  · exact step B A h ap co.symm (by omega) (by rw [add_comm];exact e)
  exact step A B h bp co (by omega) e

lemma odd_halves {U V t s p : ℕ} (hp : p.Prime) (lo : 5 ≤ p)
    (tp : 0 < t) (_vp : 0 < V) (lt : V < U)
    (ou : ¬ 2 ∣ U) (ov : ¬ 2 ∣ V) (cp : U.Coprime V)
    (eq : U*V=s^p) (rel : U+V=2*t^p ∨ U=V+2*t^p) :
    Nonempty (RealData p) := by
  obtain ⟨a,ha⟩ := unmix cp eq
  obtain ⟨b,hb⟩ := unmix cp.symm (show V*U=s^p by rw [mul_comm];exact eq)
  have da : a ∣ U := by rw [ha]; exact dvd_pow_self _ hp.ne_zero
  have db : b ∣ V := by rw [hb]; exact dvd_pow_self _ hp.ne_zero
  have cab : a.Coprime b := Nat.Coprime.of_dvd da db cp
  have oa : ¬ 2 ∣ a := fun d => ou (d.trans da)
  have ob : ¬ 2 ∣ b := fun d => ov (d.trans db)
  have bp := root_pos hp.pos (show 0 < b^p by omega)
  rcases rel with h|h
  · have ne : a ≠ b := by intro e;rw [e] at ha;omega
    exact real_sum hp lo (k:=1) (root_pos hp.pos (show 0 < a^p by omega)) bp tp cab oa ob ne
      (.inl rfl) (by rw [pow_one,←ha,←hb];exact h)
  exact real_diff hp lo (k:=1) bp tp cab oa ob (.inl rfl) (by rw [pow_one,←ha,←hb];exact h)

lemma even_halves {E O t s p : ℕ} (hp : p.Prime) (lo : 5 ≤ p)
    (tp : 0 < t) (hst : s.Coprime t) (ep : 0 < E) (_op : 0 < O)
    (oo : ¬ 2 ∣ O) (co : E.Coprime O)
    (eq : 4*(E*O)=s^p) (rel : E+O=t^p ∨ O=t^p+E ∨ E=t^p+O) :
    Nonempty (RealData p) := by
  have sd : 2 ∣ s := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ s^p by omega)
  have ot : ¬ 2 ∣ t := fun d => no_common hst Nat.prime_two sd d
  obtain ⟨j,hj⟩ := sd
  have eq' : E*O=2^(p-2)*j^p := by
    apply mul_left_cancel₀ (by decide : (4:ℕ) ≠ 0)
    rw [eq,hj,mul_pow,←mul_assoc,show (4:ℕ)=2^2 by decide,←pow_add,Nat.add_sub_of_le (by omega : 2 ≤ p)]
  have e2 : 2^(p-2) ∣ E := by
    apply ((Nat.prime_two.coprime_iff_not_dvd.mpr oo).pow_left (p-2)).dvd_of_dvd_mul_right
    rw [eq']
    exact dvd_mul_right _ _
  obtain ⟨F,hF⟩ := e2
  have fc : F.Coprime O := Nat.Coprime.of_dvd_left (by rw [hF];exact dvd_mul_left _ _) co
  have eqf : F*O = j^p := by
    apply mul_left_cancel₀ (show 2^(p-2) ≠ (0:ℕ) by positivity)
    rw [←mul_assoc,←hF,eq']
  obtain ⟨c,hc⟩ := unmix fc eqf
  obtain ⟨b,hb⟩ := unmix fc.symm (show O*F=j^p by rw [mul_comm];exact eqf)
  have ec : E=2^(p-2)*c^p := by rw [hF,hc]
  have cp : 0 < c := by
    by_contra! h
    rw [ec,show c=0 by omega,zero_pow hp.ne_zero,mul_zero] at ep
    omega
  have bp := root_pos hp.pos (show 0 < b^p by omega)
  have db : b ∣ O := by rw [hb]; exact dvd_pow_self _ hp.ne_zero
  have ob : ¬ 2 ∣ b := fun d => oo (d.trans db)
  have os : O ∣ s^p := by rw [←eq];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have bt : b.Coprime t := Nat.Coprime.of_dvd_left (db.trans os) (hst.pow_left p)
  rcases rel with h|h|h
  · exact real_diff hp lo bp cp bt.symm ot ob (.inr rfl) (by omega)
  · exact real_diff hp lo tp cp bt ob ot (.inr rfl) (by omega)
  have ne : t ≠ b := by
    intro he
    have e4 : 4 ∣ E := by
      rw [ec]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ p-2 by omega)) _
    rw [he,←hb] at h
    omega
  exact real_sum hp lo tp bp cp bt.symm ot ob ne (.inr rfl) (by omega)

lemma difference {x y t s p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (tp : 0 < t)
    (hst : s.Coprime t) (yp : 0 < y) (xy : y < x) (co : x.Coprime y)
    (eq : x^2=y^2+s^p) (kind : x=t^p ∨ y=t^p) : Nonempty (RealData p) := by
  let U := x+y
  let V := x-y
  have u : U=x+y := rfl
  have v : V+y=x := Nat.sub_add_cancel xy.le
  have eq' : U*V=s^p := by
    rw [u]
    nlinarith only [eq,congrArg (fun a => (x+y)*a) v]
  by_cases even : 2 ∣ U
  · obtain ⟨m,hm⟩ := even
    obtain ⟨n,hn⟩ := (show 2 ∣ V by omega)
    have co' : m.Coprime n := by
      apply Nat.coprime_of_dvd
      intro q hq qm qn
      refine no_common co hq ?_ ?_
      · rw [show x=m+n by omega]; exact dvd_add qm qn
      · rw [show y=m-n by omega]; exact Nat.dvd_sub qm qn
    have op : ¬2 ∣ m ∨ ¬2 ∣ n := by
      by_cases h : 2 ∣ m
      · exact .inr (fun d => no_common co' Nat.prime_two h d)
      · exact .inl h
    have j : 4*(m*n)=s^p := by rw [←eq',hm,hn];ring
    rcases op with om|on
    · refine even_halves hp lo tp hst (by omega : 0 < n) (by omega : 0 < m) om co'.symm
        (by rw [mul_comm n m];exact j) ?_
      omega
    · exact even_halves hp lo tp hst (by omega : 0 < m) (by omega : 0 < n) on co' j (by omega)
  have ov : ¬2 ∣ V := by omega
  have cp : U.Coprime V := by
    apply Nat.coprime_of_dvd
    intro q hq qu qv
    have q2 : ¬q ∣ 2 := by
      intro d
      have h := (Nat.prime_two.dvd_iff_eq hq.ne_one).mp d
      exact even (h.symm ▸ qu)
    have dx : q ∣ 2*x := by rw [show 2*x=U+V by omega];exact dvd_add qu qv
    have dy : q ∣ 2*y := by rw [show 2*y=U-V by omega];exact Nat.dvd_sub qu qv
    exact no_common co hq ((hq.dvd_mul.mp dx).resolve_left q2) ((hq.dvd_mul.mp dy).resolve_left q2)
  exact odd_halves hp lo tp (by omega : 0 < V) (by omega : V < U) even ov cp eq' (by omega)

theorem real_reduce {w s t p : ℕ} (hw : 0 < w) (hs : 0 < s) (ht : 0 < t)
    (hwt : w.Coprime t) (hst : s.Coprime t) (hp : p.Prime) (h5 : 5 ≤ p)
    (eq : w^2=t^(2*p)+s^p ∨ t^(2*p)=w^2+s^p) : Nonempty (RealData p) := by
  have wt := hwt.pow_right p
  have sp : 0 < s^p := by positivity
  have tp : 0 < t^p := by positivity
  rw [mul_comm 2 p,pow_mul] at eq
  rcases eq with h|h
  · have lt : t^p < w := by
      by_contra! b
      have := Nat.pow_le_pow_left b 2
      omega
    exact difference hp h5 ht hst tp lt wt h (.inr rfl)
  have lt : w < t^p := by
    by_contra! b
    have := Nat.pow_le_pow_left b 2
    omega
  exact difference hp h5 ht hst hw lt wt.symm h (.inl rfl)

end CatalanOdd

namespace CatalanOdd

structure GaussData (p s : ℕ) where
  a : ℕ
  b : ℕ
  r : ℕ
  U : ℕ
  sc : 4 ≤ s
  od : ¬ 2 ∣ s
  ap : 0 < a
  bp : 0 < b
  ns : a^2+b^2=s
  rr : r=1 ∨ r=p
  up : 0 < U
  hb : b=r^(p-1)*U^p
  he : ∃ z : ℤ, ((⟨(a:ℤ),(b:ℤ)⟩ : GaussianInt)^p).im=z^p

private lemma square_four (a : ℕ) : (2 ∣ a ∧ a^2 % 4 = 0) ∨ a^2 % 4 = 1 := by
  let b := a/2
  rcases (show a=2*b ∨ a=2*b+1 by dsimp [b];omega) with h|h
  · left
    exact ⟨by omega,by rw [h,show (2*b)^2=4*b^2 by ring];omega⟩
  right
  rw [h,show (2*b+1)^2=4*(b^2+b)+1 by ring]
  omega

lemma sum_info {w s t p : ℕ} (hw : 0 < w) (hs : 0 < s) (ht : 0 < t)
    (hwt : w.Coprime t) (hp : p.Prime) (h5 : 5 ≤ p)
    (eq : w^2+(t^p)^2=s^p) : 4 ≤ s ∧ ¬2 ∣ s := by
  have w4 := square_four w
  have t4 := square_four (t^p)
  have os : ¬2 ∣ s := by
    intro d
    have dp : 4 ∣ s^p := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow s (by omega : 2 ≤ p))
    exact no_common hwt Nat.prime_two (by omega) (Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ t^p by omega))
  refine ⟨?_,os⟩
  have one : s ≠ 1 := by
    intro h
    rw [h,one_pow] at eq
    have : 0 < w^2 := by positivity
    have : 0 < (t^p)^2 := by positivity
    omega
  by_contra! lt
  have h : s=3 := by omega
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  have m : Nat.ModEq 4 (s^p) 3 := by
    rw [h,hj,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using (show Nat.ModEq 4 (3^2) 1 by decide).pow j |>.mul_right 3
  change s^p % 4 = 3 % 4 at m
  omega

namespace G

def i : GaussianInt := ⟨0,1⟩

@[simp] lemma i_re : i.re = 0 := rfl
@[simp] lemma i_im : i.im = 1 := rfl
@[simp] lemma i_star : star i = -i := by decide
@[simp] lemma i_sq : i^2 = -1 := by decide
@[simp] lemma i_four : i^4 = 1 := by decide

lemma unit_four (u : GaussianInt) (h : IsUnit u) : u^4 = 1 := by
  have eq := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) u).mpr h
  obtain ⟨a,b⟩ := u
  change a*a - -1*b*b = 1 at eq
  have la : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha : a ≤ 1 := by nlinarith [sq_nonneg b]
  have lb : -1 ≤ b := by nlinarith [sq_nonneg a]
  have hb : b ≤ 1 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> first | decide | omega

lemma absorb {a b c : GaussianInt} {p : ℕ} (hp : Odd p) (cop : IsCoprime a b)
    (eq : a*b = c^p) : ∃ z : GaussianInt, z^p = a := by
  obtain ⟨z,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' cop eq
  refine ⟨z*(u:GaussianInt)^p,?_⟩
  rw [mul_pow, ← pow_mul]
  obtain ⟨k, rfl⟩ := hp
  rwa [show (2*k+1)*(2*k+1) = 4*(k^2+k)+1 by ring,
    pow_succ (u:GaussianInt) (4*(k^2+k)), pow_mul (u:GaussianInt) 4 (k^2+k),
    unit_four _ u.isUnit, one_pow, one_mul]

private lemma cast_co {x y : ℕ} (co : x.Coprime y) : IsCoprime (x:GaussianInt) (y:GaussianInt) := by
  have h := Nat.gcd_eq_gcd_ab x y
  rw [co.gcd_eq_one] at h
  have hg := congrArg (fun r : ℤ => (r:GaussianInt)) h
  push_cast at hg
  exact ⟨(Nat.gcdA x y : GaussianInt),(Nat.gcdB x y : GaussianInt),by linear_combination -hg⟩

lemma split {w T s p : ℕ} (hp : Odd p) (co : T.Coprime s)
    (os : ¬2 ∣ s) (eq : w^2+T^2=s^p) :
    ∃ z : GaussianInt, z^p=⟨(w:ℤ),(T:ℤ)⟩ ∧ z.re.natAbs^2+z.im.natAbs^2=s := by
  let a : GaussianInt := ⟨(w:ℤ),(T:ℤ)⟩
  have ea : a.norm=(s:ℤ)^p := by
    rw [←Nat.cast_pow,←eq,Zsqrtd.norm_def]
    dsimp [a]
    ring
  have prod : a*star a=(s:GaussianInt)^p := by
    rw [←Zsqrtd.norm_eq_mul_conj,ea]
    push_cast
    rfl
  have diff : -i*(a-star a)=((2*T:ℕ):GaussianInt) := by
    ext <;> simp [a]
    ring
  have cc : IsCoprime a (star a) := by
    have cc' := ((Nat.prime_two.coprime_iff_not_dvd.mpr os).mul_left co).symm.pow_left p
    obtain ⟨r,u,h⟩ := cast_co cc'
    rw [Nat.cast_pow,←prod,←diff] at h
    refine ⟨r*star a-u*i,u*i,?_⟩
    linear_combination h
  obtain ⟨z,hz⟩ := absorb hp cc prod
  have hn : z.norm^p=(s:ℤ)^p := by
    rw [←show (z^p).norm=z.norm^p from map_pow (Zsqrtd.normMonoidHom (d := -1)) z p,hz,ea]
  have nz : p ≠ 0 := by obtain ⟨k,hk⟩ := hp;omega
  have kn := (pow_left_inj₀ (GaussianInt.norm_nonneg z) (show 0 ≤ (s:ℤ) by omega) nz).mp hn
  refine ⟨z,hz,?_⟩
  rw [sq,sq,←GaussianInt.natAbs_norm_eq,kn,Int.natAbs_natCast]

lemma orient {w T p : ℕ} {z : GaussianInt} (hp : Odd p)
    (hz : z^p=⟨(w:ℤ),(T:ℤ)⟩) :
    ((⟨(z.re.natAbs:ℤ),(z.im.natAbs:ℤ)⟩:GaussianInt)^p).im=T ∨
    ((⟨(z.re.natAbs:ℤ),(z.im.natAbs:ℤ)⟩:GaussianInt)^p).im= -(T:ℤ) := by
  let u : GaussianInt := ⟨(z.re.natAbs:ℤ),(z.im.natAbs:ℤ)⟩
  change (u^p).im=T ∨ (u^p).im= -(T:ℤ)
  by_cases ha : 0 ≤ z.re
  · by_cases hb : 0 ≤ z.im
    · have h : u=z := by ext <;> dsimp [u] <;> omega
      left;rw [h,hz]
    · have h : u=star z := by ext <;> simp [u] <;> omega
      right;rw [h,←star_pow,hz,Zsqrtd.im_star]
  by_cases hb : 0 ≤ z.im
  · have h : u= -star z := by ext <;> simp [u] <;> omega
    left;rw [h,hp.neg_pow,←star_pow,hz,Zsqrtd.im_neg,Zsqrtd.im_star,neg_neg]
  have h : u= -z := by ext <;> simp [u] <;> omega
  right;rw [h,hp.neg_pow,hz,Zsqrtd.im_neg]

lemma shape {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (a b : ℕ) :
    ∃ D : ℤ, Leading a b p D ∧
      ((⟨(a:ℤ),(b:ℤ)⟩ : GaussianInt)^p).im=(b:ℤ)*D := by
  obtain ⟨L,M,e⟩ := third_order (a:GaussianInt) ((b:GaussianInt)*i) hp lo
  have id : (a:GaussianInt)+(b:GaussianInt)*i = ⟨(a:ℤ),(b:ℤ)⟩ := by ext <;> simp
  rw [id,←Nat.cast_pow,←Nat.cast_pow,show ((b:GaussianInt)*i)^2 =
    (b:GaussianInt)*i*((b:GaussianInt)*i) by ring] at e
  refine ⟨(p:ℤ)*(a:ℤ)^(p-1)+(p:ℤ)*(b:ℤ)*(-L.im)+(b:ℤ)^2*(-M.re),⟨-L.im,-M.re,rfl⟩,?_⟩
  rw [e]
  simp only [Zsqrtd.im_add,Zsqrtd.re_add,Zsqrtd.im_mul,Zsqrtd.re_mul,Zsqrtd.re_natCast,
    Zsqrtd.im_natCast,i_re,i_im]
  push_cast
  ring

end G

theorem gauss_reduce {w s t p : ℕ} (hw : 0 < w) (hs : 0 < s) (ht : 0 < t)
    (hwt : w.Coprime t) (hst : s.Coprime t) (hp : p.Prime) (h5 : 5 ≤ p)
    (eq : w^2+(t^p)^2=s^p) : Nonempty (GaussData p s) := by
  obtain ⟨sc,os⟩ := sum_info hw hs ht hwt hp h5 eq
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨z, hz, hn⟩ := G.split odd (hst.symm.pow_left p) os eq
  let a := z.re.natAbs
  let b := z.im.natAbs
  change a^2+b^2=s at hn
  have ap : 0 < a := by
    by_contra! h
    have ha : z.re = 0 := by dsimp [a] at h;omega
    have he : star z= -z := by ext <;> simp [ha]
    have he' := congrArg (fun y : GaussianInt => (y^p).re) he
    rw [←star_pow,odd.neg_pow,hz,Zsqrtd.re_star,Zsqrtd.re_neg] at he'
    change (w:ℤ)= -(w:ℤ) at he'
    omega
  let v : GaussianInt := ⟨(a:ℤ),(b:ℤ)⟩
  have e : (v^p).im=((t^p:ℕ):ℤ) ∨ (v^p).im= -((t^p:ℕ):ℤ) := G.orient odd hz
  have e' : ∃ y : ℤ, (v^p).im=y^p := by
    rcases e with h|h
    · exact ⟨(t:ℤ),by rw [h,Nat.cast_pow]⟩
    exact ⟨-(t:ℤ),by rw [h,Nat.cast_pow,odd.neg_pow]⟩
  obtain ⟨D,lead,hD⟩ := G.shape hp h5 a b
  have prod : b*D.natAbs=t^p := by
    change (v^p).im=(b:ℤ)*D at hD
    rw [hD] at e
    rcases e with h|h
    · simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs h
    simpa only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] using congrArg Int.natAbs h
  have bp : 0 < b := by
    have po : 0 < t^p := by positivity
    by_contra! h
    rw [show b=0 by omega,zero_mul] at prod
    omega
  have co : a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro q hq qa qb
    apply no_common hst hq
    · rw [←hn]
      exact dvd_add (dvd_pow qa (by decide : (2:ℕ) ≠ 0)) (dvd_pow qb (by decide : (2:ℕ) ≠ 0))
    exact hq.dvd_of_dvd_pow (show q ∣ t^p by rw [←prod];exact dvd_mul_of_dvd_left qb _)
  obtain ⟨r,U,rr,up,hb⟩ := index_shape (k:=0) (C:=t) hp h5 co bp (.inl rfl) lead (by simpa using prod)
  exact ⟨⟨a,b,r,U,sc,os,ap,bp,hn,rr,up,by simpa using hb,e'⟩⟩

end CatalanOdd
