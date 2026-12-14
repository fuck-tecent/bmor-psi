import Conjectures.PlanarJacobian.Corner10Part25RemainingBranch.Core

namespace Corner1025Step
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k]
abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
abbrev Idx := Fin 2 →₀ ℕ

noncomputable abbrev twistedJac (D E : ℕ) (P Q : A k) : A k :=
  (X 0*pderiv 0 P-(D:A k)*P)*pderiv 1 Q - pderiv 1 P*(X 0*pderiv 0 Q-(E:A k)*Q)

structure State (k : Type*) [Field k] (a b l m n : ℕ) where
  P : A k
  Q : A k
  c : k
  hc : c ≠ 0
  hpos : l < a*(m+n)
  pTop : P.coeff (Finsupp.single 1 (b*m)) ≠ 0
  qTop : Q.coeff (Finsupp.single 1 (b*n)) ≠ 0
  pOrder : ∀ e ∈ P.support, e 0=0 → b*m ≤ e 1
  qOrder : ∀ e ∈ Q.support, e 0=0 → b*n ≤ e 1
  equation : (X 0*pderiv 0 P-((a*m:ℕ):A k)*P)*pderiv 1 Q -
    pderiv 1 P*(X 0*pderiv 0 Q-((a*n:ℕ):A k)*Q) = C c*X 0^(a*(m+n)-l)

theorem first_direction {a b l m n : ℕ} (R : State k a b l m n)
    (hm : 1 < m) (hn : 1 < n) (hb : 0 < b) (above : a < l*b) (width : l*b ≤ a+b) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ v.Coprime u ∧ u*(b*(m+n)-1) < (a*(m+n)-l)*v ∧
      (∀ e ∈ R.P.support, u*(b*m) ≤ v*e 0+u*e 1) ∧
      (∀ e ∈ R.Q.support, u*(b*n) ≤ v*e 0+u*e 1) ∧
      ((∃ e ∈ R.P.support, e 1 < b*m ∧ v*e 0+u*e 1=u*(b*m)) ∨
       (∃ e ∈ R.Q.support, e 1 < b*n ∧ v*e 0+u*e 1=u*(b*n))) := by
  have ne := Corner1025Critical.earlier_point R.P R.Q a b l m n hm hn hb R.hpos above width R.c R.hc R.equation
  let U := a*(m+n)-l
  let V := b*(m+n)-1
  have hV : 0 < V := by
    have ar := Nat.mul_le_mul_right (m+n) hb
    dsimp [V]; omega
  obtain ⟨s,hs,hlt,p,q,more⟩ := Corner1025Critical.first_slope R.P R.Q (b*m) (b*n) U V hV R.pOrder R.qOrder ne
  let u := s.num.natAbs
  let v := s.den
  have hv : 0 < v := s.den_pos
  have hu' := Rat.num_pos.mpr hs
  have hu : 0 < u := Int.natAbs_pos.mpr hu'.ne'
  have split : s=(u:ℚ)/v := by
    change s = (s.num.natAbs:ℚ)/s.den
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hu',Rat.num_div_den]
  rw [split] at hlt p q more
  have frac (e : Idx) (D : ℕ) : ((u:ℚ)/v)*D ≤ e 0 + ((u:ℚ)/v)*e 1 ↔
      u*D ≤ v*e 0+u*e 1 := by
    have hv' : (0:ℚ)<v := by exact_mod_cast hv
    field_simp
    norm_cast
  have touch (e : Idx) (D : ℕ) (h : ((u:ℚ)/v)*D=e 0+((u:ℚ)/v)*e 1) :
      v*e 0+u*e 1=u*D := by
    have hv' : (0:ℚ)<v := by exact_mod_cast hv
    field_simp at h
    have hh : u*D=v*e 0+u*e 1 := by exact_mod_cast h
    exact hh.symm
  refine ⟨u,v,hu,hv,s.reduced.symm,?_,fun e he=>(frac _ _).mp (p e he),
    fun e he=>(frac _ _).mp (q e he),?_⟩
  · have eq := (div_lt_div_iff₀ (show (0:ℚ)<v by exact_mod_cast hv)
      (show (0:ℚ)<V by exact_mod_cast hV)).mp hlt
    exact_mod_cast eq
  · rcases more with ⟨e,he,low,hit⟩ | ⟨e,he,low,hit⟩
    · exact Or.inl ⟨e,he,low,touch _ _ hit⟩
    · exact Or.inr ⟨e,he,low,touch _ _ hit⟩

private theorem base_diff (P : A k) :
    CornerEulerBridge.base (pderiv 1 P) = (CornerEulerBridge.base P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [CornerEulerBridge.base]
  | add p q hp hq =>
    unfold CornerEulerBridge.base at *
    simp only [map_add,Polynomial.derivative_add,hp,hq]
  | mul_X p j hp =>
    unfold CornerEulerBridge.base at *
    fin_cases j <;> simp [pderiv_mul,pderiv_X,Pi.single_apply,Polynomial.derivative_mul] at hp ⊢ <;> rw [hp] <;> ring

theorem base_wronskian (P Q : A k) (a m n e : ℕ) (c : k) (ha : 0 < a) (he : 0 < e)
    (eq : (X 0*pderiv 0 P-((a*m : ℕ):A k)*P)*pderiv 1 Q -
      pderiv 1 P*(X 0*pderiv 0 Q-((a*n : ℕ):A k)*Q) = C c*X 0^e) :
    let p := CornerEulerBridge.base P
    let q := CornerEulerBridge.base Q
    Polynomial.C (m:k)*p*q.derivative=Polynomial.C (n:k)*p.derivative*q := by
  let ι : A k →+* Polynomial k := eval₂Hom Polynomial.C ![0,Polynomial.X]
  have h := congrArg ι eq
  have h0 : ι (X 0)=0 := by simp [ι]
  have dP : ι (pderiv 1 P)=(ι P).derivative := base_diff P
  have dQ : ι (pderiv 1 Q)=(ι Q).derivative := base_diff Q
  simp only [map_sub,map_mul,map_natCast,map_pow,h0,dP,dQ,zero_mul,zero_sub,zero_pow he.ne',mul_zero] at h
  change Polynomial.C (m:k)*ι P*(ι Q).derivative=Polynomial.C (n:k)*(ι P).derivative*ι Q
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr ha.ne' : (a:Polynomial k)≠0)
  simp only [map_natCast]
  push_cast at h
  linear_combination -h

end Corner1025Step

namespace Corner1025Step
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

private theorem support_order (P : A k) (M : ℕ)
    (h : ∀ j < M, P.coeff (Finsupp.single 1 j)=0)
    (e : Idx) (mem : e ∈ P.support) (zero : e 0=0) : M ≤ e 1 := by
  by_contra! lo
  have ee : e=Finsupp.single 1 (e 1) := by
    ext i; fin_cases i <;> simp [Finsupp.single_apply,zero]
  have z := h _ lo
  rw [←ee] at z
  exact (MvPolynomial.mem_support_iff.mp mem) z

theorem frozen_state (P Q : A k) (m n : ℕ) (hm : 1 < m) (hn : 1 < n) (cop : m.Coprime n)
    (hp : Corner1025Face.edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m))
    (hq : Corner1025Face.edge Q ![4,-1] (15*(n:ℤ)) (4*n,n) (10*n,25*n))
    (hj : IsUnit (Corner1025Chart.J P Q)) : Nonempty (State k 15 6 3 m n) := by
  obtain ⟨ell,_,p,q⟩ := CornerFrozenStart.start_cover P Q m n hm hn cop hp hq hj
  obtain ⟨c,hc,jac⟩ := isUnit_iff_eq_C_of_isReduced.mp hj
  have bd {R : A k} {t : ℕ}
      (H : Corner1025Face.edge R ![4,-1] (15*(t:ℤ)) (4*t,t) (10*t,25*t))
      (e : Idx) (he : e ∈ R.support) : 4*e 0 ≤ 15*t+e 1 := by
    have h := (H.2.2.2.2 _ he).1
    change 4*(e 0:ℤ)+(-1)*(e 1:ℤ) ≤ 15*(t:ℤ) at h
    omega
  have d : 15*m=15*m-1+1 := by omega
  have e : 15*n=15*n-1+1 := by omega
  have h := Corner1025Chart.cover_keller (15*m-1) (15*n-1) P Q c
    (by rw [←d]; exact bd hp) (by rw [←e]; exact bd hq) (by omega) jac
  rw [← d, ← e, ← Nat.mul_add] at h
  have eq : twistedJac (15*m) (15*n) (Corner1025Chart.cover (15*m) P)
      (Corner1025Chart.cover (15*n) Q) = C (-4*c)*X 0^(15*(m+n)-3) := by
    refine h.trans ?_
    simp only [map_mul,map_neg,map_ofNat]
    ring
  have nonzero : (-4*c:k)≠0 := mul_ne_zero (by norm_num) hc.ne_zero
  refine ⟨?_⟩
  exact {
    P := CornerFrozenStart.shift ell (Corner1025Chart.cover (15*m) P)
    Q := CornerFrozenStart.shift ell (Corner1025Chart.cover (15*n) Q)
    c := -4*c
    hc := nonzero
    hpos := by omega
    pTop := p.2.1
    qTop := q.2.1
    pOrder := support_order _ _ p.2.2
    qOrder := support_order _ _ q.2.2
    equation := Corner1025Chart.translate_jac _ _ _ _ _ _ ell eq }

end Corner1025Step

namespace Corner1025Step
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

theorem face_data (T U : A k) (d b m n : ℕ) (c : k) (N : ℕ)
    (hd : 0 < d) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) (cop : m.Coprime n) (pos : 0 < N)
    (pD : (CornerEulerBridge.base T).natDegree=b*m)
    (qD : (CornerEulerBridge.base U).natDegree=b*n)
    (eq : (X 0*pderiv 0 T-((d*m:ℕ):A k)*T)*pderiv 1 U -
      pderiv 1 T*(X 0*pderiv 0 U-((d*n:ℕ):A k)*U)=C c*X 0^N) :
    ∃ H : Polynomial k, ∃ α β : k, H.natDegree=b ∧ α≠0 ∧ β≠0 ∧
      CornerEulerBridge.base T=Polynomial.C α*H^m ∧ CornerEulerBridge.base U=Polynomial.C β*H^n := by
  have nz₁ : CornerEulerBridge.base T≠0 := by rintro h; rw [h,Polynomial.natDegree_zero] at pD; exact (Nat.mul_pos hb hm).ne pD
  have nz₂ : CornerEulerBridge.base U≠0 := by rintro h; rw [h,Polynomial.natDegree_zero] at qD; exact (Nat.mul_pos hb hn).ne qD
  exact CornerEdgePower.common_face _ _ m n b hm hn cop nz₁ nz₂ pD (base_wronskian T U d m n N c hd pos eq)

theorem projected_solution (P Q : A k) (d e K v height : ℕ) (c : k)
    (hd : K < d) (hK : 0 < K) (hp : CornerEulerBridge.base P≠0)
    (residues : ∀ j ∈ (CornerEulerBridge.base P).support, j ≡ height [MOD v])
    (eq : (X 0*pderiv 0 P-(d:A k)*P)*pderiv 1 Q -
      pderiv 1 P*(X 0*pderiv 0 Q-(e:A k)*Q)=C c*X 0^(d+e-K)) :
    ∃ G : Polynomial k, (∀ j, G.coeff j≠0 → j ≡ 1 [MOD v]) ∧
      Polynomial.C (d:k)*CornerEulerBridge.base P*G.derivative-
      Polynomial.C (K:k)*(CornerEulerBridge.base P).derivative*G=Polynomial.C (-c)*CornerEulerBridge.base P := by
  obtain ⟨g,hg⟩ := CornerEulerBridge.polynomial_euler P Q d e K (-c) hd hK hp (by
    simpa using eq)
  exact CornerEulerProjection.project_euler v height _ g d K (-c)
    (fun i h => residues _ (Polynomial.mem_support_iff.mpr h)) hg

end Corner1025Step

namespace Corner1025Step
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- The original two frozen edges and the unit Jacobian force an actual second
contact in the ordinary polynomial chart. -/
theorem frozen_next_face (P Q : A k) (m n : ℕ) (hm : 1 < m) (hn : 1 < n) (cop : m.Coprime n)
    (hp : Corner1025Face.edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m))
    (hq : Corner1025Face.edge Q ![4,-1] (15*(n:ℤ)) (4*n,n) (10*n,25*n))
    (hj : IsUnit (Corner1025Chart.J P Q)) :
    ∃ (R : State k 15 6 3 m n) (u v : ℕ), 0 < u ∧ 0 < v ∧ v.Coprime u ∧
      u*(6*(m+n)-1) < (15*(m+n)-3)*v ∧
      (CornerTiltBase.face v u (6*m) R.P).natDegree=6*m ∧
      (CornerTiltBase.face v u (6*n) R.Q).natDegree=6*n ∧
      ((∀ (α : k) (i : ℕ), CornerTiltBase.face v u (6*m) R.P ≠ Polynomial.C α*Polynomial.X^i) ∨
       (∀ (α : k) (i : ℕ), CornerTiltBase.face v u (6*n) R.Q ≠ Polynomial.C α*Polynomial.X^i)) := by
  obtain ⟨R⟩ := frozen_state P Q m n hm hn cop hp hq hj
  obtain ⟨u,v,hu,hv,hcop,lim,p,q,more⟩ :=
    first_direction R hm hn (by decide) (by decide) (by decide)
  refine ⟨R,u,v,hu,hv,hcop,lim,(CornerTiltBase.degree_and_support _ _ _ hv hu hcop R.P p R.pTop).1,
    (CornerTiltBase.degree_and_support _ _ _ hv hu hcop R.Q q R.qTop).1,?_⟩
  exact more.elim (fun h => Or.inl (CornerTiltBase.nonmonomial _ _ _ hv R.P p R.pTop h))
    (fun h => Or.inr (CornerTiltBase.nonmonomial _ _ _ hv R.Q q R.qTop h))

end Corner1025Step

namespace Corner1025Step
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

theorem state_of_face_root (T U : A k) (a b l m n : ℕ) (x c : k)
    (hc : c ≠ 0) (hpos : l < a*(m+n)) {H : Polynomial k} {α β : k}
    (hH : H ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (order : H.rootMultiplicity x = b)
    (p : CornerEulerBridge.base T = Polynomial.C α*H^m)
    (q : CornerEulerBridge.base U = Polynomial.C β*H^n)
    (jac : twistedJac (a*m) (a*n) T U = C c*X 0^(a*(m+n)-l)) :
    Nonempty (State k a b l m n) := by
  have lift (R : A k) (i : ℕ) (s : k) (hs : s ≠ 0)
      (shape : CornerEulerBridge.base R = Polynomial.C s*H^i) :
      (CornerFrozenStart.shift x R).coeff (Finsupp.single 1 (b*i)) ≠ 0 ∧
      ∀ j < b*i, (CornerFrozenStart.shift x R).coeff (Finsupp.single 1 j) = 0 := by
    apply CornerFrozenStart.shift_axis_of_multiplicity
    · change CornerEulerBridge.base R ≠ 0
      rw [shape]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hs) (pow_ne_zero _ hH)
    · change (CornerEulerBridge.base R).rootMultiplicity x = b*i
      rw [shape,Polynomial.rootMultiplicity_C_mul hs,CornerSparse.order_pow H hH,order,Nat.mul_comm]
  have pq := lift T m α hα p
  have qq := lift U n β hβ q
  refine ⟨?_⟩
  exact {
    P := CornerFrozenStart.shift x T
    Q := CornerFrozenStart.shift x U
    c := c
    hc := hc
    hpos := hpos
    pTop := pq.1
    qTop := qq.1
    pOrder := support_order _ _ pq.2
    qOrder := support_order _ _ qq.2
    equation := Corner1025Chart.translate_jac _ _ _ _ _ _ x jac }

end Corner1025Step

namespace Corner1025Step
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {a b l m n : ℕ}

structure Tilt (R : State k a b l m n) where
  u : ℕ
  v : ℕ
  D : ℕ
  K : ℕ
  hu : 0 < u
  hv : 0 < v
  hD : 0 < D
  hK : 0 < K
  ed : a*v=u*b+D
  ek : l*v=u+K
  hpos : K<D*(m+n)
  H : Polynomial k
  deg : H.natDegree=b
  hH : H≠0
  cyclic : ∀ j ∈ H.support, j ≡ b [MOD v]
  low : H.rootMultiplicity 0<b
  width : v ∣ b-H.rootMultiplicity 0
  root : ∃ x : k, x≠0 ∧ H.IsRoot x
  c : k
  hc : c≠0
  p : Polynomial k
  q : Polynomial k
  α : k
  β : k
  hα : α≠0
  hβ : β≠0
  pform : p=Polynomial.C α*H^m
  qform : q=Polynomial.C β*H^n
  pFace : p=CornerTiltBase.face v u (b*m) R.P
  qFace : q=CornerTiltBase.face v u (b*n) R.Q
  pb : ∀ e ∈ R.P.support, u*(b*m) ≤ v*e 0+u*e 1
  qb : ∀ e ∈ R.Q.support, u*(b*n) ≤ v*e 0+u*e 1
  ode : K<D*m → ∃ G : Polynomial k, (∀ j, G.coeff j≠0 → j ≡ 1 [MOD v]) ∧
    Polynomial.C ((D*m:ℕ):k)*p*G.derivative-Polynomial.C (K:k)*p.derivative*G=Polynomial.C (-c)*p
  child : ∀ x : k, Nonempty (State k D (H.rootMultiplicity x) K m n)
  atZero : ∃ W : State k D (H.rootMultiplicity 0) K m n,
    W.P=Corner1025Chart.shrink v u (u*(b*m)) R.P ∧ W.Q=Corner1025Chart.shrink v u (u*(b*n)) R.Q

end Corner1025Step

namespace CornerSlope

/-- At a slope strictly before the critical one, both new exponents are
positive and the Jacobian remains below the sum of the two pole orders. -/
theorem child_bounds {u v a b l N : ℕ} (hv : 0<v) (hb : 0<b) (hN : 0<N)
    (hab : a<l*b) (hcut : u*(b*N-1)<(a*N-l)*v) :
    u*b<a*v ∧ u<l*v ∧ l*v-u<N*(a*v-u*b) := by
  have hbN : 1≤b*N := Nat.mul_pos hb hN
  have haN : l<a*N := by
    by_contra! h
    simp [Nat.sub_eq_zero_of_le h] at hcut
  have h : ((u*(b*N-1):ℕ):ℤ)<(((a*N-l)*v:ℕ):ℤ) := by exact_mod_cast hcut
  simp only [Nat.cast_mul,Nat.cast_sub hbN,Nat.cast_sub haN.le,Nat.cast_one] at h
  have B : (0:ℤ)≤b*N-1 := by
    have castB : (1:ℤ)≤b*N := by exact_mod_cast hbN
    omega
  have Npos : (0:ℤ)<N := by exact_mod_cast hN
  have Vpos : (0:ℤ)<v := by exact_mod_cast hv
  have L : (a:ℤ)<l*b := by exact_mod_cast hab
  have kpos : (u:ℤ)<l*v := by
    by_contra! bad
    have h1 := mul_le_mul_of_nonneg_right bad B
    have h2 := mul_lt_mul_of_pos_right L (mul_pos Npos Vpos)
    nlinarith only [h,h1,h2]
  have dpos : (u:ℤ)*b<a*v := by
    by_contra! bad
    have h1 := mul_le_mul_of_nonneg_right bad Npos.le
    nlinarith only [h,h1,kpos]
  have hd : u*b<a*v := by exact_mod_cast dpos
  have hk : u<l*v := by exact_mod_cast kpos
  refine ⟨hd,hk,?_⟩
  have next : (((l*v-u):ℕ):ℤ)<(((N*(a*v-u*b)):ℕ):ℤ) := by
    simp only [Nat.cast_mul,Nat.cast_sub hk.le,Nat.cast_sub hd.le]
    nlinarith only [h]
  exact_mod_cast next

theorem child_bounds_of_fraction {u v a b l N : ℕ} (hv : 0<v) (hb : 0<b)
    (hN : 0<N) (hden : 1<b*N) (hab : a<l*b)
    (hcut : (u:ℚ)/v<((a*N-l:ℕ):ℚ)/(b*N-1:ℕ)) :
    u*b<a*v ∧ u<l*v ∧ l*v-u<N*(a*v-u*b) := by
  apply child_bounds hv hb hN hab
  have hd : 0<b*N-1 := by omega
  have h := (div_lt_div_iff₀ (by exact_mod_cast hv : (0:ℚ)<v)
    (by exact_mod_cast hd : (0:ℚ)<(b*N-1:ℕ))).mp hcut
  exact_mod_cast h

end CornerSlope

namespace Corner1025Step
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

private theorem shift_zero (P : A k) : CornerFrozenStart.shift 0 P = P := by
  have eq : Corner1025Chart.translate (0:k) = AlgHom.id k (A k) := by
    ext i
    fin_cases i <;> simp [Corner1025Chart.translate]
  exact DFunLike.congr_fun eq P

private theorem zero_axis {P : A k} (M : ℕ)
    (hn : CornerEulerBridge.base P ≠ 0)
    (hM : (CornerEulerBridge.base P).rootMultiplicity 0=M) :
    P.coeff (Finsupp.single 1 M) ≠ 0 ∧ (∀ e ∈ P.support, e 0=0 → M≤e 1) := by
  obtain ⟨top,low⟩ := CornerFrozenStart.shift_axis_of_multiplicity P 0 M hn hM
  rw [shift_zero] at top low
  refine ⟨top,fun e he hz => ?_⟩
  by_contra! lt
  have eq : e=Finsupp.single 1 (e 1) := by ext i; fin_cases i <;> simp [hz]
  have z := low _ lt
  rw [←eq] at z
  exact (MvPolynomial.mem_support_iff.mp he) z

theorem exists_tilt {a b l m n : ℕ} (R : State k a b l m n)
    (hm : 1< m) (hn : 1<n) (cop : m.Coprime n) (hb : 0<b) (above : a<l*b) (width : l*b≤a+b) :
    Nonempty (Tilt R) := by
  obtain ⟨u,v,hu,hv,vc,crit,pb,qb,more⟩ := first_direction R hm hn hb above width
  obtain ⟨hd,hk,hpos⟩ := CornerSlope.child_bounds hv hb (by omega : 0< m+n) above crit
  let D := a*v-u*b
  let K := l*v-u
  have ed : a*v=u*b+D := (Nat.add_sub_of_le hd.le).symm
  have ek : l*v=u+K := (Nat.add_sub_of_le hk.le).symm
  have hD : 0<D := Nat.sub_pos_of_lt hd
  have hK : 0<K := Nat.sub_pos_of_lt hk
  have hp : K<D*(m+n) := by
    rw [Nat.mul_comm D (m+n)]
    exact hpos
  let T := Corner1025Chart.shrink v u (u*(b*m)) R.P
  let U := Corner1025Chart.shrink v u (u*(b*n)) R.Q
  let c := (v:k)*R.c
  have hc : c≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr hv.ne') R.hc
  have exp (i : ℕ) : v*(a*i)=u*(b*i)+D*i := by
    calc v*(a*i)=(a*v)*i := by ring
         _=u*(b*i)+D*i := by rw [ed]; ring
  have ex1 := exp m
  have ex2 := exp n
  have hR := R.hpos
  have offeq : u + v*(a*(m+n)-l) + K = u*(b*m)+u*(b*n) + D*(m+n) := by
    have comm : v*l = u+K := by rw [Nat.mul_comm,←ek]
    calc
      u+v*(a*(m+n)-l)+K = v*(a*(m+n)-l) + v*l := by rw [comm]; omega
      _ = v*((a*(m+n)-l)+l) := (Nat.mul_add _ _ _).symm
      _ = v*(a*(m+n)) := by rw [Nat.sub_add_cancel hR.le]
      _ = _ := by rw [exp]; ring
  have jac := Corner1025Chart.shrink_keller v u (a*m) (a*n) (a*(m+n)-l)
    (u*(b*m)) (u*(b*n)) R.P R.Q R.c pb qb (by omega) (by omega) (by omega) R.equation
  have e1 : v*(a*m)-u*(b*m)=D*m := by omega
  have e2 : v*(a*n)-u*(b*n)=D*n := by omega
  have e3 : u+v*(a*(m+n)-l)-(u*(b*m)+u*(b*n))=D*(m+n)-K := by omega
  rw [e1,e2,e3] at jac
  have eq : twistedJac (D*m) (D*n) T U = C c*X 0^(D*(m+n)-K) := jac
  let p := CornerEulerBridge.base T
  let q := CornerEulerBridge.base U
  have ep : p=CornerTiltBase.face v u (b*m) R.P := rfl
  have eq' : q=CornerTiltBase.face v u (b*n) R.Q := rfl
  obtain ⟨dp,sp⟩ := CornerTiltBase.degree_and_support v u (b*m) hv hu vc R.P pb R.pTop
  obtain ⟨dq,sq⟩ := CornerTiltBase.degree_and_support v u (b*n) hv hu vc R.Q qb R.qTop
  obtain ⟨H,α,β,dh,hα,hβ,fp,fq⟩ :=
    face_data T U D b m n c _ hD hb (by omega) (by omega) cop (Nat.sub_pos_of_lt hp) dp dq eq
  have Hn : H≠0 := by rintro rfl; simp at dh; omega
  have pc : p=Polynomial.C α*H^m := fp
  have qc : q=Polynomial.C β*H^n := fq
  have pn : p≠0 := pc ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr hα) (pow_ne_zero _ Hn)
  have qn : q≠0 := qc ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr hβ) (pow_ne_zero _ Hn)
  have cyclic := CornerSparse.support_of_power hv (by omega : 0< m) Hn hα pc sp
  have contact : (∀ (s:k) (i:ℕ), p≠Polynomial.C s*Polynomial.X^i) ∨
      (∀ (s:k) (i:ℕ), q≠Polynomial.C s*Polynomial.X^i) := by
    exact more.elim (fun h => Or.inl (CornerTiltBase.nonmonomial _ _ _ hv R.P pb R.pTop h))
      (fun h => Or.inr (CornerTiltBase.nonmonomial _ _ _ hv R.Q qb R.qTop h))
  obtain ⟨low,wd,root⟩ := CornerContactRoot.of_nonmonomial_face Hn pc qc contact cyclic
  refine ⟨{
    u := u, v := v, D := D, K := K, hu := hu, hv := hv, hD := hD, hK := hK, ed := ed, ek := ek
    hpos := hp, H := H, deg := dh, hH := Hn, cyclic := by simpa [dh] using cyclic
    low := dh ▸ low, width := dh ▸ wd, root := root, c := c, hc := hc, p := p, q := q
    α := α, β := β, hα := hα, hβ := hβ, pform := pc, qform := qc, pFace := ep, qFace := eq'
    pb := pb, qb := qb, ode := ?_, child := ?_, atZero := ?_ }⟩
  · intro bound
    exact projected_solution T U (D*m) (D*n) K v (b*m) c bound hK pn sp
      (by rw [←Nat.mul_add]; exact eq)
  · intro x
    exact state_of_face_root T U D _ K m n x c hc hp Hn hα hβ rfl pc qc eq
  · let z := H.rootMultiplicity 0
    have oz (f : Polynomial k) (j : ℕ) (s : k) (hs : s≠0) (fac : f=Polynomial.C s*H^j) :
        f.rootMultiplicity 0=z*j := by
      rw [fac,Polynomial.rootMultiplicity_C_mul hs,CornerSparse.order_pow H Hn,Nat.mul_comm]
    obtain ⟨pt,po⟩ := zero_axis (P := T) (z*m) pn (oz p m α hα pc)
    obtain ⟨qt,qo⟩ := zero_axis (P := U) (z*n) qn (oz q n β hβ qc)
    exact ⟨⟨T,U,c,hc,hp,pt,qt,po,qo,eq⟩,rfl,rfl⟩

end Corner1025Step

namespace Corner1025Special
open Corner1025Step Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

abbrev Grid (P : A k) (s g : ℕ) : Prop :=
  ∀ e ∈ P.support, e 0+s*(3*g) ≡ s*e 1 [MOD 3]

theorem zero_grid (P : A k) (s g : ℕ)
    (h : ∀ e ∈ P.support, s*(6*g)≤3*e 0+s*e 1) :
    Grid (Corner1025Chart.shrink 3 s (s*(6*g)) P) s g := by
  intro e mem
  obtain ⟨i,_,e0,e1⟩ := CornerChartGrid.shrink_support 3 s _ P h e mem
  rw [e1]
  have mod0 := congrArg (fun x : ℕ => x % 3) e0
  have A1 : s*(6*g)=3*(2*s*g) := by ring
  have A2 : s*(3*g)=3*(s*g) := by ring
  simpa [Nat.ModEq,A1,A2,Nat.add_mod] using mod0

private theorem lower_grid {P : A k} {s g v u x B : ℕ}
    (grid : Grid P s g) (hv : 0<v) (hB : B≤3) (dx : v*x=u*(3-B))
    (bd : ∀ e ∈ P.support, u*(3*g)≤v*e 0+u*e 1)
    (coef : (CornerTiltBase.face v u (3*g) P).coeff (g*B) ≠ 0) :
    g*x+s*(3*g) ≡ s*(B*g) [MOD 3] := by
  obtain ⟨idx,mem,hit,y⟩ := (CornerTiltBase.coeff_ne_zero_iff _ _ _ _ hv P bd).mp coef
  rw [y] at hit
  have E : idx 0=g*x := by
    apply Nat.eq_of_mul_eq_mul_left hv
    have delta := congrArg (fun t : ℕ => u*t*g) (Nat.sub_add_cancel hB)
    have xx := congrArg (fun t : ℕ => t*g) dx
    nlinarith only [delta,xx,hit]
  simpa only [E,y,Nat.mul_comm B g] using grid idx mem

private theorem endpoint_coeff {f H : Polynomial k} {α : k} {g : ℕ}
    (nz : H≠0) (ha : α≠0) (eqn : f=C α*H^g) :
    f.coeff (g*H.rootMultiplicity 0)≠0 := by
  have nf : f≠0 := eqn ▸ mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ nz)
  have ord : f.rootMultiplicity 0=g*H.rootMultiplicity 0 := by
    rw [eqn,rootMultiplicity_C_mul ha,CornerSparse.order_pow H nz]
  rw [←ord,rootMultiplicity_eq_natTrailingDegree']
  exact coeff_natTrailingDegree_ne_zero.mpr nf

/-- Both actual face endpoints inherit the congruence of the zero-root chart.
At (3,3,2) this rules out the last multiple-root denominator. -/
theorem face_contradiction {m n u v s : ℕ} (R : State k 3 3 2 m n)
    (gm : Grid R.P s m) (gn : Grid R.Q s n) (hm : 0 < m) (cop : m.Coprime n)
    (hu : 0<u) (small : u<v)
    (pb : ∀ e ∈ R.P.support, u*(3*m) ≤ v*e 0+u*e 1)
    (qb : ∀ e ∈ R.Q.support, u*(3*n) ≤ v*e 0+u*e 1)
    (H G : Polynomial k) (α β c : k) (degH : H.natDegree=3)
    (ha : α≠0) (hb : β≠0) (hc : c≠0)
    (pf : CornerTiltBase.face v u (3*m) R.P=C α*H^m)
    (qf : CornerTiltBase.face v u (3*n) R.Q=C β*H^n)
    (sp : ∀ j∈H.support, j≡H.natDegree [MOD v])
    (hB : H.rootMultiplicity 0<3) (hwidth : v∣3-H.rootMultiplicity 0)
    (root' : ∃ z : k,z≠0 ∧ H.IsRoot z)
    (sg : ∀ j,G.coeff j≠0 → j≡1 [MOD v])
    (ode : let p := CornerTiltBase.face v u (3*m) R.P
      C ((m*(3*v-3*u):ℕ):k)*p*G.derivative-C ((2*v-u:ℕ):k)*p.derivative*G=C c*p) : False := by
  classical
  let p := CornerTiltBase.face v u (3*m) R.P
  let D := m*(3*v-3*u)
  let K := 2*v-u
  have dpos : 0<D := Nat.mul_pos hm (by omega)
  have kpos : 0<K := by dsimp [K]; omega
  have hv : 0<v := by omega
  have hH : H≠0 := by rintro rfl; simp at degH
  have pn : p≠0 := by
    rw [show p=C α*H^m from pf]
    exact mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hH)
  obtain ⟨z,hnz,rz⟩ := root'
  by_cases two : ∃ y : k, y≠z ∧ H.IsRoot y
  · obtain ⟨y,ne,ry⟩ := two
    have root (t : k) (ht : H.IsRoot t) : p.IsRoot t := by
      change H.eval t=0 at ht
      change p.eval t=0
      rw [show p=C α*H^m from pf]
      simp [ht,hm.ne']
    have dn : (K:k)≠0 := Nat.cast_ne_zero.mpr kpos.ne'
    obtain ⟨big,relation⟩ := CornerEuler.ode_degree hc dn pn ne (root y ry) (root z rz) ode
    have gnz : G≠0 := by rintro rfl; simp at big
    have eg := CornerEuler.projected_degree gnz sg
    have dp : p.natDegree=3*m := by
      rw [show p=C α*H^m from pf,natDegree_C_mul ha,natDegree_pow,degH,Nat.mul_comm]
    change (D:k)*(G.natDegree:k)=(K:k)*(p.natDegree:k) at relation
    have eN : D*G.natDegree=K*(3*m) := by rw [dp] at relation; exact_mod_cast relation
    have eQ : (G.natDegree:ℚ)*(3*v-3*u)=3*(2*v-u) := by
      have h : (D:ℚ)*G.natDegree=K*(3*m) := by exact_mod_cast eN
      simp only [D,K,Nat.cast_mul,Nat.cast_sub (by omega : 3*u≤3*v),
        Nat.cast_sub (by omega : u≤2*v),Nat.cast_ofNat] at h
      apply mul_left_cancel₀ (show (m:ℚ)≠0 by exact_mod_cast hm.ne')
      linear_combination h
    let B := H.rootMultiplicity 0
    obtain ⟨t,ht⟩ := hwidth
    let x := u*t
    have ex : v*x=u*(3-B) := by
      change v*(u*t)=u*(3-H.rootMultiplicity 0)
      rw [ht]
      ring
    have hres : B=1 → G.natDegree≠3 := by
      intro one three
      have ord : p.rootMultiplicity 0=m := by
        rw [show p=C α*H^m from pf,rootMultiplicity_C_mul ha,CornerSparse.order_pow H hH,
          show H.rootMultiplicity 0=1 from one,Nat.mul_one]
      have scale : D=K*m := by rw [three] at eN; nlinarith only [eN]
      exact CornerEuler.no_equal_order_zero pn hm kpos hc ord scale ode
    apply CornerEuler.special_no_multiroot cop hu small big hB ⟨t,ht⟩ ex eg eQ hres
    · exact lower_grid gm hv hB.le ex pb (endpoint_coeff hH ha pf)
    · exact lower_grid gn hv hB.le ex qb (endpoint_coeff hH hb qf)
  · have allz : H.roots=Multiset.replicate H.roots.card z := by
      apply Multiset.eq_replicate_card.mpr
      intro x hx
      by_contra nz
      exact two ⟨x,nz,(mem_roots hH).mp hx⟩
    have mono : H=C H.leadingCoeff*(X-C z)^3 := by
      calc
        H=C H.leadingCoeff*(H.roots.map (X-C ·)).prod := (IsAlgClosed.splits H).eq_prod_roots
        _=_ := by
          conv_lhs => rw [allz]; simp [IsAlgClosed.card_roots_eq_natDegree,degH]
          ring
    have v1 := CornerEuler.pure_root_slope (r := v) (by decide : 0<3) H _ z
      (leadingCoeff_ne_zero.mpr hH) hnz mono (fun j h => by simpa [degH] using sp j (mem_support_iff.mpr h))
    omega

theorem eliminate {m n s : ℕ} (R : State k 3 3 2 m n) (E : Tilt R)
    (hm : 1 < m) (cop : m.Coprime n) (gm : Grid R.P s m) (gn : Grid R.Q s n) :
    False := by
  have ev := E.ed
  have ek := E.ek
  have hd := E.hD
  have uPos := E.hu
  have uLt : E.u<E.v := by omega
  have dv : E.D=3*E.v-3*E.u := by omega
  have kv : E.K=2*E.v-E.u := by omega
  have v3 : E.v≤3 := (Nat.le_of_dvd (by have := E.low; omega) E.width).trans (Nat.sub_le ..)
  have d3 : 3≤E.D := by omega
  have six : 6≤E.D*m := Nat.mul_le_mul d3 hm
  obtain ⟨G,sg,ode⟩ := E.ode (by omega)
  apply face_contradiction R gm gn (by omega) cop E.hu uLt E.pb E.qb E.H G
    E.α E.β (-E.c) E.deg E.hα E.hβ (neg_ne_zero.mpr E.hc)
    (E.pFace.symm.trans E.pform) (E.qFace.symm.trans E.qform)
    (fun j hj => by rw [E.deg]; exact E.cyclic j hj) E.low E.width E.root sg
  dsimp only
  rw [←E.pFace,←dv,←kv,Nat.mul_comm m E.D]
  exact ode

end Corner1025Special

namespace Corner1025Primitive
open Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- At a single nonzero root, the entire degree is retained and the next
    slope is integral. -/
theorem pure_face {v b : ℕ} {H : Polynomial k} {x : k} (hn : H≠0)
    (hb : 0 < b) (deg : H.natDegree=b) (hx : x≠0)
    (singleRoot : ∀ y, H.IsRoot y → y=x)
    (cyclic : ∀ j ∈ H.support, j ≡ b [MOD v]) :
    v=1 ∧ H.rootMultiplicity x=b := by
  classical
  have card : H.roots.card=b := (IsAlgClosed.splits H).natDegree_eq_card_roots.symm.trans deg
  have all : H.roots=Multiset.replicate b x := by
    calc
      H.roots = Multiset.replicate H.roots.card x :=
        Multiset.eq_replicate_card.mpr fun y hy => singleRoot y ((mem_roots hn).mp hy)
      _ = _ := by rw [card]
  have form : H=C H.leadingCoeff*(X-C x)^b := by
    calc
      H = C H.leadingCoeff*(H.roots.map (X-C ·)).prod := (IsAlgClosed.splits H).eq_prod_roots
      _ = _ := by rw [all]; simp
  exact ⟨CornerEuler.pure_root_slope hb H _ x (leadingCoeff_ne_zero.mpr hn) hx form
    (fun i h=>cyclic i (mem_support_iff.mpr h)),by rw [← count_roots,all,Multiset.count_replicate_self]⟩

theorem primitive_face {a b l v u m D K : ℕ} {H p G : Polynomial k} {α c : k}
    (hab : a.Coprime b) (hb : 0 < b) (hm : 0 < m) (hv : 0 < v)
    (hD : 0 < D) (hK : 0 < K) (ed : a*v=u*b+D) (ek : l*v=u+K)
    (hH : H ≠ 0) (deg : H.natDegree=b) (hα : α≠0) (pform : p=C α*H^m)
    (root : ∃ x : k, x≠0 ∧ H.IsRoot x)
    (cyclic : ∀ j ∈ H.support, j ≡ b [MOD v]) (hc : c ≠ 0)
    (charG : ∀ j, G.coeff j≠0 → j ≡ 1 [MOD v])
    (eqn : C ((D*m:ℕ):k)*p*G.derivative-C (K:k)*p.derivative*G=C c*p) :
    v=1 ∧ ∃ x : k, x≠0 ∧ H.rootMultiplicity x=b := by
  obtain ⟨x,hx,xroot⟩ := root
  have pn : p≠0 := by rw [pform]; exact mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ hH)
  have pw {y : k} (hy : H.IsRoot y) : p.IsRoot y := by
    rw [IsRoot.def,pform,eval_mul,eval_pow,eval_C,hy,zero_pow hm.ne',mul_zero]
  have gn : G≠0 := by rintro rfl; simp [hc,pn] at eqn
  have d : ((D*m:ℕ):ℚ)=m*(a*v-u*b) := by
    have w : (a:ℚ)*v=u*b+D := by exact_mod_cast ed
    push_cast
    rw [w]
    ring
  have g : (K:ℚ)=l*v-u := by
    have w : (l:ℚ)*v=u+K := by exact_mod_cast ek
    rw [w]
    ring
  have singleRoot (y : k) (ys : H.IsRoot y) : y=x := by
    by_contra ne
    exact CornerEuler.no_multiroot_coprime pn hH hm hv deg hab pform ne (pw ys) (pw xroot)
      (D*m) K (Nat.mul_pos hD hm) hK hc d g eqn (CornerEuler.projected_degree gn charG)
  obtain ⟨one,mu⟩ := pure_face hH hb deg hx singleRoot cyclic
  exact ⟨one,x,hx,mu⟩

end Corner1025Primitive

namespace Corner1025Step
open Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

theorem primitive_step {a b l m n : ℕ} (R : State k a b l m n)
    (E : Tilt R) (hm : 3 ≤ m) (hab : a.Coprime b) (hb : 2≤b)
    (lo : a < l*b) (hi : l*b ≤ a+2) :
    ∃ A L : ℕ, L < l ∧ A.Coprime b ∧ A < L*b ∧ L*b≤A+2 ∧
      Nonempty (State k A b L m n) := by
  have bound : E.v ≤ b :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt E.low) E.width).trans (Nat.sub_le ..)
  have pole := CornerEuler.primitive_pole_gt_gap hb hm bound hi E.hD E.ed E.ek
  have pole' : E.K < E.D*m := (Nat.mul_comm m E.D) ▸ pole
  obtain ⟨G,charG,ode⟩ := E.ode pole'
  obtain ⟨one,x,hx,mu⟩ := Corner1025Primitive.primitive_face hab (by omega) (by omega)
    E.hv E.hD E.hK E.ed E.ek E.hH E.deg E.hα E.pform E.root E.cyclic
    (neg_ne_zero.mpr E.hc) charG ode
  have d := E.ed
  have gap := E.ek
  rw [one,Nat.mul_one] at d gap
  have diff := congrArg (·*b) gap
  rw [Nat.add_mul] at diff
  have cop : E.D.Coprime b := by
    have cp := hab
    rw [d,Nat.add_comm,Nat.coprime_add_mul_right_left] at cp
    exact cp
  refine ⟨E.D,E.K,by have hu := E.hu; omega,cop,by omega,by omega,?_⟩
  simpa only [mu] using E.child x

end Corner1025Step

namespace Corner1025First
open Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

theorem pole_bound {a l u v D K B m : ℕ} (state : a+3=6*l)
    (ed : a*v=u*6+D) (ek : l*v=u+K) (hD : 0 < D)
    (low : B < 6) (width : v ∣ 6-B) (hm : 3 ≤ m) : K < D*m := by
  have small := Nat.le_of_dvd (by omega : 0 < 6-B) width
  have balance : 6*K = D+3*v := by
    nlinarith only [congrArg (·*v) state,ed,ek]
  have three : 3 ∣ D := by
    have ha : 3 ∣ a := by omega
    have h₁ := dvd_mul_of_dvd_left ha v
    rw [ed] at h₁
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (by decide : 3 ∣ 6) u)).mpr h₁
  have minD := Nat.le_of_dvd hD three
  have scale := Nat.mul_le_mul_left D hm
  omega

private theorem single_root_shape {H : Polynomial k} (hH : H ≠ 0) (deg : H.natDegree=6)
    {x : k} (single : ∀ y, H.IsRoot y → y=x) :
    H = C H.leadingCoeff * (X-C x)^6 ∧ H.rootMultiplicity x = 6 := by
  classical
  have card : H.roots.card = 6 := (IsAlgClosed.splits H).natDegree_eq_card_roots.symm.trans deg
  have eq : H.roots = Multiset.replicate 6 x := by
    rw [← card]
    apply Multiset.eq_replicate_card.mpr
    intro y hy
    exact single y ((mem_roots hH).mp hy)
  constructor
  · calc
      H = C H.leadingCoeff * (H.roots.map (X-C ·)).prod := (IsAlgClosed.splits H).eq_prod_roots
      _ = _ := by rw [eq]; simp [pow_succ,mul_assoc]
  · rw [← count_roots,eq]; simp

private theorem small_order {H : Polynomial k} (hn : H ≠ 0) (deg : H.natDegree=6)
    {x y : k} (hx : H.IsRoot x) (hy : H.IsRoot y) (ne : x≠y) (z : k) :
    H.rootMultiplicity z < 6 := by
  classical
  have card : H.roots.card = 6 := (IsAlgClosed.splits H).natDegree_eq_card_roots.symm.trans deg
  rw [← count_roots,←card]
  refine lt_of_le_of_ne (Multiset.count_le_card _ _) ?_
  intro eq
  have all := Multiset.count_eq_card.mp eq
  exact ne ((all x ((mem_roots hn).mpr hx)).symm.trans (all y ((mem_roots hn).mpr hy)))

private theorem width_at {H : Polynomial k} (hH : H ≠ 0) (deg : H.natDegree=6)
    {v : ℕ} (hv : 0 < v) (cyclic : ∀ j ∈ H.support, j ≡ 6 [MOD v]) {x : k} (hx : x≠0) :
    H.rootMultiplicity x ≤ (6-H.rootMultiplicity 0)/v := by
  have sp (i : ℕ) (hi : i ∈ H.support) :
      H.rootMultiplicity 0 ≤ i ∧ i ≡ H.rootMultiplicity 0 [MOD v] := by
    rw [rootMultiplicity_eq_natTrailingDegree']
    exact ⟨natTrailingDegree_le_of_ne_zero (mem_support_iff.mp hi),
      (cyclic i hi).trans (cyclic _ (natTrailingDegree_mem_support_of_ne_zero hH)).symm⟩
  have bound := CornerSparse.sparse_multiplicity hv hH sp hx
  rw [deg,mul_comm v] at bound
  exact (Nat.le_div_iff_mul_le hv).mpr (by omega)

theorem classify (a l u v D K m : ℕ) (hm : 3 ≤ m) (state : a+3=6*l)
    (hu : 0 < u) (hv : 0 < v) (hD : 0 < D) (hK : 0 < K)
    (ed : a*v=u*6+D) (ek : l*v=u+K)
    (H p : Polynomial k) (α c : k) (hH : H ≠ 0) (hα : α ≠ 0) (hc : c≠0)
    (deg : H.natDegree=6) (pform : p=C α*H^m)
    (cyclic : ∀ j ∈ H.support, j≡6 [MOD v]) (low : H.rootMultiplicity 0 < 6)
    (width : v ∣ 6-H.rootMultiplicity 0) (root : ∃ x, x≠0 ∧ H.IsRoot x)
    (ode : K < D*m → ∃ G : Polynomial k, (∀ j, G.coeff j≠0 → j≡1 [MOD v]) ∧
      C ((D*m:ℕ):k)*p*G.derivative - C (K:k)*p.derivative*G = C c*p) :
    (∃ x : k, H.rootMultiplicity x=6 ∧ K<l ∧ D+3=6*K) ∨
    (∃ x : k, D.Coprime (H.rootMultiplicity x) ∧ 2 ≤ H.rootMultiplicity x ∧
      D < K*H.rootMultiplicity x ∧ K*H.rootMultiplicity x ≤ D+2) ∨
    (v=3 ∧ D=3 ∧ K=2 ∧ H.rootMultiplicity 0=3) := by
  classical
  obtain ⟨x,xnz,hx⟩ := root
  by_cases single : ∀ y, H.IsRoot y → y=x
  · obtain ⟨shape,ord⟩ := single_root_shape hH deg single
    have v1 := CornerEuler.pure_root_slope (by decide : 0 < 6) H H.leadingCoeff x
      (leadingCoeff_ne_zero.mpr hH) xnz shape (fun j nz => cyclic j (mem_support_iff.mpr nz))
    rw [v1,Nat.mul_one] at ed ek
    exact Or.inl ⟨x,ord,by omega,by omega⟩
  push_neg at single
  obtain ⟨y,hy,hyx⟩ := single
  obtain ⟨G,gclass,eq⟩ := ode (pole_bound state ed ek hD low width hm)
  have p0 : p ≠ 0 := pform ▸ mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ hH)
  have rootP (z : k) (hz : H.IsRoot z) : p.IsRoot z := by
    simp [pform,IsRoot,show H.eval z=0 from hz,show m≠0 by omega]
  have dG := (CornerEuler.ode_degree hc (Nat.cast_ne_zero.mpr hK.ne') p0 hyx (rootP y hy)
    (rootP x hx) eq).1
  have nzG : G ≠ 0 := by rintro he; simp [he] at dG
  have hchar := CornerEuler.projected_degree nzG gclass
  have bal := CornerEuler.degree_balance p G (D*m) K c p0 dG eq
  have dp : p.natDegree = m*6 := by rw [pform,natDegree_C_mul hα,natDegree_pow,deg]
  have dp0 : p.natDegree ≠ 0 := by rw [dp]; omega
  obtain ⟨z,_,heavy⟩ := CornerEuler.heavy_root p G (D*m) K c dp0 hK.ne' hc bal eq
  have ordP (t : k) : p.rootMultiplicity t = m*H.rootMultiplicity t := by
    rw [pform,rootMultiplicity_C_mul hα,CornerSparse.order_pow H hH]
  rw [ordP] at heavy
  have hm0 : 0 < m := by omega
  have large : D < K*H.rootMultiplicity z := by
    exact (Nat.mul_lt_mul_right hm0).mp (by simpa [mul_assoc,mul_comm,mul_left_comm] using heavy)
  rw [dp] at bal
  have reduced : D*G.natDegree=K*6 :=
    Nat.eq_of_mul_eq_mul_left hm0 (by simpa [mul_assoc,mul_comm,mul_left_comm] using bal)
  have positive : 6*u<a*v := by omega
  have dsub : (a:ℚ)*v-6*u=D := by
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show a*v=D+6*u by omega))
  have ksub : (l:ℚ)*v-u=K := by
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show l*v=K+u by omega))
  have relation : (G.natDegree:ℚ)*((a:ℚ)*v-6*u)=6*((l:ℚ)*v-u) := by
    rw [dsub,ksub]
    exact_mod_cast (show G.natDegree*D=6*K by simpa [mul_comm] using reduced)
  have no1 (one : H.rootMultiplicity 0=1) (e6 : G.natDegree=6) : False := by
    rw [e6] at reduced
    have dk : D=K := by omega
    apply CornerEuler.no_equal_order_zero p0 hm0 hK hc _ _ eq
    · simpa [one] using ordP 0
    · rw [dk]
  have dir := CornerEuler.first_edge state hv dG low width hchar positive relation no1
  have subD : a*v-6*u=D := by omega
  have subK : l*v-u=K := by omega
  have rootBounds : H.rootMultiplicity z = H.rootMultiplicity 0 ∨
      H.rootMultiplicity z ≤ (6-H.rootMultiplicity 0)/v := by
    by_cases zz : z=0
    · exact Or.inl (by rw [zz])
    · exact Or.inr (width_at hH deg hv cyclic zz)
  have child := CornerEuler.ramified_children dir (small_order hH deg hx hy hyx.symm z)
    (subD ▸ subK ▸ large) width rootBounds
  dsimp only at child
  rw [subD,subK] at child
  rcases child with good | ⟨v3,order,d3,b3,k2⟩
  · exact Or.inr (Or.inl ⟨z,good⟩)
  · exact Or.inr (Or.inr ⟨v3,d3,k2,order ▸ b3⟩)

end Corner1025First

namespace Corner1025Step
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {a l m n : ℕ}

theorem first_step (R : State k a 6 l m n) (E : Tilt R) (hm : 3 ≤ m)
    (state : a+3=6*l)
    (kill : E.v=3 → E.D=3 → E.K=2 → E.H.rootMultiplicity 0=3 → False) :
    (∃ A L, L<l ∧ A+3=6*L ∧ Nonempty (State k A 6 L m n)) ∨
      ∃ A B L, A.Coprime B ∧ 2≤B ∧ A<L*B ∧ L*B≤A+2 ∧ Nonempty (State k A B L m n) := by
  have out := Corner1025First.classify a l E.u E.v E.D E.K m hm state E.hu E.hv E.hD E.hK
    E.ed E.ek E.H E.p E.α (-E.c) E.hH E.hα (neg_ne_zero.mpr E.hc) E.deg E.pform
    E.cyclic E.low E.width E.root E.ode
  rcases out with ⟨x,ord,lt,eq⟩ | ⟨x,cop,hb,lo,hi⟩ | ⟨v3,d3,k2,ord⟩
  · exact Or.inl ⟨E.D,E.K,lt,eq,by simpa only [ord] using E.child x⟩
  · exact Or.inr ⟨E.D,E.H.rootMultiplicity x,E.K,cop,hb,lo,hi,E.child x⟩
  · exact (kill v3 d3 k2 ord).elim

end Corner1025Step

namespace Corner1025Step
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

private theorem eliminate_ramified_state {a b l m n s : ℕ} (W : State k a b l m n)
    (da : a=3) (db : b=3) (dl : l=2) (hm : 1< m) (hn : 1<n) (cop : m.Coprime n)
    (p : Corner1025Special.Grid W.P s m) (q : Corner1025Special.Grid W.Q s n) : False := by
  subst a; subst b; subst l
  obtain ⟨E⟩ := exists_tilt W hm hn cop (by decide) (by decide) (by decide)
  exact Corner1025Special.eliminate W E hm cop p q

theorem exclude_start {m n : ℕ} (hm : 3≤ m) (hn : 1<n) (cop : m.Coprime n) :
    ¬ Nonempty (State k 15 6 3 m n) := by
  apply CornerEuler.two_stage_descent (fun a b l => Nonempty (State k a b l m n))
  · intro a l base h
    obtain ⟨R⟩ := h
    obtain ⟨E⟩ := exists_tilt R (by omega) hn cop (by decide) (by omega) (by omega)
    apply first_step R E hm base
    intro v3 d3 k2 order
    obtain ⟨W,p,q⟩ := E.atZero
    apply eliminate_ramified_state (s := E.u) W d3 order k2 (by omega) hn cop
    · rw [p,v3]
      exact Corner1025Special.zero_grid R.P E.u m (by simpa only [v3] using E.pb)
    · rw [q,v3]
      exact Corner1025Special.zero_grid R.Q E.u n (by simpa only [v3] using E.qb)
  · intro a b l copr hb above width h
    obtain ⟨R⟩ := h
    obtain ⟨E⟩ := exists_tilt R (by omega) hn cop (by omega) above (by omega)
    exact primitive_step R E hm copr hb above width

end Corner1025Step
