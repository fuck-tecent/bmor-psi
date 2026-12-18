import Mathlib
import Conjectures.Erdos.P617.Part080
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/

/-! The weighted argument for 17 through 23. -/

namespace Bounty

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Crown
open Forest Arcs Coast Strong
open Glacier (value)

variable {Q T Q' T' z m H M M' e n : ℝ}

def roof (b : ℕ) (δ T : ℝ) : ℝ :=
  δ*(((b:ℝ)+0.117+T)^2-((b:ℝ)+0.117))

def possible (a : ℕ) (δ z Q T e : ℝ) : Prop :=
  e ≤ δ*unit a Q T*z ∨
    (a:ℝ)*e ≤ δ*Forest.phi a δ Q T ∧
    ∀ b : ℕ, 0 < b → b+2 ≤ a →
      ((a:ℝ)-b)*e ≤ δ*(Forest.phi a δ Q T-Forest.phi b δ (roof b δ T) T)

variable (u : Board δ H m T z Q a)
include u

lemma fee (lc : e ≤ δ*unit a Q T*z) :
    (a:ℝ)*e ≤ δ*Forest.phi a δ Q T := by
  have nn := unit_nn a u.nq u.nt
  have k := mul_nonneg u.pd.le (mul_nonneg (show 0 ≤ 2+1.04*δ+T by linarith only [u.pd,u.nt]) u.nt)
  unfold Forest.phi
  linarith only [mul_le_mul_of_nonneg_left lc (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_left u.az (mul_nonneg u.pd.le nn),k]

lemma compare (le : b ≤ a) (nq : 0 ≤ Q') (uq : Q' ≤ Q)
    (nt : 0 ≤ T') (lt : T' ≤ T) (h : M' ≤ δ*Forest.phi b δ Q' T') :
    δ*unit a Q T*(Q-Q') < m-(a:ℝ)-M' := by
  have r := unit_inc le nq uq nt lt (lt.trans u.ut)
  have j := mul_le_mul (show 2+1.04*δ+T' ≤ 2+1.04*δ+T by linarith only [lt])
    lt nt (by linarith only [u.nt,u.pd])
  have f := u.fail
  unfold Forest.phi at f h
  linarith only [f,h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r nq) u.pd.le,
    mul_le_mul_of_nonneg_left j u.pd.le]

lemma charge (lc : possible a δ z Q T e) (pb : 0 < b) (le : b+2 ≤ a)
    (nq : 0 ≤ Q') (nt : 0 ≤ T') (lt : T' ≤ T)
    (rq : Q' ≤ roof b δ T) (h : M' ≤ δ*Forest.phi b δ Q' T')
    (ez : e ≤ z) (inc : M' ≤ m-(a:ℝ))
    (q : Q'-M'+((a:ℝ)-b)*(z-e) ≤ Q-(m-(a:ℝ))) :
    ((a:ℝ)-b)*e ≤ m-(a:ℝ)-M' := by
  have n : 0 ≤ (a:ℝ)-b := sub_nonneg.mpr (by exact_mod_cast (show b ≤ a by omega))
  rcases lc with g|g
  · have j := compare u (by omega : b ≤ a) nq
      (by linarith only [q,inc,mul_nonneg n (sub_nonneg.mpr ez)]) nt lt h
    have s := unit_nn a u.nq u.nt
    have su : δ*unit a Q T ≤ 1 := by
      obtain ⟨_,i,_,r,_,t⟩ := prices a
      have h' : unit a Q T ≤ 3 := by
        unfold unit
        linarith only [u.uq,u.ut,i,mul_le_mul_of_nonneg_right r u.nq,
          mul_le_mul_of_nonneg_right t u.nt]
      linarith only [mul_le_mul_of_nonneg_left h' u.pd.le,u.ud]
    by_contra! fail
    linarith only [j,mul_le_mul_of_nonneg_left q (mul_nonneg u.pd.le s),
      mul_le_mul_of_nonneg_left g n,mul_le_mul_of_nonneg_right su (sub_nonneg.mpr fail.le)]
  have t := rise u.toSpan (le_refl b) nq rq nt lt (lt.trans u.ut)
  linarith only [h,g.2 b pb le,u.fail,mul_le_mul_of_nonneg_left t u.pd.le]

omit u in
lemma bound {m Q T T' : ℝ} (d : Cutset.Span δ) (pa : 0 < b)
    (nm : (b:ℝ) ≤ m) (um : m ≤ (b:ℝ)+0.117) (nt : 0 ≤ T') (lt : T' ≤ T)
    (pal : Q ≤ δ*((m+T')^2-m)) : Q ≤ roof b δ T := by
  have f : 1 ≤ (b:ℝ) := by exact_mod_cast pa
  have a : 0 ≤ (b:ℝ)+0.117+m+2*T-1 := by linarith only [f,nm,nt,lt]
  unfold roof
  linarith only [pal,mul_nonneg (mul_nonneg d.pd.le (sub_nonneg.mpr um)) a,
    mul_nonneg (mul_nonneg d.pd.le (sub_nonneg.mpr lt))
      (show 0 ≤ 2*m+T+T' by linarith only [f,nm,nt,lt])]


omit u
theorem wide [Fintype V]
    (ih : ∀ b, b < a → Holds δ b)
    (h : WeightSys G X w l δ a) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (ir : Iris.Bound G X w l δ) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (v : State G X w l a δ z) (ne : 0 ≤ e) (ez : e ≤ z)
    (lc : possible a δ z (value G X w a) (lengthCost X w l) e) :
    Wide G X w (1+e) := by
  have safe : Safe G X w l δ a := ⟨v.top,v.start⟩
  have m : (a:ℝ)*e < (∑ i ∈ X,w i)-(a:ℝ) := by
    apply lt_of_le_of_lt _ v.fail
    exact lc.elim (fee v) And.left
  intro I s g
  have sa := h.cap I s g
  have sc := cover_sub G X I
  have n := cap_rest h.cap s g
  have u := drop_set h.pos.nn mi sc sa
  by_contra! hu
  have i : 0 ≤ (I.card:ℝ) := by positivity
  have a' : energy G (X \ cover G X I) w (a-I.card) + (I.card:ℝ)*(z-e) ≤ energy G X w a := by
    linarith only [u,mul_le_mul_of_nonneg_left hu.le
      (show 0 ≤ 1-z by linarith only [v.uz]),mul_nonneg (mul_nonneg v.pz.le ne) i]
  have sum := sum_sdiff (f:=w) sc
  have b := (mul_le_mul_of_nonneg_right (show (I.card:ℝ) ≤ a by exact_mod_cast sa) ne).trans_lt m
  by_cases he : a = I.card
  · rw [he,tsub_self] at n
    rw [empty_cap n,sum_empty,zero_add] at sum
    rw [he] at b
    linarith only [hu,sum,b]
  have pa : 2 ≤ I.card := by
    by_contra! k
    by_cases kk : I.card=0
    · rw [show I.card=0 by omega,Nat.cast_zero,zero_mul] at hu
      exact hu.not_ge (h.pos.nn.mono sc).sum
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show I.card=1 by omega)
    have a : Strong.cover G X {x} = row G X x := by
      ext j
      simp [Strong.cover,row]
    rw [a,card_singleton,Nat.cast_one,one_mul] at hu
    have y := mi x (s (mem_singleton_self _))
    rw [← row_sum] at y
    linarith only [hu,y,ez]
  have sub := sdiff_subset (s:=X) (t:=cover G X I)
  let U := X \ cover G X I
  let k := a-I.card
  have pk : 0 < k := by unfold k; omega
  have ka : k+2 ≤ a := by unfold k; omega
  have c : (k:ℝ) = (a:ℝ)-I.card := Nat.cast_sub sa
  have t : WeightSys G U w l δ k :=
    ⟨h.pos.mono sub,fun _ hj => h.len _ (sub hj),n,h.pal.subset sub⟩
  have d := box_subset box sub h.pos.nn
  have ll := len_mono h.pos.nn h.len sub
  have e' : energy G U w k ≤ energy G X w a := by
    unfold U k
    linarith only [a',mul_nonneg i (sub_nonneg.mpr ez)]
  have lb : (k:ℝ) ≤ ∑ i ∈ U,w i := by
    unfold U
    linarith only [sum,b,hu,c]
  have ub : (∑ i ∈ U,w i)-(k:ℝ) ≤ (∑ i ∈ X,w i)-(a:ℝ) := by
    by_contra! h'
    exact (not_le.mpr v.fail) (restore v.toSpan (by omega) safe v.bm (ih k (by omega)) pk t d
      (gap.mono sub) (ir.mono sub) e' ll h'.le)
  have j := ih k (by omega) t d (gap.mono sub) (ir.mono sub) pk lb (by
    unfold Forest.Safe value at *
    constructor <;> linarith only [safe.1,safe.2,e',ll,ub])
  have nt := len_nonneg t.pos.nn t.len
  have roof' := bound v.toSpan pk lb (by linarith only [ub,v.inc]) nt ll
    (Q:=value G U w k) (by rw [unroll];linarith only [t.test])
  have cash := charge v lc pk ka (core_nn t pk lb) nt ll roof' j ez ub (by
    unfold value U k at *
    rw [c]
    linarith only [a'])
  rw [c] at cash
  unfold U at cash
  linarith only [cash,sum,hu,c]

end Crown

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Granite
open Game617 Desk Soft Arcs Savings Track

variable {z ρ q j n l₀ S u α t₀ c r₀ : ℝ}

/-- The spread estimate survives subtracting a credit for the missing
mass above z. The residual still pays for a cross term. -/
lemma column (h : D.Pattern G Y (part Y t) w δ)
    (y : SpreadBound D Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (qz : D.total ≤ z) (pl : 0 < (∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))
    (np : 0 ≤ ρ)
    (sp : ρ ≤ 1/((∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))-1/(1-δ))
    (npay : ρ*(D.total-D.innerMass (part Y t))^2 ≤ D.innerMass (part Y t)) (i : V) :
    deep G Y w t z i + ρ*(holes G (part Y t) D.pay i * holes G (part Y t) D.pay i)
      ≤ holes G (part Y t) (w-D.pay) i := by
  let C := part Y t
  let L := (∑ i ∈ Y\C,w i)-4*D.innerMass C
  let P := holes G C D.pay i
  let J := D.total-D.innerMass C
  have n : 0 ≤ P := sum_nonneg fun _ _ => h.pay_nn _
  have b : P ≤ J := by
    unfold J C
    rw [← h.in_clique]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => h.pay_nn _
  have pL : 0 < L := pl
  have bound : ρ*(P*P) ≤ holes G C (w-D.pay) i := by
    have e : 2*(P/L)*P-(P/L)^2*L-P^2/(1-δ) ≤ holes G C (w-D.pay) i :=
      y (missed G C i) (filter_subset ..) (P/L)
    apply le_trans _ e
    have eq : (P/L)^2*L=P^2/L := by field_simp
    have s : ρ ≤ 1/L-1/(1-δ) := sp
    simp only [div_eq_mul_inv] at eq s ⊢
    linarith only [eq,mul_le_mul_of_nonneg_right s (sq_nonneg P)]
  unfold deep
  rw [front_eq d,← max_add_add_right]
  apply max_le (by rw [zero_add]; exact bound)
  have a : holes G C (main w t) i ≤ holes G C w i :=
    sum_le_sum fun _ hj => main_le d pw (h.sub (mem_filter.mp hj).1)
  have id : holes G C (w-D.pay) i = holes G C w i - P := by
    simp only [P,holes,Pi.sub_apply,sum_sub_distrib]
  change holes G C (main w t) i - z + ρ*(P*P) ≤ holes G C (w-D.pay) i
  have uc : ρ*J^2 ≤ D.innerMass C := npay
  have ad : J+D.innerMass C ≤ z := by unfold J; linarith only [qz]
  linarith only [a,id,b,ad,uc,mul_le_mul_of_nonneg_left (mul_self_le_mul_self n b) np]

lemma extra [Fintype V] (h : D.Pattern G Y (part Y t) w δ)
    (y : SpreadBound D Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (qz : D.total ≤ z) (pl : 0 < (∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))
    (np : 0 ≤ ρ)
    (sp : ρ ≤ 1/((∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))-1/(1-δ))
    (npay : ρ*(D.total-D.innerMass (part Y t))^2 ≤ D.innerMass (part Y t))
    (nr : 0 ≤ r₀) (ur : r₀ ≤ 3/2) (up : r₀ ≤ 4*ρ*(D.total-D.innerMass (part Y t))) :
    (D.total-D.innerMass (part Y t))^2+D.innerMass (part Y t)^2+
      r₀*(D.total-D.innerMass (part Y t))*D.innerMass (part Y t) +
      2*D.margin Y w (deep G Y w t z) ≤ D.returned G Y+Arcs.gone G Y (w-D.pay) := by
  let C := part Y t
  have b := collect_scaled h np nr ur up
  have n : 0 ≤ Arcs.gone G (Y\C) (w-D.pay) :=
    sub_nonneg.mpr (sq_upper _ (h.residual.mono sdiff_subset))
  have pr : D.margin Y w (deep G Y w t z) +
      ρ * (∑ i ∈ Y\C,(w-D.pay) i * (holes G C D.pay i * holes G C D.pay i)) ≤
      ∑ i ∈ Y\C,(w-D.pay) i * holes G C (w-D.pay) i := by
    rw [margin,← sum_sdiff h.sub,sum_eq_zero (s:=part Y t) fun i hi => by
      rw [deep_zero d h.cl w (h.total_nn.trans qz) hi,mul_zero],add_zero]
    unfold C
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← Pi.sub_apply]
    linarith only [mul_le_mul_of_nonneg_left (column h y d pw qz pl np sp npay i)
      (h.residual _ (mem_sdiff.mp hi).1)]
  unfold C at n pr
  linarith only [pr,n,mixed h,tensor_return h,b,gone_increase (G:=G) h.residual h.sub]

structure Info (z q j n l₀ S u : ℝ) : Prop where
  size : j+n=q
  nj : 0 ≤ j
  nn : 0 ≤ n
  row : q ≤ z
  cap : z ≤ 0.202
  sig : 0.94 ≤ S
  cover : j ≤ l₀
  bound : l₀+4*n ≤ 4.001*z
  paid : j^2+n^2 ≤ u
  earn : 0 < l₀ → ∀ ρ, 0 ≤ ρ → ρ ≤ 1/l₀-1/S → ρ*j^2 ≤ n →
    ∀ r : ℝ, 0 ≤ r → r ≤ 3/2 → r ≤ 4*ρ*j → j^2+n^2+r*j*n ≤ u

lemma info [Fintype V] (h : D.Pattern G Y (part Y t) w δ)
    (y : SpreadBound D Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (ud : δ ≤ 0.06) (qz : D.total ≤ z) (uz : z ≤ 0.202)
    (sz : (∑ i ∈ Y\part Y t,w i) ≤ 4.001*z) :
    Info z D.total (D.total-D.innerMass (part Y t)) (D.innerMass (part Y t))
      ((∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t)) (1-δ)
      (D.returned G Y + Arcs.gone G Y (w-D.pay)-2*D.margin Y w (deep G Y w t z)) := by
  have nn : 0 ≤ D.innerMass (part Y t) := sum_nonneg (h.away_bounds _).1
  have nj : 0 ≤ D.total-D.innerMass (part Y t) := by
    rw [← h.in_clique]
    exact sum_nonneg fun _ _ => h.pay_nn _
  refine ⟨by ring,nj,nn,qz,uz,by linarith only [ud],by linarith only [h.count],
    by linarith only [sz],?_,?_⟩
  · linarith only [Track.paid h d pw qz]
  intro pl p np sp npay r nr ur up
  linarith only [extra h y d pw qz pl np sp npay nr ur up]

namespace Info
variable (g₀ : Info z q j n l₀ S u)
include g₀
lemma split :
    5*q^2 ≤ 6*u ∨
      ∀ t : ℝ, q^2 ≤ u+(2-8*t)*j*n+4*t^2*l₀*n+4*j^2*n/S := by
  have ps : 0 < S := by linarith only [g₀.sig]
  have ls : l₀ ≤ S := by linarith only [g₀.bound,g₀.nn,g₀.cap,g₀.sig]
  have e : q^2=j^2+n^2+2*j*n := by rw [← g₀.size]; ring
  rcases g₀.nj.eq_or_lt with h|pj
  · subst j
    left; linarith only [g₀.paid,e,sq_nonneg n]
  have pl := pj.trans_le g₀.cover
  let ρ := min (1/l₀-1/S) (n/j^2)
  have np : 0 ≤ ρ := le_min (sub_nonneg.mpr (one_div_le_one_div_of_le pl ls))
    (div_nonneg g₀.nn (sq_nonneg j))
  have more := g₀.earn pl ρ np (min_le_left ..)
    ((le_div_iff₀ (pow_pos pj 2)).mp (min_le_right ..))
  rcases le_total (3/2:ℝ) (4*ρ*j) with t|t
  · left;linarith only [more _ (by norm_num) le_rfl t,e,sq_nonneg (j-n),sq_nonneg q]
  have c := more _ (by positivity) t le_rfl
  rcases le_total (n/j^2) (1/l₀-1/S) with h|h
  · left
    rw [show ρ=n/j^2 from min_eq_right h] at c
    have z0 : (n/j^2)*j^2=n := div_mul_cancel₀ _ (pow_ne_zero _ pj.ne')
    linarith only [c,e,congrArg (· * n) z0,sq_nonneg (j-5*n)]
  right
  rw [show ρ=1/l₀-1/S from min_eq_left h] at c
  intro t
  have hh : (8*t*j-4*t^2*l₀)-4*j^2/S ≤ 4*(1/l₀-1/S)*j*j := by
    field_simp
    linarith only [mul_nonneg ps.le (sq_nonneg (j-t*l₀))]
  have g := mul_le_mul_of_nonneg_right hh g₀.nn
  rw [sub_mul,div_mul_eq_mul_div] at g
  linarith only [c,e,g]

lemma correction (r : ℝ) :
    4*j^2*n/S ≤ 0.86*j*((1-2*r)*n+r^2*q) := by
  have nq : 0 ≤ q := by linarith only [g₀.size,g₀.nj,g₀.nn]
  have b : j*n ≤ q*((1-2*r)*n+r^2*q) := by
    linarith only [sq_nonneg (n-r*q),congrArg (· * n) g₀.size]
  have pos : 0 ≤ (1-2*r)*n+r^2*q := by
    rcases nq.eq_or_lt with e|p
    · have z : n=0 := by linarith only [e,g₀.size,g₀.nj,g₀.nn]
      rw [z,← e];ring_nf;exact le_rfl
    exact nonneg_of_mul_nonneg_right ((mul_nonneg g₀.nj g₀.nn).trans b) p
  apply (div_le_iff₀ (by linarith only [g₀.sig] : 0 < S)).mpr
  have t : 4*q ≤ 0.86*S := by linarith only [g₀.row,g₀.cap,g₀.sig]
  linarith only [mul_le_mul_of_nonneg_left b g₀.nj,
    mul_le_mul_of_nonneg_right t (mul_nonneg g₀.nj pos)]

omit g₀ in
lemma quadratic {A B C x y : ℝ} (p : 0 < A) (t : B^2 ≤ 4*A*C) :
    B*x*y ≤ A*x^2 + C*y^2 := by
  apply le_of_mul_le_mul_left _ p
  linarith only [sq_nonneg (2*A*x-B*y),mul_le_mul_of_nonneg_right t (sq_nonneg y)]

def Check (α c t r : ℝ) : Prop :=
  1/6 ≤ c ∧
  0 < c-0.15-0.86*r^2 ∧
  (2-8*t+0.86*(1-2*r-r^2))^2 ≤
    4*(c-0.15-0.86*r^2)*(2-8*t+16*t^2+0.86*(1-2*r)-(4*t^2*α)^2*5/3)

lemma gain (cut : l₀+4*n ≤ α*z) (price : Check α c t₀ r₀) :
    (1-c)*q^2 ≤ u+0.15*(z^2-q^2) := by
  rcases price with ⟨pc,p,d⟩
  have nq : 0 ≤ q := by linarith only [g₀.size,g₀.nj,g₀.nn]
  rcases g₀.split with h|h
  · linarith only [h,mul_le_mul_of_nonneg_right pc (sq_nonneg q),mul_self_le_mul_self nq g₀.row]
  have f := h t₀
  have corr := g₀.correction r₀
  have jp : j = q-n := by linarith only [g₀.size]
  rw [jp] at f corr
  have v := quadratic (x:=q) (y:=n) p d
  have w : 4*t₀^2*α*z*n ≤ 0.15*z^2+(4*t₀^2*α)^2*5/3*n^2 := by
    linarith only [sq_nonneg (0.3*z-4*t₀^2*α*n)]
  linarith only [v,w,f,corr,mul_le_mul_of_nonneg_left cut
    (mul_nonneg (sq_nonneg t₀) g₀.nn)]

lemma gain_all : 0.628*q^2 ≤ u+0.15*(z^2-q^2) := by
  have h := g₀.gain g₀.bound
    (show Check 4.001 0.372 0.213 0.451 by norm_num [Check])
  linarith only [h]

end Info

end Granite

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Wren
open Infer
variable {a z t e w d T k c s m G L p q x o W γ E P F J h r u B b : ℝ}

def alt (w o : ℝ) := 0.75001-0.5*w+o*(0.24999-0.5*w)
def share (q k t : ℝ) := q*k*(1-t)
def denom (c q k t : ℝ) := c*t + share q k t
def bank (a z e d T c s m G L : ℝ) :=
  (a-1)*(1-s*c)+d*L-d*m*G*T+e*(1+m*z)

def fee (e c k T a z t w d s G x : ℝ) :=
  s*(e*(2*c+T+2*k*x)+a*x*(G*(2*(c*t)+d*(k+T)*x)+(2*c+(k+T)*x)*w))

def profit (a z t e w d T k c s m G L x : ℝ) :=
  (1-d)*G*(bank a z e d T c s m G L+a*(s*x*(2*c-x)+m*z*w))-
    fee e c k T a z t w d s G x

def Works (a z t e w d T k c s m G L p q x o : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ o ∧ o ≤ 1 ∧
  (1-d)*G*(denom c q k t * a*(1-p)*alt w o + a*p*share q k t*(1-w) + p*k*e) ≤
    denom c q k t * profit a z t e w d T k c s m G L x

def Table (a z e d T s m G L : ℝ) :=
  0 ≤ s ∧ s ≤ 0.94 ∧ 0 ≤ m ∧
    ∀ t w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ w → w ≤ 1 →
    ∃ p q x o, Works a z t e w d T (a*z) (1+(1-a)*z) s m G L p q x o

lemma upper (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (nb : 0 ≤ B)
    (h₀ : Point d z γ 0 0 c k b P B F J u h (c*t) r)
    (pw : w = min 1 (γ*u))
    (nt : 0 ≤ t) (ut : t ≤ 1) (pq : 0 < q) (uq : q ≤ 1) :
    denom c q k t * ((r+γ*u-w)-P/(q*k)) ≤ share q k t*(1-w)+B ∧
    r+γ*u-w ≤ 0.75001-0.5*w ∧ r+γ*u-w ≤ 1-w := by
  have cap : r ≤ 1-γ*u := by simpa using h₀.cap
  have a := mul_pos pq pk
  have den : 0 ≤ denom c q k t :=
    (add_nonneg) (mul_nonneg pc.le nt) (mul_nonneg a.le (sub_nonneg.mpr ut))
  rcases le_total (γ*u) 1 with l|l
  · rw [pw,min_eq_right l,add_sub_cancel_right]
    have d₀ := h₀.test (q*k) c a (by linarith only [kc,mul_le_mul_of_nonneg_right uq pk.le]) le_rfl top
    rw [Packet617.denom,mul_div_cancel_left₀ _ pc.ne'] at d₀
    simp only [zero_mul,add_zero] at d₀
    have g : r ≤ 0.75001 - γ*u/2 := by simpa using h₀.large
    exact ⟨d₀,by linarith only [g],cap⟩
  rw [pw,min_eq_left l]
  refine ⟨?_,by linarith only [cap],by linarith only [cap]⟩
  exact (mul_nonpos_of_nonneg_of_nonpos den (by linarith only [cap,div_nonneg np a.le])).trans
    (by simpa using nb)


lemma blend (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (nb : 0 ≤ B)
    (h₀ : Point d z γ 0 0 c k b P B F J u h (c*t) r)
    (pw : w = min 1 (γ*u))
    (nt : 0 ≤ t) (ut : t ≤ 1)
    (p0 : 0 ≤ p) (pq : p ≤ q) (q0 : 0 < q) (q1 : q ≤ 1)
    (o0 : 0 ≤ o) (o1 : o ≤ 1) :
    denom c q k t * (k*(r+γ*u-w)-P) ≤
      denom c q k t * k*(1-p)*alt w o + k*p*share q k t*(1-w)+p*k*B := by
  obtain ⟨a,h₁,h₂⟩ := upper pc pk kc top np nb h₀ pw nt ut q0 q1
  have dg : 0 ≤ denom c q k t :=
    (add_nonneg) (mul_nonneg pc.le nt) (mul_nonneg (mul_pos q0 pk).le (sub_nonneg.mpr ut))
  have g : r+γ*u-w ≤ alt w o := by
    unfold alt
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr o1),
      mul_le_mul_of_nonneg_left h₂ o0]
  have y := mul_le_mul_of_nonneg_left a (mul_nonneg pk.le p0)
  have x : k*p*(P/(q*k)) ≤ P := by
    rw [← mul_div_assoc,div_le_iff₀ (mul_pos q0 pk)]
    linarith only [mul_le_mul_of_nonneg_left pq (mul_nonneg pk.le np)]
  linarith only [y,mul_le_mul_of_nonneg_left x dg,mul_le_mul_of_nonneg_left g
    (mul_nonneg dg (mul_nonneg pk.le (sub_nonneg.mpr (pq.trans q1))))]

lemma pos (pc : 0 < c) (pk : 0 < k) (nt : 0 ≤ t) (ut : t ≤ 1) (q0 : 0 < q) :
    0 < denom c q k t := by
  have hp := mul_pos q0 pk
  rcases nt.eq_or_lt with a|a
  · rw [← a,denom,share,mul_zero,zero_add,sub_zero,mul_one];exact hp
  exact add_pos_of_pos_of_nonneg (mul_pos pc a) (mul_nonneg hp.le (sub_nonneg.mpr ut))

lemma Works.apply (v : Works a z t e w d T k c s m G L p q x o)
    (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (nb : 0 ≤ B)
    (h₀ : Point d z γ 0 0 c k b P B F J u h (c*t) r)
    (pw : w = min 1 (γ*u))
    (nt : 0 ≤ t) (ut : t ≤ 1) (ng : 0 ≤ (1-d)*G)
    (nz : 0 ≤ z) (ak : a*z=k) (ze : z*e=B) :
    (1-d)*G*(k*(r+γ*u-w)-P) ≤ z*profit a z t e w d T k c s m G L x := by
  obtain ⟨n,y,a₀,b₀,_,_,e₀,f₀,win⟩ := v
  have b₁ := blend pc pk kc top np nb h₀ pw nt ut n y a₀ b₀ e₀ f₀
  apply le_of_mul_le_mul_left _ (pos pc pk nt ut a₀)
  have h : denom c q k t * k*(1-p)*alt w o + k*p*share q k t*(1-w)+p*k*B =
      z*(denom c q k t*a*(1-p)*alt w o + a*p*share q k t*(1-w) + p*k*e) := by
    rw [← ak,← ze];ring
  rw [h] at b₁
  linarith only [mul_le_mul_of_nonneg_left win nz,mul_le_mul_of_nonneg_left b₁ ng]


lemma balance (pd : 0 < d) (ud : d < 1) (pg : 0 < G) (ak : a*z=k)
    (cc : 1+(1-a)*z=c) (ze : z*e=d*G*E) :
    (1-d)*G*(d*z*L+(k-z)+d*G*E+
      k*Shell.cost d (d*G) c k T E (s/(1-d)) (m*z) u (c*t) x -
      Shell.bound d (d*G) c k T E (s/(1-d)) (m*z)) =
      z*profit a z t e w d T k c s m G L x -
      k*(d*G*u-w)*(s*x*(2*c+(k+T)*x)-(1-d)*G*m*z) := by
  have he : E = (z*e)/(d*G) := by
    exact (eq_div_iff (mul_pos pd pg).ne').mpr (by rw [ze,mul_comm])
  have ps := sub_pos.mpr ud
  rw [he,← ak,← cc]
  unfold Shell.cost Shell.rate Shell.bound profit bank fee
  field_simp
  ring


theorem Table.claim (v : Table a z e d T s m G L)
    (pd : 0 < d) (ud : d < 1) (pg : 0 < G)
    (wg : 0.94*(2+2*z+T) ≤ (1-d)*G) (nz : 0 ≤ z) (nt : 0 ≤ T)
    (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (ne : 0 ≤ E)
    (ak : a*z=k) (cc : 1+(1-a)*z=c) (ze : z*e=d*G*E) :
    Shell.Claim d z (d*G) c k b T E P F J (d*z*L) (s/(1-d)) (m*z) := by
  obtain ⟨ns,us,nm,v⟩ := v
  have ps := sub_pos.mpr ud
  have ph := mul_pos ps pg
  refine ⟨div_nonneg ns ps.le,mul_nonneg nm nz,?_⟩
  intro u h f r h₀
  let w := min 1 (d*G*u)
  have nw : 0 ≤ w := le_min zero_le_one (mul_nonneg (mul_pos pd pg).le h₀.length)
  let t := f/c
  have pt : 0 ≤ t := div_nonneg h₀.zero pc.le
  have ut : t ≤ 1 := (div_le_one pc).mpr h₀.full
  obtain ⟨p,q,x,o,win⟩ := v t w pt ut nw (min_le_left _ _)
  rw [ak,cc] at win
  have nx := win.2.2.2.2.1
  have ux := win.2.2.2.2.2.1
  have ft : f=c*t := (mul_div_cancel₀ f pc.ne').symm
  rw [ft] at h₀ ⊢
  have key := win.apply pc pk kc top np (mul_nonneg (mul_pos pd pg).le ne) h₀ rfl
    pt ut ph.le nz ak ze
  have eq := balance (s:=s) (m:=m) (t:=t) (L:=L) (x:=x) (u:=u) (w:=w) (T:=T) pd ud pg ak cc ze
  have ac : c+k=1+z := by linarith only [cc,ak]
  have cap : s*x*(2*c+(k+T)*x)-(1-d)*G*m*z ≤ (1-d)*G := by
    have l : s*x ≤ 0.94 := by linarith only [us,mul_le_mul_of_nonneg_left ux ns]
    have u : 2*c+(k+T)*x ≤ 2+2*z+T := by
      linarith only [ac,pk,mul_le_mul_of_nonneg_left ux (add_nonneg pk.le nt)]
    linarith only [wg,mul_le_mul l u (by positivity) (by norm_num),
      mul_nonneg (mul_nonneg ph.le nm) nz]
  refine ⟨x,nx,ux,?_⟩
  apply le_of_mul_le_mul_left _ ph
  linarith only [key,eq,mul_le_mul_of_nonneg_left cap
    (mul_nonneg pk.le (sub_nonneg.mpr (show w ≤ d*G*u from min_le_right _ _)))]

end Wren

end
end Packet617

/- Rational certificates for normalized tail masses at most 1.12. -/

namespace Packet617
namespace Wren.Lynx
open Bits
open scoped Classical
noncomputable section


def skip0 (Reg : ℕ) (B : Block 7) : Bool :=
  let b := 57
  let a0 := IntWord.const 0
  let a1 := IntWord.const 513
  let a2 := IntWord.const 3
  let a3 := IntWord.const Reg
  let a4 := IntWord.const 1
  let a5 := a3.times a4
  let a6 := a2.times (IntWord.const 100000)
  let a7 := a6.plus a5
  let a8 := IntWord.aff b 2 (B 1).1 (B 1).2
  let a9 := a7.times a8
  let a10 := a1.times (IntWord.const 20000000)
  let a11 := a10.bump b 2
  let a12 := a11.minus a9
  let a13 := IntWord.const 153
  let a14 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a15 := a13.times a14
  let a16 := a12.bump b 1
  let a17 := a15.times (IntWord.const 1000)
  let a18 := a17.bump b 2
  let a19 := a16.minus a18
  let a20 := a0.times (IntWord.const 10000000000)
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a22.minus a19
  let a24 := IntWord.const 1
  let a25 := a23.times (IntWord.const 10000)
  let a26 := a24.bump b 2
  let a27 := a26.bump b 1
  let a28 := a25.minus a27
  IntWord.pass b 4 a28

lemma skip0_ok (Reg : ℕ) : Proves 7 100000 (skip0 Reg) (fun u => 0 ≤ 0-(1.026-(3+↑(Reg)*0.00001)*u 1-1.53*u 6)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![4,2,2,2,2,2,1]
  let b := 57
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) Reg 1 (↑Reg) (by simp)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := p2.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := hr 1
  have p9 := p7.mul p8
  have p10 := p1.scale 20000000
  have p11 := p10.lift 1
  have p12 := p11.sub p9 (by decide +kernel)
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p14 := hr 6
  have p15 := p13.mul p14
  have p16 := p12.lift 6
  have p17 := p15.scale 1000
  have p18 := p17.lift 1
  have p19 := p16.sub p18 (by decide +kernel)
  have p20 := p0.scale 10000000000
  have p21 := p20.lift 1
  have p22 := p21.lift 6
  have p23 := p22.sub p19 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p25 := p23.scale 10000
  have p26 := p24.lift 1
  have p27 := p26.lift 6
  have p28 := p25.sub p27 (by decide +kernel)
  refine p28.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def skip1 (Reg : ℕ) (B : Block 7) : Bool :=
  let b := 85
  let a0 := IntWord.const 0
  let a1 := IntWord.const 1
  let a2 := IntWord.const Reg
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times (IntWord.const 100000)
  let a6 := a5.minus a4
  let a7 := IntWord.aff b 3 (B 5).1 (B 5).2
  let a8 := IntWord.const 3117
  let a9 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a10 := a8.times (IntWord.const 100)
  let a11 := a10.bump b 1
  let a12 := a11.plus a9
  let a13 := a12.times a12
  let a14 := a8.times (IntWord.const 10000000)
  let a15 := a14.bump b 1
  let a16 := a15.bump b 1
  let a17 := a13.minus a16
  let a18 := a7.times a17
  let a19 := IntWord.const 3
  let a20 := IntWord.aff b 6 (B 1).1 (B 1).2
  let a21 := a19.times a20
  let a22 := a18.bump b 6
  let a23 := a21.times (IntWord.const 10000000000)
  let a24 := a23.bump b 3
  let a25 := a24.bump b 1
  let a26 := a25.bump b 1
  let a27 := a22.minus a26
  let a28 := a6.times a27
  let a29 := a0.times (IntWord.const 100000000000000000000)
  let a30 := a29.bump b 6
  let a31 := a30.bump b 3
  let a32 := a31.bump b 1
  let a33 := a32.bump b 1
  let a34 := a33.minus a28
  let a35 := IntWord.const 1
  let a36 := a35.times (IntWord.const 1000000)
  let a37 := a36.bump b 6
  let a38 := a37.bump b 3
  let a39 := a38.bump b 1
  let a40 := a39.bump b 1
  let a41 := a34.minus a40
  IntWord.pass b 12 a41

lemma skip1_ok (Reg : ℕ) : Proves 7 100000 (skip1 Reg) (fun u => 0 ≤ 0-(1-↑(Reg)*0.00001)*(u 5*((3.117+u 6)*(3.117+u 6)-3.117)-3*u 1)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![12,6,6,6,6,3,1]
  let b := 85
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) Reg 1 (↑Reg) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.scale 100000
  have p6 := p5.sub p4 (by decide +kernel)
  have p7 := hr 5
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) 3117 1000 3.117 (by norm_num)
  have p9 := hr 6
  have p10 := p8.scale 100
  have p11 := p10.lift 6
  have p12 := p11.add p9 (by decide +kernel)
  have p13 := p12.mul p12
  have p14 := p8.scale 10000000
  have p15 := p14.lift 6
  have p16 := p15.lift 6
  have p17 := p13.sub p16 (by decide +kernel)
  have p18 := p7.mul p17
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p20 := hr 1
  have p21 := p19.mul p20
  have p22 := p18.lift 1
  have p23 := p21.scale 10000000000
  have p24 := p23.lift 5
  have p25 := p24.lift 6
  have p26 := p25.lift 6
  have p27 := p22.sub p26 (by decide +kernel)
  have p28 := p6.mul p27
  have p29 := p0.scale 100000000000000000000
  have p30 := p29.lift 1
  have p31 := p30.lift 5
  have p32 := p31.lift 6
  have p33 := p32.lift 6
  have p34 := p33.sub p28 (by decide +kernel)
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p36 := p35.scale 1000000
  have p37 := p36.lift 1
  have p38 := p37.lift 5
  have p39 := p38.lift 6
  have p40 := p39.lift 6
  have p41 := p34.sub p40 (by decide +kernel)
  refine p41.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def skip2 (B : Block 7) : Bool :=
  let b := 53
  let a0 := IntWord.const 0
  let a1 := IntWord.const 1
  let a2 := IntWord.const 24999
  let a3 := IntWord.aff b 2 (B 0).1 (B 0).2
  let a4 := a2.times a3
  let a5 := a1.times (IntWord.const 10000000000)
  let a6 := a5.bump b 2
  let a7 := a6.minus a4
  let a8 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a9 := a7.bump b 1
  let a10 := a8.times (IntWord.const 100000)
  let a11 := a10.bump b 2
  let a12 := a9.minus a11
  let a13 := a0.times (IntWord.const 10000000000)
  let a14 := a13.bump b 2
  let a15 := a14.bump b 1
  let a16 := a15.minus a12
  let a17 := IntWord.const 1
  let a18 := a16.times (IntWord.const 10000)
  let a19 := a17.bump b 2
  let a20 := a19.bump b 1
  let a21 := a18.minus a20
  IntWord.pass b 4 a21

lemma skip2_ok : Proves 7 100000 skip2 (fun u => 0 ≤ 0-(1-0.24999*u 0-u 3)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![2,2,2,1,1,1,1]
  let b := 53
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p3 := hr 0
  have p4 := p2.mul p3
  have p5 := p1.scale 10000000000
  have p6 := p5.lift 0
  have p7 := p6.sub p4 (by decide +kernel)
  have p8 := hr 3
  have p9 := p7.lift 3
  have p10 := p8.scale 100000
  have p11 := p10.lift 0
  have p12 := p9.sub p11 (by decide +kernel)
  have p13 := p0.scale 10000000000
  have p14 := p13.lift 0
  have p15 := p14.lift 3
  have p16 := p15.sub p12 (by decide +kernel)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p18 := p16.scale 10000
  have p19 := p17.lift 0
  have p20 := p19.lift 3
  have p21 := p18.sub p20 (by decide +kernel)
  refine p21.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def skip3 (Gz : ℕ) (B : Block 7) : Bool :=
  let b := 86
  let a0 := IntWord.const 0
  let a1 := IntWord.aff b 3 (B 5).1 (B 5).2
  let a2 := IntWord.const 2
  let a3 := IntWord.const 26
  let a4 := a3.times a1
  let a5 := a2.times (IntWord.const 2500000)
  let a6 := a5.bump b 3
  let a7 := a6.plus a4
  let a8 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a9 := a7.bump b 1
  let a10 := a8.times (IntWord.const 25)
  let a11 := a10.bump b 3
  let a12 := a9.plus a11
  let a13 := IntWord.const Gz
  let a14 := IntWord.const 1
  let a15 := a13.times a14
  let a16 := IntWord.aff b 18 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a12.times (IntWord.const 4000)
  let a19 := a18.bump b 18
  let a20 := a17.bump b 3
  let a21 := a20.bump b 1
  let a22 := a19.plus a21
  let a23 := a1.times a22
  let a24 := a23.times a8
  let a25 := IntWord.aff b 9 (B 3).1 (B 3).2
  let a26 := a16.times a25
  let a27 := a24.bump b 9
  let a28 := a26.times (IntWord.const 10000000000)
  let a29 := a28.bump b 3
  let a30 := a29.bump b 3
  let a31 := a30.bump b 1
  let a32 := a31.bump b 1
  let a33 := a27.minus a32
  let a34 := a0.times (IntWord.const 100000000000000000000)
  let a35 := a34.bump b 18
  let a36 := a35.bump b 9
  let a37 := a36.bump b 3
  let a38 := a37.bump b 3
  let a39 := a38.bump b 1
  let a40 := a39.bump b 1
  let a41 := a40.minus a33
  let a42 := IntWord.const 1
  let a43 := a42.times (IntWord.const 1000000)
  let a44 := a43.bump b 18
  let a45 := a44.bump b 9
  let a46 := a45.bump b 3
  let a47 := a46.bump b 3
  let a48 := a47.bump b 1
  let a49 := a48.bump b 1
  let a50 := a41.minus a49
  IntWord.pass b 36 a50

lemma skip3_ok (Gz : ℕ) : Proves 7 100000 (skip3 Gz) (fun u => 0 ≤ 0-(u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*u 6-u 1*u 3)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![36,18,18,9,9,3,1]
  let b := 86
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := hr 5
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p4 := p3.mul p1
  have p5 := p2.scale 2500000
  have p6 := p5.lift 5
  have p7 := p6.add p4 (by decide +kernel)
  have p8 := hr 6
  have p9 := p7.lift 6
  have p10 := p8.scale 25
  have p11 := p10.lift 5
  have p12 := p9.add p11 (by decide +kernel)
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p14 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p15 := p13.mul p14
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p12.scale 4000
  have p19 := p18.lift 1
  have p20 := p17.lift 5
  have p21 := p20.lift 6
  have p22 := p19.add p21 (by decide +kernel)
  have p23 := p1.mul p22
  have p24 := p23.mul p8
  have p25 := hr 3
  have p26 := p16.mul p25
  have p27 := p24.lift 3
  have p28 := p26.scale 10000000000
  have p29 := p28.lift 5
  have p30 := p29.lift 5
  have p31 := p30.lift 6
  have p32 := p31.lift 6
  have p33 := p27.sub p32 (by decide +kernel)
  have p34 := p0.scale 100000000000000000000
  have p35 := p34.lift 1
  have p36 := p35.lift 3
  have p37 := p36.lift 5
  have p38 := p37.lift 5
  have p39 := p38.lift 6
  have p40 := p39.lift 6
  have p41 := p40.sub p33 (by decide +kernel)
  have p42 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p43 := p42.scale 1000000
  have p44 := p43.lift 1
  have p45 := p44.lift 3
  have p46 := p45.lift 5
  have p47 := p46.lift 5
  have p48 := p47.lift 6
  have p49 := p48.lift 6
  have p50 := p41.sub p49 (by decide +kernel)
  refine p50.yes (m:=36) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=36) rfl ?_
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def skip4 (Gz : ℕ) (B : Block 7) : Bool :=
  let b := 108
  let a0 := IntWord.const 0
  let a1 := IntWord.aff b 16 (B 1).1 (B 1).2
  let a2 := IntWord.aff b 8 (B 3).1 (B 3).2
  let a3 := a1.times a2
  let a4 := IntWord.aff b 2 (B 5).1 (B 5).2
  let a5 := IntWord.const 2
  let a6 := IntWord.const 26
  let a7 := a6.times a4
  let a8 := a5.times (IntWord.const 2500000)
  let a9 := a8.bump b 2
  let a10 := a9.plus a7
  let a11 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a12 := a10.bump b 1
  let a13 := a11.times (IntWord.const 25)
  let a14 := a13.bump b 2
  let a15 := a12.plus a14
  let a16 := IntWord.const Gz
  let a17 := IntWord.const 1
  let a18 := a16.times a17
  let a19 := a18.times a1
  let a20 := a15.times (IntWord.const 4000)
  let a21 := a20.bump b 16
  let a22 := a19.bump b 2
  let a23 := a22.bump b 1
  let a24 := a21.plus a23
  let a25 := a4.times a24
  let a26 := IntWord.const 1
  let a27 := IntWord.aff b 48 (B 0).1 (B 0).2
  let a28 := a26.times (IntWord.const 100000)
  let a29 := a28.bump b 48
  let a30 := a29.minus a27
  let a31 := a30.times a1
  let a32 := a4.times (IntWord.const 100000)
  let a33 := a32.bump b 48
  let a34 := a33.bump b 16
  let a35 := a31.bump b 2
  let a36 := a34.plus a35
  let a37 := a25.times a36
  let a38 := a3.times (IntWord.const 1000000000000000)
  let a39 := a38.bump b 48
  let a40 := a39.bump b 16
  let a41 := a40.bump b 2
  let a42 := a41.bump b 2
  let a43 := a42.bump b 2
  let a44 := a43.bump b 1
  let a45 := a37.bump b 8
  let a46 := a44.minus a45
  let a47 := a0.times (IntWord.const 10000000000000000000000000)
  let a48 := a47.bump b 48
  let a49 := a48.bump b 16
  let a50 := a49.bump b 16
  let a51 := a50.bump b 8
  let a52 := a51.bump b 2
  let a53 := a52.bump b 2
  let a54 := a53.bump b 2
  let a55 := a54.bump b 1
  let a56 := a55.minus a46
  let a57 := IntWord.const 1
  let a58 := a57.times (IntWord.const 100000000000)
  let a59 := a58.bump b 48
  let a60 := a59.bump b 16
  let a61 := a60.bump b 16
  let a62 := a61.bump b 8
  let a63 := a62.bump b 2
  let a64 := a63.bump b 2
  let a65 := a64.bump b 2
  let a66 := a65.bump b 1
  let a67 := a56.minus a66
  IntWord.pass b 96 a67

lemma skip4_ok (Gz : ℕ) : Proves 7 100000 (skip4 Gz) (fun u => 0 ≤ 0-(u 1*u 3-u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(u 5+(1-u 0)*u 1))-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![48,16,16,8,8,2,1]
  let b := 108
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := hr 1
  have p2 := hr 3
  have p3 := p1.mul p2
  have p4 := hr 5
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p7 := p6.mul p4
  have p8 := p5.scale 2500000
  have p9 := p8.lift 5
  have p10 := p9.add p7 (by decide +kernel)
  have p11 := hr 6
  have p12 := p10.lift 6
  have p13 := p11.scale 25
  have p14 := p13.lift 5
  have p15 := p12.add p14 (by decide +kernel)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p18 := p16.mul p17
  have p19 := p18.mul p1
  have p20 := p15.scale 4000
  have p21 := p20.lift 1
  have p22 := p19.lift 5
  have p23 := p22.lift 6
  have p24 := p21.add p23 (by decide +kernel)
  have p25 := p4.mul p24
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p27 := hr 0
  have p28 := p26.scale 100000
  have p29 := p28.lift 0
  have p30 := p29.sub p27 (by decide +kernel)
  have p31 := p30.mul p1
  have p32 := p4.scale 100000
  have p33 := p32.lift 0
  have p34 := p33.lift 1
  have p35 := p31.lift 5
  have p36 := p34.add p35 (by decide +kernel)
  have p37 := p25.mul p36
  have p38 := p3.scale 1000000000000000
  have p39 := p38.lift 0
  have p40 := p39.lift 1
  have p41 := p40.lift 5
  have p42 := p41.lift 5
  have p43 := p42.lift 5
  have p44 := p43.lift 6
  have p45 := p37.lift 3
  have p46 := p44.sub p45 (by decide +kernel)
  have p47 := p0.scale 10000000000000000000000000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 1
  have p51 := p50.lift 3
  have p52 := p51.lift 5
  have p53 := p52.lift 5
  have p54 := p53.lift 5
  have p55 := p54.lift 6
  have p56 := p55.sub p46 (by decide +kernel)
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p58 := p57.scale 100000000000
  have p59 := p58.lift 0
  have p60 := p59.lift 1
  have p61 := p60.lift 1
  have p62 := p61.lift 3
  have p63 := p62.lift 5
  have p64 := p63.lift 5
  have p65 := p64.lift 5
  have p66 := p65.lift 6
  have p67 := p56.sub p66 (by decide +kernel)
  refine p67.yes (m:=96) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=48) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def skip5 (Gz : ℕ) (B : Block 7) : Bool :=
  let b := 66
  let a0 := IntWord.const 0
  let a1 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a2 := IntWord.const 26
  let a3 := IntWord.aff b 2 (B 5).1 (B 5).2
  let a4 := a2.times a3
  let a5 := IntWord.const 2
  let a6 := a5.times (IntWord.const 2500000)
  let a7 := a6.bump b 2
  let a8 := a4.plus a7
  let a9 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a10 := a8.bump b 1
  let a11 := a9.times (IntWord.const 25)
  let a12 := a11.bump b 2
  let a13 := a10.plus a12
  let a14 := a1.times a13
  let a15 := a7.plus a4
  let a16 := a15.bump b 1
  let a17 := a16.plus a12
  let a18 := IntWord.const Gz
  let a19 := IntWord.const 1
  let a20 := a18.times a19
  let a21 := IntWord.aff b 8 (B 1).1 (B 1).2
  let a22 := a20.times a21
  let a23 := a17.times (IntWord.const 4000)
  let a24 := a23.bump b 8
  let a25 := a22.bump b 2
  let a26 := a25.bump b 1
  let a27 := a24.plus a26
  let a28 := IntWord.const 1
  let a29 := IntWord.aff b 16 (B 0).1 (B 0).2
  let a30 := a28.times (IntWord.const 100000)
  let a31 := a30.bump b 16
  let a32 := a31.minus a29
  let a33 := a27.times a32
  let a34 := a14.times (IntWord.const 4000)
  let a35 := a34.bump b 16
  let a36 := a35.bump b 8
  let a37 := a33.bump b 4
  let a38 := a36.minus a37
  let a39 := a0.times (IntWord.const 1000000000000000)
  let a40 := a39.bump b 16
  let a41 := a40.bump b 8
  let a42 := a41.bump b 4
  let a43 := a42.bump b 2
  let a44 := a43.bump b 1
  let a45 := a44.minus a38
  let a46 := IntWord.const 1
  let a47 := a46.times (IntWord.const 10)
  let a48 := a47.bump b 16
  let a49 := a48.bump b 8
  let a50 := a49.bump b 4
  let a51 := a50.bump b 2
  let a52 := a51.bump b 1
  let a53 := a45.minus a52
  IntWord.pass b 32 a53

lemma skip5_ok (Gz : ℕ) : Proves 7 100000 (skip5 Gz) (fun u => 0 ≤ 0-(u 3*(1.04*u 5+2+u 6)-(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1-u 0))-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![16,8,8,4,4,2,1]
  let b := 66
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := hr 3
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p3 := hr 5
  have p4 := p2.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := p5.scale 2500000
  have p7 := p6.lift 5
  have p8 := p4.add p7 (by decide +kernel)
  have p9 := hr 6
  have p10 := p8.lift 6
  have p11 := p9.scale 25
  have p12 := p11.lift 5
  have p13 := p10.add p12 (by decide +kernel)
  have p14 := p1.mul p13
  have p15 := p7.add p4 (by decide +kernel)
  have p16 := p15.lift 6
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p20 := p18.mul p19
  have p21 := hr 1
  have p22 := p20.mul p21
  have p23 := p17.scale 4000
  have p24 := p23.lift 1
  have p25 := p22.lift 5
  have p26 := p25.lift 6
  have p27 := p24.add p26 (by decide +kernel)
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p29 := hr 0
  have p30 := p28.scale 100000
  have p31 := p30.lift 0
  have p32 := p31.sub p29 (by decide +kernel)
  have p33 := p27.mul p32
  have p34 := p14.scale 4000
  have p35 := p34.lift 0
  have p36 := p35.lift 1
  have p37 := p33.lift 3
  have p38 := p36.sub p37 (by decide +kernel)
  have p39 := p0.scale 1000000000000000
  have p40 := p39.lift 0
  have p41 := p40.lift 1
  have p42 := p41.lift 3
  have p43 := p42.lift 5
  have p44 := p43.lift 6
  have p45 := p44.sub p38 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p47 := p46.scale 10
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 3
  have p51 := p50.lift 5
  have p52 := p51.lift 6
  have p53 := p45.sub p52 (by decide +kernel)
  refine p53.yes (m:=32) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def wing (Gz q0 S0 P0 PT PZ M0 M1 l0 Pval o0 I0 I1 I2 I3 I4 I5 Reg I6 I7 I8 : ℕ) (B : Block 7) : Bool :=
  let b := 277
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 5).1 (B 5).2
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.const 2
  let a6 := IntWord.const 26
  let a7 := a6.times a1
  let a8 := a5.times (IntWord.const 2500000)
  let a9 := a8.bump b 4
  let a10 := a9.plus a7
  let a11 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a12 := a10.bump b 1
  let a13 := a11.times (IntWord.const 25)
  let a14 := a13.bump b 4
  let a15 := a12.plus a14
  let a16 := IntWord.const Gz
  let a17 := IntWord.const 1
  let a18 := a16.times a17
  let a19 := IntWord.aff b 360 (B 1).1 (B 1).2
  let a20 := a18.times a19
  let a21 := a15.times (IntWord.const 4000)
  let a22 := a21.bump b 360
  let a23 := a20.bump b 4
  let a24 := a23.bump b 1
  let a25 := a22.plus a24
  let a26 := a4.times a25
  let a27 := IntWord.aff b 1440 (B 0).1 (B 0).2
  let a28 := a2.bump b 1440
  let a29 := a28.minus a27
  let a30 := a29.times a19
  let a31 := a0.times (IntWord.const 10000000000)
  let a32 := a31.bump b 1440
  let a33 := a32.bump b 360
  let a34 := a33.plus a30
  let a35 := IntWord.aff b 120 (B 2).1 (B 2).2
  let a36 := a34.times a35
  let a37 := IntWord.const q0
  let a38 := a37.times a17
  let a39 := a27.times a19
  let a40 := a38.times a39
  let a41 := a2.bump b 120
  let a42 := a41.minus a35
  let a43 := a40.times a42
  let a44 := a36.times (IntWord.const 100000)
  let a45 := a44.plus a43
  let a46 := a27.minus a28
  let a47 := IntWord.const S0
  let a48 := a47.times a17
  let a49 := a48.times a34
  let a50 := a0.times (IntWord.const 1000000000000000)
  let a51 := a50.bump b 1440
  let a52 := a51.bump b 360
  let a53 := a52.minus a49
  let a54 := a46.times a53
  let a55 := IntWord.const P0
  let a56 := a55.times a17
  let a57 := IntWord.const PT
  let a58 := a57.times a17
  let a59 := a58.times a11
  let a60 := a56.times (IntWord.const 100000)
  let a61 := a60.bump b 1
  let a62 := a61.plus a59
  let a63 := IntWord.const PZ
  let a64 := a63.times a17
  let a65 := a64.times a19
  let a66 := a62.bump b 360
  let a67 := a65.bump b 1
  let a68 := a66.plus a67
  let a69 := a1.times a68
  let a70 := a54.bump b 4
  let a71 := a70.bump b 1
  let a72 := a69.times (IntWord.const 100000)
  let a73 := a72.bump b 1440
  let a74 := a73.bump b 1440
  let a75 := a71.plus a74
  let a76 := IntWord.const M0
  let a77 := a76.times a17
  let a78 := IntWord.const M1
  let a79 := a78.times a17
  let a80 := IntWord.aff b 40 (B 3).1 (B 3).2
  let a81 := a79.times a80
  let a82 := a77.times (IntWord.const 100000)
  let a83 := a82.bump b 40
  let a84 := a83.plus a81
  let a85 := a1.times a84
  let a86 := a85.times a25
  let a87 := a86.times a11
  let a88 := a75.times (IntWord.const 10000000000)
  let a89 := a88.bump b 40
  let a90 := a89.bump b 4
  let a91 := a90.bump b 1
  let a92 := a87.bump b 1440
  let a93 := a92.bump b 1440
  let a94 := a91.minus a93
  let a95 := a84.times a19
  let a96 := a50.bump b 360
  let a97 := a96.bump b 40
  let a98 := a97.plus a95
  let a99 := a80.times a98
  let a100 := a94.bump b 40
  let a101 := a99.times (IntWord.const 10000000000)
  let a102 := a101.bump b 1440
  let a103 := a102.bump b 1440
  let a104 := a103.bump b 4
  let a105 := a104.bump b 4
  let a106 := a105.bump b 1
  let a107 := a106.bump b 1
  let a108 := a100.plus a107
  let a109 := IntWord.const l0
  let a110 := a109.times a17
  let a111 := a48.times a110
  let a112 := a5.times a34
  let a113 := a110.times (IntWord.const 100000)
  let a114 := a113.bump b 1440
  let a115 := a114.bump b 360
  let a116 := a112.minus a115
  let a117 := a111.times a116
  let a118 := IntWord.aff b 20 (B 4).1 (B 4).2
  let a119 := a95.times a118
  let a120 := a117.bump b 40
  let a121 := a120.bump b 20
  let a122 := a119.bump b 1440
  let a123 := a121.plus a122
  let a124 := IntWord.const Pval
  let a125 := a124.times a17
  let a126 := a2.minus a125
  let a127 := IntWord.const 75001
  let a128 := IntWord.const 1
  let a129 := a128.times a118
  let a130 := a127.times (IntWord.const 2)
  let a131 := a130.bump b 20
  let a132 := a131.minus a129
  let a133 := IntWord.const o0
  let a134 := a133.times a17
  let a135 := IntWord.const 24999
  let a136 := a135.times (IntWord.const 2)
  let a137 := a136.bump b 20
  let a138 := a137.minus a129
  let a139 := a134.times a138
  let a140 := a132.times (IntWord.const 100000)
  let a141 := a140.plus a139
  let a142 := a126.times a141
  let a143 := a142.times (IntWord.const 50000)
  let a144 := a143.bump b 1440
  let a145 := a144.bump b 360
  let a146 := a145.bump b 40
  let a147 := a123.minus a146
  let a148 := a27.times a147
  let a149 := a108.bump b 20
  let a150 := a148.times (IntWord.const 100000)
  let a151 := a150.bump b 40
  let a152 := a151.bump b 4
  let a153 := a152.bump b 4
  let a154 := a153.bump b 1
  let a155 := a154.bump b 1
  let a156 := a149.plus a155
  let a157 := a45.times a156
  let a158 := a27.times a125
  let a159 := a158.times a43
  let a160 := a2.bump b 20
  let a161 := a160.minus a118
  let a162 := a159.times a161
  let a163 := a162.times (IntWord.const 1000000000000000)
  let a164 := a163.bump b 1440
  let a165 := a164.bump b 360
  let a166 := a165.bump b 40
  let a167 := a166.bump b 40
  let a168 := a167.bump b 4
  let a169 := a168.bump b 4
  let a170 := a169.bump b 1
  let a171 := a170.bump b 1
  let a172 := a157.minus a171
  let a173 := a125.times a39
  let a174 := a173.times a80
  let a175 := a174.times (IntWord.const 1000000000000000000000000000000)
  let a176 := a175.bump b 1440
  let a177 := a176.bump b 1440
  let a178 := a177.bump b 360
  let a179 := a178.bump b 120
  let a180 := a179.bump b 40
  let a181 := a180.bump b 20
  let a182 := a181.bump b 4
  let a183 := a182.bump b 4
  let a184 := a183.bump b 1
  let a185 := a184.bump b 1
  let a186 := a172.minus a185
  let a187 := a26.times a186
  let a188 := a112.bump b 1
  let a189 := a11.times (IntWord.const 100000)
  let a190 := a189.bump b 1440
  let a191 := a190.bump b 360
  let a192 := a188.plus a191
  let a193 := a5.times a39
  let a194 := a193.times a110
  let a195 := a192.times (IntWord.const 100000)
  let a196 := a194.bump b 1
  let a197 := a195.plus a196
  let a198 := a80.times a197
  let a199 := a27.times a110
  let a200 := a5.times a36
  let a201 := a39.bump b 1
  let a202 := a201.plus a191
  let a203 := a1.times a202
  let a204 := a203.times a110
  let a205 := a200.times (IntWord.const 100000)
  let a206 := a205.bump b 4
  let a207 := a206.bump b 1
  let a208 := a204.bump b 120
  let a209 := a207.plus a208
  let a210 := a25.times a209
  let a211 := a202.times a110
  let a212 := a112.times (IntWord.const 100000)
  let a213 := a212.bump b 1
  let a214 := a213.plus a211
  let a215 := a214.times a118
  let a216 := a210.bump b 20
  let a217 := a215.times (IntWord.const 10000000000)
  let a218 := a217.bump b 360
  let a219 := a218.bump b 120
  let a220 := a219.bump b 4
  let a221 := a220.bump b 4
  let a222 := a221.bump b 1
  let a223 := a216.plus a222
  let a224 := a199.times a223
  let a225 := a198.times (IntWord.const 100000000000000000000)
  let a226 := a225.bump b 1440
  let a227 := a226.bump b 360
  let a228 := a227.bump b 120
  let a229 := a228.bump b 20
  let a230 := a229.bump b 4
  let a231 := a230.bump b 4
  let a232 := a231.bump b 1
  let a233 := a224.bump b 40
  let a234 := a232.plus a233
  let a235 := a48.times a234
  let a236 := IntWord.const I0
  let a237 := a236.times a17
  let a238 := a135.times a27
  let a239 := a32.minus a238
  let a240 := a239.bump b 40
  let a241 := a80.times (IntWord.const 100000)
  let a242 := a241.bump b 1440
  let a243 := a240.minus a242
  let a244 := a237.times a243
  let a245 := IntWord.const I1
  let a246 := a245.times a17
  let a247 := a1.times a25
  let a248 := a247.times a11
  let a249 := a19.times a80
  let a250 := a248.bump b 40
  let a251 := a249.times (IntWord.const 10000000000)
  let a252 := a251.bump b 4
  let a253 := a252.bump b 4
  let a254 := a253.bump b 1
  let a255 := a254.bump b 1
  let a256 := a250.minus a255
  let a257 := a246.times a256
  let a258 := a244.times (IntWord.const 10000000000)
  let a259 := a258.bump b 360
  let a260 := a259.bump b 4
  let a261 := a260.bump b 4
  let a262 := a261.bump b 1
  let a263 := a262.bump b 1
  let a264 := a257.bump b 1440
  let a265 := a263.plus a264
  let a266 := IntWord.const I2
  let a267 := a266.times a17
  let a268 := a1.times (IntWord.const 100000)
  let a269 := a268.bump b 1440
  let a270 := a269.bump b 360
  let a271 := a30.bump b 4
  let a272 := a270.plus a271
  let a273 := a247.times a272
  let a274 := a249.times (IntWord.const 1000000000000000)
  let a275 := a274.bump b 1440
  let a276 := a275.bump b 360
  let a277 := a276.bump b 4
  let a278 := a277.bump b 4
  let a279 := a278.bump b 4
  let a280 := a279.bump b 1
  let a281 := a273.bump b 40
  let a282 := a280.minus a281
  let a283 := a267.times a282
  let a284 := a265.times (IntWord.const 100000)
  let a285 := a284.bump b 360
  let a286 := a285.bump b 4
  let a287 := a283.bump b 1
  let a288 := a286.plus a287
  let a289 := IntWord.const I3
  let a290 := a289.times a17
  let a291 := a7.plus a9
  let a292 := a291.bump b 1
  let a293 := a292.plus a14
  let a294 := a80.times a293
  let a295 := a25.times a29
  let a296 := a294.times (IntWord.const 4000)
  let a297 := a296.bump b 1440
  let a298 := a297.bump b 360
  let a299 := a295.bump b 40
  let a300 := a298.minus a299
  let a301 := a290.times a300
  let a302 := a301.times (IntWord.const 10000000000)
  let a303 := a302.bump b 360
  let a304 := a303.bump b 4
  let a305 := a304.bump b 4
  let a306 := a305.bump b 1
  let a307 := a288.plus a306
  let a308 := IntWord.const I4
  let a309 := a308.times a17
  let a310 := a247.times a291
  let a311 := a19.times (IntWord.const 25000000000000000)
  let a312 := a311.bump b 4
  let a313 := a312.bump b 4
  let a314 := a313.bump b 4
  let a315 := a314.bump b 1
  let a316 := a310.plus a315
  let a317 := a80.times a316
  let a318 := a247.times a25
  let a319 := a318.times a29
  let a320 := a317.times (IntWord.const 4000)
  let a321 := a320.bump b 1440
  let a322 := a321.bump b 360
  let a323 := a322.bump b 1
  let a324 := a319.bump b 40
  let a325 := a323.minus a324
  let a326 := a309.times a325
  let a327 := a307.times (IntWord.const 100000)
  let a328 := a327.plus a326
  let a329 := IntWord.const I5
  let a330 := a329.times a17
  let a331 := IntWord.const 513
  let a332 := IntWord.const 3
  let a333 := IntWord.const Reg
  let a334 := a333.times a17
  let a335 := a332.times (IntWord.const 100000)
  let a336 := a335.plus a334
  let a337 := a336.times a19
  let a338 := a331.times (IntWord.const 20000000)
  let a339 := a338.bump b 360
  let a340 := a339.minus a337
  let a341 := IntWord.const 153
  let a342 := a341.times a11
  let a343 := a340.bump b 1
  let a344 := a342.times (IntWord.const 1000)
  let a345 := a344.bump b 360
  let a346 := a343.minus a345
  let a347 := a330.times a346
  let a348 := a347.times (IntWord.const 100000000000000000000)
  let a349 := a348.bump b 1440
  let a350 := a349.bump b 360
  let a351 := a350.bump b 40
  let a352 := a351.bump b 4
  let a353 := a352.bump b 4
  let a354 := a353.bump b 4
  let a355 := a354.bump b 1
  let a356 := a328.plus a355
  let a357 := IntWord.const I6
  let a358 := a357.times a17
  let a359 := a2.minus a334
  let a360 := IntWord.const 3117
  let a361 := a360.times (IntWord.const 100)
  let a362 := a361.bump b 1
  let a363 := a362.plus a11
  let a364 := a363.times a363
  let a365 := a360.times (IntWord.const 10000000)
  let a366 := a365.bump b 1
  let a367 := a366.bump b 1
  let a368 := a364.minus a367
  let a369 := a1.times a368
  let a370 := a332.times a19
  let a371 := a369.bump b 360
  let a372 := a370.times (IntWord.const 10000000000)
  let a373 := a372.bump b 4
  let a374 := a373.bump b 1
  let a375 := a374.bump b 1
  let a376 := a371.minus a375
  let a377 := a359.times a376
  let a378 := a358.times a377
  let a379 := a378.times (IntWord.const 10000000000)
  let a380 := a379.bump b 1440
  let a381 := a380.bump b 360
  let a382 := a381.bump b 40
  let a383 := a382.bump b 4
  let a384 := a383.bump b 4
  let a385 := a356.plus a384
  let a386 := IntWord.const I7
  let a387 := a386.times a17
  let a388 := a334.times a26
  let a389 := a388.times a1
  let a390 := IntWord.const 5
  let a391 := a390.times a19
  let a392 := a331.times (IntWord.const 200)
  let a393 := a392.bump b 360
  let a394 := a393.minus a391
  let a395 := a394.times (IntWord.const 100)
  let a396 := a395.bump b 1
  let a397 := a342.bump b 360
  let a398 := a396.minus a397
  let a399 := a389.times a398
  let a400 := a387.times a399
  let a401 := a385.times (IntWord.const 100)
  let a402 := a400.bump b 1440
  let a403 := a402.bump b 40
  let a404 := a401.plus a403
  let a405 := IntWord.const I8
  let a406 := a405.times a17
  let a407 := IntWord.const 253
  let a408 := a407.times a1
  let a409 := a395.bump b 4
  let a410 := a408.bump b 360
  let a411 := a409.minus a410
  let a412 := a389.times a411
  let a413 := a406.times a412
  let a414 := a404.bump b 4
  let a415 := a413.bump b 1440
  let a416 := a415.bump b 40
  let a417 := a416.bump b 1
  let a418 := a414.plus a417
  let a419 := a235.bump b 4
  let a420 := a419.bump b 4
  let a421 := a418.times (IntWord.const 100000000)
  let a422 := a421.bump b 1440
  let a423 := a422.bump b 120
  let a424 := a423.bump b 20
  let a425 := a420.plus a424
  let a426 := a45.times a425
  let a427 := a187.bump b 120
  let a428 := a426.bump b 40
  let a429 := a428.bump b 1
  let a430 := a427.minus a429
  IntWord.pass b 5760 a430

lemma wing_ok (Gz q0 S0 P0 PT PZ M0 M1 l0 Pval o0 I0 I1 I2 I3 I4 I5 Reg I6 I7 I8 : ℕ) : Proves 7 100000 (wing Gz q0 S0 P0 PT PZ M0 M1 l0 Pval o0 I0 I1 I2 I3 I4 I5 Reg I6 I7 I8) (fun u => 0 ≤ (1-u 5)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(((1+(1-u 0)*u 1)*u 2+↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*((u 0-1)*(1-↑(S0)*0.00001*(1+(1-u 0)*u 1))+u 5*(↑(P0)*0.00001+↑(PT)*0.00001*u 6+↑(PZ)*0.00001*u 1)-u 5*(↑(M0)*0.00001+↑(M1)*0.00001*u 3)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*u 6+u 3*(1+(↑(M0)*0.00001+↑(M1)*0.00001*u 3)*u 1)+u 0*(↑(S0)*0.00001*(↑(l0)*0.00001)*(2*(1+(1-u 0)*u 1)-↑(l0)*0.00001)+(↑(M0)*0.00001+↑(M1)*0.00001*u 3)*u 1*u 4-(1-↑(Pval)*0.00001)*(0.75001-0.5*u 4+↑(o0)*0.00001*(0.24999-0.5*u 4))))-u 0*(↑(Pval)*0.00001)*(↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*(1-u 4)-↑(Pval)*0.00001*(u 0*u 1)*u 3)-((1+(1-u 0)*u 1)*u 2+↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*(↑(S0)*0.00001*(u 3*(2*(1+(1-u 0)*u 1)+u 6+2*(u 0*u 1)*(↑(l0)*0.00001))+u 0*(↑(l0)*0.00001)*((2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(2*((1+(1-u 0)*u 1)*u 2)+u 5*(u 0*u 1+u 6)*(↑(l0)*0.00001))+(2*(1+(1-u 0)*u 1)+(u 0*u 1+u 6)*(↑(l0)*0.00001))*u 4))+(↑(I0)*0.00001*(1-0.24999*u 0-u 3)+↑(I1)*0.00001*(u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*u 6-u 1*u 3)+↑(I2)*0.00001*(u 1*u 3-u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(u 5+(1-u 0)*u 1))+↑(I3)*0.00001*(u 3*(1.04*u 5+2+u 6)-(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1-u 0))+↑(I4)*0.00001*(u 3*(u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1.04*u 5+2)+u 1)-u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1-u 0))+↑(I5)*0.00001*(1.026-(3+↑(Reg)*0.00001)*u 1-1.53*u 6)+↑(I6)*0.00001*((1-↑(Reg)*0.00001)*(u 5*((3.117+u 6)*(3.117+u 6)-3.117)-3*u 1))+↑(I7)*0.00001*(↑(Reg)*0.00001*((1-u 5)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1))*u 5*(1.026-5*u 1-1.53*u 6))+↑(I8)*0.00001*(↑(Reg)*0.00001*((1-u 5)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1))*u 5*(1.026-5*u 1-2.53*u 5))))) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![1440,360,120,40,20,4,1]
  let b := 277
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 5
  have p2 := p0.scale 100000
  have p3 := p2.lift 5
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p7 := p6.mul p1
  have p8 := p5.scale 2500000
  have p9 := p8.lift 5
  have p10 := p9.add p7 (by decide +kernel)
  have p11 := hr 6
  have p12 := p10.lift 6
  have p13 := p11.scale 25
  have p14 := p13.lift 5
  have p15 := p12.add p14 (by decide +kernel)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p18 := p16.mul p17
  have p19 := hr 1
  have p20 := p18.mul p19
  have p21 := p15.scale 4000
  have p22 := p21.lift 1
  have p23 := p20.lift 5
  have p24 := p23.lift 6
  have p25 := p22.add p24 (by decide +kernel)
  have p26 := p4.mul p25
  have p27 := hr 0
  have p28 := p2.lift 0
  have p29 := p28.sub p27 (by decide +kernel)
  have p30 := p29.mul p19
  have p31 := p0.scale 10000000000
  have p32 := p31.lift 0
  have p33 := p32.lift 1
  have p34 := p33.add p30 (by decide +kernel)
  have p35 := hr 2
  have p36 := p34.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) q0 1 (↑q0) (by simp)
  have p38 := p37.mul p17
  have p39 := p27.mul p19
  have p40 := p38.mul p39
  have p41 := p2.lift 2
  have p42 := p41.sub p35 (by decide +kernel)
  have p43 := p40.mul p42
  have p44 := p36.scale 100000
  have p45 := p44.add p43 (by decide +kernel)
  have p46 := p27.sub p28 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) S0 1 (↑S0) (by simp)
  have p48 := p47.mul p17
  have p49 := p48.mul p34
  have p50 := p0.scale 1000000000000000
  have p51 := p50.lift 0
  have p52 := p51.lift 1
  have p53 := p52.sub p49 (by decide +kernel)
  have p54 := p46.mul p53
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) P0 1 (↑P0) (by simp)
  have p56 := p55.mul p17
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) PT 1 (↑PT) (by simp)
  have p58 := p57.mul p17
  have p59 := p58.mul p11
  have p60 := p56.scale 100000
  have p61 := p60.lift 6
  have p62 := p61.add p59 (by decide +kernel)
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) PZ 1 (↑PZ) (by simp)
  have p64 := p63.mul p17
  have p65 := p64.mul p19
  have p66 := p62.lift 1
  have p67 := p65.lift 6
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p1.mul p68
  have p70 := p54.lift 5
  have p71 := p70.lift 6
  have p72 := p69.scale 100000
  have p73 := p72.lift 0
  have p74 := p73.lift 0
  have p75 := p71.add p74 (by decide +kernel)
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) M0 1 (↑M0) (by simp)
  have p77 := p76.mul p17
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) M1 1 (↑M1) (by simp)
  have p79 := p78.mul p17
  have p80 := hr 3
  have p81 := p79.mul p80
  have p82 := p77.scale 100000
  have p83 := p82.lift 3
  have p84 := p83.add p81 (by decide +kernel)
  have p85 := p1.mul p84
  have p86 := p85.mul p25
  have p87 := p86.mul p11
  have p88 := p75.scale 10000000000
  have p89 := p88.lift 3
  have p90 := p89.lift 5
  have p91 := p90.lift 6
  have p92 := p87.lift 0
  have p93 := p92.lift 0
  have p94 := p91.sub p93 (by decide +kernel)
  have p95 := p84.mul p19
  have p96 := p50.lift 1
  have p97 := p96.lift 3
  have p98 := p97.add p95 (by decide +kernel)
  have p99 := p80.mul p98
  have p100 := p94.lift 3
  have p101 := p99.scale 10000000000
  have p102 := p101.lift 0
  have p103 := p102.lift 0
  have p104 := p103.lift 5
  have p105 := p104.lift 5
  have p106 := p105.lift 6
  have p107 := p106.lift 6
  have p108 := p100.add p107 (by decide +kernel)
  have p109 := QR.atom (x:=t) (s:=s) (b:=b) l0 1 (↑l0) (by simp)
  have p110 := p109.mul p17
  have p111 := p48.mul p110
  have p112 := p5.mul p34
  have p113 := p110.scale 100000
  have p114 := p113.lift 0
  have p115 := p114.lift 1
  have p116 := p112.sub p115 (by decide +kernel)
  have p117 := p111.mul p116
  have p118 := hr 4
  have p119 := p95.mul p118
  have p120 := p117.lift 3
  have p121 := p120.lift 4
  have p122 := p119.lift 0
  have p123 := p121.add p122 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) Pval 1 (↑Pval) (by simp)
  have p125 := p124.mul p17
  have p126 := p2.sub p125 (by decide +kernel)
  have p127 := QR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p128 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p129 := p128.mul p118
  have p130 := p127.scale 2
  have p131 := p130.lift 4
  have p132 := p131.sub p129 (by decide +kernel)
  have p133 := QR.atom (x:=t) (s:=s) (b:=b) o0 1 (↑o0) (by simp)
  have p134 := p133.mul p17
  have p135 := QR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p136 := p135.scale 2
  have p137 := p136.lift 4
  have p138 := p137.sub p129 (by decide +kernel)
  have p139 := p134.mul p138
  have p140 := p132.scale 100000
  have p141 := p140.add p139 (by decide +kernel)
  have p142 := p126.mul p141
  have p143 := p142.scale 50000
  have p144 := p143.lift 0
  have p145 := p144.lift 1
  have p146 := p145.lift 3
  have p147 := p123.sub p146 (by decide +kernel)
  have p148 := p27.mul p147
  have p149 := p108.lift 4
  have p150 := p148.scale 100000
  have p151 := p150.lift 3
  have p152 := p151.lift 5
  have p153 := p152.lift 5
  have p154 := p153.lift 6
  have p155 := p154.lift 6
  have p156 := p149.add p155 (by decide +kernel)
  have p157 := p45.mul p156
  have p158 := p27.mul p125
  have p159 := p158.mul p43
  have p160 := p2.lift 4
  have p161 := p160.sub p118 (by decide +kernel)
  have p162 := p159.mul p161
  have p163 := p162.scale 1000000000000000
  have p164 := p163.lift 0
  have p165 := p164.lift 1
  have p166 := p165.lift 3
  have p167 := p166.lift 3
  have p168 := p167.lift 5
  have p169 := p168.lift 5
  have p170 := p169.lift 6
  have p171 := p170.lift 6
  have p172 := p157.sub p171 (by decide +kernel)
  have p173 := p125.mul p39
  have p174 := p173.mul p80
  have p175 := p174.scale 1000000000000000000000000000000
  have p176 := p175.lift 0
  have p177 := p176.lift 0
  have p178 := p177.lift 1
  have p179 := p178.lift 2
  have p180 := p179.lift 3
  have p181 := p180.lift 4
  have p182 := p181.lift 5
  have p183 := p182.lift 5
  have p184 := p183.lift 6
  have p185 := p184.lift 6
  have p186 := p172.sub p185 (by decide +kernel)
  have p187 := p26.mul p186
  have p188 := p112.lift 6
  have p189 := p11.scale 100000
  have p190 := p189.lift 0
  have p191 := p190.lift 1
  have p192 := p188.add p191 (by decide +kernel)
  have p193 := p5.mul p39
  have p194 := p193.mul p110
  have p195 := p192.scale 100000
  have p196 := p194.lift 6
  have p197 := p195.add p196 (by decide +kernel)
  have p198 := p80.mul p197
  have p199 := p27.mul p110
  have p200 := p5.mul p36
  have p201 := p39.lift 6
  have p202 := p201.add p191 (by decide +kernel)
  have p203 := p1.mul p202
  have p204 := p203.mul p110
  have p205 := p200.scale 100000
  have p206 := p205.lift 5
  have p207 := p206.lift 6
  have p208 := p204.lift 2
  have p209 := p207.add p208 (by decide +kernel)
  have p210 := p25.mul p209
  have p211 := p202.mul p110
  have p212 := p112.scale 100000
  have p213 := p212.lift 6
  have p214 := p213.add p211 (by decide +kernel)
  have p215 := p214.mul p118
  have p216 := p210.lift 4
  have p217 := p215.scale 10000000000
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p219.lift 5
  have p221 := p220.lift 5
  have p222 := p221.lift 6
  have p223 := p216.add p222 (by decide +kernel)
  have p224 := p199.mul p223
  have p225 := p198.scale 100000000000000000000
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 2
  have p229 := p228.lift 4
  have p230 := p229.lift 5
  have p231 := p230.lift 5
  have p232 := p231.lift 6
  have p233 := p224.lift 3
  have p234 := p232.add p233 (by decide +kernel)
  have p235 := p48.mul p234
  have p236 := QR.atom (x:=t) (s:=s) (b:=b) I0 1 (↑I0) (by simp)
  have p237 := p236.mul p17
  have p238 := p135.mul p27
  have p239 := p32.sub p238 (by decide +kernel)
  have p240 := p239.lift 3
  have p241 := p80.scale 100000
  have p242 := p241.lift 0
  have p243 := p240.sub p242 (by decide +kernel)
  have p244 := p237.mul p243
  have p245 := QR.atom (x:=t) (s:=s) (b:=b) I1 1 (↑I1) (by simp)
  have p246 := p245.mul p17
  have p247 := p1.mul p25
  have p248 := p247.mul p11
  have p249 := p19.mul p80
  have p250 := p248.lift 3
  have p251 := p249.scale 10000000000
  have p252 := p251.lift 5
  have p253 := p252.lift 5
  have p254 := p253.lift 6
  have p255 := p254.lift 6
  have p256 := p250.sub p255 (by decide +kernel)
  have p257 := p246.mul p256
  have p258 := p244.scale 10000000000
  have p259 := p258.lift 1
  have p260 := p259.lift 5
  have p261 := p260.lift 5
  have p262 := p261.lift 6
  have p263 := p262.lift 6
  have p264 := p257.lift 0
  have p265 := p263.add p264 (by decide +kernel)
  have p266 := QR.atom (x:=t) (s:=s) (b:=b) I2 1 (↑I2) (by simp)
  have p267 := p266.mul p17
  have p268 := p1.scale 100000
  have p269 := p268.lift 0
  have p270 := p269.lift 1
  have p271 := p30.lift 5
  have p272 := p270.add p271 (by decide +kernel)
  have p273 := p247.mul p272
  have p274 := p249.scale 1000000000000000
  have p275 := p274.lift 0
  have p276 := p275.lift 1
  have p277 := p276.lift 5
  have p278 := p277.lift 5
  have p279 := p278.lift 5
  have p280 := p279.lift 6
  have p281 := p273.lift 3
  have p282 := p280.sub p281 (by decide +kernel)
  have p283 := p267.mul p282
  have p284 := p265.scale 100000
  have p285 := p284.lift 1
  have p286 := p285.lift 5
  have p287 := p283.lift 6
  have p288 := p286.add p287 (by decide +kernel)
  have p289 := QR.atom (x:=t) (s:=s) (b:=b) I3 1 (↑I3) (by simp)
  have p290 := p289.mul p17
  have p291 := p7.add p9 (by decide +kernel)
  have p292 := p291.lift 6
  have p293 := p292.add p14 (by decide +kernel)
  have p294 := p80.mul p293
  have p295 := p25.mul p29
  have p296 := p294.scale 4000
  have p297 := p296.lift 0
  have p298 := p297.lift 1
  have p299 := p295.lift 3
  have p300 := p298.sub p299 (by decide +kernel)
  have p301 := p290.mul p300
  have p302 := p301.scale 10000000000
  have p303 := p302.lift 1
  have p304 := p303.lift 5
  have p305 := p304.lift 5
  have p306 := p305.lift 6
  have p307 := p288.add p306 (by decide +kernel)
  have p308 := QR.atom (x:=t) (s:=s) (b:=b) I4 1 (↑I4) (by simp)
  have p309 := p308.mul p17
  have p310 := p247.mul p291
  have p311 := p19.scale 25000000000000000
  have p312 := p311.lift 5
  have p313 := p312.lift 5
  have p314 := p313.lift 5
  have p315 := p314.lift 6
  have p316 := p310.add p315 (by decide +kernel)
  have p317 := p80.mul p316
  have p318 := p247.mul p25
  have p319 := p318.mul p29
  have p320 := p317.scale 4000
  have p321 := p320.lift 0
  have p322 := p321.lift 1
  have p323 := p322.lift 6
  have p324 := p319.lift 3
  have p325 := p323.sub p324 (by decide +kernel)
  have p326 := p309.mul p325
  have p327 := p307.scale 100000
  have p328 := p327.add p326 (by decide +kernel)
  have p329 := QR.atom (x:=t) (s:=s) (b:=b) I5 1 (↑I5) (by simp)
  have p330 := p329.mul p17
  have p331 := QR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p332 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p333 := QR.atom (x:=t) (s:=s) (b:=b) Reg 1 (↑Reg) (by simp)
  have p334 := p333.mul p17
  have p335 := p332.scale 100000
  have p336 := p335.add p334 (by decide +kernel)
  have p337 := p336.mul p19
  have p338 := p331.scale 20000000
  have p339 := p338.lift 1
  have p340 := p339.sub p337 (by decide +kernel)
  have p341 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p342 := p341.mul p11
  have p343 := p340.lift 6
  have p344 := p342.scale 1000
  have p345 := p344.lift 1
  have p346 := p343.sub p345 (by decide +kernel)
  have p347 := p330.mul p346
  have p348 := p347.scale 100000000000000000000
  have p349 := p348.lift 0
  have p350 := p349.lift 1
  have p351 := p350.lift 3
  have p352 := p351.lift 5
  have p353 := p352.lift 5
  have p354 := p353.lift 5
  have p355 := p354.lift 6
  have p356 := p328.add p355 (by decide +kernel)
  have p357 := QR.atom (x:=t) (s:=s) (b:=b) I6 1 (↑I6) (by simp)
  have p358 := p357.mul p17
  have p359 := p2.sub p334 (by decide +kernel)
  have p360 := QR.atom (x:=t) (s:=s) (b:=b) 3117 1000 3.117 (by norm_num)
  have p361 := p360.scale 100
  have p362 := p361.lift 6
  have p363 := p362.add p11 (by decide +kernel)
  have p364 := p363.mul p363
  have p365 := p360.scale 10000000
  have p366 := p365.lift 6
  have p367 := p366.lift 6
  have p368 := p364.sub p367 (by decide +kernel)
  have p369 := p1.mul p368
  have p370 := p332.mul p19
  have p371 := p369.lift 1
  have p372 := p370.scale 10000000000
  have p373 := p372.lift 5
  have p374 := p373.lift 6
  have p375 := p374.lift 6
  have p376 := p371.sub p375 (by decide +kernel)
  have p377 := p359.mul p376
  have p378 := p358.mul p377
  have p379 := p378.scale 10000000000
  have p380 := p379.lift 0
  have p381 := p380.lift 1
  have p382 := p381.lift 3
  have p383 := p382.lift 5
  have p384 := p383.lift 5
  have p385 := p356.add p384 (by decide +kernel)
  have p386 := QR.atom (x:=t) (s:=s) (b:=b) I7 1 (↑I7) (by simp)
  have p387 := p386.mul p17
  have p388 := p334.mul p26
  have p389 := p388.mul p1
  have p390 := QR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p391 := p390.mul p19
  have p392 := p331.scale 200
  have p393 := p392.lift 1
  have p394 := p393.sub p391 (by decide +kernel)
  have p395 := p394.scale 100
  have p396 := p395.lift 6
  have p397 := p342.lift 1
  have p398 := p396.sub p397 (by decide +kernel)
  have p399 := p389.mul p398
  have p400 := p387.mul p399
  have p401 := p385.scale 100
  have p402 := p400.lift 0
  have p403 := p402.lift 3
  have p404 := p401.add p403 (by decide +kernel)
  have p405 := QR.atom (x:=t) (s:=s) (b:=b) I8 1 (↑I8) (by simp)
  have p406 := p405.mul p17
  have p407 := QR.atom (x:=t) (s:=s) (b:=b) 253 100 2.53 (by norm_num)
  have p408 := p407.mul p1
  have p409 := p395.lift 5
  have p410 := p408.lift 1
  have p411 := p409.sub p410 (by decide +kernel)
  have p412 := p389.mul p411
  have p413 := p406.mul p412
  have p414 := p404.lift 5
  have p415 := p413.lift 0
  have p416 := p415.lift 3
  have p417 := p416.lift 6
  have p418 := p414.add p417 (by decide +kernel)
  have p419 := p235.lift 5
  have p420 := p419.lift 5
  have p421 := p418.scale 100000000
  have p422 := p421.lift 0
  have p423 := p422.lift 2
  have p424 := p423.lift 4
  have p425 := p420.add p424 (by decide +kernel)
  have p426 := p45.mul p425
  have p427 := p187.lift 2
  have p428 := p426.lift 3
  have p429 := p428.lift 6
  have p430 := p427.sub p429 (by decide +kernel)
  refine p430.yes (m:=5760) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1440) rfl ?_
  refine Grid.next (n:=360) rfl ?_
  refine Grid.next (n:=120) rfl ?_
  refine Grid.next (n:=40) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Rule where
  S0 : ℕ
  M0 : ℕ
  M1 : ℕ
  Gz : ℕ
  P0 : ℕ
  PT : ℕ
  PZ : ℕ
  Reg : ℕ

structure Move where
  Pval : ℕ
  q0 : ℕ
  l0 : ℕ
  o0 : ℕ
  I0 : ℕ
  I1 : ℕ
  I2 : ℕ
  I3 : ℕ
  I4 : ℕ
  I5 : ℕ
  I6 : ℕ
  I7 : ℕ
  I8 : ℕ

def move (n : ℕ) : Move :=
  ⟨n &&& 1048575,(n >>> 20) &&& 1048575,(n >>> 40) &&& 1048575,(n >>> 60) &&& 1048575,(n >>> 80) &&& 1048575,(n >>> 100) &&& 1048575,(n >>> 120) &&& 1048575,(n >>> 140) &&& 1048575,(n >>> 160) &&& 1048575,(n >>> 180) &&& 1048575,(n >>> 200) &&& 1048575,(n >>> 220) &&& 1048575,(n >>> 240) &&& 1048575⟩

def allowed (v : Move) : Bool :=
  decide (v.Pval ≤ v.q0 ∧ 0 < v.q0 ∧ v.q0 ≤ 100000 ∧ v.l0 ≤ 100000 ∧ v.o0 ≤ 100000 ∧
    v.I7 + v.I8 ≤ 156000)

def check (c : Rule) (B : Block 7) (n : ℕ) : Bool :=
  if n=0 then skip0 c.Reg B else
  if n=1 then skip1 c.Reg B else
  if n=2 then skip2 B else
  if n=3 then skip3 c.Gz B else
  if n=4 then skip4 c.Gz B else
  if n=5 then skip5 c.Gz B else
  let v := move n
  allowed v && wing c.Gz v.q0 c.S0 c.P0 c.PT c.PZ c.M0 c.M1 v.l0 v.Pval v.o0 v.I0 v.I1 v.I2 v.I3 v.I4 v.I5 c.Reg v.I6 v.I7 v.I8 B

end
end Wren.Lynx
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Wren.Lynx
open Bits
variable {a z t e w d T k c s m G L L₀ p q x o u : ℝ}

def real (n : ℕ) : ℝ := ↑n*0.00001

lemma nn (n : ℕ) : 0 ≤ real n := by unfold real;positivity

structure Dues (a z e d T G u L₀ L : ℝ) : Prop where
  affordable : 0 ≤ 1-0.24999*a-e
  total : 0 ≤ d*G*T-z*e
  least : 0 ≤ z*e-d*G*(d+(1-a)*z)
  linear : 0 ≤ e*(1.04*d+2+T)-G*(1-a)
  square : 0 ≤ e*(d*G*(1.04*d+2)+z)-d*G*G*(1-a)
  budget : 0 ≤ 1.026-(3+u)*z-1.53*T
  early : 0 ≤ (1-u)*(d*((3.117+T)*(3.117+T)-3.117)-3*z)
  late : ∀ i j : ℝ, 0 ≤ i → 0 ≤ j → i+j ≤ 1.56 →
    0 ≤ (1-d)*G*d*(L-L₀)+i*(u*((1-d)*G)*d*(1.026-5*z-1.53*T))+
      j*(u*((1-d)*G)*d*(1.026-5*z-2.53*d))

def tax (v : Move) (a z e d T G u : ℝ) :=
  real v.I0*(1-0.24999*a-e)+real v.I1*(d*G*T-z*e)+
  real v.I2*(z*e-d*G*(d+(1-a)*z))+real v.I3*(e*(1.04*d+2+T)-G*(1-a))+
  real v.I4*(e*(d*G*(1.04*d+2)+z)-d*G*G*(1-a))+
  real v.I5*(1.026-(3+u)*z-1.53*T)+real v.I6*((1-u)*(d*((3.117+T)*(3.117+T)-3.117)-3*z))+
  real v.I7*(u*((1-d)*G)*d*(1.026-5*z-1.53*T))+
  real v.I8*(u*((1-d)*G)*d*(1.026-5*z-2.53*d))

lemma Dues.good (h : Dues a z e d T G u L₀ L) (v : Move) (ok : allowed v = true) :
    0 ≤ (1-d)*G*d*(L-L₀)+tax v a z e d T G u := by
  obtain ⟨_,_,_,_,_,b⟩ := of_decide_eq_true ok
  have ub : real v.I7+real v.I8 ≤ 1.56 := by
    have z : (v.I7:ℝ)+v.I8 ≤ 156000 := by exact_mod_cast b
    unfold real
    linarith only [z]
  have h₀ := h.late _ _ (nn _) (nn _) ub
  unfold tax
  linarith only [h₀,mul_nonneg (nn v.I0) h.affordable,mul_nonneg (nn v.I1) h.total,
    mul_nonneg (nn v.I2) h.least,mul_nonneg (nn v.I3) h.linear,mul_nonneg (nn v.I4) h.square,
    mul_nonneg (nn v.I5) h.budget,mul_nonneg (nn v.I6) h.early]


def Sheet (a z t e w d T k c s m G u L₀ : ℝ) (v : Move) : Prop :=
  let p := real v.Pval
  let q := real v.q0
  let x := real v.l0
  let o := real v.o0
  0 ≤ (1-d)*G*(denom c q k t * (bank a z e d T c s m G L₀ +
    a*(s*x*(2*c-x)+m*z*w-(1-p)*alt w o))-a*p*share q k t*(1-w)-p*k*e) -
    denom c q k t*(fee e c k T a z t w d s G x+tax v a z e d T G u)

lemma Sheet.works {v : Move} (h : Sheet a z t e w d T k c s m G u L₀ v)
    (r : Dues a z e d T G u L₀ L) (ok : allowed v = true)
    (nk : 0 ≤ k) (nc : 0 ≤ c) (nt : 0 ≤ t) (ut : t ≤ 1) :
    Works a z t e w d T k c s m G L (real v.Pval) (real v.q0) (real v.l0) (real v.o0) := by
  obtain ⟨pq,nq,uq,ux,uo,_⟩ := of_decide_eq_true ok
  have top (i : ℕ) (p : i ≤ 100000) : real i ≤ 1 := by
    have z : (i:ℝ) ≤ 100000 := by exact_mod_cast p
    unfold real
    linarith only [z]
  have n : 0 < real v.q0 := by unfold real; positivity
  refine ⟨nn _,mul_le_mul_of_nonneg_right (by exact_mod_cast pq) (by norm_num : (0:ℝ) ≤ 0.00001),
    n,top _ uq,nn _,top _ ux,nn _,top _ uo,?_⟩
  have nd : 0 ≤ denom c (real v.q0) k t :=
    (add_nonneg) (mul_nonneg nc nt) (mul_nonneg (mul_nonneg n.le nk) (sub_nonneg.mpr ut))
  dsimp only [Sheet] at h
  unfold profit
  have eq : bank a z e d T c s m G L = bank a z e d T c s m G L₀+d*(L-L₀) := by
    unfold bank
    ring
  rw [eq]
  linarith only [h,mul_nonneg nd (r.good v ok)]

def Rule.factor (b : Rule) (z d T : ℝ) := 2+1.04*d+T+real b.Gz*z
def Rule.base (b : Rule) (z T : ℝ) := real b.P0+real b.PT*T+real b.PZ*z
def Rule.charge (b : Rule) (e : ℝ) := real b.M0+real b.M1*e

lemma read (b : Rule) (v : Move) (y : Fin 7 → ℝ) (B : Block 7)
    (h : Inside 100000 B y)
    (ok : wing b.Gz v.q0 b.S0 b.P0 b.PT b.PZ b.M0 b.M1 v.l0 v.Pval v.o0 v.I0 v.I1 v.I2
      v.I3 v.I4 v.I5 b.Reg v.I6 v.I7 v.I8 B = true) :
    Sheet (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 0*y 1) (1+(1-y 0)*y 1)
      (real b.S0) (b.charge (y 3)) (b.factor (y 1) (y 5) (y 6)) (real b.Reg) (b.base (y 1) (y 6)) v :=
  wing_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y B h ok


def Ready (b : Rule) (L : ℝ) (y : Fin 7 → ℝ) : Prop :=
  Dues (y 0) (y 1) (y 3) (y 5) (y 6) (b.factor (y 1) (y 5) (y 6))
    (real b.Reg) (b.base (y 1) (y 6)) L →
  0 ≤ y 0*y 1 → 0 ≤ 1+(1-y 0)*y 1 → 0 ≤ y 2 → y 2 ≤ 1 →
  ∃ p q x o, Works (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6)
    (y 0*y 1) (1+(1-y 0)*y 1) (real b.S0) (b.charge (y 3))
    (b.factor (y 1) (y 5) (y 6)) L p q x o

lemma reject {x : ℝ} (h : 0 ≤ x) (e : 0 ≤ 0-x-0.00000000000001) : False := by
  linarith

theorem sound (b : Rule) (L : ℝ) (y : Fin 7 → ℝ) (B : Block 7) (n : ℕ)
    (h : Inside 100000 B y) (ok : check b B n = true) : Ready b L y := by
  intro r nk nc nt ut
  unfold check at ok
  split at ok
  · exact (reject r.budget (skip0_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.early (skip1_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.affordable (skip2_ok y B h ok)).elim
  split at ok
  · exact (reject r.total (skip3_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.least (skip4_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.linear (skip5_ok _ y B h ok)).elim
  obtain ⟨v₀,v₁⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_,_,_,_,(read b (move n) y B h v₁).works r v₀ nk nc nt ut⟩

theorem use_tree (b : Rule) (B : Block 7) (tree : Tree 7)
    (valid : tree.run (check b) B = true)
    (hs : b.S0 ≤ 94000) (ne : 0 ≤ e)
    (cover : ∀ t w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ w → w ≤ 1 →
      Inside 100000 B ![a,z,t,e,w,d,T])
    (r : Dues a z e d T (b.factor z d T) (real b.Reg) (b.base z T) L)
    (nk : 0 ≤ a*z) (nc : 0 ≤ 1+(1-a)*z) :
    Table a z e d T (real b.S0) (b.charge e) (b.factor z d T) L := by
  have t₀ : (b.S0:ℝ) ≤ 94000 := by exact_mod_cast hs
  refine ⟨nn _,by unfold real; linarith only [t₀],add_nonneg (nn _) (mul_nonneg (nn _) ne),?_⟩
  intro t w nt ut nw uw
  have p : Ready b L ![a,z,t,e,w,d,T] :=
    Tree.good (P:=Ready b L) (sound b L) _ (cover t w nt ut nw uw) valid
  exact p r nk nc nt ut

end Wren.Lynx

end
end Packet617

/- Rational certificates for normalized tail masses at most 1.12. -/

namespace Packet617
namespace Wren.Lynx
open Bits
open scoped Classical
noncomputable section

def lynx0Rule : Rule := ⟨0x156f8,0x2904,0x88b8,0x57e40,0x7724,0x11558,0,0⟩

def lynx0Box : Block 7 := ![(0,0x17ed0),(0,0x4394),(0,0x186a0),(0,0x186a0),(0,0x186a0),(0x10fb,0x16fb),(0,0x1061c)]

def lynx0LBox : Block 7 := Tree.lower lynx0Box 2 0xc350

def lynx0LLBox : Block 7 := Tree.lower lynx0LBox 2 0x61a8

def lynx0LLLBox : Block 7 := Tree.lower lynx0LLBox 2 0x30d4

def lynx0LLLLBox : Block 7 := Tree.lower lynx0LLLBox 2 0x186a

def lynx0LLLLLBox : Block 7 := Tree.lower lynx0LLLLBox 1 0x21ca

def lynx0LLLLLLBox : Block 7 := Tree.lower lynx0LLLLLBox 4 0xc350

def lynx0LLLLLLLBox : Block 7 := Tree.lower lynx0LLLLLLBox 2 0xc35

def lynx0LLLLLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLBox 3 0xc350

def lynx0LLLLLLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLLBox 0 0xbf68
def lynx0LLLLLLLLLTree : Tree 7 :=
  (.leaf 0xc3118c3118c31180000000000071aa11d28186a000ac2)
theorem lynx0LLLLLLLLLRun : lynx0LLLLLLLLLTree.run (check lynx0Rule) lynx0LLLLLLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLLBox 0 0xbf68

def lynx0LLLLLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHBox 2 0x61a

def lynx0LLLLLLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLBox 6 0x830e

def lynx0LLLLLLLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLBox 2 781
def lynx0LLLLLLLLHLLLTree : Tree 7 :=
  (Bits.readTree 5 0x11c93c1a00000000000014ca08e940c350001bb856e7186ee30000001a0a88e940c3500026f04c854fbca1c3be0000005d1423a5030d40009bc0013c00c350802b400830ef32133f2a8000000000000000a9ec0c350001b40004f0030d42d2a78018b9da74400000000000bfac474a061a8000ac038d200000081d000000053b111d28186a000000098a21c6f0150e800000152a4474a061a8000ac000278004394b0c4630c4630c46000000000001d794474a061a8001378002e00186a10093001061de6428ec81009070000000000153d8186a0002c10009e0061a8503f7011f1c1)
theorem lynx0LLLLLLLLHLLLRun : lynx0LLLLLLLLHLLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLBox 2 781

def lynx0LLLLLLLLHLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHBox 0 0x11f1c

def lynx0LLLLLLLLHLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLBox 4 0x61a8
def lynx0LLLLLLLLHLLHLLTree : Tree 7 :=
  (Bits.readTree 3 0x121b02bdd00000000000000000000153d8186a0000000e200fcb000000000000000000000a9ec0c350012788005680087296188c6188c000000000000000000000a9ec0c35005ba18005c0030d4269a4000000650c00000000002a7b030d400000012cb800000000000000000000a9ec0c350012b20004f00087295c4acc3118000005f45d000000000015d8f186a00da15000b70061a84024b0041877)
theorem lynx0LLLLLLLLHLLHLLRun : lynx0LLLLLLLLHLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLBox 4 0x61a8

def lynx0LLLLLLLLHLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHBox 6 0x4187

def lynx0LLLLLLLLHLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLBox 3 0x61a8
def lynx0LLLLLLLLHLLHLHLLTree : Tree 7 :=
  (.leaf 0x4eb8ac3118000005b0b700000000001368c186a010d9e)
theorem lynx0LLLLLLLLHLLHLHLLRun : lynx0LLLLLLLLHLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLBox 3 0x61a8

def lynx0LLLLLLLLHLLHLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHBox 1 0x10e5

def lynx0LLLLLLLLHLLHLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLBox 5 0x13fb

def lynx0LLLLLLLLHLLHLHLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLBox 0 0xef42

def lynx0LLLLLLLLHLLHLHLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLLBox 4 0x927c
def lynx0LLLLLLLLHLLHLHLHLLLLTree : Tree 7 :=
  (Bits.readTree 2 0x90dc000000000000000000004da3061a800a16023060000008cae00000000001368c186a002b630c3118c311800000c311800000000001368c186a00cd63000b800927c401820020c37)
theorem lynx0LLLLLLLLHLLHLHLHLLLLRun : lynx0LLLLLLLLHLLHLHLHLLLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLLBox 4 0x927c

def lynx0LLLLLLLLHLLHLHLHLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLLHBox 6 0x20c3

def lynx0LLLLLLLLHLLHLHLHLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLLHLBox 3 0x927c
def lynx0LLLLLLLLHLLHLHLHLLLHLLTree : Tree 7 :=
  (.leaf 0xc3118c311800000c311800000000001324c186a00e5be)
theorem lynx0LLLLLLLLHLLHLHLHLLLHLLRun : lynx0LLLLLLLLHLLHLHLHLLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHLHLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLLHLBox 3 0x927c

def lynx0LLLLLLLLHLLHLHLHLLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLLHLHBox 1 0x872

def lynx0LLLLLLLLHLLHLHLHLLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLLHLHLBox 5 0x127b
def lynx0LLLLLLLLHLLHLHLHLLLHLHLLTree : Tree 7 :=
  (Bits.readTree 5 0x7b2c0000006cdc00000194bc474a061a8007ce830812f0c4630c460000001eb04474a061a8006c3c002780010e4a277b662cc3118000000776b11d28186a0016d4086e30c4630c460000001e650474a061a8006fb0002780010e4805a002ab9900990004185e0fc00000062db00000000001368c186a001e190009e00aae658afc245f40be6c000001d7d4474a061a8004f50229a4502d04e11000000751211d28186a0012980009e0004392a0000e0155cc9841e58623186230000000f82023a5030d4003b6e0013c000872540001c02ab990040c004185e5d50000002c5800000000001368c186a001eb40009e00aae65039400d7551)
theorem lynx0LLLLLLLLHLLHLHLHLLLHLHLLRun : lynx0LLLLLLLLHLLHLHLHLLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHLHLLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLLHLHLBox 5 0x127b
def lynx0LLLLLLLLHLLHLHLHLLLHLHLHTree : Tree 7 :=
  (Bits.readTree 5 0x3c8600000017cc000000cd7023a5030d4003dde187d330c4630c460000001f01c474a061a8006d28002740010e4a150c3118c3118000000787111d28186a001688085770c46223374000001df34474a061a8005400002780010e4805a002ab990098c004185e08b00000051cf00000000001368c186a001dc10009e00aae6584c0f39b40fb18000001d9ec474a061a800488c20c04b4030444c000000766311d28186a0011f60009e0004392a0000e0155cc9840b78623186230000000faac23a5030d4003bd80013c000872540001c02ab990040c004185e5690966201e7f00000000001368c186a001cfb0009e00aae65039400d7551)
theorem lynx0LLLLLLLLHLLHLHLHLLLHLHLHRun : lynx0LLLLLLLLHLLHLHLHLLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHLLLHLHLTree : Tree 7 :=
  .fork 5 0x127b lynx0LLLLLLLLHLLHLHLHLLLHLHLLTree lynx0LLLLLLLLHLLHLHLHLLLHLHLHTree
theorem lynx0LLLLLLLLHLLHLHLHLLLHLHLRun : lynx0LLLLLLLLHLLHLHLHLLLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLHLHLLRun,lynx0LLLLLLLLHLLHLHLHLLLHLHLHRun⟩

def lynx0LLLLLLLLHLLHLHLHLLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLLHLHBox 1 0x872
def lynx0LLLLLLLLHLLHLHLHLLLHLHHTree : Tree 7 :=
  (.leaf 0x2fd5000000572d000000660711d28186a000000)
theorem lynx0LLLLLLLLHLLHLHLHLLLHLHHRun : lynx0LLLLLLLLHLLHLHLHLLLHLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHLLLHLHTree : Tree 7 :=
  .fork 1 0x872 lynx0LLLLLLLLHLLHLHLHLLLHLHLTree lynx0LLLLLLLLHLLHLHLHLLLHLHHTree
theorem lynx0LLLLLLLLHLLHLHLHLLLHLHRun : lynx0LLLLLLLLHLLHLHLHLLLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLHLHLRun,lynx0LLLLLLLLHLLHLHLHLLLHLHHRun⟩
def lynx0LLLLLLLLHLLHLHLHLLLHLTree : Tree 7 :=
  .fork 3 0x927c lynx0LLLLLLLLHLLHLHLHLLLHLLTree lynx0LLLLLLLLHLLHLHLHLLLHLHTree
theorem lynx0LLLLLLLLHLLHLHLHLLLHLRun : lynx0LLLLLLLLHLLHLHLHLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLHLLRun,lynx0LLLLLLLLHLLHLHLHLLLHLHRun⟩

def lynx0LLLLLLLLHLLHLHLHLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLLHBox 6 0x20c3
def lynx0LLLLLLLLHLLHLHLHLLLHHTree : Tree 7 :=
  (Bits.readTree 8 0xbbcc00000000000000018c68474a061a80000003d280214e00000000000c3d623a5030d4003c0a11fe0793000000000000322488e940c35000e118004f006baa8fb98000000000000000187a8474a061a80079b037c046820000000000000000c59223a5030d4003d22115b854cc800000000003adb08e940c350009a6845bc7ba8e00000000000e87823a5030d40025300013c000872540001c02ab990066c00c495e4520000000000000000000011f33186a001d980009e00aae65033e00d7551040700127b6059a0008722c3118c311800000559c3000000000012a28186a00cae2000b800927c4)
theorem lynx0LLLLLLLLHLLHLHLHLLLHHRun : lynx0LLLLLLLLHLLHLHLHLLLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHLLLHTree : Tree 7 :=
  .fork 6 0x20c3 lynx0LLLLLLLLHLLHLHLHLLLHLTree lynx0LLLLLLLLHLLHLHLHLLLHHTree
theorem lynx0LLLLLLLLHLLHLHLHLLLHRun : lynx0LLLLLLLLHLLHLHLHLLLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLHLRun,lynx0LLLLLLLLHLLHLHLHLLLHHRun⟩
def lynx0LLLLLLLLHLLHLHLHLLLTree : Tree 7 :=
  .fork 4 0x927c lynx0LLLLLLLLHLLHLHLHLLLLTree lynx0LLLLLLLLHLLHLHLHLLLHTree
theorem lynx0LLLLLLLLHLLHLHLHLLLRun : lynx0LLLLLLLLHLLHLHLHLLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLLRun,lynx0LLLLLLLLHLLHLHLHLLLHRun⟩

def lynx0LLLLLLLLHLLHLHLHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLBox 0 0xef42
def lynx0LLLLLLLLHLLHLHLHLLHTree : Tree 7 :=
  (Bits.readTree 4 0xed8800000000000000032fb08e940c350000000737416b50000000000018a78474a061a8006ed0002740021c8bfa80000000000000000c7be23a5030d40034d21f880598f00000000000639c11d28186a001d700009d0008722016600927c4ed88000002d5100000032fb08e940c35000000074f80389013340000001997c474a061a8007660002740021c8bf880000013436000000c79223a5030d40036c41f7102aa605133000000636d11d28186a001f880009d0008722016600927c402f80020c37ee00000000000000000000009b460c350012d3878f8000002066000000000004da3061a8009a942306000001029a00000000001368c186a0027850009e00927c401670020c37023000927c5)
theorem lynx0LLLLLLLLHLLHLHLHLLHRun : lynx0LLLLLLLLHLLHLHLHLLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHLLTree : Tree 7 :=
  .fork 0 0xef42 lynx0LLLLLLLLHLLHLHLHLLLTree lynx0LLLLLLLLHLLHLHLHLLHTree
theorem lynx0LLLLLLLLHLLHLHLHLLRun : lynx0LLLLLLLLHLLHLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLRun,lynx0LLLLLLLLHLLHLHLHLLHRun⟩

def lynx0LLLLLLLLHLLHLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLBox 5 0x13fb
def lynx0LLLLLLLLHLLHLHLHLHTree : Tree 7 :=
  (Bits.readTree 5 0x1c8a07eda0000000000066c411d28186a0000000c971974d00000000000332308e940c35000aea8004e80043917e9c43d1400000000001901c474a061a800622c3e7a5099600000000000c80e23a5030d40031160013a0010e4402cc0124f89c750bf8405a3000000066c411d28186a0000000c5e1e40a836df000000332308e940c35000aea8004e80043917de06d5f425034000001901c474a061a800622c3dfe6c4a60dccc000000c80e23a5030d40031160013a0010e4402cc0124f8805f0004186fc96000000000000000000001368c186a00260c0009d00927c5ad041f88c0000000000190dc474a061a80000003cd0a828a00000000000cc7823a5030d40024ee0013a0010e458623186230000000000000000000002481a30d40175f6001700124f8967281d2681ffc000000342408e940c350000000790d713d41c9d800000198f0474a061a80049dc002740021c8b0c4630c4600000219a1c00000000004b5f461a8036910002e00249f10092c00830de413000000000000000000001368c186a00282c0009e00927c5058c00ef421)
theorem lynx0LLLLLLLLHLLHLHLHLHRun : lynx0LLLLLLLLHLLHLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHLTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLLLLHLLHLHLHLLTree lynx0LLLLLLLLHLLHLHLHLHTree
theorem lynx0LLLLLLLLHLLHLHLHLRun : lynx0LLLLLLLLHLLHLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLRun,lynx0LLLLLLLLHLLHLHLHLHRun⟩

def lynx0LLLLLLLLHLLHLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHBox 1 0x10e5
def lynx0LLLLLLLLHLLHLHLHHTree : Tree 7 :=
  (.leaf 0x38610000006b1000000053b111d28186a000000)
theorem lynx0LLLLLLLLHLLHLHLHHRun : lynx0LLLLLLLLHLLHLHLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHTree : Tree 7 :=
  .fork 1 0x10e5 lynx0LLLLLLLLHLLHLHLHLTree lynx0LLLLLLLLHLLHLHLHHTree
theorem lynx0LLLLLLLLHLLHLHLHRun : lynx0LLLLLLLLHLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLRun,lynx0LLLLLLLLHLLHLHLHHRun⟩
def lynx0LLLLLLLLHLLHLHLTree : Tree 7 :=
  .fork 3 0x61a8 lynx0LLLLLLLLHLLHLHLLTree lynx0LLLLLLLLHLLHLHLHTree
theorem lynx0LLLLLLLLHLLHLHLRun : lynx0LLLLLLLLHLLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLLRun,lynx0LLLLLLLLHLLHLHLHRun⟩

def lynx0LLLLLLLLHLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHBox 6 0x4187

def lynx0LLLLLLLLHLLHLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHHBox 3 0x61a8
def lynx0LLLLLLLLHLLHLHHLTree : Tree 7 :=
  (.leaf 0xc3118c3118000000000000000000001368c186a00e52b)
theorem lynx0LLLLLLLLHLLHLHHLRun : lynx0LLLLLLLLHLLHLHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHHBox 3 0x61a8

def lynx0LLLLLLLLHLLHLHHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHHHBox 1 0x10e5

def lynx0LLLLLLLLHLLHLHHHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHHHLBox 5 0x13fb
def lynx0LLLLLLLLHLLHLHHHLLTree : Tree 7 :=
  (Bits.readTree 6 0x3e4dc000000000000000000001721c474a061a80000003accc00000000000000000000170a0474a061a80065b4002d00021c8b0f300a1b00000000000000002dce88e940c35000c45848c4c00000682bc000000000016e74474a061a800622c002d40021c8806500249f13ba40000000000000000c3c023a5030d40000001f878000000000000000000000c09623a5030d4003358001680010e4500301441000000000002fd908e940c35000c4407eac2be84000000000017d64474a061a8006f68002740021c88059c0249f100c40018929f9be0000000000000000000026d1830d40047560013a0124f8b7b100000000000000000000005c8711d28186a0000000c002000000f6ce000000000002ef308e940c3500093b8005a80043916188c6188c0000000000000000000008e940c350056408005c00493e2727c0a64400000000000000017858474a061a80000002c7a4000004be4e00000000000c3d423a5030d40024ee1901d00000000000000000000060b611d28186a001768000b500127b601960008722c3118c311800000000000000000000124a3186a00b260000b800927c4035700624a7dd9f00f8b000000000000000000001368c186a00239e000b400927c506dd00ef421)
theorem lynx0LLLLLLLLHLLHLHHHLLRun : lynx0LLLLLLLLHLLHLHHHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHHHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHHHLBox 5 0x13fb
def lynx0LLLLLLLLHLLHLHHHLHTree : Tree 7 :=
  (Bits.readTree 5 0x196a2000000269200000000000bda623a5030d400000019dbe0000051f3200000000000bed823a5030d4002904001680010e45dac0000005e16c00000000000c42a23a5030d4001fa21d934000006380600000000000bd4a23a5030d4002baa001680010e4403280124f89c6f0ca450000000000062a611d28186a0000000d19c00000223c50000000000062b211d28186a0015d5000b40008722ef00b60600000000000315988e940c35000b4387a27000001a31100000000000315908e940c35000aea8005a000439100be80493e201930031253ee78000000000000000000004da3061a8008ad4002740249f1663ce000000000000000000000bda623a5030d400000011b4c00000365d6000000000005de611d28186a001277000b50008722c3118c31180000000000000000000011d28186a00b07f000b800927c486500407e108a800000000000c0dc23a5030d40000001295e0000034fd90000000000061ea11d28186a001277000b50008722c3118c31180000000000000000000011d28186a00b4f8000b800927c4027800624a7fc420069d000000000000000000001368c186a0022e0000b400927c505fe00ef421)
theorem lynx0LLLLLLLLHLLHLHHHLHRun : lynx0LLLLLLLLHLLHLHHHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHHHLTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLLLLHLLHLHHHLLTree lynx0LLLLLLLLHLLHLHHHLHTree
theorem lynx0LLLLLLLLHLLHLHHHLRun : lynx0LLLLLLLLHLLHLHHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHHHLLRun,lynx0LLLLLLLLHLLHLHHHLHRun⟩

def lynx0LLLLLLLLHLLHLHHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHHHBox 1 0x10e5
def lynx0LLLLLLLLHLLHLHHHHTree : Tree 7 :=
  (.leaf 0x33bd00000000000000004d6111d28186a000000)
theorem lynx0LLLLLLLLHLLHLHHHHRun : lynx0LLLLLLLLHLLHLHHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHHHTree : Tree 7 :=
  .fork 1 0x10e5 lynx0LLLLLLLLHLLHLHHHLTree lynx0LLLLLLLLHLLHLHHHHTree
theorem lynx0LLLLLLLLHLLHLHHHRun : lynx0LLLLLLLLHLLHLHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHHHLRun,lynx0LLLLLLLLHLLHLHHHHRun⟩
def lynx0LLLLLLLLHLLHLHHTree : Tree 7 :=
  .fork 3 0x61a8 lynx0LLLLLLLLHLLHLHHLTree lynx0LLLLLLLLHLLHLHHHTree
theorem lynx0LLLLLLLLHLLHLHHRun : lynx0LLLLLLLLHLLHLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHHLRun,lynx0LLLLLLLLHLLHLHHHRun⟩
def lynx0LLLLLLLLHLLHLHTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLLLLHLLHLHLTree lynx0LLLLLLLLHLLHLHHTree
theorem lynx0LLLLLLLLHLLHLHRun : lynx0LLLLLLLLHLLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLRun,lynx0LLLLLLLLHLLHLHHRun⟩
def lynx0LLLLLLLLHLLHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLLLLLLHLLHLLTree lynx0LLLLLLLLHLLHLHTree
theorem lynx0LLLLLLLLHLLHLRun : lynx0LLLLLLLLHLLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLLRun,lynx0LLLLLLLLHLLHLHRun⟩

def lynx0LLLLLLLLHLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHBox 0 0x11f1c

def lynx0LLLLLLLLHLLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHHBox 4 0x61a8
def lynx0LLLLLLLLHLLHHLTree : Tree 7 :=
  (.leaf 0xe0b00000000000000000000153d813cc70303c)
theorem lynx0LLLLLLLLHLLHHLRun : lynx0LLLLLLLLHLLHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHHBox 4 0x61a8

def lynx0LLLLLLLLHLLHHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHHHBox 6 0x4187

def lynx0LLLLLLLLHLLHHHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHHHLBox 3 0x61a8
def lynx0LLLLLLLLHLLHHHLLTree : Tree 7 :=
  (Bits.readTree 7 0xccf8000002a6d0000001d3108e940c350017db05fbe90ab300000003e0f11d28186a002a800df3b501d80000000000285908e940c35000ebb0400007000872280000e0061a89b7b76f0e0bb8600000050b211d28186a001d760d11e188c06d50000000323408e940c35000ebb0004e80043915000070030d4401990020c37edc01dfb80cb0800000000009b460ae7b811978004e80493e281c880a77b0e3a00e2e41ad74000000e1d4474a061a800c2283e800000000000000000c3ce23a5030d4003d921f40000000000000000061e711d28186a001ec90009d0008722a0000e0061a8902d0537a059b20000002ff808e940c3500101b040b414de8166c8000000bfe023a5030d400406c0013c0010e4540001c00c3510066c00830de0630000002e3700000000001368c14ed50230f0009e00927c5042a014ef6104f30013fb6096b0010e52)
theorem lynx0LLLLLLLLHLLHHHLLRun : lynx0LLLLLLLLHLLHHHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHHHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHHHLBox 3 0x61a8
def lynx0LLLLLLLLHLLHHHLHTree : Tree 7 :=
  (Bits.readTree 7 0x5ce00000019cb80000014e90474a061a8000000344d000000276e88e940c3500100104a5111d28186a00231609d26afb3000000000004df711d28186a001d760c31180000000000063dd11d28186a001a74000900008722015800927c4ab2a000000495911d28186a00253909ae7772e0b9600000004df711d28186a001d760c31180d66d00000063bd11d28186a001bed000900008722015800927c401fc0020c37cad8000001875000000000009b460c350010728004e80493e2826200a77b0c50280000025ee88e940c35001044846df000000437b11d28186a00240f0dd50000000000000000310588e940c35000e9d06ea80000000000000001882c474a061a80074e8002740021c8805980249f13bbb00000032fb08e940c35000000042f683cf8800000320208e940c35000c5780046000439174340000026a000000018e84474a061a80074e83a1a0000013500000000c74223a5030d4003a740013a0010e4402cc0124f880582004186fa730000004a5500000000001368c186a0021570009d00927c505bf014ef6106630013fb60bf60010e52)
theorem lynx0LLLLLLLLHLLHHHLHRun : lynx0LLLLLLLLHLLHHHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHHHLTree : Tree 7 :=
  .fork 3 0x61a8 lynx0LLLLLLLLHLLHHHLLTree lynx0LLLLLLLLHLLHHHLHTree
theorem lynx0LLLLLLLLHLLHHHLRun : lynx0LLLLLLLLHLLHHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHHHLLRun,lynx0LLLLLLLLHLLHHHLHRun⟩

def lynx0LLLLLLLLHLLHHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHHHBox 6 0x4187

def lynx0LLLLLLLLHLLHHHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHHHHBox 3 0x61a8
def lynx0LLLLLLLLHLLHHHHLTree : Tree 7 :=
  (Bits.readTree 1 0x2ee82f79800000000000847a23a5030d40049c017b10550a000000000003ec511d28186a002a3f0009d0010e52)
theorem lynx0LLLLLLLLHLLHHHHLRun : lynx0LLLLLLLLHLLHHHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHHHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHHHHBox 3 0x61a8
def lynx0LLLLLLLLHLLHHHHHTree : Tree 7 :=
  (Bits.readTree 7 0x2e700000000000000000a3ce23a5030d400000013e04474a061a800739c205908e940c350010c70428e0000065e6b00000000000468f11d28186a001d760c3118000000000005b8811d28186a00194b000900008722016f00927c48ca223a5030d400449a1108d5ca200000000000944423a5030d4003aec18623000000000000bf1223a5030d40033d8001200010e4402b00124f8803a600c494f8da026340000000000000001368c186a001e370009d00927c504b2014ef61998e23a5030d4003a2a103dc474a061a80086bc337dc00000000000000000000165b4474a061a80074e8337dc00000000000000000000165b4474a061a80074e8002d00021c8806500249f1222088e940c35001134064680a9ec000000000017650474a061a80074e83234054f600000000000bb2823a5030d4003a740013a0010e4402cc0124f8803c200c494faa3000000000000000000001368c186a001ec50009d00927c504e5014ef6105600013fb60ab90010e52)
theorem lynx0LLLLLLLLHLLHHHHHRun : lynx0LLLLLLLLHLLHHHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHHHHTree : Tree 7 :=
  .fork 3 0x61a8 lynx0LLLLLLLLHLLHHHHLTree lynx0LLLLLLLLHLLHHHHHTree
theorem lynx0LLLLLLLLHLLHHHHRun : lynx0LLLLLLLLHLLHHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHHHHLRun,lynx0LLLLLLLLHLLHHHHHRun⟩
def lynx0LLLLLLLLHLLHHHTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLLLLHLLHHHLTree lynx0LLLLLLLLHLLHHHHTree
theorem lynx0LLLLLLLLHLLHHHRun : lynx0LLLLLLLLHLLHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHHHLRun,lynx0LLLLLLLLHLLHHHHRun⟩
def lynx0LLLLLLLLHLLHHTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLLLLLLHLLHHLTree lynx0LLLLLLLLHLLHHHTree
theorem lynx0LLLLLLLLHLLHHRun : lynx0LLLLLLLLHLLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHHLRun,lynx0LLLLLLLLHLLHHHRun⟩
def lynx0LLLLLLLLHLLHTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLLLLLLHLLHLTree lynx0LLLLLLLLHLLHHTree
theorem lynx0LLLLLLLLHLLHRun : lynx0LLLLLLLLHLLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLRun,lynx0LLLLLLLLHLLHHRun⟩
def lynx0LLLLLLLLHLLTree : Tree 7 :=
  .fork 2 781 lynx0LLLLLLLLHLLLTree lynx0LLLLLLLLHLLHTree
theorem lynx0LLLLLLLLHLLRun : lynx0LLLLLLLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLLRun,lynx0LLLLLLLLHLLHRun⟩

def lynx0LLLLLLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLBox 6 0x830e
def lynx0LLLLLLLLHLHTree : Tree 7 :=
  (Bits.readTree 5 0xdce0000023e7580000000000000004334061a80024b43411002bd1d9af4000000000000000426bc61a8002444002d00186a121400000046f8a00000000000114a08e940c350004de06bc7006be39bf08000000000013eb08e940c350004de0005a0030d4200c980624abcce198e040000000000000004da3061a8002f80002740186a168aee00000e54d600000000000000020d0030d4000aa6169700294e00000000000000008fb023a5030d40000001d8480174ed6d380000000000092f023a5030d4000ac2001680021ca586231862318623000000000000bf2023a5030d40013780017000c350804f001892af97c70000060e0d00000000000000014af0186a00055c000b50061a85043a011f1c1)
theorem lynx0LLLLLLLLHLHRun : lynx0LLLLLLLLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLLLLHLLTree lynx0LLLLLLLLHLHTree
theorem lynx0LLLLLLLLHLRun : lynx0LLLLLLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLRun,lynx0LLLLLLLLHLHRun⟩

def lynx0LLLLLLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHBox 2 0x61a

def lynx0LLLLLLLLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHHBox 6 0x830e

def lynx0LLLLLLLLHHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHHLBox 0 0x11f1c

def lynx0LLLLLLLLHHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHHLLBox 4 0x61a8
def lynx0LLLLLLLLHHLLLTree : Tree 7 :=
  (.leaf 0x25bb00000000000000000000153d8186a003de0)
theorem lynx0LLLLLLLLHHLLLRun : lynx0LLLLLLLLHHLLLTree.run (check lynx0Rule) lynx0LLLLLLLLHHLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHHLLBox 4 0x61a8

def lynx0LLLLLLLLHHLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHHLLHBox 6 0x4187
def lynx0LLLLLLLLHHLLHLTree : Tree 7 :=
  (Bits.readTree 8 0x2dc8000000a00c000000996c23a5030d4006940134800000000000000004b5711d28186a003d580d6b00000000000000003ac008e940c350015e0068d001c2400000000001e888474a061a800d76c002740021c8b0c4630c46000001709c8000000fa6c474a061a8041c30002e00249f13652000000827c000000f4e223a5030d40059101a1400000002060000007ff911d28186a0038250009d0008722c3118c311800000c311800000042bd11d28186a01263d000b800927c4024a0020c378fcc000000000000000000004da3061a800d7a8002780249f14162803bd08687a000001942c00000090d223a5030d4007d0012060000000000000000286708e940c35001cc9872c80000016ed4000001e018474a061a800b34035f40000010ce8000000fbaa23a5030d40072540013a0010e4500a938623000001862300000006c8223a5030d4025d02001700124f880494004186f2dd0000001857800000000009b460c35001b380004f00493e281ef0077a1082538009fdb0593000872958ad6c3118000006173100000000001368c186a01392d000b70061a84)
theorem lynx0LLLLLLLLHHLLHLRun : lynx0LLLLLLLLHHLLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHHLLHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHHLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHHLLHBox 6 0x4187
def lynx0LLLLLLLLHHLLHHTree : Tree 7 :=
  (Bits.readTree 8 0x2a5800000000000000008bdc23a5030d4006356134a000000000000000044bf11d28186a0038680961a800000000000000000000280908e940c350017ca85b1000fad0000000000000000705d11d28186a0029b70c0fa0001c0000000000000000797f11d28186a003480000b40008722c3118c31180000000000000000451011d28186a00e72f000b800927c4027700624a784a4002960000000000000000000009b460c350017748005a80493e2821c8077a10d208000000000000000106f8474a061a800e66c263580553000000000000000012604474a061a800d338002d003bd08405f4004fed81aac004394a532dc3118000000000000000000001368c186a01225e000b60061a84)
theorem lynx0LLLLLLLLHHLLHHRun : lynx0LLLLLLLLHHLLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHHLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHHLLHTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLLLLHHLLHLTree lynx0LLLLLLLLHHLLHHTree
theorem lynx0LLLLLLLLHHLLHRun : lynx0LLLLLLLLHHLLHTree.run (check lynx0Rule) lynx0LLLLLLLLHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHHLLHLRun,lynx0LLLLLLLLHHLLHHRun⟩
def lynx0LLLLLLLLHHLLTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLLLLLLHHLLLTree lynx0LLLLLLLLHHLLHTree
theorem lynx0LLLLLLLLHHLLRun : lynx0LLLLLLLLHHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHHLLLRun,lynx0LLLLLLLLHHLLHRun⟩

def lynx0LLLLLLLLHHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHHLBox 0 0x11f1c
def lynx0LLLLLLLLHHLHTree : Tree 7 :=
  (Bits.readTree 4 0x2af4000000000000000110e8474a061a800ed302af4000000000000000110e8474a061a800ed3000270004394bf58000000000000000000008e940c25982a578004d8030d42407800000146f4000001235c474a061a800eb40203c000000a37a00000091ae23a5030d40075a00013a0021ca556600000054570000003d4d11d28186a00454e0ab30000002a2b800000201108e940c350022a70004e800872900b30030d42017c0020c3bfc200000000000000000000153d812e2603b410009b0061a85)
theorem lynx0LLLLLLLLHHLHRun : lynx0LLLLLLLLHHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHHLTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLLLLLLHHLLTree lynx0LLLLLLLLHHLHTree
theorem lynx0LLLLLLLLHHLRun : lynx0LLLLLLLLHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHHLLRun,lynx0LLLLLLLLHHLHRun⟩

def lynx0LLLLLLLLHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHHBox 6 0x830e

def lynx0LLLLLLLLHHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHHHBox 0 0x11f1c
def lynx0LLLLLLLLHHHLTree : Tree 7 :=
  (Bits.readTree 6 0x2ef580000000000000000000003d5c4074061a80072fc3cf080000000000000000000000000816a8c3500180984c2cc0000000000000000000001f544074061a800aa04002d403bd08680e600000000000000000000000002049430d4004c420016a0027f6c04ea0021ca586231862300000000000000000000026d1830d401e6000017000c3509a2bc02a6000000000000000001d544074061a800a17c202280000000000000000000000c584074061a800d0e823b3c000000000000000000000256a203a030d4005adc0016a01de84334f60000000000000000000001f902121830d4006c0416f3900000000000000000000049f811d28186a002d53000b500ef42101950013fb603560010e52c3118c3118000000000000000000001368c186a00fdf4000b80061a84051900c4957c11200ec7000000000000000000001368c186a003042000b40061a85)
theorem lynx0LLLLLLLLHHHLRun : lynx0LLLLLLLLHHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHHHBox 0 0x11f1c
def lynx0LLLLLLLLHHHHTree : Tree 7 :=
  (Bits.readTree 4 0xd32e0000000000000000000000000203a03000a056221a65c000000000000000000000000040740600140ac44002cc004394beb0000000201f800000000000000084b308e940197e87ff90000001c53000000000000000104921770003a3b000b30010e5201920061a849ac60000000000000000000000534203a030d4006b0e1358c0000000000000000000000a684074061a800d61c002cc004394a280000000000000000000008e940bec0828bd0004d8030d42012c80624abf73000000000000000000001368c137440329c0009b0061a85)
theorem lynx0LLLLLLLLHHHHRun : lynx0LLLLLLLLHHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHHHTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLLLLLLHHHLTree lynx0LLLLLLLLHHHHTree
theorem lynx0LLLLLLLLHHHRun : lynx0LLLLLLLLHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHHHLRun,lynx0LLLLLLLLHHHHRun⟩
def lynx0LLLLLLLLHHTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLLLLHHLTree lynx0LLLLLLLLHHHTree
theorem lynx0LLLLLLLLHHRun : lynx0LLLLLLLLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHHLRun,lynx0LLLLLLLLHHHRun⟩
def lynx0LLLLLLLLHTree : Tree 7 :=
  .fork 2 0x61a lynx0LLLLLLLLHLTree lynx0LLLLLLLLHHTree
theorem lynx0LLLLLLLLHRun : lynx0LLLLLLLLHTree.run (check lynx0Rule) lynx0LLLLLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLRun,lynx0LLLLLLLLHHRun⟩
def lynx0LLLLLLLLTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LLLLLLLLLTree lynx0LLLLLLLLHTree
theorem lynx0LLLLLLLLRun : lynx0LLLLLLLLTree.run (check lynx0Rule) lynx0LLLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLLRun,lynx0LLLLLLLLHRun⟩

def lynx0LLLLLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLBox 3 0xc350

def lynx0LLLLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHBox 1 0x10e5

def lynx0LLLLLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLBox 0 0xbf68

def lynx0LLLLLLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLBox 1 0x872

def lynx0LLLLLLLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLBox 3 0x124f8

def lynx0LLLLLLLHLLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLBox 0 0x5fb4
def lynx0LLLLLLLHLLLLLTree : Tree 7 :=
  (.leaf 0xc3118c3118c311800000000000761711d28186a000498)
theorem lynx0LLLLLLLHLLLLLRun : lynx0LLLLLLLHLLLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLBox 0 0x5fb4

def lynx0LLLLLLLHLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHBox 4 0x61a8
def lynx0LLLLLLLHLLLLHLTree : Tree 7 :=
  (.leaf 0x1466c0079a63f9d0000000000000001368c186a000522)
theorem lynx0LLLLLLLHLLLLHLRun : lynx0LLLLLLLHLLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHBox 4 0x61a8

def lynx0LLLLLLLHLLLLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHBox 2 0x61a

def lynx0LLLLLLLHLLLLHHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLBox 6 0x830e

def lynx0LLLLLLLHLLLLHHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLBox 2 781
def lynx0LLLLLLLHLLLLHHLLLTree : Tree 7 :=
  (.leaf 0x57d101d9d739bd0000000000064f111d28186a000126)
theorem lynx0LLLLLLLHLLLLHHLLLRun : lynx0LLLLLLLHLLLLHHLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLBox 2 781

def lynx0LLLLLLLHLLLLHHLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHBox 6 0x4187

def lynx0LLLLLLLHLLLLHHLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLBox 0 0x8f8e

def lynx0LLLLLLLHLLLLHHLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLBox 5 0x13fb

def lynx0LLLLLLLHLLLLHHLLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLLBox 4 0x927c
def lynx0LLLLLLLHLLLLHHLLHLLLLTree : Tree 7 :=
  (.leaf 0x5cee01dff378d70000000000000001368c186a0016d1)
theorem lynx0LLLLLLLHLLLLHHLLHLLLLRun : lynx0LLLLLLLHLLLLHHLLHLLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLLBox 4 0x927c

def lynx0LLLLLLLHLLLLHHLLHLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLLHBox 6 0x20c3

def lynx0LLLLLLLHLLLLHHLLHLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLLHLBox 3 0xf424
def lynx0LLLLLLLHLLLLHHLLHLLLHLLTree : Tree 7 :=
  (.leaf 0xc3118c3118000009f24a000000ef4b11d28186a00e180)
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLLRun : lynx0LLLLLLLHLLLLHHLLHLLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLLHLBox 3 0xf424

def lynx0LLLLLLLHLLLLHHLLHLLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLLHLHBox 5 0x127b

def lynx0LLLLLLLHLLLLHHLLHLLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLLHLHLBox 0 0x77a1
def lynx0LLLLLLLHLLLLHHLLHLLLHLHLLTree : Tree 7 :=
  (Bits.readTree 4 0x28520000000000000000756511d28186a000b700aa781186b201f800000000003a1d88e940c350005b20005880021c96188c6188c0000053575000000bc9708e940c350082818005c0086472612cde188c6188c00000046f188e940c3500143f0004f00021c96188c6188c000006188c000000c35008e940c350088f00005c008647200da000830bc76101dc90bf3300000000000000011d28186a0024360c3118c311800000a5ef300000000001368c186a00ff94000b8010c8e4c259bc3118c311800000000001368c186a00294e0009e0004392c3118c311800000c311800000000001368c186a010c61000b8010c8e401b40010617037700aae65)
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLHLLRun : lynx0LLLLLLLHLLLLHHLLHLLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHLLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLLHLHLBox 0 0x77a1
def lynx0LLLLLLLHLLLLHHLLHLLLHLHLHTree : Tree 7 :=
  (Bits.readTree 4 0x83b40000000000000001d8d8474a061a8003128306003b8c5c01600000000000f5f023a5030d4002e680016200087253d080000000000000003ab988e940c3500067d049e2bd1aa00a14000000e9f423a5030d40019da0013c000872402d002191c9864dddb4330c46000000252ec474a061a800d66c002740010e4b0966f0c4630c4600000021a78474a061a8008e78002780010e4803400432390072c004185e3fc0000000000000000000012477186a0024500009e00aae65)
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLHLHRun : lynx0LLLLLLLHLLLLHHLLHLLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLLLHLHLTree : Tree 7 :=
  .fork 0 0x77a1 lynx0LLLLLLLHLLLLHHLLHLLLHLHLLTree lynx0LLLLLLLHLLLLHHLLHLLLHLHLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLHLRun : lynx0LLLLLLLHLLLLHHLLHLLLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLHLHLLRun,lynx0LLLLLLLHLLLLHHLLHLLLHLHLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLLHLHBox 5 0x127b
def lynx0LLLLLLLHLLLLHHLLHLLLHLHHTree : Tree 7 :=
  (.leaf 0x23fc6975c000000000006a6411d28186a0009cb)
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLHHRun : lynx0LLLLLLLHLLLLHHLLHLLLHLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLLLHLHTree : Tree 7 :=
  .fork 5 0x127b lynx0LLLLLLLHLLLLHHLLHLLLHLHLTree lynx0LLLLLLLHLLLLHHLLHLLLHLHHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLHRun : lynx0LLLLLLLHLLLLHHLLHLLLHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLHLHLRun,lynx0LLLLLLLHLLLLHHLLHLLLHLHHRun⟩
def lynx0LLLLLLLHLLLLHHLLHLLLHLTree : Tree 7 :=
  .fork 3 0xf424 lynx0LLLLLLLHLLLLHHLLHLLLHLLTree lynx0LLLLLLLHLLLLHHLLHLLLHLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLRun : lynx0LLLLLLLHLLLLHHLLHLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLHLLRun,lynx0LLLLLLLHLLLLHHLLHLLLHLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLLHBox 6 0x20c3
def lynx0LLLLLLLHLLLLHHLLHLLLHHTree : Tree 7 :=
  (Bits.readTree 7 0x58818006a93da20000000000019ea0474a061a800272c277d2000000000000000000000e7ba23a5030d4001894158240000048d5d00000000000731a11d28186a000d44000b50004392bb40800000000000000000000398d88e940c3500067d065fa0000010592000000000001c7b4474a061a80033b4002d40010e480658043239254c80ca1800000000000000039ee88e940c35000625057b6c000012bcd000000000001d3ec474a061a8003234002d40010e4a948022860000000000000000731b11d28186a000cfa0cfc4800001ff20000000000003a2488e940c350006768005a80021c900c9808647201a9801892bd91f0097c8000000000000000000008e940c3500106d8005a0055732df424000000000000000000001cc38474a061a8002dc032fd000000920a800000000000e3c223a5030d40016c80016a000872586231862300000000000000001fbb023a5030d401a1be0017002191c9289007f3c0000000000000001cc38474a061a8002dc033f12000008ea1000000000000e87623a5030d40016c80016a0008725862318623000000000000000020e5823a5030d401a76e0017002191c804f000624af9f89000000d01100000000000000011d28186a001c87000b500aae6505ff0077a110de200127b6c3118c31180000000000000000bfb411d28186a00b8af000b800f4244)
theorem lynx0LLLLLLLHLLLLHHLLHLLLHHRun : lynx0LLLLLLLHLLLLHHLLHLLLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLLLHTree : Tree 7 :=
  .fork 6 0x20c3 lynx0LLLLLLLHLLLLHHLLHLLLHLTree lynx0LLLLLLLHLLLLHHLLHLLLHHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLLHRun : lynx0LLLLLLLHLLLLHHLLHLLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLHLRun,lynx0LLLLLLLHLLLLHHLLHLLLHHRun⟩
def lynx0LLLLLLLHLLLLHHLLHLLLTree : Tree 7 :=
  .fork 4 0x927c lynx0LLLLLLLHLLLLHHLLHLLLLTree lynx0LLLLLLLHLLLLHHLLHLLLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLLRun : lynx0LLLLLLLHLLLLHHLLHLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLLRun,lynx0LLLLLLLHLLLLHHLLHLLLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLBox 5 0x13fb
def lynx0LLLLLLLHLLLLHHLLHLLHTree : Tree 7 :=
  (.leaf 0x56d701b7160feb000000000006ce211d28186a0009d5)
theorem lynx0LLLLLLLHLLLLHHLLHLLHRun : lynx0LLLLLLLHLLLLHHLLHLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLLTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLLLHLLLLHHLLHLLLTree lynx0LLLLLLLHLLLLHHLLHLLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLRun : lynx0LLLLLLLHLLLLHHLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLRun,lynx0LLLLLLLHLLLLHHLLHLLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLBox 0 0x8f8e

def lynx0LLLLLLLHLLLLHHLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHBox 5 0x13fb

def lynx0LLLLLLLHLLLLHHLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLBox 4 0x927c
def lynx0LLLLLLLHLLLLHHLLHLHLLTree : Tree 7 :=
  (.leaf 0x1e37000000000000000000001368c186a002243)
theorem lynx0LLLLLLLHLLLLHHLLHLHLLRun : lynx0LLLLLLLHLLLLHHLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLHLBox 4 0x927c

def lynx0LLLLLLLHLLLLHHLLHLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLHBox 6 0x20c3

def lynx0LLLLLLLHLLLLHHLLHLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLHLBox 3 0xf424

def lynx0LLLLLLLHLLLLHHLLHLHLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLHLLBox 5 0x127b
def lynx0LLLLLLLHLLLLHHLLHLHLHLLLTree : Tree 7 :=
  (Bits.readTree 5 0x211c0000000bbf000000765c11d28186a000fdd0840871a3800ed0000001e3d0474a061a8005e0c002780010e4a32f00000027cd000000763211d28186a0011f6087105c9b806788000001e7f0474a061a80065b4002780010e4805a0036ee930fa3b69be6188c000000430f08e940c350015d68004e80021c96104946dd9e188c00000041dd88e940c350013db8004f00021c90068006ddd200e5800830bf7e400000096d400000000004da3061a80088600027402ab9966e70000000bd4000000757a11d28186a000eaf0839c73a7800dbc000001eca8474a061a8006844002780010e4b0c4630c4600000261354000002b4e0474a061a80314e4002e0036ee93084f9b521b0c46000000233c0474a061a800c3a8002780010e4b0c4630c460000030c460000002f144474a061a8034888002e0036ee9006d0004185e50f000000000000000000001368c186a00227d0009e00aae6504f600a77b1)
theorem lynx0LLLLLLLHLLLLHHLLHLHLHLLLRun : lynx0LLLLLLLHLLLLHHLLHLHLHLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHLHLHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLHLHLLBox 5 0x127b
def lynx0LLLLLLLHLLLLHHLLHLHLHLLHTree : Tree 7 :=
  (Bits.readTree 5 0x41061f5a600e5a000000ef1c23a5030d4001fda1ea050ba1015f2000000762b11d28186a000fdd0009d0004392898c506ac02e84000001dd3c474a061a800477c21b552cd802b53000000764311d28186a0010930009e0004392016800dbba4c3e298623186230000000ff6023a5030d4003e2c0013a000872587cd30c4630c4600000020268474a061a8008158002740010e48033c036ee900728004185fb7c0a8fc0323c000000000026d1830d40041500013a0155ccb243085ac803c58000003b5508e940c3500075f042b6bb84002a42000000ecc423a5030d4001d5e0013c0008725862318623000000e2ed200000158ee23a5030d40182640017001b7749879a70c4630c4600000021328474a061a8008d10002740010e4b0c4630c460000030c460000003010c474a061a8034f94002e0036ee9006cc004185e504190dc0000000000000001368c186a001d190009e00aae6504f500a77b1)
theorem lynx0LLLLLLLHLLLLHHLLHLHLHLLHRun : lynx0LLLLLLLHLLLLHHLLHLHLHLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLHLHLLTree : Tree 7 :=
  .fork 5 0x127b lynx0LLLLLLLHLLLLHHLLHLHLHLLLTree lynx0LLLLLLLHLLLLHHLLHLHLHLLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLHLHLLRun : lynx0LLLLLLLHLLLLHHLLHLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLHLHLLLRun,lynx0LLLLLLLHLLLLHHLLHLHLHLLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLHLHLBox 3 0xf424
def lynx0LLLLLLLHLLLLHHLLHLHLHLHTree : Tree 7 :=
  (Bits.readTree 6 0x2acd803e68000000d7e623a5030d400365e1f412000000000006cc211d28186a001a34082600000000000000001ddf4474a061a80038243dcab63080008c000000ec3823a5030d4001bf60013a000872402ce02191c98a17f0c460000001ed70474a061a800f84030edc6188c6188c00000041f508e940c350010f80004e80021c90067808647200c5000830bf1d05a0bc0000000000000004abfc61a80077f40027402ab994127c029dec6f140000006bbf11d28186a001fc80ede000000de0e23a5030d4004332108b00000000000000003b2688e940c350006fd8408443d6800000000000f5c423a5030d40030100013c000872402d002191c987b13ac31180000008d5e11d28186a002c740008f0004392c39b2e40b986230000001187223a5030d4005fd00013a0008724019e02191c803780020c2fcbf000000000000000000001368c186a0023480009d00aae6504b800a77b1055a00127b6)
theorem lynx0LLLLLLLHLLLLHHLLHLHLHLHRun : lynx0LLLLLLLHLLLLHHLLHLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLHLHLTree : Tree 7 :=
  .fork 3 0xf424 lynx0LLLLLLLHLLLLHHLLHLHLHLLTree lynx0LLLLLLLHLLLLHHLLHLHLHLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLHLHLRun : lynx0LLLLLLLHLLLLHHLLHLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLHLHLLRun,lynx0LLLLLLLHLLLLHHLLHLHLHLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLHLHBox 6 0x20c3

def lynx0LLLLLLLHLLLLHHLLHLHLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLHHBox 3 0xf424

def lynx0LLLLLLLHLLLLHHLLHLHLHHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLHHLBox 5 0x127b
def lynx0LLLLLLLHLLLLHHLLHLHLHHLLTree : Tree 7 :=
  (Bits.readTree 5 0x116e500000000000000000000066c511d28186a001d480cbf4000000000000000000000332f88e940c35000d1c8005a806ddd240085240000000000000001d000474a061a8003f743c0803b1c3b37400000000000efe223a5030d4002dac00162000872517d80000000000000003a2608e940c350008fb044ee9e16800000000000e89423a5030d40021040013c000872402d001b7748063400624aff6480bec0000000000000000000008e940c35000fe9800590055732dc744000000000000000000001cc80474a061a8003abc32fd0000006ea3a00000000000e3e023a5030d4001d400016a000872586231862300000000000000001264423a5030d40142e60017001b77493026020000000000000000732011d28186a000eaf0b5d40000022a8a800000000003a2708e940c350007500005a80021c96188c6188c00000000000000004bfa88e940c350051d28005c006ddd20137001892be51801b150000000000000000000011d28186a002039000b300aae6505f300a77b1)
theorem lynx0LLLLLLLHLLLLHHLLHLHLHHLLRun : lynx0LLLLLLLHLLLLHHLLHLHLHHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHHLLBox = true :=
  by
    decide +kernel

end
end Wren.Lynx
end Packet617
end Bounty
