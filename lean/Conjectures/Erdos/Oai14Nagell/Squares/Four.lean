import Conjectures.Erdos.Oai14Nagell.Squares.Pell
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Conjectures.Erdos.Oai14Nagell.Squares.Pell

namespace NagellSquares

theorem square_factor {a b c : ℤ} (ha : 0 < a) (hc : IsCoprime a b)
    (h : a*b = c^2) : ∃ u : ℤ, 0 < u ∧ a = u^2 := by
  obtain ⟨u,hu⟩ := Int.sq_of_isCoprime hc h
  have eq : a = u^2 := hu.resolve_right (by nlinarith [sq_nonneg u])
  have nz : u ≠ 0 := by intro he; rw [he] at eq; norm_num at eq; omega
  rcases lt_or_gt_of_ne nz with neg | pos
  · exact ⟨-u,by omega,by rw [neg_sq]; exact eq⟩
  · exact ⟨u,pos,eq⟩

theorem two_dvd_of_sq {z : ℤ} (h : 2 ∣ z^2) : 2 ∣ z :=
  @Int.Prime.dvd_pow' _ 2 _ Nat.prime_two h

theorem odd_of_sq {z : ℤ} (h : z^2 % 2 = 1) : z % 2 = 1 := by
  by_contra bad
  have hd : 2 ∣ z := by omega
  have hd' : 2 ∣ z^2 := by rw [sq]; exact dvd_mul_of_dvd_left hd _
  omega

theorem next_descent {m n p t : ℤ} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (hc : IsCoprime m n) (ho : m % 2 = 1) (he : m^2+n^2 = p^2)
    (ht : m*n = 2*t^2) :
    ∃ u v w : ℤ, 0 < u ∧ u < p ∧ 0 < v ∧ 0 < w ∧ 2 ∣ v ∧
      IsCoprime u v ∧ u^4-v^4 = w^2 := by
  have tr : PythagoreanTriple m n p := by
    unfold PythagoreanTriple
    linear_combination he
  obtain ⟨r,s,hr,hs,hp',hrs,_,hr0⟩ :=
    tr.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) ho hp
  have hr1 : 0 < r := by
    by_contra! bad
    have : r = 0 := by omega
    rw [this] at hs
    simp at hs
    omega
  have hs1 : 0 < s := by
    by_contra! bad
    nlinarith only [hn,hs,mul_nonpos_of_nonneg_of_nonpos hr0 bad]
  have cp := Int.isCoprime_iff_gcd_eq_one.mpr hrs
  have hc' : IsCoprime m (r*s) := by
    rw [hs,mul_assoc] at hc
    exact hc.of_mul_right_right
  have sqt : m*(r*s) = t^2 := by
    rw [hs] at ht
    nlinarith only [ht]
  obtain ⟨w,hw,hw'⟩ := square_factor hm hc' sqt
  obtain ⟨l,_,hl⟩ := square_factor (mul_pos hr1 hs1) hc'.symm
    (show (r*s)*m = t^2 by rw [mul_comm]; exact sqt)
  obtain ⟨u,hu,hu'⟩ := square_factor hr1 cp hl
  obtain ⟨v,hv,hv'⟩ := square_factor hs1 cp.symm
    (show s*r = l^2 by rw [mul_comm]; exact hl)
  have cws : IsCoprime w s := by
    rw [hw', sq] at hc'
    exact hc'.of_mul_left_left.of_mul_right_right
  have tr' : PythagoreanTriple w s r := by
    unfold PythagoreanTriple
    linear_combination hr - hw'
  have wo : w % 2 = 1 := odd_of_sq (by rw [← hw']; exact ho)
  have es := tr'.even_odd_of_coprime (Int.isCoprime_iff_gcd_eq_one.mp cws)
  have sv : 2 ∣ s := by omega
  have ve : 2 ∣ v := two_dvd_of_sq (by rw [← hv']; exact sv)
  have cuv : IsCoprime u v := by
    rw [hu',hv',sq,sq] at cp
    exact cp.of_mul_left_left.of_mul_right_left
  have up : u < p := by
    have rp : r < p := by
      by_contra! bad
      nlinarith only [hp',hp,hr1,hs1,bad]
    nlinarith only [hu,hu',rp]
  refine ⟨u,v,w,hu,up,hv,hw,ve,cuv,?_⟩
  rw [hu',hv'] at hr
  linear_combination hw' - hr

theorem descent_step {p q w : ℤ} (hp : 0 < p) (hq : 0 < q) (hw : 0 < w)
    (he : 2 ∣ q) (hc : IsCoprime p q) (hd : p^4-q^4 = w^2) :
    ∃ u v z : ℤ, 0 < u ∧ u < p ∧ 0 < v ∧ 0 < z ∧ 2 ∣ v ∧
      IsCoprime u v ∧ u^4-v^4 = z^2 := by
  have cp : IsCoprime w (q^2) := by
    have c0 : IsCoprime (p^4) (q^2) := hc.pow
    have c1 := c0.add_mul_right_left (-(q^2))
    rw [show p^4+ -(q^2)*q^2 = w*w by linear_combination hd] at c1
    exact c1.of_mul_left_left
  have tr : PythagoreanTriple w (q^2) (p^2) := by
    unfold PythagoreanTriple
    linear_combination -hd
  have cpg := Int.isCoprime_iff_gcd_eq_one.mp cp
  have wo : w % 2 = 1 := by
    have := tr.even_odd_of_coprime cpg
    have q2 : 2 ∣ q^2 := by rw [sq]; exact dvd_mul_of_dvd_left he _
    omega
  obtain ⟨a,b,_,hab,hp',hc',par,ha0⟩ :=
    tr.coprime_classification' cpg wo (sq_pos_of_pos hp)
  obtain ⟨t,ht⟩ := he
  have ha : 0 < a := by
    by_contra! bad
    have : a = 0 := by omega
    rw [this] at hab
    nlinarith only [hq,hab]
  have hb : 0 < b := by
    by_contra! bad
    nlinarith only [hq,hab,mul_nonpos_of_nonneg_of_nonpos ha0 bad]
  have hab' : a*b = 2*t^2 := by rw [ht] at hab; nlinarith only [hab]
  have cp' := Int.isCoprime_iff_gcd_eq_one.mpr hc'
  rcases par with par | par
  · exact next_descent hb ha hp cp'.symm par.2 (by rw [add_comm];exact hp'.symm)
      (by rw [mul_comm]; exact hab')
  · exact next_descent ha hb hp cp' par.1 hp'.symm hab'

theorem no_diff_four_aux (k : ℕ) (p q w : ℤ) (hk : p = k)
    (hp : 0 < p) (hq : 0 < q) (hw : 0 < w)
    (he : 2 ∣ q) (hc : IsCoprime p q) (hd : p^4-q^4 = w^2) : False := by
  induction k using Nat.strong_induction_on generalizing p q w with
  | ind k ih =>
    obtain ⟨u,v,z,hu,hu',hv,hz,ev,cp,hd'⟩ := descent_step hp hq hw he hc hd
    exact ih u.toNat (by omega) u v z (by omega) hu hv hz ev cp hd'

theorem no_odd_quartic {x y : ℤ} (hx : 1 < x) (hy : 0 < y)
    (ho : x % 2 = 1) (he : x^4 + 1 = 2*y^2) : False := by
  obtain ⟨t,ht⟩ : ∃ t, x = 2*t+1 := ⟨x/2, by omega⟩
  let q := 2*(t^2+t)
  let p := q+1
  have hq : 0 < q := by dsimp [q]; nlinarith [show 0 < t by omega]
  have hp : 0 < p := by dsimp [p]; omega
  have evenq : 2 ∣ q := ⟨_,rfl⟩
  have cp : IsCoprime p q := ⟨1,-1,by dsimp [p]; ring⟩
  have hpq : p^2-q^2 = x^2 := by dsimp [p,q]; rw [ht]; ring
  have hpq' : p^2+q^2 = y^2 := by
    dsimp [p,q]
    rw [ht] at he
    nlinarith only [he]
  have hd : p^4-q^4=(x*y)^2 := by
    rw [show (x*y)^2=x^2*y^2 by ring,←hpq,←hpq']
    ring
  exact no_diff_four_aux p.toNat p q (x*y) (by omega) hp hq (by positivity) evenq cp hd

end NagellSquares

namespace NagellSquares

theorem cp_two {a b c d : ℤ} (ho : a % 2 = 1) (he : c*a + d*b = 2) : IsCoprime a b := by
  obtain ⟨r,hr⟩ : ∃ r, a = 2*r+1 := ⟨a / 2,by omega⟩
  exact ⟨1-r*c,-r*d,by linear_combination hr - r*he⟩

theorem sq_minus_one {a b : ℤ} (ha : 1 < a) (hb : 0 < b)
    (he : a^2-1 = b^2) : False := by
  have ba : b < a := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ a-b-1 by omega) (show 0 ≤ a+b by omega)]

theorem half_odd {a : ℤ} (h : a % 2 = 1) :
    ∃ t : ℤ, 0 < t ∧ a^2+1 = 2*t ∧ t % 2 = 1 := by
  obtain ⟨r,hr⟩ : ∃ r, a = 2*r+1 := ⟨a/2,by omega⟩
  let t := 2*(r^2+r)+1
  have ht : a^2+1 = 2*t := by dsimp [t]; rw [hr]; ring
  exact ⟨t,by nlinarith [sq_nonneg a],ht,by dsimp [t];omega⟩

theorem no_minus_quartic {a b : ℤ} (ha : 1 < a) (he : a^4-1 = 2*b^2) : False := by
  have ho : a % 2 = 1 := by
    by_contra bad
    have ha2 : 2 ∣ a := by omega
    have ha4 : 2 ∣ a^4 := ha2.trans (dvd_pow_self _ (by decide : (4:ℕ) ≠ 0))
    omega
  obtain ⟨t,_,ht,ht'⟩ := half_odd ho
  have cp : IsCoprime t (a^2-1) :=
    cp_two (c := 2) (d := -1) ht' (by linarith)
  have eq : (a^2-1)*t=b^2 := by
    apply (mul_right_inj' (by decide : (2:ℤ) ≠ 0)).mp
    linear_combination he - (a^2-1)*ht
  obtain ⟨w,hw,hw'⟩ := square_factor (show 0 < a^2-1 by nlinarith) cp.symm eq
  exact sq_minus_one ha hw hw'

theorem fourth_factor {a b t : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : IsCoprime a b) (he : a*b=t^4) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ a=u^4 ∧ b=v^2 := by
  have e : a*b=(t^2)^2 := by rw [he]; ring
  obtain ⟨j,hj,hj'⟩ := square_factor ha hc e
  obtain ⟨v,hv,hv'⟩ := square_factor hb hc.symm (show b*a=(t^2)^2 by rw [mul_comm];exact e)
  have cp : IsCoprime j v := by
    rw [hj',hv',sq,sq] at hc
    exact hc.of_mul_left_left.of_mul_right_left
  have eq : j*v=t^2 := by
    have h : (j*v)^2 = (t^2)^2 := by rw [mul_pow,←hj',←hv']; exact e
    nlinarith only [h,mul_pos hj hv,sq_nonneg t]
  obtain ⟨u,hu,hu'⟩ := square_factor hj cp eq
  exact ⟨u,v,hu,hv,by rw [hj',hu'];ring,hv'⟩

theorem positive_quartic {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (he : a^4+1=2*b^2) : a = 1 := by
  have ho : a % 2 = 1 := by
    by_contra bad
    have ha2 : 2 ∣ a := by omega
    have ha4 : 2 ∣ a^4 := ha2.trans (dvd_pow_self _ (by decide : (4:ℕ) ≠ 0))
    omega
  by_contra ne
  exact no_odd_quartic (show 1 < a by omega) hb ho he

theorem pell_four_cut {A t : ℤ} (hA : 1 < A) (he : A^2-1=8*t^4) : A=3 := by
  have ho : A % 2 = 1 := by
    by_contra bad
    have ha2 : 2 ∣ A := by omega
    have ha4 : 2 ∣ A^2 := by rw [sq];exact dvd_mul_of_dvd_left ha2 _
    omega
  obtain ⟨a,ha⟩ : ∃ a, A=2*a+1 := ⟨A/2,by omega⟩
  have e : a*(a+1)=2*t^4 := by rw [ha] at he; nlinarith only [he]
  rcases Int.emod_two_eq_zero_or_one a with ev | od
  · obtain ⟨c,hc⟩ : ∃ c, a=2*c := ⟨a/2,by omega⟩
    have cp : IsCoprime (a+1) c := ⟨1,-2,by linarith⟩
    have eq : (a+1)*c=t^4 := by rw [hc] at e ⊢; nlinarith only [e]
    obtain ⟨u,v,hu,_,hu',hv'⟩ :=
      fourth_factor (show 0 < a+1 by omega) (show 0 < c by omega) cp eq
    have hu1 : 1 < u := by
      by_contra! bad
      have : u=1 := by omega
      rw [this] at hu'
      norm_num at hu'
      omega
    exact (no_minus_quartic hu1 (show u^4-1=2*v^2 by omega)).elim
  · obtain ⟨c,hc⟩ : ∃ c, a+1=2*c := ⟨(a+1)/2,by omega⟩
    have cp : IsCoprime a c := ⟨-1,2,by linarith⟩
    have eq : a*c=t^4 := by rw [hc] at e; nlinarith only [e]
    obtain ⟨u,v,hu,hv,hu',hv'⟩ :=
      fourth_factor (show 0 < a by omega) (show 0 < c by omega) cp eq
    have hz := positive_quartic hu hv (show u^4+1=2*v^2 by omega)
    rw [hz] at hu'
    norm_num at hu'
    omega

theorem neg_pell_params (k : ℕ) :
    ∃ a b : ℤ, 0 < a ∧ 0 ≤ b ∧ (a^2-2*b^2 = 1 ∨ a^2-2*b^2 = -1) ∧
      V 2 k = a^2+2*b^2+4*a*b ∧ U 2 k = a^2+2*b^2+2*a*b := by
  induction k with
  | zero => exact ⟨1,0,by norm_num [U_zero,V_zero]⟩
  | succ k ih =>
    obtain ⟨a,b,ha,hb,he,hv,hu⟩ := ih
    refine ⟨a+2*b,a+b,by omega,by omega,?_,?_,?_⟩
    · rcases he with e|e
      · right; linear_combination -e
      · left; linear_combination -e
    · rw [V_step,hu,hv];ring
    · rw [U_step,hu,hv];ring

theorem four_solution {x u v : ℤ} (hx : 1 < x) (hv : 0 < v)
    (h1 : x+1=2*u^2) (h2 : x^2+1=2*v^2) : x = 7 := by
  obtain ⟨k,_,hvk⟩ := pell_index (by decide : (1:ℤ)<2) hv
    (show 0 < x by omega) (by linear_combination -h2)
  obtain ⟨a,b,ha,hb,he,hx',_⟩ := neg_pell_params k
  rw [hvk] at hx'
  have hb0 : 0 < b := by
    by_contra! bad
    have : b=0 := by omega
    rw [this] at he hx'
    rcases he with e|e <;> nlinarith only [e,hx,hx']
  rcases he with e|e
  · have cp : IsCoprime a (a+2*b) :=
      ⟨a+b,-b,by linear_combination e⟩
    have eq : a*(a+2*b)=u^2 := by nlinarith only [e,hx',h1]
    obtain ⟨w,hw,hw'⟩ := square_factor ha cp eq
    rw [hw'] at e
    have hw1 : 1 < w := by
      by_contra! bad
      have : w=1 := by omega
      rw [this] at e
      nlinarith only [hb0,e]
    exact (no_minus_quartic hw1 (show w^4-1=2*b^2 by nlinarith only [e])).elim
  · have ao : a % 2=1 := by
      by_contra ne
      have d : 2 ∣ a := by omega
      have d' : 2 ∣ a^2 := by rw [sq]; exact dvd_mul_of_dvd_left d _
      omega
    obtain ⟨t,_,ht,ht'⟩ := half_odd ao
    have bo : b % 2=1 := odd_of_sq (by omega)
    have cp : IsCoprime b (2*(a+b)) :=
      cp_two (c := 4*b+2*a) (d := -a) bo (by linear_combination -2*e)
    have eq : (2*(a+b))*b=u^2 := by nlinarith only [e,hx',h1]
    obtain ⟨w,hw,hw'⟩ := square_factor (show 0 < 2*(a+b) by omega) cp.symm eq
    obtain ⟨z,hz⟩ := two_dvd_of_sq (z := w) (by rw [← hw']; exact dvd_mul_right _ _)
    have ew : a+b=2*z^2 := by rw [hz] at hw'; nlinarith only [hw']
    have ea : (a+2*b)^2-1 = 8*z^4 := by
      have ez := congrArg (fun r : ℤ => r^2) ew
      nlinarith only [e,ez]
    have ce := pell_four_cut (show 1 < a+2*b by omega) ea
    have ca : a=1 := by omega
    have cb : b=1 := by omega
    rw [ca,cb] at hx'
    linarith only [hx']

end NagellSquares
