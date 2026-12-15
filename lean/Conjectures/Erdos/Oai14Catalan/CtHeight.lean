import Conjectures.Erdos.Oai14Catalan.CtRates

/-
SPDX-License-Identifier: Apache-2.0
Uses the public four-direction fiber estimates from
Conjectures.Erdos.Oai14Beal.CyclicPart01, based on
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic
-/

noncomputable section

namespace CatalanFour

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber OAI.NumberTheory.Beal.Cyclic.Shape


def ord (l : Nat.Primes) (n : ℕ) : ℝ := n.factorization l.val

lemma ord_nn (l : Nat.Primes) (n : ℕ) : 0 ≤ ord l n := Nat.cast_nonneg _

lemma ord_zero {l : Nat.Primes} {n : ℕ} (h : ¬l.val ∣ n) : ord l n = 0 := by
  simp [ord, Nat.factorization_eq_zero_of_not_dvd h]

lemma ord_pow (l : Nat.Primes) {n : ℕ} (hn : 0 < n) (p : ℕ) :
    ord l (n^p) = 0 ∨ (p:ℝ) ≤ ord l (n^p) := by
  by_cases d : l.val ∣ n^p
  · exact .inr (Nat.cast_le.mpr (Full.pow hn p l.val l.property d))
  · exact .inl (ord_zero d)

lemma ord_nat (l : Nat.Primes) {n : ℕ} (hn : 0 < n) :
    JExact (n : PadicAlgCl l.val) (ord l n) (ord l n - 1) := by
  rw [ord, Nat.factorization_def _ l.property]
  exact .natCast hn.ne'

private lemma pay_integer (l : Nat.Primes) {n : ℕ} {x : ℤ}
    (nx : 0 < n) (ax : x.natAbs=n) (large : l.val≠2 → l.val∣n → (4:ℝ) ≤ ord l n) :
    four.Pays (x:PadicAlgCl l.val) (ord l n) (3/4 * DegreeSix.w l) := by
  have nz : x ≠ 0 := by omega
  have one : JExact (x:PadicAlgCl l.val) (ord l n) (ord l n - 1) := by
    rw [ord, Nat.factorization_def _ l.property, ← ax]
    exact .intCast nz
  have nn := (DegreeSix.w_bounds l).1
  refine ⟨ord_nn .., one, ?_⟩
  rw [d_four]
  by_cases dv : l.val ∣ n
  · apply one.mono
    by_cases e : l.val = 2
    · have u : 1 ≤ ord l n := by
        have j : 1 ≤ n.factorization l.val := by simpa using Full.pow nx 1 l.val l.property (by simpa using dv)
        unfold ord
        exact_mod_cast j
      simp only [DegreeSix.w,e,ite_true]
      linarith only [u]
    · linarith only [large e dv,nn]
  · apply ((JBound.intCast x).exact one.val).mono
    rw [ord_zero dv]
    linarith only [nn]

private lemma real_estimate (global : Global Shape.Local) {T U V p : ℕ} {Y : ℤ}
    (tp : 0 < T) (up : 0 < U) (vp : 0 < V) (ay : Y.natAbs=V) (sub : (U:ℤ)-Y=T)
    (vt : V < T) (co : T.Coprime V) (lo : 5 ≤ p) (op : order p ≤ p)
    (fs : Full p T) (fw : Full p V)
    (fu : ∀ l : Nat.Primes, l.val≠2 → l.val∣U → (4:ℝ) ≤ ord l U) :
    estimate false p (log T) := by
  let X : ℤ := U
  have ax : X.natAbs = U := by simp [X]
  have diff : X - Y = T := sub
  have fam : four.Family (fun _ : Unit => (X : Qbar)) (fun _ => (Y : Qbar)) := by
    have xx : (X : Qbar) ≠ 0 := by exact_mod_cast show X ≠ 0 from by omega
    have yy : (Y : Qbar) ≠ 0 := by exact_mod_cast show Y ≠ 0 from by omega
    have xy : (X : Qbar) ≠ Y := by exact_mod_cast show X ≠ Y from by omega
    refine ⟨fun _ => xx, fun _ => yy, fun _ => xy, ?_, ?_⟩
    · intro bad
      cases bad
    · simp
  change slope p * log T - 3/4 * log 2 ≤ _ + four.expense 1
  conv_rhs => arg 2; rw [← Fintype.card_unit]
  refine Fiber.bound global (valid p) fam
    (((HasPrimeSum.factorization T).const_mul (slope p)).sub (HasPrimeSum.two.const_mul (3/4)))
    (le_max_left ..) ?_ ?_
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    apply CatalanFour.arch (T:=(T:ℝ)) (by positivity)
    · rw [norm,ax]
      exact_mod_cast (show U ≤ 2*T by omega)
    · rw [norm,ay]
      exact_mod_cast vt.le
    · apply norm_pos_iff.mp
      rw [norm,ay]
      exact_mod_cast vp
  · intro l σ
    rw [map_intCast,map_intCast]
    have cop : min (ord l U) (ord l V)=0 := by
      by_cases dv : l.val∣V
      · have du : ¬l.val∣U := by
          intro du
          have dx : (l.val:ℤ) ∣ X := by unfold X; exact_mod_cast du
          have dy : (l.val:ℤ) ∣ Y := by
            have ee : Y = (V:ℤ) ∨ Y = -(V:ℤ) := by omega
            rcases ee with e|e <;> rw [e]
            · exact_mod_cast dv
            · exact dvd_neg.mpr (by exact_mod_cast dv)
          have dt := dvd_sub dx dy
          rw [diff] at dt
          have ht : l.val ∣ T := by exact_mod_cast dt
          have u := Nat.dvd_gcd ht dv
          rw [co.gcd_eq_one] at u
          exact l.property.not_dvd_one u
        rw [ord_zero du,min_eq_left (ord_nn ..)]
      · rw [ord_zero dv,min_eq_right (ord_nn ..)]
    have hv (_ne : l.val≠2) (dv : l.val∣V) : (4:ℝ) ≤ ord l V := by
      unfold ord
      exact_mod_cast (show 4 ≤ V.factorization l.val from le_trans (by omega : 4 ≤ p) (fw _ l.property dv))
    have inp : four.Input (order p) (slope p) (X:PadicAlgCl l.val) (Y:PadicAlgCl l.val)
        (slope p * ord l T - 3/4 * DegreeSix.w l) := by
      refine .mk (t:=ord l T) (pay_integer l up ax (fu l)) (pay_integer l vp ay hv) cop ?_ ?_
        (mul_nonneg (by norm_num) (DegreeSix.w_bounds l).1) le_rfl
      · rw [← Int.cast_sub,diff,Int.cast_natCast]
        exact ord_nat l tp
      · by_cases d : l.val∣T
        · exact .inr (Nat.cast_le.mpr (op.trans (fs _ l.property d)))
        · exact .inl (ord_zero d)
    exact ⟨fun _ => _,fun _ => inp,by simp [ord,DegreeSix.w]⟩

theorem real_cut (global : Global Shape.Local) {p A C k : ℕ} {B : ℤ}
    (hp : p.Prime) (lo : 5 ≤ p) (_kp : 0 < k) (ap : 1 < A) (bp : B≠0)
    (cp : 0 < C) (small : B.natAbs < A) (co : A.Coprime B.natAbs)
    (eq : (A:ℤ)^p+B^p=2^k*(C:ℤ)^p) : p < 65 ∧ A < limit false p := by
  have a0 : 0 < A := by omega
  have b0 := Int.natAbs_pos.mpr bp
  have fu (l : Nat.Primes) (ne : l.val≠2) (d : l.val∣2^k*C^p) :
      (4:ℝ) ≤ ord l (2^k*C^p) := by
    have dc : l.val∣C^p := (l.property.dvd_mul.mp d).resolve_left (by
      intro h
      exact ne ((Nat.prime_dvd_prime_iff_eq l.property Nat.prime_two).mp
        (l.property.dvd_of_dvd_pow h)))
    have le := Nat.factorization_le_iff_dvd (pow_pos cp p).ne'
      (show 2^k*C^p ≠ 0 by positivity) |>.mpr (dvd_mul_left _ (2^k))
    unfold ord
    exact_mod_cast (le_trans (by omega : 4 ≤ p) ((Full.pow cp p l.val l.property dc).trans (le l.val)))
  have h := real_estimate global (pow_pos a0 p) (show 0 < 2^k*C^p by positivity)
    (pow_pos b0 p) (Y:=B^p) (by simp)
    (by push_cast; linarith only [eq]) (Nat.pow_lt_pow_left small hp.pos.ne')
    ((co.pow_left p).pow_right p) lo (range hp lo).2 (Full.pow a0 p) (Full.pow b0 p) fu
  rw [Nat.cast_pow,log_pow] at h
  exact ⟨finite_exp hp lo h (mul_le_mul_of_nonneg_left
    (log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ A from ap))) (Nat.cast_nonneg _)),
    finite_size hp lo h a0 le_rfl⟩

end CatalanFour
end



/-
SPDX-License-Identifier: Apache-2.0
Uses the public four-direction fiber estimates from
Conjectures.Erdos.Oai14Beal.CyclicPart01, based on
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic
-/

noncomputable section

namespace CatalanFour

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber OAI.NumberTheory.Beal.Cyclic.Shape


namespace Gaussian

variable {p : ℕ} {l : Nat.Primes}
variable {X Y U V : PadicAlgCl l.val} {x u v D m : ℝ}

private lemma split_jets (hi : D ≤ 1)
    (bu : JBound U 0 (-D)) (bv : JBound V 0 (-D))
    (vu : VExact l.val U u) (vv : VExact l.val V v)
    (sum : u + v = m) (cop : min u v = 0) (prod : JExact (U*V) m (m-1)) :
    JExact U u (u-1) := by
  rcases min_choice u v with e|e
  · exact (bu.exact vu).mono (by linarith only [hi,cop,e])
  · have h : v=0 := e.symm.trans cop
    have j := prod.div_loss ((bv.exact vv).mono (show v - 1 ≤ -D by linarith only [hi,h]))
    rwa [mul_div_cancel_right₀ _ vv.ne,show m-v = u by linarith only [sum]] at j

private lemma payment (nn : 0 ≤ D) (nx : 0 ≤ x)
    (one : JExact X x (x-1)) (bound : JBound X 0 (-D))
    (large : x=0 ∨ 4 ≤ x ∨ D=1) : four.Pays X x D := by
  refine ⟨nx,one,?_⟩
  rw [d_four]
  rcases large with e|e|e
  · exact (bound.exact one.val).mono (by linarith only [e])
  · exact one.mono (by linarith only [e,nn])
  · exact one.mono (by linarith only [e,nx])

private lemma paired_input (op : 5 ≤ order p)
    (bd : 0 ≤ D ∧ D ≤ 1) (nx : 0 ≤ x) (xl : x=0 ∨ 4 ≤ x ∨ D=1)
    (one : JExact X x (x-1)) (bx : JBound X 0 (-D))
    (bu : JBound U 0 (-D)) (bv : JBound V 0 (-D))
    (diff : U-V=X) (prod : JExact (U*V) m (m-1))
    (xlm : x=0 ∨ m=0) (large : m=0 ∨ (order p:ℝ) ≤ m) :
    four.Input (order p) (slope p) X (-V) (slope p * padVal U - D) ∧
      padVal U + padVal V = m := by
  have un : U ≠ 0 := left_ne_zero_of_mul prod.val.ne
  have vn : V ≠ 0 := right_ne_zero_of_mul prod.val.ne
  have vu := vExact_padVal un
  have vv := vExact_padVal vn
  have sum := (vu.mul vv).unique prod.val
  have nu := vu.bound_iff.mp bu.val
  have nv := vv.bound_iff.mp bv.val
  have cop : min (padVal U) (padVal V)=0 := by
    refine le_antisymm ?_ (le_min nu nv)
    rcases xlm with h|h
    · have b := vu.bound.sub_min vv.bound
      rw [diff] at b
      exact (one.val.bound_iff.mp b).trans h.le
    · exact (min_le_left ..).trans (by linarith only [sum,nv,h])
  have ju := split_jets bd.2 bu bv vu vv sum cop prod
  have jv := split_jets bd.2 bv bu vv vu ((add_comm ..).trans sum)
    ((min_comm ..).trans cop) ((mul_comm U V) ▸ prod)
  have one_zero : padVal U = 0 ∨ padVal V = 0 := by
    rcases min_choice (padVal U) (padVal V) with e|e
    · exact .inl (e.symm.trans cop)
    · exact .inr (e.symm.trans cop)
  have lm : padVal V = 0 ∨ 4 ≤ padVal V ∨ D=1 := by
    have oo : (5:ℝ) ≤ order p := by exact_mod_cast op
    rcases one_zero with h|h
    · rcases large with h'|h'
      · exact .inl (by linarith only [sum,h,h'])
      · exact .inr (.inl (by linarith only [sum,h,h',oo]))
    · exact .inl h
  refine ⟨.mk (t:=padVal U) (payment bd.1 nx one bx xl)
    (payment bd.1 nv jv.neg bv.neg lm) ?_ ?_ ?_ bd.1 le_rfl, sum⟩
  · rcases xlm with h|h
    · rw [h,min_eq_left nv]
    · rw [show padVal V=0 by linarith only [nu,nv,h,sum],min_eq_right nx]
  · rwa [←diff,sub_neg_eq_add,sub_add_cancel]
  · rcases one_zero with h|h
    · exact .inl h
    · rwa [show padVal U=m by linarith only [h,sum]]

private lemma target {K : Type*} [Field K] {z : K} (hz : square.Root z)
    {w N T : ℕ} (e : w^2+N^2=T) : ((w:K)+z*N)*(w-z*N) = (T:K) := by
  have hz2 : z^2 = -1 := by
    simp [Root, Shape.e] at hz
    linear_combination hz
  rw [←sq_sub_sq,mul_pow,hz2,←e]
  push_cast
  ring

private lemma local_input (l : Nat.Primes) {z : PadicAlgCl l.val} (hz : square.Root z)
    {w N T : ℕ} (e : w^2+N^2=T) (np : 0 < N) (tp : 0 < T)
    (op : 5 ≤ order p) (fn : Full 4 N) (ft : Full (order p) T)
    (co : (2*N).Coprime T) :
    four.Input (order p) (slope p) (z * ((2*N:ℕ):PadicAlgCl l.val)) (-((w:PadicAlgCl l.val)-z*(N:PadicAlgCl l.val)))
        (slope p * padVal ((w:PadicAlgCl l.val) + z*(N:PadicAlgCl l.val)) - DegreeSix.w l) ∧
      padVal ((w:PadicAlgCl l.val) + z*(N:PadicAlgCl l.val)) + padVal ((w:PadicAlgCl l.val) - z*(N:PadicAlgCl l.val)) = ord l T := by
  have bd := DegreeSix.w_bounds l
  have j (a : ℕ) : JBound (a:PadicAlgCl l.val) 0 (-DegreeSix.w l) :=
    (JBound.natCast a).mono le_rfl (neg_nonpos.mpr bd.1)
  have bz (a : ℕ) : JBound (z * (a:PadicAlgCl l.val)) 0 (-DegreeSix.w l) := by
    have h : JBound z 0 (-DegreeSix.w l) := hz.jet.bound
    simpa only [zero_add,min_self] using h.mul (j a)
  refine paired_input op bd (ord_nn l (2*N)) ?_ ?_ (bz _)
    ((j w).add (bz N)) ((j w).sub (bz N)) ?_ ?_ ?_ ?_
  · by_cases d : l.val ∣ 2*N
    · rcases l.property.dvd_mul.mp d with d|d
      · right; right
        simp only [DegreeSix.w, (Nat.prime_dvd_prime_iff_eq l.property Nat.prime_two).mp d,ite_true]
      · right; left
        have le := (Nat.factorization_le_iff_dvd np.ne'
          (show 2*N ≠ 0 by positivity)).mpr (dvd_mul_left N 2)
        unfold ord
        exact_mod_cast (fn _ l.property d).trans (le l.val)
    · exact .inl (ord_zero d)
  · simpa only [zero_add] using hz.loss.mul_loss (ord_nat l (show 0 < 2*N by positivity))
  · push_cast
    ring
  · rw [target hz e]
    exact ord_nat l tp
  · by_cases d : l.val ∣ 2*N
    · right
      apply ord_zero
      intro dt
      have hd := Nat.dvd_gcd d dt
      rw [co.gcd_eq_one] at hd
      exact l.property.not_dvd_one hd
    · exact .inl (ord_zero d)
  · by_cases d : l.val∣T
    · exact .inr (Nat.cast_le.mpr (ft _ l.property d))
    · exact .inl (ord_zero d)

private lemma neg_root {K : Type*} [Field K] {z : K} (hz : square.Root z) :
    square.Root (-z) := by simpa [Root,Shape.e] using hz

private lemma gauss_estimate (global : Global Shape.Local) {w N T : ℕ}
    (eq : w^2+N^2=T) (np : 0 < N) (tp : 0 < T)
    (op : 5 ≤ order p) (fn : Full 4 N) (ft : Full (order p) T)
    (co : (2*N).Coprime T) :
    estimate true p (log T/2) := by
  obtain ⟨z,hz⟩ := square.exists_root Qbar
  let Z (b : Bool) := bif b then z else -z
  let X (b : Bool) := Z b * ((2*N:ℕ):Qbar)
  let Y (b : Bool) := -(w-Z b*N)
  have hh (b : Bool) : square.Root (Z b) := by
    cases b
    · exact neg_root hz
    · exact hz
  have fam : four.Family X Y := by
    have nt (b : Bool) : ((w:Qbar)+Z b*N)*(w-Z b*N) ≠ 0 := by
      rw [target (hh b) eq]
      exact_mod_cast tp.ne'
    refine ⟨fun b => mul_ne_zero (hh b).ne_zero (by exact_mod_cast (show 2*N ≠ 0 by positivity)), ?_, ?_, ?_, ?_⟩
    · intro b
      exact neg_ne_zero.mpr (right_ne_zero_of_mul (nt b))
    · intro b e
      apply left_ne_zero_of_mul (nt b)
      have t : X b - Y b = w + Z b*N := by
        unfold X Y
        push_cast
        ring
      rw [←t,e,sub_self]
    · intro bad
      cases bad
    · intro σ b
      obtain ⟨i,hi⟩ : ∃ i : Bool, σ (Z b) = Z i := by
        rcases hz.cases ((hh b).map σ) with h|h
        · exact ⟨true,h⟩
        · exact ⟨false,by simpa [Z,Shape.e] using h⟩
      exact ⟨i,by simp only [X,Y,map_div₀,map_mul,map_natCast,map_neg,map_sub,hi]⟩
  change slope p * (log T/2) - 1 * log 2 ≤ _ + four.expense 2
  rw [one_mul]
  conv_rhs => arg 2; rw [← Fintype.card_bool]
  refine Fiber.bound global (valid p) fam
    ((((HasPrimeSum.factorization T).div_const 2).const_mul (slope p)).sub HasPrimeSum.two)
    (le_max_left ..) ?_ ?_
  · intro σ b
    have h := (hh b).map σ
    have nc : ‖σ (Y b)‖ = √(T:ℝ) := by
      have hprod : ‖σ (Y b)‖^2 = (T:ℝ) := by
        have hc : starRingEnd ℂ (σ (Z b)) = -σ (Z b) := by
          simpa [Shape.e] using h.conjValue
        have hxy : σ (Y b) * starRingEnd ℂ (σ (Y b)) = (T:ℂ) := by
          simp only [Y,map_neg,map_sub,map_mul,map_natCast,hc]
          rw [←target h eq]
          ring
        have ne := congrArg (‖·‖) hxy
        rw [norm_mul, Complex.norm_conj,Complex.norm_natCast,←sq] at ne
        exact ne
      exact (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hprod.symm |>.symm
    rw [← Real.log_sqrt (by positivity : (0:ℝ) ≤ T)]
    apply CatalanFour.arch (T:=√(T:ℝ)) (by positivity)
    · unfold X
      rw [map_mul,map_natCast,norm_mul,h.norm,one_mul]
      rw [Complex.norm_natCast,Nat.cast_mul,Nat.cast_ofNat]
      have nh := Real.le_sqrt_of_sq_le (show (N:ℝ)^2 ≤ T by
        exact_mod_cast (show N^2 ≤ T by omega))
      gcongr
    · exact nc.le
    · apply norm_pos_iff.mp
      rw [nc]
      positivity
  · intro l σ
    let u (b : Bool) := slope p * padVal ((w : PadicAlgCl l.val) + σ (Z b)*(N:PadicAlgCl l.val)) - DegreeSix.w l
    refine ⟨u,fun b => ?_,?_⟩
    · simp only [X,Y,map_mul,map_natCast,map_neg,map_sub]
      exact (local_input l ((hh b).map σ) eq np tp op fn ft co).1
    · have sum := (local_input l (hz.map σ) eq np tp op fn ft co).2
      rw [Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
      simp only [u,Z,cond_true,cond_false,map_neg,neg_mul,←sub_eq_add_neg]
      change 2 * (slope p * (ord l T / 2) - DegreeSix.w l) ≤ _
      rw [←sum]
      exact le_of_eq (by ring)

end Gaussian

theorem gauss_cut (global : Global Shape.Local) {p w t s : ℕ}
    (hp : p.Prime) (lo : 5 ≤ p) (_wp : 0 < w) (tp : 0 < t) (sc : 4 ≤ s) (od : ¬2∣s)
    (co : t.Coprime s) (eq : w^2+(t^p)^2=s^p) :
    p < 65 ∧ ∀ a:ℕ, a^2 ≤ s → a < limit true p := by
  have sp : 0 < s := by omega
  have two : Nat.Coprime 2 s := Nat.prime_two.coprime_iff_not_dvd.mpr od
  obtain ⟨op,po⟩ := range hp lo
  have g := Gaussian.gauss_estimate global eq (pow_pos tp p) (pow_pos sp p) op
    ((Full.pow tp p).mono (by omega)) ((Full.pow sp p).mono po)
    ((two.mul_left (co.pow_left p)).pow_right p)
  rw [Nat.cast_pow,log_pow] at g
  have h (a : ℕ) (ap : 0 < a) (le : a^2 ≤ s) : (p:ℝ)*log a ≤ p*log s / 2 := by
    have t := Real.log_le_log (show (0:ℝ) < (a:ℝ)^2 by positivity)
      (show (a:ℝ)^2 ≤ s by exact_mod_cast le)
    rw [log_pow,Nat.cast_ofNat] at t
    linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  refine ⟨finite_exp hp lo g ?_,fun a le => ?_⟩
  · simpa using h 2 (by decide) sc
  · by_cases u : 0 < a
    · exact finite_size hp lo g u (h a u le)
    · rw [show a=0 by omega]
      unfold limit
      positivity

end CatalanFour
end
