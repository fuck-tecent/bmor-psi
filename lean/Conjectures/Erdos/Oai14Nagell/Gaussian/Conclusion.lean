import Conjectures.Erdos.Oai14Nagell.Cubes.Classification
import Conjectures.Erdos.Oai14Nagell.Gaussian.Base
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals

namespace NagellGaussian

private def imHom : GaussianInt →+ ℤ where
  toFun z := z.im
  map_zero' := rfl
  map_add' _ _ := rfl

lemma imag_sum (s : Finset ℕ) (f : ℕ → GaussianInt) :
    (∑ j ∈ s, f j).im = ∑ j ∈ s, (f j).im := map_sum imHom f s

lemma expand (W B D : GaussianInt) (a : ℤ) (q : ℕ) :
    (W*((a:GaussianInt)*D+B)^q).im = (W*B^q).im +
      ∑ j ∈ Finset.Icc 1 q, (q.choose j:ℤ)*a^j*(W*D^j*B^(q-j)).im := by
  rw [add_pow, Finset.mul_sum, imag_sum, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos q)]
  simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  refine congrArg (_ + ·) ?_
  have h : Finset.Ico 1 (q+1) = Finset.Icc 1 q := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, show W * (((a:GaussianInt)^j * D^j) * B^(q-j) * (q.choose j:GaussianInt)) =
      (((q.choose j:ℤ)*a^j:ℤ):GaussianInt) * (W * D^j * B^(q-j)) by push_cast; ring]
  rw [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero]

private lemma tail_four {a : ℤ} (ha : Even a) (c : ℕ → ℤ) (q : ℕ) :
    (4 : ℤ) ∣ ∑ j ∈ Finset.Icc 2 q, (q.choose j:ℤ)*a^j*c j := by
  refine Finset.dvd_sum (fun j hj => ?_)
  have h := (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp ha) 2).trans
    (pow_dvd_pow a (Finset.mem_Icc.mp hj).1)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _

lemma no_shift {a k : ℤ} {q : ℕ} {W B D : GaussianInt} (odd : Odd q) (hq : 3 ≤ q)
    (ha : Even a) (ne : a ≠ 0) (eq : (W*((a:GaussianInt)*D+B)^q).im = 1)
    (co : (W*B^q).im = 1 ∨ (W*B^q).im = -1) (hk : k ≠ 0) (c : ℕ → ℤ)
    (hc : ∀ j : ℕ, 1 ≤ j → (W*D^j*B^(q-j)).im = k*c j)
    (lead : (k=2 ∧ Odd (c 1)) ∨ (c 1=0 ∧ Odd (c 2))) : False := by
  let f := fun j => (q.choose j:ℤ)*a^j*c j
  have e : (W*B^q).im + k * (∑ j ∈ Finset.Icc 1 q, f j) = 1 := by
    rw [expand] at eq
    refine Eq.trans ?_ eq
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    unfold f
    rw [hc _ (Finset.mem_Icc.mp hj).1]
    ring
  have de : ∑ j ∈ Finset.Icc 1 q, f j =
      (q:ℤ)*a*c 1 + ∑ j ∈ Finset.Icc 2 q, f j := by
    have si : Finset.Icc 1 q = insert 1 (Finset.Icc 2 q) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [si, Finset.sum_insert (by simp)]
    simp [f]
  have four : (4:ℤ) ∣ k*(∑ j ∈ Finset.Icc 1 q, f j) := by
    rw [de, mul_add]
    apply dvd_add _ (dvd_mul_of_dvd_right (tail_four ha c q) k)
    rcases lead with ⟨rfl,_⟩|⟨h,_⟩
    · obtain ⟨d, hd⟩ := ha
      exact ⟨q*d*c 1, by rw [hd]; ring⟩
    · simp [h]
  have z : k*(∑ j ∈ Finset.Icc 1 q, f j) = 0 := by omega
  have hzero := (mul_eq_zero.mp z).resolve_left hk
  rcases lead with ⟨_,h⟩|⟨h,w⟩
  · exact NagellBinom.first odd ha ne c h hzero
  · rw [de,h,mul_zero,zero_add] at hzero
    exact NagellBinom.second (by omega : 2≤ q) ha ne c w hzero

end NagellGaussian

namespace NagellGaussian

lemma im_factor {a : ℤ} {z v : GaussianInt} (W : GaussianInt) (q : ℕ)
    (h : (a:GaussianInt) ∣ z - v) (zero : (W*v^q).im = 0) (one : (W*z^q).im = 1) :
    a = 1 ∨ a = -1 := by
  obtain ⟨b, hb⟩ := h.trans (sub_dvd_pow_sub_pow z v q)
  have eq : W*z^q - W*v^q = (a:GaussianInt)*(W*b) := by
    rw [← mul_sub,hb]; ring
  have e := congrArg Zsqrtd.im eq
  rw [Zsqrtd.im_sub, zero, one, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
    zero_mul,sub_zero,add_zero] at e
  have dvd : a ∣ 1 := ⟨_,e⟩
  have h1 := Int.isUnit_iff_natAbs_eq.mp (isUnit_iff_dvd_one.mpr dvd)
  omega

lemma odd_split {q : ℕ} (odd : Odd q) : ∃ k : ℕ, q=4*k+1 ∨ q=4*k+3 := by
  obtain ⟨j,hj⟩ := odd
  exact ⟨j/2,by omega⟩

lemma i_odd {q : ℕ} (odd : Odd q) {B : GaussianInt} (hb : B=i ∨ B= -i) :
    B^q = i ∨ B^q= -i := by
  obtain ⟨k,h|h⟩ := odd_split odd <;> subst q
  all_goals rcases hb with rfl|rfl
  all_goals rw [pow_add, pow_mul]
  all_goals first | rw [i_four, one_pow, one_mul] | rw [show (-i)^4 = 1 by decide, one_pow, one_mul]
  all_goals decide

lemma i_even {q : ℕ} (odd : Odd q) {B : GaussianInt} (hb : B=i ∨ B= -i) : (B^(q-1)).im = 0 := by
  obtain ⟨k,h|h⟩ := odd_split odd
  · rw [h,Nat.add_sub_cancel_right, pow_mul, show B^4=1 by rcases hb with rfl|rfl <;> decide,
      one_pow]
    rfl
  · rw [h,show 4*k+3-1 = 4*k+2 by omega, pow_add, pow_mul,
      show B^4=1 by rcases hb with rfl|rfl <;> decide,one_pow,one_mul]
    rcases hb with rfl|rfl <;> decide

lemma only_even {x : ℤ} {q : ℕ} (hx : 1 < x) (hq : 3 ≤ q) (odd : Odd q)
    (z : GaussianInt) (eq : z^q=(x:GaussianInt)+i) (xe : Even x) : False := by
  have bi : z.im = 1 ∨ z.im = -1 := by
    apply im_factor (z:=z) (v:=(z.re:GaussianInt)) 1 q
    · exact ⟨i,by ext <;> simp⟩
    · rw [one_mul, ←Int.cast_pow, Zsqrtd.im_intCast]
    · simp [eq]
  have ae : Even z.re := by
    rcases Int.even_or_odd z.re with h|⟨k,hk⟩
    · exact h
    have ed : (2:ℤ) ∣ z.norm := by
      refine ⟨2*k^2+2*k+1,?_⟩
      rw [Zsqrtd.norm_def, hk]
      rcases bi with h|h <;> rw [h] <;> ring
    have two : (2:ℤ) ∣ (z.norm)^q := dvd_pow ed (by omega)
    have num : (z.norm)^q = x*x+1 := by
      have v : z.norm^q = (z^q).norm := (map_pow (Zsqrtd.normMonoidHom (d := -1)) z q).symm
      rw [v,eq,Zsqrtd.norm_def]
      simp
    obtain ⟨d,hd⟩ := xe
    rw [num,hd] at two
    obtain ⟨c,hc⟩ := two
    have : 2*(c-2*d^2)=1 := by linear_combination -hc
    omega
  let B : GaussianInt := ⟨0,z.im⟩
  have bb : B=i ∨ B= -i := by
    dsimp [B]; rcases bi with h|h <;> rw [h] <;> decide
  have eb : z = (z.re:GaussianInt)*1+B := by ext <;> simp [B]
  have bn : z.re ≠ 0 := by
    intro h
    have zd : z=B := by simpa [h] using eb
    rw [zd] at eq
    rcases i_odd odd bb with hh|hh <;> rw [hh] at eq
    all_goals have r := congrArg Zsqrtd.re eq
    all_goals simp at r; omega
  refine no_shift (k:=1) (W:=1) (B:=B) (D:=1) odd hq ae bn ?_ ?_ one_ne_zero
    (fun j => (B^(q-j)).im) (by intros; simp) (.inr ⟨i_even odd bb,?_⟩)
  · rw [←eb,one_mul,eq]
    simp
  · rw [one_mul]
    rcases i_odd odd bb with h|h <;> rw [h] <;> decide
  · have h : Odd (q-2) := by obtain ⟨k,e⟩ := odd; exact ⟨k-1,by omega⟩
    rcases i_odd h bb with h'|h' <;> rw [h'] <;> decide

end NagellGaussian

namespace NagellGaussian

lemma orientation {q : ℕ} (odd : Odd q) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ (((s:GaussianInt)*i)^q=i) ∧ ((1+i)*(i-(s:GaussianInt))^q).im=0 := by
  obtain ⟨k,h|h⟩ := odd_split odd <;> subst q
  · refine ⟨1,.inl rfl,?_,?_⟩
    · rw [Int.cast_one, one_mul, pow_add, pow_mul, i_four, one_pow, one_mul, pow_one]
    · rw [Int.cast_one,pow_add,pow_mul,show (i-1)^4=((-4:ℤ):GaussianInt) by decide,pow_one]
      rw [show (1+i)*(((-4:ℤ):GaussianInt)^k*(i-1)) = (((-4:ℤ):GaussianInt)^k)*((1+i)*(i-1)) by ring,
        ←Int.cast_pow, Zsqrtd.im_mul, Zsqrtd.im_intCast, show ((1+i)*(i-1)).im = 0 by decide]
      ring
  · refine ⟨-1,.inr rfl,?_,?_⟩
    · rw [Int.cast_neg, Int.cast_one, neg_mul,one_mul,pow_add,pow_mul,
        show (-i)^4=1 by decide, one_pow, one_mul]
      decide
    · rw [Int.cast_neg, Int.cast_one,sub_neg_eq_add,pow_add,pow_mul,
        show (i+1)^4=((-4:ℤ):GaussianInt) by decide]
      have h0 : (1+i)*(i+1)^3=((-4:ℤ):GaussianInt) := by decide
      rw [show (1+i)*(((-4:ℤ):GaussianInt)^k*(i+1)^3) = (((-4:ℤ):GaussianInt)^k)*((1+i)*(i+1)^3) by ring,
        h0,←pow_succ,←Int.cast_pow,Zsqrtd.im_intCast]

lemma has_line {s x : ℤ} {q : ℕ} {z : GaussianInt} (zero : ((1+i)*(i-(s:GaussianInt))^q).im=0)
    (eq : (1+i)*z^q=(x:GaussianInt)+i) :
    z.re+s*z.im = 1 ∨ z.re+s*z.im = -1 := by
  apply im_factor (z:=z) (v:=(z.im:GaussianInt)*(i-(s:GaussianInt))) (1+i) q
  · exact ⟨1,by ext <;> simp <;> ring⟩
  · rw [mul_pow, mul_left_comm, ←Int.cast_pow, Zsqrtd.im_mul, Zsqrtd.im_intCast, zero]
    ring
  · simp [eq]

lemma even_at_line {s x : ℤ} {q : ℕ} {z : GaussianInt} (hx : x≠1 ∧ x≠ -1) (hq : 3 ≤ q)
    (odd : Odd q) (hs : s=1 ∨ s= -1) (zero : ((1+i)*(i-(s:GaussianInt))^q).im=0)
    (eq : (1+i)*z^q=(x:GaussianInt)+i) (even : Even z.im) : False := by
  let d := z.re+s*z.im
  have dd : d=1 ∨ d= -1 := has_line zero eq
  let D := i-(s:GaussianInt)
  have zd : z=(z.im:GaussianInt)*D+(d:GaussianInt) := by ext <;> simp [D,d] <;> ring
  have dn : (d:GaussianInt)^q=1 ∨ (d:GaussianInt)^q= -1 := by
    rcases dd with h|h
    · simp [h]
    · simp [h,odd.neg_one_pow]
  have ne : z.im ≠ 0 := by
    intro h
    have t : z=(d:GaussianInt) := by simpa [h] using zd
    rw [t] at eq
    rcases dn with hh|hh <;> rw [hh] at eq
    all_goals have v := congrArg Zsqrtd.re eq
    all_goals simp at v; omega
  obtain ⟨g,hg,hl⟩ : ∃ g : GaussianInt, (1+i)*D=(2:ℤ)*g ∧
      (g=i ∨ (g= -1 ∧ D=i-1)) := by
    dsimp [D]
    rcases hs with h|h
    · rw [h]; exact ⟨-1, by decide⟩
    · rw [h]; exact ⟨i, by decide⟩
  let c := fun j : ℕ => (g*D^(j-1)*(d:GaussianInt)^(q-j)).im
  refine no_shift (k:=2) (W:=1+i) (B:=(d:GaussianInt)) (D:=D) odd hq even ne ?_ ?_
    (by decide) c ?_ ?_
  · rw [←zd,eq]; simp
  · rcases dn with h|h <;> rw [h] <;> decide
  · intro j hj
    rw [show (1+i)*D^j = (1+i)*D*D^(j-1) by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hj], hg, mul_assoc, mul_assoc (↑(2:ℤ):GaussianInt),
      Zsqrtd.im_mul, Zsqrtd.im_intCast, Zsqrtd.re_intCast]
    simp [c]
    ring
  · have dodd (n : ℕ) : Odd (d ^ n) := by
      rcases dd with h|h <;> rw [h] <;> exact Odd.pow (by decide)
    rcases hl with rfl|⟨rfl,h⟩
    · left
      refine ⟨rfl,?_⟩
      dsimp [c]
      rw [← Int.cast_pow]
      change Odd ((i*D^0*((d^(q-1):ℤ):GaussianInt)).im)
      rw [pow_zero,mul_one,Zsqrtd.im_mul,i_re,i_im,zero_mul,one_mul,zero_add,Zsqrtd.re_intCast]
      exact dodd (q-1)
    · right
      dsimp [c]
      rw [h,← Int.cast_pow,←Int.cast_pow]
      constructor
      · change ((-1:GaussianInt)*(i-1)^0*((d^(q-1):ℤ):GaussianInt)).im=0
        rw [pow_zero,mul_one,neg_one_mul,Zsqrtd.im_neg,Zsqrtd.im_intCast,neg_zero]
      · change Odd (((-1:GaussianInt)*(i-1)^1*((d^(q-2):ℤ):GaussianInt)).im)
        rw [pow_one,neg_one_mul,Zsqrtd.im_mul,Zsqrtd.im_intCast,mul_zero,zero_add,
          Zsqrtd.re_intCast,show (-(i-1)).im = -1 by decide,neg_one_mul]
        exact (dodd (q-2)).neg

lemma odd_case {x : ℤ} {q : ℕ} (hx : 1 < x) (hq : 3 ≤ q) (odd : Odd q)
    (z : GaussianInt) (eq : (1+i)*z^q=(x:GaussianInt)+i) : False := by
  obtain ⟨s,hs,ang,zero⟩ := orientation odd
  rcases Int.even_or_odd z.im with e|⟨t,ht⟩
  · exact even_at_line (by omega) hq odd hs zero eq e
  · have ln := has_line zero eq
    let z' := (s:GaussianInt)*i*star z
    have h' : (1+i)*z'^q=((-x:ℤ):GaussianInt)+i := by
      have g := congrArg star eq
      simp only [star_mul,star_pow,star_add,star_one,star_intCast,i_star] at g
      dsimp [z']
      rw [mul_pow,ang,Int.cast_neg]
      linear_combination -g + (star z)^q*i_sq
    have e : Even z'.im := by
      dsimp [z']
      simp only [Zsqrtd.im_intCast,Zsqrtd.re_intCast]
      rw [even_iff_two_dvd]
      rcases hs with rfl|rfl <;> simp at ln ⊢ <;> omega
    exact even_at_line (by omega) hq odd hs zero h' e

end NagellGaussian

namespace NagellProof

open NagellGaussian

theorem no_four_eight {x y p n : ℕ} (hx : 1 < x) (_hy : 1 < y) (hp : p.Prime)
    (h3 : 3 ≤ p) (hn : n=4 ∨ n=8) (eqn : (∑ i ∈ Finset.range n, x^i) = y^p) : False := by
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨w, hw, he⟩ : ∃ w : ℕ, (w=1 ∨ w=x^4+1) ∧ (x^2+1)*(x+1)*w=y^p := by
    rcases hn with rfl|rfl
    · refine ⟨1,.inl rfl,?_⟩
      rw [←eqn]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero]
      ring
    · refine ⟨x^4+1,.inr rfl,?_⟩
      rw [←eqn]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero]
      ring
  have hg : (w:GaussianInt)=1 ∨ (w:GaussianInt)=(x:GaussianInt)^4+1 := by
    rcases hw with hw|hw <;> rw [hw] <;> simp
  have h : (((x:ℤ):GaussianInt)^2+1)*(((x:ℤ):GaussianInt)+1)*(w:GaussianInt)
      = ((y:ℤ):GaussianInt)^p := by
    simpa using congrArg (fun t : ℕ => (t:GaussianInt)) he
  rcases extract odd (by simpa using hg : (w:GaussianInt)=1 ∨
      (w:GaussianInt)=((x:ℤ):GaussianInt)^4+1) h with ⟨a,e,o⟩|⟨a,e⟩
  · exact only_even (by omega) h3 odd a e o
  · exact odd_case (by omega) h3 odd a e

end NagellProof
