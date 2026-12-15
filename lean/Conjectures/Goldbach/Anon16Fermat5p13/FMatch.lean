import Conjectures.Goldbach.Anon16Fermat5p13.FColor
import Conjectures.Goldbach.Anon16Fermat5p13.A102

noncomputable section
namespace F513Half.COverlap
open Polynomial GoodTwo F513Profile
open LocalTwo (B down)

variable {n k m : ℕ} {t w : K[X]} {f g p : B[X]}

theorem Choice.ne (h : Choice t) : t ≠ allBits := by
  intro e
  have h0 := congrArg (fun a : K[X] => a.coeff 0) e
  have h2 := congrArg (fun a : K[X] => a.coeff 2) e
  rcases h with rfl|rfl|rfl|rfl
  · norm_num [allBits,coeff_add,coeff_X_pow,coeff_X] at h0
  · norm_num [allBits,coeff_add,coeff_X_pow,coeff_X,coeff_one] at h2
  · norm_num [allBits,coeff_add,coeff_X_pow,coeff_X,coeff_one] at h2
  · norm_num [allBits,coeff_add,coeff_X_pow,coeff_X] at h0

theorem Choice.change (h : Choice t) :
    ∃ w : K[X], w ≠ allBits ∧ Lo 5 (t*X^5+t^2-w*X^5) := by
  have two := two_poly (by decide : (2:K)=0)
  rcases h with rfl|rfl|rfl|rfl
  · refine ⟨X^4+X^3+X^2+X,?_,?_⟩
    · intro he
      have h0 := congrArg (fun a : K[X] => a.coeff 0) he
      norm_num [allBits,coeff_add,coeff_X_pow,coeff_X] at h0
    · rw [show (X^4+X^2+X)*X^5+(X^4+X^2+X:K[X])^2-(X^4+X^3+X^2+X)*X^5=X^4+X^2 by
        simp only [CharTwo.add_sq];ring]
      exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)
  · refine ⟨X^4+X+1,?_,?_⟩
    · intro he
      have h2 := congrArg (fun a : K[X] => a.coeff 2) he
      norm_num [allBits,coeff_add,coeff_X_pow,coeff_X,coeff_one] at h2
    · rw [show (X^4+X^3+1)*X^5+(X^4+X^3+1:K[X])^2-(X^4+X+1)*X^5=1 by
        simp only [CharTwo.add_sq];linear_combination X^8*two]
      exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)
  · refine ⟨X^4+1,?_,?_⟩
    · intro he
      have h2 := congrArg (fun a : K[X] => a.coeff 2) he
      norm_num [allBits,coeff_add,coeff_X_pow,coeff_X,coeff_one] at h2
    · rw [show (X^4+X^3+X+1)*X^5+(X^4+X^3+X+1:K[X])^2-(X^4+1)*X^5=X^2+1 by
        simp only [CharTwo.add_sq];linear_combination (X^8+X^6)*two]
      exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)
  · refine ⟨X^4+X^3+X^2,?_,?_⟩
    · intro he
      have h0 := congrArg (fun a : K[X] => a.coeff 0) he
      norm_num [allBits,coeff_add,coeff_X_pow,coeff_X] at h0
    · rw [show (X^4+X^2)*X^5+(X^4+X^2:K[X])^2-(X^4+X^3+X^2)*X^5=X^4 by
        simp only [CharTwo.add_sq];ring]
      exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)

theorem Window.lifted (h : Window 1 n f g t) (hg : Full down n g) (ht : Choice t) (r : ℕ) :
    ∃ w : K[X], w ≠ allBits ∧ Window (r+1) (n*2^r) (f^(2^r)) (g^(2^r)) w := by
  cases r with
  | zero => exact ⟨t,ht.ne,by simpa using h⟩
  | succ r =>
    obtain ⟨w,hw,hs⟩ := ht.change
    exact ⟨w,hw,h.rise hg hs r⟩

theorem Window.flip (h : Window k n f g t) (hk : 0 < k) : Window k n g f t := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨-E,by rw [he];ring,?_⟩
  rw [Polynomial.map_neg,he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,two_poly (by decide : (2:K)=0),zero_pow hk.ne',zero_mul,add_zero,
    CharTwo.neg_eq]
  exact hs

local instance : CharZero B := baseZero

theorem Window.agree (h : Window k n f g t) (h' : Window k n p g w)
    (hg : Full down n g) (ha : TopAgree k n f p) : t=w := by
  obtain ⟨E,rfl,hE⟩ := h
  obtain ⟨F,rfl,hF⟩ := h'
  have hs : Lo n ((E.map down-F.map down)*X^5) := by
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

end F513Half.COverlap
