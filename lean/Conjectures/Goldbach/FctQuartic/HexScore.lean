import Conjectures.Erdos.Oai14Beal.CyclicPart03

noncomputable section
namespace Quartic.Hex
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

def w3 (p : Nat.Primes) : ℝ := if p.val = 3 then 1 else 0
lemma bounds3 (p : Nat.Primes) : 0 ≤ w3 p ∧ w3 p ≤ 1 := by unfold w3; split <;> norm_num

def coeff (b : Bool) : ℝ := if b then 0.5834 else 0.2512

lemma scaledRate (b : Bool) :
    0 ≤ coeff b ∧ coeff b ≤ 5/7 ∧ coeff b ≤ score (7/2) (hex.weightLog b) 1 (5/7) := by
  have lo {c a : ℝ} (ha : 0 < a) (hc : c^8 ≤ a⁻¹) : c ≤ exp (-(log a/4)/2) := by
    have heq : exp (-(log a/4)/2)^8 = a⁻¹ := by
      rw [← Real.exp_nat_mul, show (8:ℕ)*(-(log a/4)/2) = -log a by push_cast; ring,
        Real.exp_neg, Real.exp_log ha]
    by_contra! hh
    exact hc.not_gt (heq ▸ pow_lt_pow_left₀ hh (Real.exp_pos _).le (by decide : (8:ℕ) ≠ 0))
  have hu := mul_le_mul (show (1.87082:ℝ) ≤ √(7/2) by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (show (0.95831:ℝ) ≤ √(5/7*(2*1-5/7)) by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨by cases b <;> norm_num [coeff], by cases b <;> norm_num [coeff], ?_⟩
  rw [score,le_div_iff₀ (by norm_num),mul_assoc (exp _) _ (√_)]
  cases b
  · have he := lo (c:=0.73299) (a:=12) (by norm_num) (by norm_num)
    simp only [coeff,weightLog,Bool.false_eq_true,ite_false]
    linarith only [mul_le_mul he hu (by positivity) (Real.exp_pos _).le]
  · have he := lo (c:=0.96467) (a:=4/3) (by norm_num) (by norm_num)
    simp only [coeff,weightLog,ite_true]
    linarith only [mul_le_mul he hu (by positivity) (Real.exp_pos _).le]

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {m : ℝ}

lemma single (b : Bool) (hm : 7 ≤ m)
    (hj : JBound (t - ε b) (m/2 - w p) (m/2 - w p - 1)) :
    hex.Local p (7/2) t (coeff b*(m/2)-w3 p/2-w p) := by
  have hw := w_bounds p
  have hz := bounds3 p
  have hf : 0 ≤ hex.vf p.val b ∧ hex.vf p.val b ≤ w3 p/2 :=
    ⟨hex.vf_nonneg _ _,hex.vf_le _ _⟩
  let e := w p + w3 p/2 + 2*hex.vf p.val b
  have he : 0 ≤ e := by unfold e; linarith
  have hdep : hex.depth p.val b (m/2-w p) = m/2 - e := by
    rw [depth, show hex.wild p.val = w3 p from rfl, show hex.vd p.val = w3 p/2 from rfl]
    unfold e
    ring
  have ht : hex.vd p.val < m/2 - w p - hex.wild p.val := by
    change w3 p/2 < m/2 - w p - w3 p
    linarith
  obtain ⟨hs,hs',hscore⟩ := scaledRate b
  by_cases h : 5/7*(m/2) ≤ e
  · refine .light b hj ht ?_
    rw [hdep,add_min]
    unfold e at *
    apply le_min <;> linarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ m/2 by linarith)]
  refine Local.scaled b (m/2-e/(5/7)) (5/7) (coeff b) hj ht (by linarith)
    (by norm_num) (by norm_num) ?_ ?_ hscore ?_
  · rw [hdep];linarith
  · rw [hdep];linarith
  · have hpay := mul_le_mul_of_nonneg_right hs' he
    unfold e at *
    linarith


lemma both (hm : 5 ≤ m) (hm' : 7 ≤ m ∨ m=5 ∧ p.val=2)
    (hj : JBound (t^2 - 1) (m/2) (m/2 - 1)) :
    ∃ f g, hex.Local p (7/2) t f ∧ hex.Local p (7/2) (-t) g ∧
      2*(0.20865*m-w3 p/2-7/6*w p) ≤ f+g := by
  have hw := w_bounds p
  have v : VExact p.val (2 : PadicAlgCl p.val) (w p) := VExact.two
  have alt : VBound p.val (t-1) (m/2-w p) ∨ VBound p.val (-t-1) (m/2-w p) := by
    have h := hj.val
    rw [show t^2-1=(t-1)*(t+1) by ring] at h
    by_cases ha : VBound p.val (t-1) (m/2-w p)
    · exact .inl ha
    right
    have hh : t-1 ≠ 0 := by intro he; exact ha (he ▸ VBound.zero)
    have hv := VExact.of_log (p:=p.val) hh
    have hlt := lt_of_not_ge (mt hv.bound_iff.mpr ha)
    have hx : VBound p.val (t+1) (w p) := by
      have he := h
      rw [mul_comm] at he
      have hy := he.mul hv.inv.bound
      rw [mul_assoc, mul_inv_cancel₀ hh, mul_one] at hy
      exact hy.mono (by linarith)
    have hz : VExact p.val (t-1) (w p) := by
      have hy := h.mul hv.inv.bound
      rw [mul_comm (t-1), mul_assoc, mul_inv_cancel₀ hh, mul_one] at hy
      have hv' := v.neg.add_of_lt hy (by linarith)
      rwa [show -(2:PadicAlgCl p.val)+(t+1)=t-1 by ring] at hv'
    have hu := h.mul hz.inv.bound
    rw [mul_comm (t-1), mul_assoc, mul_inv_cancel₀ hh, mul_one] at hu
    rw [show -t-1 = -(t+1) by ring]
    exact hu.neg.mono (by linarith)
  let f (b : Bool) := if 7 ≤ m then coeff b*(m/2)-w3 p/2-w p else 0
  have aux1 {u : PadicAlgCl p.val} (b : Bool)
      (hh : JBound (u - ε b) (m/2 - w p) (m/2 - w p - 1)) :
      hex.Local p (7/2) u (f b) := by
    unfold f
    split
    · exact single b (by assumption) hh
    next hn =>
      obtain ⟨hm5,hp⟩ := hm'.resolve_left hn
      refine .light b hh ?_ ?_
      · norm_num [vd,wild,Shape.n,hp,w,hm5]
      · cases b <;> norm_num [depth,vf,vd,wild,Shape.n,hp,w,hm5]
  have aux {u : PadicAlgCl p.val} (hj : JBound (u^2-1) (m/2) (m/2-1))
      (hu : VBound p.val (u-1) (m/2-w p)) :
      hex.Local p (7/2) u (f true) ∧ hex.Local p (7/2) (-u) (f false) := by
    have hh := hj.peel_one (two p) hw.2 hu (by linarith)
    exact ⟨aux1 true hh, aux1 false (by simpa [ε,sub_eq_add_neg,add_comm] using hh.neg)⟩
  have hh : 2*(0.20865*m-w3 p/2-7/6*w p) ≤ f true + f false := by
    rcases hm' with hm7|⟨hm5,hp⟩
    · simp only [f,if_pos hm7,coeff,ite_true,Bool.false_eq_true,ite_false]
      linarith
    · norm_num [f,hm5,hp,w,w3]
  rcases alt with a|a
  · obtain ⟨h1,h2⟩ := aux hj a
    exact ⟨_,_,h1,h2,hh⟩
  · obtain ⟨h1,h2⟩ := aux (by rw [neg_sq]; exact hj) a
    rw [neg_neg] at h2
    exact ⟨_,_,h2,h1,by rw [add_comm];exact hh⟩

end Quartic.Hex
