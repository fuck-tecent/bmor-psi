import Conjectures.Erdos.Oai14Beal.CyclicPart03

noncomputable section
namespace Quartic
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

structure Rate (n : ℕ) (r : ℝ) : Prop where
  start : 7 ≤ n
  pos : 0 ≤ r
  bound : ∃ d s l : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ d * n ≤ n - 2 ∧
    0 ≤ s ∧ 0 ≤ l ∧ s ≤ d ∧ l ≤ d ∧
    s ≤ score (21/8) (square.weightLog true) 1 d ∧
    l ≤ score (21/8) (square.weightLog false) 1 d ∧ 4*r ≤ s+l

lemma rate_aux {n : ℕ} {r d s l v : ℝ} (hn : 7 ≤ n)
    (h : 0 ≤ r ∧ 0 ≤ d ∧ d ≤ 1 ∧ d * n ≤ n - 2 ∧ 0 ≤ s ∧ 0 ≤ l ∧
      s ≤ d ∧ l ≤ d ∧ 4*r ≤ s+l)
    (h' : 0 ≤ v ∧ v^2 ≤ d*(2*1-d) ∧
      s*(21/8-1) ≤ 2*(1.62018*v-1) ∧ l*(21/8-1) ≤ 2*(0.84089*(1.62018*v)-1)) :
    Rate n r := by
  obtain ⟨hr,hd,hd',hnd,hs,hl,hs',hl',hle⟩ := h
  obtain ⟨hv,hv',hs'',hl''⟩ := h'
  refine ⟨hn, hr, d,s,l,hd,hd',hnd,hs,hl,hs',hl',?_,?_,hle⟩
  all_goals
    have hu := mul_le_mul (show (1.62018:ℝ) ≤ √(21/8) by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
      (Real.le_sqrt_of_sq_le hv') hv (Real.sqrt_nonneg _)
    rw [score, le_div_iff₀ (by norm_num), mul_assoc (exp _) _ (√_)]
  · simp only [weightLog, neg_zero, zero_div, exp_zero, one_mul]
    linarith
  · have he : 0.84089 ≤ exp (-(log 2 / 2) / 2) := by
      have heq : exp (-(log 2 / 2) / 2)^4 = (2:ℝ)⁻¹ := by
        rw [← Real.exp_nat_mul, show (4:ℕ)*(-(log 2 / 2) / 2) = -log 2 by push_cast; ring,
          Real.exp_neg, Real.exp_log (by norm_num)]
      by_contra! hh
      have ht := pow_lt_pow_left₀ hh (Real.exp_pos _).le (by decide : (4:ℕ) ≠ 0)
      rw [heq] at ht
      norm_num at ht
    rw [weightLog]
    linarith only [hl'', mul_le_mul he hu (by positivity) (Real.exp_pos _).le]

lemma seven : Rate 7 0.264 := by
  apply rate_aux (d:=5/7) (s:=0.6801) (l:=0.3761) (v:=0.95831) <;> norm_num

lemma eleven : Rate 11 0.287 := by
  apply rate_aux (d:=9/11) (s:=0.73003) (l:=0.41804) (v:=0.98333) <;> norm_num

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {m r : ℝ} {n : ℕ}

lemma single (b : Bool) {d s : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (_hs : 0 ≤ s) (hs' : s ≤ d)
    (hscore : s ≤ score (21/8) (square.weightLog b) 1 d)
    (hm : 7 ≤ m) (hm' : d*m ≤ m-2)
    (hj : JBound (t - ε b) (m/2 - w p) (m/2 - w p - 1)) :
    square.Local p (21/8) t (s*(m/2)-w p) := by
  have hw := w_bounds p
  have hf : 0 ≤ square.vf p.val b ∧ square.vf p.val b ≤ w p :=
    ⟨square.vf_nonneg _ _,square.vf_le _ _⟩
  let e := w p + 2*square.vf p.val b
  have he : 0 ≤ e := by unfold e; linarith
  have hdep : square.depth p.val b (m/2-w p) = m/2 - e := by
    rw [depth, show square.wild p.val = w p from rfl, show square.vd p.val = w p from rfl]
    unfold e
    ring
  have ht : square.vd p.val < m/2 - w p - square.wild p.val := by
    change w p < m/2 - w p - w p
    linarith
  by_cases h : d*(m/2) ≤ e
  · refine .light b hj ht ?_
    rw [hdep,add_min]
    unfold e at *
    apply le_min <;> linarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ m/2 by linarith)]
  have pd : 0 < d := lt_of_le_of_ne hd (by intro hh; rw [← hh,zero_mul] at h; contradiction)
  refine Local.scaled b (m/2-e/d) d s hj ht ?_ hd hd' ?_ ?_ hscore ?_
  · rw [sub_nonneg, div_le_iff₀ pd]
    linarith
  · rw [hdep]
    gcongr
    exact (le_div_iff₀ pd).mpr (mul_le_of_le_one_right he hd')
  · rw [hdep, sub_mul, div_mul_cancel₀ _ pd.ne']
    linarith
  · have hpay := mul_le_mul_of_nonneg_left hs' (div_nonneg he hd)
    rw [div_mul_cancel₀ _ pd.ne'] at hpay
    unfold e at *
    linarith

lemma both (rate : Rate n r) (hm : (n:ℝ) ≤ m)
    (hj : JBound (t^2 - 1) (m/2) (m/2 - 1)) :
    ∃ f g, square.Local p (21/8) t f ∧ square.Local p (21/8) (-t) g ∧
      2*(r*m-w p) ≤ f+g := by
  have hm7 : (7:ℝ) ≤ m := le_trans (by exact_mod_cast rate.start) hm
  obtain ⟨d,s,l,hd,hd',hnd,hs,hl,hs',hl',hsco,lsco,hr⟩ := rate.bound
  have hm' : d*m ≤ m-2 := by nlinarith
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
  have aux {u : PadicAlgCl p.val} (hj : JBound (u^2-1) (m/2) (m/2-1))
      (hu : VBound p.val (u-1) (m/2-w p)) :
      square.Local p (21/8) u (s*(m/2)-w p) ∧
      square.Local p (21/8) (-u) (l*(m/2)-w p) := by
    have hh := hj.peel_one (two p) hw.2 hu (by linarith)
    exact ⟨single true hd hd' hs hs' hsco hm7 hm' hh,
      single false hd hd' hl hl' lsco hm7 hm' (by simpa [ε,sub_eq_add_neg,add_comm] using hh.neg)⟩
  have hh := mul_le_mul_of_nonneg_right hr (show 0 ≤ m by linarith)
  rcases alt with a|a
  · obtain ⟨h1,h2⟩ := aux hj a
    exact ⟨_,_,h1,h2,by linarith⟩
  · obtain ⟨h1,h2⟩ := aux (by rw [neg_sq]; exact hj) a
    rw [neg_neg] at h2
    exact ⟨_,_,h2,h1,by linarith⟩

end Quartic
